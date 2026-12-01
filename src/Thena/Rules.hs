-- | The rule engine, read-only (§7.6, §8).
--
-- This module /finds/ rules. It does not run them: dispatch, the @Choice@
-- frame and backtracking are phase 16's, and the tactics the rules will
-- eventually be are phase 17's. What is here is the part everything else needs
-- first — a rule base in definition order, a persistent iterator over the rules
-- whose heads pass at the focus, and the validation pass that says whether a
-- rule is well formed at all.
--
-- 'Rule' and 'Test' themselves are "Thena.Instral.Ops"' — §2.5's layering was wrong and
-- the user corrected it 2026-08-23 (@AGENDA.md@ item 25). The rest of §2.5's
-- listing for this module stands.
module Thena.Rules
  ( -- * Rule bases
    RuleBase (..)
  , ruleBase
  , allRules
  , allCallable
  , allSignatures

    -- * Finding rules (§7.6)
  , RuleIter
  , Match (..)
  , matches
  , matchingRules
  , byCallable
  , groupParams
  , dispatch
  , clauses
  , arities
  , next
  , hasNext
  , iterRules

    -- * Well-formedness (§2.4, §7.2)
  , RuleError (..)
  , RuleFault (..)
  , faultInstruction
  , faultIn
  , faultsIn
  , validate
  , validateBase
  , writtenPositions

    -- * Written rules (§8, phase 21)
  , Reading (..)
  , rootReading
  , opWords
  , resolveFunction
  , resolveRule
  , resolveSignature
  , resolveTy
  , builtInTypes
  , builtInTags
  , resolveBlock
  , isOpWord
  , opArities
  , surfaceBlocks
  , testWord
  , patternKind
  , testOperands
  , testTypes
  , everyTest
  ) where

import Thena.Core.Reduce (whnf)
import Thena.Core.Term
  (Core (..), GlobalName (..), InScope, globalUnder, nameDotted, rootName, rootScope)
import Thena.Development.Cursor (Cursor, context, expectedType)
import Thena.Global.Env (GlobalEnv, emptyGlobals, knownIn)
import qualified Thena.Language.Earley as Earley
import Thena.Language.Build (skeletonOf)
import Thena.Language.Grammar
  (GProduction (..), Grammar (..), builtInTags, earleyRules, grammarForTag, grammarKey)
import qualified Thena.Instral.Ops as Op
import Thena.Instral.Ops
  ( AnswerKind (..)
  , Instr (..)
  , Name
  , Op (..)
  , Operand (..)
  , Rule (..)
  , Origin (..)
  , Pattern (..)
  , CoreP (..)
  , LevelP (..)
  , ComponentP (..)
  , patternBinds
  , componentPBinds
  , matchFocus
  , matchHead
  , Test (..)
  , Value (..)
  , operandsOf
  , operandTypes
  , refsIn
  , partOf
  , partWords
  , produces
  )
import Thena.Surface.Concrete
  ( Analysis (..), ObjectPiece (..), Plicity (..), Surface (..), SurfaceArg (..)
  , SurfaceBinder (..), SurfacePattern (..), blocksIn
  )
import qualified Thena.Surface.Zipper as Zipper
import Thena.Errors (BuildError (..), SyntaxError (..))
import Thena.Surface.Read (parseSurfaceText)
import Thena.Surface.Zipper (rootedAt)
import Thena.Syntax.Lexer (Pos, isIdentifier, lexTokens)
import Thena.Syntax.Parser (parseTerm)
import Thena.Syntax.Concrete
  ( Raw (..)
  , RawIdent (..)
  , RawLevel (..)
  , RawBinder (..)
  )
import qualified Thena.Instral.Type as Ty
import Thena.Instral.Type (Signature (..), Ty (..))
import qualified Thena.Tactics.Specialise as Spec
import Thena.Instral.Concrete
  ( RawSignature (..)
  , RawFunction (..)
  , RawRhs (..)
  , RawBody (..)
  , RawTy (..)
  , RawInstr (..)
  , RawOp (..)
  , RawOperand (..)
  , RawRule (..)
  , RawComponentP (..)
  , RawPattern (..)
  , RawTest (..)
  )
import Data.Either (partitionEithers)
import Data.List (nub)
import qualified Data.List.NonEmpty as NE

-- --------------------------------------------------------------------------
-- The rule base
-- --------------------------------------------------------------------------

-- | One loaded rule-base file: its name, what it says it is for, where it came
-- from, and its rules **in definition order**, which is search order (§8,
-- DECIDED 2026-08-10).
--
-- **A record and not a bare list, and the machine holds a /list of these/ —
-- DECIDED by the user 2026-08-25.** He was explicit that one base was never the
-- goal: *"the intended goal for when it is nearing maturity is that we can load
-- multiple rule-bases the same way we would load multiple prolog files"*. So a
-- base is a named thing with a provenance, and 'Thena.Engine.Machine' carries
-- @[RuleBase]@ — leftmost searched first.
--
-- **A plain list and no newtype over it.** The order is the list\'s order and
-- there is no invariant to hide, so a wrapper would earn nothing; it would also
-- put @RuleBase@ and @RuleBases@ one @s@ apart, which is exactly the kind of
-- name that fails said out loud.
--
-- The name and description come from the file\'s header line, @rule base ‹name›
-- ‹description› where@ — see "Thena.Driver"\'s @ruleHeader@.
data RuleBase = RuleBase
  { baseName        :: String
  , baseDescription :: Maybe String
  , basePath        :: FilePath
  , baseSignatures  :: [(String, Signature)]
    -- ^ **the types its file declared** (MS5 phase 67), keyed by name; the
    -- arity is @length . 'Thena.Instral.Type.sigParams'@, because a signature's
    -- arrow chain has one link per parameter.
  , baseFunctions   :: [Rule]
    -- ^ **the global functions its file declared** (MS5 phase 68a), each already
    -- an ordinary 'Rule' — his §1.1: /a function is a rule with one clause and
    -- no head/. They are kept apart from 'baseRules' for one reason and it is
    -- not the engine's: a function must not appear in 'matches', because a
    -- headless rule matches everywhere and @step@ would run it. Phase 71's
    -- by-type query wants the list on its own anyway.
  , baseRules       :: [Rule]
  }
  deriving (Eq, Show)

-- | Build one. Nothing is checked here — 'validateBase' is separate, so that a
-- caller who wants the errors gets them all rather than the first.
ruleBase
  :: String -> Maybe String -> FilePath -> [(String, Signature)]
  -> [Rule] -> [Rule] -> RuleBase
ruleBase = RuleBase

-- | Every rule the engine may search, across every loaded base, **in search
-- order**: the bases in the order they were loaded, and within each the order
-- its file wrote them.
--
-- This is the one place that says what \"leftmost first\" means, which is why
-- 'matches' takes the bases rather than the rules.
allRules :: [RuleBase] -> [Rule]
allRules = concatMap baseRules

-- | Every declared signature, across every loaded base.
--
-- **A signature is a claim about a callable, not about a file**, so a base that
-- declares one for a rule written in another base is not wrong here; whether
-- anything answers to it is 'Thena.Instral.Infer''s question.
allSignatures :: [RuleBase] -> [(String, Signature)]
allSignatures = concatMap baseSignatures

-- | Everything @Call@ may reach: the rules **and the functions**.
--
-- 'allRules' is what 'matches' and 'dispatch' see, and it is deliberately the
-- smaller list — see 'baseFunctions'.
allCallable :: [RuleBase] -> [Rule]
allCallable bs = concatMap baseRules bs ++ concatMap baseFunctions bs

-- --------------------------------------------------------------------------
-- Finding rules (§7.6)
-- --------------------------------------------------------------------------

-- | The rules still to be offered, in definition order.
--
-- **Persistent, and a lazy list rather than a state-and-step pair** (§7.6). Two
-- things follow that a mutable iterator would not give. A frame may hold one
-- while the UI holds the same one, and advancing either cannot disturb the
-- other. And 'Thena.Engine.Frame' derives @Eq@ and @Show@, which phase 16's
-- @Choice@ constructor needs and which a function inside the iterator would
-- have made impossible.
--
-- Laziness is not a nicety here: 'matches' filters by running heads, heads run
-- 'whnf' (§8), so the tail is real work that 'hasNext' should not do more of
-- than it must.
--
-- __It carries what its candidates were matched against__ (MS12, @~thwhg@), so
-- that taking an alternative can match it again from the counter as it stands
-- /then/ rather than running with the match made at the fork. 'next' is where
-- that happens and is the only reader of this field.
data RuleIter = RuleIter
  { iterSubject :: [Value]
    -- ^ the arguments every candidate in this iterator is matched against —
    -- empty for 'matches' and 'dispatch', which supply none
  , iterAlts    :: [Match]
    -- ^ the candidates that matched at the fork, in search order
  }
  deriving (Eq, Show)

-- | The rules an iterator still has to offer — a diagnostic, for the
-- choice-point view (@:choices@), which names a clause and reads no bindings.
--
-- Deliberately not 'next': nothing here is being taken, so nothing is matched
-- again and no counter is needed.
iterRules :: RuleIter -> [Rule]
iterRules = map matchRule . iterAlts

-- | __A clause that matched, and the environment the match built__ (MS12,
-- §8's /the environment a match built is carried, never recomputed/).
--
-- **The environment is the part that could not be recomputed.** 'clauses'
-- builds one to choose a clause at all — @matchClause@'s answer, the arguments
-- bound to /this/ clause's parameters — and it used to throw it away, leaving
-- "Thena.Engine" to run the same match a second time on entry and a third time
-- in @seedFor@ when @retry@ re-enters the alternative. That was free only while
-- matching is a function of its inputs. A pattern over a core term opens a
-- binder, which mints a token, so a second run of the same match answers a
-- /different/ environment — differing only in a variable nothing prints, which
-- is exactly the invariant @seedFor@ exists to keep: the clause that was chosen
-- and the environment it runs in cannot disagree about what a pattern bound.
--
-- So the match travels with the clause, through the iterator and onto the
-- frame. 'matches' and 'dispatch' bind nothing — they are asked no arguments —
-- so their environment is empty, and that is not a special case: it is what
-- matching no patterns against no values answers.
data Match = Match
  { matchRule  :: Rule
  , matchEnv   :: Op.Env
  , matchNames :: Int
    -- ^ **where the name counter stands after this clause's match** (MS12).
    -- Matching mints nothing today, so this is the counter the clause was
    -- matched from; §8's binder patterns are what make it move, and the
    -- signature is threaded now so that landing them is a change to the
    -- matchers and not to the engine.
    --
    -- **The counter runs along the candidate list** (MS12, @~thwhg@, his ruling
    -- of 2026-11-26): candidate two is matched from where candidate one's match
    -- ended, so two candidates of one fork never draw one token. That is half
    -- of the answer and not the load-bearing half — the body of the alternative
    -- that /runs/ mints past every candidate in the list, so an alternative
    -- reached by backtracking would still re-draw what that body spent.
    -- **'next' is what removes it**, by matching the clause again from the
    -- counter as it stands when the alternative is taken; this field is then
    -- that match's answer and not the fork's.
  }
  deriving (Eq, Show)

-- | Every rule whose head passes at the focus, in definition order (§7.6).
--
-- It takes a 'Cursor' rather than a 'Thena.Engine.Development' because
-- @Development@ is "Thena.Engine"'s and this module sits below it — and it can,
-- since @Development@ is a newtype over exactly this cursor. It takes a
-- 'GlobalEnv' because §8's head matching runs 'whnf' and 'whnf' unfolds
-- globals. **It takes the name counter and answers it unchanged** (MS12): nothing
-- a head asks about mints — the type a head reads is the one the development
-- /writes down/ ('expectedType'), never one @infer@ derives — and it is threaded
-- because every candidate carries one ('Match'), §8's patterns being what will
-- move it.
--
-- §7.6's signature is corrected to this.
--
-- **This is a query and nothing more.** No body runs, and nothing is
-- speculatively executed to see whether it would succeed — that is a real
-- feature, a far more expensive one, and it is not MS1 (§2.2, §7.6).
--
-- **The base is no longer partitioned** (MS4 phase 41). A hint used to split it
-- in two — rules whose head asked about one, and the rest — and both halves are
-- gone with the hint: elaboration is a rule called by name, so nothing about it
-- is a dispatch. Every rule whose head passes is a candidate, which is what §7.6
-- said in the first place.
matches :: [RuleBase] -> GlobalEnv -> Int -> Cursor -> RuleIter
matches bases env k cur =
  RuleIter []
    [ Match r bound k'
    | r <- allRules bases
      -- **The focus pattern is part of the head, so it filters here too**
      -- (MS12 phase 358): @at@ is what replaces @focus-is-hole@, and a list
      -- that offered a clause whose @at@ cannot match would offer what the
      -- engine would refuse to run.
    , Just (bound, k') <- [matchFocus env k cur (ruleFocus r)]
    , all (holds env cur bound) (ruleHead r)
    ]

-- | __The matching RULES, as against the matching clauses__ — his ruling,
-- 2026-11-19: /"each rule-arity, in other words — each rule, gets to be
-- represented by one entry. So I could have @foo\/2@ and @foo\/4@ but never two
-- @foo@s."/
--
-- 'matches' answers with one entry per /clause/, because a clause is what the
-- engine dispatches into. That is the wrong unit for a list a person reads: a
-- name with twenty-two clauses printed the same word twenty-two times, and
-- nothing in the surface lets the reader ask for one of them — 'clauses' picks
-- a clause by name, arity, patterns and head when the call is made, and @retry@
-- names a choice point and never a clause.
--
-- **The key is the name and the parameter count, and that is already what this
-- system means by a rule.** 'Thena.View.rulesView' says so of its own output —
-- a frontend wanting a rule's clauses together groups them by name and the
-- length of its params — and 'Thena.Instral.Infer.Callable' /is/ this pair,
-- with one inferred signature per pair. So this function introduces no new
-- notion; it makes the match list use the one that was already there.
--
-- **In search order, by each name's first matching clause**, so a reader sees
-- the same order 'matches' gave and simply sees it once.
--
-- **The clauses come with the group.** Nothing printing a row needs more than
-- the first, but a pane that shows which clauses matched is a feature he has
-- asked for separately, and throwing the list away here would put it behind a
-- second traversal of the base.
matchingRules
  :: [RuleBase] -> GlobalEnv -> Int -> Cursor -> [((GlobalName, Int), [Rule])]
matchingRules bases env k cur = byCallable (iterRules (matches bases env k cur))

-- | Group rules by name and arity, **keeping first-appearance order** for the
-- groups and for the clauses inside each.
--
-- Separate from 'matchingRules' because the grouping is not about matching:
-- @Dispatch@\'s candidates and a choice point\'s untried alternatives are the same
-- kind of list, and a caller that wants them by rule rather than by clause
-- groups them the same way.
byCallable :: [Rule] -> [((GlobalName, Int), [Rule])]
byCallable rs = [ (k, [ r | r <- rs, key r == k ]) | k <- keys ]
  where
    key r = (ruleName r, length (ruleParams r))
    keys  = nub (map key rs)

-- | __What kind of thing a pattern\'s position takes__, in one word.
--
-- For a row that stands for every clause of one name and arity: a clause\'s own
-- shape is not something such a row may show, since a sibling clause takes a
-- different one, but every clause writing a list pattern at a position does
-- agree that a list goes there.
--
-- **One spelling, used by the prompt and by the view.** 'Thena.Render' and
-- 'Thena.View.Matches' both need this word and MS7 phase 133 settled what
-- happens when two spellings of one thing stand beside each other.
patternKind :: Pattern -> String
patternKind pt = case pt of
  PVar n    -> n
  PWild     -> "_"
  PList _ _ -> "list"
  PPair _ _ -> "pair"
  -- **Both option patterns say @option@ and not @some@ or @none@.** A row
  -- stands for every clause at this position and the clauses are exactly what
  -- disagree here — one writes @none@ and its sibling @(some f)@ — so naming
  -- either would promise the wrong one. The type beside the row says
  -- @Option Core@, and this agrees with it.
  PSome _   -> "option"
  PNone     -> "option"
  PObject _ -> "term"
  PCore _   -> "term"
  PInt _    -> "int"
  PChar _   -> "char"
  PBool _   -> "bool"
  PText _   -> "text"

-- | __One parameter list for a whole group__, each position named by the first
-- clause that binds a name there.
--
-- Clauses of one name and arity need not agree about what they call their
-- parameters ('clauses'), and they need not use a name at all: @reverse-onto []
-- ‹acc›@ writes a list literal where @reverse-onto [x, ...xs] ‹acc›@ writes a
-- pattern, and neither names that position. **So taking the first clause\'s
-- parameters wholesale gives a row with no names in it where a later clause had
-- one**, which is what this walks the group to avoid — @intro-arm-binders@ has
-- a clause writing @ps@ and @bs@ at the two positions its first clause fills
-- with list patterns.
--
-- **Where no clause binds a name at a position**, the position keeps the first
-- clause\'s pattern and whoever prints it decides what to say about it: there is
-- no name to find and inventing one here would put a presentation choice in the
-- one module that has no business making one.
--
-- The list is as long as the group\'s arity, so an empty group answers @[]@.
groupParams :: [Rule] -> [Pattern]
groupParams []           = []
groupParams rs@(first : _) =
  [ named i (ruleParams first !! i) | i <- [0 .. length (ruleParams first) - 1] ]
  where
    named i fallback =
      case [ p | r <- rs, Just p@(PVar _) <- [at i (ruleParams r)] ] of
        p : _ -> p
        []    -> fallback
    at i ps = if i < length ps then Just (ps !! i) else Nothing

-- | The rules @Dispatch@ may actually run: 'matches', less the ones it could not
-- supply arguments for.
--
-- **A parameterised rule is @Call@-only** — §8 says @ruleParams@ are "for
-- @Call@" and @Dispatch@ passes nothing, so a rule with parameters would be
-- dispatched into a body whose first @Ref@ is unbound. Decided by the user
-- 2026-08-23 (@AGENDA.md@ item 34); asking the user for each parameter was the
-- alternative and was declined.
--
-- **'matches' is deliberately not filtered.** The two answer different
-- questions: this one is /what the engine can run/, and 'matches' is /what
-- could be done here/, which includes @try ‹t›@ because the user can type
-- @try x@. @:matches@ keeps showing it.
dispatch :: [RuleBase] -> GlobalEnv -> Int -> Cursor -> RuleIter
dispatch base env k cur =
  let RuleIter vs ms = matches base env k cur
   in RuleIter vs [ mt | mt <- ms, null (ruleParams (matchRule mt)) ]

-- | The clauses @Call@ may run: **this name, this arity, and a head that
-- passes** (§8, phase 23).
--
-- The third filter is what the user reversed a phase-15 decision for — a call
-- tests the callee's head, because with several clauses of one name a call is a
-- search and not a jump. The second is why clauses need not share arity: it is
-- a filter, so a name may carry a one-argument clause and a two-argument one
-- and each call picks its own.
--
-- **The arguments reach the head** (MS4 phase 47). A clause's head may ask
-- about what it was called with — @when surface-is-name t@ — and each clause
-- binds them to /its own/ parameter names, exactly as "Thena.Engine" does when
-- it enters the body. Passing the values rather than an environment is what
-- keeps that true: clauses of one name need not agree about what they call
-- their parameters.
--
-- == A rule is searched and a function is called — MS5 phase 82
--
-- **This is where his ruling becomes true of the code**, and until patterns it
-- did not have to be. Phase 80's note says the engine needed no change because
-- it decides @Choice@ against @Call@ by @hasNext@ alone, and with /one/ clause
-- per function that already gave a function a plain call frame. Patterns give a
-- function several clauses, so @hasNext@ would say yes and a function call would
-- build a choice point, show in @:choices@ and be reachable by @retry@ — which
-- is a rule\'s behaviour in a function\'s spelling, exactly what 80 removed.
--
-- **@take 1@ is the whole of it.** A function\'s matching clauses are cut to the
-- first; a rule\'s are all offered, as they always were. The two lists cannot
-- both be non-empty for one name at one arity — 'Thena.Errors.RuleAndFunction'
-- refuses that at load — so this is a choice between them and not a merge.
--
-- **First-match is what a pattern language means by order**, and it is the
-- other half of lifting @FunctionClauseUnreachable@: @size []@ before
-- @size [_, ..._]@ reads as Haskell does, top to bottom, no backtracking.
clauses
  :: [RuleBase] -> GlobalEnv -> Int -> Cursor -> GlobalName -> [Value]
  -> RuleIter
clauses bases env k cur nm vs = RuleIter vs (searched ++ take 1 called)
  where
    -- **The counter runs along the list** (MS12, @~thwhg@): a candidate is
    -- matched from where the candidate before it got to, so no two candidates
    -- of one fork draw one token — see 'matchNames', which also says why that
    -- is not the half that mattered, and 'next', which is.
    --
    -- A candidate that does not match leaves the counter where it was: there is
    -- nothing to advance past, because 'matchClause' answers no counter when it
    -- answers no bindings, and the tokens a failed match drew were never
    -- anybody's.
    --
    -- **The two lists each run from @k@** and that is not a special case: a
    -- name cannot carry both a searched clause and a called one
    -- ('Thena.Errors.RuleAndFunction' refuses it at load), so one of them is
    -- always empty.
    fitting rs = go k [ r | r <- rs, ruleName r == nm ]

    go _ []         = []
    go n (r : rest) = case matchHead env n cur r vs of
      Just (bound, n')
        | all (holds env cur bound) (ruleHead r) -> Match r bound n' : go n' rest
      _ -> go n rest

    searched = fitting (concatMap baseRules bases)
    called   = fitting (concatMap baseFunctions bases)

-- | The arities of every rule bearing this name, in search order.
--
-- Only a diagnostic: 'Thena.Errors.NoClauseMatched' carries it so that a failed
-- call can say /no clause of @f@ takes two arguments/ rather than only /nothing
-- matched/.
arities :: [RuleBase] -> GlobalName -> [Int]
arities bases nm =
  [ length (ruleParams r) | r <- allCallable bases, ruleName r == nm ]

-- | Take the next alternative, __matching its clause again from the counter as
-- it stands now__ (MS12, @~thwhg@, his ruling of 2026-11-26).
--
-- **Why the match is made twice.** A candidate is matched at the fork because
-- nothing else can say whether it is a candidate at all — 'hasNext' is what
-- decides @Choice@ against @Call@ (§7.3), and it cannot answer without
-- matching. But the counter does not go backwards (§7.4): by the time
-- backtracking reaches an alternative, the abandoned branch's body has minted
-- past everything the fork's matches drew, so running with the fork's bindings
-- would hand out a token that branch had already spent. Matching again here is
-- what keeps the tokens a session hands out monotone.
--
-- **Nothing read the fork's bindings in between.** 'hasNext' asks only whether
-- there is another, and 'iterRules' reads a clause and never an environment, so
-- the environment replaced here is one nobody has seen.
--
-- **The first alternative goes through this too**, and that is the uniformity
-- rather than a cost: at the fork the counter handed in is the one 'clauses'
-- was handed, so the match is re-made identical.
--
-- A clause that matched at the fork matches again, because matching reads the
-- counter only to draw tokens from it and compares nothing against its value.
-- **That is reasoning and not a measurement** — nothing mints until §8's binder
-- patterns land — so the case where it does not is written out rather than
-- assumed away, and it keeps the fork's own match, which is what the engine ran
-- with before this existed.
-- **IT TAKES THE CURSOR SINCE MS12 PHASE 358**, because the head includes the
-- focus and re-making the match means re-matching that too. The cursor to use
-- is the one that stands when the alternative is entered, which backtracking has
-- already put back to the fork's (§7.3, /backtracking puts the whole machine
-- back/) — so the caller's current cursor is the right one and nothing has to be
-- carried on the iterator.
next :: GlobalEnv -> Int -> Cursor -> RuleIter -> Maybe (Match, RuleIter)
next env k cur (RuleIter vs ms) = case ms of
  []        -> Nothing
  mt : rest -> Just (remade env k cur vs mt, RuleIter vs rest)

-- | A chosen clause's match, re-drawn from the counter as it stands.
remade :: GlobalEnv -> Int -> Cursor -> [Value] -> Match -> Match
remade env k cur vs mt = case matchHead env k cur (matchRule mt) vs of
  Just (bound, k') -> mt { matchEnv = bound, matchNames = k' }
  Nothing          -> mt

-- | Is there another? Phase 16's peek asks this to decide whether a @Choice@
-- frame is worth building at all (§7.3), so it must not force more of the list
-- than one more head match.
--
-- **It does not match anything again**, and it is why 'next' has to: this is
-- the question the fork's matches exist to answer, and the fork is where it is
-- asked.
hasNext :: RuleIter -> Bool
hasNext (RuleIter _ ms) = not (null ms)

-- | One shape question, answered against the focus.
--
-- **The cost of shallow heads, in one concrete case** (§8), and it is no longer
-- a /test/ since MS12 phase 359 — it is the @at ? _ : _@ pattern that @intro@
-- is written with. That pattern matches the hole a fresh @:theorem@ leaves, so
-- @intro@ is offered there — and @intro@ refuses it with
-- @NotReadyToIntroduce@, because a λ above the root of a development would
-- change what the development proves. That is §8's stated cost arriving, not a
-- bug: the rule matches, runs and fails in its body, and failing in a body is
-- already handled (§7.3). A head that could tell the two holes apart would have
-- to ask what *encloses* the focus, which is what \"shallow\" rules out.
--
-- **THE EXAMPLE THIS HADDOCK CARRIED UNTIL MS12 PHASE 357 NO LONGER EXISTS**, and
-- it is worth saying why. It was @GoalTypeIsPi@ passing at
-- @? x ≐ (λ A . ? h : Nat . h) : ∀ (A : Type₀) -> Nat@ — the guess's type being a
-- Π — while @intro@ failed, because the hole it walked down to was at @Nat@.
-- **The introducers are positional now** (§7.2): they act at the focused hole, so
-- a head asking about the focus and the body acting on it are asking about one
-- type. The remaining cost is the one above, and it is a position's
-- surroundings rather than a type's depth.
-- **The third argument binds a call's arguments to this clause's parameters**
-- (MS4 phase 47), and is empty for 'matches' and 'dispatch', which supply
-- none.
--
-- **An argument nobody supplied does not exclude the rule.** 'matches' asks
-- /what could be done here/, and whether @elaborate@ applies depends on a term
-- the user has not typed yet — so the honest answer is that the question was
-- not about the state and cannot rule the clause out. It is one reading, not a
-- special case: under 'clauses' every parameter is bound, so the situation
-- arises only where there is genuinely nothing to ask about, and
-- 'validate' refuses a head that names anything but a parameter, so an unbound
-- name here is never a mistake in the rule.
holds :: GlobalEnv -> Cursor -> Op.Env -> Test -> Bool
holds env cur args t = case t of
  GoalTypeIsPi  -> case reduced of
    Just (Pi {}) -> True
    _            -> False
  -- The one test that does NOT reduce, and it cannot: 'whnf' δ-reduces a
  -- term-level @let@ away (§5.1), so a reduced type is never a 'Let' and this
  -- would be a test that no state can pass. Table 2.8's @intro-let@ reads its
  -- type as written for the same reason, which is the bug this phase found in
  -- 'Thena.Engine' — the two now agree by construction.
  GoalTypeIsLet -> case written of
    Just (Let {}) -> True
    _             -> False
  -- **The tests that ask about an argument rather than about the focus**
  -- (MS4 phases 47 and 49). One per 'Thena.Surface.Concrete.Surface'
  -- constructor, so a clause of @elaborate@ names the node it is for and no
  -- two heads can match one term.
  SurfaceIsName o         -> surfaceIs o isName
  SurfaceIsLiteral o      -> surfaceIs o isLiteral
  SurfaceIsObject o       -> surfaceIs o isObject
  SurfaceIsUniverse o     -> surfaceIs o isUniverse
  SurfaceIsUniverseOpen o -> surfaceIs o isUniverseOpen
  SurfaceIsPlaceholder o  -> surfaceIs o isPlaceholder
  SurfaceIsHole o         -> surfaceIs o isHole
  SurfaceIsApp o          -> surfaceIs o isApp
  SurfaceIsLambda o       -> surfaceIs o isLambda
  SurfaceIsForall o       -> surfaceIs o isForall
  SurfaceIsArrow o        -> surfaceIs o isArrow
  SurfaceIsLet o          -> surfaceIs o isLet
  SurfaceIsAscription o   -> surfaceIs o isAscription
  SurfaceIsTrusted o      -> surfaceIs o isTrusted
  SurfaceIsElim o         -> surfaceIs o isElim
  SurfaceIsDo o           -> surfaceIs o isDo
  SurfaceIsSplit o        -> surfaceIs o isSplit
  SplitIsInduction o      -> surfaceIs o isInduction
  SplitIsCases o          -> surfaceIs o isCases
  SplitHasArms o          -> surfaceIs o hasArms
  SplitHasNoArms o        -> surfaceIs o hasNoArms
  PatternIsName o         -> patternIs o isPatName
  PatternIsWildcard o     -> patternIs o isPatWild
  PatternIsDot o          -> patternIs o isPatDot
  -- **The binder report's three** (MS9 phase 192), the same shape one category
  -- over: which group of a specialised method's telescope a binder is in.
  BinderIsArgument o      -> binderIs o isArgument
  BinderIsHypothesis o    -> binderIs o isHypothesis
  BinderIsCopy o          -> binderIs o isCopy
  -- **The one test that reads TWO operands**, and the one that is not about a
  -- shape at all (MS9 phase 183). A splitting tree pairs an arm with a
  -- constructor, and both names are read rather than written.
  -- **The one test about a number** (MS12 phase 347). Its complement is the
  -- literal pattern @0@ in the sibling clause, not a second test.
  NumberIsPositive o      -> numberIsPositive o
  SameName a b            -> sameName a b
  DifferentName a b       -> differentName a b
  AppArgsAreExplicit o    -> surfaceIs o argsExplicit
  AppHeadIsName o         -> surfaceIs o headIsName
  AppHeadIsElim o         -> surfaceIs o headIsElim
  AppHeadIsTerm o         -> surfaceIs o headIsTerm
  LambdaBindsMore o       -> surfaceIs o bindsMore
  LambdaBindsOne o        -> surfaceIs o bindsOne
  LambdaIsAnnotated o     -> surfaceIs o isAnnotatedLambda
  LambdaIsBare o          -> surfaceIs o isBareLambda
  LetIsAnnotated o        -> surfaceIs o isAnnotatedLet
  LetIsBare o             -> surfaceIs o isBareLet
  -- @instral@'s own data (MS5 phase 65). They read the operand and nothing
  -- else, so they are as cheap as 'holds' needs a head to be.
  where
    -- Written down, then reduced: §8's "head matching runs whnf", because a
    -- goal typed @id Type₀ (Nat -> Nat)@ is a Π and must match.
    written = expectedType cur
    reduced = whnf env (context cur) <$> written

    -- **One shape for every surface test**: read the operand, ask the predicate
    -- of the focus. An operand that is not a surface term is a false question,
    -- not an error — §8's shallow heads, and the reason there are no parameter
    -- kinds (@ms4/CLOSEOUT.md@ 20).
    --
    -- An operand nobody bound does **not** exclude the rule — see this
    -- function's own note above.
    surfaceIs o p = case Op.operandIn args o of
      Left _             -> True
      Right (VSurface z) -> p (Zipper.focus z)
      Right _            -> False

    -- 'surfaceIs' one category over, and an unbound operand is permissive for
    -- the same reason.
    patternIs o p = case Op.operandIn args o of
      Left _              -> True
      Right (VPattern pt) -> p pt
      Right _             -> False

    -- And one category further over (MS9 phase 192).
    binderIs o p = case Op.operandIn args o of
      Left _             -> True
      Right (VBinder b)  -> p b
      Right _            -> False

    -- **An unbound operand passes, as everywhere else here**; two names that
    -- are both bound are compared as written, which is what a 'Name' is.
    --
    -- **PATH AND WORD, not the dotted spelling** (MS10). @GlobalName [] "a.b"@
    -- is not @GlobalName ["a"] "b"@, and comparing the two spellings would say
    -- it is — so the comparison is on the name, which is what makes a path
    -- structure rather than punctuation. A written @"…"@ still compares, as a
    -- name at the root, which is what @name-or-stem n "_"@ asks.
    numberIsPositive o = case Op.operandIn args o of
      Right (VInt k) -> k > 0
      Right _        -> False
      Left _         -> True

    sameName a b = withNames a b (==)
    differentName a b = withNames a b (/=)

    withNames a b p = case (asName <$> Op.operandIn args a, asName <$> Op.operandIn args b) of
      (Right (Just x), Right (Just y)) -> p x y
      (Left _, _)                      -> True
      (_, Left _)                      -> True
      _                                -> False

    asName v = case v of
      VName g -> Just g
      VText w -> Just (rootName w)
      _       -> Nothing

    isPatName     pt = case pt of PatternName _ _ -> True; _ -> False
    isPatWild     pt = case pt of PatternWildcard -> True; _ -> False
    isPatDot      pt = case pt of PatternDot _ -> True; _ -> False

    isArgument   (Spec.Binder r _) = r == Spec.AnArgument
    isHypothesis (Spec.Binder r _) = r == Spec.AnHypothesis
    isCopy       (Spec.Binder r _) = r == Spec.ACopy

    isName         s = case s of SurfaceName _ _ -> True; _ -> False
    isLiteral      s = case s of SurfaceLiteral _ -> True; _ -> False
    isObject       s = case s of SurfaceObject {} -> True; _ -> False
    isUniverse     s = case s of SurfaceUniverse _ -> True; _ -> False
    isUniverseOpen s = case s of SurfaceUniverseOpen -> True; _ -> False
    isPlaceholder  s = case s of SurfacePlaceholder -> True; _ -> False
    isHole         s = case s of SurfaceHole _ -> True; _ -> False
    isApp          s = case s of SurfaceApp _ _ -> True; _ -> False
    isLambda       s = case s of SurfaceLam _ _ -> True; _ -> False
    isForall       s = case s of SurfacePi _ _ -> True; _ -> False
    isArrow        s = case s of SurfaceArrow _ _ -> True; _ -> False
    isLet          s = case s of SurfaceLet {} -> True; _ -> False
    isAscription   s = case s of SurfaceAnnot _ _ -> True; _ -> False
    isTrusted      s = case s of SurfaceTrusted _ _ -> True; _ -> False
    isElim         s = case s of SurfaceElim {} -> True; _ -> False
    isDo           s = case s of SurfaceDo _ -> True; _ -> False
    isSplit        s = case s of SurfaceSplit {} -> True; _ -> False
    isInduction    s = case s of SurfaceSplit ByInduction _ _ -> True; _ -> False
    isCases        s = case s of SurfaceSplit ByCases _ _ -> True; _ -> False
    hasArms        s = case s of SurfaceSplit _ _ as -> not (null as); _ -> False
    hasNoArms      s = case s of SurfaceSplit _ _ as -> null as; _ -> False
    headIsName     s = case s of SurfaceApp (SurfaceName _ _) _ -> True; _ -> False
    headIsElim     s = case s of SurfaceApp (SurfaceElim {}) _ -> True; _ -> False
    -- The third positive test, @let@'s two being the precedent: the head
    -- language has no negation, so "neither a name nor an elim" is written out.
    headIsTerm     s = case s of
      SurfaceApp f _ -> case f of
        SurfaceName _ _  -> False
        SurfaceElim {} -> False
        _              -> True
      _ -> False
    argsExplicit   s = case s of
      SurfaceApp _ as -> all (\(SurfaceArg p _) -> p == Explicit) as
      _               -> False
    bindsMore      s = case s of SurfaceLam bs _ -> length bs > 1; _ -> False
    bindsOne       s = case s of SurfaceLam bs _ -> length bs == 1; _ -> False
    -- **On the written type, not on the plicity** — an implicit binder is
    -- annotated or bare like an explicit one, so both still reach
    -- @lambda-name@, which is where a plicity the elaborator cannot take is
    -- refused by name.
    isAnnotatedLambda s = case s of
      SurfaceLam bs _ -> case NE.head bs of
        SurfaceBinder _ _ (Just _) -> True
        _                          -> False
      _ -> False
    isBareLambda s = case s of
      SurfaceLam bs _ -> case NE.head bs of
        SurfaceBinder _ _ Nothing -> True
        _                         -> False
      _ -> False
    isAnnotatedLet s = case s of SurfaceLet _ (Just _) _ _ -> True; _ -> False
    isBareLet      s = case s of SurfaceLet _ Nothing _ _  -> True; _ -> False

-- --------------------------------------------------------------------------
-- Well-formedness (§2.4, §7.2)
-- --------------------------------------------------------------------------

-- | Why a rule is not well formed.
--
-- It lives here and not in "Thena.Errors" for that module's own stated reason:
-- @Thena.Errors@ imports nothing above @Core@, and every one of these names an
-- instruction.
data RuleError
  = DeclarationInBody GlobalName Int
    -- ^ @define-data@ named in a rule body — §3.7's line that a declaration is
    -- a command and not a rule-body operation. Carries the rule and the
    -- instruction's position in the body.
  | BoundNonProducing GlobalName Int Name
    -- ^ @x = attack@: a destination on an op that leaves nothing ('produces')
  | UnboundInRule     GlobalName Int Name Ty
    -- ^ a @Ref@ to a name no parameter and no earlier @Bind@ introduced.
    --
    -- **It carries the type the operand\'s position wants** (MS12 phase 324),
    -- which 'Thena.Instral.Ops.operandTypes' already pairs with the operand, so
    -- a message can say how to write the thing that belongs there instead of
    -- only that nothing is bound. A @'Ty.TName'@ position is the case that
    -- matters: @assume x core`Nat`@ wants @assume "x" core`Nat`@, and nothing in
    -- the old wording said so.
    -- The three below are 'resolveRule'\'s, phase 21. They join this type
    -- rather than starting another because they are the same question asked
    -- one step earlier — /is this rule well formed?/ — and a rule file's
    -- loader wants one list, not two.
  | NoSuchTest        GlobalName String
    -- ^ a word after @when@ that names no 'Test'. No instruction index: a head
    -- is not a sequence
  | UnboundInHead     GlobalName Name
    -- ^ a head names something that is not one of the rule's parameters (MS4
    -- phase 47). A head runs before the body, so its environment is the call's
    -- arguments and nothing else — there is no earlier @Bind@ to have made a
    -- name, which is why this is not 'UnboundInRule'
  | BadTestOperands   GlobalName String
    -- ^ the right test word, written with the wrong arguments (MS4 phase 47).
    -- No instruction index, for 'NoSuchTest'\'s reason — a head is not a
    -- sequence
  | BadPattern        GlobalName String
    -- ^ a parenthesised parameter whose word is not @some@, or is @some@ with
    -- the wrong number of arguments (MS5 phase 82). @instral@'s own data has
    -- exactly one named constructor that takes an argument
  | RepeatedInPattern GlobalName Name
    -- ^ one clause's parameters bind the same name twice (MS5 phase 82).
    -- Patterns are linear: @f x x@ is refused rather than read as /and the two
    -- are equal/, which is a match on a value's identity and a different
    -- feature
  | ReservedName      GlobalName Name
    -- ^ a parameter or a binding named @true@ or @false@ (MS5 phase 64) — the
    -- two words @instral@ reads as literals wherever an operand is read, so a
    -- variable of either name could never be read back.
  | BadOperands       GlobalName Int String
  | NoSuchTag         GlobalName Int String
    -- ^ @tag\`…\`@ where no parser answers to @tag@ (MS5 phase 61b). The two
    -- built-in ones are @surface@ and @core@; every installed grammar brings its
    -- own (MS6 phase 104c).
  | AmbiguousTag      GlobalName Int String [GlobalName]
    -- ^ **a tag that two opened namespaces both answer** (MS10 phase 267): the
    -- rule, the instruction, the word as written, and every grammar it reaches.
    -- Refused and not chosen, which is 'Thena.Core.Term.globalUnder'\'s own
    -- answer — either would parse, so picking one would be the system deciding
    -- what the author did not write. The repair is the path, or an
    -- @open … renaming@.
  | BadRegion         GlobalName Int String SyntaxError
    -- **The three below are an OBJECT language's region** (MS6 phase 104c):
    -- the rule, the instruction, the language, and what went wrong. They are
    -- separate from 'BadRegion' because an object grammar is not one of
    -- Thena's parsers and its failures are the ones @:parse@ reports.
  | ObjectRegionUnparsed GlobalName Int String String Earley.ParseFailure
  | ObjectRegionNotATerm GlobalName Int String BuildError
  | NoObjectProduction   GlobalName Int String String
    -- ^ a region whose contents did not parse in the language its tag named.
    -- **The three below are a CORE pattern's** (MS12 phase 352, @~9j34x@): the
    -- rule, and what was written. No instruction index, for 'BadPattern'\'s
    -- reason — a parameter is not a sequence.
  | CorePatternForm      GlobalName String
    -- ^ a form inside @core\`…\`@ that a pattern does not read: a binder,
    -- @->@, a @Type@ with no level, a splice where a name is written, or a
    -- tagged region nested inside the region. **Each of them is a form the
    -- development calculus writes and a pattern will read later**, which is why
    -- this says what was written rather than calling the region unparsed —
    -- @spec\/machine.md@ §8 has the landings.
  | CorePatternNotInScope GlobalName String
    -- ^ a bare word inside @core\`…\`@ that names nothing. **Refused when the
    -- base is read** (§8): a word there /matches as written/ and names a
    -- global, so one that names nothing is a clause that could never match and
    -- the author is told at load.
  | CorePatternAmbiguous GlobalName String [GlobalName]
    -- ^ …and one that two opened namespaces both answer, naming every one it
    -- reaches. 'Thena.Core.Term.globalUnder'\'s own answer, as 'AmbiguousTag'
    -- is for a tag.
  | FocusPatternForm     GlobalName String
    -- ^ **a position of an @at@ pattern written with something it does not
    -- take** (MS12 phase 358, @~9j34x@): today the one such position is a
    -- guess\'s @≐@, which takes @_@ and nothing else. Carries the rule and what
    -- was written there.
    --
    -- **It is not /unparsed/ and not /not read yet/**: what stands under a
    -- guess is a development rather than a term, and @Development@ has no
    -- introduction form until an op produces one (his ruling of 2026-09-11), so
    -- there is nothing for a pattern there to bind. @spec\/machine.md@ §8 has
    -- the two readings that were measured and rejected.
    -- ^ the right op word, written with the wrong arguments — too many, too
    -- few, or a position where a name was wanted. One error for all three: a
    -- rule body is one line, and the word is enough to find it
  | UnknownType String String
    -- ^ in the signature of ‹name›, ‹word› names no type (MS5 phase 67)
  | TypeArity String String Int Int
    -- ^ …and one that does, given the wrong number of arguments
  | TypeVariableApplied String String
    -- ^ @a b@ — a type variable applied to something. @instral@'s types are
    -- first order and there is nothing a variable could stand for that takes an
    -- argument
  | UnitInsideAType String
    -- ^ @()@ anywhere but as the result. It says /this leaves nothing/, which is
    -- not a type a value can have
  | DuplicateSignature String Int
    -- ^ two signatures for one callable
  | InAnnotation GlobalName Int Name RuleError
    -- ^ **a mistake in the type written for a local** (MS5 phase 90): the rule,
    -- the instruction, the local, and what was wrong with the type. It wraps
    -- the signature errors because the type language is the same one; what
    -- differs is where it was written.
  | AnnotationWithoutBinding GlobalName Int Name
    -- ^ **@n : Ty@ with no @n = …@ after it** (MS5 phase 77). An annotation is
    -- about the binding on the next line; one that is about nothing is a typo,
    -- most often a name that was changed on one line and not the other.
  | ReturnInSurfaceBlock GlobalName Int
    -- ^ **@return@ inside a @do@ block written in a surface term** (MS5 phase
    -- 79). A block there /is/ the solution to the hole it stands in —
    -- @E⟦do { … }⟧@ is /play the block/ — so its product is the term it built
    -- and there is nothing for a value to be returned to. 'Thena.Instral.Ops.Play'
    -- splices the instructions into the running program rather than opening a
    -- frame, so before this check a @return@ there quietly abandoned the
    -- elaboration that played it.
  | FunctionLeavesNothing String
    -- ^ @f x = say "hi"@ — the right of an @=@ ran something that produces no
    -- value, so there is nothing for the function to be (MS5 phase 68a)
  | FunctionClauseUnreachable String Int
    -- ^ **a second clause of a function at one arity** (MS5 phase 80, his
    -- ruling). **Where the unreachable clause is written is the fault's**
    -- (MS12 phase 349) — the later clause, which is the one the author has to
    -- change; it was a field here from phase 343 until every fault carried a
    -- place. A function is called and a rule is searched: a call enters one
    -- clause and stays in it, so a second clause is reached only if something
    -- tells the two apart — and until there are patterns, nothing can. It was
    -- accepted before this phase, and reached by the first clause /failing/,
    -- which is a rule's behaviour and not a function's.
    --
    -- **The phase that adds patterns lifts this**, and is where a function's
    -- clause selection stops being /the only one/ and becomes /the first that
    -- matches/.
  | RuleAndFunction String Int
    -- ^ one name is both a rule and a function at one arity (MS5, reviewed
    -- 2026-09-12). The rule of that name is the declaration that was there
    -- first, so the function is the one in the way, and **the fault's place is
    -- the function's** (MS12 phase 349; it was a field here from phase 343).
  deriving (Eq, Show)

-- | __A fault in a rule file, and where it is written__ (MS12 phase 349,
-- @~8w6qw@).
--
-- **His ask of 2026-11-24**, on the fold a refused rule file draws in a pane:
-- /"does the failure get reported with a clickable file-path and line number to
-- the mistake? Because that's kind of the point of reporting"/. Two of the
-- twenty 'RuleError's carried an 'Origin' and the rest carried nothing — the
-- others answered with the instruction's index /inside the rule/, which a
-- reader can take for a line in the file and which no terminal can open.
--
-- **The place is worked out where the fault is raised and rides with it.** It
-- is not looked up afterwards from the name the error carries: two clauses of
-- one name are two rules, and two bases may hold a rule of one name, so a
-- lookup can answer the wrong line or the wrong file — which is the argument
-- 'Thena.Instral.Ops.Origin' was introduced with.
--
-- **One field and not twenty**, which is the first principle: a constructor
-- cannot forget a place it does not carry, and every fault is drawn the same
-- way ('Thena.View.Failure').
--
-- **'Nothing' is a fault about text that is in no file** — a @do@ block typed
-- at the prompt, a block written inside a surface region.
data RuleFault = RuleFault
  { faultWhere :: Maybe Origin
  , faultWhy   :: RuleError
  }
  deriving (Eq, Show)

-- | __Which written instruction a fault is about__, where it is about one
-- (MS12 phase 349).
--
-- **The index is the written one** — 'writtenPositions'' — so it keys straight
-- into 'Thena.Instral.Ops.ruleWrittenAt'.
--
-- **'Nothing' is a fault that is not about one statement**: a head and a
-- pattern belong to the clause, and a signature is a declaration of its own.
-- Those take the place the raiser hands over, which is the clause's or the
-- signature's.
faultInstruction :: RuleError -> Maybe Int
faultInstruction e = case e of
  DeclarationInBody _ i        -> Just i
  BoundNonProducing _ i _      -> Just i
  UnboundInRule _ i _ _        -> Just i
  BadOperands _ i _            -> Just i
  NoSuchTag _ i _              -> Just i
  AmbiguousTag _ i _ _         -> Just i
  BadRegion _ i _ _            -> Just i
  ObjectRegionUnparsed _ i _ _ _ -> Just i
  ObjectRegionNotATerm _ i _ _ -> Just i
  NoObjectProduction _ i _ _   -> Just i
  InAnnotation _ i _ _         -> Just i
  AnnotationWithoutBinding _ i _ -> Just i
  ReturnInSurfaceBlock _ i     -> Just i
  NoSuchTest {}                -> Nothing
  UnboundInHead {}             -> Nothing
  BadTestOperands {}           -> Nothing
  BadPattern {}                -> Nothing
  CorePatternForm {}           -> Nothing
  CorePatternNotInScope {}     -> Nothing
  CorePatternAmbiguous {}      -> Nothing
  FocusPatternForm {}          -> Nothing
  RepeatedInPattern {}         -> Nothing
  ReservedName {}              -> Nothing
  UnknownType {}               -> Nothing
  TypeArity {}                 -> Nothing
  TypeVariableApplied {}       -> Nothing
  UnitInsideAType {}           -> Nothing
  DuplicateSignature {}        -> Nothing
  FunctionLeavesNothing {}     -> Nothing
  FunctionClauseUnreachable {} -> Nothing
  RuleAndFunction {}           -> Nothing

-- | A rule error, with its place worked out (MS12 phase 349).
--
-- The origin is the one the fault falls back to — a clause's, or a signature's
-- — and the positions are the written instructions' in that same file, which is
-- 'Thena.Instral.Ops.ruleWrittenAt'. A fault about an instruction takes that
-- instruction's position; anything else takes the origin as given.
--
-- **An index past the end takes the origin.** It cannot arise from the readers
-- — the list is the written instructions' and the index is a written one — and
-- answering rather than failing is what keeps a generated instruction
-- ('Thena.Instral.Ops.PushBase') from being able to crash a message.
faultIn :: Maybe Origin -> [Pos] -> RuleError -> RuleFault
faultIn o ps e = RuleFault (maybe o Just inside) e
  where
    inside = do
      i  <- faultInstruction e
      at <- case drop i ps of { q : _ | i >= 0 -> Just q ; _ -> Nothing }
      Origin f _ <- o
      Just (Origin f at)

-- | 'faultIn' over a list.
faultsIn :: Maybe Origin -> [Pos] -> [RuleError] -> [RuleFault]
faultsIn o ps = map (faultIn o ps)

-- | The load-time pass (§2.4, §7.2). Three checks, one traversal, **every**
-- error rather than the first.
--
-- §9 asks for the first two. The third is the same walk: the environment a body
-- reads is built entirely by its parameters and its own earlier @Bind@s (§8 —
-- heads bind nothing, because there is no pattern language), so an unbound
-- @Ref@ is decidable here, and catching it at load time is the difference
-- between a rule that cannot be written and one that fails halfway through,
-- having already changed the development.
--
-- What it deliberately does not check: that the ops in a body /apply/ at the
-- states the head admits. That is not decidable shallowly, and §8 already
-- states the answer — a rule may match, run and fail.
validate :: Rule -> [RuleFault]
validate r =
  faultsIn (ruleOrigin r) (ruleWrittenAt r)
    ( reserved ++ repeated ++ headScope
        ++ go (writtenPositions (ruleBody r)) (initiallyBound r) (ruleBody r) )
  where
    nm = ruleName r

    -- **A name that is a literal cannot also be a variable** (MS5 phase 64).
    -- @true@ and @false@ are read as 'Thena.Instral.Ops.VBool' wherever an operand is
    -- read, so a binding of either name could never be read back — every @Ref@
    -- to it has already become a literal. Refusing it here is the difference
    -- between a rule that cannot be written and one that quietly does something
    -- else than it says.
    --
    -- **It no longer looks at the parameters, because it cannot fire there**
    -- (MS5 phase 82). 'Thena.Rules.resolvePattern' reads a parameter\'s @true@
    -- as 'Thena.Instral.Ops.PBool' before this runs, so no pattern can bind the name and
    -- the check was unreachable from that side. Removing what a change has made
    -- dead is the standing rule; the /binding/ half is untouched and still
    -- fires.
    reserved =
      [ ReservedName nm n
      | n <- concat [ patternBinds p | Bind p _ _ <- ruleBody r ]
      , n `elem` reservedNames
      ]

    -- **Patterns are linear** (MS5 phase 82). @f x x@ is refused rather than
    -- read as /and the two are equal/: matching a value against another value
    -- is a different feature, it needs @Eq@ on every 'Thena.Instral.Ops.Value'
    -- including a closure, and nothing has asked for it. Haskell refuses it for
    -- the same reason.
    repeated =
      [ RepeatedInPattern nm n
      | (i, n) <- zip [0 :: Int ..] boundByParams
      , n `elem` take i boundByParams
      ]

    -- **A head may name only the rule's own parameters** (MS4 phase 47). It
    -- runs before the body, so the environment it reads is the call's
    -- arguments bound to those parameters and nothing else — there is no
    -- earlier @Bind@ for a name to have come from. Catching it here is what
    -- lets 'holds' read an unbound name as /a question about an argument
    -- nobody supplied/ rather than as a mistake it has to guess about.
    headScope =
      [ UnboundInHead nm n
      | t <- ruleHead r
      , n <- concatMap refsIn (testOperands t)
      , n `notElem` boundByParams
      ]

    -- **A head sees what the PATTERNS bind, not the parameters** (MS5 phase
    -- 82), and that is strictly more than before: @rule f [a, ...rest] :- when
    -- (surface-is-name a)@ can ask about an element. 'clauses' passes the very
    -- environment 'Thena.Instral.Ops.matchClause' built, so what this admits and what
    -- 'holds' is given cannot drift.
    -- **The whole head binds since MS12 phase 358**: the parameters and then
    -- the focus pattern, in the order 'Thena.Instral.Ops.matchHead' matches
    -- them. The name is kept — what a /head/ binds is still what it is about —
    -- and it is why a test may read what @at@ bound.
    boundByParams =
      concatMap patternBinds (ruleParams r)
        ++ maybe [] componentPBinds (ruleFocus r)

    go _ _ [] = []
    go ps bound (instr : rest) =
      let i     = case ps of { p : _ -> p ; [] -> 0 }
          o     = operationOf instr
          errs  = declaration i o ++ binding i instr o ++ scope i bound o
                    ++ insideLambda i bound o
          -- **A binding brings in what its PATTERN binds** (MS5 phase 84),
          -- which for the overwhelmingly common plain name is the same one
          -- name it always was.
          bound' = case instr of
            Bind p _ _ -> patternBinds p ++ bound
            Do _       -> bound
       in errs ++ go (drop 1 ps) bound' rest

    -- **A lambda's body is a body and is scoped like one** (found in the long
    -- hunt, 2026-09-13). @operandsOf@ answers with the operands an op /reads/,
    -- and a lambda's body is not one of them — it is a program — so until this
    -- was written @g = \ z -> concat z nosuchname@ loaded clean and failed at
    -- run time, where every other shape of unbound name is a load error. Phase
    -- 68b added lambdas and this walk was not told.
    --
    -- **The lambda's own instruction number is what is reported.** An index
    -- inside the body would collide with the enclosing one, and the lambda is
    -- what the reader sees at that line — the same choice a nested call makes,
    -- which is lifted into the instruction that wanted it.
    insideLambda i bound o = case o of
      Op.Lambda ps body -> inner i (concatMap patternBinds ps ++ bound) body
      _                 -> []

    inner _ _ [] = []
    inner i bound (instr : rest) =
      let o = operationOf instr
       in scope i bound o
            ++ insideLambda i bound o
            ++ inner i (case instr of { Bind p _ _ -> patternBinds p ++ bound; Do _ -> bound }) rest

    operationOf instr = case instr of
      Bind _ _ o -> o
      Do     o -> o

    declaration i o = case o of
      DefineData _ -> [DeclarationInBody nm i]
      _            -> []

    -- **Reported against the first name the pattern binds**, or the rule when
    -- it binds none (@_ = ‹op›@). The error is about the /op/ leaving nothing,
    -- so the name is a pointer at the line and not the subject.
    binding i instr o = case instr of
      Bind p _ _ | not (produces o) ->
        [BoundNonProducing nm i (headOr "_" (patternBinds p))]
      _ -> []

    headOr d xs = case xs of { x : _ -> x ; [] -> d }

    -- **Paired with the position\'s type**, which is why this reads
    -- 'operandTypes' and not 'operandsOf' — the latter is @map fst@ of the
    -- former, so nothing new is computed. Every name an operand mentions
    -- shares that operand\'s type.
    scope i bound o =
      [ UnboundInRule nm i n ty
      | (a, ty) <- operandTypes o
      , n <- refsIn a
      , n `notElem` bound
      ]

-- | A written signature, resolved (MS5 phase 67).
--
-- **The arity comes out of the type**: an arrow chain with three links before
-- the result is a signature at arity three, so nothing is written twice and a
-- signature cannot claim an arity its own type contradicts.
-- **It answers where the signature was written** (MS12 phase 349, @~8w6qw@): a
-- fault about a type is about the signature and not about any clause, so
-- nothing else can supply its place.
resolveSignature :: RawSignature -> Either RuleError (Pos, String, Signature)
resolveSignature (RawSignature at nm t) = do
  -- **The variable list is threaded ACROSS the links** (found by mutation
  -- testing, 2026-09-12). Resolving each link on its own numbered every
  -- lowercase name from zero within that link, so @a -> b -> ()@ became
  -- @a -> a -> ()@ and every signature's variables collapsed onto each other.
  ts <- chainOf (chain t) []
  -- **The last link is the result, and @()@ means there is none.** That is the
  -- same distinction 'Thena.Instral.Ops.resultOf' draws, said in the surface a rule
  -- author writes — and it is why @()@ anywhere else is refused rather than
  -- quietly dropping a parameter.
  case sequence (init ts) of
    Nothing -> Left (UnitInsideAType nm)
    Just ps -> Right (at, nm, Signature ps (last ts))
  where
    chain (RawTyArrow a b) = a : chain b
    chain u                = [u]

    chainOf [] _ = Right []
    chainOf (u : us) vs = do
      (m, vs') <- resolveTyIn nm vs u
      rest     <- chainOf us vs'
      Right (m : rest)

-- | One written type.
--
-- **A capitalised name is a constructor and a lowercase one is a variable.**
-- Nothing else distinguishes them, and nothing else needs to: it is why a
-- signature needs no @forall@ — its variables are exactly its lowercase names.
--
-- A variable is numbered by where it first appears, so
-- @signature f : a -> b -> a@ resolves to 'Thena.Instral.Type.TVar' 0, 1, 0.
-- The numbering is scheme-local, which is what 'Thena.Instral.Infer'
-- instantiates.
resolveTy :: String -> RawTy -> Either RuleError (Maybe Ty)
resolveTy owner t0 = fmap fst (resolveTyIn owner [] t0)

-- | 'resolveTy', threading the scheme's variable names in and out — which is
-- what lets one signature's links share a numbering.
resolveTyIn
  :: String -> [String] -> RawTy
  -> Either RuleError (Maybe Ty, [String])
resolveTyIn owner vs0 t0 = go vs0 t0
  where
    go vs t = case t of
      RawTyUnit -> Right (Nothing, vs)
      -- **A group is its content** — the parentheses did their work in
      -- 'resolveSignature'\'s @chain@ and in the @chainOf@ below, both of which
      -- stop at one (2026-09-12).
      RawTyGroup u -> go vs u
      -- **A parenthesised arrow is a function value** (MS5 phase 68b). Only a
      -- parenthesised one reaches here: 'resolveSignature' splits the top-level
      -- chain into parameters and a result first, so @a -> b@ at the top means
      -- /takes an a, gives a b/ and @(a -> b)@ means /a function/.
      -- **The links are threaded, like every other case here.** Mapping over
      -- them with one starting list numbered each link's variables from zero, so
      -- a nested @(a -> b)@ became @(a -> a)@ — the same collapse the top-level
      -- chain had (both found by mutation testing, 2026-09-12).
      RawTyArrow _ _ -> do
        (ms, vs') <- links vs (chainOf t)
        case sequence ms of
          Nothing -> Left (UnitInsideAType owner)
          Just xs -> Right (Just (TFun (init xs) (last xs)), vs')
      RawTyPair a b -> do
        (ma, vs1) <- go vs a
        (mb, vs2) <- go vs1 b
        case (ma, mb) of
          (Just x, Just y) -> Right (Just (TPair x y), vs2)
          _                -> Left (UnitInsideAType owner)
      RawTyVar v -> Right (Just (TVar (indexOf v vs)), extend v vs)
      RawTyCon nm as
        | not (null as) || isVarName nm ->
            if isVarName nm
              then if null as
                     then Right (Just (TVar (indexOf nm vs)), extend nm vs)
                     else Left (TypeVariableApplied owner nm)
              else applied nm as vs
        | otherwise -> applied nm [] vs

    applied nm as vs = do
      (ms, vs') <- args vs as
      case traverse id ms of
        Nothing -> Left (UnitInsideAType owner)
        Just xs -> fmap (\x -> (Just x, vs')) (constructor nm xs)

    args vs [] = Right ([], vs)
    args vs (a : rest) = do
      (m, vs1)  <- go vs a
      (ms, vs2) <- args vs1 rest
      Right (m : ms, vs2)

    constructor nm xs = case (nm, xs) of
      ("String", [])      -> Right TString
      ("Name", [])        -> Right TName
      ("Ident", [])       -> Right TIdent
      ("Int", [])         -> Right TInt
      ("Char", [])        -> Right TChar
      ("Bool", [])        -> Right TBool
      ("Surface", [])     -> Right TSurface
      ("Core", [])        -> Right TCore
      ("Development", []) -> Right TDevelopment
      ("Pattern", [])     -> Right TPattern
      ("Binder", [])      -> Right TBinder
      ("MethodShape", []) -> Right TMethodShape
      ("Level", [])       -> Right TLevel
      ("List", [a])       -> Right (TList a)
      ("Option", [a])     -> Right (TOption a)
      _ | nm `elem` known -> Left (TypeArity owner nm (arityOf nm) (length xs))
        | otherwise       -> Left (UnknownType owner nm)

    known = builtInTypes
    arityOf nm = if nm `elem` ["List", "Option"] then 1 else 0

    -- A nested arrow's own variables share the scheme's numbering, so the list
    -- goes in and comes back out at every link.
    links vs [] = Right ([], vs)
    links vs (u : us) = do
      (m, vs1)   <- go vs u
      (ms, vs2)  <- links vs1 us
      Right (m : ms, vs2)

    chainOf (RawTyArrow a b) = a : chainOf b
    chainOf u                = [u]

    isVarName (c : _) = c `elem` ['a' .. 'z']
    isVarName []      = False

    indexOf v vs = case lookup v (zip vs [0 ..]) of
      Just i  -> i
      Nothing -> length vs
    extend v vs = if v `elem` vs then vs else vs ++ [v]

-- | The words @instral@ reads as literals rather than as names (MS5 phase 64).
--
-- **Two, and they are not lexer keywords** — his ruling, 2026-09-12. One lexer
-- serves every language, so reserving them there would take two constructor
-- names away from every object language;
-- @examples\/DeterminacyTactics.thena.script@ uses both.
reservedNames :: [Name]
reservedNames = ["true", "false"]

-- | The names a body may read before it binds anything of its own: **what its
-- head binds** (MS4 phase 41; widened at MS12 phase 358).
--
-- It used to add @hint@ when a rule's head asked about one, which was the only
-- name a body could read that no @Bind@ introduced. Nothing is magic now.
--
-- **The parameters and then the focus pattern**, in the order
-- 'Thena.Instral.Ops.matchHead' matches them, so a body reads what @at@ bound
-- exactly as it reads a parameter.
initiallyBound :: Rule -> [Name]
initiallyBound r =
  concatMap patternBinds (ruleParams r)
    ++ maybe [] componentPBinds (ruleFocus r)

-- | Every rule in one base, checked.
--
-- **This is what a load runs**, since phase 22 — @Thena.Driver.readStated@
-- calls it on every rule as it resolves one, so a base that would not validate
-- is refused rather than installed. §2.4 asked for a load-time pass and until
-- there was a load there was only a test.
-- | Which written statement each instruction of a resolved body came from,
-- counted from zero (MS5 phase 91, @ms5\/CLOSEOUT.md@ 44).
--
-- **Resolution expands a statement into several instructions** and the checks
-- after it see only the expansion: a nested call is lifted into a binding in
-- front of the statement (@(i:k)@, phase 63), a written core term at the prompt
-- likewise (@'1@, 61b; it was @⌜1⌝@ until MS12 phase 335), a short function
-- body is parked and returned
-- (@(=)@, 68a), and an annotation is folded into the binding after it (77). So
-- counting instructions told the author about a line they never wrote.
--
-- **One rule covers every expansion: a binding the author could not have
-- written belongs to the statement after it.** Each of those generators already
-- chose a name no identifier can equal — that is how it avoids collisions — so
-- the lexer's own 'isIdentifier' is the whole test, and nothing here knows how
-- any one of them spells its names. The other expansion is the annotation: an
-- annotated binding was written as two statements, and the binding is the
-- second. That is the count 'resolveBlock' keeps for the errors it raises
-- itself, so a resolution error and a type error name the same line.
writtenPositions :: [Instr] -> [Int]
writtenPositions = go 0 0
  where
    -- Nothing after a held binding cannot happen from the resolver; it is
    -- answered with the next line rather than a shorter list.
    go line held [] = replicate held line
    go line held (instr : rest) = case instr of
      Bind (PVar n) Nothing _ | not (isIdentifier n) -> go line (held + 1) rest
      -- **A base pushed or popped around a body is not a statement anybody
      -- wrote** (MS12 phase 349). @consult ‹base› where@ compiles to a
      -- @push-base@ in front of each rule in the block and a @pop-base@ after
      -- it ('Thena.Driver.resolveAll'), and @push-base@ written in a body is
      -- refused ('operation'), so these two are always generated. They counted
      -- as written lines until this phase, which moved every instruction number
      -- in such a rule's messages up by one per base consulted.
      Do (PushBase _)   -> go line (held + 1) rest
      Do PopBase        -> go line (held + 1) rest
      Bind _ (Just _) _ -> replicate (held + 1) (line + 1) ++ go (line + 2) 0 rest
      _                 -> replicate (held + 1) line ++ go (line + 1) 0 rest

validateBase :: RuleBase -> [RuleFault]
validateBase = concatMap validate . baseRules

-- --------------------------------------------------------------------------
-- Written rules (§8, phase 21)
-- --------------------------------------------------------------------------

-- | **What a written rule is read against** (MS10 phase 267): the grammars the
-- session has installed, and the scope the text stands in.
--
-- **It replaced a bare @[Grammar]@ threaded through every resolve function**,
-- and that is why it is a record rather than a second parameter: the scope is
-- needed at exactly the places the grammars are, and a type the compiler
-- checks is what makes every one of those places move at once. Phase 258's
-- hazard is the reason — a scoping change touches sites that no failing test
-- can find.
--
-- **The scope of a rule file is its own @open@ lines, and nothing else.** A
-- rule file is not read in the session's scope, which is his ruling of
-- 2026-11-02 (@RULINGS.md@, phase 260): a base's meaning may not depend on
-- what happened to be open when it was loaded. What phase 267 changes is that
-- the file may now say so itself.
data Reading = Reading
  { readingGrammars :: [Grammar]
    -- ^ every installed grammar, which is what the Earley parser needs
  , readingGlobals  :: GlobalEnv
    -- ^ __what is declared where the text stands__ (MS12 phase 352), which is
    -- what a bare word inside a @core\`…\`@ pattern is resolved against.
    --
    -- **A pattern is the one position that must resolve a name while a rule
    -- base is read**, and @spec\/machine.md@ §8 is why: a bare word in a core
    -- pattern /matches as written/ and names a global, so a word that names
    -- nothing is a fault the author is shown at load rather than a clause that
    -- silently never matches. An operand's @core\`…\`@ is the other half of
    -- the same notation and stays unresolved for the reason
    -- 'Thena.Instral.Ops.VRaw' gives — it may name a local at the focus, and
    -- there is no focus here.
    --
    -- **It rides with the grammars and the scope and is not a parameter of its
    -- own**, which is the line 'readingScope' drew at MS10 phase 249: a caller
    -- saying what a text is read against says it in one place.
  , readingScope    :: InScope
    -- ^ where the text stands, which is what a tag is resolved against
  }
  deriving (Eq, Show)

-- | A reading with nothing open — what a text written in no scope gets.
--
-- **And nothing declared**, so a @core\`…\`@ pattern in a text read this way
-- can name only the primitive types. Every caller of this is a text that has no
-- base to be read against: a played block, a @do@ block in a surface literal,
-- the op table's own round trip.
rootReading :: [Grammar] -> Reading
rootReading gs = Reading gs emptyGlobals rootScope

-- | A parsed rule, resolved against the base into the very value a Haskell
-- literal would give.
--
-- **This is the second spelling of an existing type, not a new type**, and that
-- is the phase\'s load-bearing check: "Thena.RuleSyntaxTests" writes each of
-- the shipped base's rules out by hand and asserts that reading
-- @rules/standard.thena.rules@ back gives the same 'Rule's. A fixture, not a
-- round trip against itself.
--
-- It needs the base for one reason — @call ‹name›@. Everything else is a
-- closed vocabulary.
--
-- **Every error, not the first**, for 'validate'\'s reason: instructions
-- resolve independently, so a body with three mistakes reports three.
-- **The body goes through 'resolveBlock'** (MS5 phase 77, and it was a defect
-- until then). This function used to call 'instruction' itself, so a rule body
-- and a @do@ block were resolved by two pieces of code that were supposed to be
-- the same one — @resolveBlock@\'s own comment says /nothing about a block is a
-- second dialect/ — and phase 77\'s annotation pairing landed in one of them.
-- A rule body silently ignored every @n : Ty@ it was given.
-- **It takes the file it is reading** (MS12 phase 342), for the one thing the
-- raw tree cannot carry: a clause records its own line and column, and the path
-- they are line and column /of/ is the reader's to supply. 'Nothing' is never
-- produced here — every clause this function sees was written somewhere.
-- **AND WHERE EACH OF ITS WRITTEN INSTRUCTIONS IS** (MS12 phase 349, @~8w6qw@),
-- which is the list the raw body already carries one position per element of:
-- a fault about an instruction is drawn at the instruction's own line, and that
-- is what makes the fold a place a terminal can open.
resolveRule :: FilePath -> Reading -> RawRule -> Either [RuleFault] Rule
resolveRule path rd (RawRule begins nm ps raw ts body written) =
  case (headProblems, resolveBlock rd g bound body) of
    ([], Right instrs)      -> Right (Rule g qs cp tests instrs here written)
    (_,  Right _)           -> Left (faults headProblems)
    (_,  Left bodyErrs)     -> Left (faults (headProblems ++ bodyErrs))
  where
    g = rootName nm

    here   = Just (Origin path begins)
    faults = faultsIn here written

    (patErrs, qs) = partitionEithers (map (resolvePattern rd g) ps)

    -- **The focus pattern is resolved beside the parameters, and what it binds
    -- is in scope in the body** (MS12 phase 358) — the whole head binds, so
    -- 'resolveBlock' is told about both.
    (focusErrs, cp) = case raw of
      Nothing -> ([], Nothing)
      Just r  -> case resolveComponentP rd g r of
        Left e   -> ([e], Nothing)
        Right c  -> ([], Just c)

    bound = concatMap patternBinds qs
              ++ maybe [] componentPBinds cp

    headProblems = patErrs ++ focusErrs ++ headErrs

    (headErrs, tests) = partitionEithers (map test ts)
    test (RawTest w os) = case traverse headOperand os of
      Nothing  -> Left (BadTestOperands g w)
      Just os' -> case testOf w os' of
        Right t                   -> Right t
        Left NoSuchTestWord       -> Left (NoSuchTest g w)
        Left (WrongTestArity _ _) -> Left (BadTestOperands g w)

-- | What may be written as an operand of a test (MS4 phase 47).
--
-- **Every leaf a body accepts** (widened at MS5 phase 64, when the primitives
-- arrived): a literal is pure data, and reading one costs 'holds' nothing. What
-- stays refused is the two that would make dispatch /do/ something — a region,
-- which would parse an embedded language, and a nested call, which would run
-- one. That is the whole of the restriction, and it is his §1.1 line about
-- heads staying a restricted fragment rather than a shorter list of shapes.
--
-- 'RawPos' was refused until then because a numeral was only ever @arg 2@'s
-- field position. It is an 'Thena.Instral.Ops.VInt' now.
headOperand :: RawOperand -> Maybe Operand
headOperand o = case o of
  -- **A head takes no lambda.** It is a restricted fragment on purpose (§1.1,
  -- his) — 'holds' must answer without running anything.
  RawLambda {} -> Nothing
  RawRef "true"  -> Just (Lit (VBool True))
  RawRef "false" -> Just (Lit (VBool False))
  RawRef n  -> Just (Ref n)
  -- **A name literal, and a head may carry one** (MS10 phase 245): it is written
  -- down and nothing is run to build it, so it is a literal exactly as a string
  -- is.
  RawGlobal ps w -> Just (Lit (VName (GlobalName ps w)))
  RawText t -> Just (Lit (VText t))
  RawChar c -> Just (Lit (VChar c))
  RawPos k  -> Just (Lit (VInt k))
  -- A list and a pair are built from operands and nothing is run to build one,
  -- so a head may carry them — under the same rule as every other literal (MS5
  -- phase 65). Their elements are checked the same way, which is what keeps a
  -- region and a nested call out of them too.
  RawList os   -> ListOf <$> traverse headOperand os
  RawPairOf a b -> PairOf <$> headOperand a <*> headOperand b
  -- **A tagged region may not appear in a head** (MS5 phase 61b). A head is
  -- evaluated by 'holds' to build the match list, cheaply and without effects;
  -- a region would make dispatch parse an embedded language to find out what
  -- applies. His ruling, 2026-09-11: heads stay a restricted fragment, and
  -- pattern matching is the only thing they are to gain.
  RawRegion {} -> Nothing
  -- **A head may not run code** (§1.1): 'holds' builds the match list without
  -- effects, and a nested call is a call (MS5 phase 63).
  RawNested _ _ -> Nothing

-- | The type constructors @instral@ ships with, and **the one list of them**.
--
-- 'resolveTyIn' reads it to tell an unknown name from one given the wrong number
-- of arguments. Written once because two copies of a list like this drift.
builtInTypes :: [String]
builtInTypes =
  [ "String", "Name", "Ident", "Int", "Char", "Bool", "Surface", "Core"
  , "Development", "Level", "Pattern", "Binder", "MethodShape"
  , "List", "Option"
  ]

-- | A written function, resolved into the rule it is (MS5 phase 68a).
--
-- **A function IS a rule — his §1.1** — /a rule with one clause and no head/ —
-- and this is where that stops being a description and becomes the
-- implementation: @f x = e@ becomes a headless 'Rule' whose body evaluates @e@
-- and returns it. The engine gains nothing, @Call@ reaches it unchanged, and
-- 'validate' and 'Thena.Instral.Infer' see an ordinary rule.
--
-- **The result is bound to a name no author can write** — @(=)@ contains a
-- token character, so nothing lexes to it — for 'hoisted'\'s reason: the
-- generated name must not collide with a parameter.
--
-- **A function must produce.** @f x = say "hi"@ is refused here rather than by
-- 'validate', which would report it against a binding the author never wrote.
resolveFunction :: FilePath -> Reading -> RawFunction -> Either [RuleFault] Rule
resolveFunction path rd (RawFunction at nm ps body written) =
  case partitionEithers (map (resolvePattern rd g) ps) of
    ([], qs) -> either (Left . faults) (Right . built qs)
                  (bodyInstrs rd g nm (concatMap patternBinds qs) body)
    (es, _)  -> Left (faults es)
  where
    g = rootName nm

    built qs is = Rule g qs Nothing [] is here written

    here   = Just (Origin path at)
    faults = faultsIn here written

-- | Compile what stands right of a function's @=@ or a lambda's @->@.
--
-- **One expression and a block are the same thing one step apart** (MS5 phase
-- 75b). @f x = e@ parks @e@ in a binding and returns it; @f x = do ‹block›@ is
-- the block, which says @return@ itself. So the short form is the block form
-- with the @return@ written for you, and there is one compilation and not two.
--
-- **A block body is NOT a @Thena.Instral.Ops.Block@.** That op builds a call frame
-- whose @return@ ends the block and drops the value; here the instructions
-- /are/ the rule's body, so a @return@ in one is the function's result for the
-- same reason it is a rule's. Nothing in the engine changed for this phase.
--
-- **A function must produce**, and the check differs by shape: the short form
-- asks whether the parked binding produces, the block form whether it returns
-- at all. Both are reported against the name rather than against a binding the
-- author never wrote.
bodyInstrs
  :: Reading -> GlobalName -> String -> [Name] -> RawBody
  -> Either [RuleError] [Instr]
bodyInstrs rd g nm bound body = case body of
  BodyRhs rhs -> do
    is <- resolveBlock rd g bound [RawBind (RawPWord lambdaResult) rhs]
    case [ () | Bind p _ o <- is, p == PVar lambdaResult, not (produces o) ] of
      _ : _ -> Left [FunctionLeavesNothing nm]
      []    -> Right (is ++ [Do (Return (Ref lambdaResult))])
  BodyBlock raws -> do
    is <- resolveBlock rd g bound raws
    if any returns is then Right is else Left [FunctionLeavesNothing nm]
  where
    returns i = case i of
      Do   (Return _) -> True
      Bind _ _ (Return _) -> True
      _               -> False

-- | Resolve a written block of instructions (MS4 phase 45).
--
-- **The same resolution a rule body gets**, and deliberately the same function
-- underneath: a @do@ block is the instruction language, so a word that names an
-- op is an op and a word that does not is a rule call, exactly as it is in a
-- rule (phase 25e). Nothing about a block is a second dialect.
--
-- The name is the one errors are reported against. A block has none of its own,
-- so its caller supplies where it came from.
-- **An annotation is attached here, not parsed into an instruction** (MS5 phase
-- 77): @n : Ty@ is about the @n = …@ that follows it, so this walks the written
-- list in pairs rather than mapping over it. Everything else is unchanged.
resolveBlock
  :: Reading -> GlobalName -> [Name] -> [RawInstr]
  -> Either [RuleError] [Instr]
resolveBlock rd g bound0 body = case partitionEithers (walk 0 bound0 body) of
  ([], instrs) -> Right (concat instrs)
  (errs, _)    -> Left errs
  where
    walk _ _ [] = []
    -- **An annotation pairs with a PLAIN-NAME binding only** (MS5 phase 84).
    -- @n : Ty@ says /this local is a scheme of this type/ (phase 77), and a
    -- compound pattern binds several names with several types, so there is
    -- nothing for one annotation to be about. A destructuring binding is
    -- therefore un-annotatable, and that is recorded rather than worked around:
    -- the alternative — an annotation naming one of the names a pattern binds —
    -- is a real option and is @ms5\/CLOSEOUT.md@ 39.
    walk i bound (RawAnnot n t : rest) = case rest of
      RawBind (RawPWord m) r : more | m == n ->
        annotated i n t (instruction rd g bound (i + 1) (RawBind (RawPWord m) r))
          : walk (i + 2) (m : bound) more
      _ -> [Left (AnnotationWithoutBinding g i n)]
    walk i bound (ri : rest) =
      instruction rd g bound i ri : walk (i + 1) (binds ri ++ bound) rest

    -- **What is in scope for the NEXT instruction**, which is the one thing
    -- 'instruction' could not work out for itself (MS5 phase 82). A body is a
    -- sequence and a name is bound from the line after the one that binds it,
    -- which is exactly what 'validate' has always walked; this is the same walk
    -- one pass earlier, because the decision it feeds — /is this bare word a
    -- value or a call?/ — has to be made while the 'Op' is built.
    binds ri = case ri of
      RawBind p _ -> either (const []) patternBinds (resolvePattern rd g p)
      _           -> []

    -- The annotation lands on the instruction that binds the name, which is the
    -- last of however many the binding expanded to — a nested call is lifted in
    -- front of it (phase 63) and those liftings are not what was annotated.
    --
    -- **A mistake in the type is said about the local, where it was written**
    -- (MS5 phase 90, @ms5\/CLOSEOUT.md@ 43). 'resolveTy' reports against an
    -- owner as a signature does, and this passed it @show g@ — so a user read
    -- /in the signature of rootName "go"/, about a local that is not a
    -- signature. 'InAnnotation' carries the rule, the instruction and the local.
    annotated i n t got = do
      ty <- either (Left . InAnnotation g i n) Right (resolveTy n t) >>= \mt -> case mt of
        Just u  -> Right u
        Nothing -> Left (InAnnotation g i n (UnitInsideAType n))
      is <- got
      case reverse is of
        Bind m _ o : front | m == PVar n -> Right (reverse (Bind m (Just ty) o : front))
        _ -> Left (AnnotationWithoutBinding g i n)

-- | One written instruction. @‹name› = ‹op›@ is a 'Bind', a bare op is a 'Do' —
-- §7.2\'s two cases, and the grammar has no third.
--
-- **It yields a list, as of MS5 phase 63**, because an operand may be a call:
-- @some-rule (f a) b@ is two instructions, the nested call bound in front of the
-- one that wanted its value. The written index is kept for errors — it is the
-- line the author can see — so the instruction numbers in a message still count
-- what was written and not what it expanded to.
instruction
  :: Reading -> GlobalName -> [Name] -> Int -> RawInstr
  -> Either RuleError [Instr]
instruction rd g bound i ri = case ri of
  -- **The left is resolved first** (MS5 phase 84), so that every binding clause
  -- below works with a 'Pattern' and none of them repeats the question. A
  -- pattern over @instral@'s own data mentions no op word and no tag, so this
  -- cannot fail for any reason the clauses care about.
  RawBind p rhs -> resolvePattern rd g p >>= \q -> bound' q rhs
  -- **@x = true@ is the literal, not a call to a rule called @true@** (MS5
  -- phase 73). @true@ and @false@ are read as values wherever an /operand/ is
  -- read (phase 64), and the right of an @=@ is the one place a bare word goes
  -- to 'operation' instead — so without this, @f false@ works and @b = false@
  -- says /no rule is called false/.
  RawDo     o            -> lift Do       o
  -- **Unreachable from 'resolveBlock'**, which takes an annotation and the
  -- binding after it together. A block that is only an annotation is refused
  -- there; this answers rather than leaving a pattern-match failure.
  RawAnnot n _           -> Left (AnnotationWithoutBinding g i n)
  where
   bound' n rhs = case rhs of
    RhsOp (RawOp w []) | w `elem` reservedNames ->
      pure . Bind n Nothing . Op.Value <$> operandOf rd g i "=" (RawRef w)
  -- **@x = y@ where @y@ is a LOCAL is that value, not a call to a rule called
  -- @y@** (MS5 phase 82) — the same defect one guard over, and phase 73's
  -- comment above is its own best statement: the right of an @=@ is the one
  -- place a bare word goes to 'operation' instead of being read as an operand.
  --
  -- **This is his three-way rule finally written down where it is decided**:
  -- /an op if one bears the name, else the local if one is bound, else a rule
  -- call/ (his, 2026-09-12). "Thena.Engine" states it in a comment and
  -- implemented only the closure half, so @id x = x@ asked for @x@ applied to
  -- no arguments — a 'Thena.Instral.Type.TFun' @[]@, which is
  -- @ms5\/CLOSEOUT.md@ 23's unwritable type — and failed at run time with
  -- /no rule is called x/.
  --
  -- **An op word still wins**, because 'operation' is not reached: a word that
  -- names an op never gets here, exactly as @true@ does not.
    RhsOp (RawOp w []) | w `elem` bound, not (isOpWord w) ->
      pure . Bind n Nothing . Op.Value <$> operandOf rd g i "=" (RawRef w)
    RhsOp o    -> lift (Bind n Nothing) o
  -- **A value on the right of an @=@** (MS5 phase 68a) — @x = [1, 2]@. Its
  -- nested calls are lifted exactly as an op's arguments are, and the value
  -- itself becomes a 'Thena.Instral.Ops.Value', which is the op with no written form.
  -- **A lambda binds directly**, without going through 'Op.Value': it is
  -- already an op, and wrapping it would build the closure and then copy it.
    RhsValue (RawLambda ps b) -> pure . Bind n Nothing <$> closure rd g i ps b
    RhsValue o ->
      let (bs, o') = hoistedOne i o
       in (++) <$> traverse (hoistedBind rd g i) bs
                <*> (pure . Bind n Nothing . Op.Value <$> operandOf rd g i "=" o')

   lift f (RawOp w as) =
      let (binds, as') = hoisted i as
       in (++) <$> traverse (hoistedBind rd g i) binds
                <*> (pure . f <$> operation rd g i (RawOp w as'))

-- | One binding 'hoisted' lifted out — a nested call or a lambda.
hoistedBind :: Reading -> GlobalName -> Int -> (Name, RawRhs) -> Either RuleError Instr
-- **A generated name, so a plain 'PVar'** (MS5 phase 84): a hoisted binding is
-- machinery and never destructures.
hoistedBind rd g i (n, r) = case r of
  RhsOp o                     -> Bind (PVar n) Nothing <$> operation rd g i o
  RhsValue (RawLambda ps b)   -> Bind (PVar n) Nothing <$> closure rd g i ps b
  RhsValue o                  -> Bind (PVar n) Nothing . Op.Value <$> operandOf rd g i "=" o

-- | Turn a written parameter into a 'Pattern' (MS5 phase 82).
--
-- **Which of five things a bare word is, is decided here and nowhere else** —
-- a variable, @_@, @true@, @false@ or @none@ — for the reason 'operandOf'
-- already has: one lexer serves every language, so none of those is a keyword
-- and the grammar can only see an @ident@. Reading them in the same place as an
-- operand's is what keeps @f true@ meaning the same thing on both sides of the
-- @=@.
--
-- **@_@ is a pattern and not a name**, which costs nothing: it is a perfectly
-- good identifier everywhere else and stays one, because this function is the
-- only reader of a parameter position.
--
-- **Linearity is NOT checked here** — 'validate' does it, with every other
-- name question about a rule, so that a function and a rule get the same answer
-- and the message carries the rule\'s name.
-- | __The focus as written, resolved__ (MS12 phase 358, @~9j34x@; his framing
-- of 2026-09-14, /@at@ names the subject and the tag names the language/).
--
-- **Every position is an ordinary pattern**, so this is 'resolvePattern' five
-- times with the component\'s shape around it — a @core\`…\`@ region at a type
-- position is read by the same code that reads one in a parameter.
--
-- **A guess\'s @≐@ takes @_@ and nothing else.** What stands there is a
-- 'Thena.Development.Partial.Partial' — a development of its own and not a
-- term — and @Development@ has no introduction form until an op produces one
-- (his ruling of 2026-09-11), so a pattern binding it would be that
-- introduction form arriving through a pattern and nothing could read the
-- value. The grammar accepts a pattern there so that the refusal can name the
-- form; @spec\/machine.md@ §8 has the two readings measured and rejected.
resolveComponentP
  :: Reading -> GlobalName -> RawComponentP -> Either RuleError ComponentP
resolveComponentP rd g raw = case raw of
  RawCPAny      x     -> CompAny      <$> pat x
  RawCPAssume   x s   -> CompAssume   <$> pat x <*> pat s
  RawCPDefine   x v s -> CompDefine   <$> pat x <*> pat v <*> pat s
  RawCPClaim    x s   -> CompClaim    <$> pat x <*> pat s
  RawCPQuantify x s   -> CompQuantify <$> pat x <*> pat s
  RawCPGuess    x gp s -> do
    under <- pat gp
    case under of
      PWild -> CompGuess <$> pat x <*> pat s
      _     -> Left (FocusPatternForm g (writtenPattern gp))
  where
    pat = resolvePattern rd g

-- | A written pattern, back as the author spelled it — for a refusal that has
-- to name what stood somewhere (MS12 phase 358).
--
-- **Only the forms a message needs**, which is why it is not a printer: a
-- refusal names a word, a literal or /a pattern/, and the last is enough for
-- everything compound.
writtenPattern :: RawPattern -> String
writtenPattern q = case q of
  RawPWord w   -> w
  RawPInt k    -> show k
  RawPChar c   -> show c
  RawPText t   -> show t
  RawPApp w _  -> "(" ++ w ++ " …)"
  RawPList _ _ -> "a list pattern"
  RawPPair _ _ -> "a pair pattern"
  RawPObject tag _ _ -> tag ++ "`…`"

resolvePattern :: Reading -> GlobalName -> RawPattern -> Either RuleError Pattern
resolvePattern rd g = go
  where
    go rp = case rp of
      RawPWord "_"     -> Right PWild
      RawPWord "true"  -> Right (PBool True)
      RawPWord "false" -> Right (PBool False)
      RawPWord "none"  -> Right PNone
      RawPWord n       -> Right (PVar n)
      RawPInt  i       -> Right (PInt i)
      RawPChar c       -> Right (PChar c)
      RawPText t       -> Right (PText t)
      RawPPair a b     -> PPair <$> go a <*> go b
      RawPList ps mt   -> PList <$> traverse go ps <*> traverse go mt
      -- **@some@ is the only word that takes an argument**, and a word that is
      -- not it is refused rather than read as an application: @instral@\'s own
      -- data has no other named constructor, and stage a of
      -- @discussion\/pattern-matching.md@ is @instral@\'s own data.
      RawPApp "some" [a] -> PSome <$> go a
      RawPApp w _        -> Left (BadPattern g w)
      -- **A term of an object language, read the other way** (MS6 phase
      -- 104c): the same notation an operand uses, with @${x}@ binding where
      -- it would supply. The grammar is consulted here and nowhere later —
      -- what a clause keeps is the skeleton.
      -- **A term of the development calculus, read the other way** (MS12 phase
      -- 352, @~9j34x@): the region is parsed by the parser that reads one in an
      -- operand, and what comes back is the same tree with a @${…}@ at every
      -- hole — so there is one notation and one parser, and the position is
      -- what decides whether a splice binds or supplies.
      --
      -- **The tag is dispatched before the grammars are asked**, because
      -- @core@ and @surface@ are reserved and no installed grammar can answer
      -- to either (MS10 phase 267).
      RawPObject "core" (Just w) _ -> Left (NoObjectProduction g 0 "core" w)
      RawPObject "core" Nothing src -> case lexTokens src of
        Left e   -> Left (BadRegion g 0 "core" (LexFailed e))
        Right ts -> case parseTerm ts of
          Left e  -> Left (BadRegion g 0 "core" (ParseFailed e))
          Right r -> PCore <$> corePattern rd g r
      -- **A surface pattern is stage b and is not built** — @~6z6nx@, parked by
      -- him. Said here rather than left to the grammars, which would call the
      -- tag unknown when the tag is perfectly good and the /pattern/ form is
      -- what is missing.
      RawPObject "surface" _ _ -> Left (CorePatternForm g "a surface pattern")
      RawPObject tag prod src -> case objectGrammar rd tag of
        Left []  -> Left (NoSuchTag g 0 tag)
        Left amb -> Left (AmbiguousTag g 0 tag amb)
        Right gr -> case prod of
          Just w | w `notElem` productionsOf gr -> Left (NoObjectProduction g 0 tag w)
          _ -> case Earley.parse (earleyRules (readingGrammars rd)) (startAt gr tag prod) pieces of
            Left why -> Left (ObjectRegionUnparsed g 0 tag src why)
            Right tree -> case skeletonOf (readingGrammars rd) (map PVar names) tree of
              Left e   -> Left (ObjectRegionNotATerm g 0 tag e)
              Right sk -> Right (PObject sk)
        where (pieces, names) = regionPieces src

-- | A core term, as the pattern it denotes (MS12 phase 352, @~9j34x@).
--
-- **Resolution happens here and nowhere later**, which is the half of
-- @spec\/machine.md@ §8 that costs a 'Reading' its 'readingGlobals': a bare
-- word names a global and never a local, because a head has no focus and so no
-- context to look one up in, and a word that names nothing is refused while the
-- base is read. What the matcher is handed is a shape with
-- 'Thena.Core.Term.GlobalName's already in it.
--
-- **A @${x}@ binds the name it holds**, exactly as an object region's splice
-- does ('Thena.Language.Build.skeletonOf' is handed @map PVar names@): one
-- answer to /what does a splice in a region bind/, and not two.
--
-- **THE BINDERS LAND HERE TOO, AS OF MS12 PHASE 355.** @∀@, @λ@, @let@ and
-- @->@ all open a scope, so all four read as the three binder forms of
-- 'CoreP' — an arrow being a @∀@ whose binder the pattern does not name,
-- non-dependent or not.
--
-- **A BINDER POSITION TAKES A SPLICE AND NOTHING ELSE.** @${…}@ is the only
-- binding marker (§8) and a bare word inside a region resolves to a /global/,
-- which a binder's name is not; and a binder's word decides nothing, so
-- comparing a written one would compare display data the kernel's own equality
-- ignores. Both readings are wrong, so the form is refused and says so.
--
-- **WHAT IT STILL REFUSES.** A @Type@ with no level asks for a level to be
-- inferred and there is nothing to infer against while a pattern runs; a splice
-- where the grammar wants a /global/ — an @elim@'s datatype, a name at level
-- arguments — is not a position anything binds; and the development chain's own
-- forms (a hole, a guess, a constraint) are not 'Thena.Core.Term.Core' at all.
corePattern :: Reading -> GlobalName -> Raw -> Either RuleError (CoreP Pattern)
corePattern rd g = go
  where
    go r = case r of
      -- @_@ is the wildcard wherever a pattern is written ('resolvePattern'),
      -- and a splice inside a region is no exception: @core\`${_}\`@ matches
      -- any term and binds nothing.
      RawSplice "_"    -> Right (CPHole PWild)
      RawSplice x      -> Right (CPHole (PVar x))
      RawName ps s     -> named (GlobalName ps s) []
      RawAt ps i ls    -> word i >>= \s ->
                            levels ls >>= named (GlobalName ps s)
      RawUniverse k    -> Right (CPUniverse k)
      RawPrimitive l   -> Right (CPLit l)
      RawApp f a       -> CPApp <$> go f <*> go a
      RawTrusted c a b -> CPTrusted <$> go c <*> go a <*> go b
      -- **A binder group nests, exactly as it does when a term is resolved**
      -- ('Thena.Syntax.Resolve''s @binders@): @∀ (${x} : ${S}) (${y} : ${T}) ->
      -- ${E}@ is two 'CPPi's, because 'Thena.Core.Term.Pi' binds one thing.
      RawPi  bs b      -> nested CPPi  bs b
      RawLam bs b      -> nested CPLam bs b
      RawLet i v t b   -> CPLet <$> bound i <*> go v <*> go t <*> go b
      -- **An arrow is a @∀@ whose binder is not named** (§8, /@->@ is a binder
      -- too, non-dependent or not/). Its body is under a scope like any other,
      -- so it is opened to be matched; what the pattern declines to say is what
      -- it was opened at.
      RawArrow s b     -> CPPi PWild <$> go s <*> go b
      -- **Positional and in 'Thena.Core.Term.Eliminate''s field order**, which
      -- is the order the development calculus writes them in, so no field has
      -- to be named.
      RawElim ps d ls prs m ms is t -> do
        s   <- word d
        d'  <- resolved (GlobalName ps s)
        ls' <- levels ls
        CPEliminate d' ls'
          <$> traverse go prs <*> go m <*> traverse go ms
          <*> traverse go is <*> go t
      RawUniverseOpen  -> refuse "Type with no level"
      RawClaim {}      -> refuse "a hole"
      RawGuess {}      -> refuse "a guess"
      RawPending {}    -> refuse "a constraint"
      RawObject {}     -> refuse "a tagged region inside a core pattern"

    refuse :: String -> Either RuleError a
    refuse what = Left (CorePatternForm g what)

    -- A position that wants a GLOBAL takes a word and nothing else: an
    -- @elim@'s datatype and a name at level arguments are references, and a
    -- splice there would be a name supplied when the pattern runs, which is not
    -- a thing anything binds.
    word i = case i of
      RawWord s        -> Right s
      RawIdentSplice _ -> refuse "a splice where a global's name is written"

    -- A BINDER position is the mirror of that: it binds, so it takes a splice
    -- and a written word is refused. @_@ reads as the wildcard it is
    -- everywhere else a pattern is written ('resolvePattern'), so
    -- @core\`∀ (${_} : ${S}) -> ${E}\`@ matches a universal and names only
    -- its parts.
    bound i = case i of
      RawIdentSplice "_" -> Right PWild
      RawIdentSplice x   -> Right (PVar x)
      RawWord _          -> refuse "a written word where a binder is bound"

    -- **One group at a time, innermost last**, so the binder a splice names is
    -- in the body that follows it.
    nested con bs b = case bs of
      []                  -> go b
      RawBinder i d : more ->
        con <$> bound i <*> go d <*> nested con more b

    named nm ls = (\nm' -> CPName nm' ls) <$> resolved nm

    -- **A LEVEL ARGUMENT IS A NUMERAL OR A POSITION** (MS12 phase 361,
    -- @~bkrvn@), which is the whole of the pattern side of that item: the
    -- grammar now reads a splice where a level is written, and a splice in a
    -- pattern binds, exactly as one in a term position does. @_@ is the
    -- wildcard here too, so @core\`Empty {${_}}\`@ matches @Empty@ at any
    -- level and names nothing.
    levels = traverse level
      where
        level l = case l of
          RawLevelNat k          -> Right (LPNat k)
          RawLevelSplice "_"     -> Right (LPHole PWild)
          RawLevelSplice x       -> Right (LPHole (PVar x))

    -- **The one walk** — 'Thena.Core.Term.globalUnder', which is what
    -- 'Thena.Engine.globalNamed' and a surface term's resolver both ask, so a
    -- written word cannot mean one thing in a core pattern and another in a
    -- term. Two answers is a refusal that names both and not a choice.
    resolved nm = case globalUnder (knownIn (readingGlobals rd)) (readingScope rd) nm of
      Right nm' -> Right nm'
      Left []   -> Left (CorePatternNotInScope g (nameDotted nm))
      Left amb  -> Left (CorePatternAmbiguous g (nameDotted nm) amb)

-- | A lambda, compiled the way a function is: a body that ends in @return@.
--
-- **The same compilation as 'resolveFunction'**, deliberately — §1.1 says a
-- function is a rule with one clause and no head, and a lambda is that function
-- without a name, so there is one way to build a body and not two.
closure :: Reading -> GlobalName -> Int -> [RawPattern] -> RawBody -> Either RuleError Op
closure rd g i ps b = case traverse (resolvePattern rd g) ps of
  Left e   -> Left e
  -- **A lambda's own parameters are in scope in its body**, which is what makes
  -- @\\ x -> x@ read as the identity rather than as a call (MS5 phase 82).
  Right qs -> case bodyInstrs rd g "λ" (concatMap patternBinds qs) b of
    Left (e : _) -> Left e
    Left []      -> Left (BadOperands g i "λ")
    Right is     -> Right (Op.Lambda qs is)

-- | Where a lambda's and a function's result is parked. It contains a token
-- character, so nothing an author writes can collide with it.
lambdaResult :: Name
lambdaResult = "(=)"

-- | Lift every nested call out of an operand run, innermost first.
--
-- @some-rule (f (g a)) b@ becomes @(0:1) = g a ; (0:0) = f (0:1) ; some-rule
-- (0:0) b@ — a fixed evaluation order, left to right and innermost first, which
-- is the order the arguments are written in and the only one a reader would
-- guess. It matters because a call changes the development: these are
-- statements, not expressions over a pure value.
--
-- **The names cannot collide with anything written.** A parenthesis is a token,
-- so no identifier can contain one; the pair of numbers is the written
-- instruction's index and a counter within it, which keeps them apart across a
-- body.
hoisted :: Int -> [RawOperand] -> ([(Name, RawRhs)], [RawOperand])
hoisted i as = let (_, bs, os) = go 0 as in (bs, os)
  where
    go k []       = (k, [], [])
    go k (o : os) =
      let (k1, bs1, o') = one k o
          (k2, bs2, os') = go k1 os
       in (k2, bs1 ++ bs2, o' : os')

    -- **A literal is walked into** (MS5 phase 65): @f [g a, b]@ must lift the
    -- @g a@ exactly as @f (g a)@ does, or a call inside a list would reach
    -- 'ref' — which refuses it — and the list would be unwritable with anything
    -- computed in it.
    one k o = case o of
      RawNested w inner ->
        let (k1, bs1, inner') = go (k + 1) inner
            n                 = "(" ++ show i ++ ":" ++ show (k :: Int) ++ ")"
         in (k1, bs1 ++ [(n, RhsOp (RawOp w inner'))], RawRef n)
      -- **A lambda is lifted like a nested call** (MS5 phase 68b), and for a
      -- sharper reason: a closure captures the environment it is made in, so it
      -- is built by an instruction and cannot be a literal. **Nothing is
      -- hoisted out of its body** — that is a scope of its own.
      RawLambda ps b ->
        let n = "(" ++ show i ++ ":" ++ show (k :: Int) ++ ")"
         in (k + 1, [(n, RhsValue (RawLambda ps b))], RawRef n)
      RawList os ->
        let (k1, bs, os') = go k os in (k1, bs, RawList os')
      RawPairOf a b ->
        let (k1, bs1, a') = one k a
            (k2, bs2, b') = one k1 b
         in (k2, bs1 ++ bs2, RawPairOf a' b')
      _ -> (k, [], o)

-- | 'hoisted' for a single operand — what stands right of an @=@ (MS5 phase
-- 68a).
hoistedOne :: Int -> RawOperand -> ([(Name, RawRhs)], RawOperand)
hoistedOne i a = case hoisted i [a] of
  (bs, [o]) -> (bs, o)
  (bs, _)   -> (bs, a)

-- | One written operand, resolved (extracted to the top level at MS5 phase 68a
-- so that the right of an @=@ can use it).
--
-- The three arguments before the operand are only for errors: which rule, which
-- instruction, and the word that wanted it.
operandOf :: Reading -> GlobalName -> Int -> String -> RawOperand -> Either RuleError Operand
operandOf rd g i w o = case o of
  -- **Cannot arise**, for 'RawNested'\'s reason: 'hoisted' lifts every lambda
  -- into a binding of its own before this runs (MS5 phase 68b).
  RawLambda {} -> Left (BadOperands g i w)
  -- **Cannot arise**: 'hoisted' lifts every nested call into a binding of
  -- its own before this runs, so what reaches here is always a leaf (MS5
  -- phase 63). Written out rather than left to a pattern-match failure.
  RawNested _ _ -> Left (BadOperands g i w)
  -- **@true@ and @false@ are read here and not in the lexer** — his ruling,
  -- 2026-09-12 (MS5 phase 64). One lexer serves every language, and an
  -- object language may well call a constructor @true@; this table is
  -- @instral@'s alone, so reserving them here takes nothing from Surface or
  -- Core. 'validate' refuses a parameter or a binding of either name, so a
  -- rule that meant to use one as a variable is told rather than silently
  -- given a literal.
  RawRef "true"  -> Right (Lit (VBool True))
  RawRef "false" -> Right (Lit (VBool False))
  RawRef n  -> Right (Ref n)
  RawGlobal steps base -> Right (Lit (VName (GlobalName steps base)))
  RawText t -> Right (Lit (VText t))
  RawChar c -> Right (Lit (VChar c))
  -- **A numeral is a value here** (MS5 phase 64), where it is a field
  -- position under a word from 'partWords' — those are read above, before
  -- this. It was 'BadOperands' until this phase, which is one more
  -- load-time check traded for a run-time one: an op given an @Int@ where
  -- it wanted a term fails with 'Thena.Errors.ExpectedTerm', and saying so
  -- earlier is the type system's job (@ms2\/CLOSEOUT.md@ 4b, phase 66).
  RawPos k  -> Right (Lit (VInt k))
  RawList os    -> ListOf <$> traverse (operandOf rd g i w) os
  RawPairOf a b -> PairOf <$> operandOf rd g i w a <*> operandOf rd g i w b
  -- **A tagged region is parsed here, at load** (MS5 phase 61b, §6.0.1), so
  -- that a syntax error in an embedded term arrives with every other syntax
  -- error rather than when a rule happens to run.
  --
  -- The two built-in tags differ in how far they get, and the difference is
  -- the languages' rather than ours: a surface term is unresolved by nature,
  -- so it is finished here; a core term needs the globals and the focus's
  -- context, which do not exist while a rule base is being read.
  -- Corners are the other spelling of a @core@ region, and land in the
  -- same place: unresolved, because a rule base is read before there is
  -- anything to resolve against.
  -- **A term of a declared object language** (MS6 phase 104c, rebuilt at MS13
  -- phase 364 by his ruling of 2026-12-01). It becomes the same unparsed
  -- 'Thena.Surface.Concrete.SurfaceObject' node that surface text becomes, so
  -- @elaborate LC\`identity\`@ is the line that works and building an object term
  -- goes through elaboration like any other surface term.
  --
  -- **THE PARSE STAYS, AS A CHECK, AND THE TREE IS THROWN AWAY.** A syntax error
  -- in an embedded term still arrives with every other syntax error rather than
  -- when a rule happens to run, and a region that reads as something other than
  -- a term is still refused when the base loads. What it cannot be is the
  -- /reading/: a rule base is read with the grammars it was read with, and the
  -- text is written against the session's.
  --
  -- **With no splices it is a value and becomes one now**; with splices it is a
  -- small expression, exactly as a list literal is, and is put together when the
  -- operand is read.
  RawRegion tag prod src | Right gr <- objectGrammar rd tag ->
    case prod of
      Just prod' | prod' `notElem` productionsOf gr -> Left (NoObjectProduction g i tag prod')
      _ -> case Earley.parse (earleyRules (readingGrammars rd)) (startAt gr tag prod) pieces of
        Left why -> Left (ObjectRegionUnparsed g i tag src why)
        Right tree -> case skeletonOf (readingGrammars rd) (map Ref names) tree of
          Left e -> Left (ObjectRegionNotATerm g i tag e)
          -- **With no splices the node is known now**, so it is a value and
          -- not an expression — the same line 'ListOf' draws.
          Right _ | null names -> Right (Lit (VSurface (rootedAt (SurfaceObject tag prod [ObjectText src]))))
                  | otherwise  -> Right (Op.ObjectRegion tag prod (regionBits pieces names))
    where (pieces, names) = regionPieces src
  -- **Two grammars answering one word is a refusal**, and it is said here
  -- rather than left to fall through to the built-in tags below: @core@ and
  -- @surface@ are reserved words, so no grammar can be called either, and a
  -- word that two namespaces answer is not one of them (MS10 phase 267).
  RawRegion tag _ _ | Left amb@(_ : _) <- objectGrammar rd tag ->
    Left (AmbiguousTag g i tag amb)
  RawRegion tag (Just _) _ -> Left (NoSuchTag g i tag)
  RawRegion tag _ src -> case tag of
    "surface" -> case parseSurfaceText src of
      Left e  -> Left (BadRegion g i tag e)
      Right t -> Right (Lit (VSurface (rootedAt t)))
    "core" -> case lexTokens src of
      Left e   -> Left (BadRegion g i tag (LexFailed e))
      Right ts -> case parseTerm ts of
        Left e  -> Left (BadRegion g i tag (ParseFailed e))
        Right r -> Right (Lit (VRaw r))
    _ -> Left (NoSuchTag g i tag)

-- | A region's pieces as the bits an operand carries (MS13 phase 364): runs of
-- text, and a splice for each @${x}@ in the order they were written.
--
-- **It reads 'Thena.Language.Earley.regionPieces'\' answer rather than the text
-- again**, so there is still exactly one reader of what a region's written form
-- means — which is the whole point of that function living where it does. A
-- placeholder goes back to the character it came from, and 'Earley.pieces' maps
-- it to a placeholder again when the region is parsed for real.
regionBits :: [Earley.Piece] -> [Name] -> [Op.RegionBit]
regionBits ps0 names = go "" ps0
  where
    go acc ps = case ps of
      [] -> text acc []
      Earley.Char c : rest -> go (c : acc) rest
      Earley.Placeholder : rest -> go (Earley.placeholderChar : acc) rest
      -- **The @k@th splice takes the @k@th name**, which is the numbering
      -- 'Earley.regionPieces' hands back; a 'Splice' it did not number cannot
      -- arise, and the fallback keeps this total rather than inventing one.
      Earley.Splice k : rest -> text acc (splice k : go "" rest)
    splice k = Op.RegionSplice (Ref (case drop k names of { n : _ -> n; [] -> "" }))
    text acc rest = case reverse acc of
      "" -> rest
      t  -> Op.RegionText t : rest

-- | The installed grammar a tag names, resolved by the walk (MS6 phase 104c).
--
-- **THE SCOPE ARRIVED HERE** (MS10 phase 267), which is what phase 260's note
-- above this function said would happen. A tag resolves like any other name —
-- his ruling of 2026-10-30 — and this is now the same walk every other reader
-- uses, 'Thena.Language.Grammar.grammarForTag', so there is one answer to
-- /which grammar does this word name/ and not two.
--
-- **The path always works, which is what keeps every file that exists
-- reading.** A written whole name resolves under any scope, so a rule file
-- that opens nothing behaves exactly as it did when the tag had to be whole.
--
-- **Two grammars answering one word is a refusal and names both**, which is
-- the walk's own answer and not a rule of this function's.
objectGrammar :: Reading -> String -> Either [GlobalName] Grammar
objectGrammar rd = grammarForTag (readingScope rd) (readingGrammars rd)

-- | **By the word a user writes** (MS10 phase 248): the fence already said
-- @LC@, so the bracket is a lookup inside it. 'startAt' turns the word back
-- into the rule the parser knows, which is the production's whole name.
productionsOf :: Grammar -> [String]
productionsOf gr = [ nameWord (gproductionName p) | p <- grammarProductions gr ]

--
-- **THE PARSER IS KEYED BY THE GRAMMAR'S OWN NAME, NOT BY THE WRITTEN TAG —
-- MS12 PHASE 313.** The two were the same thing while every module declared at
-- the root; a language lives under its module's namespace now, so a rule file
-- writing @LC`( f g )`@ started the parse at a nonterminal with no rules and
-- every region came back stuck at character 0 with nothing expected.
-- @objectGrammar@ has already resolved the written word to the grammar, and
-- 'Thena.Language.Grammar.grammarKey' is what the rules are built under.
startAt :: Grammar -> String -> Maybe String -> Earley.Start
startAt gr _ = maybe (Earley.StartAt (grammarKey gr)) rule
  where
    rule w = case [ nameDotted (gproductionName p)
                  | p <- grammarProductions gr, nameWord (gproductionName p) == w ] of
      n : _ -> Earley.StartRule n
      -- Cannot arise: the caller has already refused a word this grammar has
      -- no production for.
      []    -> Earley.StartAt (grammarKey gr)

-- | A region's text as parser pieces, and the names its splices bind or read.
--
-- **Moved to "Thena.Language.Earley" at MS7 phase 127**, beside the 'Piece' it
-- builds and the placeholder spelling it now also reads, so that a region means
-- the same thing at the prompt, in a frontend and in a stored file. This is the
-- name the resolver has always called it by.
regionPieces :: String -> ([Earley.Piece], [String])
regionPieces = Earley.regionPieces

-- | An op word and its written arguments, resolved.
--
-- The whole word vocabulary is 'Thena.Instral.Ops.opKeyword'\'s, read backwards, and
-- the arities are here because that is where they are known. A word this does
-- A word this does not accept is a **rule call** (phase 25e); an accepted word
-- given the wrong arguments is 'BadOperands'. Those are separate mistakes, and
-- only the second is a load-time error now.
-- | The op words, by how many operands they take (MS5 phase 72).
--
-- **Hoisted out of 'operation'\'s @where@** so that a test can walk them: they
-- are the parser's half of the word vocabulary, 'Thena.Instral.Ops.opKeyword' is the
-- printer's, and until this phase the only thing crossing the two was
-- @RuleSyntaxTests@' hand-written @everyOp@ — which phase 68a found had no
-- @goto@ row at all, so splitting that word into two would have passed the suite
-- in silence (@ms5\/CLOSEOUT.md@ 5).
--
-- 'opWords' below is what makes the check total over these tables rather than
-- over a list someone has to remember to grow.

nullaryOps :: [(String, Op)]
nullaryOps =
  [ ("along", Along), ("into", Into), ("back", Back), ("reduce", Reduce)
  , ("prim-attack", Attack), ("prim-regret", Regret)
  , ("prim-solve", Solve), ("prim-abandon", Abandon), ("goal", Goal)
  , ("in-scope", Op.InScopeAt)
  , ("fresh-level", Op.FreshLevel)
  , ("here", Here)
  , ("goto-root", Op.GotoRoot)
  , ("next", Op.NextGoal)
  , ("none", Op.None)
  , ("prim-step", Dispatch)
  , ("pop-development", Op.PopDevelopment)
  ]
unaryOps :: [(String, Operand -> Op)]
unaryOps =
  [ ("say", Say), ("yield", Op.Yield), ("prim-try", Try)
  , ("return", Op.Return)
  , ("some", Op.Some)
  , ("goto", Goto), ("goto-named", Op.GotoNamed)
  , ("name-text", Op.NameText), ("name-ident", Op.NameIdent)
  , ("ident-term", Op.IdentTerm)
  , ("prim-rename", Op.Rename)
  , ("case-survived", Op.CaseSurvivedOp)
  , ("level", Op.LevelOf), ("universe-at", Op.UniverseAt)
    -- @instral@'s whole arithmetic (MS12 phase 347): what @step ‹n›@ counts
    -- down with.
  , ("one-less", Op.OneLess)
  , ("push-development", Op.PushDevelopment)
  , ("certify", Certify), ("prim-eliminate", Op.Eliminate)
  , ("prim-case", Op.CaseAnalyse)
  , ("prim-eliminate-fixed", Op.EliminateFixed)
    -- The six declaration readers (MS9 phase 176).
  , ("datatype-of", Op.DatatypeOf)
  , ("datatype-parameters", Op.DatatypeParameters)
  , ("datatype-indices", Op.DatatypeIndices)
  , ("constructors-of", Op.ConstructorsOf)
  , ("constructor-datatype", Op.ConstructorDatatype)
  , ("constructor-arguments", Op.ConstructorArguments)
  , ("constructor-recursive-arguments", Op.ConstructorRecursiveArguments)
  , ("surface-literal", Op.SurfaceLiteralOf)
  , ("object-term", Op.ObjectTerm)
  , ("typeof", Typing), ("expose", Op.Expose), ("resolve-core", Op.ResolveCore), ("fresh-name", FreshName), ("prim-apply", Op.Apply)
  , ("resolve-name", Op.ResolveName)
  , ("surface-name", Op.SurfaceNameOf)
  , ("surface-universe", Op.SurfaceUniverseOf)
  , ("arrow-domain", Op.ArrowDomain), ("arrow-codomain", Op.ArrowCodomain)
  , ("trusted-claim", Op.TrustedClaim), ("trusted-body", Op.TrustedBody)
    -- The three moves into a split (MS9 phase 181).
  , ("split-target", Op.SplitTarget)
  , ("split-arm-body", Op.SplitArmBody)
  , ("split-tail", Op.SplitTail)
    -- The pattern readers (MS9 phase 183).
  , ("split-arm-pattern", Op.SplitArmPattern)
  , ("pattern-head", Op.PatternHead)
  , ("pattern-arguments", Op.PatternArguments)
    -- The inaccessible pattern's own reader (MS9 phase 228).
  , ("pattern-dot-term", Op.PatternDotTerm)
    -- The one pattern op that builds (MS9 phase 231), for the interactive split.
  , ("pattern-for-name", Op.PatternForName)
    -- The binder report's accessor (MS9 phase 192).
  , ("binder-name", Op.BinderName)
  , ("ascription-type", Op.AscriptionType)
  , ("ascription-term", Op.AscriptionTerm)
  , ("app-function", Op.AppFunction)
  , ("app-last-argument", Op.AppLastArgument)
  , ("app-head", Op.AppHead)
  , ("app-first-argument", Op.AppFirstArgument)
  , ("app-tail", Op.AppTail)
  , ("expand-implicits", Op.ExpandImplicits)
    -- Its other half, for a @let@-bound local (MS12 phase 321).
  , ("record-implicits", Op.RecordImplicits)
  , ("lambda-name", Op.LambdaName), ("lambda-tail", Op.LambdaTail)
  , ("lambda-body", Op.LambdaBody), ("lambda-annot-type", Op.LambdaAnnotType)
  , ("let-name", Op.LetName), ("let-type", Op.LetType)
  , ("let-value", Op.LetValue), ("let-body", Op.LetBody)
  , ("forall-name", Op.ForallName), ("forall-domain", Op.ForallDomain)
  , ("forall-tail", Op.ForallTail), ("play", Op.Play)
    -- The Π counterpart of @forall-name@, read off the spine rather than off a
    -- written @∀@ (MS12 phase 345): the word the next argument position was
    -- declared with, so an inserted hole carries it.
  , ("next-argument-name", Op.NextArgumentName)
  , ("elim-spine", Op.ElimSpine)
    -- Tying a recursive call to its induction hypothesis (MS9 phase 186): the
    -- driver's, between pop-development and define-global.
  , ("tie-recursion", Op.TieRecursion)
  ]
binaryOps :: [(String, Operand -> Operand -> Op)]
binaryOps =
  [ ("assume", Assume), ("claim", Claim), ("define", Define)
  , ("quantify", Op.Quantify)
  , ("concat", Concat), ("unify", Unify), ("unify-into", Op.UnifyInto)
  , ("arrow", Arrow), ("apply-to", ApplyTo), ("apply-next", Op.ApplyNext)
  , ("prepend", Op.Prepend)
  , ("declare-primitive", Op.DeclarePrimitive)
    -- Specialisation by unification (MS9 phase 177): the constructor whose
    -- method this is, and how many equations follow its telescope.
  ]

-- | **The first op with three operands** (MS8 phase 150). A trusted term has
-- three fields and the clause that builds one has all three in hand, so the
-- alternative was an op that inferred one of them — which is @claim@'s job and
-- not a builder's.
-- **@define-global@ carries no plicities, and that is the right answer rather
-- than a missing one** (MS8 phase 152). 'Thena.Instral.Ops.DefineGlobal'\'s
-- plicity list says where the /signature as written/ put a brace, and a
-- definition written here has no surface signature to read — so it is empty,
-- which 'Thena.Engine.plicitiesOf' already documents as what every DC-declared
-- global gets: what was written and nothing more.
ternaryOps :: [(String, Operand -> Operand -> Operand -> Op)]
ternaryOps =
  [ ("make-trusted", Op.MakeTrusted)
  , ("specialise", Op.Specialise)
  , ("define-global", Op.DefineGlobal [])
    -- Putting a body back under a binder (MS12 phase 356): the reverse of
    -- taking a @∀@ or a @λ@ apart, for the rule that destructures a binder and
    -- does not @intro@ it.
  , ("make-forall", Op.MakeForall)
  , ("make-lambda", Op.MakeLambda)
  ]

-- | **The first op with four operands** (MS12 phase 356). A @let@ node holds a
-- value as well as a type, and the value belongs to the node and not to the
-- body, so the one binder builder that cannot be three operands wide is this
-- one.
quaternaryOps :: [(String, Operand -> Operand -> Operand -> Operand -> Op)]
quaternaryOps = [ ("make-let", Op.MakeLet) ]

-- | Does some op bear this word at /some/ arity?
--
-- **The shadowing guard** (MS5 phase 82, and his 2026-09-12 ruling one layer
-- up): a word an op bears is the op, whatever a local is called. It is asked
-- only where a bare word right of an @=@ could be a local, so an op word never
-- has to compete with one.
isOpWord :: String -> Bool
isOpWord w = w `elem` partWords || w `elem` map fst opWords

-- | The numbers of arguments an op word takes, asked of 'operation' itself
-- (MS5 phase 92) — so an undefined call written with an op's word can say the
-- op takes one argument, rather than that no rule is called @say@. **Nothing is
-- listed a second time**: a written op that 'operation' resolves to anything but
-- a 'Call' is that op, and @arg@'s position and @cross@'s field are covered
-- because a sample of each shape is tried.
opArities :: String -> [Int]
opArities w =
  [ k
  | k <- [0 .. 4]
  , any resolves [ as | as <- samples k, length as == k ]
  ]
  where
    resolves as = case operation (rootReading []) (rootName "") 0 (RawOp w as) of
      Right (Call _ _) -> False
      Right _          -> True
      Left _           -> False
    samples k =
      [ replicate k (RawRef "x")
      , replicate k (RawRef "type")
      , [ RawPos 1 | k == 1 ]
      , take k [RawRef "x", RawRef "name"]
      ]

-- | Every op word paired with an op that bears it, built from the three tables
-- above — so nothing has to be listed a second time.
--
-- The operands are a placeholder: what is being crossed is the /word/, and
-- 'Thena.Instral.Ops.opKeyword' does not read an op's operands.
opWords :: [(String, Op)]
opWords =
  nullaryOps
    ++ [ (w, f sample) | (w, f) <- unaryOps ]
    ++ [ (w, f sample sample) | (w, f) <- binaryOps ]
    ++ [ (w, f sample sample sample) | (w, f) <- ternaryOps ]
    ++ [ (w, f sample sample sample sample) | (w, f) <- quaternaryOps ]
  where
    sample = Lit (VText "x")

operation :: Reading -> GlobalName -> Int -> RawOp -> Either RuleError Op
operation rd g i (RawOp w as)
  -- The field words come first: @arg@ is one of them and also the only word
  -- that reads a position, so a general arity table could not describe it.
  | w `elem` partWords = case as of
      []          -> part Nothing
      [RawPos k]  -> part (Just k)
      _           -> bad
  | otherwise = case (w, as) of
      ("cross",  [RawRef "type"]) -> Right CrossType
      ("cross",  [RawRef "val"])  -> Right CrossValue
      ("cross",  _)               -> bad

      -- @call ‹name› ‹args›@. **The name is recorded and nothing is looked
      -- up** (phase 23): the base is searched when the call runs, which is what
      -- lets a rule call itself and call a rule defined after it, or in a base
      -- loaded after it. 'Thena.Rules.clauses' is the search.
      -- **@prim-intro@ takes an optional name** (MS4 phase 41b): bare, the
      -- binder keeps the one written in the type; with an argument, the
      -- caller's. Spelled here rather than in the arity tables because it is
      -- the one op that appears in two of them.
      ("prim-lambda", [])         -> Right (IntroPi Nothing)
      ("prim-lambda", [a])        -> IntroPi . Just <$> ref a
      ("prim-let", [])            -> Right (IntroLet Nothing)
      ("prim-let", [a])           -> IntroLet . Just <$> ref a
      ("prim-intro", _)           -> bad
      ("call", RawRef r : rest)   -> Call r <$> traverse ref rest
      ("call", _)                 -> bad


      ("ask", [a, RawRef k])      -> case answerKind k of
        Just ak -> flip Ask ak <$> ref a
        Nothing -> bad
      ("ask", _)                  -> bad

      -- §3.7: a declaration is a command, not a rule-body operation. The word
      -- exists ('Thena.Instral.Ops.opKeyword' is total) and resolving it is refused
      -- here, one step before 'validate' would have.
      ("data", _)                 -> Left (DeclarationInBody g i)
      -- §3.7 again, and for @data@'s reason (MS10 phase 247): @open@ is a
      -- declaration, so the word exists and resolving it in a body is refused.
      ("open", _)                 -> Left (DeclarationInBody g i)
      -- §3.7 again (MS10 phase 254): a @namespace@ block is a declaration, and
      -- so is the end of one.
      ("namespace", _)            -> Left (DeclarationInBody g i)
      ("leave-namespace", _)      -> Left (DeclarationInBody g i)
      ("leave-open", _)           -> Left (DeclarationInBody g i)
      -- §3.7 again (MS11 phase 291): an @import@ is a declaration, and so is
      -- the end of the block one reaches.
      ("reveal", _)               -> Left (DeclarationInBody g i)
      ("leave-reveal", _)         -> Left (DeclarationInBody g i)
      -- §3.7 again (MS11 phase 292): so is a @consult@, and so is the end of
      -- the block one reaches.
      ("push-base", _)            -> Left (DeclarationInBody g i)
      ("pop-base", _)             -> Left (DeclarationInBody g i)

      _ -> case (lookup w nullaryOps, lookup w unaryOps, lookup w binaryOps, as) of
        (Just o,  _, _, [])       -> Right o
        (_, Just f,  _, [a])      -> f <$> ref a
        (_, _, Just f,  [a, b])   -> f <$> ref a <*> ref b
        _ | Just f <- lookup w ternaryOps
          , [a, b, c] <- as       -> f <$> ref a <*> ref b <*> ref c
        _ | Just f <- lookup w quaternaryOps
          , [a, b, c, d] <- as    -> f <$> ref a <*> ref b <*> ref c <*> ref d
        -- **A word that names no op is a call to a rule of that name**
        -- (phase 25e), which is what a bare word has meant at the REPL since
        -- phase 23b. The user, 2026-08-26: *"Bare word was always, always, the
        -- intended design."*
        --
        -- **An op word at an arity the op does not have is a CALL** (MS5
        -- phase 62b, the user's decision): @claim ty@ is not a mistake about
        -- @claim@ — it is a call to the one-argument rule of that name, which
        -- asks for a name and then runs the two-argument op. His words:
        -- /"the normal claim is operation (primitive and built in), the unary
        -- claim is a rule"/.
        --
        -- So a word names an **op at the arities the op has, and a rule at
        -- every other arity**, which is the reading 'clauses' already uses —
        -- it filters by name /and/ arity, so several clauses of one name may
        -- take different numbers of arguments. Ops and rules now agree about
        -- that instead of differing.
        --
        -- **It reverses this module's earlier choice**, which refused the
        -- arity mismatch as 'BadOperands' so that @claim x@ was caught when
        -- the base loaded. The cost is the one below, one word wider:
        --
        -- **A mistyped word is still refused at load time**, one pass later:
        -- it resolves to a call, and inference refuses a call nothing loaded
        -- defines and names the arity the op does take (MS5 phase 92). Until
        -- then it failed only when it ran, on phase 23's note that a base
        -- loaded later might define it — which was never his ruling and is gone.
        _                         -> Call w <$> traverse ref as
  where
    bad     = Left (BadOperands g i w)
    part k  = maybe bad (Right . Down) (partOf w k)
    -- Spelled out rather than sharing 'bad': a @where@ binding under a guard
    -- does not generalise, and 'bad' is already fixed at 'Op' by its other
    -- uses. The same trap phase 3 met with its @respond@.
    -- **A text literal is accepted wherever an operand is**, not only where an
    -- op wants text. §7.2 already settled that shape: an op given the wrong
    -- kind of value fails at run time with 'Thena.Errors.ExpectedTerm', and
    -- "when the instruction language gets a type system that check moves
    -- there". A grammar that policed it here would be that type system, badly.
    ref     = operandOf rd g i w


-- | What @ask@'s second word may be — 'AnswerKind', spelled.
--
-- @rule-name@ and not @rule@, because @rule@ is a keyword as of this phase and
-- could not be written here. It is the better word anyway: it pairs with
-- @name@, and the two really are "a name in scope" and "the name of a rule".
answerKind :: String -> Maybe AnswerKind
answerKind k = case k of
  "text"      -> Just AText
  "name"      -> Just AName
  "term"      -> Just ATerm
  "rule-name" -> Just ARule
  _           -> Nothing

-- | Build the test a word names, from the operands written after it.
--
-- **Shaped like 'instruction', one layer up**: the word chooses the
-- constructor and the operand count is checked here rather than in the grammar,
-- for §2.5's reason that the parser is shallow. 'Nothing' is /no such test/ and
-- 'Just' with the wrong count is a different error, so the two are told apart
-- by the caller.
testOf :: String -> [Operand] -> Either TestError Test
testOf w os = case [ t | t <- everyTest, testWord t == w ] of
  []    -> Left NoSuchTestWord
  t : _ -> maybe (Left (WrongTestArity (length (testOperands t)) (length os)))
                 Right
                 (withOperands t os)

-- | Why a written test is not one. Local to resolution; 'RuleError' is what
-- escapes.
data TestError = NoSuchTestWord | WrongTestArity Int Int

-- | Put the written operands into a test drawn from 'everyTest'.
--
-- **The words live in 'testWord' and nowhere else**, which is why resolution
-- goes through that list rather than keeping a second table — his standing
-- objection to a word written in two places. What is left here is only /how/ a
-- test is rebuilt from its operands, and the final case is the arity mismatch,
-- which is reachable and is what 'testOf' reports.
--
-- A test added later must extend 'testWord' and 'testTypes', both of which
-- @-Wall@ forces; "Thena.RuleSyntaxTests" round-trips every entry of
-- 'everyTest' through the parser, which is what catches one this function
-- forgot.
withOperands :: Test -> [Operand] -> Maybe Test
withOperands t os = case (t, os) of
  (GoalTypeIsPi,     []) -> Just GoalTypeIsPi
  (GoalTypeIsLet,    []) -> Just GoalTypeIsLet
  (SurfaceIsName _, [o])         -> Just (SurfaceIsName o)
  (SurfaceIsLiteral _, [o])      -> Just (SurfaceIsLiteral o)
  (SurfaceIsObject _, [o])       -> Just (SurfaceIsObject o)
  (SurfaceIsUniverse _, [o])     -> Just (SurfaceIsUniverse o)
  (SurfaceIsUniverseOpen _, [o]) -> Just (SurfaceIsUniverseOpen o)
  (SurfaceIsPlaceholder _, [o])  -> Just (SurfaceIsPlaceholder o)
  (SurfaceIsHole _, [o])         -> Just (SurfaceIsHole o)
  (SurfaceIsApp _, [o])          -> Just (SurfaceIsApp o)
  (SurfaceIsLambda _, [o])       -> Just (SurfaceIsLambda o)
  (SurfaceIsForall _, [o])       -> Just (SurfaceIsForall o)
  (SurfaceIsArrow _, [o])        -> Just (SurfaceIsArrow o)
  (SurfaceIsLet _, [o])          -> Just (SurfaceIsLet o)
  (SurfaceIsAscription _, [o])   -> Just (SurfaceIsAscription o)
  (SurfaceIsTrusted _, [o])      -> Just (SurfaceIsTrusted o)
  (SurfaceIsElim _, [o])         -> Just (SurfaceIsElim o)
  (SurfaceIsDo _, [o])           -> Just (SurfaceIsDo o)
  (SurfaceIsSplit _, [o])        -> Just (SurfaceIsSplit o)
  (SplitIsInduction _, [o])      -> Just (SplitIsInduction o)
  (SplitIsCases _, [o])          -> Just (SplitIsCases o)
  (SplitHasArms _, [o])          -> Just (SplitHasArms o)
  (SplitHasNoArms _, [o])        -> Just (SplitHasNoArms o)
  (PatternIsName _, [o])         -> Just (PatternIsName o)
  (PatternIsWildcard _, [o])     -> Just (PatternIsWildcard o)
  (PatternIsDot _, [o])          -> Just (PatternIsDot o)
  (BinderIsArgument _, [o])      -> Just (BinderIsArgument o)
  (BinderIsHypothesis _, [o])    -> Just (BinderIsHypothesis o)
  (BinderIsCopy _, [o])          -> Just (BinderIsCopy o)
  (NumberIsPositive _, [o])      -> Just (NumberIsPositive o)
  (SameName _ _, [a, b])         -> Just (SameName a b)
  (DifferentName _ _, [a, b])    -> Just (DifferentName a b)
  (AppArgsAreExplicit _, [o])    -> Just (AppArgsAreExplicit o)
  (AppHeadIsName _, [o])         -> Just (AppHeadIsName o)
  (AppHeadIsElim _, [o])         -> Just (AppHeadIsElim o)
  (AppHeadIsTerm _, [o])         -> Just (AppHeadIsTerm o)
  (LambdaBindsMore _, [o])       -> Just (LambdaBindsMore o)
  (LambdaBindsOne _, [o])        -> Just (LambdaBindsOne o)
  (LambdaIsAnnotated _, [o])     -> Just (LambdaIsAnnotated o)
  (LambdaIsBare _, [o])          -> Just (LambdaIsBare o)
  (LetIsAnnotated _, [o])        -> Just (LetIsAnnotated o)
  (LetIsBare _, [o])             -> Just (LetIsBare o)
  _                      -> Nothing

-- | What a test was written with, in written order. 'Thena.Instral.Ops.operandsOf'\'s
-- job one type over, and what lets 'testOf' read an arity off 'everyTest'
-- rather than keeping a second table of counts.
-- | Every operand a head test reads, **with the type it wants there** (MS5
-- phase 66b) — 'Thena.Instral.Ops.operandTypes' one type over, and for the same reason:
-- two case splits agreeing about arity in twenty-four places is a thing that can
-- come apart, and one cannot disagree with itself.
--
-- **The head is where a rule's parameters get their types**, which is why this
-- exists before inference does: @rule elaborate t :- when (surface-is-name t)@
-- is what says @t@ is a 'Ty.TSurface'. Phase 66c is what reads it that way.
--
-- Every test but the focus questions asks about a term it is handed, and
-- all but the data ones ask about a /surface/ term — head predicates were the
-- surface language's from MS4 phase 47 onward.
testTypes :: Test -> [(Operand, Ty.Ty)]
testTypes t = case t of
  GoalTypeIsPi    -> []
  GoalTypeIsLet   -> []
  SurfaceIsSplit o        -> [(o, Ty.TSurface)]
  SplitIsInduction o      -> [(o, Ty.TSurface)]
  SplitIsCases o          -> [(o, Ty.TSurface)]
  SplitHasArms o          -> [(o, Ty.TSurface)]
  SplitHasNoArms o        -> [(o, Ty.TSurface)]
  PatternIsName o         -> [(o, Ty.TPattern)]
  PatternIsWildcard o     -> [(o, Ty.TPattern)]
  PatternIsDot o          -> [(o, Ty.TPattern)]
  BinderIsArgument o      -> [(o, Ty.TBinder)]
  BinderIsHypothesis o    -> [(o, Ty.TBinder)]
  BinderIsCopy o          -> [(o, Ty.TBinder)]
  NumberIsPositive o      -> [(o, Ty.TInt)]
  SameName a b            -> [(a, Ty.TName), (b, Ty.TName)]
  DifferentName a b       -> [(a, Ty.TName), (b, Ty.TName)]
  SurfaceIsName o         -> [(o, Ty.TSurface)]
  SurfaceIsLiteral o      -> [(o, Ty.TSurface)]
  SurfaceIsObject o       -> [(o, Ty.TSurface)]
  SurfaceIsUniverse o     -> [(o, Ty.TSurface)]
  SurfaceIsUniverseOpen o -> [(o, Ty.TSurface)]
  SurfaceIsPlaceholder o  -> [(o, Ty.TSurface)]
  SurfaceIsHole o         -> [(o, Ty.TSurface)]
  SurfaceIsApp o          -> [(o, Ty.TSurface)]
  SurfaceIsLambda o       -> [(o, Ty.TSurface)]
  SurfaceIsForall o       -> [(o, Ty.TSurface)]
  SurfaceIsArrow o        -> [(o, Ty.TSurface)]
  SurfaceIsLet o          -> [(o, Ty.TSurface)]
  SurfaceIsAscription o   -> [(o, Ty.TSurface)]
  SurfaceIsTrusted o      -> [(o, Ty.TSurface)]
  SurfaceIsElim o         -> [(o, Ty.TSurface)]
  SurfaceIsDo o           -> [(o, Ty.TSurface)]
  AppArgsAreExplicit o    -> [(o, Ty.TSurface)]
  AppHeadIsName o         -> [(o, Ty.TSurface)]
  AppHeadIsElim o         -> [(o, Ty.TSurface)]
  AppHeadIsTerm o         -> [(o, Ty.TSurface)]
  LambdaBindsMore o       -> [(o, Ty.TSurface)]
  LambdaBindsOne o        -> [(o, Ty.TSurface)]
  LambdaIsAnnotated o     -> [(o, Ty.TSurface)]
  LambdaIsBare o          -> [(o, Ty.TSurface)]
  LetIsAnnotated o        -> [(o, Ty.TSurface)]
  LetIsBare o             -> [(o, Ty.TSurface)]
  -- The four data questions (MS5 phase 65), and the only tests that ask about
  -- something @instral@ owns rather than about a surface node.

-- | Every operand a head test reads, in the order it is written.
testOperands :: Test -> [Operand]
testOperands = map fst . testTypes

-- | The word a 'Test' is written with. Total, so @-Wall@ makes a new test say
-- how it is spelled — 'Thena.Instral.Ops.opKeyword'\'s trick, one type over.
--
-- Hyphenated, which is what §8 and @OBJECTIVE.md@ have always written
-- (@focus-is-component@, @hint-is-app@) and what the lexer could not read until this
-- phase widened an identifier.
testWord :: Test -> String
testWord t = case t of
  GoalTypeIsPi    -> "goal-type-is-pi"
  GoalTypeIsLet   -> "goal-type-is-let"
  SurfaceIsSplit _        -> "surface-is-split"
  SplitIsInduction _      -> "split-is-induction"
  SplitIsCases _          -> "split-is-cases"
  SplitHasArms _          -> "split-has-arms"
  SplitHasNoArms _        -> "split-has-no-arms"
  PatternIsName _         -> "pattern-is-name"
  PatternIsWildcard _     -> "pattern-is-wildcard"
  PatternIsDot _          -> "pattern-is-dot"
  BinderIsArgument _      -> "binder-is-argument"
  BinderIsHypothesis _    -> "binder-is-hypothesis"
  BinderIsCopy _          -> "binder-is-copy"
  NumberIsPositive _      -> "number-is-positive"
  SameName _ _            -> "same-name"
  DifferentName _ _       -> "different-name"
  SurfaceIsName _         -> "surface-is-name"
  SurfaceIsLiteral _      -> "surface-is-literal"
  SurfaceIsObject _       -> "surface-is-object"
  SurfaceIsUniverse _     -> "surface-is-universe"
  SurfaceIsUniverseOpen _ -> "surface-is-universe-open"
  SurfaceIsPlaceholder _  -> "surface-is-placeholder"
  SurfaceIsHole _         -> "surface-is-hole"
  SurfaceIsApp _          -> "surface-is-app"
  SurfaceIsLambda _       -> "surface-is-lambda"
  SurfaceIsForall _       -> "surface-is-forall"
  SurfaceIsArrow _        -> "surface-is-arrow"
  SurfaceIsLet _          -> "surface-is-let"
  SurfaceIsAscription _   -> "surface-is-ascription"
  SurfaceIsTrusted _      -> "surface-is-trusted"
  SurfaceIsElim _         -> "surface-is-elim"
  SurfaceIsDo _           -> "surface-is-do"
  AppArgsAreExplicit _    -> "app-args-are-explicit"
  AppHeadIsName _         -> "app-head-is-name"
  AppHeadIsElim _         -> "app-head-is-elim"
  AppHeadIsTerm _         -> "app-head-is-term"
  LambdaBindsMore _       -> "lambda-binds-more"
  LambdaBindsOne _        -> "lambda-binds-one"
  LambdaIsAnnotated _     -> "lambda-is-annotated"
  LambdaIsBare _          -> "lambda-is-bare"
  LetIsAnnotated _        -> "let-is-annotated"
  LetIsBare _             -> "let-is-bare"

-- | Every test there is. A list and not a case split, so it cannot be total —
-- 'testWord' is what @-Wall@ guards, and "Thena.RuleSyntaxTests" checks this
-- list against it.
-- An argument-taking test appears here with a placeholder operand, which is
-- all 'testWord' and 'testOperands' read: this list says what tests /exist/,
-- not what any written one says.
everyTest :: [Test]
everyTest =
  [ GoalTypeIsPi, GoalTypeIsLet
  , SurfaceIsName (Lit (VText ""))
  , SurfaceIsLiteral (Lit (VText ""))
  , SurfaceIsObject (Lit (VText ""))
  , SurfaceIsUniverse (Lit (VText ""))
  , SurfaceIsUniverseOpen (Lit (VText ""))
  , SurfaceIsPlaceholder (Lit (VText ""))
  , SurfaceIsHole (Lit (VText ""))
  , SurfaceIsApp (Lit (VText ""))
  , SurfaceIsLambda (Lit (VText ""))
  , SurfaceIsForall (Lit (VText ""))
  , SurfaceIsArrow (Lit (VText ""))
  , SurfaceIsLet (Lit (VText ""))
  , SurfaceIsAscription (Lit (VText ""))
  , SurfaceIsTrusted (Lit (VText ""))
  , SurfaceIsElim (Lit (VText ""))
  , SurfaceIsDo (Lit (VText ""))
  , SurfaceIsSplit (Lit (VText ""))
  , SplitIsInduction (Lit (VText ""))
  , SplitIsCases (Lit (VText ""))
  , SplitHasArms (Lit (VText ""))
  , SplitHasNoArms (Lit (VText ""))
  , PatternIsName (Lit (VText ""))
  , PatternIsWildcard (Lit (VText ""))
  , PatternIsDot (Lit (VText ""))
  , BinderIsArgument (Lit (VText ""))
  , BinderIsHypothesis (Lit (VText ""))
  , BinderIsCopy (Lit (VText ""))
  , NumberIsPositive (Lit (VText ""))
  , SameName (Lit (VText "")) (Lit (VText ""))
  , DifferentName (Lit (VText "")) (Lit (VText ""))
  , AppArgsAreExplicit (Lit (VText ""))
  , AppHeadIsName (Lit (VText ""))
  , AppHeadIsElim (Lit (VText ""))
  , AppHeadIsTerm (Lit (VText ""))
  , LambdaBindsMore (Lit (VText ""))
  , LambdaBindsOne (Lit (VText ""))
  , LambdaIsAnnotated (Lit (VText ""))
  , LambdaIsBare (Lit (VText ""))
  , LetIsAnnotated (Lit (VText ""))
  , LetIsBare (Lit (VText ""))
  ]

-- | Every @do@ block written inside a surface literal these instructions hold,
-- resolved, and named for where it was found (MS5 phase 79).
--
-- **The load-time twin of what 'Thena.Instral.Ops.Play' does as it runs.** Both go
-- through 'resolveBlock' and both are handed the same language list, so they
-- cannot come to disagree about what a word means; what this adds is that the
-- answer is known before the machine starts, which is what lets a block be
-- validated and typed like any other body (@ms5\/CLOSEOUT.md@ 20).
--
-- **AND THE SAME SCOPE, WHICH IS NONE** (MS10 phase 267). That twinning is what
-- decides it: this reader has the rule file's scope and @Play@ has the
-- session's, so the only scope both can be given is the empty one, and a tag in
-- a played block is written whole. Every caller passes 'rootReading'
-- deliberately — see 'Thena.Driver.checkSurfaceBlocks'.
--
-- **It recurses**, because a block\'s own instructions may hold another surface
-- literal holding another block.
--
-- The name each block is given is the enclosing rule\'s with an index, so an
-- error in one says which block of which rule it was in.
surfaceBlocks
  :: Reading -> GlobalName -> [Instr]
  -> Either [RuleFault] [Rule]
surfaceBlocks rd g is = concat <$> traverse one (zip [0 :: Int ..] (blocksUnder is))
  where
    one (k, raws) = do
      -- **A block inside a surface region is in no file**, which is why its
      -- rule carries no origin and no written positions (MS12 phase 349): the
      -- region is lexed on its own, so a position in it is an offset into the
      -- region's text and not a line of the file the region was written in.
      body <- either (Left . faultsIn Nothing []) Right (resolveBlock rd nm [] raws)
      case [ ReturnInSurfaceBlock nm i | (i, instr) <- zip (writtenPositions body) body, returns instr ] of
        e : es -> Left (faultsIn Nothing [] (e : es))
        []     -> do
          inner <- surfaceBlocks rd nm body
          Right (Rule nm [] Nothing [] body Nothing [] : inner)
      where
        nm = rootName (unGlobal g ++ ", do block " ++ show (k + 1))

    returns i = case i of
      Do   (Return _)   -> True
      Bind _ _ (Return _) -> True
      _                 -> False

    unGlobal = nameDotted

-- | The written blocks inside every surface literal an instruction run holds.
blocksUnder :: [Instr] -> [[RawInstr]]
blocksUnder = concatMap one
  where
    one i = case i of
      Bind _ _ o -> inOp o
      Do       o -> inOp o

    inOp o = case o of
      Op.Lambda _ b -> blocksUnder b
      Op.Block b    -> blocksUnder b
      _             -> concatMap inOperand (operandsOf o)

    inOperand a = case a of
      Lit (VSurface z) -> blocksIn (Zipper.root z)
      Lit (VClosure _ b _) -> blocksUnder b
      ListOf os        -> concatMap inOperand os
      PairOf x y       -> inOperand x ++ inOperand y
      _                -> []

