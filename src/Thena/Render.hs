-- | **The system, as lines of text.**
--
-- 'Core', 'Partial', the machine and every error the driver can answer with,
-- back to something a reader can read. Rendering lives in one module per §2.5.
--
-- **This was "Thena.Repl" until MS7 phase 130.** The terminal left at phase
-- 125, and the name stayed behind on what was left — so a frontend that wanted
-- to print a term imported a module named after a program it had nothing to do
-- with, and @thena:view@ carried that name on its list. HIS ruling, 2026-09-28:
-- the old REPL is deprecated and /will be deleted/, so nothing that outlives it
-- may live in its namespace. The golden suite, @docs\/MANUAL.md@ and every
-- frontend that wants a line outlive it; "Thena.Repl" now holds only what does
-- not.
--
-- **This module is a frontend's /text/ door; "Thena.View" is its structured
-- one.** A frontend that wants lines takes them from here; a frontend that
-- wants to lay the system out itself takes views from there and need never
-- import this at all.
module Thena.Render
  ( Rendering (..)
  , rendering
  , renderingFor
  , renderingOf
  , renderingIn
  , renderCore
  , renderSurface
  , surfacePattern
  , renderLevel
  , renderPartial
  , renderPattern
  , renderInstr
  , renderValue
  , renderCursor
  , renderWhere
  , renderMachine
  , describe
  , renderSyntaxError
  , renderRuleError
  , renderInductive
  , renderRules
  , renderEliminator
  , renderResponse
  , renderLoadError
  , renderTrouble
  , renderTree
  , parseFailureReason
  , renderMatches
  , renderRuleClause
  , renderOperand
  ) where


import Thena.Files (Trouble (..))

import Thena.Core.Context (Context, Entry (..), entryType, entryVar, piOver)
import Thena.Core.Level
  ( LevelVar
  , Obligation (..)
  , Unmet (..)
  , levelVarName
  )
-- **'Thena.Core.Trust.Pending' and 'Thena.Development.Partial.Pending' are two
-- different things with one name**, so the trust classes are read qualified
-- here and nowhere else. The clash is a fact about this module, which prints
-- both the chain and the trust report; neither name is worth bending.
import Thena.Core.Trust
  ( TrustClaim (..)
  , TrustClass
  , TrustLevel (..)
  , TrustSite (..)
  )
import qualified Thena.Core.Trust as Trust
import Thena.Core.Term
  ( Core (..)
  , Literal (..)
  , GlobalName (..)
  , declarationNamed
  , InScope
  , nameDotted
  , rootScope
  , shortestEnding
  , Ident (..)
  , Scope
  , Var
  , freeVars
  , fresh
  , open
  , nameFromText
  )
import Thena.Development.Component (Component (..))
import Thena.Development.Cursor
  ( Crossing (..)
  , Cursor
  , Focus (..)
  , Part (..)
  , Slot (..)
  , Step (..)
  , TermStep (..)
  , context
  , expectedType
  , focus
  , prefix
  , rebuild
  )
import Thena.Development.Partial (Constraint (..), Partial (..))
import Thena.Driver
  ( CommandError (..)
  , MatchedRule (..)
  , Unfinished (..)
  , NotDone (..)
  , RuleFileError (..)
  , LoadError (..)
  , Response (..)
  , moduleText
  , ChoicePoint (..)
  , ChoiceAlt (..)
  , Session
  , Stop (..)
  , machineOf
  , SyntaxError (..)
  , Attempt (..)
  , Parked (..)
  , Quest (..)
  , Importing (..)
  )

import Thena.Engine
  ( Exec (..)
  , Frame (..)
  , Machine (..)
  , Question (..)
  , cursor
  , development
  , focusContext
  , knownTo
  )
import Thena.Errors
  ( BuildError (..)
  , ChainBlocker (..)
  , ObjectError (..)
  , DataBuildError (..)
  , Warning (..)
  , Clash (..)
  , ConversionFailure (..)
  , DevForm (..)
  , ElimError (..)
  , SpecialiseError (..)
  , RecursionError (..)
  , FailReason (..)
  , KernelError (..)
  , MoveError (..)
  , Position (..)
  , ResolveError (..)
  , Site (..)
  , TypeError (..)
  )
import Thena.Global.Declare (DeclareError (..), TokenClassError (..))
import Data.Maybe (fromMaybe)
import Thena.Language.Build (printTerm)
import qualified Thena.Language.Build as Build
import Thena.Language.Grammar (grammarName, typeFormerProductions, Grammar, GrammarError (..), GrammarProblem (..), ProductionProblem (..), RulePart (..), RuleProblem (..), Sort (..), universeSpelling)
import Thena.Language.Reader (ReadError (..))
import qualified Thena.Language.Earley as Earley
import Thena.Language.Regex (RegexError (..))
import Thena.Syntax.Print
  ( corePText
  , componentPText
  , dagger
  , Env
  , escapeChar
  , escapeRaw
  , escapeString
  , levelArgs
  , reachesIn
  , Naming (..)
  , naming
  , nameAt
  , renderLevel
  , renderLevelAtom
  , renderSurface
  , subscript
  , surfacePattern
  , tick
  )
import Thena.Surface.Concrete (PairingError (..), Plicity (..))
import Thena.Global.Env
  ( ConstructorDefinition (..)
  , GlobalEnv
  , InductiveDefinition (..)
  , constructorTarget
  , knownIn
  )
import Thena.Instral.Ops
  ( AnswerKind (..)
  , Identifier (..)
  , Instr (..)
  , Op
  , Operand (..)
  , RegionBit (..)
  , Rule (..)
  , Pattern (..)
  , Value (..)
  , operandsOf
  )
import Thena.Tactics.Specialise (binderWord)
import Thena.Rules (RuleBase (..), RuleError (..), RuleFault (..), patternKind)
import qualified Thena.Instral.Ops as Ops
import Thena.Syntax.Lexer (BlockKind (..), LexError (..), Pos (..), Token (..))
import Thena.Surface.Layout (LayoutError (..))
import Thena.Surface.Parser (SurfaceParseError (..))
import qualified Thena.Surface.Zipper as Zipper
import Thena.Syntax.Parser (ParseError (..))

import Data.Foldable (toList)
import Data.List (isPrefixOf, stripPrefix, intercalate, nub, partition)
import Thena.Instral.Type (Signature, Ty, renderSignature, renderTy)
import qualified Thena.Instral.Type as Ty
import Thena.Instral.Infer (renderInstralTypeError)

-- | A 'Trouble' as the lines it would have been printed as.
--
-- **The path is said once, and two responses say it themselves.**
-- 'RuleFileRefused' names its own file because 'Thena.Files.loadRuleFiles'
-- reads several at a time and the refusal has to say which; 'BasesIllTyped'
-- deliberately names none, because the program is every base at once (MS5 phase
-- 66c) and a site names the rule and the instruction inside it. Everything else
-- is about the contents of a file nobody has named yet, so this names it.
--
-- That is a fact about how the lines read, and it lives nowhere but here:
-- 'Trouble' does not know it and neither does "Thena.Files".
renderTrouble :: Session -> Trouble -> [String]
-- **An 'IOException' names the file itself**, so prefixing the path printed it
-- twice — @test/modules/Nowhere.thena: test/modules/Nowhere.thena: openFile:
-- does not exist@ — which contradicted the promise above. The prefix is kept
-- for an exception that does not name it (MS11 phase 284).
renderTrouble _ (Unreadable path e)
  | path `isPrefixOf` shown = [shown]
  | otherwise               = [path ++ ": " ++ shown]
  where shown = show e
renderTrouble _ (Stopped path e)     = renderLoadError path e
renderTrouble s (Unloadable path resp)  = case resp of
  RuleFileRefused {} -> renderResponse s resp
  BasesIllTyped {}   -> renderResponse s resp
  _                  -> map ((path ++ ": ") ++) (renderResponse s resp)

-- | Why a load stopped. It says only /where/ — the reason has already been
-- printed, because a stopped line renders like any other line.
renderLoadError :: FilePath -> LoadError -> [String]
renderLoadError path e = case e of
  LoadStopped n        -> [at n ++ "stopped here"]
  -- **It said /a load or an import/ until MS11 phase 296**, when an @import@
  -- and a @consult@ started being followed. The only 'NestedLoad' anything
  -- renders comes from "Thena.Files".@loadFile@, which refuses @:load@ alone.
  NestedLoad n         ->
    [at n ++ "a :load inside a loaded file is not followed"]
  UnansweredQuestion n -> [at n ++ "the file ended while this was still asking"]
  where
    at n = path ++ ":" ++ show n ++ ": "

renderResponse :: Session -> Response -> [String]
renderResponse s resp = let ren = renderingOf s in case resp of
  Blank          -> []
  RenderedSurface t -> [renderSurface t]
  ParsedObject t -> [renderTreeIn ren t]
  ParsingEntered lang ->
    [ "each line is an " ++ lang ++ " term: Tab shows what fits at the cursor, "
        ++ [Earley.placeholderChar] ++ " is a part not written yet, :done leaves" ]
  ParsingLeft lang -> ["done parsing " ++ lang]
  ObjectUnparsed lang text why -> [renderUnparsedIn ren lang text why]
  Rendered t     -> [renderCore ren (contextOf s) t]
  RenderedDev p  -> [renderPartial ren (contextOf s) p]
  Shown c        -> [renderCursor ren c]
  ShownData d cps -> renderInductive ren d cps
  ShownRules d   -> renderRules ren d
  ShownEliminator g ty  -> renderEliminator ren g ty
  ShownGlobal g lvs cs ps ty body -> renderGlobal ren g lvs cs ps ty body
  Where c        -> renderWhere ren c
  Inferred t ty  ->
    [renderCore ren (contextOf s) t ++ " : " ++ renderCore ren (contextOf s) ty]
  -- **The surface term as written, and the type elaborating it found** (MS4
  -- phase 43). The core term it built is deliberately not shown: it was rewound
  -- with the rest of the line, and naming a hole the session no longer has
  -- would invite a @goto@ into nothing.
  InferredSurface t ps ty ->
    [renderSurface t ++ " : " ++ signatureIn ren (contextOf s) ps ty]
  IllTyped e     -> renderTypeError ren e
  -- The two terms are restated, because with η a yes is printed about terms
  -- that still look different (§5.2).
  Converted a b why owed ->
    let q = renderCore ren (contextOf s) a
              ++ " ≟ " ++ renderCore ren (contextOf s) b
     in case why of
          -- A yes that holds only for some levels says so. Empty unless a bare
          -- @Type@ is involved, which is why no golden moved when this arrived.
          Nothing -> (q ++ "   yes") : map (("  provided " ++) . obligation) owed
          Just f  -> (q ++ "   no") : renderConversionFailure ren f
  -- Nothing to print: the caller reads the file and prints what that produced.
  LoadRequested _ -> []
  -- **Nothing of its own, like the other five requests**: what a replay has to
  -- say is the responses of the lines it submitted (MS11 phase 302).
  ReplayRequested _ -> []
  -- **The same, and for the same reason** (MS12 phase 317): what an abandon has
  -- to say is 'ImportAbandonedItem' and the module's own answer behind it, both
  -- of which @following@ produces after this line.
  AbandonRequested _ -> []
  Revalidated Nothing  -> ["valid"]
  Revalidated (Just e) -> renderKernelError ren e
  Extracted t          -> [renderCore ren [] t]
  -- **The warning comes under the line, as a load's warnings come under what
  -- it installed** (MS10 phase 264): the proof is open either way, and what
  -- the name will cost is a footnote to that.
  Proving g ty ws ->
    ("proving " ++ nameString ren g ++ " : " ++ renderCore ren [] ty)
      : map renderWarning ws
  -- **The report comes after the ∎ and only when there is one** (MS8 phase
  -- 151), so a proof that rests on nothing prints exactly the line it always
  -- did. @qed@ reports rather than refusing at the most relaxed rung — his
  -- ruling, 2026-10-06 — and this is where the reporting lands.
  Proved g lvs owed ty claims ->
    (nameString ren g ++ scheme ren lvs owed [] ty ++ "   ∎") : trustClaims ren claims
  Trusting lvl claims -> renderTrust ren lvl claims
  Suspended g   -> ["suspended " ++ nameString ren g]
  Resumed g     -> ["resumed " ++ nameString ren g]
  Abandoned g   -> ["abandoned " ++ nameString ren g]
  -- Show where it landed: an undo with no output looks like nothing happened.
  Undone        -> [renderCursor ren (cursor (development (machineOf s)))]
  Proofs cur ps -> renderProofs ren cur ps
  -- Nothing to print: the caller reads the file and prints what that produced.
  ProofRequested _ -> []
  -- **One line per declaration and nothing else** (MS4 phase 43). The op-level
  -- messages the run produced are already gone — 'Thena.Driver.loadProofSource'
  -- drops them on success — so what is left is the shape of the file.
  -- **The warnings come after what was loaded** (MS6 phase 98,
  -- @ms6\/SPEC.md@ §2.2), because they are remarks about declarations that
  -- went in: the file's shape is the answer, and a warning is a footnote to it.
  ProofLoaded nm ds blocks ws ->
    ("module " ++ nm)
      : map ("  declared " ++) ds
      ++ [ "  and " ++ plural blocks "do block" | blocks > 0 ]
      ++ map renderWarning ws
  -- **A MODULE THAT WENT IN AS FAR AS IT COULD** (MS12 phase 315, @~mgqwb@).
  -- The same shape 'ProofLoaded' has, because the same thing happened to what
  -- went in, and then what did not.
  --
  -- **ONE FAILURE AND N PENDING, NOT N+1 FAILURES** — his ruling of
  -- 2026-11-11. The first item that did not go through is the root and its own
  -- answer is printed in full, indented under it; the rest are named on one
  -- line and nothing is said about why, because nothing worked out why. A
  -- module whose third declaration broke would otherwise bury its own reason
  -- under forty-seven copies of /not in scope/.
  ProofLoadedPartly nm ds blocks ws unfin ->
    ("module " ++ nm)
      : map ("  declared " ++) ds
      ++ [ "  and " ++ plural blocks "do block" | blocks > 0 ]
      ++ map renderWarning ws
      ++ case unfin of
           [] -> []
           root : pending ->
             ( "  " ++ named root ++ " did not go in:" )
               : map ("    " ++) (renderNotDone ren s (unfinishedWhy root))
               ++ [ "  and " ++ plural (length pending) "more" ++ " pending: "
                      ++ intercalate ", " (map named pending)
                  | not (null pending) ]
    where
      -- **A declaration that declared nothing still has to be nameable**: an
      -- item may be a @do@ block or a grammar, which the summary cannot list,
      -- so the list is said where there is one and the word stands in where
      -- there is not.
      named u = case unfinishedDeclares u of
        [] -> "an item"
        xs -> intercalate ", " xs
  -- **A load that is standing still, and both ways out of it** (MS12 phase
  -- 309). What the run printed before it stopped comes first, as it would
  -- have on its own; then the yield's own message; then what to type.
  --
  -- **It says the module is waiting, which a bare yield message did not.** The
  -- un-built behaviour answered a plain 'Yielded' here and the session had
  -- already been rolled back, so the user was told control had been handed over
  -- and it had not been.
  ImportSuspended nm msgs ws msg ->
    msgs
      ++ map renderWarning ws
      ++ [ msg
         , "  elaborating " ++ nm ++ " — yield to carry on, :abandon to give this declaration up"
         ]
  -- Its twin for a second stop in the same load (MS12 phase 309): the wording
  -- says it carried on, so a user cannot read it as a second import starting.
  ImportResumed nm msgs ws msg ->
    msgs
      ++ map renderWarning ws
      ++ [ msg
         , "  still elaborating " ++ nm ++ " — yield to carry on, :abandon to give this declaration up"
         ]
  -- **It names what went** (MS12 phase 309, his ruling of 2026-11-11 that
  -- abandoning takes everything): a user who declared a lemma at the prompt
  -- during the suspension loses it with the module, and a message that did not
  -- say so would be the silent half of that.
  ImportAbandoned nm n mine ->
    ("abandoned the import of " ++ nm ++ ", and took " ++ plural n "declaration")
      : [ "  including yours: " ++ intercalate ", " (map (nameString ren) mine)
        | not (null mine) ]
  -- **It says where the import went and how to get it back** (MS12 phase 310,
  -- his ruling of 2026-11-11 that nothing unparks itself): the list is
  -- @:proofs@ and the word is the module's, so both halves of picking it up
  -- again are in the line that put it down.
  -- **It says what went and that the module did not** (MS12 phase 317, his
  -- ruling of 2026-11-14). 'ProofLoadedPartly' follows it and names the item
  -- among the unfinished, but it cannot know that a lemma of the user's went
  -- back with the elaboration — which is the half of 'ImportAbandoned''s
  -- message that is still true at this scope.
  ImportAbandonedItem nm ds mine ->
    ( "gave up "
        ++ (case ds of { [] -> "the declaration being elaborated" ; _ -> intercalate ", " ds })
        ++ " — the rest of " ++ nm ++ " carries on" )
      : [ "  and took " ++ plural (length mine) "declaration"
            ++ " of yours: " ++ intercalate ", " (map (nameString ren) mine)
        | not (null mine) ]
  ImportParked nm ->
    [ "parked the import of " ++ nm
    , "  it is in :proofs — :resume " ++ nm ++ " to carry on with it"
    ]
  -- Its twin. The wording is 'ImportSuspended''s, because what the user is
  -- holding afterwards is the same thing: a load standing in a yield.
  ImportPickedUp nm ->
    [ "picked the import of " ++ nm ++ " back up"
    , "  still elaborating " ++ nm ++ " — yield to carry on, :abandon to give this declaration up"
    ]
  -- Nothing to print: the caller reads the files and prints what that produced.
  RulesRequested _ -> []
  -- **Only what the line itself had to say** (MS11 phase 298): the act's own
  -- output comes from reading the file, and a @public@ in front of it is a
  -- remark about the line — so it is printed where the line was typed, before
  -- what the act produced.
  ConsultRequested _ ws -> map renderWarning ws
  -- **A caller's mistake, said plainly** (MS11 phase 273): a module that
  -- consults something reached a door that cannot read a file.
  ConsultsUnread ms ->
    [ "this module consults " ++ intercalate ", " (map moduleText ms)
        ++ ", and they were not read" ]
  -- Its twin (MS11 phase 274), and the same mistake one step further out.
  ImportsUnread ms ->
    [ "this module imports " ++ intercalate ", " (map moduleText ms)
        ++ ", and they were not read" ]
  -- Nothing to print: the caller resolves the name, reads the files and prints
  -- what that produced (MS11 phase 284).
  ImportRequested _ ws -> map renderWarning ws
  -- **It says so rather than saying nothing** (MS11 phase 284), for the reason
  -- @open@ at the prompt says @opened ‹namespace›@: a word that answered
  -- nothing would leave the user unable to tell it took.
  ModuleAlreadyIn m -> ["module " ++ moduleText m ++ " is already in"]
  -- **The path the walk took, so the loop is readable** (MS11 phase 274): the
  -- module that closed it is named twice, once at each end.
  ImportCycle ms ->
    [ "these modules import each other: "
        ++ intercalate " imports " (map moduleText ms) ]
  -- **The same shape for the same loop one act over** (MS11 phase 289).
  ConsultCycle ms ->
    [ "these rule bases publish each other: "
        ++ intercalate " publishes " (map moduleText ms) ]
  -- **The path the replay took** (MS11 phase 302), the script that closed the
  -- loop named at both ends. The paths as they were written, which is the only
  -- form the user can act on.
  ReplayCycle ps ->
    [ "these scripts replay each other: " ++ intercalate " replays " ps ]
  -- **Both names, because either one could be the typo** (MS11 phase 278): the
  -- file may be in the wrong place or the header may be wrong, and nothing here
  -- can tell which the user meant.
  -- **The module and every name of the clause that missed** (MS11 phase 306,
  -- @~htngj@), because a clause is written as a list and a reader fixing one
  -- typo wants the rest of them in the same breath. **The module is named
  -- first**, since what the clause asked for is only wrong relative to it.
  ImportSelectsUnoffered m gs ->
    [ moduleText m ++ " offers no " ++ intercalate ", " (map (nameString ren) gs) ]
  ModuleMisnamed reached header ->
    [ "imported as " ++ moduleText reached ++ ", but its header says "
        ++ moduleText header ]
  -- **The warnings come after the pool**, which is 'ProofLoaded''s rule for
  -- the other kind of file (MS11 phase 298): what went in is the answer and a
  -- warning is a footnote to it.
  BasesLoaded bs ws -> map loadedLine bs ++ map renderWarning ws
  BasesListed bs   -> renderBases bs
  RulesListed bs   -> renderRuleBases ren bs
  RuleFileRefused p e -> renderRuleFileError ren p e
  -- **No path on the first line**, because the program is every base at once
  -- (MS5 phase 66c) and a site names the rule and the instruction inside it.
  -- A typed entry, said without the rule it was wrapped in: the line is in
  -- front of you (MS5, reviewed 2026-09-12).
  EntryMistyped errs -> map (dropEntry . renderInstralTypeError) errs
  BasesIllTyped errs ->
    ("the rules do not type check:" : map (("  " ++) . renderInstralTypeError) errs)
  Helped rows   -> renderHelp rows
  Matched rs    -> renderMatches ren rs
  Fitting v ty fs -> renderFitting ren v ty fs
  Choices cs    -> renderChoices ren cs
  Ran msgs ws stop -> msgs ++ map renderWarning ws ++ renderStop ren s stop
  Failed e       -> [renderSyntaxError e]
  -- The same errors a rule file is refused with, said without the /in rule ‹r›,
  -- instruction ‹i›/ that a typed line has no use for (MS5 phase 62b).
  LineRefused es -> map (whatLineError . faultWhy) es
  Rejected e     -> [renderCommandError ren e]
  Quit           -> []

-- | Render with the counter the session holds, never with a smaller one: a
-- printer given a counter below the term's highest 'Var' mints a colliding
-- display name (phase 3's §7).

-- | The context a command's argument was resolved in, so that a 'Var' standing
-- for one of the development's binders prints as its name rather than as a
-- number. @:show@ renders from the root and needs no seed.
contextOf :: Session -> Context
contextOf = focusContext . development . machineOf

-- | Why an item in a partly-loaded module did not finish (MS12 phase 325).
--
-- **The text door's half of the narrowing.** 'Thena.Driver.unfinishedWhy' was a
-- whole 'Response' and this was 'renderResponse'; a 'NotDone' says the same two
-- things in a type a pane can also lay out, so the words here do not move.
renderNotDone :: Rendering -> Session -> NotDone -> [String]
renderNotDone ren s nd = case nd of
  ItStopped msgs ws stop -> msgs ++ map renderWarning ws ++ renderStop ren s stop
  ItWasAbandoned         -> [renderCommandError ren GaveItUp]

renderStop :: Rendering -> Session -> Stop -> [String]
renderStop ren s stop = case stop of
  Completed              -> []
  Waiting (Question p _) -> [p]
  -- **The message, then how to get out.** A yield takes every command the REPL
  -- has, so unlike a question it cannot say what it wants — what it can say is
  -- the one word that is not otherwise reachable from here.
  Yielded msg            -> [msg, "(yield to hand control back)"]
  Halted r               -> ["stuck: " ++ renderFailReason ren r]
  Refused e              -> ["refused: " ++ renderDeclareError ren e]
  Uncertified e          -> "the kernel refused it" : renderKernelError ren e
  -- **Not the kernel's answer, and it does not read like one** (MS8 phase 151).
  -- The kernel accepted the term; what refused it is the session's own setting,
  -- which is one word away from being changed.
  Untrusted lvl claims   -> "the trust level refused it" : renderTrust ren lvl claims
  -- The same words the prompt gives for the same two mistakes ('LineRefused'
  -- and 'EntryMistyped'), because a block is checked by the same checker —
  -- it is only reached later now (MS6 phase 104b).
  BlockRefused es        -> map (whatLineError . faultWhy) es
  BlockIllTyped errs     -> map (dropEntry . renderInstralTypeError) errs
  -- **The machine, and not a word about the spend** (phase 128). The number is
  -- for a job's pane; here the printed machine /is/ the sign that the run is not
  -- over, since every other outcome prints its own result instead.
  Paused _               -> renderMachine ren (contextOf s) (machineOf s)

-- --------------------------------------------------------------------------
-- Trust (MS8 phase 151)
-- --------------------------------------------------------------------------

-- | The level a session is at, then what is resting on it.
--
-- **The level is always printed, including when nothing rests on it**, because
-- a rung with an empty list under it is the answer a user is checking for.
renderTrust :: Rendering -> TrustLevel -> [TrustClaim] -> [String]
renderTrust ren lvl claims =
  ("trust: " ++ trustWord lvl)
    : if null claims then ["  resting on nothing"] else trustClaims ren claims

-- | His three settings, said as he says them.
--
-- **"no undischargeable trust" and never "safe"** — his instruction,
-- 2026-10-06: @Empty@ is provable using nothing but claims this rung admits, so
-- a word that promised soundness here would be promising something measurably
-- false. Only @no trust@ is a guarantee, and it says so by saying nothing more
-- than what it refuses.
trustWord :: TrustLevel -> String
trustWord lvl = case lvl of
  NoTrust                -> "no trust"
  NoUndischargeableTrust -> "no undischargeable trust"
  AnyTrust               -> "any trust"

-- | One claim in three lines: the verdict and the site it came from, then both
-- halves of the obligation.
--
-- **Both halves, and the site named.** The pair /is/ the obligation (his
-- observation, 2026-10-05) and @actual@ is what says whether the trust is still
-- load-bearing; and a verdict without its site misleads exactly where it
-- matters, because the same node is honest in a definition and a lie at a use.
trustClaims :: Rendering -> [TrustClaim] -> [String]
trustClaims ren = concatMap one
  where
    one c =
      [ "  " ++ verdict (claimClass c) ++ ", " ++ site c
      , "    claims " ++ renderCore ren (claimContext c) (claimClaimed c)
      , "    body   " ++ renderCore ren (claimContext c) (claimActual c)
      ]

    verdict :: TrustClass -> String
    verdict k = case k of
      Trust.Discharged      -> "discharged"
      Trust.Pending         -> "pending"
      Trust.Undischargeable -> "undischargeable"

    site c = case (claimSite c, claimRoute c) of
      (AtUse,        gs) -> "at the use of " ++ through gs
      (AtDefinition, []) -> "written here"
      (AtDefinition, gs) -> "in " ++ through gs

    through = intercalate " · " . map (nameString ren)

-- --------------------------------------------------------------------------
-- Errors, made readable
-- --------------------------------------------------------------------------

renderSyntaxError :: SyntaxError -> String
renderSyntaxError e = case e of
  -- MS6 phase 101. The line is the module's, counted from 1.
  BlockUnreadable r -> case r of
    HeaderWithoutWhere l -> line l ++ "a block's first line names it and ends in where"
    HeaderMalformed l -> line l ++ "a block's first line is its name and metavariables, separated by commas"
    ProductionWithoutArrow l -> line l ++ "a production is ‹name› -> ‹items›, or ‹name› : ‹metadata› -> ‹items›"
    -- MS8 phase 171: a @notation@ production names its own arguments.
    ParamMalformed l w ->
      line l ++ w ++ " is not a name or an ascribed one, ( ‹x› : ‹class› )"
    MetadataMalformed l t ->
      line l ++ t ++ " is not ‹x› as occurrence, ‹x› as binder or { ‹x›, … } as binders"
    BindingMalformed l w
      | null w -> line l ++ "a [ is never closed"
      | otherwise -> line l ++ w ++ " is not a binding form ‹E›[‹x›, …]"
    IndentedLess l -> line l ++ "this line is indented less than the productions above it"
    -- MS6 phase 108: a judgment's header and rules (§6.1, §6.4).
    JudgmentHeaderMalformed l -> line l ++ "a judgment's first line is ‹name› = ‹notation› where"
    RuleUnnamed l -> line l ++ "a rule starts with its name, ‹name›:, or with rule ‹name› where ∀ … ->"
    RuleWithoutLine l -> line l ++ "a rule needs a line of three or more - between its premises and its conclusion"
    RuleWithoutConclusion l -> line l ++ "a rule needs a conclusion below its line"
    QuantifierMalformed l -> line l ++ "rule ‹name› where is followed by ∀ (‹x› : ‹T›) … ->, with the -> ending its line"
    PremiseIndentedLess l -> line l ++ "a premise line starts where the first premise does, and a line indented further continues it"
    where line l = "line " ++ show l ++ ": "
  DeclarationsUnpaired (SignatureWithNoEquation x) ->
    x ++ " has a type but no definition — write " ++ x ++ " = ‹term› after it"
  -- **Numbered from one**, because the user counts instructions the way the
  -- printer numbers everything else, and the word is quoted back so the line is
  -- findable in a block that repeats an op.
  BlockIllFormed i w ->
    "instruction " ++ show (i + 1) ++ " of the do block gives " ++ w
      ++ " operands it does not take"
  DeclarationsUnpaired (EquationWithNoSignature x) ->
    x ++ " has a definition but no type — write " ++ x ++ " : ‹type› before it"
  LexFailed (LexError p c) ->
    at p ++ "unexpected character" ++ maybe "" (\ch -> " " ++ show ch) c
  ParseFailed (UnexpectedToken p t) -> at p ++ "unexpected " ++ describe t
  ParseFailed UnexpectedEndOfInput  -> "unexpected end of input"
  LayoutFailed (UnmatchedClose p) ->
    at p ++ "this } closes a block that was not opened with {"
  LayoutFailed (MissingClose _)   -> "unexpected end of input inside { }"
  SurfaceParseFailed (SurfaceUnexpectedToken p t) -> at p ++ "unexpected " ++ describe t
  SurfaceParseFailed SurfaceUnexpectedEndOfInput  -> "unexpected end of input"
  ResolveFailed (NotInScope n)      -> "not in scope: " ++ n
  -- **The same words as 'AmbiguousName'** (MS10 phase 249): the two are one
  -- refusal reached by two doors, and a user who met it in a term should not have
  -- to learn a second sentence for meeting it in a command.
  ResolveFailed (NameIsAmbiguous n gs) ->
    n ++ " is ambiguous here: it could be " ++ intercalate " or " gs
      ++ "\n  write the one you mean"
  ResolveFailed (NotACoreTerm f)    ->
    devForm f ++ " is part of a development, not a term"
  ResolveFailed (SpliceNotFilled x) ->
    "nothing is bound to " ++ x ++ ", so ${" ++ x ++ "} has nothing to stand for"
  ResolveFailed (LevelArgumentsOnALocal s) ->
    s ++ " is bound here, and only a definition has level parameters"
  ResolveFailed (NotAUniverse d)    ->
    d ++ " must be declared at a universe, as in \": Type\8320\""
  -- **Both names are written in full** (MS10 phase 264), because the shadowing
  -- case is exactly the one where their short spellings are the same word.
  ResolveFailed (TargetIsNotTheDatatype c (Just g) dn) ->
    c ++ " produces " ++ nameDotted g ++ ", not the datatype " ++ nameDotted dn
      ++ " being declared"
  ResolveFailed (TargetIsNotTheDatatype c Nothing _) ->
    c ++ " must produce the datatype being declared"
  ResolveFailed (TargetArgumentCount c want got) ->
    c
      ++ " should produce the datatype applied to "
      ++ show want
      ++ " argument(s), not "
      ++ show got
  ResolveFailed (ParameterNotPassedThrough c i) ->
    c ++ " must pass the parameter " ++ identString i ++ " through unchanged"
  ResolveFailed (NotADatatype d) ->
    d ++ " is not a declared datatype"
  ResolveFailed (WrongNumberOfEliminationParameters d want got) ->
    d ++ " has " ++ show want ++ " parameter(s), not " ++ show got
  ResolveFailed (WrongNumberOfMethods d want got) ->
    d ++ " has " ++ show want ++ " constructor(s), so this elim needs "
      ++ show want ++ " method(s), not " ++ show got
  ResolveFailed (WrongNumberOfEliminationIndices d want got) ->
    d ++ " has " ++ show want ++ " index/indices, not " ++ show got
  -- A tagged term literal in development-calculus text (MS6 phase 110): the
  -- same message the surface's reader gives, from the same renderer.
  ResolveFailed (NotAnObjectTerm why) -> renderObjectError why
  where
    at (Pos line col) = show line ++ ":" ++ show col ++ ": "

devForm :: DevForm -> String
devForm f = case f of
  AHole       -> "a hole"
  AGuess      -> "a guess"
  AConstraint -> "a constraint"

describe :: Token -> String
describe t = case t of
  TLambda     -> "λ"
  TOpen       -> "open"
  TConsult    -> "consult"
  TImport     -> "import"
  TExporting  -> "exporting"
  TPrivate    -> "private"
  TPublic     -> "public"
  TNamespace  -> "namespace"
  THiding     -> "hiding"
  TRenaming   -> "renaming"
  TLanguage   -> "language"
  TContext    -> "context"
  TJudgment   -> "judgment"
  TNotation   -> "notation"
  TBlock k _  -> case k of
    LanguageBlock -> "a language block"
    ContextBlock  -> "a context block"
    JudgmentBlock -> "a judgment block"
    NotationBlock -> "a notation block"
  -- Never lexed; "Thena.Driver" inserts it at a rule file's column 1.
  TChar c     -> show c
  TSpread     -> "..."
  TDot        -> "."
  TLBracket   -> "["
  TRBracket   -> "]"
  TComma      -> ","
  TForall     -> "∀"
  TArrow      -> "->"
  TLParen     -> "("
  TRParen     -> ")"
  TColon      -> ":"
  TLBrace     -> "{"
  TRBrace     -> "}"
  TSemi       -> ";"
  TEquals     -> "="
  TQuery      -> "?"
  TGuessed    -> "≐"
  TPending    -> "▸"
  TTurnstile  -> "⊢"
  TEquate     -> "≟"
  TLet        -> "let"
  TIn         -> "in"
  TElim       -> "elim"
  TTrusted    -> "trusted"
  TInduction  -> "induction"
  TCase       -> "case"
  TOf         -> "of"
  TWhere      -> "where"
  TData       -> "data"
  TModule     -> "module"
  TDo         -> "do"
  TDashes     -> "--"
  TRule       -> "rule"
  TWhen       -> "when"
  TAt         -> "at"
  TNeck       -> ":-"
  TNumber k   -> show k
  TString txt -> show txt
  TRegex r    -> "/" ++ r ++ "/"
  TUniverse k   -> "Type" ++ subscript k
  TUniverseOpen -> "Type"
  TIdent s    -> s
  TQIdent ps  -> intercalate "." ps
  -- The tagged-region tokens (MS5 phase 60). A region's own contents are raw
  -- text, so what a reader needs back is the region's shape rather than its
  -- characters: the tag they wrote, and the two things that punctuate it.
  TTagOpen tag  -> tag ++ "`"
  TTagOpenAt tag prod -> tag ++ "[" ++ prod ++ "]`"
  TTagClose     -> "`"
  TRaw txt      -> txt
  TEscapeOpen   -> "$" ++ ['{']
  TEscapeClose  -> ['}']

-- --------------------------------------------------------------------------
-- Terms, made readable (§2.6)
-- --------------------------------------------------------------------------

-- | **What a render carries and does not change** (MS6 closeout 36, phase 145).
--
-- Every printer below needs two things that are fixed for the whole of one
-- render: the installed grammars, so that a term of an object language prints
-- in its own notation (MS6 phase 110), and the session's name counter, because
-- descending a term means 'open'ing a 'Scope' and only 'fresh' mints the 'Var'
-- that needs. Phase 110 threaded both through about thirty functions as a
-- leading @[Grammar] -> Int@; this is that pair, named.
--
-- **'Env' is deliberately not in here.** It changes at every binder, which is
-- the whole of what distinguishes it from these two, so it stays a separate
-- argument — his agreement, 2026-09-22: /"sounds better"/.
--
-- **Build it with 'renderingOf' wherever there is a 'Session'.** The counter
-- must come from the session: a caller cannot pick a safe number by looking at
-- the term, because 'Var'\'s constructor is hidden (§2.6, §3.4), and seeding it
-- at zero can collide with a 'Var' the term already uses and silently rename
-- the wrong thing. The constructor is exported anyway, for tests that seed it
-- deliberately and for a caller holding a 'Machine' rather than a 'Session' —
-- §3.4's line about not reaching for a type to make every misuse
-- unconstructible.
data Rendering = Rendering
  { renderingGrammars :: [Grammar]
  , renderingNames    :: Int
  , renderingScope    :: InScope
    -- ^ **where the reader of this text is standing** (MS10 phase 254): the
    -- namespaces they are inside and the ones they have opened. It is what
    -- lets a name print as the shortest ending that still means it, so
    -- @Nat.zero@ is @zero@ after @open Nat@ — see
    -- 'Thena.Core.Term.shortestEnding'.
  , renderingKnown    :: GlobalName -> Bool
    -- ^ what the environment answers to, which is the other half of the same
    -- question: an ending is only short enough if it still resolves.
    --
    -- **A function and not the environment**, because the predicate is the
    -- machine's own ('Thena.Engine.knownTo') and a second copy of it here
    -- could disagree with the resolver.
  }

-- | A rendering that knows no environment and has nothing open — **every name
-- prints with its whole path**.
--
-- **What a caller holding neither a session nor a machine gets**, which is most
-- of the suite: a test that renders a term against a hand-built context is
-- asking what the term is, not how a particular reader would write it.
rendering :: [Grammar] -> Int -> Rendering
rendering gs n = Rendering gs n rootScope (const False)

-- | A rendering that knows an environment and a scope, without a machine.
--
-- **What a caller that reads its own output back wants**: printing in one scope
-- and reading in another is not a round trip, and a test that did it would be
-- asserting something nobody does.
renderingFor :: [Grammar] -> Int -> GlobalEnv -> InScope -> Rendering
renderingFor gs n env sc = Rendering gs n sc (knownIn env)

-- | The rendering a session is in — **the one a frontend wants**.
renderingOf :: Session -> Rendering
renderingOf s = renderingIn (machineOf s)

-- | The rendering a machine is in, for callers inside the library that hold one.
renderingIn :: Machine -> Rendering
renderingIn m = Rendering (grammars m) (names m) (scope m) (knownTo m)


-- | Where a term is being printed, which decides whether it needs parentheses.
data Prec
  = AtTop   -- ^ λ, ∀, an arrow and let are all fine here
  | AtApp   -- ^ the function side of an application
  | AtAtom  -- ^ the argument side of an application
  deriving (Eq, Ord)

-- | Render a term.
--
-- Takes the session's name counter because it must 'open' every 'Scope' to
-- descend, 'open' needs a 'Var', and only 'fresh' mints one. It cannot inspect
-- the term's existing 'Var's to pick a safe number instead — 'Var'\'s
-- constructor is hidden (§2.6, §3.4).
renderCore :: Rendering -> Context -> Core -> String
renderCore ren ctx = go ren (envOf ctx) AtTop

-- | __The one thing a mismatch can say beyond the two types it names__ (MS9
-- phase 229).
--
-- A method the specialiser could not simplify keeps the equation no transition
-- applied to, so an arm's body is checked against @Eq … -> X@ where the author
-- wrote an @X@ — and @X and Eq … -> X cannot be made equal@ names neither the
-- argument that is missing nor its type. On
-- @mk : ∀ (a b : String) -> P (String.append a b)@ split at
-- @P (String.append x y)@ that is the whole of what the reader is told, and the
-- repair — one @\\ q ->@ in the arm — is invisible. @~2d9xj@ is the item.
--
-- __Read off the two types and nothing else, and said in neither direction.__
-- It reports what the two differ BY, never where the Π came from: a renderer
-- that guessed at the cause would say the same sentence for every
-- under-applied term.
--
-- __Symmetric because a 'Mismatch' is__: every one in the system comes from
-- "Thena.Core.Unify", where the two sides are the halves of a unification
-- problem and @related@ may hand them over either way round. So the sentence
-- names the shorter side rather than /the term/ or /the expected type/, neither
-- of which this constructor distinguishes.
owedArgument :: Rendering -> Context -> Core -> Core -> [String]
owedArgument ren ctx a b = case (a, b) of
  (Pi{}, Pi{})    -> []
  (_, Pi _ dom _) -> [differ dom]
  (Pi _ dom _, _) -> [differ dom]
  _               -> []
  where
    differ dom =
      "they differ by one argument, which the shorter side has to take first: "
        ++ renderCore ren ctx dom

-- | The scope a context is, as a printer sees it — innermost first.
--
-- __A variable that is definitionally another variable prints as that one__
-- (MS9 phase 236, his direction of 2026-10-29). @fill@ parks every elaborated
-- argument in a @=@-binding, so a term the user wrote arrives here with a name
-- the elaborator minted standing where the user's variable stood: @.(s q)@
-- against a forced @p@ refused with @s a and p cannot be made equal@, naming an
-- @a@ that is in no source file. The entry is always @a = refined1@ and
-- @refined1 = q@ — every link one variable equal to another and nothing else —
-- so the chain is collapsed by giving the alias the name its endpoint already
-- has, and the message says @s q and p@. Nothing about the term changes; this
-- is a display name and the development still holds every binding.
--
-- __It is one rule for every definition, not a rule about generated names.__
-- Whether a @=@-binding was minted by @fill@ or written by the user naming a
-- forced position is not a distinction this module can draw — the name is a
-- string a rule asked @fresh-name@ for either way — and inventing the
-- distinction is the special case the first design principle forbids. So a
-- forced position the user named @k@ where the split determined @n@ prints as
-- @n@ too. That is the same term under the name the reader can also see, which
-- is the trade this takes: the alias loses a name that was equal to another,
-- where before every refusal lost the name the user actually typed.
--
-- __The chain costs nothing to follow__ because the fold already runs
-- outermost-first and a definiens may only mention variables bound before it,
-- so an alias's endpoint is in @e@ by the time the alias is reached.
envOf :: Context -> Env
envOf = foldl add []
  where
    add e entry =
      let (v, hint) = case entry of
            Hypothesis x (Ident h) _   -> (x, h)
            Definition x (Ident h) _ _ -> (x, h)
       in (v, nameFor e entry hint) : e

    -- __The alias keeps its own word for reaching and borrows one for showing__
    -- (his ruling of 2026-11-20): the word a reader types still has to find
    -- the entry it finds, so only the shown half is borrowed. Judged on the
    -- borrowed word instead, the alias would mark its own endpoint dead.
    nameFor e entry hint = case entry of
      Definition _ _ (Free w) _
        | Just n <- lookup w e -> Naming hint (namingShown n)
      _                        -> naming hint

go :: Rendering -> Env -> Prec -> Core -> String

-- **A term of an object language prints in that language's notation** (MS6
-- phase 110): @LC`( λ x : ι . x )`@ rather than @abs "x" base (var "x")@, and
-- a judgment the same, because a judgment is a production too. What the
-- notation cannot write stands in a splice, printed by this same function, so
-- a goal about an open term reads @LC`( ${M} ${N} )`@.
--
-- **A literal is atomic**, so it needs no parentheses at any precedence.
go ren@(Rendering gs _ _ _) env _ term
  | Just txt <- printTerm gs (renderingScope ren) (go ren env AtTop) term = txt
go ren@(Rendering _ n _ _) env prec term = case term of
  Bound i               -> "‹bound " ++ show i ++ "›"
  Free v                -> nameAt v env
  Global g ls -> nameString ren g ++ levelArgs ls
  Universe l            -> renderLevel l

  -- A literal prints as it is written (MS6 phase 97a). Not @show@: Haskell
  -- escapes more than 'Thena.Syntax.Lexer' reads back — a tab inside a string
  -- literal is legal there and @show@ would render it @\t@, which the lexer
  -- refuses. 'escapeString' and 'escapeChar' escape exactly what the lexer
  -- unescapes, so printing and reading are inverse (the round trip is a test).
  Primitive l           -> case l of
    LString s -> escapeString s
    LChar c   -> escapeChar c
    LInt k    -> show k
    LRegex r  -> "/" ++ r ++ "/"   -- the text as written, escapes and all

  App f a -> parensIf (prec > AtApp) (go ren env AtApp f ++ " " ++ go ren env AtAtom a)

  Lam {} -> parensIf (prec > AtTop) ("λ " ++ chainLam ren env [] term)

  Pi _ dom sc
    | dependent n sc -> parensIf (prec > AtTop) ("∀ " ++ chainPi ren env [] term)
    | otherwise ->
        let (v, n1) = fresh n
         in parensIf (prec > AtTop)
              (go (ren { renderingNames = n1 }) env AtApp dom ++ " -> " ++ go (ren { renderingNames = n1 }) env AtTop (open v sc))

  Let (Ident hint) val ty sc ->
    let (v, n1) = fresh n
        name    = hint
     in parensIf (prec > AtTop) $
          "let " ++ name
            ++ " = " ++ go (ren { renderingNames = n1 }) env AtTop val
            ++ " : " ++ go (ren { renderingNames = n1 }) env AtTop ty
            ++ " in " ++ go (ren { renderingNames = n1 }) ((v, naming name) : env) AtTop (open v sc)

  -- A 'Canonical' prints as its own wrapper applied — @succ zero@, not a
  -- bracketed internal form. DECIDED by the user 2026-08-22.
  --
  -- The user never writes a 'Canonical' and the resolver never builds one
  -- (§3.6), so before phase 7 nothing could put one in front of a reader and
  -- this branch printed @‹succ zero›@, deliberately unreadable-back. Phase 7's
  -- committed @reduce@ changed that: δ on a former wrapper followed by β puts
  -- a 'Canonical' into the development itself — the thing @:show@ prints,
  -- @:undo@ will snapshot (phase 13) and @certify@ will read (phase 12) — so
  -- an internal form is no longer an internal form.
  --
  -- **The cost, stated rather than hidden: this is the one place
  -- @parse . print@ is not the identity on the nose.** @Canonical "succ" [z]@
  -- prints @succ z@, which re-reads as @App (Global "succ") z@ — δβ-convertible
  -- to what was printed, not structurally equal to it. §2.6 carries the
  -- qualification. Giving 'Canonical' a spelling of its own was the
  -- alternative and §12 invariant 6 forbids it: two spellings of a saturated
  -- former application is exactly what that invariant exists to prevent.
  Canonical fn ls as
    | null as   -> nameString ren fn ++ levelArgs ls
    | otherwise ->
        parensIf (prec > AtApp)
          (unwords ((nameString ren fn ++ levelArgs ls) : map (go ren env AtAtom) as))

  -- @elim d (params) motive (methods) (indices) target@ (§2.6, phase 7) —
  -- positional, in 'Eliminate'\'s own field order, each group parenthesized
  -- so a motive or a target cannot be mistaken for the start of the next
  -- group the way an unparenthesized term could.
  Eliminate dn ls ps m ms is t | let d = nameString ren dn ->
    parensIf (prec > AtTop) $
      unwords
        [ "elim", d ++ levelArgs ls
        , atoms ps
        , go ren env AtAtom m
        , atoms ms
        , atoms is
        , go ren env AtAtom t
        ]
    where
      atoms = paren . unwords . map (go ren env AtAtom)
      paren s = "(" ++ s ++ ")"

  -- @trusted claimed actual body@ (MS8 phase 149) — **all three, because that
  -- is the Core notation he fixed on 2026-10-05**, and @actual@ is the half
  -- that says whether the trust is still load-bearing. Printing only the claim
  -- would hide exactly the thing a reader wants.
  --
  -- **It prints like an application and re-reads like one too far**: phase
  -- 150's surface form takes two operands, so this is a second place where
  -- @parse . print@ is not the identity on the nose — the same qualification
  -- 'Canonical' carries above, for the same reason (the internal form has a
  -- field the written form derives).
  Trusted claimed actual body ->
    parensIf (prec > AtApp) $
      unwords
        [ "trusted"
        , go ren env AtAtom claimed
        , go ren env AtAtom actual
        , go ren env AtAtom body
        ]

-- | Does the scope's variable actually occur? This is the whole of the
-- @S -> B@ versus @∀ (x : S) -> B@ decision (§2.6).
dependent :: Int -> Scope Core -> Bool
dependent n sc = let (v, _) = fresh n in v `elem` freeVars (open v sc)

-- | A run of λs prints as one λ with several binder groups.
chainLam :: Rendering -> Env -> [String] -> Core -> String
chainLam ren@(Rendering _ n _ _) env acc term = case term of
  Lam (Ident hint) dom sc ->
    let (v, n1) = fresh n
        name    = hint
        group   = "(" ++ name ++ " : " ++ go (ren { renderingNames = n1 }) env AtTop dom ++ ")"
     in chainLam (ren { renderingNames = n1 }) ((v, naming name) : env) (group : acc) (open v sc)
  _ -> unwords (reverse acc) ++ " -> " ++ go ren env AtTop term

-- | The same for ∀, except that a non-dependent 'Pi' ends the run — it goes on
-- to render as @S -> B@ through 'go'.
chainPi :: Rendering -> Env -> [String] -> Core -> String
chainPi ren@(Rendering _ n _ _) env acc term = case term of
  Pi (Ident hint) dom sc
    | dependent n sc ->
        let (v, n1) = fresh n
            name    = hint
            group   = "(" ++ name ++ " : " ++ go (ren { renderingNames = n1 }) env AtTop dom ++ ")"
         in chainPi (ren { renderingNames = n1 }) ((v, naming name) : env) (group : acc) (open v sc)
  _ -> unwords (reverse acc) ++ " -> " ++ go ren env AtTop term

parensIf :: Bool -> String -> String
parensIf True s  = "(" ++ s ++ ")"
parensIf False s = s

-- --------------------------------------------------------------------------
-- Developments, made readable (§2.7)
-- --------------------------------------------------------------------------

-- | One rendered line: whether the focus is on it, how far it is indented, and
-- its text. The two development printers differ only in what they do with the
-- first field.
data Line = Line Bool Int String

-- | The way from here to the focus: the prefix steps still to walk, and what is
-- at the end of them. 'Nothing' means the focus is not in this subtree at all.
--
-- This is what lets ':show' mark the focus without consulting 'context' —
-- display names are accumulated structurally, from the root down, and a guess
-- body is entered without its own hole's name (§4.5, phase 3 §7.2).
type Route = Maybe ([Step], Focus)

-- | One chain link per line, at the current indent; a guess body indented one
-- level inside its parentheses. Structural breaks only — no width, no reflow.
renderPartial :: Rendering -> Context -> Partial -> String
renderPartial ren ctx = layout . goP ren (envOf ctx) 0 Nothing
  where
    layout = intercalate "\n" . map (\(Line _ ind t) -> pad ind ++ t)

-- | The development with the focus marked (§4.0 J1) — @:show@.
--
-- The marker is chain-link precision: it names the link the focus is in, and
-- @:where@ says where inside it. Rendered from the root with no seed context,
-- because rendering from the root introduces every binder on the way down.
renderCursor :: Rendering -> Cursor -> String
renderCursor ren cur = intercalate "\n" (map gutter lines')
  where
    lines' = goP ren [] 0 (Just (toList (prefix cur), focus cur)) (rebuild cur)
    -- A different glyph from the ▸ that ends a constraint line and separates
    -- the breadcrumb: those are §2.7's "then", and this is not that.
    gutter (Line marked ind t) = (if marked then "▶ " else "  ") ++ pad ind ++ t

goP :: Rendering -> Env -> Int -> Route -> Partial -> [Line]
goP ren env ind route p = case p of
  Trailing t -> [Line (isHere route) ind (trailing ren env t)]

  Pending k rest ->
    Line (isHere route) ind (renderConstraint ren env k ++ " ▸")
      : goP ren env ind (past route) rest

  Under c rest ->
    let (text, env') = link ren env c
        after = goP ren env' ind (onward route) rest
     in Line (isHere route) ind text
          : case c of
              -- The body is rendered in 'env' WITHOUT the hole's own name,
              -- matching Γ_(?x ≐ P : S . p) = Γ_P (§4.5). Getting this wrong is
              -- invisible unless the body binds the hole's identifier — see
              -- phase 3's §7.2.
              Guess _ _ g _ ->
                goP ren env (ind + 2) (inward route) g ++ Line False ind ") in" : after
              _ -> after

-- | The line a chain link prints as, and the environment for what follows it.
--
-- A guess prints as its opening line only; its body is separate lines and the
-- caller places them. Shared with @:where@, which prints exactly this line for
-- a component focus.
link :: Rendering -> Env -> Component -> (String, Env)
link ren env c = (text, (v, naming name) : env)
  where
    (v, hint) = bound c
    name      = hint
    text      = case c of
      Assume _ _ ty     -> "λ (" ++ name ++ " : " ++ go ren env AtTop ty ++ ") ->"
      Define _ _ val ty ->
        "let " ++ name ++ " = " ++ go ren env AtTop val
          ++ " : " ++ go ren env AtTop ty ++ " in"
      Claim _ _ ty      -> "let ? " ++ name ++ " : " ++ go ren env AtTop ty ++ " in"
      Guess _ _ _ ty    -> "let ? " ++ name ++ " : " ++ go ren env AtTop ty ++ " ≐ ("
      -- The same spelling a core Π's binder has, for the reason the λ line
      -- above has a core λ's: the DC's concrete syntax reads a leading binder
      -- run as components (§2.7, "Thena.Syntax.Resolve"'s @partial@), so what
      -- is printed here is what is parsed back.
      Quantify _ _ ty   -> "∀ (" ++ name ++ " : " ++ go ren env AtTop ty ++ ") ->"

-- | The variable a component binds, and the name it would like.
bound :: Component -> (Var, String)
bound c = case c of
  Assume v (Ident h) _   -> (v, h)
  Define v (Ident h) _ _ -> (v, h)
  Claim  v (Ident h) _   -> (v, h)
  Guess  v (Ident h) _ _ -> (v, h)
  Quantify v (Ident h) _ -> (v, h)

isHere :: Route -> Bool
isHere (Just ([], _)) = True
isHere _              = False

-- | Each of the three follows one kind of step and refuses the others, so a
-- route can never be handed to the wrong part of a link.
onward, past, inward :: Route -> Route
onward (Just (Along _ : ss, f))      = Just (ss, f)
onward _                             = Nothing
past   (Just (Past _ : ss, f))       = Just (ss, f)
past   _                             = Nothing
inward (Just (IntoGuess {} : ss, f)) = Just (ss, f)
inward _                             = Nothing

-- --------------------------------------------------------------------------
-- Where the focus is (§4.0 J2) — @:where@
-- --------------------------------------------------------------------------

-- | The focused form, the path that reaches it, Γ, and the type — §4.5's hover
-- panel, in text.
--
-- The type section is absent when the structure does not carry one. That is not
-- a failure to look: deriving a type for an arbitrary core subterm is @infer@'s
-- job and arrives at phase 8. See 'Thena.Development.Cursor.expectedType'.
renderWhere :: Rendering -> Cursor -> [String]
renderWhere ren cur =
  section "focus"   [focusText]
    ++ section "path"    [intercalate " ▸ " ("root" : map crumb crumbs ++ coreCrumbs)]
    ++ section "context" (if null ctx then ["(nothing in scope)"] else map entry ctx)
    ++ maybe [] (\t -> section "type" [go ren env' AtTop t]) (expectedType cur)
  where
    section heading ls = heading : map ("  " ++) ls

    ctx           = context cur
    (env, crumbs) = walkSteps (toList (prefix cur))

    (env', coreCrumbs, focusText) = case focus cur of
      OnComponent c  -> (env, [], fst (link ren env c))
      OnConstraint k -> (env, [], renderConstraint ren env k)
      OnTerm x ts t  ->
        let (e, ws) = walkTerm env (toList ts)
         in (e, crossingWord x : ws, go ren e AtTop t)

    -- __A row whose word no longer reaches it is marked and still listed__ —
    -- his ruling of 2026-11-20. A marked occurrence with no row to point at
    -- would leave the reader nothing to look up.
    entry e = case e of
      Hypothesis v _ ty ->
        nameAt v env' ++ " : " ++ go ren env' AtTop ty
      Definition v _ val ty ->
        nameAt v env' ++ " = " ++ go ren env' AtTop val ++ " : " ++ go ren env' AtTop ty

    -- __The path is read from the focus__, which is where @goto@ is typed, so a
    -- step whose word something nearer has taken is marked there too.
    crumb (Just v, w) | not (reachesIn v env') = w ++ [dagger]
    crumb (_, w)                               = w

-- | Walk the prefix root first, collecting display names and breadcrumb words.
--
-- It builds the same names 'goP' builds, in the same order and by the same
-- rule, so the two agree wherever they overlap. A guess adds a crumb and no
-- name, which is §4.5's Γ rule showing up in the display for the same reason it
-- shows up in 'context'.
walkSteps :: [Step] -> (Env, [(Maybe Var, String)])
walkSteps = foldl add ([], [])
  where
    add (env, crumbs) s = case s of
      Along c ->
        let (v, hint) = bound c
         in ((v, naming hint) : env, crumbs ++ [(Just v, hint)])
      Past _ -> (env, crumbs ++ [(Nothing, "≟")])
      -- A guess adds a crumb and no name, so there is no variable here to ask
      -- about: the word is the hole's own identifier, freshened against the
      -- development when the hole was built.
      IntoGuess _ (Ident hint) _ _ -> (env, crumbs ++ [(Nothing, "≐ " ++ hint)])

-- | The same for the core path. Only the three binder steps add a name.
walkTerm :: Env -> [TermStep] -> (Env, [String])
walkTerm env0 = foldl add (env0, [])
  where
    add (env, crumbs) s = case binderOf s of
      Nothing        -> (env, crumbs ++ [partWord (partOf s)])
      Just (v, hint) ->
        ((v, naming hint) : env, crumbs ++ [partWord (partOf s)])

binderOf :: TermStep -> Maybe (Var, String)
binderOf s = case s of
  IntoPiCod   v (Ident h) _   -> Just (v, h)
  IntoLamBody v (Ident h) _   -> Just (v, h)
  IntoLetBody v (Ident h) _ _ -> Just (v, h)
  _                           -> Nothing

-- | Which field a step descended into. The positions are one-based, matching
-- what the user types.
partOf :: TermStep -> Part
partOf s = case s of
  IntoFun {}                    -> Fun
  IntoArg {}                    -> Arg
  IntoPiDom {}                  -> Dom
  IntoPiCod {}                  -> Cod
  IntoLamDom {}                 -> Dom
  IntoLamBody {}                -> Body
  IntoLetValue {}               -> Val
  IntoLetType {}                -> Type
  IntoLetBody {}                -> Body
  IntoCanonArg _ _ before _       -> CanonArg (length before + 1)
  IntoElimParam _ _ before _ _ _ _ _ -> Param (length before + 1)
  IntoElimMotive {}             -> Motive
  IntoElimMethod _ _ _ _ before _ _ _ -> Method (length before + 1)
  IntoElimIndex _ _ _ _ _ before _ _  -> Index (length before + 1)
  IntoElimTarget {}             -> Target
  IntoTrustedClaimed {}         -> Claimed
  IntoTrustedActual {}          -> Actual
  IntoTrustedBody {}            -> Body

-- | A 'Part' as the user types it (§4.7, and "Thena.Driver"'s @partWords@).
partWord :: Part -> String
partWord p = case p of
  Fun        -> "fun"
  Arg        -> "arg"
  Dom        -> "dom"
  Cod        -> "cod"
  Val        -> "val"
  Type       -> "type"
  Body       -> "body"
  Motive     -> "motive"
  Target     -> "target"
  Claimed    -> "claimed"
  Actual     -> "actual"
  Param k    -> "param " ++ show k
  Method k   -> "method " ++ show k
  Index k    -> "index " ++ show k
  CanonArg k -> "arg " ++ show k

-- | A 'Trailing' term that is itself a binder would re-read as another chain
-- link, so it is quoted. This is longest prefix's escape hatch, and it is what
-- keeps print-then-read stable (§2.7).
-- **A Π is one of them, and was missing until MS10 phase 266.** A leading @∀@
-- run is components exactly as a leading @λ@ run is (MS4 phase 41f), so a bare
-- trailing Π re-read as a quantify link and a trailing variable — a different
-- development, printed identically. `DECISIONS.md` has said since then that a
-- development whose trailing term is a bare Π needs corners to be *written*;
-- the printer was not writing them.
trailing :: Rendering -> Env -> Core -> String
trailing ren env t = case t of
  Lam {} -> quoted
  Pi {}  -> quoted
  Let {} -> quoted
  _      -> go ren env AtTop t
  where
    quoted = coreRegion (go ren env AtTop t)

-- | __A core term written as a term of the @core@ language__ (MS10 phase 269,
-- `~3t63k`), which is the one spelling there is: @⌜ t ⌝@ was the other and is
-- gone.
--
-- **The text is escaped, which corners did not have to be.** A region ends at
-- the first unescaped backtick, and a printed core term holds backticks
-- whenever it holds a tagged literal — so @core\`LC\\\`x\\\`\`@ is what a
-- development whose trailing term is an object term prints as, and it reads
-- back. 'Thena.Syntax.Print.escapeRaw' is the lexer's own list, so the printer
-- cannot drift from the scanner.
coreRegion :: String -> String
coreRegion src = "core" ++ [tick] ++ concatMap escapeRaw src ++ [tick]

-- | The one fragment change, named for what was crossed into.
crossingWord :: Crossing -> String
crossingWord x = case x of
  TrailingTerm  -> "the term"
  InSlot slot _ -> case slot of
    TypeOfAssume  _ (Ident h)   -> "type of " ++ h
    TypeOfDefine  _ (Ident h) _ -> "type of " ++ h
    ValueOfDefine _ (Ident h) _ -> "val of "  ++ h
    TypeOfClaim   _ (Ident h)   -> "type of " ++ h
    TypeOfGuess   _ (Ident h) _ -> "type of " ++ h
    TypeOfQuantify _ (Ident h)  -> "type of " ++ h

renderConstraint :: Rendering -> Env -> Constraint -> String
renderConstraint ren env (Equate xi s t ty) =
  let (groups, env') = telescopeOf ren env xi
   in concatMap (++ " ") groups
        ++ "⊢ " ++ go ren env' AtTop s
        ++ " ≟ " ++ go ren env' AtTop t
        ++ " : " ++ go ren env' AtTop ty

-- | Ξ prints as §2.6 binder groups, outermost first, each scoping over the rest.
telescopeOf :: Rendering -> Env -> [Entry] -> ([String], Env)
telescopeOf _ env [] = ([], env)
telescopeOf ren env (e : rest) =
  let (v, hint, ty) = case e of
        Hypothesis x (Ident h) s   -> (x, h, s)
        Definition x (Ident h) _ s -> (x, h, s)
      name  = hint
      group = "(" ++ name ++ " : " ++ go ren env AtTop ty ++ ")"
      (groups, env') = telescopeOf ren ((v, naming name) : env) rest
   in (group : groups, env')

pad :: Int -> String
pad ind = replicate ind ' '

-- --------------------------------------------------------------------------
-- The machine, made readable (§7.7's stepping mode)
-- --------------------------------------------------------------------------

-- | @pc@, @env@ and the frame stack, which is the whole of what stepping mode
-- shows. It is not a debugger bolted on: 'Machine' is plain data with no
-- functions inside it, so this is printing a value (§7.7).
--
-- This is a /display/ of the instruction data, not a concrete syntax for the
-- instruction language — that is MS2's and is deliberately not in the build
-- order. Nothing here parses back.
renderMachine :: Rendering -> Context -> Machine -> [String]
renderMachine ren ctx m =
  ["pc"]    ++ indented (zipWith instruction [0 :: Int ..] (pc (exec m)))
    ++ ["env"]   ++ indented (map binding (env (exec m)))
    ++ ["stack"] ++ indented (map frame (stack (exec m)))
  where
    indented []  = ["  (empty)"]
    indented xs  = map ("  " ++) xs
    instruction i instr = show i ++ "  " ++ renderInstr ren ctx instr
    binding (x, v) = x ++ " = " ++ renderValue ren ctx v
    -- **A returned frame says so** (MS4 phase 57). Both frames are kept and
    -- stepped over once control has passed back out of them, so the stack
    -- shows callers that are still standing and callers that are only being
    -- stood on — and a reader has to be able to tell which is which.
    frame fr =
      "call, " ++ show (length (resume fr)) ++ " instruction(s) to resume"
        ++ if returned fr then " (returned)" else ""

renderInstr :: Rendering -> Context -> Instr -> String
renderInstr ren ctx instr = case instr of
  -- **An annotation prints as the line the author wrote** (MS5 phase 77) — its
  -- own, before the binding — because that is the only spelling the grammar
  -- reads back. Stepping mode shows one instruction per line either way.
  Bind x (Just t) op ->
    renderPattern x ++ " : " ++ renderTy t ++ " ; "
      ++ renderPattern x ++ " = " ++ renderOp ren ctx op
  Bind x Nothing  op -> renderPattern x ++ " = " ++ renderOp ren ctx op
  Do op              -> renderOp ren ctx op

-- | One instruction's op, as stepping mode shows it.
--
-- **The word comes from 'Thena.Instral.Ops.opKeyword' and the operands from
-- 'Thena.Instral.Ops.operandsOf'** — phase 25c. Until then this was a second spelling
-- table, and at phase 23b the two drifted: the @prim-@ renames moved
-- 'Thena.Instral.Ops.opKeyword' and left this printing @try@, @attack@, @solve@ and
-- @eliminate@, which since that phase name the /rules/ and not the ops this is
-- displaying. The user, 2026-08-25: *"Fix the other seven right away - we are
-- not leaving something like this behind."*
--
-- So only the shapes that are **not** "the word, then its operands in order"
-- are written out below. The wildcard is deliberate and is not a loss of
-- @-Wall@\'s totality: a new op still has to answer 'Thena.Instral.Ops.opKeyword' and
-- 'Thena.Instral.Ops.operandsOf', both total, and now renders correctly by default
-- instead of needing a third case that can be written wrong. Totality here
-- bought nothing — the case that drifted at 23b existed; it was just wrong.
renderOp :: Rendering -> Context -> Op -> String
renderOp ren ctx op = case op of
  Ops.Ask    p k  -> word ++ " " ++ operand p ++ " " ++ answerKind k
  -- **@unify@ has no infix spelling and never had one** (MS8). It printed
  -- @unify a ≟ b@, which the rule parser refuses — @≟@ is reserved and the
  -- instruction grammar is the word and its operands like every other. Nothing
  -- in the shipped base used @unify@ in a body until the annotated λ binder
  -- checked a written type with it, so neither the golden transcripts nor the
  -- boundary corpus had ever read this back. The glyph stays where it belongs:
  -- a constraint and @:convert@'s answer.
  -- Neither takes an operand: the declaration is a field, and the two crossings
  -- share a keyword and are told apart by the word after it.
  Ops.DefineData d -> word ++ " " ++ nameString ren (inductiveName d)
  Ops.CrossType   -> word ++ " type"
  Ops.CrossValue  -> word ++ " val"
  -- Written the way a rule file writes it (phase 23): the name, then the
  -- arguments as any other op\'s, spaced and unwrapped.
  Ops.Call nm as  -> unwords (word : nm : map operand as)
  _               -> unwords (word : map operand (operandsOf op))
  where
    word    = Ops.opKeyword op
    operand = renderOperand ren ctx

renderOperand :: Rendering -> Context -> Operand -> String
renderOperand ren ctx o = case o of
  Ref x -> x
  Lit v -> renderValue ren ctx v
  -- Written back as they were written (MS5 phase 65).
  ListOf os  -> "[" ++ intercalate ", " (map (renderOperand ren ctx) os) ++ "]"
  PairOf a b ->
    "(" ++ renderOperand ren ctx a ++ ", " ++ renderOperand ren ctx b ++ ")"
  -- **An object region prints as it was written** (MS13 phase 364), which it
  -- could not until the operand kept its text: it printed as the constructor
  -- application the region denoted, because resolution had thrown the region
  -- away. 'Thena.Syntax.Print.surf' writes the same form for the same node in a
  -- surface term, and 'coreRegion' below writes it for a @core@ one.
  ObjectRegion lang prod bits ->
    lang ++ maybe "" (\p -> "[" ++ p ++ "]") prod
      ++ [tick] ++ concatMap bit bits ++ [tick]
    where
      bit b = case b of
        RegionText t    -> concatMap escapeRaw t
        RegionSplice o' -> "$" ++ ['{'] ++ renderOperand ren ctx o' ++ ['}']

-- | An object term's shape, with whatever stands at its holes (MS6 phase
-- 104c). Written as the constructor application it is — @app(var("f"), x)@ —
-- because the region's own notation needs the grammar and this printer has
-- none.
-- **A production's name is written whole here, scope or none** (MS10 phase
-- 254): a pattern is read back by 'Thena.Instral.Pattern.readPattern', which
-- has no scope to shorten against, and a rule file is not written in one.
renderSkeleton :: (a -> String) -> Ops.Skeleton a -> String
renderSkeleton at sk = case sk of
  Ops.SNode n [] -> nameDotted n
  Ops.SNode n kids ->
    nameDotted n ++ "(" ++ intercalate ", " (map (renderSkeleton at) kids) ++ ")"
  Ops.SLit l -> case l of
    LString x -> escapeString x
    LChar c   -> escapeChar c
    LInt k    -> show k
    LRegex r  -> "/" ++ r ++ "/"
  Ops.SHole _ a -> "$" ++ ['{'] ++ at a ++ ['}']

-- | The fence a tagged region is written with. Named rather than written
-- inline so that a backtick never sits loose in a string literal here.

renderValue :: Rendering -> Context -> Value -> String
renderValue ren ctx v = case v of
  -- The primitives (MS5 phase 64), each printed as it is written.
  --
  -- **Text and characters go through 'escapeString' and 'escapeChar', not
  -- @show@ — `ms6/CLOSEOUT.md` 2, fixed at MS7 phase 112c.** The comment here
  -- used to say @show@ was *"exactly right… Haskell's escapes are ours"*, and
  -- it is not: @\@escape@ reads back only @\\"@, @\\\\@ and @\\n@, while a
  -- literal tab is legal inside a string literal and @show@ renders it as
  -- @\\t@, which the lexer refuses. @show@ also renders @∀@ as @\\8704@. Either
  -- way the printer emitted something its own reader could not take back.
  --
  -- An 'Int' is unaffected; the booleans are lowercase because that is how
  -- @instral@ spells them.
  VText s            -> escapeString s
  -- **A name prints bare, and a string prints quoted** (MS10). That is the
  -- whole visible difference between the two, and it is the point: @w = "zero"@
  -- in an @env@ pane is a piece of text, @w = Nat.zero@ is a name. The dotted
  -- form is the fallback 'nameDotted' documents — the printer's shortest-ending
  -- policy is over terms, and a bare name value has no scope to shorten in.
  VName g            -> nameDotted g
  -- **An identifier prints as its word, and the token is NOT shown** (MS12
  -- phase 353). **His, 2026-11-19**, of the name counter: /"The counter is sort
  -- of like a thing that is invisible to the user, in a way. User doesn't own
  -- it."/ So a token has no spelling to print and no number a reader could use;
  -- what they can use is the word the binder will display.
  VIdent i           -> identString (identWord i)
  VInt k             -> show k
  VChar c            -> escapeChar c
  VBool True         -> "true"
  VBool False        -> "false"
  VList vs           -> "[" ++ intercalate ", " (map (renderValue ren ctx) vs) ++ "]"
  VOption Nothing    -> "none"
  VOption (Just u)   -> "some " ++ renderValue ren ctx u
  -- **A closure prints as its shape** (MS5 phase 68b): its body is instructions
  -- and its captured environment may hold anything, so printing either would say
  -- more than a reader wants and less than they could use.
  VClosure ps _ _    -> "\\ " ++ unwords (map renderPattern ps) ++ " -> …"
  -- **A level prints the way one prints inside a type** (MS5 phase 89), which
  -- is the printer a scheme ren already uses — so @0@, @ℓ₇@ and @?ℓ12@ all read as
  -- they do everywhere else.
  VLevel l           -> renderLevel l
  -- **A resolved term is a @core@ region** (MS10 phase 269, `~3t63k`): it was
  -- written in corners, which were the same thing spelled twice. The text is
  -- escaped because a region ends at a backtick, and a printed term holds one
  -- whenever it holds a tagged literal of its own.
  VTerm t            -> coreRegion (renderCore ren ctx t)
  -- **A pattern prints as it was written** (MS9 phase 183), which is what
  -- 'Thena.Syntax.Print.surfacePattern' is for — and the printer is the parser's
  -- inverse here, so what a user sees is what they typed.
  VPattern pt        -> surfacePattern pt
  -- **A binder of a specialised method prints as what it is** (MS9 phase 192):
  -- there is no written form for one, so the group and the name it is bound
  -- under are what there is to say.
  VBinder b          -> "‹" ++ binderWord b ++ "›"
  VMethodShape _     -> "‹method shape›"
  -- **An unresolved core term prints as its shape, not its contents** (MS5
  -- phase 61b). Printing a 'Thena.Syntax.Concrete.Raw' back would need a
  -- printer for the written syntax, and there has never been one: every other
  -- rendering here goes from 'Thena.Core.Term.Core', which a @core@ region has
  -- deliberately not become yet. Owed a better rendering when a @Raw@ printer
  -- exists; until then this says what it is and does not pretend to more.
  VRaw _             -> "core" ++ [tick] ++ "…" ++ [tick]
  -- **The focus, printed as it was written.** A 'Thena.Instral.Ops.VSurface' carries a
  -- zipper since phase 46, and what a reader wants to see is the subterm the
  -- machine is elaborating, not the program it came from — so the path is
  -- carried and not shown. Where it belongs on screen is a presentation
  -- question and 46 does not answer it.
  VSurface z         -> "‹" ++ renderSurface (Zipper.focus z) ++ "›"
  -- A rule in an operand is a rule being passed to another rule, so its name
  -- is what identifies it; its body belongs to @:show@ on the rule, not here.
  VPair a b          -> "(" ++ renderValue ren ctx a ++ ", " ++ renderValue ren ctx b ++ ")"

answerKind :: AnswerKind -> String
answerKind k = case k of
  AText -> ":text"
  AName -> ":name"
  ATerm -> ":term"
  ARule -> ":rule"

renderCommandError :: Rendering -> CommandError -> String
renderCommandError ren e = case e of
  -- The one error whose reader is looking for the command set (MS1 review
  -- §2.4), so it is the one error that names @:help@.
  NoSuchCommand w      -> "no such command: " ++ w ++ " — :help lists them"
  MissingArgument w    -> w ++ " needs an argument"
  UnexpectedArgument w -> w ++ " takes no argument"
  NotAsking            -> "nothing was asked"
  NotYielding          -> "nothing has yielded"
  -- **Not a failure, which is why it is worded as a thing the user did** (MS12
  -- phase 317): it stands where a refusal stands in a partly-loaded module's
  -- list, and the item is there because @:abandon@ was typed and not because
  -- anything went wrong.
  GaveItUp             -> "you gave it up with :abandon"
  -- **It names the import that is waiting and both ways out of it** (MS12 phase
  -- 309), which is 'AlreadyProving''s shape: a refusal that does not say what to
  -- do next leaves the user stuck in the state it refused from.
  ImportInFlight nm    -> "the import of " ++ nm
                            ++ " is still waiting — yield to carry on with it, :suspend to park it, or :abandon to give it up"
  -- **Its sibling for an import that is already put down** (MS12 phase 310):
  -- one import at a time, in flight or parked, and the way out of this one is
  -- to pick it up rather than to hand it back.
  ImportIsParked nm    -> "the import of " ++ nm
                            ++ " is parked — :resume " ++ nm ++ " to carry on with it"
  -- **The one refusal this phase added that is about saving work** (MS12 phase
  -- 309, his ruling of 2026-11-11). Until here a proof opened inside a yield
  -- silently threw the suspended elaboration away.
  -- **The repair depends on what is standing there** (MS12 phase 310): a bare
  -- yield at the prompt can only be handed back, and an import can be parked
  -- instead — which is the first step of the five his ruling of 2026-11-11
  -- describes, and the reason a lemma can be proved in the middle of a load at
  -- all.
  ProvingWhileYielding mi ->
    "a rule has handed control over — yield to hand it back before starting a proof"
      ++ maybe "" (\nm -> ", or :suspend to park the import of " ++ nm) mi
  NobodyToYieldTo nm   -> nm ++ " handed control over, and nothing here can take it — nothing was loaded"
  NoSuchGlobal x       -> "nothing named " ++ x ++ " has been declared"
  NoSuchLanguage x     -> "no language called " ++ x ++ " has been declared"
  NotParsing           -> ":done leaves :parse's mode, and this is not it"
  NotProving           -> "no proof is being worked on"
  AlreadyProving g     -> nameString ren g ++ " is still being proved — :suspend or :abandon it first"
  NoSuchProof x        -> "no suspended proof called " ++ x
  AlreadyDeclaredHere x -> x ++ " is already declared"
  NothingToUndo        -> "nothing to undo"
  NothingToRetry       -> "no choice point to retry"
  NoSuchChoice n       -> "no choice point " ++ show n
  LevelExpected u      -> u ++ " is not a universe, as in \"Type\8320\""
  NotThere m           -> renderMoveError m
  MixedLoad w          -> w ++ " takes either one script or any number of " ++ ruleSuffix ++ " files"
  -- **The word is echoed, because what is wrong with it is in the text** (MS11
  -- phase 284): a hyphen, a leading digit, a path somebody wrote by habit.
  NotAModuleName t     -> t ++ " is not a module name — every step is a word, as in Stlc.Terms"
  ProofUnderway g      ->
    "a rule base may not be loaded while " ++ nameString ren g ++ " is being proved"
  ProofsSuspended names ->
    "a rule base may not be loaded while proofs are suspended: "
      ++ intercalate ", " names

renderFailReason :: Rendering -> FailReason -> String
renderFailReason ren r = case r of
  -- MS4 phase 41: the elaborator met a node it has no case for. Phase 41b's
  -- list, said to the user rather than swallowed.
  NoElaborationRule what ->
    "elaboration has no rule for " ++ what ++ " yet"
  BlockOperands i w ->
    "instruction " ++ show (i + 1) ++ " of the do block gives " ++ w
      ++ " operands it does not take"
  ExpectedList   -> "that is not a list"
  ExpectedPair   -> "that is not a pair"
  ExpectedOption -> "that is not an option"
  ExpectedLevel -> "expected a level"
  ExpectedInt   -> "expected a whole number that is not negative"
  NothingThere   -> "there is nothing in that option — ask option-is-some first"
  NothingReturned p ->
    "nothing was returned to bind to " ++ renderPattern p
  -- **Says the pattern, not the value** (MS5 phase 84). The value is in the
  -- development the failure is reported against, and a rule that backtracks
  -- will try another clause — so what the reader needs is which binding
  -- refused.
  BindingDidNotMatch p ->
    renderPattern p ++ " does not match what was bound to it"
  NothingToReturnFrom ->
    "there is no call to return from here"
  Mismatch ctx a b ->
    renderCore ren ctx a ++ " and " ++ renderCore ren ctx b ++ " cannot be made equal"
      ++ concatMap ("\n  " ++) (owedArgument ren ctx a b)
  OccursCheck ctx x t ->
    "solving " ++ nameIn ctx x ++ " with " ++ renderCore ren ctx t
      ++ " would define it in terms of itself"
  ScopeViolation ctx x y ->
    nameIn ctx y ++ " is not bound before " ++ nameIn ctx x
      ++ ", so there is no solution for it there"
  UniverseMismatch a b ->
    renderLevel a ++ " and " ++ renderLevel b ++ " are different universes"
  NotTypeable e -> "that term has no type" ++ concatMap ("\n  " ++) (renderTypeError ren e)
  BinderNotAType e ->
    "that is not a type"
      ++ concatMap ("\n  " ++) (renderTypeError ren e)
  GuessIllTyped e ->
    "that term does not have the hole's type"
      ++ concatMap ("\n  " ++) (renderTypeError ren e)
  NoGoalHere        -> "nothing is written down here, so there is no goal"
  NoRuleMatched     -> "no rule applies here"
  -- **Two sentences, and the second is the offer** (MS5 phase 95). The first is
  -- whatever went wrong; the second says the machine declined to backtrack past
  -- this line and names the word that would.
  WouldLeaveTheLine why i ->
    renderFailReason ren why
      ++ "\n  undoing that would backtrack to "
      ++ show i
      ++ ", which was chosen before this line — retry "
      ++ show i
      ++ " to take it"
  CannotEliminate e -> renderElimError ren e
  CannotSpecialise e -> renderSpecialiseError ren e
  CannotTieRecursion e -> renderRecursionError ren e
  UnboundInBody x   -> "nothing named " ++ x ++ " in this body"
  NotAnIdentifier s -> show s ++ " is not a name"
  ExpectedText      -> "expected text"
  -- **The name is quoted and the dotted form is spelled out** (MS12 phase
  -- 311). It read @nothing is named Nat .…@, where the @.…@ looks like an
  -- elision the renderer leaked rather than anything a user wrote, and an
  -- unquoted name with a space in it says nothing about what went wrong.
  NoSuchNamespace n ->
    "no name begins with " ++ show (n ++ ".")
      ++ ", so there is no namespace " ++ show n ++ " to open"
  AmbiguousName n gs ->
    n ++ " is ambiguous here: it could be " ++ intercalate " or " gs
      ++ "\n  write the one you mean"
  ExpectedName      -> "expected a name"
  ExpectedIdent     -> "expected an identifier"
  WordBindsNothing w ->
    w ++ " is a word and nothing more, so there is no variable it means"
      ++ "\n  a term can be made only from an identifier a binder was opened"
      ++ " at — a binder position in a pattern, or the one `intro` adopted"
  DottedTextName s  ->
    show s
      ++ " is text, so all of it is one word — and a word may not hold a dot."
      ++ "\n  write the name itself, "
      ++ s
      ++ ", where its path is structure rather than spelling"
  ExpectedTerm      -> "expected a term"
  ExpectedRaw       -> "expected a core region"
  CannotResolve e   -> renderSyntaxError (ResolveFailed e)
  CannotMove m      -> renderMoveError m
  NotAHole            -> "that is not a hole"
  NotAGuessHere       -> "that is not a guess"
  NotReadyToIntroduce -> "intro wants a hole of the form ? x ≐ (? x' : S . x') — attack it first"
  NothingToIntroduce  -> "that hole's type is neither a ∀ nor a let"
  -- **It says where the word lives**, because walking up to the binder is the
  -- operation (MS12 phase 330): the focus is somewhere a word belongs to no
  -- binder, and the user's next move is to get to one.
  NotABinderHere      -> "rename wants a binder at the focus: walk up to the one"
                      ++ " whose word you are changing"
  GoalIsNotAUniverse  -> "quantify builds a type, so that hole must be claimed at a universe"
  CannotBuildDatatype why -> case why of
    DeclaredTypeIsNotAUniverse d ->
      nameString ren d ++ "'s type must end in a universe"
    ConstructorTargetWrong c ->
      nameString ren c ++ "'s target is not the datatype applied to its parameters"
    TooFewBinders ->
      "the datatype's type has fewer binders than it has parameters"
  TooManyArgumentsForHead -> "that head does not take that many arguments"
  NoEnclosingDevelopment ->
    "pop-development needs a development to go back to; this is the outermost one"
  NotYetPure pos    ->
    "not finished: " ++ renderPosition pos ++ " is still open, so there is no term yet"
  -- Phase 17b's four. 'CannotRead' reuses the renderer the driver's own
  -- @Failed@ already had — which is the whole reason 'SyntaxError' is one case
  -- rather than two.
  CannotRead e      -> renderSyntaxError e
  -- **It read /expected a hint/ until MS4 phase 49**, and the word `hint` had
  -- not meant anything since phase 41 retired the machinery — his instruction,
  -- that it *"is misleading and ambiguous"*.
  ExpectedSurface   -> "expected a surface term"
  ExpectedSurfaceShape what -> "expected a surface term that is " ++ what
  -- **It names the thing and what was wanted of it** (MS9 phase 176), because
  -- a reader refusing is routinely the answer rather than a mistake: asking
  -- whether a pattern's head is a constructor is how a split finds out.
  NotDeclaredAs what wanted -> what ++ " is not " ++ wanted
  -- **The four ways a tagged term literal does not become a term** (MS6 phase
  -- 104). One renderer, because both readers raise the same 'ObjectError'
  -- (phase 110); the third is the message @:parse@ gives, from the same
  -- renderer again, since it is the same parser and the same grammar.
  ObjectFailed why -> renderObjectError why
  -- One reason, three messages (§8, phase 23): the name is unknown, the name
  -- is known at other arities, or clauses of the right arity all failed their
  -- heads. Which one it is falls out of the arities the reason carries.
  -- **The coverage family names the equation that keeps the case alive** — his
  -- instruction of 2026-10-28. Until MS9 phase 230 every one of these said
  -- @no clause of case-must-vanish applies here@, naming a rule of the
  -- implementation where the author needs to know which equation survived and
  -- that nothing can discharge it.
  --
  -- **It does not say which repair, and that is deliberate.** The same reason is
  -- raised from three positions — no arm, an arm with no body, and no arms at
  -- all — and what the author has to change differs in each, while what the
  -- system knows is the same: the case is live. Naming the repair would mean the
  -- op being told which caller it was reached from, which is a caller's concern
  -- in an op's head.
  CaseSurvived ctx eqs
    | null eqs  -> "this case did not vanish, so there is something to prove here"
    | otherwise ->
        "this case did not vanish: it keeps "
          ++ orList [ renderCore ren ctx e | e <- eqs ]
          ++ ", which no transition can discharge, so there is something to \
             \prove here"

  NoClauseMatched g got want
    | null want        -> "no rule is called " ++ g
    | got `notElem` want ->
        g ++ " takes " ++ orList (map show want)
          ++ " argument(s), given " ++ show got
    | otherwise        ->
        "no clause of " ++ g ++ " applies here"

  PatternDidNotMatch g got ->
    g ++ " was given " ++ show got
      ++ " argument(s) that its pattern does not match"

-- | @a@, @a or b@, @a, b or c@ — for a message that lists alternatives.
orList :: [String] -> String
orList xs = case reverse xs of
  []      -> ""
  [x]     -> x
  x : ys  -> intercalate ", " (reverse ys) ++ " or " ++ x

-- | @a@, @a and b@, @a, b and c@ — for a message that lists all of them.
andList :: [String] -> String
andList xs = case reverse xs of
  []      -> ""
  [x]     -> x
  x : ys  -> intercalate ", " (reverse ys) ++ " and " ++ x

-- | A hint, printed as written (phase 17b).
--
-- 'Raw' is the parser's own tree, so this is the inverse of the parser and not
-- of the resolver: no context is consulted and no name is looked up. Parenthesised
-- wherever a subterm could otherwise re-associate, which is enough for a hint —
-- the elaborate layout decisions are 'renderCore'\'s and belong to terms.

obligation :: Obligation -> String
obligation (AtMost l k) = renderLevelAtom l ++ " ≤ " ++ renderLevelAtom k

-- | Why the kernel refused, or where a development stopped being valid (§5.3).
renderKernelError :: Rendering -> KernelError -> [String]
renderKernelError ren e = case e of
  NotClosed x  ->
    ["the term mentions " ++ show x ++ ", which nothing binds"]
  Overabstracted _ i ty ->
    [ "the assumption " ++ identString i ++ " has no matching binder in "
        ++ renderCore ren [] ty
    ]
  NotAUniverseAbove _ i ty ->
    [ "the ∀-binder " ++ identString i ++ " builds a type, but "
        ++ renderCore ren [] ty ++ " is not a universe"
    ]
  Levels (Refuted l k) ->
    [ renderLevelAtom l ++ " is not at most " ++ renderLevelAtom k ]
  -- **Plural, and it names the clash rather than the residue** (phase 35).
  -- Each of these can be perfectly possible on its own; what is impossible is
  -- holding them at once, so the message says so and lists them.
  Levels (Unsatisfiable cs) ->
    "no levels satisfy all of these at once:"
      : map (("  " ++) . obligation) cs
  -- **Named, not counted** (phase 51): these are the levels the proof term
  -- mentions and its type does not, so the reader has no way to see them in
  -- what was printed and the message has to say which.
  Levels (Ambiguous vs) ->
    [ "these universe levels appear only in the term, and nothing determines "
        ++ "them: " ++ unwords (map levelVarName vs) ]
  Ill pos te   ->
    ("in " ++ renderPosition pos ++ ":") : map ("  " ++) (renderTypeError ren te)

-- | Where in a development, said the way the user would say it.
renderPosition :: Position -> String
renderPosition p = case p of
  TheTerm          -> "the term"
  TheHole _ i      -> "the hole " ++ identString i
  TypeOf _ i       -> "the type of " ++ identString i
  ValueOf _ i      -> "the value of " ++ identString i
  GuessOf _ i      -> "the guess for " ++ identString i
  ConstraintAt k   -> "constraint " ++ show k
  Inside _ i inner -> renderPosition inner ++ ", inside the guess for " ++ identString i

-- | @:proofs@ — what the session is holding (§2.4).
--
-- **A parked import is in the same list under its module name — HIS RULING of
-- 2026-11-11**, and the words are /\"one list one word\"/. It is printed with
-- what it is rather than with a statement, because it has none: an import is a
-- load that stopped, and nothing will certify it.
renderProofs :: Rendering -> Maybe Quest -> [Parked] -> [String]
renderProofs ren cur ps
  | null everything = ["no proofs"]
  | otherwise       = everything
  where
    everything = maybe [] (pure . line "▶ ") cur
                 ++ map (line "  " . parkedQuest) ps
    line mark q = case q of
      AProof att ->
        mark ++ nameString ren (attemptName att) ++ " : " ++ renderCore ren [] (attemptClaim att)
      AnImport imp -> mark ++ importingText imp ++ " : an import, standing in a yield"

renderMoveError :: MoveError -> String
renderMoveError m = case m of
  AtRoot         -> "already at the root"
  NotOnTheSpine  -> "that move is for the chain, and the focus is a core term"
  NotInCore      -> "that move is for a core term, and the focus is on the chain"
  NotAGuess      -> "only a guess has a body to enter"
  NotADefinition -> "only a definition has a value"
  StillReferenced -> "something below it still refers to it"
  NoCrossingIntoAConstraint -> "there is no position inside a constraint"
  NoSuchHole    -> "that names no hole or guess"
  NoSuchPart     -> "the focus has no such part"
  NoGoalLeft     -> "there is no goal left to go to"

-- --------------------------------------------------------------------------
-- Declarations, made readable (§3.7)
-- --------------------------------------------------------------------------

-- | Print a datatype back in the syntax it was declared in.
--
-- One constructor per line, opened by @{@ and separated by @;@, the way the
-- user's own preview of the syntax reads. Structural, with no width
-- calculation and no reflow — the same rule as the development printer (§2.7).
--
-- The two halves of a declaration's header are printed by different means and
-- that is not an accident: the parameters are binder groups, because that is
-- what puts them left of the @:@ and makes the parameter/index split syntactic
-- (§3.7), while the indices are printed as the type they bind, so that
-- 'renderCore' decides between @Nat -> Type\8320@ and @\8704 (n : Nat) -> \8230@ by
-- its own rule (§2.6).
renderInductive :: Rendering -> InductiveDefinition -> [(GlobalName, [Plicity])] -> [String]
renderInductive ren d cps = case inductiveConstructors d of
  -- @header@ already ends in @where@ — a datatype with no constructors gets
  -- the empty brace group and nothing else. It said @where where { }@ until
  -- phase 33c, which is when a bare @Type@ made @data Box : Type where { }@
  -- something a reader meets rather than a prelude line nobody rereads.
  [] -> [header ++ " { }"]
  cs -> header : closed (zipWith (++) ("  { " : repeat "  ; ") (map line cs))
  where
    ps   = inductiveParameters d
    penv = envOf ps

    header =
      "data "
        ++ nameString ren (inductiveName d)
        ++ levelParams (inductiveLevels d)
        ++ concatMap group (zip [0 ..] ps)
        ++ " : "
        ++ renderCore ren ps (piOver (inductiveIndices d) (Universe (inductiveLevel d)))
        ++ " where"

    -- A parameter's type sees the parameters before it and no more.
    group (i, e) =
      " ("
        ++ nameAt (entryVar e) penv
        ++ " : "
        ++ renderCore ren (take i ps) (entryType e)
        ++ ")"

    -- The parameters are already in scope, so a constructor line binds only its
    -- own arguments. Its stored type abstracts the parameters as well — that is
    -- what makes it a function (§3.7) — and printing /that/ here would rebind
    -- them and freshen the second copy to @A1@.
    -- **A brace it was written with is printed back** (MS12 phase 320,
    -- `~td9j6`), by the same table and the same leading-run rule a
    -- definition's signature is printed by — see 'signature'. The parameters
    -- are dropped off the front of the list because they are already in scope
    -- here: the record covers every argument position of the constructor as a
    -- function, parameters first ('Thena.Driver.datatypeProgram').
    line c =
      nameString ren (constructorName c)
        ++ " : "
        ++ signatureIn ren ps
             (drop (length ps) (fromMaybe [] (lookup (constructorName c) cps)))
             (piOver (constructorArguments c) (constructorTarget d c))

    closed ls = init ls ++ [last ls ++ " }"]

-- | @:rules ‹judgment›@ — **every constructor shown as the rule it is**
-- (MS8 phase 174, HIS instruction of 2026-10-16).
--
-- A judgment's rules are written above a bar in a @judgment@ block and nothing
-- ever showed them back: @:show@ gives the constructor's telescope, which is
-- what the declaration /means/ and not what it /looked like/. This is the
-- paper's form, derived from the declared type, so it works for a hand-written
-- datatype with notation exactly as it does for a generated judgment.
--
-- **An argument at a judgment's statement is a premise; every other argument is
-- a metavariable and is left out**, which is what a paper does — the bar's job
-- is to separate what must hold from what follows, and @∀ (Γ : Ctx)@ is
-- neither. A premise is shown with its own name, so phase 172's names are what
-- make a dependent premise readable here.
--
-- **Nothing about this is writable.** It is a display: the premises stand as
-- /types/, and a derivation needs terms in those positions, so this form could
-- not be read back as a term even in principle.
renderRules :: Rendering -> InductiveDefinition -> [String]
renderRules ren d = case inductiveConstructors d of
  []  -> [nameString ren (inductiveName d) ++ " has no rules"]
  cs  -> intercalate [""] (map rule cs)
  where
    ps = inductiveParameters d

    rule c =
      let args  = constructorArguments c
          at i  = ps ++ take i args
          named i e = nameAt (entryVar e) (envOf (at (i + 1)))
          above =
            [ named i e ++ " : " ++ paper (at i) (entryType e)
            | (i, e) <- zip [0 :: Int ..] args
            , isStatement (entryType e) ]
          below = paper (ps ++ args) (constructorTarget d c)
          width = maximum (map length (below : above))
       in map ("  " ++) above
            ++ ["  " ++ replicate width '-' ++ " " ++ nameString ren (constructorName c)]
            ++ ["  " ++ below]

    -- **A premise is an argument whose type is some judgment's statement**, and
    -- a judgment is a grammar with a type-forming production. Nothing asks which
    -- kind of block declared it, which is the one question the design forbids.
    -- **The statement as a paper writes it**, falling back to the ordinary term
    -- spelling for anything no grammar spells.
    paper ctx t =
      fromMaybe (renderCore ren ctx t)
        (Build.printBare (renderingGrammars ren) (renderCore ren ctx) t)

    -- **'spineOf' and not a match on 'Canonical'**: a saturated former may
    -- still be standing as @App@s, which is phase 110's "both spellings", and
    -- matching only the reduced one found @T-var@'s premise and missed
    -- @T-abs@'s.
    --
    -- **The head is the DATATYPE the grammar declares, not the written word**
    -- (MS10 phase 252): a judgment @typing@ is a grammar called @typing@ whose
    -- relation is @typing.typing@, so a premise's head carries the step and a
    -- comparison against the grammar's own name matches nothing — which left
    -- every rule here printed with no premises at all.
    isStatement t = case Build.spineOf t of
      Just (g, _) ->
        or [ not (null (typeFormerProductions h))
           | h <- renderingGrammars ren
           , declarationNamed (grammarName h) == g ]
      Nothing -> False


-- | @:elim ‹datatype› [‹universe›]@ — the elimination rule (§3.7).
--
-- Headed @elim ‹datatype› :@ rather than @‹datatype›Elim :@, because there is
-- no such constant and inventing a name for the display would suggest one
-- (§3.7, reversed 2026-08-22). What is printed on the left is the concrete
-- syntax the user actually writes.
renderEliminator :: Rendering -> GlobalName -> Core -> [String]
renderEliminator ren g ty =
  ["elim " ++ nameString ren g ++ " : " ++ renderCore ren [] ty]

-- | @:show ‹name›@ on anything that is not a datatype.
--
-- The body is on its own line because it is what a generated wrapper /is/, and
-- the point of generating into the environment rather than conjuring inside a
-- tactic is that the student can go and look at it (§3.7).
-- | A global, with its level scheme ren (MS3 phase 33b).
--
-- **The parameters and the constraints are printed, and until this phase
-- neither was.** Nothing had level parameters that reached here while theorems
-- could not be polymorphic, so the omission never showed; generalisation makes
-- every polymorphic theorem one, and a type mentioning @ℓ0@ with nothing
-- binding it is unreadable.
--
-- The constraints have **no surface spelling** — nothing writes a scheme ren by
-- hand any more — so they are shown the way @:convert@ shows what it owes.
renderGlobal
  :: Rendering -> GlobalName -> [LevelVar] -> [Obligation] -> [Plicity] -> Core
  -> Maybe Core -> [String]
renderGlobal ren g lvs cs ps ty body =
  (nameString ren g ++ scheme ren lvs cs ps ty)
    : case body of
        Nothing -> []
        Just b  -> [nameString ren g ++ " = " ++ renderCore ren [] b]

-- | A level scheme, from the colon rightwards:
-- @ {ℓ₁ ℓ₂} : (ℓ₁ ≤ ℓ₂) ⊢ Type ℓ₁ -> Type ℓ₂@
--
-- **The constraints sit inside the type, not under it** — the user's call,
-- 2026-08-30, on the @provided@ lines this replaces: *"I don't like the
-- 'provided' part, it reads as if it is not even part of the type."* It is
-- part of it. A use supplies the parameters and **owes** the constraints, so a
-- scheme ren read without them is a scheme ren read wrong.
--
-- **@⊢@ and not @⊨@.** The constraints are hypotheses the use site discharges,
-- which is the turnstile's own reading — /given these, this type/. @⊨@ would
-- say every instantiation satisfies them, and that is exactly what these are
-- not: a constraint that held for every instantiation would have been
-- discharged by 'Thena.Core.Level.solveLevels' and never stored. @⊢@ is also
-- already a reserved character (§2.6), so it costs no lexer change if a
-- scheme ren ever becomes writable.
--
-- **Each constraint gets its own parens, even when there is only one**, so a
-- run of them cannot be misread — @(ℓ₁ ≤ ℓ₂) (suc ℓ₂ ≤ 3)@ rather than one
-- pair around a list whose separator is a space and whose members contain
-- spaces.
--
-- **No constraints, no turnstile.** Every monomorphic theorem would otherwise
-- grow an empty one.
scheme :: Rendering -> [LevelVar] -> [Obligation] -> [Plicity] -> Core -> String
scheme ren lvs cs ps ty =
  levelParams lvs ++ " : " ++ owed ++ signature ren ps ty
  where
    owed
      | null cs   = ""
      | otherwise = unwords [ "(" ++ obligation c ++ ")" | c <- cs ] ++ " ⊢ "

-- | A declared type, with the binders the signature ren wrote in braces shown in
-- braces (MS4 phase 44b).
--
-- **Only the leading run, and only as far as the plicities go.** The record is
-- surface information about the /name/ (see 'Thena.Engine.signatures'), so it
-- runs out exactly where the written signature ren did; the rest is an ordinary
-- core type and 'renderCore' prints it.
--
-- **A term is NOT hidden the same way**, and deliberately: @:show@ prints the
-- core term a definition holds, and the core has no implicits at all — an
-- application with its inserted arguments dropped would not be the term that
-- is there.
signature :: Rendering -> [Plicity] -> Core -> String
signature ren ps0 ty0 = signatureIn ren [] ps0 ty0

-- | 'signature' with the binders already in scope — a @data@ block's
-- parameters (MS12 phase 320), which the constructor lines are printed under.
signatureIn :: Rendering -> Context -> [Plicity] -> Core -> String
signatureIn ren@(Rendering _ n0 _ _) ctx0 ps0 ty0 = braced n0 ctx0 [] ps0 ty0
  where
    -- Only the **leading** implicit binders are peeled. The moment a position
    -- is explicit the rest is an ordinary core type and 'renderCore' prints it.
    --
    -- **The whole run is ONE @∀@** (MS12 phase 320): it is how 'renderCore'
    -- prints a run of explicit binders and it is what an author writes, and
    -- until this phase the peel printed a @∀@ apiece — which nothing noticed
    -- while the only implicit signatures in the tree had one binder, and which
    -- made a judgment's rule unreadable the moment its metavariables became
    -- implicit: @∀ {Γ : Ctx} -> ∀ {x : String} -> ∀ {T : Ty} -> …@ for what a
    -- paper writes as three names.
    --
    -- The opened binder goes into the context, so the codomain prints it by
    -- name rather than as a bare variable.
    braced n ctx bs (p : more) (Pi i dom sc)
      -- **An explicit position is peeled too, when something names it** — a
      -- judgment's named premise, `p1 : Γ ⊢ M : T`, which is a premise and
      -- stays explicit while the metavariables around it do not. Peeling it
      -- keeps the run in one @∀@; stopping here would print
      -- @∀ {Γ : Ctx} -> ∀ (p1 : …) -> …@, two quantifiers for one telescope.
      --
      -- **An explicit position nothing names is left to 'renderCore'**, which
      -- prints it as an arrow — @Premise -> …@ — and that is the right spelling
      -- for all but one of a rule's premises. So the run ends there, with the
      -- @->@ the fall-through writes.
      | Implicit <- p = peel ("{" ++ shown ++ "}")
      | named         = peel ("(" ++ shown ++ ")")
      where
        (v, n1)  = fresh n
        shown    = identString i ++ " : " ++ renderCore (at n) ctx dom
        named    = v `elem` freeVars (open v sc)
        peel one = braced n1 (ctx ++ [Hypothesis v i dom]) (bs ++ [one]) more (open v sc)
    braced n ctx bs _ ty
      | null bs   = renderCore (at n) ctx ty
      | otherwise = "∀ " ++ unwords bs ++ " -> " ++ renderCore (at n) ctx ty

    -- The counter moves as the binders are peeled, so each nested render gets
    -- the one that is current rather than the one this call started with.
    at n = ren { renderingNames = n }

-- | A warning, as one line beginning @warning:@ (MS6 phase 98).
--
-- **The word is what tells a reader it is not a failure.** A load that warns
-- has installed everything it named, and the line says what was not done
-- rather than what went wrong.
-- | What a warning about a shadowed binder names: the components that still
-- refer to it, or the fact that something below does where no component can be
-- named for it (MS12 phase 330).
referring :: [String] -> String
referring refs = case refs of
  []       -> "the term below still refers"
  [r]      -> r ++ " still refers"
  _        -> intercalate ", " refs ++ " still refer"

renderWarning :: Warning -> String
renderWarning w = "warning: " ++ case w of
  VacuousBinder k g p x -> blockAt k g ++ ", production " ++ p ++ ": " ++ x ++ " binds in nothing"
  -- **It says what the word is being read as**, because that is the thing the
  -- author cannot see: the notation works either way (MS10 phase 255).
  MetavariableNotOpen k g p x l ->
    blockAt k g ++ ", production " ++ p ++ ": " ++ x ++ " is read as a terminal."
      ++ " It is a metavariable of " ++ l ++ ", which is not open here"
  -- **The class is named in full**, because its path is what the author has to
  -- act on — an @open@ of it, or writing it where the block can see it (MS10
  -- phase 259).
  TokenClassNotOpen k g p x c ->
    blockAt k g ++ ", production " ++ p ++ ": " ++ x ++ " is read as a terminal."
      ++ " It is the token class " ++ c ++ ", which is not in scope here"
  -- **What is lost is printing, and only printing** — so the line says that
  -- rather than sounding like a refusal (MS6 closeout 23, phase 146).
  -- **It names the shadowed one in full, because that spelling is the repair**
  -- (MS10 phase 264): nothing is lost, and writing the path reaches
  -- it again. The shadowing name is written in full too — inside a namespace
  -- the word a user typed is only its ending, and the whole path is the one
  -- spelling that cannot be mistaken for the other.
  NameShadows g hid ->
    "the name " ++ nameDotted g ++ " shadows " ++ nameDotted hid
      ++ ", which is reached by writing it in full from here"
  -- **The same thing said before it happens**, which is what @:theorem@ can do
  -- and the other doors cannot: the proof has not been admitted, so renaming it
  -- now costs nothing.
  ProofShadows g hid ->
    "the name " ++ nameDotted g ++ " reaches " ++ nameDotted hid
      ++ " here, so proving it shadows that one — it is then reached by writing"
      ++ " it in full"
  -- **It names the base, because the line to change is the one that names it**
  -- (MS11 phase 298) — and it says what the word would have added, since that
  -- is the thing the author believed they were asking for.
  -- **It says what was lost and what gets it back** (MS12 phase 330): the word,
  -- and the one operation that gives the dead binder another one. Nothing is
  -- broken — no term changed — so the line does not read as a refusal.
  BinderShadows x ->
    x ++ " shadows an outer binder of the same word, which no word reaches now"
      ++ " — walk up to that binder and rename it to give it one"
  -- **The references are named, because they are what the user cannot see from
  -- where they are standing** — his second shape. They print marked from here
  -- on, which is the cost worth stating: the term no longer reads back as
  -- itself until the outer binder is renamed.
  BinderShadowsReferenced x refs ->
    x ++ " shadows an outer binder of the same word, which no word reaches now"
      ++ ", and " ++ referring refs ++ " to it — a reference to it prints marked"
      ++ " until you rename that binder"
  PublicConsultIdle b ->
    "public consult " ++ b ++ " acts as a plain consult: a rule file's consult"
      ++ " already hands the base on to whoever consults this one"
  -- **One sentence for both acts**, the word being idle at the prompt for one
  -- reason: nothing imports or consults a session (MS11 phase 298).
  -- **The module, then the namespaces to list** (MS11 phase 307): the line to
  -- change is the one that named the module, and what silences the warning is a
  -- list of namespaces, so both halves of the remedy are in the sentence.
  PublicImportUnlisted m ns ->
    "public import " ++ m ++ " passes on " ++ intercalate ", " ns
      ++ ", which this file's exporting clause does not list"
  PublicIdleAtPrompt act ->
    "public " ++ act ++ " acts as a plain " ++ act ++ ": nothing " ++ act
      ++ "s a session"
  UnprimeableClass k g cls ->
    blockAt k g ++ ": no character may be appended to every name " ++ cls
      ++ " accepts, so a binder renamed to avoid capture will not print in this"
      ++ " notation. Substitution is unaffected"

renderDeclareError :: Rendering -> DeclareError -> String
renderDeclareError ren e = case e of
  -- @ms6\/SPEC.md@ §4.5's wording, and §5.1's (MS6 phase 101).
  GrammarRefused (GrammarError k g problem) -> case problem of
    MetavariableRepeated x -> blockAt k g ++ ": " ++ x ++ " is named twice"
    MetavariableTaken x -> blockAt k g ++ ": " ++ x ++ " is already a metavariable or a token class"
    -- **Named in the order they were opened**, latest first, because that is
    -- the order the writer wrote them in and the renaming goes on one of them.
    MetavariableAmbiguous x ls ->
      blockAt k g ++ ": " ++ x ++ " is a metavariable of " ++ andList ls
        ++ ", all in scope here; open one renaming it"
    NameTaken -> g ++ " is already declared"
    BuiltInTag -> g ++ " is one of Thena's own tags, so a language may not take its name"
    ConstructorTaken p -> g ++ "'s constructor " ++ p ++ " is already declared"
    -- MS8 phase 158, §4.8. A @notation@ block extends a grammar, so both of
    -- these are about the header rather than about a production.
    NoSuchGrammar -> g ++ " is not a language, a context or a judgment that is declared"
    ConstructorsUnspelled cs ->
      blockAt k g ++ ": it declares a role, so it generates " ++ g
        ++ "'s substitution from these productions — and "
        ++ intercalate ", " cs ++ (case cs of { [_] -> " is"; _ -> " are" })
        ++ " a constructor of " ++ g ++ " that no production spells"
    NotationMetavars ms ->
      blockAt k g ++ ": it may not declare the metavariable"
        ++ (case ms of { [_] -> " "; _ -> "s " }) ++ intercalate ", " ms
        ++ ", because its productions are written in " ++ g ++ "'s own"
    ContextShape -> blockAt k g ++ ": a context needs one production with no context slot and at least one with exactly one"
    -- MS6 phase 105: what generated substitution needs of a language (§4.7).
    FunctionTaken f -> g ++ "'s substitution function " ++ f ++ " is already declared"
    -- MS6 phase 107: what the generated lookup needs of a context (§5.3).
    ContextKey p xs -> blockAt k g ++ ": its extension " ++ p
      ++ " needs exactly one name to look up, and it has "
      ++ (case xs of { [] -> "none"; _ -> intercalate ", " xs })
    LookupTaken f -> g ++ "'s lookup " ++ f ++ " is already declared"
    -- **Per class since MS8 phase 155**: two occurrence productions are two
    -- notions of a variable, which is allowed; two at one class leave a renamed
    -- binder of that class with no term to become.
    VariableProductions clsName ps | let cls = nameString ren clsName ->
      blockAt k g ++ ": " ++ intercalate ", " ps ++ " all declare an occurrence at " ++ cls
        ++ ", and a language has one variable production per class"
    ClassOwnedTwice clsName ls | let cls = nameString ren clsName ->
      blockAt k g ++ ": " ++ intercalate " and " (map (nameString ren) ls)
        ++ " both read an occurrence at " ++ cls
        ++ ", and this grammar reaches both, so a substitution for " ++ cls
        ++ " has no one language to replace a name with"
    InProduction p why -> blockAt k g ++ ", production " ++ p ++ ": " ++ case why of
      NoItems -> "it has no items"
      -- MS8 phase 171: a notation names its own arguments.
      ParamRepeated x -> x ++ " names two of its arguments, and a name stands for one"
      ParamUnspelled x ->
        x ++ " is not written in the notation, so that argument could not be given"
      ParamNotReadable x t ->
        x ++ " names an argument of " ++ renderCore ren [] t
          ++ ", which no notation reads by itself — if it is a String, say which"
          ++ " token class, as ( " ++ x ++ " : \8249class\8250 )"
      NoSuchTokenClass x -> x ++ " is not a declared token class"
      NotAMetavariable x -> x ++ " is not a metavariable"
      NotAnArgument x -> x ++ " is not an argument of " ++ p
      OccurrenceBinds x -> x ++ " is an occurrence, so it binds nothing"
      NotADeclaredBinder x -> x ++ " is not one of the binders declared"
      BinderNotString x s -> "a binder must be a String, and " ++ x ++ " is " ++ sortPhrase ren s
      OccurrenceNotString x s -> "an occurrence must be a String, and " ++ x ++ " is " ++ sortPhrase ren s
      ScopesDiffer x -> x ++ " is written with different binders free in it"
      OccurrenceNotAlone x -> "the occurrence " ++ x ++ " must be the production's only argument, because substitution replaces the whole of it"
      ScopeElsewhere x lName clsName | let l = nameString ren lName, let cls = nameString ren clsName ->
        "a binder is free in " ++ x ++ ", which is of " ++ l ++ ", and nothing "
          ++ l ++ " reaches occurs at " ++ cls ++ ", so there is nothing there to rename"
      NotationBinds x -> x ++ " is written as a binding form, and a judgment's notation binds nothing"
      -- MS7 phase 127. The message names the glyph rather than describing it,
      -- because the author has to find it in their own source.
      ReservedTerminal w ->
        "the terminal `" ++ w ++ "` contains the reserved " ++ [Earley.placeholderChar]
          ++ ", which is how a part of a term that is not written yet is shown"
      ReservedClass x ->
        "the token class " ++ x ++ " would read the reserved " ++ [Earley.placeholderChar]
          ++ ", which is how a part of a term that is not written yet is shown"
      -- MS8 phase 158, §4.8: what a function production claims and a
      -- constructor production does not.
      NotADeclaredFunction -> p ++ " is not a declared function"
      FunctionHasNotation -> p ++ " is already a production of a grammar"
      FunctionArity takes slots ->
        p ++ " takes " ++ plural takes "argument" ++ " and the notation has "
          ++ plural slots "slot"
      -- **The type as the author wrote it, reduced** (MS8 phase 160): it may not
      -- be a datatype at all, and a stand-in name told them nothing they could
      -- act on. @NotIn returns Type₀, not a Ctx@ says which of the two kinds of
      -- thing they named.
      FunctionSlot x takes isName | let is = nameString ren isName ->
        p ++ " takes " ++ renderCore ren [] takes ++ " where " ++ x ++ " is a " ++ is
      FunctionResult r -> p ++ " returns " ++ renderCore ren [] r ++ ", not a " ++ g
      FunctionBinds x -> x ++ " is written as a binding form, and an application binds nothing"
      FunctionMetadata -> p ++ " is a function, so there is no constructor for the metadata to be about"
      UniverseSlot x lvl ->
        x ++ " is a slot at " ++ universeSpelling lvl
          ++ ", and this block generates its arguments' types from its slots — so declare the "
          ++ "datatype and give it notation instead"
      RolesAfterTheGrammar gr ->
        "a role belongs to the block that installs the grammar, and " ++ nameString ren gr
          ++ "'s is installed already, with its substitution generated from the roles it had then"
    -- MS6 phase 108, §6.2–6.4.
    InRule r why -> blockAt k g ++ ", rule " ++ r ++ ": " ++ case why of
      RuleUnparsed part what text failure ->
        (case part of { Premises -> "its premises"; Conclusion -> "its conclusion" })
          ++ " `" ++ text ++ "`" ++ (case part of { Conclusion -> " is not a " ++ what ++ " judgment: "; Premises -> " do not parse: " })
          ++ parseFailureReason text failure
      RuleNotAMetavariable x -> x ++ " is not a metavariable"
      PremiseNameIsMetavariable x -> "a premise may not be named " ++ x ++ ", which is a metavariable"
      PremiseNameTaken x -> "a premise may not be named " ++ x ++ ", which the rule already uses"
      QuantifierUnreadable se -> "its ∀ does not read: " ++ renderSyntaxError se
      NotQuantified x -> x ++ " is used but not quantified"
      QuantifiedTwice x -> x ++ " is quantified twice"
      RuleUnbuilt be -> case be of
        NoSuchProduction n -> n ++ " is not a production of any language"
        Incomplete x -> "the " ++ x ++ " is missing"
        NotForSlot n x -> n ++ " cannot take " ++ x ++ " there"
  -- @ms6\/SPEC.md@ §3.2's wording. The regex is quoted as written, between its
  -- slashes; the witness as a string literal, so a newline in it is visible.
  TokenClassRefused g why -> "in the token class " ++ nameString ren g ++ ": " ++ case why of
    TokenTypeUnsupported t -> renderCore ren [] t ++ " is not String, Char or Int"
    TokenValueNotLiteral v -> renderCore ren [] v ++ " is not a regular expression"
    TokenRegexRefused _ r -> case r of
      RegexUnexpected _ c -> "unexpected " ++ escapeChar c ++ " in the regular expression"
      RegexUnexpectedEnd -> "the regular expression ends too soon"
      RegexUnsupportedEscape _ c -> "\\" ++ [c] ++ " is not supported in a regular expression"
      RegexReversedRange _ a b ->
        "the range " ++ [a] ++ "-" ++ [b] ++ " is empty, because " ++ [a] ++ " comes after " ++ [b]
    TokenMatchesEmpty _ -> "the regular expression matches the empty string"
    TokenNotIncluded src t w ->
      let n = nameString ren t
          article = if take 1 n == "I" then "an " else "a "   -- Int, String, Char
       in "/" ++ src ++ "/ accepts " ++ escapeString w ++ ", which is not " ++ article ++ n
  NoSuchPrimitive g -> "there is no primitive called " ++ nameString ren g
  PrimitiveWrongShape g want ->
    nameString ren g ++ " must be declared " ++ want
  AlreadyDeclared g -> nameString ren g ++ " is already declared"
  RepeatedName g    -> "this declaration uses the name " ++ nameString ren g ++ " twice"
  WrongNumberOfIndices g want got ->
    nameString ren g
      ++ " should target the family at "
      ++ show want
      ++ " index/indices, not "
      ++ show got
  NotStrictlyPositive g i ->
    "the argument "
      ++ identString i
      ++ " of "
      ++ nameString ren g
      ++ " puts the datatype to the left of an arrow"
  HigherOrderRecursion g i ->
    "the argument "
      ++ identString i
      ++ " of "
      ++ nameString ren g
      ++ " is a function into the datatype, which MS1 does not admit yet"
  NestedRecursion g i ->
    "the argument "
      ++ identString i
      ++ " of "
      ++ nameString ren g
      ++ " mentions the datatype under another type, which MS1 does not admit yet"
  ArgumentTooLarge g i l d ->
    "the argument "
      ++ identString i
      ++ " of "
      ++ nameString ren g
      ++ " lives in "
      ++ renderLevel l
      ++ ", which the datatype's own "
      ++ renderLevel d
      ++ " does not contain"
  AmbiguousLevels g ->
    "the universe levels only "
      ++ nameString ren g
      ++ "'s constructors mention cannot be determined"
  ArgumentLevelsUnmet g ->
    "the universe levels "
      ++ nameString ren g
      ++ "'s constructor arguments require cannot all hold"
  ArgumentNotAType g i te ->
    "the argument " ++ identString i ++ " of " ++ nameString ren g ++ " is ill-typed"
      ++ concatMap ("\n  " ++) (renderTypeError ren te)
  -- Worded as a bug report because it is one: nothing the user wrote is wrong,
  -- and the term the checker refused is one they never saw (phase 14).
  NoConfusionRejected g te ->
    "the generated " ++ nameString ren g ++ " does not typecheck, which is a bug in Thena"
      ++ concatMap ("\n  " ++) (renderTypeError ren te)

-- --------------------------------------------------------------------------
-- Typing and conversion (§5.2)
-- --------------------------------------------------------------------------

-- | Why a term has no type. Each case renders its terms in the context the
-- error carries, not the session's: by the time inference has opened three
-- binders the terms mention variables the session has never heard of.
-- | Why @eliminate@ refused (§3.7, phase 17).
--
-- 'IndexTypeDepends' is the one worth reading twice: it is not a bug and not a
-- typo, it is §3.7's stated limit — homogeneous @Eq@ cannot state a constraint
-- on an index whose /type/ mentions an earlier index. The message says so,
-- because a user meeting it has done nothing wrong.
--
-- Since phase 19 it is raised only for an index that is /tied/ — one that
-- actually states an equation. A friendly index is abstracted outright and its
-- type may depend on an earlier index freely, which is why eliminating a
-- @Below n i@ whose indices are plain variables works.
--
-- And since MS9 phase 213 a tied index's equation is stated at the /actual/
-- earlier indices, its generalised side carried there along the earlier
-- equations, so this is raised only where that chain has a missing step. The
-- message names the chain rather than \"John Major\" equality, which Thena does
-- not declare.
--
-- __MS9 phase 237 left it ONE shape, and that shape may be unreachable from the
-- surface.__ Chained mentions are carried now (@~fq5gp@), so what is left is a
-- tied index whose type mentions a /friendly/ one — and a friendly index is a
-- variable mentioned by no other index, while a tied index's own term pins
-- every index its type mentions, which makes the two conditions look
-- incompatible. That is an argument and not a proof, so the guard stays: it
-- costs one list comprehension, and the alternative to refusing here is
-- 'SchemeIllTyped' from a motive nobody can read.
renderElimError :: Rendering -> ElimError -> String
renderElimError ren e = case e of
  TargetNotTypeable te ->
    "that target has no type" ++ concatMap ("\n  " ++) (renderTypeError ren te)
  TargetNotInductive ctx t ty ->
    renderCore ren ctx t ++ " is not a target: its type is " ++ renderCore ren ctx ty
      ++ ", not a fully applied datatype"
  NoEquality g ->
    "eliminating at indices needs " ++ nameString ren g ++ ", which is not declared"
  IndexTypeDepends k (Ident i) ->
    "index " ++ show k ++ " (" ++ i ++ ") has a type depending on an earlier index"
      ++ "\n  that is abstracted outright, so there is no equation to carry it along"
  IndexTypeIllTyped te ->
    "the type of a tied index has no universe, so its equation cannot be stated"
      ++ concatMap ("\n  " ++) (renderTypeError ren te)
  MotiveIllTyped te ->
    "the goal does not survive generalising the target"
      ++ concatMap ("\n  " ++) (renderTypeError ren te)
  SchemeIllTyped te ->
    "the elimination does not prove this goal"
      ++ concatMap ("\n  " ++) (renderTypeError ren te)

-- | Why specialisation by unification could not run (MS9 phase 177).
-- | Why a recursive call could not be tied to an induction hypothesis (MS9
-- phase 186).
renderRecursionError :: Rendering -> RecursionError -> String
renderRecursionError ren e = case e of
  RecursionNotAbstracted ->
    "the body was not elaborated under the name being defined"
  RecursiveNameNotApplied ->
    "the name being defined is used as a value, and only a call to it can be \
    \an induction hypothesis"
  CallMatchesNoHypothesis ctx t ->
    "no induction hypothesis is about this call, so it is not structurally \
    \smaller: " ++ renderCore ren ctx t
  CallMatchesSeveral ctx t k ->
    "this call names " ++ show k ++ " arguments that have an induction \
    \hypothesis, so which one it recurses on is not written down: "
      ++ renderCore ren ctx t
  CallVariesAFixedPremise ctx t p a ->
    "the split fixed " ++ renderCore ren ctx p ++ " and this call passes "
      ++ renderCore ren ctx a ++ ", so it is not the induction hypothesis — a \
      \premise the induction varies is bound inside the arm and not before the \
      \split: " ++ renderCore ren ctx t

renderSpecialiseError :: Rendering -> SpecialiseError -> String
renderSpecialiseError ren e = case e of
  NotThatConstructor g -> nameString ren g ++ " is not a constructor"
  MethodNotShaped want eqs _ ->
    "that is not a method of this constructor: it needs "
      ++ count want "binder" ++ " and " ++ count eqs "equation"
  NotAnEquation tys ->
    "the equation block has " ++ count (length tys) "binder"
      ++ " and one of them is not an equation"
  TransportedEquation why k _ ->
    "a later equation is stated about equation " ++ show k ++ "'s proof,"
      ++ "\n  and " ++ blockedBy why
  SpecialisedIllTyped te ->
    "the specialised method does not prove this one"
      ++ concatMap ("\n  " ++) (renderTypeError ren te)

-- | What a transported chain is waiting on, in the words a reader can act on.
-- 'Thena.Errors.ChainBlocker' carries why each one is what it is.
blockedBy :: ChainBlocker -> String
blockedBy why = case why of
  ByDeletion ->
    "deleting it would need UIP, which this system does not have"
  ByInjectivity ->
    "taking it apart would need no-confusion backwards, which is not generated"
  BySolution ->
    "solving it needs the prelude's DPair, which is not declared here"

renderTypeError :: Rendering -> TypeError -> [String]
renderTypeError ren e = case e of
  UnknownVariable ctx x       -> [nameIn ctx x ++ " is not in scope"]
  UnknownGlobal g        -> [nameString ren g ++ " is not declared"]
  WrongNumberOfLevelArguments g want got ->
    [ nameString ren g ++ " has " ++ count want "level parameter"
        ++ ", and was given " ++ count got "level argument"
    , "its level parameters are prenex, so a use writes every one of them"
    ]
  LooseIndex i           -> ["a loose de Bruijn index " ++ show i ++ " reached the checker"]
  NotAType ctx t ty      ->
    [renderCore ren ctx t ++ " is not a type — it has type " ++ renderCore ren ctx ty]
  NotAFunction ctx t ty  ->
    [renderCore ren ctx t ++ " cannot be applied — it has type " ++ renderCore ren ctx ty]
  NotOfType ctx t want got why ->
    [ renderCore ren ctx t ++ " has type " ++ renderCore ren ctx got
    , "  but " ++ renderCore ren ctx want ++ " was expected"
    ] ++ renderConversionFailure ren why
  UnknownDatatype g         -> [nameString ren g ++ " is not a declared datatype"]
  NotAMotive ctx m ty    ->
    [ renderCore ren ctx m ++ " is not a motive for this family"
    , "  it has type " ++ renderCore ren ctx ty ++ ", which does not end in a universe"
    ]
  Unsaturated g ty       ->
    [nameString ren g ++ " is not given enough arguments — " ++ renderCore ren [] ty ++ " is left over"]
  OverApplied g          -> [nameString ren g ++ " is given too many arguments"]

-- | Why two terms are not convertible: where, then what.
renderConversionFailure :: Rendering -> ConversionFailure -> [String]
renderConversionFailure ren (ConversionFailure sites clash) =
  [ "  " ++ where_ ++ renderClash ren clash ]
  where
    where_
      | null sites = ""
      | otherwise  = concatMap ((++ ", ") . siteWord ren) sites

siteWord :: Rendering -> Site -> String
siteWord ren site = case site of
  TheDomain i        -> "in the domain of " ++ identString i
  TheBody i          -> "under " ++ identString i
  TheFunction        -> "in the function"
  TheArgument        -> "in the argument"
  TheArgumentOf g k  -> "in argument " ++ show (k + 1) ++ " of " ++ nameString ren g
  TheParameter k     -> "in parameter " ++ show (k + 1)
  TheMotive          -> "in the motive"
  TheMethod k        -> "in method " ++ show (k + 1)
  TheIndex k         -> "in index " ++ show (k + 1)
  TheTarget          -> "in the target"
  TheClaimed         -> "in the claimed type"
  TheActual          -> "in the body's own type"
  TheTrusted         -> "in the trusted body"

renderClash :: Rendering -> Clash -> String
renderClash ren clash = case clash of
  HeadsDiffer ctx a b  -> renderCore ren ctx a ++ " and " ++ renderCore ren ctx b ++ " do not match"
  LevelsDiffer a b ->
    renderLevel a ++ " and " ++ renderLevel b ++ " are different universes"
  NamesDiffer a b      -> nameString ren a ++ " and " ++ nameString ren b ++ " are different names"
  VariablesDiffer a b  -> "the variables " ++ show a ++ " and " ++ show b ++ " are different"
  CountsDiffer a b     -> show a ++ " arguments against " ++ show b

-- | A variable's display name, taken from the context the error carries.
nameIn :: Context -> Var -> String
nameIn ctx x = nameAt x (envOf ctx)

-- | A name, written the way the reader of this text would write it (MS10
-- phase 254) — see 'Thena.Core.Term.shortestEnding'.
nameString :: Rendering -> GlobalName -> String
nameString ren = shortestEnding (renderingKnown ren) (renderingScope ren)

identString :: Ident -> String
identString (Ident i) = i

-- | @:matches@ — the rules that apply at the focus, in dispatch order (§7.6).
--
-- One per line, spelled the way it would be invoked: the name, then a
-- placeholder per parameter. Not the head: the user asked what could be done
-- next, and the tests are why the answer is what it is rather than part of it.
--
-- **Order is meaning here.** §8 fixes dispatch order as definition order, so
-- the first line is the one the engine would try first when phase 16 makes it
-- able to. Ranking and grouping the list for display is a separate question and
-- deliberately deferred past MS5 (§8).
ruleSuffix :: String
ruleSuffix = ".thena.rules"

-- | One line per base, as @:load@ reports what it installed.
loadedLine :: RuleBase -> String
loadedLine b = "loaded " ++ baseName b ++ " (" ++ plural n "rule" ++ ")"
  where n = length (baseRules b)

plural :: Int -> String -> String
plural 1 w = "1 " ++ w
plural n w = show n ++ " " ++ w ++ "s"

-- | @:bases@ — **name, description if there is one, and path**, which is what
-- the user asked for, 2026-08-25. In search order, which is the point of
-- listing them at all.
-- | @:help@ — the driver's commands, in two blocks.
--
-- **The split is on the leading colon and on nothing else**, because that is
-- exactly what §2.4's rule says: a bare word acts, a word with a colon looks.
-- The driver therefore hands over one list and is not asked which block each
-- line belongs in.
--
-- Glosses line up in a column, and a spelling too wide for it takes the next
-- line instead — the field descents are the only two that do, and widening the
-- column for them would push every other gloss off a narrow terminal.
renderHelp :: [(String, String)] -> [String]
renderHelp rows =
     ["a bare word acts, a word with a colon looks."]
  ++ block acts ++ block looks
  ++ [ ""
     , "any other bare word calls a rule of that name; :rules lists them."
     , "docs/MANUAL.md is the full reference."
     ]
  where
    (looks, acts) = partition ((== ":") . take 1 . fst) rows

    block rs = "" : concatMap line rs

    width = 28
    line (spelling, gloss)
      | length spelling <= width =
          ["  " ++ spelling ++ pad (width - length spelling) ++ "  " ++ gloss]
      | otherwise = ["  " ++ spelling, "  " ++ pad width ++ "  " ++ gloss]

renderBases :: [RuleBase] -> [String]
renderBases [] = ["no rule base is loaded"]
renderBases bs = concatMap one bs
  where
    one b = (baseName b ++ maybe "" ("   " ++) (baseDescription b)) : ["    " ++ basePath b]

-- | @:rules@ — the rules themselves, under the base each came from, in search
-- order, **one line per CLAUSE**.
--
-- **It stopped sharing a line with @:matches@ on 2026-11-19**, and the two now
-- answer different questions on purpose. @:matches@ is /what could I do here/,
-- so his ruling collapsed it to one row per name and arity. This is /what is in
-- this file/, where a clause is the thing that is in it: a base listing that
-- showed @elaborate ‹t›@ once would be hiding twenty-two written rules from
-- someone reading the file they came from.
--
-- **So the clause\'s patterns stay here as written** — @reverse-onto []
-- ‹acc›@ beside @reverse-onto [x, ...xs] ‹acc›@ — which is what they are for:
-- they say what shape that clause takes, and here there is a second row for
-- them to be told apart from.
renderRuleBases :: Rendering -> [RuleBase] -> [String]
renderRuleBases _ [] = ["no rule base is loaded"]
renderRuleBases ren bs = concatMap one bs
  where
    one b = baseName b : map (("  " ++) . renderRuleClause ren) (baseRules b)

-- | One clause's own line: its name and its parameters as written.
--
-- **A variable keeps its corners and anything else is shown as written.** The
-- corners say /put something here/, which is true of @x@ and false of
-- @[a, ...rest]@ — that one says what shape the something must be (MS5 phase
-- 82). This is the half of the old @:matches@ line that stayed true when a row
-- became a rule: here there is a second row for a shape to be told apart from.
--
-- **Exported so one spelling serves the listing and the check on it**:
-- "Thena.View.Rules" draws the same line from a 'Thena.View.Rules.RuleView',
-- and @Thena.View.RulesTests@ crosses the two.
-- **AND ITS FOCUS, WHEN IT WROTE ONE** (MS12 phase 358, @~9j34x@). A clause
-- that asks about the focus says so on its own line, for the reason the
-- parameters are here: the listing's job is to let a reader tell two clauses of
-- one name apart, and after @at@ lands in the base the focus is what tells most
-- of them apart.
renderRuleClause :: Rendering -> Rule -> String
renderRuleClause ren r =
  unwords
    (nameString ren (ruleName r) : map written (ruleParams r))
      ++ focusPart
  where
    written pt = case pt of
      PVar n -> "‹" ++ n ++ "›"
      _      -> renderPattern pt

    focusPart = case ruleFocus r of
      Nothing -> ""
      Just cp -> " at " ++ componentPText written cp

renderRuleFileError :: Rendering -> FilePath -> RuleFileError -> [String]
renderRuleFileError ren path e = case e of
  NoRuleHeader ->
    [ path ++ ": needs a header line — rule base \8249name\8250 \8249description\8250 where" ]
  RuleSyntaxError se -> [path ++ ": " ++ renderSyntaxError se]
  RuleIllFormed es   -> map ((path ++ ": ") ++) (map (renderRuleError ren . faultWhy) es)
  -- **A caller's mistake, said plainly** (MS11 phase 276), the twin of
  -- 'ConsultsUnread': a base that states a dependency reached a door that
  -- cannot read a file.
  RuleImportsUnread ms ->
    [ path ++ ": imports " ++ intercalate ", " (map moduleText ms)
        ++ ", and they were not read" ]
  -- **'ImportSelectsUnoffered' with the path in front of it** (MS11 phase 306):
  -- the same sentence, because it is the same mistake in the other syntax.
  RuleSelectsUnoffered m gs ->
    [ path ++ ": " ++ moduleText m ++ " offers no "
        ++ intercalate ", " (map (nameString ren) gs) ]

renderRuleError :: Rendering -> RuleError -> String
renderRuleError ren e = whereRuleError ren e ++ whatRuleError e

-- | Which rule and which instruction — the half a typed line has no use for.
--
-- Split from the message at MS5 phase 62b, when a REPL line started being
-- resolved by the same pass a rule file is: the reasons are identical and the
-- placing is not, so a line says only what was wrong.
whereRuleError :: Rendering -> RuleError -> String
whereRuleError ren e = case e of
  DeclarationInBody g i   -> inRule g i
  BoundNonProducing g i _ -> inRule g i
  UnboundInRule g i _ _   -> inRule g i
  NoSuchTest g _          -> inName g
  ObjectRegionUnparsed g i _ _ _ -> inRule g i
  ObjectRegionNotATerm g i _ _   -> inRule g i
  NoObjectProduction g i _ _     -> inRule g i
  UnboundInHead g _       -> inName g
  BadTestOperands g _     -> inName g
  ReservedName g _        -> inName g
  BadPattern g _          -> inName g
  CorePatternForm g _     -> inName g
  CorePatternNotInScope g _  -> inName g
  CorePatternAmbiguous g _ _ -> inName g
  FocusPatternForm g _    -> inName g
  RepeatedInPattern g _   -> inName g
  BadOperands g i _       -> inRule g i
  NoSuchTag g i _         -> inRule g i
  AmbiguousTag g i _ _    -> inRule g i
  BadRegion g i _ _       -> inRule g i
  -- The signature ren errors (MS5 phase 67) name a signature ren and not a rule: they
  -- are found before anything is resolved into a 'Thena.Instral.Ops.Rule' at all.
  UnknownType n _         -> inSignature n
  TypeArity n _ _ _       -> inSignature n
  TypeVariableApplied n _ -> inSignature n
  UnitInsideAType n       -> inSignature n
  DuplicateSignature n _  -> inSignature n
  AnnotationWithoutBinding g i _ -> inRule g i
  InAnnotation g i n _    -> "in " ++ nameString ren g ++ ", instruction " ++ show (i + 1)
                               ++ ", the type of " ++ n ++ ": "
  ReturnInSurfaceBlock g i -> inRule g i
  FunctionLeavesNothing n -> "in " ++ n ++ ": "
  FunctionClauseUnreachable n _ -> "in " ++ n ++ ": "
  RuleAndFunction n _     -> "in " ++ n ++ ": "
  where
    -- **Counted from 1, as a type error is** (MS5 phase 91, @ms5\/CLOSEOUT.md@
    -- 44). The index is the written statement from zero — the same count
    -- 'Thena.Instral.Infer' keeps — so the two passes name one line one way.
    inRule g i = "in " ++ nameString ren g ++ ", instruction " ++ show (i + 1) ++ ": "
    inName g   = "in " ++ nameString ren g ++ ": "
    inSignature n = "in the signature of " ++ n ++ ": "

-- | The same, for a TYPED LINE rather than a rule (MS12 phase 324).
--
-- **One reason differs and the rest do not**, which is why this delegates:
-- 'UnboundInRule' is worded for a rule, and a rule has parameters. A typed line
-- has none and can never have one, so /no parameter or earlier binding is
-- called id1/ named something the reader\'s context cannot contain — found from
-- his own transcript, 2026-11-19. The split follows 'whereRuleError'\'s, made at
-- MS5 phase 62b for the same reason: a line and a file want the same reasons
-- said differently.
whatLineError :: RuleError -> String
whatLineError e = case e of
  UnboundInRule _ _ n ty -> "nothing in this line binds " ++ n ++ nameHint ty n
  _                      -> whatRuleError e

-- | How to write what belongs there, when the position says a name.
--
-- **Only for 'Ty.TName'**, and that is the whole of the rule: a bare word is a
-- reference everywhere in @instral@, and the one position where a reader
-- plausibly meant a literal instead is the one that wants a name. A @'TCore'@
-- or @'TString'@ position gets nothing, because quoting the word there would be
-- a different mistake — @say "m"@ prints the letter @m@.
nameHint :: Ty -> String -> String
nameHint ty n = case ty of
  Ty.TName -> " \8212 a name is written \"" ++ n ++ "\""
  _     -> ""

-- | What was wrong, said without saying where.
whatRuleError :: RuleError -> String
whatRuleError e = case e of
  DeclarationInBody _ _   -> "a declaration is a command, not a rule-body operation"
  BoundNonProducing _ _ n -> n ++ " is bound to an operation that leaves nothing"
  UnboundInRule _ _ n ty  -> "no parameter or earlier binding is called " ++ n
                               ++ nameHint ty n
  NoSuchTest _ w          -> "no such test: " ++ w
  -- **The words @:parse@ uses**, from the same renderer, because it is the
  -- same parser and the same grammar (MS6 phase 104c).
  ObjectRegionUnparsed _ _ lang src why -> renderUnparsed lang src why
  ObjectRegionNotATerm _ _ lang why -> "in " ++ lang ++ "`\8230`: " ++ case why of
    NoSuchProduction n -> n ++ " is not a production of any language"
    Incomplete _       -> "a splice stands where a term has to be written out"
    NotForSlot n x     -> n ++ " cannot take " ++ x ++ " there"
  NoObjectProduction _ _ lang w -> lang ++ " has no production called " ++ w
  UnboundInHead _ n       -> "no parameter is called " ++ n
  BadTestOperands _ w     -> w ++ " was written with the wrong arguments"
  ReservedName _ n        ->
    n ++ " is a value, not a name — it cannot be a parameter or a binding"
  BadPattern _ w          ->
    "no pattern is written (" ++ w
      ++ " …) — some takes one argument and nothing else takes any"
  RepeatedInPattern _ n   ->
    n ++ " is bound twice by one clause's parameters"
  BadOperands _ _ w       -> w ++ " was written with the wrong arguments"
  NoSuchTag _ _ tag       ->
    "no language is called " ++ tag ++ " — the built-in tags are surface and core"
  -- **Both are named, and in full** (MS10 phase 267): their short spellings are
  -- the one word that is the problem, so the path is the whole of the answer.
  AmbiguousTag _ _ tag ls ->
    tag ++ " could be " ++ intercalate " or " (map nameDotted ls)
      ++ ", so it is ambiguous here"
  BadRegion _ _ tag why   ->
    "this " ++ tag ++ " term did not parse: " ++ renderSyntaxError why
  -- **It says what was written and not that the region is wrong**, because
  -- every one of these forms is a term the development calculus writes and a
  -- pattern will read at a later landing (MS12 phase 352, @spec\/machine.md@
  -- §8).
  CorePatternForm _ what  ->
    what ++ " is not read in a core pattern yet"
  CorePatternNotInScope _ w ->
    w ++ " is not in scope, and a word in a core pattern names a global"
  CorePatternAmbiguous _ w ls ->
    w ++ " could be " ++ intercalate " or " (map nameDotted ls)
      ++ ", so it is ambiguous here"
  -- **The one position of an @at@ pattern that takes @_@ and nothing else.**
  -- What stands under a guess is a development and not a term, so the message
  -- says what is there rather than offering a spelling that would work.
  FocusPatternForm _ what ->
    what ++ " cannot stand under a guess's ≐ — write _, and read the"
      ++ " development with goal"
  UnknownType _ w         -> w ++ " is not a type"
  TypeArity _ w want got  ->
    w ++ " takes " ++ show want ++ ", not " ++ show got
  TypeVariableApplied _ v ->
    v ++ " is a type variable, and a variable takes no arguments"
  UnitInsideAType _       ->
    "() says a rule leaves nothing, so it can only be the result"
  -- A local always holds a value, so for one @()@ is not misplaced: it is
  -- impossible, whether it is the whole type or what a function type gives.
  InAnnotation _ _ n (UnitInsideAType _) ->
    "() is nothing, and " ++ n ++ " holds a value — a local's type cannot be () or give ()"
  InAnnotation _ _ _ inner -> whatRuleError inner
  DuplicateSignature _ a  ->
    "two signatures for the same name at " ++ show a
      ++ (if a == 1 then " argument" else " arguments")
  AnnotationWithoutBinding _ _ n ->
    "there is no " ++ n ++ " = … after this type, so it says nothing about anything"
  ReturnInSurfaceBlock _ _ ->
    "a do block in a surface term is the solution to the hole it stands in, "
      ++ "so there is nothing for a return to answer"
  FunctionLeavesNothing _ ->
    "the right of the = leaves no value, so there is nothing to return"
  FunctionClauseUnreachable _ k ->
    "a function has one clause, and nothing tells a second one at " ++ show k
      ++ (if k == 1 then " argument" else " arguments")
      ++ " apart from the first — write a rule if you want the clauses searched"
  RuleAndFunction _ k     ->
    "this name is both a rule and a function at " ++ show k
      ++ (if k == 1 then " argument" else " arguments")

-- | @:accepts@ and @:produces@ (MS5 phase 71).
--
-- **Each row says whether it is a rule or a function**, because the query lists
-- both (his ruling) and the two are reached differently — a rule may also be
-- found by @:matches@, a function never is.
-- | Strip the synthetic rule name a typed entry is checked under (MS5, reviewed
-- 2026-09-12) — the line is in front of you, so naming it says nothing.
dropEntry :: String -> String
dropEntry t = case stripPrefix "entry, " t of
  Just rest -> rest
  Nothing   -> t

renderFitting
  :: Rendering -> String -> Ty -> [(GlobalName, Int, Bool, Signature)] -> [String]
renderFitting _   verb ty [] = ["nothing " ++ verb ++ " a " ++ renderTy ty]
renderFitting ren _    _  fs = map one fs
  where
    one (gn, k, isRule, sg) =
      "  " ++ nameString ren gn ++ "/" ++ show k ++ " : " ++ renderSignature sg
        ++ (if isRule then "   (rule)" else "")

-- | A pattern, spelled the way it is written (MS5 phase 82).
--
-- **Crossed with the grammar by @RuleSyntaxTests@**, which is this codebase's
-- standing rule after @ms5\/CLOSEOUT.md@ 26: a printer and its reader disagreed
-- about a structure neither owns, twice in two days, and both had shipped. Every
-- form below parses back to the pattern it came from.
renderPattern :: Pattern -> String
renderPattern pt = case pt of
  PVar n      -> n
  PWild       -> "_"
  PInt k      -> show k
  PChar c     -> show c
  PBool True  -> "true"
  PBool False -> "false"
  PText t     -> show t
  PPair a b   -> "(" ++ renderPattern a ++ ", " ++ renderPattern b ++ ")"
  -- **@some@ takes parentheses because it takes an argument** and @none@ does
  -- not, which is §6.0.1 at a parameter position and not a special case.
  PSome a     -> "(some " ++ renderPattern a ++ ")"
  PNone       -> "none"
  PObject sk  -> renderSkeleton renderPattern sk
  -- **The one pattern form that prints back to the region it was written as**
  -- (MS12 phase 352): the development calculus needs no grammar to be written,
  -- so 'Thena.Syntax.Print.corePText' is in the module whose output reads back
  -- and both display printers call it rather than carrying a copy each.
  PCore cp    -> corePText renderPattern cp
  PList ps mt ->
    "[" ++ intercalate ", " (map renderPattern ps ++ tl) ++ "]"
    where tl = case mt of
                 Nothing -> []
                 Just t  -> ["..." ++ renderPattern t]

renderMatches :: Rendering -> [MatchedRule] -> [String]
renderMatches _ [] = ["no rule applies here"]
renderMatches ren rs = map one rs
  where
    one r =
      unwords (nameString ren (matchedName r) : map placeholder (matchedParams r))
        ++ maybe "" ((" : " ++) . renderSignature) (matchedType r)

    -- **Every parameter gets corners now, whatever the clause wrote there.**
    -- Until 2026-11-19 a pattern that was not a variable printed as written —
    -- @reverse-onto [] ‹acc›@ — because a row was one clause and the shape was the
    -- only thing telling two rows of one name apart. A row is a rule now, so
    -- there is no second row to tell it from, and the shape belongs to a clause
    -- this row does not name: printing @[]@ here would say /type an empty list/
    -- when the other clause takes a cons. **The corners say put something here,
    -- which is the whole of what a row can honestly promise**, and the type
    -- beside it says what.
    --
    -- A pattern that binds no name has none to show, so it shows what kind of
    -- thing it is instead — @‹list›@, @‹some›@ — which is still a promise the
    -- row can keep, since every clause of this arity is behind it.
    placeholder pt = case pt of
      PVar n -> corners n
      _      -> corners (patternKind pt)

    corners n = "‹" ++ n ++ "›"


-- | @:choices@ — the live choice points, nearest first (§7.7).
--
-- One line each: the identifier @retry ‹n›@ names it by, the alternative it is
-- running now, and the ones still untried in dispatch order. Every choice point
-- listed has something left, which is the peek's invariant (§7.3) and the
-- reason there is no \"exhausted\" column.
--
-- **EVERY ALTERNATIVE CARRIES THE LINE ITS CLAUSE WAS WRITTEN AT** (MS12 phase
-- 342, @~mhz7j@, his direction of 2026-11-23). The unit being chosen is a
-- clause and the name belongs to the rule, so a fork between two clauses of one
-- name printed that name twice and said nothing else — @any-of   untried:
-- any-of@. The line is what always tells them apart.
--
-- **THE FILE'S NAME AND NOT ITS PATH**, and that is deliberate twice over. A
-- base's 'Thena.Rules.basePath' is absolute by the time it is loaded —
-- @\/Users\/…\/rules\/standard.thena.rules@ — so a transcript carrying it would
-- be a transcript of the machine it ran on, and every golden holding a
-- @:choices@ row would be unportable. The name is also what a person needs: it
-- tells two bases apart, which a line number alone does not.
-- 'Thena.View.Choices.altViewPath' hands a frontend the whole path, because a
-- pane that opens the clause needs it and is not a transcript.
--
-- The identifier is minted from the session's name counter, chosen by the user
-- 2026-08-23, so the numbers are unique and stable but not consecutive — every
-- binder minted in between spends the counter too.
renderChoices :: Rendering -> [ChoicePoint] -> [String]
renderChoices _ [] = ["no choice points"]
renderChoices ren cs = map one cs
  where
    one c =
      show (pointId c) ++ "  " ++ alt (pointRule c)
        ++ "   untried: " ++ intercalate ", " (map alt (pointAlts c))

    alt a = nameString ren (altRule a) ++ case altAt a of
      Nothing -> ""
      Just o  ->
        " (" ++ fileNameOf (Ops.originPath o)
             ++ ":" ++ show (posLine (Ops.originAt o)) ++ ")"

-- | The last segment of a path (MS12 phase 342).
--
-- **By hand and not @System.FilePath@**: the library depends on @base@ and the
-- parsers alone, @filepath@ is a dependency of the TUI executable only, and one
-- @reverse@ is not worth widening what this package needs.
fileNameOf :: FilePath -> FilePath
fileNameOf = reverse . takeWhile (/= '/') . reverse

-- | A definition's prenex level parameters, as a declaration writes them:
-- @{ℓ₀ ℓ₁}@, and nothing at all when there are none (phase 31b).
levelParams :: [LevelVar] -> String
levelParams [] = ""
levelParams vs = " {" ++ unwords (map levelVarName vs) ++ "}"

-- | @1 thing@, @2 things@ — so a message never reads "1 level arguments".
count :: Int -> String -> String
count k what = show k ++ " " ++ what ++ (if k == 1 then "" else "s")

-- | @in the grammar of LC@ or @in the context Ctx@ (MS6 phase 101).
blockAt :: BlockKind -> String -> String
blockAt k g = case k of
  LanguageBlock -> "in the grammar of " ++ g
  ContextBlock  -> "in the context " ++ g
  JudgmentBlock -> "in the judgment " ++ g
  -- MS8 phase 158: the one block that names a grammar it did not declare, so
  -- the phrase says the notation is /for/ it.
  NotationBlock -> "in the notation for " ++ g

-- | @an Int@, @a Ty@ — what an argument ranges over, with its article.
sortPhrase :: Rendering -> Sort -> String
sortPhrase ren s = article word
  where
    -- **Not a name**: a universe's spelling is a word, and wrapping it in a
    -- 'GlobalName' only to unwrap it again is what this used to do.
    word = case s of
      OfLanguage g -> nameString ren g
      OfClass _ t _ -> nameString ren t
      OfUniverse k -> universeSpelling k
    article w = (if take 1 w `elem` map (: []) "AEIOU" then "an " else "a ") ++ w

-- | A reading, as the production names applied to their slots (MS6 phase
-- 102): @abs(x, base, var(x))@. A class's match is its text, a hole is @?@.
renderTree :: Earley.Tree -> String
renderTree = renderTreeIn (rendering [] 0)

-- | __The same, written where the reader stands__ (MS12 phase 313).
--
-- **A production's name is the constructor's name**, so it shortens exactly as
-- any other name does: a language lives under its module's namespace now, and
-- @Tm.cond(…)@ is what a reader with that module opened writes, where the whole
-- path @a.b.C.Tm.cond(…)@ is what they would have to write without it.
-- 'nameString' is the one spelling, asked here as everywhere.
--
-- **The node name comes back as text and goes out as text**: the parser is keyed
-- by the dotted name, so this reads it with 'nameFromText' and keeps it verbatim
-- where nothing answers — a hand-built rule in a test has no environment and no
-- scope, which is what 'renderTree' is.
renderTreeIn :: Rendering -> Earley.Tree -> String
renderTreeIn ren t = case t of
  Earley.Node n [] -> word n
  Earley.Node n cs ->
    word n ++ "(" ++ intercalate ", " (map (renderTreeIn ren) cs) ++ ")"
  Earley.Token x -> x
  Earley.PlaceholderAt _ -> [Earley.placeholderChar]
  Earley.SpliceOf k -> "${" ++ show k ++ "}"
  where
    word n = case nameString ren (nameFromText n) of
      "" -> n
      w  -> w

-- | Why a tagged term literal is not one term of its language. Shared by the
-- surface's reader and the development calculus's (MS6 phase 110), so a region
-- that is refused says the same thing wherever it was written.
renderObjectError :: ObjectError -> String
renderObjectError e = case e of
  NoSuchObjectLanguage lang ->
    "no language called " ++ lang ++ " has been declared"
  -- **Both named in full**, because writing the path is what resolves it.
  ObjectLanguageAmbiguous lang ls ->
    lang ++ " could be " ++ intercalate " or " ls ++ ", so it is ambiguous here"
  NoSuchObjectProduction lang w ->
    lang ++ " has no production called " ++ w
  ObjectNotParsed lang text why -> renderUnparsed lang text why
  ObjectNotATerm lang why -> "in " ++ lang ++ "`\8230`: " ++ case why of
    NoSuchProduction n -> n ++ " is not a production of any language"
    Incomplete x -> "the " ++ x ++ " is missing, and a constructor has no missing argument"
    NotForSlot n x -> n ++ " cannot take " ++ x ++ " there"
  -- **It says which tag does work here**, because the two are written the same
  -- way and the writer has reached for the wrong one (MS10 phase 266).
  BuiltInTagNotATerm tag ->
    tag ++ "`\8230` is not a term of the development calculus, so it cannot be"
        ++ " written here — only core`\8230` can"
  CoreRegionUnread tag why -> "in " ++ tag ++ "`\8230`: " ++ renderSyntaxError why
  RegionSpliceNotAName tag ->
    "in " ++ tag ++ "`\8230`: an escape here holds a name and nothing else,"
          ++ " so write ${x} and apply it outside the region"

-- | Why an object term did not parse, in @ms6\/SPEC.md@ §7.5's form: the
-- language and the text first, as a tagged literal would be written.
renderUnparsed :: String -> String -> Earley.ParseFailure -> String
renderUnparsed = renderUnparsedIn (rendering [] 0)

-- | __The same, where the reader stands__ (MS12 phase 313).
--
-- **A reading names productions, and a production's name is under its module's
-- namespace now** — so a reader with that module open sees @app(var(f), …)@
-- where a caller with no scope has to write the whole path. 'renderTreeIn' is
-- the shortening and this is the one message that has a reader to shorten for:
-- @:parse@ answers a line somebody typed. **The block and rule-file refusals
-- keep 'renderUnparsed'**, having no scope to offer — they are about a file,
-- not about a prompt.
renderUnparsedIn :: Rendering -> String -> String -> Earley.ParseFailure -> String
renderUnparsedIn ren lang text why =
  "in " ++ lang ++ "`" ++ text ++ "`: " ++ parseFailureReasonIn ren text why

-- | Why a text did not parse, without saying which text.
parseFailureReason :: String -> Earley.ParseFailure -> String
parseFailureReason = parseFailureReasonIn (rendering [] 0)

parseFailureReasonIn :: Rendering -> String -> Earley.ParseFailure -> String
parseFailureReasonIn ren text why = case why of
  Earley.Ambiguous a b ->
    "this term parses two ways, as " ++ renderTreeIn ren a
      ++ " and as " ++ renderTreeIn ren b
  -- **The production is named as the reader writes it too** — it is the
  -- parser's dotted key, which is the production's own name.
  Earley.Disagrees r x a b ->
    spelled r ++ "'s " ++ x
      ++ " is written more than once and must read the same each time, "
      ++ "but here it is " ++ renderTreeIn ren a ++ " and " ++ renderTreeIn ren b
  Earley.Unbounded h ->
    "this term parses without end, because " ++ spelled h
      ++ " can derive itself from the same text"
  Earley.Stuck p expected
    | p >= length text -> "the term ends too soon" ++ expecting expected
    | otherwise ->
        "unexpected " ++ escapeChar (text !! p) ++ " at character " ++ show (p + 1)
          ++ expecting expected
  where
    -- A production's key, as the reader writes it: the shortest ending that
    -- still means it ('renderTreeIn''s own move, for a name that arrives as
    -- text rather than in a tree).
    spelled n = case nameString ren (nameFromText n) of
      "" -> n
      w  -> w
    expecting [] = ""
    -- **BY THE TEXT, SO TWO SYMBOLS SPELLED ALIKE ARE SAID ONCE** (2026-11-10).
    -- A class's qualified substitution puts a terminal and a name slot of the
    -- same spelling in one position — @E[x: x -> N]@ for a class called @x@ —
    -- and the message read /expecting x or x/, which tells a reader nothing and
    -- reads as a defect. What a reader can act on is the text they would type.
    expecting ss = ", expecting " ++ oneOf (nub (map symbolText ss))
    symbolText s = case s of
      Earley.Literal x -> x
      Earley.Scan n _ -> n
      -- **A NONTERMINAL IS A KEY, SO IT IS SPELLED — MS12 phase 313.** The
      -- parser is keyed by a grammar's own name, which carries the module's
      -- namespace since that phase, and @expecting Printing.LC@ named a
      -- language by a path the reader never wrote.
      Earley.Nonterminal n -> spelled n
    oneOf ws = case reverse ws of
      [w] -> w
      w : rest -> intercalate ", " (reverse rest) ++ " or " ++ w
      [] -> ""

