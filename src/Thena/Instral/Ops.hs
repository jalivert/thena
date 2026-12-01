-- | The instruction language (§7.2).
--
-- Imperative and assignment-style: a body is a list of instructions, each
-- either binding its result to a name or discarding it. The stepper in
-- "Thena.Engine" is what runs them; nothing here executes anything.
--
-- INCOMPLETE BY DESIGN. §12 invariant 5: the op vocabulary is discovered by
-- writing tactics, not designed up front. Phase 4 has the five ops its two
-- commands need, and every later phase adds the ops its own deliverable
-- exercises.
module Thena.Instral.Ops
  ( Name
  , Env
  , Identifier (..)
  , Value (..)
  , Operand (..)
  , RegionBit (..)
  , operandIn
  , Instr (..)
  , Op (..)
  , produces
  , resultOf
  , operandTypes
  , operandsOf
  , signatureOf
  , refsIn
  , opKeyword
  , partWords
  , partOf
  , Part (..)
  , AnswerKind (..)

    -- * Rules (§8)
  , Rule (..)
  , Origin (..)
    -- | Re-exported from "Thena.Instral.Pattern" (MS5 phase 84), so that every
    -- existing @import Thena.Instral.Ops (Pattern (..))@ still reads. The type moved a
    -- layer down because "Thena.Errors" must name it; nothing else changed.
  , Pattern (..)
  , Skeleton (..)
  , Slot (..)
  , CoreP (..)
  , LevelP (..)
  , ComponentP (..)
  , CoreSlot (..)
  , corePSlots
  , patternBinds
  , componentPBinds
  , patternIrrefutable
  , matchPattern
  , matchCore
  , matchPatterns
  , matchClause
  , matchFocus
  , matchHead
  , Test (..)
  ) where

import Data.Bifunctor (first)
import Data.Maybe (isJust)

import Thena.Core.Level (Level, levelOfNat)
import Thena.Core.Term
  (Core (App, Primitive, Trusted, Universe),
   GlobalName (..), Ident (..), Literal (..), Opened, Var,
   nameDotted)
-- | Qualified for one constructor: the kernel's 'Thena.Core.Term.Eliminate' and
-- this module's own 'Eliminate' op are different things of one name.
import qualified Thena.Core.Term as Term
import Thena.Instral.Pattern
  ( Pattern (..), Skeleton (..), Slot (..), CoreP (..), CoreSlot (..), LevelP (..)
  , ComponentP (..), componentPSlots, componentPBinds
  , corePSlots, patternBinds, patternIrrefutable )
import Thena.Instral.Type (Signature (..), Ty (..))
import Thena.Development.Cursor (Part (..), Cursor, Focus (..), focus)
import qualified Thena.Development.Component as Component
import Thena.Core.Reduce (whnf)
import Thena.Global.Env (ArgRole, GlobalEnv, InductiveDefinition)
import Thena.Language.Reader (Block)
import Thena.Surface.Concrete
  (Plicity, SurfacePattern, ObjectPiece (..), Surface (SurfaceObject))
import Thena.Tactics.Eliminate (MethodShape, spineOf)
import Thena.Tactics.Specialise (Binder)
import Thena.Syntax.Concrete (Raw, splicesIn)
import Thena.Syntax.Lexer (Pos)
import Thena.Surface.Zipper (SurfaceZipper)
import qualified Thena.Surface.Zipper as Zipper

-- | A name in a rule body's environment. Not a 'Thena.Core.Term.Var' and not an
-- 'Thena.Core.Term.Ident': those name things in the development, this names an
-- intermediate result inside one body.
type Name = String

-- | What 'Bind' introduces; scoped to the body, and rewound structurally when a
-- frame is popped (§7.5).
type Env = [(Name, Value)]

-- | 'VTerm' held a 'Thena.Development.Partial.Partial' from phase 4 until MS5
-- phase 66a, so that a term, a variable and a whole development could share one
-- constructor and there would be no @VVar@, @VCore@ and @VPartial@ to keep in
-- step. **The development reading was never inhabited.** Every construction in
-- @src\/@ — 26 of them, across "Thena.Driver" and "Thena.Engine" — was
-- @Trailing t@; the only value that was not was hand-built in @EngineTests@ to
-- check that 'Thena.Errors.ExpectedTerm' fires for a state the language cannot
-- reach. So the case cost a run-time check on every op that wanted a term and
-- bought nothing, and it is gone: 'VTerm' holds a 'Core'.
--
-- **A 'Value' constructor now means one thing**, which is what the type system
-- (66b) needs of it. @Development@ stays a separate @instral@ type — his ruling,
-- 2026-09-11 — and it has no introduction form until an op produces one; that is
-- the separation, not a constructor standing empty beside this one.
--
-- **'VRule' was deleted at phase 23**, and with it §7.2's \"rules are values, so
-- @Call@ and higher-order rules fall out\". A call names a rule and the base is
-- searched at run time (§8), so nothing constructs a rule value and nothing
-- consumes one. 'Rule' stays in this module for the other half of that argument
-- — a body is @[Instr]@, so \"Thena.Rules\" would need this module anyway.
-- | A binder's identity as a rule holds it (MS12 phase 353): the word it
-- displays, and the token it stands for when there is one.
--
-- **A type of its own rather than a pair**, for the reason
-- 'Thena.Instral.Type.TMethodShape' is one: the two fields are not alike —
-- the word is display and decides nothing, the token is the identity — and a
-- pair would have every reader spell that out again. It is also what
-- 'Thena.Instral.Type.TIdent' names, so the value and the type have one shape
-- between them.
data Identifier = Identifier
  { identWord  :: Ident
    -- ^ what it prints as. Decides nothing — see 'Thena.Core.Term.Ident'.
  , identToken :: Maybe Var
    -- ^ **the binder it is, when a binder has been opened at one.** 'Nothing'
    -- is a word and nothing more, and @intro@ reads that as /mint a token/.
  }
  deriving (Eq, Show)

data Value
  = VText    String    -- ^ what @Ask@ returns and @Say@ consumes
  | VName    GlobalName
    -- ^ **a name — a namespace path and a base word** (MS10), and it is the
    -- introduction form 'Thena.Instral.Type.TName' did not have.
    --
    -- **A name was a 'VText' until here, and that is why a qualified name
    -- written in a surface term could not resolve.** @surface-name@ flattened
    -- @String.append@ to the nine characters of its dotted form and
    -- @resolve-name@ built a root name out of whatever string arrived, so the
    -- environment was asked for a name at the root whose /word/ was
    -- @\"String.append\"@ — the one shape §3.6 forbids. The type said the two
    -- were different from MS5 phase 66b; the values did not, so nothing could
    -- carry a path through a rule.
    --
    -- **One name type, shared with the kernel's**
    -- ('Thena.Core.Term.GlobalName'), rather than a second of @instral@'s own:
    -- a name is a path and a word wherever it is, and a binder's name is one
    -- with no path — which is what 'Thena.Core.Term.rootName' makes. A
    -- position that can only take a binder's identifier refuses a path instead
    -- of dropping it; see 'Thena.Engine.operandWord'.
    --
    -- **A string literal is still accepted where a name is wanted** — his
    -- ruling of 2026-09-12 — and it reads as a name at the root. Inference
    -- refuses a /variable/ of 'Thena.Instral.Type.TString' there, so nothing
    -- but a literal reaches that reading.
  | VIdent   Identifier
    -- ^ **a binder's identity: the word it displays, and the token it stands
    -- for when there is one** (MS12 phase 353) —
    -- 'Thena.Instral.Type.TIdent' carries why it is a type of its own and his
    -- ruling of 2026-11-25 that put it there.
    --
    -- **'Nothing' is a word and nothing more**, which is what a written
    -- @\"A\"@ literal and @name-ident n@ both give, and what @intro@ reads as
    -- /mint a token for this word/. **'Just' is a token already minted**, and
    -- @intro@ adopts it: the rule is holding a term that points at that token
    -- — the inside of a binder a pattern opened — and minting a second would
    -- leave the context entry and the term disagreeing while both printed the
    -- same word.
    --
    -- **This is the first 'Value' to carry a 'Var'**, and the only one. A
    -- variable has reached a rule body as @Free x@ inside a 'VTerm' since MS4;
    -- what is new is naming one on its own, so that something other than a
    -- term can say /this binder/.
  | VTerm    Core      -- ^ a core term; a variable is @Free x@
  | VSurface SurfaceZipper
    -- ^ **a focused surface term — elaboration's input** (MS4 phase 41,
    -- focused at phase 46).
    --
    -- **It carries a zipper and not a bare tree**, which is his shape D
    -- (@discussion\/surface-and-elaboration.md@ §1): the subterm plus the path
    -- it sits at. A value in @env@ is already rewound by a 'Thena.Engine.Choice'
    -- frame, so a zipper that is a value backtracks for free and no op has to
    -- ask which cursor it is moving — the Ξ precedent. See
    -- "Thena.Surface.Zipper".
    --
    -- It held a 'Thena.Syntax.Concrete.Raw' from phase 17b until here, which
    -- was a badly named constructor this project kept having to correct:
    -- @Raw@ is a concrete syntax for the /development/ language, and turning
    -- one into a term is resolution, not elaboration. Now it holds what its
    -- name says.
    --
  | VRaw     Raw
    -- ^ **a parsed but unresolved core term** — what @core\`…\`@ evaluates to
    -- (MS5 phase 61b).
    --
    -- This constructor was deliberately absent until 61b, on the grounds that
    -- /nothing wants development syntax as a value: the REPL resolves a core
    -- argument before the call (phase 38's corners), and elaboration takes a
    -- surface term./ **A tagged region is what changed that premise** — a rule
    -- body can now write a core term, and the REPL's trick is unavailable to it.
    --
    -- **It stays unresolved because it cannot be resolved when it is written.**
    -- Turning 'Raw' into 'Thena.Core.Term.Core' needs the globals and the
    -- context at the focus, and a rule base is read /before the prelude/ — so
    -- @core\`Nat\`@ at load time cannot even find @Nat@. @resolve-core@ is the
    -- instruction that does it, where there is a development to do it against,
    -- and making that a visible step is the point: the same written term in two
    -- places resolves to two different things.
  | VPair    Value Value
    -- **The primitives** (MS5 phase 64). They are built before anything calls
    -- them, which is this milestone's doctrine and not the usual rule: *"the
    -- goal is correctness and completeness now"*, because a representation that
    -- turns out to be missing a case three milestones from here is what the
    -- milestone exists to prevent.
    --
    -- 'VText' is the string and keeps its name: it predates the set, every op
    -- that says or asks anything uses it, and renaming it would be churn in
    -- every module for a letter.
  | VInt     Int
    -- ^ a whole number — @arg 2@'s @2@ read as a value rather than as a field
    -- position. **The one with no customer at all today**, and his worked
    -- example of what the doctrine is for.
  | VChar    Char
    -- ^ one character, written @'c'@. The quote is free at the start of a token
    -- — it is an @\$idchar@ but not an @\$idstart@, so no identifier has ever
    -- begun with one — which is what makes the literal purely additive, exactly
    -- as @\"…\"@ was at phase 22b.
  | VBool    Bool
    -- ^ **written @true@ and @false@, and they are reserved in @instral@ only**
    -- — his ruling, 2026-09-12. Not lexer keywords: one lexer serves every
    -- language, and @examples\/DeterminacyTactics.thena.script@ declares
    -- @data Term … { true : Term ; false : Term ; … }@, so reserving them in
    -- the lexer would take two constructor names away from every object
    -- language. They are read where an operand is read, before a local is
    -- looked up, which is what @cross type@ and @ask \"?\" name@ already do.
  | VPattern SurfacePattern
    -- ^ **a pattern an arm of a surface split was written with** (MS9 phase
    -- 183). 'Thena.Instral.Type.TPattern' carries why it is not a 'VSurface'.
  | VMethodShape MethodShape
    -- ^ **what the motive added to every method of one elimination** (MS9 phase
    -- 196) — 'Thena.Instral.Type.TMethodShape' carries why it is a type of its
    -- own, and the short of it is that no rule reads one: it goes from
    -- @prim-eliminate@ to @specialise@ and nothing in between has any business
    -- in it.
  | VBinder Binder
    -- ^ **one binder of a specialised method** (MS9 phase 192) — which of the
    -- three groups it is in, and the name it is bound under.
    --
    -- 'Thena.Instral.Type.TBinder' carries why it is a type of its own, and
    -- "Thena.Tactics.Specialise" is the only thing that makes one: a method's
    -- binders are what the five transitions rewrote, and nothing else can say
    -- which of them survived.
  | VList    [Value]
    -- ^ @[a, b, c]@ (MS5 phase 65) — **homogeneous by intention and not by
    -- construction**: nothing checks that the elements agree until phase 66's
    -- type system, exactly as nothing checks that an op was given a term.
  | VOption  (Maybe Value)
  | VLevel Level
    -- ^ **a universe level** (MS5 phase 89).
    --
    -- **Levels were the one nonterminal of the core grammar with nothing in
    -- @instral@ to be.** Phase 88 gave every /name/ position a splice; a level
    -- position had none, because @Value@ had no case for one and
    -- @fresh-universe@ answered with a whole @Universe@ term rather than the
    -- level inside it.
  | VClosure [Pattern] [Instr] Env
    -- ^ **a lambda and the environment it was made in** (MS5 phase 68b).
    --
    -- **It is an anonymous rule**, which is §1.1 read the other way: a function
    -- is a rule with one clause and no head, and a lambda is that function
    -- without a name. The body is @[Instr]@ ending in a @return@ — the same
    -- shape 'Thena.Rules.resolveFunction' builds — so applying one reuses the
    -- frame a @Call@ already pushes.
    --
    -- **@Eq@ and @Show@ are why 'Env' is here and not a function**: a closure is
    -- data, so a 'Thena.Engine.Choice' frame restores it like any other value
    -- and nothing about backtracking has to know it exists.
    -- ^ @some x@ and @none@ (MS5 phase 65). **Words rather than notation**,
    -- where the list and the pair got literals: there is no obvious bracket for
    -- /absent/, and a word that says @none@ says it better than any symbol
    -- would.
  deriving (Eq, Show)

data Operand
  = Ref Name  -- ^ read a name bound earlier in this body
  | Lit Value -- ^ a value the compiler or rule author wrote down
  | ListOf [Operand]
    -- ^ @[a, b, c]@ (MS5 phase 65).
    --
    -- **Not a 'Lit', and it could not be one**: an element may be a 'Ref', so
    -- what the list /is/ depends on the environment and is only known when the
    -- operand is read. That is what makes an operand a small expression rather
    -- than a name or a constant — §6.0.1 of
    -- @discussion\/the-five-languages.md@ saw it coming, and phase 63's nested
    -- call was the first half of it.
    --
    -- It stays **pure**: building a list reads the environment and does nothing
    -- else, where a nested call runs a rule and is therefore lifted into a
    -- statement of its own.
  | PairOf Operand Operand
    -- ^ @(a, b)@ (MS5 phase 65), and the same two remarks apply.
  | ObjectRegion String (Maybe String) [RegionBit]
    -- ^ @LC\`( ${f} ${a} )\`@ — **a region of a declared object language with
    -- splices to fill** (MS6 phase 104c, rebuilt at MS13 phase 364): the
    -- language, the production to start at if one was written, and the region's
    -- text split at its splices.
    --
    -- **IT BUILDS A SURFACE TERM AND NOT A 'Thena.Core.Term.Core' — HIS RULING
    -- OF 2026-12-01.** A tagged term literal is a surface feature, so what it
    -- denotes in a term position is the same unparsed
    -- 'Thena.Surface.Concrete.SurfaceObject' that surface text denotes, and
    -- building one goes through elaboration like any other surface term. The
    -- region is parsed when the base is read, but only as a check: the reading
    -- that counts is made at elaboration, with the session's grammars.
    --
    -- **Not a 'Lit', for 'ListOf'\'s reason**: what stands at a splice depends
    -- on the environment, so it is only known when the operand is read. A region
    -- with no splices does not reach here — it is a 'Lit' from resolution on.
  deriving (Eq, Show)

-- | One piece of an object region written in an operand position: literal text,
-- or a splice to read (MS13 phase 364).
--
-- **It is 'Thena.Surface.Concrete.ObjectPiece' one level down**, and the
-- difference is the whole of what a rule body adds: a splice there is a written
-- term, and here it is an operand this module reads to a
-- 'Thena.Surface.Concrete.Surface'.
data RegionBit
  = RegionText String
  | RegionSplice Operand
  deriving (Eq, Show)

-- | What an operand denotes, or the name that had nothing bound to it.
--
-- **One definition, read by two callers** — "Thena.Engine" running a body, and
-- "Thena.Rules" answering a head that asks about an argument (MS4 phase 47).
-- It lives here because 'Env', 'Operand' and 'Value' all do, and because the
-- alternative was three lines written twice, which is exactly the confusion his
-- 2026-08-29 ruling is against.
--
-- It returns the unbound name rather than an error, so that each caller says
-- what an unbound name means to it: to a body it is
-- 'Thena.Errors.UnboundInBody' and fatal, and to a head it is a question about
-- an argument nobody supplied.
operandIn :: Env -> Operand -> Either Name Value
operandIn e o = case o of
  Lit v -> Right v
  Ref n -> maybe (Left n) Right (lookup n e)
  -- **A list and a pair are built here, not looked up** (MS5 phase 65). Their
  -- elements are operands, so an unbound name inside one is reported as itself
  -- and the whole operand fails — which is what makes the rule /every @Ref@ in
  -- a body must be bound/ still true of an element.
  ListOf os -> VList <$> traverse (operandIn e) os
  PairOf a b -> VPair <$> operandIn e a <*> operandIn e b
  -- **Put together here, and it needs no grammar** (MS6 phase 104c, rebuilt at
  -- MS13 phase 364): the pieces are text and operands, and what comes out is the
  -- unparsed region that surface text produces. The grammar is asked for at
  -- elaboration, which is where the same node written in a module asks for it.
  --
  -- **EVERY SPLICE IS A SURFACE TERM, at a token class as much as at a term
  -- slot**, because that is what a splice is in surface text —
  -- 'Thena.Language.Build.buildSurface' takes the supplied term at whichever
  -- slot it stands. A value of another kind there is a run-time failure like any
  -- other operand of the wrong type.
  ObjectRegion lang prod bits ->
    VSurface . Zipper.rootedAt . SurfaceObject lang prod <$> traverse bit bits
  where
    bit b = case b of
      RegionText t    -> Right (ObjectText t)
      RegionSplice o' -> operandIn e o' >>= \v -> case v of
        VSurface z -> Right (ObjectSplice (Zipper.focus z))
        _          -> Left (spliceName o')
    spliceName o' = case o' of
      Ref n -> n
      _     -> "a splice"

-- | @x = op …@ or @op …@. Binding an op that produces nothing is caught by the
-- load-time validation pass that rules will need anyway (§2.4, §7.2, phase 15);
-- that is what keeps 'Op' free of a @Maybe@.
data Instr
  = Bind Pattern (Maybe Ty) Op
    -- ^ **The left of an @=@ is a PATTERN since MS5 phase 84**, which is stage
    -- d of @discussion\/pattern-matching.md@: @(x, y) = some-rule@ takes the
    -- answer apart where it lands. A plain name is the pattern that binds it, so
    -- nothing that was written stops meaning what it meant.
    --
    -- **A refutable one that does not match is a FAILURE** — his ruling. In a
    -- rule that backtracks, which is what he wanted: /"you write for the happy
    -- path and let it fail"/. No irrefutable\/refutable distinction is invented.
    -- ^ **the type is the author's annotation, and it is only ever read by
    -- inference** (MS5 phase 77, his ruling). It sits on the binding because
    -- that is what it is about — a @Do@ binds nothing and correctly cannot
    -- carry one — and 'Thena.Engine' never looks at it.
  | Do   Op
  deriving (Eq, Show)

-- | Phase 4's five, phase 5's six moves, and phase 6's @define-data@.
--
-- @Assume@ is not in §7.2's sketch of this type. It is added here per §12
-- invariant 5, because phase 4's deliverable needs it and the thesis's @intro@
-- (table 2.7) cannot stand in: @intro@ turns a hole whose type is a Π into a λ,
-- and phase 4 has neither @attack@ nor a guess to work under.
--
-- **The moves are ops, not driver commands.** The cursor /is/
-- 'Thena.Engine.Development' (§7.2), so moving the focus changes exactly what
-- backtracks — §12 invariant 3's hazard, and the reason §2.4 spells them as
-- bare words. 'Down' takes its 'Part' as a field rather than an 'Operand' for
-- the same reason 'Ask' takes an 'AnswerKind' that way: it is chosen when the
-- instruction is written, not computed while it runs.
data Op
  = Assume Operand Operand    -- ^ name, type — extend the development with @λ x : S@
  | Quantify Operand Operand
    -- ^ name, type — extend the development with @∀ x : S@ (MS4 phase 41f).
    --
    -- **@assume@'s twin, and the only op that can start a Π.** The two build
    -- the same binding and differ in what the chain below them turns out to
    -- be: 'Thena.Development.Partial.extract' folds an assumption into a λ and
    -- this into a Π. Elaborating @∀ (x : A) -> B@ needs @x@ in Γ while @B@ is
    -- elaborated, and writing a component is the only way anything gets into
    -- Γ — so without this the surface language's @∀@ has no image in the
    -- development at all.
    --
    -- Its word is **@quantify@** and not @forall@, because @forall@ is a
    -- keyword (§2.6) and an op word is an @ident@ (§8).
  | Claim  Operand Operand    -- ^ name, type — extend it with a hole @? x : S@
  | Ask    Operand AnswerKind -- ^ prompt text, and what the frontend should offer
  | Say    Operand            -- ^ message text
  | Concat Operand Operand    -- ^ building prompt and message text
  | Lambda [Pattern] [Instr]
    -- ^ **make a closure** (MS5 phase 68b) — what @\\ x -> e@ runs.
    --
    -- **It carries the body as a field and not as an operand**, for 'Block'\'s
    -- reason: the body is written down and never computed. What it does that
    -- 'Block' does not is **capture the environment it is made in**, which is
    -- why a lambda cannot be a 'Lit' — a closure is not a value the parser can
    -- write, only one the machine can build.
    --
    -- The body already ends in a @return@: 'Thena.Rules' compiles a lambda the
    -- way it compiles a function, because they are the same thing named and
    -- unnamed.
  | Value Operand
    -- ^ **the operand itself, as a value** (MS5 phase 68a) — what @x = [1, 2]@
    -- binds.
    --
    -- **It has a word and no written form**, like 'Block' and 'DefineData': the
    -- case split over 'Op' is total, so it must be spelled, but nobody writes
    -- it. That is what makes it different from the op he declined in
    -- @ms5\/CLOSEOUT.md@ 3 — *\"two spellings for one idea\"* was about a
    -- @value@ a rule author would type, and there is none.
    --
    -- **§7.2's two instruction shapes are untouched.** @Instr@ is still
    -- @Bind Name Op | Do Op@; what changed is that the /written/ right of an
    -- @=@ may be a value, and this is the node it resolves to.
  | NameText Operand
    -- ^ **a 'Name' read as a 'String'** (MS5 phase 66b) — @name-text n@.
    --
    -- **At run time it is the identity**, and that is the whole of it: both are
    -- a 'VText'. It exists so the /type system/ can see a conversion that was
    -- previously invisible, and so it is written down where it happens.
    --
    -- **Why it is needed at all.** 'Name' is a type distinct from 'String' —
    -- his ruling, 2026-09-12, because more types is more disambiguating power
    -- and it catches @say h@ at a hole's name and @goto m@ at a message. The
    -- shipped base immediately breaks against that: @n = ask "…" name@ gives a
    -- 'Name' and @concat "claimed " n@ wants a 'String'. His literal rule — a
    -- string literal is accepted at either — does not cover it, because @n@ is
    -- a variable. **HIS RULING: an explicit coercion op**, rather than making
    -- 'Name' a subtype of 'String', which would be subtyping in a language that
    -- is otherwise plain Hindley-Milner and would quietly let @say h@ through
    -- after all.
    --
    -- **One direction only.** There is no @text-name@: a 'String' becoming a
    -- 'Name' is the direction that needs checking, not forgetting, and nothing
    -- has asked for it.
  | NameIdent Operand
    -- ^ **a 'Name' read as an identifier with no token** (MS12 phase 353) —
    -- @name-ident n@.
    --
    -- **'NameText'\'s argument, one type along, and his ruling of 2026-09-12 is
    -- the one being applied.** 'Thena.Instral.Type.TIdent' is a word plus an
    -- optional token, so a 'Name' is exactly an identifier that has no token —
    -- the conversion forgets nothing and adds nothing. It is written down for
    -- the reason an explicit coercion op was chosen over subtyping there: a
    -- 'TName' accepted silently at a 'TIdent' position would be the first
    -- subtyping in a language that is otherwise plain Hindley-Milner, and the
    -- place it would be wrong is exactly the place that matters — a rule that
    -- /has/ a token and drops it mints a second one.
    --
    -- **A written @\"…\"@ literal needs no op**, because his ruling of
    -- 2026-11-25 widened the literal set instead; this is for a /variable/,
    -- which is what @fresh-name@, @lambda-name@, @binder-name@ and
    -- @pattern-head@ all answer with.
    --
    -- **One direction only, for 'NameText'\'s reason.** Going the other way
    -- throws a token away, and a rule that means to do that can say so by
    -- writing the word.

  | IdentTerm Operand
    -- ^ **the variable an identifier /is/, as a term** (MS12) — @ident-term x@.
    --
    -- **It reads the token and nothing else**, so it is the one way a rule gets
    -- from a binder it has in hand to the term that mentions it. A core
    -- pattern's binder position binds a 'Thena.Instral.Type.TIdent' (phase 355,
    -- his ruling of 2026-11-26), which is what lets @call intro x@ need no
    -- annotation; every op that /takes a term/ then had nothing to be handed.
    -- A rule could match @core\`∀ (${x} : ${T}) -> ${E}\`@, introduce the
    -- binder with @intro x@ and still not name the parameter it had just
    -- bound — which is the half of @~9j34x@ the pattern alone did not close.
    --
    -- **Not the other direction of @name-ident@, which stays one-way.** That
    -- would be @Ident -> Name@ and would throw the token away; this one spends
    -- it, and is the only reader of 'Identifier'\'s token outside the three
    -- builders and the two introducers.
    --
    -- **Exact, where resolving the word is not.** @resolve-name@ finds an entry
    -- through 'localNamed', which can only see a word a user could have
    -- written, so a generalised copy a split made is unreachable by it —
    -- 'InScopeAt' records the same reason for handing variables over. The token
    -- /is/ the identity (§'Identifier'), so there is nothing to look up.
    --
    -- **A word carrying no token fails.** It names no variable, so there is no
    -- term to answer with — and minting one, which is what @intro@ does with
    -- the same absence, would answer with a variable nothing had bound.

  | Along                     -- ^ past the head of the focus (§4.3)
  | Into                      -- ^ into a guess's body
  | CrossType                 -- ^ into the focused component's type
  | CrossValue                -- ^ into a definition's value
  | Down Part                 -- ^ into a named field of a core term (§4.7)
  | Goto Operand
    -- ^ focus the hole or guess this **variable** binds, wherever it is on the
    -- spine (phase 24b, the user's request).
    --
    -- **The one move that is not a step.** The others go one link from where
    -- you are; this one goes to a component you are holding the variable of.
    -- After a refinement the holes still owed are /above/ the focus and @back@
    -- only pops the path you came down — countable when @unify-refine@ claims
    -- two, not when @apply@ claims several.
    --
    -- It takes the variable and not a name: an 'Thena.Core.Term.Ident' is a
    -- display hint and two components may carry the same one, so this is the
    -- **exact** move. Going by a name is 'GotoNamed', a different op.
  | GotoNamed Operand
    -- ^ focus the hole or guess of this **name**, searched from the root of the
    -- development (MS5 phase 66b).
    --
    -- **It was the other half of 'Goto' until here, and it had no signature.**
    -- One op read either a 'VText' or a @VTerm (Free x)@, and
    -- @rules\/standard.thena.rules@ used both readings in one body —
    -- @goto h@ where @h = here@ is a variable, @goto n@ where
    -- @n = fresh-name "a"@ is a name. No type could be written for that, which
    -- is what the signature table (this phase) turned up. **HIS RULING,
    -- 2026-09-12: split the word.**
    --
    -- **They are two operations and not one word used loosely.**
    -- 'Thena.Development.Cursor.goto' is exact; 'Thena.Development.Cursor.gotoNamed'
    -- /searches the whole development from the root/ and answers with the first
    -- component it finds. Phase 54 was a live regression caused by exactly that
    -- difference — @fresh-name@ ranged over the top-level chain while
    -- @gotoNamed@ descended into a guess's body, so a body could mint a name
    -- that already existed and land on the wrong component. Separate words put
    -- the search in view at the call site.
    --
    -- **This is the REPL's spelling now**: a person types @goto-named "h"@,
    -- where they typed @goto "h"@ before, because a written name is a 'Name'
    -- and 'Goto' takes a 'Core'.
  | GotoRoot
    -- ^ **to the root of the development** (MS7 phase 121) — the third @goto@,
    -- and the degenerate member of the family: 'Goto' and 'GotoNamed' both
    -- search /from the root/, and this one stops there.
    --
    -- **It is the anchor an address presumes.** A
    -- 'Thena.View.Address.Address' is the moves that reach a position from
    -- the root, so a client's click is @goto-root@ and then those moves —
    -- which is what makes a click a program the user could have typed, rather
    -- than a private route into the cursor. Until this phase the anchor was
    -- only a sentence in 'Thena.View.Address.focusing'\'s comment telling
    -- its caller to arrange it, and the server did not
    -- (@reports\/2026-09-27-the-address-anchor.md@).
    --
    -- **The one movement op that cannot fail.** @back@ refuses with
    -- 'Thena.Errors.AtRoot' where there is nothing above; this one is already
    -- where it is going. So the empty address is @goto-root@ rather than an
    -- empty program, and clicking the root moves the cursor instead of
    -- silently doing nothing.
  | NextGoal
    -- ^ **to the goal to work on next** (MS12, @~g3qnw@) — the fourth @goto@,
    -- and the one that needs no operand because the development already says
    -- where to go.
    --
    -- __The machine keeps no list of open goals.__ His ruling of 2026-11-23,
    -- written up in @.jalivert\/discussion\/focusing-the-next-goal.md@: the
    -- development already says what is unfinished and in what order, so a
    -- queue beside it would be a second copy of the truth to keep in step.
    -- Coq and Lean keep one because their hole stores are unordered maps;
    -- Isabelle keeps none, because its subgoals /are/ its proof state's
    -- premises. An ordered chain is Isabelle's case.
    --
    -- __It is the wall this clears.__ A bare @step@ could close a goal and
    -- then had nothing to do, because the new hole was elsewhere and the names
    -- that reach it are minted by the machine — so no rule base could contain
    -- them and every proof needed a @goto@ typed by hand between the tactics.
    -- A nullary move needs no name, so a rule can walk the goals.
    --
    -- 'Thena.Development.Cursor.nextGoal' is the definition and says what
    -- /next/ means: the first unfinished goal in the innermost piece of work
    -- that still has one. It refuses with 'Thena.Errors.NoGoalLeft' when the
    -- development is finished, which is what makes a strategy able to stop.
    --
    -- __A rule still cannot defer a goal.__ There is no @unfocus@, so nothing
    -- reorders the search; setting a goal aside by hand is @goto@. The sidecar
    -- queue that would allow it is unrefuted and not foreclosed — @~4xqh5@.
  | Back                      -- ^ undo the last move
  | Reduce                    -- ^ commit a whnf at the core focus (§4.7, phase 7)
  | Unify Operand Operand     -- ^ two terms — solve holes, or park the equation (§6, phase 9)
  | UnifyInto Operand Operand
    -- ^ two terms — **solve so the first becomes usable where the second is
    -- wanted** (MS4 phase 41g). @unify@'s directed sibling, standing to it as
    -- 'Thena.Core.Convert.subsumes' stands to @convert@.
    --
    -- **Elaboration's @FILL@ is its caller**, and the reason it must exist is
    -- that unification there is a /solver/: @fill@ runs @prim-try@ right after,
    -- which is @check@, which subsumes — so the relation is enforced one
    -- instruction later with the right variance, and @unify@ was refusing where
    -- it merely had nothing to solve. Before it, @try-core core\`Nat\`@ at a claim
    -- of @Type₁@ succeeded and @elaborate Nat@ did not: the elaborator was
    -- strictly weaker than the core it elaborates into.
    --
    -- **@unify@ keeps no direction**, deliberately — the argument is stated
    -- once in "Thena.Core.Convert" and holds here: making the symmetric one
    -- directional would make every caller that wants an equality state a
    -- direction it does not have.
  | DefineData InductiveDefinition
    -- ^ hand a declaration out through the channel (§7.5)
    -- The life of a hole — thesis tables 2.7 and 2.8, phase 13. Each acts on
    -- the component at the focus, so none takes a name: §4.0 C1's rule that a
    -- command means one thing wherever it is applies to these too.
  | Attack                    -- ^ @?x : S@ ⟹ @?x ≐ (?x' : S . x') : S@
  | IntroPi (Maybe Operand)
    -- ^ table 2.8's @intro-∀@, Brady's @LAMBDA@ — **the goal is normalised**
    -- (MS4 phase 58). What a λ clause of @elaborate@ emits, and what @intro@'s
    -- @goal-type-is-pi@ clause runs.
  | IntroLet (Maybe Operand)
    -- ^ table 2.8's @intro-let@, Brady's @LET@ — the type is read **as
    -- written**, so the author's binding is kept rather than substituted away.
  | Rename Operand
    -- ^ **the word the component at the focus is bound under** — @rename@ (MS12
    -- phase 330), his ruling of 2026-11-20, /THERE IS ONE NAME/, part four.
    --
    -- **It is the repair that replaced the printer's rename.** A word written
    -- twice kills the outer binder, which then prints marked; walking up to it
    -- and renaming gives it a free word in the term, so every position that
    -- mentions it prints that word and print-parse is restored.
    --
    -- **A hole-life op in shape** — it acts on the component at the focus and
    -- answers with nothing — and it is the one of them that takes a name,
    -- because the word is the whole of what it does.
    -- What @intro@'s @goal-type-is-let@ clause runs.
    --
    -- **There is deliberately no op that is both.** @prim-intro@ was, deciding
    -- by reading the goal, so a clause could not say which rule it meant and
    -- the Π clause silently ran the other one (MS4 phase 58).
    -- ^ move a hole through a Π or a @let@ in its type, **optionally naming
    -- the binder it opens** (MS4 phase 41b).
    --
    -- Without a name the binder keeps the one written in the /type/, which is
    -- what it has always done and what a user typing @intro@ wants. With one,
    -- the name is the caller's — Brady's @LAMBDA Γ n@, and elaboration needs it:
    -- @\ y -> y@ against a goal @∀ (x : A) -> A@ must bind **y**, or the body's
    -- @y@ resolves to nothing.
    --
    -- **An optional argument, not an optional mode.** @Dispatch (Maybe Operand)@
    -- was deleted one phase ago for being the latter — two mechanisms behind
    -- one constructor. This is one operation with a default.
  | Try     Operand           -- ^ attach a guess to the hole at the focus
  | Regret                    -- ^ discard it again
  | Solve                     -- ^ commit a guess whose body is pure
  | Abandon                   -- ^ drop a hole nothing refers to
  | Dispatch
    -- ^ **dispatch the rule engine at the focus** (§7.3, §8) — every rule whose
    -- head passes, in definition order, with a choice point if there is more
    -- than one.
    --
    -- **It carries nothing** (MS4 phase 41). It was @Dispatch (Maybe Operand)@,
    -- the operand being the surface term to elaborate, and the base was
    -- /partitioned/ on whether a rule's head asked about one. Both are gone,
    -- and the reason is that **elaboration was never a dispatch**: it is a rule
    -- of many clauses called by name, which is @Call@. The user, 2026-09-01:
    -- /"There is no `elaborate` command — there will be an elaborate rule!"/
    --
    -- So this op's only customers are search — a bare @step@ at the REPL,
    -- which is now the rule @step@ over this, and the body of a strategy rule
    -- like @auto@ when one is written.
    --
    -- Its written word is **@prim-step@**: the good word belongs to the rule
    -- (phase 23b's convention).
  | Yield Operand
    -- ^ hand control to the REPL and stay where you are (MS4 phase 45b).
    --
    -- **It is 'Ask''s mechanism without 'Ask''s question.** The instruction is
    -- not consumed — @pc@ is unchanged, exactly as it is for 'Ask' — so the
    -- machine keeps arriving back here and the user keeps getting the prompt.
    -- His words: /"that instruction simply enters the REPL again and again and
    -- again."/ Nothing duplicates itself onto the tape and no program modifies
    -- itself; @yield@ the driver word is what finally advances past it, the way
    -- 'Thena.Engine.resumeAt' advances past an 'Ask'.
    --
    -- **The operand is why it stopped**, and one op with a message covers both
    -- callers: a rule body saying what it wants looked at, and elaboration's
    -- named-placeholder clause saying which @?foo@ you are standing in. Two ops
    -- differing only by carrying a string would be the special case §12's first
    -- principle is about.
  | Block [Instr]
    -- ^ play a written block of instructions (MS4 phase 45).
    --
    -- **It carries the block as a field, not as an 'Operand'**, because the
    -- block is /written down and never computed/ — the same reason
    -- 'DefineData' carries its declaration and 'Down' its 'Part'. There is a
    -- precedent for the shape and it is the settled way to carry a written
    -- thing into an op.
    --
    -- **It is 'Call' with the body supplied instead of looked up.** Same frame,
    -- same return, same backtracking below it; what it does not do is choose,
    -- because there is nothing to choose between — a block is one body, so
    -- there is no candidate list and no choice point. That is the whole of the
    -- difference.
  | Some Operand
    -- ^ @some x@ — an 'VOption' that is there (MS5 phase 65).
  | None
    -- ^ @none@ — one that is not.
  | CaseSurvivedOp Operand
    -- ^ **refuse, naming the equations that keep this case alive** (MS9 phase
    -- 230). It takes the subgoal handle the specialiser answered with, reads
    -- its type where it stands and refuses with 'Thena.Errors.CaseSurvived'.
    --
    -- __It is the only op that cannot succeed, and that is what it is for.__ A
    -- rule refuses by having no clause, and that refusal carries a rule's name
    -- and nothing else — so a refusal that has to name a /term/ cannot be a
    -- rule's. The coverage rules call this where they used to simply have no
    -- clause.
    --
    -- __Its head says only what it is about__: here is a case that survived,
    -- say so. Whether there was an arm to take the equation is the caller's
    -- question and is not asked here.
  | Prepend Operand Operand
    -- ^ @prepend x xs@ — a list with one more element at the front (MS9 phase
    -- 195).
    --
    -- __A RULE COULD TAKE A LIST APART AND COULD NOT BUILD ONE.__ @[x, ...xs]@
    -- is a /pattern/ and has been since MS5 phase 65; the operand form
    -- 'ListOf' is a fixed run of elements, so a rule that walks a list and
    -- accumulates had nothing to accumulate /into/ and every list a rule held
    -- came from an op. That is what @~tzwjk@ ran into — a walk over a split's
    -- binder report has to carry one term per binder it has introduced — and
    -- the gap is the rule language's, not that item's.
    --
    -- __The one operation, and not a library.__ Cons is what the pattern form
    -- already matches, so this is the operand side of a shape the language
    -- has; @reverse-onto@ and @apply-all@ in @rules\/standard.thena.rules@ are
    -- written with it as ordinary rules, which is where list code belongs. The
    -- sugar @[x, ...xs]@ in operand position is deliberately __not__ added: it
    -- is a second spelling for this, and nothing yet asks for it.
  | Return Operand
    -- ^ **what this rule hands back to whoever called it** (MS5 phase 63) —
    -- @return ‹operand›@.
    --
    -- **The rule's value is said, not inferred.** The alternative was /the value
    -- of the last instruction/, which the user declined: most bodies end in an
    -- op that produces nothing — @prim-solve@, @prim-try@, @say@ — so a rule
    -- that wanted to return would have had to be written to end on the
    -- producing op, which makes the return value a constraint on how the body is
    -- ordered and leaves it invisible at the call site. This is the same
    -- argument phase 61b made for @resolve-core@ being an instruction: when it
    -- happens belongs on the page.
    --
    -- **It ends the body.** Everything after it in @pc@ is dropped as far as the
    -- call it is returning from, exactly as a @return@ in any other imperative
    -- language. A body with no @return@ hands nothing back, and a caller that
    -- asked for a value gets 'Thena.Errors.NothingReturned' rather than an
    -- unbound name later.
    --
    -- **It produces nothing itself** — @x = return y@ binds in a body that is
    -- already over — and at the top level, where there is no call to return
    -- from, it is 'Thena.Errors.NothingToReturnFrom'.
  | Call Name [Operand]
    -- ^ **A 'Name' and not a 'Thena.Core.Term.GlobalName' — MS5 phase 83, his
    -- ruling.** What this holds is /a word naming a callable/, and the engine's
    -- first act was to unwrap the constructor and look that word up in the
    -- LOCAL environment: a local closure is called through this node, so the
    -- old type said global about something that is usually not one. The
    -- standing rule is that a confusion costs nothing to remove when the
    -- literal alternative is the correct one.
    --
    -- **'Thena.Instral.Ops.Rule'\'s @ruleName@ is the same confusion one level over**
    -- and is deliberately left alone here — @ms5\/CLOSEOUT.md@ 38.
    -- ^ **call a rule by name — the same search as 'Dispatch', with a narrower
    -- candidate list** (§8, phase 23, and the user's own framing):
    --
    -- > @Dispatch@ means \"search any rule that fits and wants to try solving the
    -- > goal\" and @Call@ means \"see if any rules named like this can succeed\".
    -- > Calling is not that different from searching. Calling is essentially
    -- > what Prolog does.
    --
    -- So it takes a 'GlobalName' and not an 'Operand'. Candidates are the rules
    -- of that name **whose arity matches the number of arguments given** and
    -- **whose head passes** — 'Thena.Rules.clauses' — tried in search order,
    -- with a @Choice@ frame and backtracking, exactly as a dispatch is.
    --
    -- Three things this reverses, all decided by the user 2026-08-25:
    --
    --   * it **does** test the callee's head. Phase 15's note that a direct
    --     call has already chosen was written when there was one callee.
    --   * clauses of one name **need not share arity**. Arity is a filter, not
    --     an error, so the load-time check @MS2.md@ proposed was dropped rather
    --     than added.
    --   * the callee is looked up **when the call runs**, not when the rule is
    --     read, so a rule may call itself or a rule written below it. **That a
    --     call may name nothing loaded is NOT a consequence**: since MS5 phase
    --     92 inference refuses it when the bases load.
    --
    -- **A call carries no hint**, so a rule whose head asks about one is never
    -- a call candidate; it is reached by @step ‹hint›@. Hints are on MS2's
    -- closeout list.
  | FreshName Operand
    -- ^ a name nothing has taken, from a hint (phase 24c, the user's
    -- correction).
    --
    -- **Inventing a name is the rule's job, not @claim@'s.** Until this op,
    -- @claim@, @assume@ and @define@ silently renamed a taken identifier — a
    -- repair rather than a check, and it hid from the body what it had actually
    -- got. His words: *"They shouldn't be deciding whether the name given to
    -- them is unique or not, that's breaking the separation of responsibility
    -- and abstraction."* Now a body asks for a name, holds it, and passes it
    -- on.
    --
    -- It avoids the development's identifiers **and the global environment's
    -- names**, so a generated hole never shadows a datatype or a theorem.
  | Here
    -- ^ **the variable of the focused component** (MS4 phase 41c) — the
    -- companion to 'Goal', which gives the type it is claimed at.
    --
    -- **There was no way to ask "which component am I standing on?"**
    -- @claim@ and @define@ yield the variables of the holes /they/ make, and
    -- @goto@ takes a variable — but a rule that wanted to come back to the hole
    -- it was called at had to count its own moves and undo them. The λ case did
    -- exactly that (phase 41b), and every later case would have.
    --
    -- With this, @h = here@ then @goto h@ is exact where balancing @back@s was
    -- only careful. That retires @elaboration-in-rules.md@'s **gap 1** rather
    -- than working around it — and it does so with **one read op** instead of
    -- making every hole-creating op produce its hole, which was that document's
    -- own suggestion and touches every caller.
    --
    -- It yields the variable as a term, @Free x@, which is the shape @goto@
    -- already reads.
  | InScopeAt
    -- ^ **what is in scope at the focus, as terms** (MS12) — the second
    -- companion to 'Here', which gives the one variable the focus /is/ standing
    -- on, and to 'Goal', which gives the type it is claimed at.
    --
    -- **Nothing could list the context before this.** A rule could use a
    -- hypothesis only if its caller had named one: @try-core@ wants an explicit
    -- term, and a @use@-shaped rule still needs @resolve-core core\`v\`@ run
    -- for it first. So no search could discover its own candidates and every
    -- automated proof bottomed out at a name the author wrote down.
    --
    -- **It yields each entry as @Free x@**, which is 'Here'\'s shape and the one
    -- @goto@, @prim-try@ and @typeof@ already read — so there is nothing to
    -- resolve. That is not only shorter: a name is resolved through
    -- 'Thena.Engine.localNamed', which can only find an entry whose /word/ a
    -- user could have written, and a generalised copy a split made has no such
    -- word. Handing the variable over skips the question.
    --
    -- **Innermost first**, which is 'Thena.Core.Term.InScope'\'s @scopeWithin@
    -- order and the preference 'Thena.Engine.localNamed' already makes when two
    -- entries carry one word. A strategy that wants the other order has
    -- @reverse-onto@ in the standard base.
    --
    -- **Every entry, not the hypotheses alone.** A local definition is as
    -- usable a term as a hypothesis, and which of them a strategy is interested
    -- in is the strategy's business: the op reports what is there, and
    -- @typeof@ is how a rule asks about one.
  | FreshLevel
    -- ^ a **freshly minted level meta** (MS5 phase 89) — the level a bare
    -- @Type@ means, on its own.
    --
    -- **@fresh-universe@ was two operations wearing one name** and this is the
    -- first: mint a level, then wrap it. The second is 'UniverseAt', and
    -- @fresh-universe@ is a /rule/ over the two now, so its nine sites in the
    -- shipped base are unchanged.
  | LevelOf Operand
    -- ^ an **exact** level from a numeral (MS5 phase 89) — @level 0@.
    --
    -- **A numeral is not an algebra**, which is the line this phase draws: what
    -- it builds is closed and ground, exactly what @Type₀@ has always yielded
    -- when written. @LSuc@ and @LMax@ get no ops, because those are the algebra
    -- and "Thena.Core.Level"\'s solver stays their only author.
    --
    -- **It is what a written @Typeₙ@ could not give a rule**: writing one fixes
    -- the level when the /rule/ is written, where this takes one the rule
    -- computed.
  | UniverseAt Operand
    -- ^ the universe at a level (MS5 phase 89) — @universe-at l@.
  | OneLess Operand
    -- ^ **one less than a whole number** (MS12 phase 347) — @one-less n@, the
    -- whole of @instral@\'s arithmetic.
    --
    -- **It exists so that a counted tactic can be written as a rule.** @step
    -- ‹n›@ is two clauses — the literal @0@, and a positive count that makes
    -- one move and calls itself with this — so the counting down is in the base
    -- where the control flow belongs, and not in a loop in here.
    --
    -- **Total, and it does not guard.** @one-less 0@ is @-1@: a rule that must
    -- not go below nought says so with the @number-is-positive@ head test,
    -- which is where the @step@ clauses say it. An op that refused at nought
    -- would be a guard dressed as arithmetic, and the head is where this base
    -- states every other condition.
    --
    -- **Nothing else arithmetic is added with it.** A general @minus@, a
    -- comparison and a successor are all absent because nothing asks for them;
    -- @instral@ computes with the machine\'s data and not with numbers (§5.3).
  | ResolveName Operand
    -- ^ what a name denotes, with its level arguments inserted (MS4 phase 48).
    -- The other two of those nine operands.
    --
    -- **Γ first, then the globals**, which is what one namespace (§3.6)
    -- requires and the order "Thena.Syntax.Resolve" uses: a binder shadows a
    -- global of the same name. A definition's prenex level parameters each get
    -- a fresh meta, which is his /"obviously we have them implicitly
    -- inserted"/ (MS4 phase 44) arriving at an op.
    --
    -- **Not @Op.Resolve@ come back.** That took a 'Thena.Syntax.Concrete.Raw'
    -- and resolved it in Γ, and phase 41 deleted it with the rest of the hint
    -- machinery. This takes a /name/ and answers with level arguments already
    -- in place, which is the question elaboration actually asks.
  | SurfaceNameOf Operand
    -- ^ the name a surface term's focus is written with, as text (MS4 phase
    -- 49). Paired with 'SurfaceIsName', which is what makes it total in the
    -- clause that uses it.
    --
    -- **@Of@, because 'Thena.Surface.Concrete.SurfaceName' is a different thing
    -- with the same word** — that constructor /is/ a surface term, this op
    -- /reads one/, and every module resolving a rule imports both.
  | ArrowDomain Operand      -- ^ the @A@ of a surface @A -> B@ (MS4 phase 49b)
  | ArrowCodomain Operand    -- ^ … its @B@
  | AscriptionType Operand   -- ^ the @T@ of a surface @e : T@
  | AscriptionTerm Operand   -- ^ … its @e@
  | TrustedClaim Operand     -- ^ the @T@ of a surface @trusted T e@ (MS8 phase 150)
  | TrustedBody Operand      -- ^ … its @e@
  | SplitTarget Operand
    -- ^ the term a surface @induction t of …@ or @case t of …@ analyses (MS9
    -- phase 181)
  | SplitArmBody Operand
    -- ^ the __first__ arm's right-hand side, __or @none@ where the arm was
    -- written with no body at all__ (MS9 phase 189).
    --
    -- **The first and not the @k@th**, because 'SplitTail' peels an arm and the
    -- clause recurses — the shape @E\u27e6x \u20d7a\u27e7@ already uses for a spine.
    --
    -- **An option and not a refusal**, by the rule his 2026-10-19 ruling set for
    -- 'Eliminate' and 'Specialise': an arm with no body is a legal arm, so the
    -- answer is @none@ and the caller decides what that means. A focus that is
    -- not a split, or a split with no arms, is still a refusal — that is the
    -- shape the paired head test rules out.
  | SplitArmPattern Operand
    -- ^ the __first__ arm's pattern — @split-arm-pattern t@ (MS9 phase 183).
    --
    -- 'SplitArmBody'\'s twin: the two halves of an arm, and a clause walks the
    -- arms with 'SplitTail' as it does a spine.
  | PatternHead Operand
    -- ^ a pattern's head — @pattern-head p@.
    --
    -- **It is a 'Thena.Instral.Type.TName' and that is what makes the splitting
    -- tree possible**: it composes with @constructor-datatype@ and
    -- @constructors-of@, which take names, so a rule can ask whether the word an
    -- arm was written with is a constructor of the family being split. A bare
    -- pattern variable is a head with no arguments, so this is also how an arm
    -- names the variables it binds.
  | PatternForName Operand
    -- ^ the pattern that names a variable — @pattern-for-name n@ (MS9 phase
    -- 231).
    --
    -- **'PatternHead'\'s inverse, and the one pattern op that builds rather than
    -- reads.** It exists because the interactive spelling of a split
    -- (@induction-core@) walks the same @intro-arm-binders@ the written arms
    -- walk, and that walk takes its name for each position from the pattern the
    -- user wrote. An interactive split has no written patterns: the name it
    -- introduces each position under is the method's own binder, so it supplies
    -- that name /as/ a pattern and the walk is reached unchanged.
    --
    -- **Only a bare name is buildable here**, which is the whole of what the
    -- caller needs: a wildcard would say the user did not care to name a
    -- position nobody asked about, and a dot asserts something no tactic is in a
    -- position to assert on the author's behalf.
  | BinderName Operand
    -- ^ the name a binder of a specialised method is bound under —
    -- @binder-name b@ (MS9 phase 192).
    --
    -- **A 'Thena.Instral.Type.TName', so it composes with @prim-lambda@,
    -- @define@ and @fresh-name@**, which is the whole of what a walk over the
    -- report does with it. Total over the three roles, and each takes its name
    -- from a different place: an argument's is the method type's own binder, a
    -- hypothesis's is the recursive argument it is about, a copy's is the
    -- ambient entry it copies.
  | PatternDotTerm Operand
    -- ^ **the term inside an inaccessible pattern** (MS9 phase 228) — the @e@
    -- of @.e@, as a surface term ready to elaborate.
    --
    -- **It is the one pattern reader that answers with a term**, and it is why
    -- 'Thena.Surface.Concrete.SurfacePattern' is otherwise read into a
    -- 'Thena.Instral.Ops.VPattern' with no path to carry: nothing elaborates a
    -- pattern, and a dot is not a pattern being elaborated — it is a term that
    -- happens to be written in a pattern's place.
    --
    -- **The term is rooted at itself**, with no frame back into the arm. A
    -- pattern has no path — that is the rule @split-arm-pattern@ already
    -- states — and a dot does not become the one exception to it: nothing
    -- navigates into a pattern, so a frame would buy a move no caller performs
    -- and would be the only reachable position inside one. It is additive if an
    -- editor ever wants it.
  | PatternArguments Operand
    -- ^ a pattern's arguments, in order — @pattern-arguments p@.
    --
    -- **Patterns and not names, because a pattern nests**:
    -- @cons n a (cons m b nil)@ parses today. A rule recurses on these, and a
    -- reader that flattened them to names would be wrong on syntax the parser
    -- already accepts.
  | SplitTail Operand
    -- ^ the split that is left once its first arm is taken.
    --
    -- **A split with no arms is a legal node**, so this recursion needs no
    -- base case of its own: @split-has-no-arms@ is the test that stops it, and
    -- what it stops at is an ordinary term.
    -- ^ **Moves, not readers**: each answers with a 'VSurface' focused on that
    -- part, so the path the zipper carries is extended rather than thrown away
    -- (MS4 phase 46). A clause pairs each with the test that makes it total —
    -- @when (surface-is-arrow t) then a = arrow-domain t@.
    --
    -- **They do not reuse the cursor's words.** @dom@ and @cod@ already move the
    -- development's ambient cursor; these produce a value, and one word for two
    -- different things is the sort of confusion this project does not accept.
  | AppFunction Operand
    -- ^ a spine minus its last argument — @f a b@ gives @f a@, @f a@ gives @f@
    -- (MS4 phase 49d)
  | AppLastArgument Operand  -- ^ … that last argument
  | AppHead Operand
    -- ^ … the head the whole spine is applied to — @f a b@ gives @f@ (MS4
    -- phase 49f). 'AppFunction' peels from the right and this reaches all the
    -- way in; the name-headed clause needs the head **before** it has walked
    -- any argument, because the head is what it claims domains from.
  | AppFirstArgument Operand
    -- ^ … its **first** argument (MS4 phase 49f). @E⟦x ⃗a⟧@ walks the head's
    -- telescope left to right, so it consumes the spine from the left, where
    -- the binary rule folds it from the right.
  | AppTail Operand
    -- ^ … the spine that is left once that first argument is taken: @f a b@
    -- gives @f b@, and @f a@ gives the bare head @f@ (MS4 phase 49f).
    --
    -- **The exhausted case answers with the head and not with a failure**,
    -- which is what makes the walk a recursion with a base case: the helper
    -- rule\'s two clauses test @surface-is-app@ and @surface-is-name@, and a
    -- name-headed spine is one or the other. 'LambdaTail' is the same shape one
    -- binder group over.
  | ExpandImplicits Operand
    -- ^ **Brady\'s @EXPAND@, as a rewriting of the surface term** (MS4 phase
    -- 49f): the written arguments are lined up against the head\'s recorded
    -- plicities and an argument is **written in** at every implicit position
    -- the user left out.
    --
    -- **The inserted argument is @_@** — 'Thena.Surface.Concrete.SurfacePlaceholder',
    -- the placeholder the surface language already has, whose clause of
    -- @elaborate@ has an empty body. So an inserted slot is claimed like any
    -- other and simply not elaborated into, which is exactly what the Haskell
    -- elaborator did with a @Nothing@ slot, and it is Brady\'s /"it is
    -- unification which finds values of implicit arguments"/.
    --
    -- **It is an op and not a head test** because the match is a computation
    -- over two lists and needs the machine\'s signature environment, which
    -- "Thena.Rules"\'s @holds@ cannot see (@ms4/CLOSEOUT.md@ 28). Failing here
    -- is what sends a spine whose arguments do not line up on to the binary
    -- clause below, exactly as the Haskell @case@ fell through.
    --
    -- A head with nothing recorded — every DC-declared global, and every local
    -- written with no brace — takes its arguments as written, so the term comes
    -- back unchanged.
  | RecordImplicits Operand
    -- ^ **@EXPAND@\'s other half, written for a @let@** (MS12 phase 321,
    -- `~rskkv`): the braces on the annotation of the @let@ it is given are
    -- recorded against the local that @define@ has just bound, so a use of that
    -- name inside the body gets the same insertion a global\'s does.
    --
    -- **A @let@ is the only binding form whose annotation a user writes inside
    -- a term**, which is why one op covers the whole of what is not a global. A
    -- brace written anywhere else in a term — on a λ\'s binder, or inside a
    -- higher-order argument\'s type — reaches nothing, and cannot until plicity
    -- is part of the type.
    --
    -- **It takes the @let@ node, not the variable**: the clause that calls it
    -- has asked @let-is-annotated@ already, and the node carries both the type
    -- the braces are in and the name they were written for.
  | LambdaName Operand
    -- ^ the first binder's name in a surface λ, as text (MS4 phase 49c).
    -- **It refuses an implicit binder and nothing else.** An annotated binder is
    -- answered exactly as a plain one is — the type written on it is
    -- @lambda-annot-type@\'s to read — and the plicity refusal stays here, so
    -- every λ shape reaches the one place that names it.
  | LambdaAnnotType Operand
    -- ^ the type written on a surface λ's first binder — what @intro-binders@
    -- elaborates before the binder is introduced. **Answered only where one was
    -- written**: a bare binder is refused here rather than answered with a hole,
    -- so the clause that reads it cannot also be the clause that does not.
  | LambdaTail Operand
    -- ^ … what the λ abstracts once that binder is peeled off: the rest of the
    -- group if there was one, otherwise the body
  | LambdaBody Operand
    -- ^ … the body, past every binder of the group
  | LetName Operand          -- ^ the @x@ of a surface @let x = v in b@, as text
  | LetType Operand          -- ^ … its written annotation
  | LetValue Operand         -- ^ … its @v@
  | LetBody Operand          -- ^ … its @b@
  | ForallName Operand       -- ^ the first binder's name in a surface @∀@
  | ForallDomain Operand     -- ^ … that binder's annotation
  | ForallTail Operand
    -- ^ … what the @∀@ quantifies over once the first binder is peeled off:
    -- the rest of the group if there was one, otherwise the body.
  | ElimSpine Operand
    -- ^ **the application a surface @elim D …@ means** (MS4 phase 49e) — the
    -- same node, read as @elimD ⃗params motive ⃗methods ⃗indices target@.
    --
    -- **It exists so that elaboration has no eliminator case.** §3.7 generates
    -- a wrapper for the eliminator now
    -- ('Thena.Global.Env.eliminatorWrapper'), so the eliminator /has/ a global
    -- name with an ordinary Π telescope, and everything @make-elim@ used to do
    -- — claim a hole per field, assemble the node — is what applying a name
    -- already does. His proposal, 2026-09-03.
    --
    -- **The three arity errors are answered here** rather than being left to
    -- the application\'s telescope walk: @elim@\'s groups are written in
    -- parentheses, so /which/ group is the wrong length is something the user
    -- can act on and a spine\'s arity is not.
    --
    -- **The spine it hands back is rooted, not a move.** Every other accessor
    -- descends into the tree it was given and 'Thena.Surface.Zipper' keeps the
    -- path; this one is a node nobody wrote, so it has no place in the original
    -- and the path is dropped (@ms4/CLOSEOUT.md@ 18 is the same tension one
    -- node smaller — @lambda-tail@ and @forall-tail@ also answer with a group
    -- the user did not write).
  | Play Operand
    -- ^ run the block a surface @do { … }@ holds (MS4 phase 49b).
    --
    -- **A block is written down and never computed**, so elaborating one is
    -- playing it — the whole of @E⟦do { … }⟧@. It is an op and not a value a
    -- body could hold, because 'Value' has no case for instructions and the
    -- @do@ node keeps 'Thena.Syntax.Concrete.RawInstr' until something runs it.
  | SurfaceLiteralOf Operand
    -- ^ the literal at the focus, as the 'Thena.Core.Term.Core' it elaborates
    -- to — the same shape as 'SurfaceUniverseOf', whose answer is also a term
    -- rather than a part to look at (MS6 phase 97c).
  | ObjectTerm Operand
    -- ^ **the application a tagged term literal means** (MS6 phase 104,
    -- @ms6\/SPEC.md@ §8): the region\'s text parsed with the named language\'s
    -- installed grammar, and the reading written out as the constructor
    -- application it denotes — @LC\`( \955 x : \953 . x )\`@ becomes
    -- @abs "x" base (var "x")@.
    --
    -- **It answers with a surface term and not a core one**, which is what
    -- makes a splice need no mechanism: @${e}@ stands in the application where
    -- its slot is, and elaborating the application elaborates it there, at the
    -- constructor argument\'s type. Building a 'Thena.Core.Term.Core' here
    -- would have to elaborate the splices itself, and an op cannot — a call is
    -- a statement.
    --
    -- **The parse happens here and not at load**, because the grammar is not
    -- installed until the load reaches its block and a module is parsed whole
    -- before that (@ms6\/CLOSEOUT.md@). 'ElimSpine'\'s remark applies to the
    -- answer: it is a node nobody wrote, so it is rooted rather than a move.
  | SurfaceUniverseOf Operand
    -- ^ the universe a surface @Typeₙ@ denotes, as a term (MS4 phase 49).
    --
    -- **A term and not a level**, for 'FreshUniverse'\'s reason: 'Value' has no
    -- level case, and a universe is the only place a written level appears.
  | Goal
    -- ^ the type the focused hole is claimed at (§7.2, phase 24). **The first
    -- op that reads the development** — §7.2's sketch called it @GoalType@ and
    -- listed it under "reads — always named, never a general getState", which
    -- is the rule it arrives under: a body asks a named question, it does not
    -- get handed the state.
  | Typing Operand
    -- ^ the type of a term, inferred in the context at the focus (§7.2,
    -- phase 24). §7.2 sketched it and @t = typeof x@ has been this language's
    -- standing example of its own surface since 2026-08-20.
  | Define Operand Operand
    -- ^ name, value — extend the development with @x = v : S@, above the focus,
    -- at the type @v@ is inferred to have (phase 24).
    --
    -- **Thesis §2.7's @=@-binding**, and it is the load-bearing part of
    -- @unify-refine@ rather than a convenience: the application being refined
    -- with does /not/ yet have the goal's type — that is the whole thing
    -- unification is there to fix — so it cannot be attached to the hole. It is
    -- *"temporarily stored in a `=`-binding"* until unification makes the two
    -- types converge, and only then filled in as the hole's value.
    --
    -- The type is inferred rather than given, which is what makes it a
    -- definition and not a claim: a definition's type is determined by its
    -- value. That is also why it takes two operands where 'Assume' and 'Claim'
    -- take a name and a /type/.
  | MakeTrusted Operand Operand Operand
    -- ^ three terms → @trusted claimed actual body@ (MS8 phase 150), the second
    -- term-building op after 'Arrow' and 'ApplyTo'.
    --
    -- **It takes @actual@ as an operand rather than working it out.** Reading
    -- the body's type here would make this op infer, which is @claim@'s job and
    -- not a builder's — the elaboration clause claims a hole for it and the
    -- body's own elaboration solves it, which is what /derived/ means in a
    -- system whose inference is unification.
    --
    -- **@Make@, because 'Thena.Core.Term.Trusted' is a different thing with the
    -- same word**, and 'TrustedClaim' and 'TrustedBody' read a surface one. The
    -- same reason 'SurfaceNameOf' carries its @Of@.
  | Arrow Operand Operand
    -- ^ two terms → the non-dependent @Π@ between them (MS4 phase 41d).
    --
    -- **The first op that BUILDS a term**, and the answer to what the design
    -- notes called the real wall — /"we have no op that constructs a term at
    -- all"/.
    -- It arrives with a caller and not before: elaborating @e a@ must claim
    -- @f : A -> B@ where @A@ and @B@ are holes claimed **at run time**, so the
    -- arrow cannot be built by whatever wrote the program.
    --
    -- **The binder is anonymous** — @_@, the convention @prim-apply@ already
    -- uses for a domain with no name — and the codomain does not mention it,
    -- which is what makes it an arrow rather than a Π.
    --
    -- **It builds; it does not check.** @Θ ⊢ S : Type@ is @claim@'s side
    -- condition (phase 25f) and @try@'s (25b), and this is neither: a
    -- constructed term is checked where it is used, which is the same line
    -- §3.4 draws everywhere else.
  | ApplyTo Operand Operand
    -- ^ two terms → the application of the first to the second (MS4 phase 41d).
    --
    -- Brady's @FILL (f s)@, where @f@ and @s@ are holes claimed at run time.
    -- Named @apply-to@ and not @apply@ because @apply@ is a tactic.
    --
    -- **@App (Canonical …) x@ is constructible here and is not well formed.**
    -- That is @.claude\/spec\/representation.md@ §3.4's line, deliberately: the checker
    -- refuses it, and no abstraction boundary is put in the way of building it.
  | MakeForall Operand Operand Operand
    -- ^ **an identifier, a domain and a body → the dependent @Π@** (MS12
    -- phase 356): the reverse of taking a @∀@ apart, and the op a rule needs
    -- when it destructures a binder and does /not/ @intro@ it.
    --
    -- **The body goes back under the binder.** A core pattern matching a
    -- binder mints a token and opens the scope at it (§8), so the body a rule
    -- holds is an ordinary term with a free variable where the binder's
    -- occurrences were; this abstracts that variable out again —
    -- 'Thena.Core.Term.close', which no op exposed until here. A rule that
    -- takes a @∀@ apart and then does induction on the parameter never makes
    -- the variable real, and the motive it builds is exactly this
    -- re-abstraction.
    --
    -- **The identifier carries which variable to close**, and that is why the
    -- first operand is an 'Identifier' and not a 'Thena.Core.Term.Ident':
    -- @${x}@ binds the word /and/ the token, and the token is the only thing
    -- that says which occurrences belong to this binder.
    --
    -- **A word with no token binds nothing**, and that is not a failure: the
    -- binder stands, the body does not mention it, and the result is what
    -- 'Arrow' builds for a term that names its domain. 'Arrow' is the
    -- degenerate case of this op and is kept, because elaborating @e a@ has no
    -- word to supply and @_@ is the right one.
    --
    -- **It builds; it does not check** — 'Arrow'\'s line, for 'Arrow'\'s
    -- reason: @Θ ⊢ S : Type@ is @claim@'s side condition and @try@'s, and a
    -- constructed term is checked where it is used.
  | MakeLambda Operand Operand Operand
    -- ^ **the same for @λ@** (MS12 phase 356) — an identifier, the annotation
    -- and the body.
    --
    -- **Three ops and not one taking a tag**, for the reason 'CaseAnalyse' is
    -- a second op beside 'Eliminate': @instral@ has no enum to pass, and the
    -- three binders are three different words a rule writes.
  | MakeLet Operand Operand Operand Operand
    -- ^ **the same for @let@** (MS12 phase 356) — an identifier, the value,
    -- the type and the body, in the order 'Thena.Core.Term.Let' holds them and
    -- the order a @let@ pattern binds them.
    --
    -- **The fourth operand is what makes a @let@ a @let@**: its value is part
    -- of the node and not of the body, so this is the one binder whose builder
    -- cannot be three operands wide.
  | ResolveCore Operand
    -- ^ **turn a @core@ region into a term, here** (MS5 phase 61b).
    --
    -- A @core\`…\`@ region is parsed when its file is read and left as a
    -- 'VRaw', because resolving it needs the globals and the context at the
    -- focus and a rule base is read before the prelude. This is where that
    -- happens, and it is an instruction rather than something an operand does
    -- quietly **so that when it happens is on the page**: the same written term
    -- resolves differently at two different focuses, and a reader should be able
    -- to see which one it got.
  | Expose Operand
    -- ^ **a type with elaboration's own bookkeeping reduced out of it**
    -- (MS4 phase 42, widened at 44b) — §5.1's 'Thena.Core.Reduce.whnf', and
    -- then again under every Π binder, so the whole telescope is exposed and
    -- not merely the head.
    --
    -- **A declaration's type is what wanted it.** What @pop-development@ hands
    -- back is what @extract@ built, and elaboration's own bookkeeping is in
    -- there: @fill@ parks every term in a @=@-binding, so the type of
    -- @foo : Nat@ comes out as @let refined = Nat in let goal = refined in
    -- goal@. That is δ-equal to @Nat@ and still wrong to store, and it does not
    -- merely look wrong — 'Thena.Engine.introduceLet' reads a @Let@ /as written/
    -- and before any reduction (phase 15, deliberately), so @intro@ on a
    -- @let@-typed goal opens a definition where the λ should have been.
    --
    -- **Going under the binders is the half phase 42 missed.** A plain @whnf@
    -- clears the head, so @declare idn : Nat -> Nat@ worked; it leaves the
    -- codomain alone, so **no dependent signature could be declared at all** —
    -- @declare idty : ∀ (A : Type₀) -> A -> A ; idty = \\ A x -> x@ failed with
    -- /"Type₀ and x -> A cannot be made equal"/, which is @intro-let@ firing
    -- one binder down. Found at 44b, fixed here.
    --
    -- **It is not a normaliser and §5.1 is untouched.** Reduction is still to
    -- whnf; this iterates it at the positions a telescope has, which is what
    -- storing a signature needs and nothing more. Clearing a @let@ from a
    -- /type/ is free — types are compared up to conversion — where clearing one
    -- from a proof term would not be, and this is only ever applied to a type.
    --
    -- **It is a move on a term, not on the development**, which is what
    -- separates it from the @reduce@ move: that one commits a whnf at the core
    -- focus, this one answers a question about a term a body is holding.
  | PushDevelopment Operand
    -- ^ **start a development of its own, nested inside this one** (MS4 phase
    -- 42, his decision) — the operand is the type its goal is claimed at.
    -- Brady's @NEW PROOF@ (@IDRIS.md@ §4.6).
    --
    -- **It exists because a declaration cannot be elaborated in the
    -- development that is already there.** @certify@ extracts the /whole/
    -- chain, so a signature elaborated beside the body would land inside the
    -- proof term — which is why phase 37 made @:theorem@ start fresh, and why
    -- Brady gives the signature a proof of its own.
    --
    -- The stack is 'Thena.Engine.enclosing', and it backtracks: a body that
    -- pushes and then fails unwinds to the stack it had.
  | PopDevelopment
    -- ^ **finish the innermost development and yield the term it built** (MS4
    -- phase 42) — Brady's @TERM@, and 'PushDevelopment'\'s other half.
    --
    -- **It insists the development is pure**, through the same
    -- 'Thena.Development.Partial.extract' @certify@ uses, so a hole left open
    -- is reported here rather than becoming a term with a gap in it.
    --
    -- Refused at the outermost development: there is nothing to pop back to,
    -- and a machine with no development is not a state this language has.
  | MakeData GlobalName Int [(GlobalName, [Plicity])] (Maybe [[ArgRole]]) [Operand]
    -- ^ **assemble a datatype from elaborated types and hand it out through
    -- the channel** (MS4 phase 42b) — the datatype's name, how many parameters
    -- were written, the constructors' names, and the types: the datatype's own
    -- first and then one per constructor, in order. The roles, when there
    -- are any, are a generated datatype's (MS6 phase 103): one list per
    -- constructor, from its grammar.
    --
    -- **A constructor's name comes with the plicity of each of its argument
    -- positions, as they were written** (MS12 phase 320, `~td9j6`), for
    -- 'DefineGlobal'\'s reason and by the same route: a @Pi@ carries no
    -- plicity, so the brace a @data@ block writes on a constructor cannot be
    -- recovered from the elaborated type and has to travel beside it. It used
    -- to travel nowhere, so a brace on a constructor was accepted and thrown
    -- away without a word.
    --
    -- The names and the parameter count are fields rather than operands for
    -- 'DefineData'\'s reason — they are written down, never computed — and the
    -- count is what lets 'Thena.Global.Declare.buildInductive' make §3.7's
    -- parameter/index split by /peeling/, where @resolveData@ makes it
    -- syntactically on 'Thena.Syntax.Concrete.Raw'.
    --
    -- **It yields; the driver checks and installs**, exactly as 'DefineData'
    -- does — the whole of "Thena.Global.Declare"'s @declare@ runs on the
    -- result, so a surface datatype is checked by the same code a written one
    -- is.
  | DeclareGrammar Block
    -- ^ **install an object-language grammar** (MS6 phase 101), a @language@ or
    -- @context@ block as read. A field rather than an operand for
    -- 'MakeData'\'s reason: it is written down, never computed. It yields and
    -- the driver checks and installs, as 'DeclarePrimitive' does — so the check
    -- runs at the block's own place in the module, after the token classes
    -- above it.
  | Open Opened
    -- ^ @open ‹namespace›@ — **bring a namespace into view for the rest of the
    -- enclosing one** (MS10 phase 247), in any of the five forms his ruling of
    -- 2026-10-30 gives — see 'Thena.Core.Term.Opened'.
    --
    -- **A field rather than an operand** (MS10 phase 254), for
    -- 'DeclareGrammar'\'s reason: it is written down and never computed. An
    -- @open@ is refused in a rule body, so nothing can ever hand it one it
    -- worked out — and as operands the selective forms would want a list of
    -- names and a list of pairs, which is three operands nothing writes.
    --
    -- **It installs nothing.** A namespace is a prefix over the keys the
    -- environment already has, so this adds the prefix to the machine's list of
    -- open namespaces and a written name that does not resolve on its own is
    -- tried under each of them. @GlobalEnv@ gains no table — his ruling of
    -- 2026-10-30 — because a table would hold a second copy of what the keys
    -- say and could disagree with them.
    --
    -- **A declaration and not a rule-body operation** (§3.7), exactly as @data@
    -- is: the word exists so that 'opKeyword' stays total, and
    -- "Thena.Rules" refuses it in a body one step before @validate@ would.
  | LeaveOpen
    -- ^ the end of what @open X in ‹one declaration›@ reaches (MS10 phase 254)
    -- — takes the newest 'Open' back out of view.
    --
    -- **Symmetric with 'LeaveNamespace' and not the same op**, because the two
    -- lists are not the same kind of thing: the namespaces are ordered rungs
    -- and the opens are a set.
  | Reveal [GlobalName]
    -- ^ @import ‹module› where { … }@, entered — **the module's names may be
    -- written until the matching 'LeaveReveal'** (MS11 phase 291, his design of
    -- 2026-11-05).
    --
    -- **A field and not an operand**, for 'Open'\'s reason: an import is
    -- written down and never computed. The names are the module's exports,
    -- worked out by 'Thena.Driver.exportedByModule' where the program is built,
    -- because the session knows which module declared what and the machine does
    -- not.
    --
    -- **It reveals rather than brings in**, which is why it is not a second
    -- @open@: the keys are in the environment either way and what an import
    -- settles is whether a written name may reach them —
    -- 'Thena.Core.Term.scopeConcealed' is the subtraction and this pushes a
    -- frame without these names in it.
  | LeaveReveal
    -- ^ the end of what @import ‹module› where { … }@ reaches (MS11 phase 291)
    -- — puts back the concealment the matching 'Reveal' lifted.
    --
    -- **Symmetric with 'LeaveOpen' and not the same op.** An @open@ adds a way
    -- to resolve a name and this removes a bar to one, so the two compose: a
    -- scoped import emits both, since the module's own top-level @open@s reach
    -- its importer and must reach no further than the block does.
  | PushBase FilePath
    -- ^ @consult ‹module› where { … }@, entered — **the base is at the top of
    -- the pool until the matching 'PopBase'** (MS11 phase 292, his design of
    -- 2026-11-05).
    --
    -- **The base's PATH and not the base**, because "Thena.Rules" is below this
    -- module: the driver reads the file and leaves it in
    -- 'Thena.Engine.held', and this is the name the two tables meet under —
    -- which is 'Thena.Driver.moduleFile''s rule, a module name being a path.
    --
    -- **At the TOP, which is what makes depth priority.** A file's consults are
    -- a stack (phase 288), so the innermost block's base is pushed last and is
    -- searched first, and the shipped base — consulted onto an empty pool at
    -- startup — stays at the bottom.
  | PopBase
    -- ^ the end of what @consult ‹module› where { … }@ reaches (MS11 phase 292)
    -- — takes the newest 'PushBase' back out of the pool.
    --
    -- **'LeaveOpen''s shape for the other thing a file states.** What an
    -- @import@ settles is which names a block may write and what a @consult@
    -- settles is which rules answer in it; both are one frame on and one frame
    -- off.
  | EnterNamespace Operand
    -- ^ @namespace ‹name› where { … }@, entered — **everything declared until
    -- the matching 'LeaveNamespace' goes inside this namespace** (MS10 phase
    -- 254).
    --
    -- **Two ops and not a field on each declaration**, which is what keeps one
    -- rule for where a name lands: a @data@, a generated definition, a
    -- @language@ block's datatype and a @define-global@ written in a top-level
    -- @do@ block all take their place from the machine, so none of them has to
    -- know what a namespace is.
    --
    -- **The push is absolute**: inside @A@, @namespace B@ pushes @A.B@, so a
    -- rung of the walk is a whole prefix and the walk is a list scan rather
    -- than an accumulation.
    --
    -- **Nothing is checked here.** A namespace is a prefix, so entering one
    -- that holds nothing yet is exactly the case that declares into it — which
    -- is where @open@ differs, and @open@ refuses an empty one because it would
    -- otherwise be a silent no-op.
  | LeaveNamespace
    -- ^ the end of a @namespace@ block's declarations (MS10 phase 254) — pops
    -- what 'EnterNamespace' pushed.
  | DeclarePrimitive Operand Operand
    -- ^ name, type — **install a primitive constant** (MS6 phase 97b), the way
    -- 'DefineGlobal' installs a definition and for the same reason: no
    -- instruction writes globals, so this yields and the driver installs.
    --
    -- **It is not a postulate.** The driver accepts only the names the system
    -- has a reduction rule for ('Thena.Driver.primitiveRules'), and checks the
    -- declared type has the shape that rule needs. A user may not add an axiom
    -- with it: an unknown name is a load error, which is what keeps @primitive@
    -- from being a hole in the trust story.
  | DefineGlobal [Plicity] Operand Operand Operand
    -- ^ the plicities its signature wrote, then name, type and term — **hand a finished definition out through the
    -- channel** (MS4 phase 42), the way 'DefineData' hands out a datatype.
    --
    -- **No instruction writes globals** (§7.5, §3.3.1), here or ever: this
    -- yields and the driver installs, running the kernel and generalising the
    -- level metas exactly as @qed@ does. That is what keeps a surface
    -- declaration and a hand-built proof arriving in the environment the same
    -- way.
    --
    -- **It says nothing.** His instruction, 2026-09-02: the instruction
    -- /"doesn't really need to yield anything… Having it print something to the
    -- REPL in the middle of the elaboration might be distracting."/ The command
    -- that ran it reports when it is over; this does not report as it goes.
  | Certify Operand
    -- ^ the development must be pure; yields the closed term it stands for and
    -- the type it is claimed to have, for the driver to run the kernel on
    -- (§7.5, §5.3)
  | ApplyNext Operand Operand
    -- ^ **a spine and a name: claim a hole for the head\'s next argument and
    -- yield the spine extended by it** (MS4 phase 49f).
    --
    -- One step of what 'Apply' does in a loop and what @make-apply@ did over a
    -- list until MS4 phase 49f deleted it.
    -- The type of the operand is reduced to a Π, its domain is claimed above
    -- the focus under the name given, and the answer is @f ?x@.
    --
    -- **This is @ms4/CLOSEOUT.md@ 28\'s second answer** — /ops that take their
    -- names one at a time, accumulating in the development rather than in the
    -- body/. A rule cannot build a list of names, but it can mint one name per
    -- step of a recursion over the spine, and the holes accumulate where they
    -- belong: in the development.
    --
    -- **The caller must be at the hole it is filling when it calls this.** Each
    -- claim goes directly above the focus, so claiming from one fixed place is
    -- what puts the domains in telescope order and lets a later domain mention
    -- an earlier hole. 'Apply' keeps the focus still for the same reason.
    --
    -- **Two ops rather than a flag on one**, which is @eliminate-core@ and
    -- @eliminate-generalising-core@'s reason: a rule says only what it is
    -- about, and these two are about two different arguments — one the author
    -- wrote and one EXPAND inserted. The hole for a written argument is filled
    -- by that argument a moment later, so where it sits changes nothing; an
    -- inserted hole is filled by unification from wherever the information
    -- turns up, so it wants to be as far out as it can get.
  | NextArgumentName Operand
    -- ^ **the word the head's next argument position was declared with**, or
    -- @_@ where it has none (MS12 phase 345) — @next-argument-name f@, the
    -- read a rule makes just before 'ApplyNext' so that the hole carries the
    -- author's own word.
    --
    -- **His ruling, 2026-11-24**: an argument nobody wrote keeps the name the
    -- declaration gave its position. @S-refl : ∀ {M : LC} -> …@ used to come
    -- back from @:infer@ as @∀ {a : LC} -> …@, because the caller minted the
    -- word with @fresh-name "a"@ and had nothing to mint it from.
    --
    -- **It takes the spine and not the type**, so it reads the Π that
    -- 'ApplyNext' will claim from and cannot come to disagree with it: both
    -- infer the operand's type and reduce it, and a domain that only appears
    -- after an unfolding is the case where asking @typeof@ and matching a Π in
    -- the rule would differ.
    --
    -- **The @_@ is answered rather than repaired**, which is
    -- 'Thena.Core.Term.freeAmong'\'s rule: the base pairs this with
    -- @name-or-stem@ and @fresh-name@, exactly as the arm walk already pairs
    -- @binder-name@ with them, so the stem for an anonymous position stays a
    -- word the base writes down rather than one buried in here.
  | Apply Operand
    -- ^ the head to apply — thesis §2.7's @naive-refine@ with the search
    -- taken out (phase 25). Walks the head's Π telescope, claims a hole for
    -- every domain, and yields the saturated spine.
    --
    -- **It saturates; it does not search.** §2.7 says the argument count
    -- /"need not be given in advance: try successively longer sequences
    -- afforded by the @∀@s"/ — that is @fit@, and it is a later phase's,
    -- because making it two rule clauses and backtracking rather than a loop
    -- in here is the demonstration the rule engine is for.
    --
    -- **Holes, not assumptions.** @claim@ and not @assume@: an assumption
    -- adds @λ x : S@ and abstracts, so applying @Just@ would start building
    -- a term of @Type₀ -> Maybe Bool@. §5.3's distinction arriving in a new
    -- place.
    --
    -- It names each hole from the Π binder it came from, freshened with
    -- 'Thena.Development.Cursor.freshIdent' — the same licence 'Attack' and
    -- 'Eliminate' have. Phase 24c's @fresh-name@ is for names a /rule body/
    -- chooses; these the engine chooses for itself.
  | Eliminate Operand
    -- ^ the term to eliminate — §3.7's elimination tactic, phase 17. It
    -- generalises the target and its indices in the motive, claims a hole per
    -- constructor above the goal, and attaches the elimination as a guess.
    --
    -- **One coarse op, and deliberately so** (decided 2026-08-23,
    -- @AGENDA.md@ item 35): see "Thena.Tactics.Eliminate"'s header. §7.2's
    -- \"large and small instructions coexist\" is what permits it, and §12
    -- invariant 5 is what makes it the right call — a granular version needs a
    -- term-construction vocabulary nothing else has asked for.
    --
    -- It takes an operand where the other hole ops take none, for 'Try'\'s
    -- reason: the goal is the focus, but the target has nowhere else to come
    -- from.
    --
    -- **It answers with the holes it claimed and what the motive added to every
    -- method** — his ruling of 2026-10-19, and the second half grew a component
    -- in MS9 phase 191. 'resultOf' carries why the holes come back at all; the
    -- short of it is that a rule which /found/ a case rather than writing it
    -- down can reach that case's hole only through 'Goto', and 'Goto' takes the
    -- variable. Written @do (hs, m) = prim-eliminate t@, where
    -- @m = (gens, k)@ is the __ambient entries the motive generalised__, under
    -- the names they already had, and the __equation count__.
    --
    -- **Those two travel together because they are one fact about every
    -- method's shape**, and @specialise@ is the only thing that reads either:
    -- the copies and the equations are consecutive runs of binders standing
    -- between the constructor's telescope and the method's body, and nothing in
    -- the type marks where one ends. The names are in it because the /caller/
    -- binds the copies, under the ambient names, which is what refines an arm's
    -- view of its own context — see "Thena.Tactics.Eliminate"'s header.

    -- **Asking a declaration what it says** (MS9 phase 176). Six readers over
    -- 'Thena.Global.Env.InductiveDefinition', and until this phase there were
    -- none: @make-data@ /declares/ a datatype and nothing could /read/ one, so
    -- a rule could not find out how many constructors a family has, let alone
    -- which. A splitting tree is exactly that question asked repeatedly, which
    -- is why `~kq4kc` starts here.
    --
    -- **They answer with names and counts, never with a telescope — and that is
    -- a decision, not an omission.** A constructor's argument /types/ and its
    -- index /expressions/ are terms in the declaration's own scope, so handing
    -- one to a rule hands it free variables the rule has nothing to instantiate
    -- with. @instral@ owns no telescope type and inventing one is a design
    -- question nobody has asked yet (§12 invariant 5). The terms stay inside
    -- the specialiser, which is where they are used correctly.
    --
    -- **All six are read-only**: none touches the development, none mints a
    -- name, none can fail in a way that moves anything.
  | CaseAnalyse Operand
    -- ^ @prim-case ‹t›@ — 'Eliminate' with the methods' inductive hypotheses
    -- gone (MS9 phase 188): the surface's @case … of@.
    --
    -- __Two ops and not one taking a tag.__ instral has no enum to pass, and a
    -- user asks for these by two different words, so the word they wrote picks
    -- the op. The tactic underneath is one function with a
    -- 'Thena.Global.Env.Scheme' parameter — nothing in the kernel can tell the
    -- results apart, because @caseD@ is an ordinary definition that δ-unfolds
    -- to an elimination.
    --
    -- __It answers exactly what 'Eliminate' answers__, the method holes and the
    -- equation count, so @split-over@ and everything under it is shared.
  | EliminateFixed Operand
    -- ^ @prim-eliminate-fixed ‹t›@ — §3.7's elimination and nothing more: the
    -- motive abstracts the target and its indices, and __every premise stays
    -- fixed__ (MS9 phase 211, @~84x46@).
    --
    -- __The third op for the same reason there is a second.__ instral has no
    -- enum to pass, and the two constructions are asked for by two different
    -- callers: 'Eliminate' and 'CaseAnalyse' serve a /split/, which runs
    -- 'Specialise' over every method and so solves away each copy the motive
    -- quantified; this one serves a method written __by hand__, where nothing
    -- solves a copy and every one of them is a binder its author must take.
    -- 'Thena.Tactics.Eliminate.Premises' is the parameter underneath and has the
    -- argument.
    --
    -- __It answers exactly what 'Eliminate' answers__, so a rule may take either
    -- apart the same way; under this one 'Thena.Tactics.Eliminate.shapeGeneralised'
    -- is always empty.
    --
    -- __It is the op @eliminate-core@ runs__, which is what gives the word back
    -- its pre-phase-191 meaning while elaboration keeps the generalising one.
  | DatatypeOf Operand
    -- ^ the datatype a /type/ is an application of — @datatype-of ty@.
    --
    -- **It reduces first**, because a saturated family application is a
    -- 'Thena.Core.Term.Canonical' and a written @Vec A n@ is nested
    -- 'Thena.Core.Term.App's over a 'Thena.Core.Term.Global' until δ unfolds
    -- the former wrapper — §12 invariant 6, and reading only one of the two
    -- forms is a bug that surfaces as /"Nat is not a datatype"/. It shares
    -- "Thena.Tactics.Eliminate"'s @spineOf@ rather than carrying a second copy
    -- of that lesson.
  | DatatypeParameters Operand
    -- ^ how many parameters a datatype takes — @datatype-parameters d@.
  | DatatypeIndices Operand
    -- ^ … and how many indices. **Two ops and not one pair**, because a rule
    -- that wants one does not want to destructure to get it, and §3.7's split
    -- between the two is the whole reason the question is asked.
  | ConstructorsOf Operand
    -- ^ a datatype's constructors, **in declaration order** — @constructors-of d@.
    --
    -- The order is load-bearing: it is the order the eliminator's methods are
    -- in, so a rule walking methods and a rule walking constructors agree
    -- without either being told.
    --
    -- **The first op in the language to answer with a list.** 'VList' and
    -- 'Thena.Instral.Type.TList' have existed since MS5 phase 65 with nothing
    -- producing one; a rule destructures this with @[c, ...rest]@.
  | ConstructorDatatype Operand
    -- ^ the datatype a /constructor/ belongs to — @constructor-datatype c@.
    --
    -- **What a pattern is checked against.** A clause writes @vcons n a v@ and
    -- something has to say whether @vcons@ is a constructor of the family being
    -- split; this is that, and it fails for a name that is not a constructor at
    -- all, which is how a rule tells a constructor pattern from a variable one.
  | ConstructorRecursiveArguments Operand
    -- ^ the subset of a constructor's arguments whose type is the datatype
    -- being declared — @constructor-recursive-arguments c@ (MS9 phase 184).
    --
    -- **It is the induction hypothesis count, which is what a splitting tree
    -- needs and cannot otherwise get.** An @induction@ method binds the
    -- constructor's arguments and then one hypothesis per recursive argument,
    -- so a clause introducing the arm's pattern variables has to know how many
    -- binders are left before the goal. **Counting Π binders instead does not
    -- work**: a method's goal may itself be a function type, so the binders
    -- after the hypotheses are indistinguishable from them — the same reason
    -- 'Eliminate' has to answer with the equation count.
    --
    -- **Names, as its five siblings answer with names**, and a @case@ split
    -- wants the list empty rather than a different op: @caseD@ is the
    -- eliminator minus exactly these.
  | ConstructorArguments Operand
    -- ^ a constructor's argument names, in order — @constructor-arguments c@.
    --
    -- **Names, so a split can name its pattern variables after them** — the
    -- same courtesy 'Eliminate' already does for its method holes. Their
    -- /number/ is this list's length, which is a constructor pattern's arity,
    -- so no separate arity op: one question, one answer.

    -- **Specialisation by unification** (MS9 phase 177): the five transitions
    -- over the equations an elimination's method carries, in one coarse op —
    -- __his ruling, 2026-10-18__, with the argument that decided it: the
    -- splitting tree is rules, because a wrong tree is a failed elaboration
    -- while a wrong proof term is caught by @check@.
    --
    -- The goal is the focus, as with 'Eliminate' and the other hole ops, and
    -- the two operands are the facts a method type does not carry: __which
    -- constructor's method this is__, which gives the length of its telescope,
    -- and __how many equations follow it__, which is what 'Eliminate' now
    -- answers with. See "Thena.Tactics.Specialise".
    --
    -- **It claims zero or one hole**, and zero is the impossible case
    -- vanishing: a conflicting equation closes the method outright, so there is
    -- nothing left to prove and nothing to go to.
    --
    -- **And it REPORTS WHAT EACH BINDER OF THE METHOD IS** (MS9 phase 192) —
    -- one @(Binder, Option Core)@ per binder, in the order the method binds
    -- them: which of the three groups it is in and under what name, then
    -- @none@ for one that survived as a binder of the subgoal and @some t@ for
    -- one an equation determined.
    --
    -- **It is the only thing that knows**: the subgoal has fewer binders than
    -- the method's telescope has and nothing in it says which are missing, so a
    -- clause naming an arm's variables cannot work it out — which is why phase
    -- 184's clause failed on @vtail@.
    --
    -- **It was two positional slices and a count until phase 192**, and three
    -- rules then introduced one group each in an order none of them stated.
    -- His ruling of 2026-10-20, fourth session: a convention against an
    -- explicit mechanism is not a decision. @binder-is-argument@,
    -- @binder-is-hypothesis@ and @binder-is-copy@ are how a clause reads a
    -- group, and the three differ in where the name comes from and in what a
    -- @some t@ means there.
  | Specialise Operand Operand Operand

    -- **Tying a recursive call to the induction hypothesis it is** (MS9 phase
    -- 186) — __his ruling of 2026-10-19__: the arm writes an ordinary call,
    -- the name being defined is assumed while the body elaborates, and this
    -- rewrites each application of that assumption into the hypothesis it
    -- denotes. See "Thena.Tactics.Recurse" for why it is a pass over the term
    -- rather than a lookup at the call site.
    --
    -- **It takes the whole body, not a hole, and answers a term**, so it is
    -- the one coarse operation here that touches no development at all: the
    -- driver runs it between @pop-development@ and @define-global@.
  | TieRecursion Operand
  deriving (Eq, Show)

-- @Reduce@ is a move, not a value-producing op, for the same reason 'Along'
-- and 'Down' are not (§7.2): it rewrites the cursor and that is the whole of
-- what it does. It differs from the other moves in one way — it can have
-- something worth saying (an orphaned hole, §4.7), which is why
-- "Thena.Engine" answers it with 'Thena.Engine.Saying' rather than always
-- 'Thena.Engine.Continue', the same distinction 'Say' already makes.

-- @Unify@ is §7.2's own sketch, arriving at the phase that writes the unifier.
-- It is an op rather than a driver command for §12 invariant 3's reason: it
-- rewrites 'Thena.Engine.Development', so it must backtrack with everything else
-- that does. That is also why §9's @:unify@ is spelled without the colon —
-- §2.4's rule is that a bare word acts and a colon looks, and this acts.
--
-- It takes two terms and no type, and infers the type from the left one: a
-- parked equation records the type it was asked at (§3.3), and phase 8 made
-- inferring it possible where §7.2's sketch could not have.

-- @DefineData@ carries the declaration as a field rather than an 'Operand',
-- for the same reason 'Down' carries a 'Part' and 'Ask' an 'AnswerKind': a
-- datatype is written down, never computed by a body. It is also why 'Value'
-- gains no case here — nothing ever binds a declaration to a name.
--
-- **No instruction writes globals, here or ever** (§7.5, §3.7). This op yields;
-- the driver checks the declaration with "Thena.Global.Declare" and installs
-- it. That is what keeps §3.7's line — @define-data@ is a command, not a
-- rule-body operation — structural rather than a rule someone has to remember.

-- | A hint to the frontend, not a type the machine enforces (§7.5).
--
-- The one predefined vocabulary in the whole instruction language: without
-- knowing what is being asked for, a frontend can offer no help. It is watched
-- so that it does not quietly grow. @ATerm@ and @ARule@ are on @AGENDA.md@'s
-- standing list — MS1's terminal offers no completion, so nothing reads them.
data AnswerKind = AText | AName | ATerm | ARule
  deriving (Eq, Show)

-- @Certify@ produces no value: what it yields goes out through the channel
-- rather than into @env@ (§7.5). It is the third op of that shape, after @Ask@
-- and @DefineData@.
--
-- **It takes one operand where §7.2's sketch took none** — the type the
-- development is claimed to prove. The sketch assumed the term alone was
-- enough, and it is not: §5.3's @certify@ checks a term /against a stated
-- type/, and a development does not in general carry one. Phase 5 settled the
-- same point from the other side — at the top of a development \"nothing is
-- written down, so nothing is claimed\". So somebody must say it: at phase 12
-- the @certify@ command's argument, at phase 13 the theorem's declared type,
-- and the op is the same either way.
--
-- It is an op and not a driver command for §12 invariant 3's reason, even
-- though it does not itself rewrite 'Thena.Engine.Development': @qed@ at phase
-- 13 certifies /and then/ admits and closes the proof, and admitting a theorem
-- must be a step you can watch in stepping mode rather than something the
-- driver does invisibly between commands (§7.5, §1).
--
-- **Purity is checked here, extraction is not implemented here.** The op calls
-- 'Thena.Development.Partial.extract', which is one traversal that either
-- reads the term off or says what stopped it — a predicate plus a fold would
-- be two codes that could disagree about what pure means.

-- The hole ops are thesis tables 2.7 and 2.8, less the ones phase 13 does
-- not need — decided by the user 2026-08-22, and §12 invariant 5's rule that
-- the vocabulary is discovered rather than designed.
--
-- **@cut@, @postpone@, @justify@ and @retreat@ are not in MS1, and that is now
-- a decision rather than a wait.** They were held for \"phase 17\'s tactics\";
-- phase 17 wrote the tactics and none of them needs one. Thesis §3.6.5 uses
-- @cut@ and @retreat@ to tidy up after @eliminate@, and Thena does not have to:
-- the methods are claimed as holes /above/ the goal and never sit inside the
-- guess, so there is nothing to retreat and nothing to cut. @raise@ waits
-- longer still, because phase 9 decided a scope violation is /reported/ and
-- not repaired, and repairing it is what @raise@ is for (§6.2).
--
-- **None takes a hole as an operand.** They act at the focus, like the moves,
-- so a rule body says @along@ then @attack@ rather than naming a variable it
-- would have had to get from somewhere. That also keeps @Value@ free of a case
-- for "a hole", which §7.2 already refused once.
--
-- @Try@ is the exception and takes the term to attach — there is nowhere else
-- that could come from.

-- --------------------------------------------------------------------------
-- Which ops produce a value (§7.2)
-- --------------------------------------------------------------------------

-- | Does this op leave something for a @Bind@ to name?
--
-- §7.2 keeps 'Op' free of a @Maybe@ and answers the question here instead, so
-- that @x = attack@ is rejected by 'Thena.Rules.validate' before a body runs
-- rather than binding nothing quietly.
--
-- **The engine is what makes this true, and it is checked against the engine**,
-- not against this list: 'Thena.RulesTests' runs each op through 'Thena.Engine'
-- on a fixture and asserts that a name appears in @env@ exactly when this
-- function says it should. That is the standing lesson about finding an
-- invariant maintained by different code from the code that checks it — a table
-- agreeing with itself would agree with itself while being wrong.
--
-- Written as a total case split rather than a list of the four, so @-Wall@
-- makes every op added later answer the question.
produces :: Op -> Bool
produces = isJust . resultOf

-- | The type an op leaves for a @Bind@ to name, or 'Nothing' if it leaves
-- nothing (MS5 phase 66b).
--
-- **This is the result half of the signature table**, and 'produces' is derived
-- from it — his ruling, 2026-09-12, over keeping the two side by side. The
-- reason is a check, not tidiness: @RulesTests@ runs each op through
-- "Thena.Engine" on a fixture and asserts that a name appears in @env@ exactly
-- when @produces@ says it should, so deriving aims that existing cross-check at
-- this column. **An invariant maintained by different code from the code that
-- checks it** is the standing lesson, and a table agreeing with itself would
-- agree with itself while being wrong.
--
-- Written as a total case split rather than a list, so @-Wall@ makes every op
-- added later answer the question.
resultOf :: Op -> Maybe Ty
resultOf o = case o of
  -- 'Ask' produces through 'Thena.Engine.resumeAt', which is why the asking
  -- instruction stays at the head of @pc@ (§7.5): the destination has to still
  -- be there when the answer comes back.
  --
  -- **The kind decides the type.** The engine binds a 'VText' whichever kind
  -- was written — the kind is a hint to the frontend and nothing more — but a
  -- @name@ answer is going straight to @claim@ or @assume@, so this is where
  -- the 'TName' comes from and it costs nothing to say.
  Ask _ k      -> Just (case k of { AText -> TString; ATerm -> TString
                                  ; AName -> TName;   ARule -> TName })
  -- **A yield produces nothing.** It is not a question: control comes back
  -- because the user handed it back, not because they supplied a value.
  Yield _      -> Nothing
  -- **A block produces nothing.** Its instructions produce whatever they
  -- produce, into the block's own environment; the block itself is a body being
  -- played, and a body has no value.
  Block _      -> Nothing
  Concat _ _   -> Just TString
  -- **Its parameter and result types are inference's, but its ARITY is not**
  -- (MS5 review). A lambda's types are whatever its body makes them, which this
  -- table cannot see; how many parameters it has is written down right here. A
  -- bare variable claimed nothing at all — which is the shape @list-head@ hid
  -- in — so it says as much as it knows.
  Lambda ps _  -> Just (TFun (map TVar [1 .. length ps]) (TVar 0))
  Value _      -> Just (TVar 0)
  NameText _   -> Just TString
  NameIdent _  -> Just TIdent
  IdentTerm _  -> Just TCore
  Assume _ _   -> Just TCore  -- the variable it bound; §7.3's @?x <- claim S@
  Quantify _ _ -> Nothing     -- a hole-life op, like 'Attack' and 'IntroPi'
  Claim  _ _   -> Just TCore

  Say _        -> Nothing
  DefineData _ -> Nothing
  Certify _    -> Nothing
  Open {} -> Nothing
  LeaveOpen -> Nothing
  Reveal {} -> Nothing
  LeaveReveal -> Nothing
  PushBase {} -> Nothing
  PopBase -> Nothing
  EnterNamespace {} -> Nothing
  LeaveNamespace -> Nothing
  DeclarePrimitive {} -> Nothing
  DeclareGrammar {} -> Nothing
  DefineGlobal {} -> Nothing
  MakeData {} -> Nothing
  -- **@Core@ in and @Core@ out** — his ruling, 2026-09-12. What @core`…`@
  -- evaluates to is a term that has not been resolved yet, and the type system
  -- does not tell the two apart; giving this op an already-resolved term is a
  -- run-time failure, not a type error. See 'Thena.Instral.Type.TCore'.
  ResolveCore _ -> Just TCore
  Expose _ -> Just TCore
  PushDevelopment _ -> Nothing
  PopDevelopment -> Just TCore   -- the term the nested development built
  FreshName _  -> Just TName
  Here         -> Just TCore
  Arrow _ _    -> Just TCore
  MakeForall {} -> Just TCore
  MakeLambda {} -> Just TCore
  MakeLet {}    -> Just TCore
  ApplyTo _ _  -> Just TCore
  FreshLevel     -> Just TLevel
  LevelOf _      -> Just TLevel
  UniverseAt _   -> Just TCore
  OneLess _ -> Just TInt
  ResolveName _  -> Just TCore
  SurfaceNameOf _ -> Just TName
  SurfaceLiteralOf _ -> Just TCore
  ObjectTerm _ -> Just TSurface
  SurfaceUniverseOf _ -> Just TCore
  ArrowDomain _ -> Just TSurface
  AppFunction _ -> Just TSurface
  AppLastArgument _ -> Just TSurface
  LambdaName _ -> Just TName
  LambdaAnnotType _ -> Just TSurface
  LambdaTail _ -> Just TSurface
  LambdaBody _ -> Just TSurface
  LetName _ -> Just TName
  LetType _ -> Just TSurface
  LetValue _ -> Just TSurface
  LetBody _ -> Just TSurface
  ForallName _ -> Just TName
  ForallDomain _ -> Just TSurface
  ForallTail _ -> Just TSurface
  ArrowCodomain _ -> Just TSurface
  AscriptionType _ -> Just TSurface
  AscriptionTerm _ -> Just TSurface
  TrustedClaim _ -> Just TSurface
  TrustedBody _ -> Just TSurface
  SplitTarget _ -> Just TSurface
  SplitArmBody _ -> Just (TOption TSurface)
  SplitTail _ -> Just TSurface
  SplitArmPattern _ -> Just TPattern
  PatternHead _ -> Just TName
  PatternForName _ -> Just TPattern
  PatternArguments _ -> Just (TList TPattern)
  PatternDotTerm _ -> Just TSurface
  BinderName _ -> Just TName
  MakeTrusted {} -> Just TCore
  Goal         -> Just TCore
  InScopeAt    -> Just (TList TCore)
  Typing _     -> Just TCore
  Define _ _   -> Just TCore   -- the variable it bound, as 'Assume' and 'Claim' do
  Unify _ _    -> Nothing
  UnifyInto _ _ -> Nothing
  Reduce       -> Nothing
  Along        -> Nothing
  Into         -> Nothing
  CrossType    -> Nothing
  CrossValue   -> Nothing
  Down _       -> Nothing
  Goto _       -> Nothing   -- a move; it rewrites the cursor and yields nothing
  GotoNamed _  -> Nothing
  GotoRoot     -> Nothing
  NextGoal     -> Nothing
  Back         -> Nothing
  Play _       -> Nothing
  Attack       -> Nothing
  -- **The hole they open, handed back.** Both introduce a binder and claim a
  -- hole for what is left of the goal, and a clause that wants to work /inside/
  -- the binder it just made has no other way to reach that hole: it is not the
  -- focus, @goto@ takes a variable, and counting @along@s from the guess is the
  -- shape that stops scaling the moment a clause introduces several. @claim@,
  -- @assume@ and @define@ all answer with the variable they bound; these two
  -- minted one and threw it away, which is what made the annotated λ binder
  -- need an op of its own in an earlier attempt.
  IntroPi _    -> Just TCore
  IntroLet _   -> Just TCore
  -- **Nothing, like 'Attack'**: it changes a word and binds nothing, so there
  -- is no variable for a clause to go on with.
  Rename _     -> Nothing
  Try _        -> Nothing
  Regret       -> Nothing
  Solve        -> Nothing
  Abandon      -> Nothing
  Dispatch        -> Nothing
  -- **A call produces, as of MS5 phase 63** — whatever the clause that ran
  -- handed back with @return@. It is a value unconditionally here, because
  -- which clauses a name has is not known when ONE body is read (a rule may
  -- call itself or one below it). Inference, which holds every loaded base,
  -- answers both halves: a name nothing defines is 'Thena.Instral.Infer.Undefined'
  -- (phase 92) and a callable that returns nothing is @BindsNothing@ (66c).
  --
  -- **Its type says nothing either**, for the same reason: the variable after
  -- the arguments' is where the called rule's own result type goes, and that is
  -- phase 66c's to supply from the rule.
  Call _ as    -> Just (TVar (length as))
  Return _     -> Nothing   -- it ends a body; there is nothing after it to bind
  Some _       -> Just (TOption (TVar 0))
  None         -> Just (TOption (TVar 0))
  CaseSurvivedOp _ -> Nothing
  Prepend _ _  -> Just (TList (TVar 0))
  -- **An 'Option', not the element** — an empty list has no head, and phase 65
  -- chose to answer with 'None' rather than to fail. The table said @a@ until
  -- MS5 phase 73, which the engine cross-check could not catch: a bare variable
  -- is inhabited by every value, so the row asserted nothing.
  -- **The method holes it claimed, and how many equations each of them
  -- carries** — his ruling of 2026-10-19, MS9 phase 180.
  --
  -- The holes come back as variables, in declaration order, which is
  -- @constructors-of@'s order too — so a rule walks the two in step without
  -- either being told. **That is what makes a splitting tree possible**: a
  -- hole a rule /found/ rather than wrote can only be reached by 'Goto', which
  -- takes the variable, and this is the only op that has them. Every other
  -- op that extends the development with a hole or a binding already answers
  -- this way — 'Claim', 'Assume', 'Quantify', 'Define' — and this one
  -- answering with a bare count was the odd row in that set.
  --
  -- **The count is one number for the whole elimination**, not one per method:
  -- it is how many indices were tied, so it is the same for every method, and
  -- a list of pairs would repeat it. @specialise@ needs it and nothing else in
  -- the language can work it out — a method type is Π binders all the way
  -- down, and the binders after the equations belong to the /goal/, so
  -- counting them is wrong wherever the goal is itself a function type. So the
  -- op that states the equations is what says how many it stated.
  --
  -- A body that wants neither half discards the pair, as every rule shipped
  -- before phase 177 does.
  Eliminate _  -> Just (TPair (TList TCore) TMethodShape)
  CaseAnalyse _ -> Just (TPair (TList TCore) TMethodShape)
  EliminateFixed _ -> Just (TPair (TList TCore) TMethodShape)
  -- **The subgoal it claimed, or none** (MS9 phase 184). A conflicting
  -- equation closes the method outright and claims nothing, which is the
  -- impossible case vanishing, so there is never more than one.
    -- **The handle and the binder report, as a pair**, which is 'Eliminate'\'s
    -- own shape and for its reason: one op answers everything only it knows, and
    -- a rule takes the pair apart in a head.
  Specialise _ _ _ ->
    Just (TPair (TOption TCore)
                (TPair (TList (TPair TBinder (TOption TCore)))
                       (TList (TPair TName TCore))))
  TieRecursion _ -> Just TCore
  -- The six declaration readers (MS9 phase 176). @constructors-of@ is the
  -- first row in this table to answer with a list.
  DatatypeOf _ -> Just TName
  DatatypeParameters _ -> Just TInt
  DatatypeIndices _ -> Just TInt
  ConstructorsOf _ -> Just (TList TName)
  ConstructorDatatype _ -> Just TName
  ConstructorArguments _ -> Just (TList TName)
  ConstructorRecursiveArguments _ -> Just (TList TName)
  ApplyNext _ _ -> Just TCore  -- the spine, one argument longer
  NextArgumentName _ -> Just TName
  ExpandImplicits _ -> Just TSurface
  RecordImplicits _ -> Nothing
  AppHead _ -> Just TSurface
  AppFirstArgument _ -> Just TSurface
  AppTail _ -> Just TSurface
  ElimSpine _ -> Just TSurface -- the application an elim means
  Apply _      -> Just TCore   -- the spine it built

-- | An op's whole signature: what it takes, and what it leaves.
--
-- **The arity cannot disagree with 'operandsOf'**, because both come from
-- 'operandTypes'. That is deliberate — it was the one thing this phase could
-- have got wrong in 79 places, and making it structural is cheaper than a test
-- over a hand-written enumeration of 'Op', which is what 'Thena.RuleSyntaxTests'
-- has to do and which phase 47 caught silently not growing.
signatureOf :: Op -> Signature
signatureOf o = Signature (map snd (operandTypes o)) (resultOf o)

-- | Every name an operand reads, however deeply (MS5 phase 65).
--
-- **Needed the moment an operand stopped being a leaf.** @validate@ and the
-- head-scope check both used to pattern-match @Ref n <- …@ over a flat list,
-- which sees nothing inside a list or a pair literal — so an unbound name there
-- reached the engine instead of being refused when the base loaded.
refsIn :: Operand -> [Name]
refsIn o = case o of
  Ref n      -> [n]
  -- **A written term's @${x}@ holes are names it reads** (MS5 phase 81), and
  -- this is the same lesson one literal over: a template whose splice named
  -- nothing would otherwise reach the engine instead of being refused when the
  -- base loaded.
  -- **Every splice, term and name alike** (MS5 phase 88 widened 'splicesIn').
  -- So an unfilled name splice is a load-time scope error exactly as an
  -- unfilled term one is — 'Thena.Rules.validate' sees both as references.
  Lit (VRaw raw) -> splicesIn raw
  Lit _      -> []
  ListOf os  -> concatMap refsIn os
  PairOf a b -> refsIn a ++ refsIn b
  -- An object region's splices are names it reads, for the reason above.
  ObjectRegion _ _ bits -> concatMap refsIn [ o' | RegionSplice o' <- bits ]

-- | Every operand an op reads, in the order it is written, **each with the type
-- the op wants there** (MS5 phase 66b).
--
-- **Here rather than in "Thena.Rules", where it lived until phase 25c**, so
-- that the total functions over 'Op' — this, 'resultOf' and 'opKeyword' — are
-- one place and a new constructor answers all of them at once. It moved because
-- 'Thena.Render.renderOp' needs it: that function kept a second spelling table
-- beside 'opKeyword', the two drifted at phase 23b, and deleting the duplicate
-- is what stops it happening again.
--
-- **It carries the types so that 'operandsOf' and 'signatureOf' cannot come
-- apart.** Two case splits would have had to agree about arity in 79 places;
-- one cannot disagree with itself.
--
-- **It takes the 'Op' and not a tag**, which is what dissolves the three
-- awkward shapes: 'IntroPi' has one operand or none, and 'Call' and 'MakeData'
-- have as many as were written. A signature over constructors would have needed
-- optional and variadic forms; a signature over values needs neither.
--
-- A total case split, so @-Wall@ makes a new op say what it reads.
operandTypes :: Op -> [(Operand, Ty)]
operandTypes o = case o of
  Yield a      -> [(a, TString)]
  -- **A block reads no operand.** It is written down, not computed, so there is
  -- nothing here for a rule to have bound — see 'Block'.
  Block _      -> []
  Assume a b   -> [(a, TName), (b, TCore)]
  Quantify a b -> [(a, TName), (b, TCore)]
  Claim  a b   -> [(a, TName), (b, TCore)]
  Ask    a _   -> [(a, TString)]
  Say    a     -> [(a, TString)]
  Concat a b   -> [(a, TString), (b, TString)]
  Value a      -> [(a, TVar 0)]
  Lambda _ _   -> []
  NameText a   -> [(a, TName)]
  NameIdent a  -> [(a, TName)]
  Unify  a b   -> [(a, TCore), (b, TCore)]
  UnifyInto a b -> [(a, TCore), (b, TCore)]
  Try    a     -> [(a, TCore)]
  Certify a    -> [(a, TCore)]
  Open _ -> []
  LeaveOpen -> []
  Reveal _ -> []
  LeaveReveal -> []
  PushBase _ -> []
  PopBase -> []
  EnterNamespace a -> [(a, TName)]
  LeaveNamespace -> []
  DeclarePrimitive a b -> [(a, TName), (b, TCore)]
  DeclareGrammar _ -> []
  DefineGlobal _ a b c -> [(a, TName), (b, TCore), (c, TCore)]
  -- The datatype's own type first, then one per constructor — all core, all
  -- elaborated by the time they get here.
  MakeData _ _ _ _ as -> [(a, TCore) | a <- as]
  ResolveCore a -> [(a, TCore)]
  Expose a -> [(a, TCore)]
  PushDevelopment a -> [(a, TCore)]
  PopDevelopment -> []
  FreshName a  -> [(a, TName)]
  Here         -> []
  Arrow a b    -> [(a, TCore), (b, TCore)]
  -- **The identifier comes first and carries the token**, so the three
  -- binder builders read in the order their binders are written.
  MakeForall x d b -> [(x, TIdent), (d, TCore), (b, TCore)]
  MakeLambda x d b -> [(x, TIdent), (d, TCore), (b, TCore)]
  MakeLet x v t b  -> [(x, TIdent), (v, TCore), (t, TCore), (b, TCore)]
  ApplyTo a b  -> [(a, TCore), (b, TCore)]
  FreshLevel     -> []
  LevelOf a      -> [(a, TInt)]
  UniverseAt a   -> [(a, TLevel)]
  OneLess a -> [(a, TInt)]
  ResolveName x  -> [(x, TName)]
  IdentTerm x    -> [(x, TIdent)]
  SurfaceNameOf x -> [(x, TSurface)]
  SurfaceLiteralOf x -> [(x, TSurface)]
  ObjectTerm x -> [(x, TSurface)]
  SurfaceUniverseOf x -> [(x, TSurface)]
  ArrowDomain x -> [(x, TSurface)]
  AppFunction x -> [(x, TSurface)]
  AppLastArgument x -> [(x, TSurface)]
  LambdaName x -> [(x, TSurface)]
  LambdaAnnotType x -> [(x, TSurface)]
  LambdaTail x -> [(x, TSurface)]
  LambdaBody x -> [(x, TSurface)]
  LetName x -> [(x, TSurface)]
  LetType x -> [(x, TSurface)]
  LetValue x -> [(x, TSurface)]
  LetBody x -> [(x, TSurface)]
  ForallName x -> [(x, TSurface)]
  ForallDomain x -> [(x, TSurface)]
  ForallTail x -> [(x, TSurface)]
  Play x -> [(x, TSurface)]
  ArrowCodomain x -> [(x, TSurface)]
  AscriptionType x -> [(x, TSurface)]
  AscriptionTerm x -> [(x, TSurface)]
  TrustedClaim x -> [(x, TSurface)]
  TrustedBody x -> [(x, TSurface)]
  SplitTarget x -> [(x, TSurface)]
  SplitArmBody x -> [(x, TSurface)]
  SplitTail x -> [(x, TSurface)]
  SplitArmPattern x -> [(x, TSurface)]
  PatternHead x -> [(x, TPattern)]
  PatternForName x -> [(x, TName)]
  PatternArguments x -> [(x, TPattern)]
  PatternDotTerm x -> [(x, TPattern)]
  BinderName x -> [(x, TBinder)]
  MakeTrusted a b c -> [(a, TCore), (b, TCore), (c, TCore)]
  Goal         -> []
  InScopeAt    -> []
  Typing a     -> [(a, TCore)]
  Define a b   -> [(a, TName), (b, TCore)]
  Eliminate a  -> [(a, TCore)]
  CaseAnalyse a -> [(a, TCore)]
  EliminateFixed a -> [(a, TCore)]
  Specialise c h gk ->
    [(c, TName), (h, TList TName), (gk, TMethodShape)]
  TieRecursion t -> [(t, TCore)]
  -- @datatype-of@ reads a type; the other five read a declared name.
  DatatypeOf a -> [(a, TCore)]
  DatatypeParameters a -> [(a, TName)]
  DatatypeIndices a -> [(a, TName)]
  ConstructorsOf a -> [(a, TName)]
  ConstructorDatatype a -> [(a, TName)]
  ConstructorArguments a -> [(a, TName)]
  ConstructorRecursiveArguments a -> [(a, TName)]
  -- The spine, and the name to claim the next domain hole under.
  ApplyNext f x -> [(f, TCore), (x, TName)]
  NextArgumentName f -> [(f, TCore)]
  ExpandImplicits a -> [(a, TSurface)]
  RecordImplicits a -> [(a, TSurface)]
  AppHead a    -> [(a, TSurface)]
  AppFirstArgument a -> [(a, TSurface)]
  AppTail a    -> [(a, TSurface)]
  ElimSpine a  -> [(a, TSurface)]
  Apply a      -> [(a, TCore)]
  -- **A call's arguments say nothing about their types here** — one fresh
  -- scheme variable each, and 'resultOf' takes the one after them. The rule's
  -- own signature is what constrains them, and that is phase 66c's.
  Call _ as    -> zip as (map TVar [0 ..])
  Return a     -> [(a, TVar 0)]
  Some a       -> [(a, TVar 0)]
  None         -> []
  CaseSurvivedOp a -> [(a, TCore)]
  Prepend a b  -> [(a, TVar 0), (b, TList (TVar 0))]
  Dispatch        -> []
  DefineData _ -> []
  Along        -> []
  Into         -> []
  CrossType    -> []
  CrossValue   -> []
  Down _       -> []
  Goto a       -> [(a, TCore)]
  GotoNamed a  -> [(a, TName)]
  GotoRoot     -> []
  NextGoal     -> []
  Back         -> []
  Reduce       -> []
  Attack       -> []
  -- **The one argument is an identifier and not a name** (MS12 phase 353), his
  -- ruling of 2026-11-25: a token that came with the word is adopted, and a
  -- word on its own means mint one. A written literal stands here; a 'TName'
  -- variable is converted with @name-ident@.
  IntroPi m    -> maybe [] (\x -> [(x, TIdent)]) m
  IntroLet m   -> maybe [] (\x -> [(x, TIdent)]) m
  Rename x     -> [(x, TName)]
  Regret       -> []
  Solve        -> []
  Abandon      -> []

-- | Every operand an op reads, in the order it is written.
operandsOf :: Op -> [Operand]
operandsOf = map fst . operandTypes

-- --------------------------------------------------------------------------
-- Rules (§8)
-- --------------------------------------------------------------------------

-- | A rule is a head and a body: a list of shape questions that must all pass,
-- and a procedure (§8).
--
-- **It lives here rather than in "Thena.Rules"** — decided by the user
-- 2026-08-23, @AGENDA.md@ item 25. 'Value'\'s 'VRule' case needs 'Rule' and a
-- rule's body is @[Instr]@, so the two modules would each need the other;
-- §7.2's own \"rules are values\" is the argument for which way to break it.
-- "Thena.Rules" keeps the engine — 'Thena.Rules.RuleBase',
-- 'Thena.Rules.RuleIter', 'Thena.Rules.matches', 'Thena.Rules.validate'.
--
-- **A tactic is a rule**, and that is the whole point (§8): the match list the
-- user sees must contain @intro@ beside an elaborate search strategy without
-- fragmenting by implementation category.
data Rule = Rule
  { ruleName   :: GlobalName
  , ruleParams :: [Pattern]
    -- ^ matched by @Call@; what they bind lands in the body's own 'Env'
    -- (MS5 phase 82 — they were @['Name']@ until patterns arrived).
  , ruleFocus  :: Maybe ComponentP
    -- ^ __the focus as a pattern__ — what @at@ was written with (MS12 phase
    -- 358, @~9j34x@; his framing of 2026-09-14).
    --
    -- **'Nothing' is a clause that asks nothing about the focus** and matches
    -- at any of them, which is what every clause written before this phase
    -- does.
    --
    -- **It is part of the head and it BINDS**, which is why it is not a
    -- 'Test': a test answers yes or no, and @at ? x : core\`∀ (${y} : ${T}) -> ${E}\`@
    -- names four things the body then uses. 'Thena.Instral.Ops.matchFocus' is
    -- the matcher and 'Thena.Rules.clauses' runs it between the parameters and
    -- the tests, so a test may read what the focus bound.
  , ruleHead   :: [Test]   -- ^ all must pass
  , ruleBody   :: [Instr]
  , ruleOrigin :: Maybe Origin
    -- ^ __where this clause was written__ (MS12 phase 342, his direction of
    -- 2026-11-23: /"perhaps clauses should carry data for where they come
    -- from"/).
    --
    -- **A clause and not a rule**, which is the whole point: a 'Rule' value /is/
    -- one clause, so two clauses written under one name are two values with two
    -- origins, and where each sits in its file is the only thing that always
    -- tells them apart. @:choices@ names a row by its rule, so a fork between
    -- clauses of one name printed that name twice and said nothing more
    -- (@~mhz7j@).
    --
    -- **'Nothing' is a clause that is in no file** — the synthetic @entry@ and
    -- @do@ rules a typed line is wrapped in, and anything a caller builds by
    -- hand. The same meaning 'Thena.View.Failure.stopViewAt' gives it for a
    -- declaration, and for the same reason.
  , ruleWrittenAt :: [Pos]
    -- ^ __where each of the clause's written instructions begins__ (MS12 phase
    -- 349, @~8w6qw@), in writing order, in the file 'ruleOrigin' names.
    --
    -- **A fault inside a body says /instruction 2/ and that is not a line in a
    -- file.** His ask of 2026-11-24 is that a refusal name a place a terminal
    -- can open; a clause's own origin reaches the rule and not the mistake
    -- inside it, so the position of each written statement is kept beside it.
    -- 'Thena.Rules.faultAt' is what turns an index into a place and is the only
    -- thing that reads this.
    --
    -- **Indexed by WRITTEN position, which is not the position in 'ruleBody'** —
    -- a nested call is lifted into a binding in front of the instruction that
    -- wanted it, and an annotation is folded into the binding under it.
    -- 'Thena.Rules.writtenPositions' is the map from one to the other and
    -- already existed, for the index.
    --
    -- **Empty is a clause whose instructions are in no file**, which is what
    -- 'ruleOrigin' being 'Nothing' means: the synthetic @entry@ and @do@ rules,
    -- a block written inside a surface region, and anything a caller builds by
    -- hand.
  }
  deriving (Eq, Show)

-- | __Where a clause was written__ (MS12 phase 342).
--
-- **The path is on the clause and not looked up from the base**, which is the
-- one decision here. A base knows its own file ('Thena.Rules.basePath'), so the
-- path could have been found by searching the loaded bases for the rule — but a
-- choice point hands out clauses, not bases, and two bases may hold a rule of
-- the same name, so the search can answer the wrong file. A clause that carries
-- its own origin cannot.
--
-- **'Thena.Syntax.Lexer.Pos' and not a second position type.** A line and a
-- column already mean one thing in this project; 'Thena.View.Failure.stopViewAt'
-- carries the same type for a declaration, and a frontend that can already turn
-- one into a place to go needs no second shape to learn.
data Origin = Origin
  { originPath :: FilePath
  , originAt   :: Pos
    -- ^ **Where the clause begins**, for a function as for a rule: the name's
    -- line and column, and the @rule@ keyword's where there is one. A function
    -- carried its @=@'s position until MS12 phase 344 (@~5n7tz@);
    -- 'Thena.Instral.Concrete.RawFunction' says what it was and why.
  }
  deriving (Eq, Show)

-- | __Match a run of things left to right, threading the name counter__ (MS12)
-- and concatenating what each one bound.
--
-- **Left to right, and not @zipWithM@ over 'Maybe' as these were written until
-- MS12**: the counter one match ends at is the counter the next one begins at,
-- so the order is part of the answer rather than an accident of the combinator.
-- A match that fails takes its counter with it, which is right — a pattern that
-- minted and then did not match bound nothing anywhere, so the tokens it drew
-- are free again.
threading :: (Int -> x -> Maybe (Env, Int)) -> Int -> [x] -> Maybe (Env, Int)
threading f = go
  where
    go k []       = Just ([], k)
    go k (x : xs) = do
      (bs, k1)  <- f k x
      (bs', k2) <- go k1 xs
      pure (bs ++ bs', k2)

-- | Match one pattern against one value, answering the bindings it made **and
-- where the name counter stands afterwards** (MS12).
--
-- **A pattern matches AS WRITTEN** — §3, his observation, and it is the line
-- that keeps this function small: nothing here reduces, normalises or coerces.
-- @3@ matches 'VInt' @3@ and nothing else.
--
-- **Why a counter goes through a matcher** (§8). A pattern over a core term
-- opens a binder, and opening one mints a token — so matching stops being a
-- function of its inputs alone and every path that matches has to say where the
-- counter got to. **No pattern mints yet**: every case here answers the counter
-- it was handed, and the threading is what the binder patterns will need
-- already in place rather than a signature change spread over the engine later.
-- Nothing is put in the context and no line is added to the proof term by a
-- match; @intro@ is what makes such a variable real, and it adopts the token it
-- is handed.
matchPattern :: GlobalEnv -> Int -> Pattern -> Value -> Maybe (Env, Int)
matchPattern env k0 pt v = case (pt, v) of
  (PVar n, _)              -> Just ([(n, v)], k0)
  (PWild, _)               -> none
  (PInt i,  VInt j)  | i == j -> none
  (PChar c, VChar d) | c == d -> none
  (PBool b, VBool c) | b == c -> none
  (PText t, VText u) | t == u -> none
  -- **A written @\"…\"@ matches a name by its dotted form** (MS10), which is
  -- the pattern side of a literal being accepted where a name is wanted: a
  -- pattern is the only place a rule can take a name apart, and refusing one
  -- here would mean a clause could test a name's spelling in a @when@ and not
  -- in a @case@.
  (PText t, VName g) | t == nameDotted g -> none
  -- **…and an identifier by its word** (MS12 phase 353), for that same reason
  -- and with the token ignored: a written literal is a word and nothing more,
  -- so it says nothing about which binder this is. Without this case a clause
  -- written @rule f "a" :- …@ over an 'Thena.Instral.Type.TIdent' parameter
  -- would type-check — a text literal stands at that type since 2026-11-25 —
  -- and then never fire.
  (PText t, VIdent (Identifier (Ident w) _)) | t == w -> none
  (PPair a b, VPair x y)   -> do
    (as, k1) <- matchPattern' k0 a x
    (bs, k2) <- matchPattern' k1 b y
    pure (as ++ bs, k2)
  (PSome a, VOption (Just x)) -> matchPattern' k0 a x
  (PNone,   VOption Nothing)  -> none
  (PList ps mt, VList xs)  -> list k0 ps mt xs
  -- **An object term, matched against the 'Core' it denotes** (MS6 phase
  -- 104c). See 'matchSkeleton' for the reduction rule, which is the whole of
  -- what is interesting here.
  (PObject sk, VTerm t)    -> matchSkeleton env k0 sk t
  -- **A core term, matched against itself** (MS12 phase 352, @~9j34x@). The
  -- reduction rule is 'matchSkeleton'\'s and is stated once there.
  (PCore cp, VTerm t)      -> matchCore env k0 cp t
  _                        -> Nothing
  where
    none = Just ([], k0)
    matchPattern' k = matchPattern env k
    -- A closed pattern must exhaust the list; an open one binds the remainder,
    -- and the remainder is itself matched, which is what makes @[a, ...[]]@ the
    -- long way of saying one element.
    list k [] Nothing   []   = Just ([], k)
    list _ [] Nothing   _    = Nothing
    list k [] (Just t)  rest = matchPattern' k t (VList rest)
    list _ _  _         []   = Nothing
    list k (q : qs) mt' (x : rest) = do
      (as, k1) <- matchPattern' k q x
      (bs, k2) <- list k1 qs mt' rest
      pure (as ++ bs, k2)

-- | Match a call's arguments against a clause's parameters (MS5 phase 82).
--
-- **This is the one matcher**, and having exactly one is what the design
-- conversation turned on: 'Thena.Rules.clauses' calls it to /filter/ and
-- 'Thena.Engine.seedFor' calls it to /bind/, so the clause that is chosen and
-- the environment it runs in cannot disagree. Before patterns those two were
-- both @zip (ruleParams r) vs@ and agreeing was free; they are not free now.
--
-- **Arity is part of matching**, which is why this answers 'Nothing' rather
-- than being paired with a length test: a name may carry a one-argument clause
-- and a two-argument one, and each call picks its own ('Thena.Rules.clauses').
matchClause :: GlobalEnv -> Int -> Rule -> [Value] -> Maybe (Env, Int)
matchClause env k r = matchPatterns env k (ruleParams r)

-- | __Match a clause\'s whole head__ — its parameters, then its focus pattern
-- (MS12 phase 358, @~9j34x@).
--
-- **One function so that the chooser and the binder cannot disagree**, which is
-- 'matchClause'\'s own argument one piece larger: 'Thena.Rules.clauses' calls
-- this to filter and 'Thena.Rules.remade' calls it to bind, and a focus pattern
-- that opens a binder mints, so two runs of it answer two environments.
--
-- **The parameters are matched first and the focus second**, which is the order
-- they are written in, and the environments are concatenated — so a test may
-- read what either bound ('Thena.Rules.clauses' passes the whole thing to
-- 'Thena.Rules.holds').
matchHead
  :: GlobalEnv -> Int -> Cursor -> Rule -> [Value] -> Maybe (Env, Int)
matchHead env k cur r vs = do
  (bound, k1) <- matchClause env k r vs
  (focused, k2) <- matchFocus env k1 cur (ruleFocus r)
  pure (bound ++ focused, k2)

-- | __Match the focus against a clause\'s @at@ pattern__ (MS12 phase 358).
--
-- **A clause that wrote no @at@ matches every focus and binds nothing**, and
-- that is not a special case: it is what matching no pattern against anything
-- answers.
--
-- **A component pattern matches a COMPONENT and nothing else**, so a focus
-- standing on a constraint or inside a term fails every one of the five forms.
-- A constraint binds nothing and is not a component (@spec\/machine.md@ §3.3),
-- and a focus inside a term is a position in a term rather than a binding, so
-- there is nothing for any of the five to be about.
--
-- **The binder position is matched against the component\'s own identity** —
-- its word and its variable, as the 'Identifier' of @~gr236@ — so a word read
-- off the focus carries the token that says /this binder/, and an op that takes
-- one can be handed it directly.
matchFocus
  :: GlobalEnv -> Int -> Cursor -> Maybe ComponentP -> Maybe (Env, Int)
matchFocus _   k _   Nothing   = Just ([], k)
matchFocus env k cur (Just cp) = case focus cur of
  OnComponent c -> component c
  _             -> Nothing
  where
    -- The component's identity as a value: the word it prints and the variable
    -- it is. **Always a 'Just'** — a component in a development has been opened
    -- at a real variable, which is the difference between this and a word a
    -- @core\`…\`@ pattern took off a binder it opened itself.
    ident x i = VIdent (Identifier i (Just x))

    -- The identity of whichever of the five it is — all five carry one.
    identOf c = case c of
      Component.Assume   x i   _ -> ident x i
      Component.Define   x i _ _ -> ident x i
      Component.Claim    x i   _ -> ident x i
      Component.Guess    x i _ _ -> ident x i
      Component.Quantify x i   _ -> ident x i

    run ps = matchPatterns env k (map snd (componentPSlots cp)) ps

    component c = case (cp, c) of
      -- **The one form that does not name a shape** (MS12 phase 363,
      -- @~9m27n@): every component has an identity, so this binds it and asks
      -- nothing else. 'componentPSlots' is what says there is one position,
      -- so the run below needs no case of its own beyond the value.
      (CompAny      {}, _)                          -> run [identOf c]
      (CompAssume   {}, Component.Assume   x i   t) -> run [ident x i, VTerm t]
      (CompDefine   {}, Component.Define   x i v t) -> run [ident x i, VTerm v, VTerm t]
      (CompClaim    {}, Component.Claim    x i   t) -> run [ident x i, VTerm t]
      (CompGuess    {}, Component.Guess    x i _ t) -> run [ident x i, VTerm t]
      (CompQuantify {}, Component.Quantify x i   t) -> run [ident x i, VTerm t]
      _                                             -> Nothing

-- | Match a run of patterns against a run of values (MS5 phase 82).
--
-- **What a clause and a closure share.** A lambda is an anonymous rule with one
-- clause, so applying one is this and applying a rule\'s clause is
-- 'matchClause', which is this with the patterns read off the rule.
--
-- **Arity is part of matching**, which is why this answers 'Nothing' rather
-- than being paired with a length test: a name may carry a one-argument clause
-- and a two-argument one, and each call picks its own ('Thena.Rules.clauses').
matchPatterns :: GlobalEnv -> Int -> [Pattern] -> [Value] -> Maybe (Env, Int)
matchPatterns env k ps vs
  | length ps /= length vs = Nothing
  | otherwise =
      threading (\k' (p, x) -> matchPattern env k' p x) k (zip ps vs)

-- | Match an object term's shape against a 'Core' (MS6 phase 104c).
--
-- **A term is tried as it is written, and then reduced and tried again** —
-- his rule, 2026-09-20, and it is one rule for every pattern rather than a
-- special case for object terms. It is what makes a pattern match the term
-- elaboration actually produced, which is a chain of @let@s under a wrapper,
-- while leaving a pattern that /wants/ an unreduced shape able to see it,
-- because the unreduced attempt comes first.
--
-- **So it is strictly more permissive than matching as written**, and the
-- consequence @discussion\/pattern-matching.md@ §3 records — that a Core
-- pattern will not match where @goal-type-is-pi@ does — goes away: under this
-- rule it does.
--
-- Reduction is weak head normal form, so it exposes one level; the recursion
-- does the rest as it descends.
matchSkeleton :: GlobalEnv -> Int -> Skeleton Pattern -> Core -> Maybe (Env, Int)
matchSkeleton env k sk t = case here t of
  Just bs -> Just bs
  -- **The second attempt begins from the counter the first was handed**, not
  -- from wherever the first got to: an attempt that failed bound nothing, so
  -- the tokens it drew were never anybody's. That falls out of 'Maybe' here
  -- rather than being arranged.
  Nothing -> here (whnf env [] t)
  where
    here term = case sk of
      SHole AtTerm p          -> matchPattern env k p (VTerm term)
      SHole (AtPrimitive _) p -> case term of
        Primitive l -> matchPattern env k p (primitiveValue l)
        _           -> Nothing
      SLit l -> case term of
        Primitive l' | l == l' -> Just ([], k)
        _                      -> Nothing
      -- **'Thena.Tactics.Eliminate.spineOf' and not a copy of it** (MS12 phase
      -- 352): a saturated former is a 'Canonical' and a written one is nested
      -- 'App's over a 'Global', and the one walk reads both — plus the
      -- 'Canonical' with further arguments applied, which the copy that used to
      -- stand here did not. **The levels are ignored here**, and the object
      -- language is why: an object term's constructors are generated at one
      -- level, so a skeleton has no level position to compare.
      SNode nm kids -> case spineOf term of
        Just (nm', _, args)
          | nm == nm', length args == length kids ->
              threading (\k' (sk', a) -> matchSkeleton env k' sk' a) k
                        (zip kids args)
        _ -> Nothing

-- | Match a core term's shape against a 'Core' (MS12 phase 352, @~9j34x@).
--
-- **The same two attempts 'matchSkeleton' makes, and for the same reason** —
-- his rule of 2026-09-20, that a term is tried as it is written and then
-- reduced and tried again. It is one rule for every pattern, so a core pattern
-- gets it rather than a rule of its own, and the counter the second attempt
-- begins from is the one the first was handed.
--
-- **A BINDER IS WHERE THIS MINTS** (MS12 phase 355), and it is the only place:
-- opening a scope needs a variable to open it at, so the counter the matchers
-- have threaded since MS12 phase 351 is finally spent. Nothing is put in the
-- context and no line is added to the proof term — @spec\/machine.md@ §8, /a
-- deconstruction form is never a proof step/ — so the variable is not yet real,
-- and @intro@ adopting the token is what makes it so.
--
-- **A token this mints can be handed out twice and that is answered** —
-- @~thwhg@, his ruling of 2026-11-26: an alternative is matched again from the
-- counter as it stands when it is taken (§7.6), so an abandoned branch's spent
-- tokens are never re-drawn.
matchCore :: GlobalEnv -> Int -> CoreP Pattern -> Core -> Maybe (Env, Int)
matchCore env k cp t = case here t of
  Just bs -> Just bs
  Nothing -> here (whnf env [] t)
  where
    here term = case cp of
      -- **A hole takes the term it stands at**, whatever it is: a @${x}@ is the
      -- only binding marker, and what fills one is a 'VTerm'.
      CPHole p -> matchPattern env k p (VTerm term)
      CPLit l  -> case term of
        Primitive l' | l == l' -> ok
        _                      -> Nothing
      -- **A level is compared whole** (§8, /nothing matches inside a level
      -- expression/), and 'Thena.Core.Level' equality is equality of normal
      -- forms — so @Type₀@ matches @max 0 0@ as it should.
      CPUniverse n -> case term of
        Universe l | l == levelOfNat n -> ok
        _                              -> Nothing
      CPTrusted c a b -> case term of
        -- **All three fields**, the derived @actual@ included: a pattern may
        -- stand at it, which is what makes the obligation readable from a rule.
        Trusted c' a' b' -> run [(c, c'), (a, a'), (b, b')]
        _                -> Nothing
      -- **A binder is opened to be matched**, which is what makes this the one
      -- form that mints: the token goes into the 'Identifier' the binder
      -- position binds and the body is opened at it, so @${E}@ holds an
      -- ordinary term with a free variable where the binder's occurrences were.
      CPPi x d b -> case term of
        Term.Pi j dom cod  -> under j x [(d, dom)] b cod
        _                  -> Nothing
      CPLam x d b -> case term of
        Term.Lam j dom cod -> under j x [(d, dom)] b cod
        _                  -> Nothing
      CPLet x v ty b -> case term of
        Term.Let j val sty cod -> under j x [(v, val), (ty, sty)] b cod
        _                      -> Nothing
      CPEliminate d ls ps m ms is tg -> case term of
        Term.Eliminate d' ls' ps' m' ms' is' tg'
          | d == d'
          , length ps == length ps'
          , length ms == length ms'
          , length is == length is'
          , Just (b0, k1) <- levels k ls ls' ->
              first (b0 ++) <$>
                runFrom k1 (zip ps ps' ++ [(m, m')] ++ zip ms ms'
                              ++ zip is is' ++ [(tg, tg')])
        _ -> Nothing
      -- **A word and an application are one case**, because a constructor
      -- application has two spellings and the head is where the name is: the
      -- pattern's spine is flattened and so is the term's, which is the line
      -- 'spineOf' draws for 'matchSkeleton' one language up.
      CPName {} -> applied
      CPApp {}  -> applied
      where
        ok = Just ([], k)
        run = runFrom k

        -- **The counter is a parameter of this and not closed over**, because
        -- a level argument is matched before the sub-terms are and may itself
        -- have minted (MS12 phase 361).
        runFrom = threading (\k' (q, u) -> matchCore env k' q u)

        -- **A LEVEL ARGUMENT IS MATCHED, NOT ONLY COMPARED** (MS12 phase 361,
        -- @~bkrvn@). A numeral is compared whole — 'Thena.Core.Level' equality
        -- is equality of normal forms, so @{0}@ matches @max 0 0@ — and a
        -- position takes the level it stands at, whatever it is: a join and a
        -- rigid parameter are exactly the levels a rule cannot write down, and
        -- taking one whole is what @~bkrvn@ was about. Nothing matches
        -- /inside/ a level expression (@spec\/machine.md@ §8).
        levels k' ls ls'
          | length ls /= length ls' = Nothing
          | otherwise = threading one k' (zip ls ls')
          where
            one k'' (l, lv) = case l of
              LPNat n  | lv == levelOfNat n -> Just ([], k'')
                       | otherwise          -> Nothing
              LPHole p -> matchPattern env k'' p (VLevel lv)

        -- **Mint, bind the binder, then the sub-terms left to right** — the
        -- order 'Thena.Instral.Pattern.corePSlots' reports, so what a hole
        -- binds and what the type checker said it takes cannot disagree.
        --
        -- **The token is minted whether or not the pattern names it.** Opening
        -- the scope is what needs it, and an arrow — a @∀@ with a 'PWild'
        -- binder — opens one like any other.
        under j x before body cod =
          let (y, k1) = Term.fresh k
           in do (b0, k2) <- matchPattern env k1 x (VIdent (Identifier j (Just y)))
                 (b1, k3) <- runFrom k2 before
                 (b2, k4) <- matchCore env k3 body (Term.open y cod)
                 Just (b0 ++ b1 ++ b2, k4)

        -- **A pattern whose head is a hole is matched node by node**, not
        -- through the spine: @${f} ${a}@ against @App (App g x) y@ binds @f@ to
        -- @App g x@, and flattening both sides would have asked for two
        -- arguments where one was written.
        applied = case (corePSpine cp, term) of
          ((CPHole {}, _), _) -> structural
          ((CPName g ls, args), _) -> case spineOf term of
            Just (g', ls', args')
              | g == g', length args == length args'
              , Just (b0, k1) <- levels k ls ls' ->
                  first (b0 ++) <$> runFrom k1 (zip args args')
            -- A written word that the term does not head may still be an
            -- ordinary application underneath, which @structural@ is what
            -- reads; a bare word with no arguments has nothing to try.
            _ -> structural
          _ -> structural

        structural = case (cp, term) of
          (CPApp f a, App x y) -> run [(f, x), (a, y)]
          _                    -> Nothing

-- | A core pattern's application spine: its head, and the arguments written
-- after it (MS12 phase 352).
corePSpine :: CoreP a -> (CoreP a, [CoreP a])
corePSpine = go []
  where
    go acc cp = case cp of
      CPApp f a -> go (a : acc) f
      _         -> (cp, acc)

-- | A @Core@ literal as the @instral@ value a hole at a token class binds.
primitiveValue :: Literal -> Value
primitiveValue l = case l of
  LString x -> VText x
  LChar c   -> VChar c
  LInt k    -> VInt (fromInteger k)
  LRegex r  -> VText r

-- | A shallow shape question — **a small closed set, and there is no pattern
-- language** (§8, DECIDED 2026-08-20).
--
-- The body pulls things apart with ordinary instructions; a head only asks
-- whether the rule is worth trying. §8 states the cost once: a rule needing a
-- deeper condition matches, runs and fails in its body, so the match list can
-- offer something that will not work. Prolog has exactly this.
--
-- Phase 15 defines the four its rule base asks, and no more (§12 invariant 5);
-- phase 17b adds a fifth when @Dispatch@ carries a hint, and phase 41 removes it
-- again with the hint itself.
--
-- == A test may ask about an argument — MS4 phase 47
--
-- 'SurfaceIsName' is the first test that takes one, and it is a **new shape in
-- the head language** rather than only a new test: every other asks about the
-- focus, which the machine is standing at, where this asks about a value the
-- caller supplied. 'Thena.Rules.holds' therefore takes the environment binding
-- a clause's parameters to a call's arguments, and 'Thena.Rules.validate'
-- refuses a head naming anything that is not one of them.
--
-- **The operand is not restricted to a 'Ref'.** A head is written in the same
-- operand language a body is, so a literal is accepted where a parameter name
-- is — for the reason §8 gives about string literals, that a grammar policing
-- operand kinds would be the rule language's type system in the wrong place
-- (@ms2\/CLOSEOUT.md@ 4b, deferred at his direction 2026-09-03).
-- **THERE ARE NO FOCUS TESTS LEFT** (MS12 phase 363, @~9m27n@). @at@ asks all
-- four questions they asked — @at ? _ : _@, @at ? _ ≐ _ : _@, @at _ = _ : _@
-- and, since his ruling of 2026-11-27, @at _@ for /any/ component, which is the
-- one @focus-is-component@ held on for. **Every test here is a question about a
-- term the clause was handed**, and that is now the whole of what a test is.
data Test
  = GoalTypeIsPi    -- ^ the focused component's type whnfs to a Π
  | GoalTypeIsLet   -- ^ … or to a @let@, which is table 2.8's other intro
  | SurfaceIsName Operand
    -- ^ the operand is a surface term whose focus is a name (MS4 phase 47)
    --
    -- **The twelve below complete the set** (MS4 phase 49) — one per 'Surface'
    -- constructor, so every clause of @elaborate@ can say which node it is for
    -- and **no two heads can match the same term**. His ruling, 2026-09-03:
    -- /"those head-predicates can be useful in the future. And what's more —
    -- adding them is not payed in design. They are not a design decision. If we
    -- never use them after MS4, we just drop them during a cleanup refactor."/
  | SurfaceIsLiteral Operand       -- ^ @"ab"@, @'c'@, @3@ (MS6 phase 97c)
  | SurfaceIsObject Operand
    -- ^ @LC\`( \955 x : \953 . x )\`@ — a tagged term literal (MS6 phase 104)
  | SurfaceIsUniverse Operand      -- ^ @Typeₙ@
  | SurfaceIsUniverseOpen Operand  -- ^ a bare @Type@
  | SurfaceIsPlaceholder Operand   -- ^ @_@
  | SurfaceIsHole Operand          -- ^ @?foo@
  | SurfaceIsApp Operand           -- ^ a spine
  | SurfaceIsLambda Operand        -- ^ @\ x -> b@
  | SurfaceIsForall Operand        -- ^ @∀ (x : A) -> B@
  | SurfaceIsArrow Operand         -- ^ @A -> B@
  | SurfaceIsLet Operand           -- ^ @let x = v in b@
  | SurfaceIsAscription Operand    -- ^ @e : T@
  | SurfaceIsTrusted Operand       -- ^ @trusted T e@ (MS8 phase 150)
  | SurfaceIsElim Operand          -- ^ @elim D … t@
  | SurfaceIsDo Operand            -- ^ @do { … }@
  | SurfaceIsSplit Operand
    -- ^ @induction t of { … }@ or @case t of { … }@ (MS9 phase 181).
    --
    -- **One test for both words**, because they are one node; which was
    -- written is 'SplitIsInduction' / 'SplitIsCases' below. That split is
    -- 'LetIsAnnotated' / 'LetIsBare'\'s arrangement — a node's own test, and
    -- then a pair over the field two clauses have to tell apart.
  | SplitIsInduction Operand
    -- ^ … and the word was @induction@, so each method carries the inductive
    -- hypotheses of the constructor it matched
  | SplitIsCases Operand
    -- ^ … or it was @case@, so no method carries any.
    --
    -- **A third value of the field is coming** — @by ‹eliminator›@ — so these
    -- are two tests and not one boolean: a clause matching on @split-is-cases@
    -- keeps declining a @by@ it was never written for, where @not induction@
    -- would silently take it.
  | SplitHasArms Operand
    -- ^ … and it has at least one arm, so @split-arm-body@ and @split-tail@
    -- both apply
  | PatternIsName Operand
    -- ^ a pattern written as a word, with or without arguments (MS9 phase 183)
  | PatternIsWildcard Operand
    -- ^ … or written @_@.
  | PatternIsDot Operand
    -- ^ … or written @.e@, an __inaccessible pattern__ (MS9 phase 228).
    --
    -- **Three tests over a three-case type**, which is @let-is-annotated@ /
    -- @let-is-bare@'s arrangement, and the category is still documented to grow
    -- — a literal pattern is a further case — so a clause that matches on
    -- @pattern-is-name@ keeps declining what it was never written for. That is
    -- what let this one be added without touching a clause: before it, a dot
    -- reached @intro-arm-binders@ and matched nothing, which is a refusal and
    -- not a wrong answer.
  | BinderIsArgument Operand
    -- ^ a binder of a specialised method that is an argument of the constructor
    -- (MS9 phase 192), so the arm's __pattern__ names it
  | BinderIsHypothesis Operand
    -- ^ … or an induction hypothesis the method carries, so it is bound under a
    -- __freshened__ name: the argument it is about is already in the
    -- development, and shadowing it would build the proof out of the wrong
    -- variable with nothing failing
  | BinderIsCopy Operand
    -- ^ … or a copy of an ambient entry the motive generalised, so it is bound
    -- under __the ambient name itself__, shadowing the entry — which is what
    -- makes the arm's body read the refined type (MS9 phase 191).
    --
    -- **Three tests over a three-case type**, which is @pattern-is-name@ /
    -- @pattern-is-wildcard@'s arrangement one category over, and for the same
    -- reason: a clause that matches on one keeps declining a group it was never
    -- written for. The three really are three — each is bound under a name from
    -- a different place.
  | NumberIsPositive Operand
    -- ^ **a whole number is more than nought** (MS12 phase 347) —
    -- @number-is-positive n@, and the only head test in the language that asks
    -- about a number.
    --
    -- **Its complement is a pattern and not a second test.** @step ‹n›@\'s other
    -- clause is written @rule step 0 :- do@, matching the literal, which is what
    -- 'Thena.Instral.Pattern.PInt' is for; so the two clauses are disjoint and
    -- the dispatch makes no choice point between them, which is what the
    -- @let-is-annotated@ / @let-is-bare@ pairing exists to achieve.
    --
    -- **A negative count matches neither**, and that is deliberate: @step -3@ is
    -- not a number of moves, so /no rule matches/ is the honest answer rather
    -- than a silent nought.
  | SameName Operand Operand
    -- ^ two names are the same word — @same-name a b@ (MS9 phase 183).
    --
    -- **THE FIRST TEST IN THE LANGUAGE THAT IS NOT A SHAPE QUESTION ABOUT ONE
    -- OPERAND**, and it is here because a splitting tree cannot be written
    -- without it. Constructors arrive from @constructors-of@ and arms from the
    -- surface, in whatever order the user wrote them, so pairing an arm with a
    -- constructor is a comparison of two names read at run time. **Nothing
    -- catches a mispairing otherwise**: @specialise@ accepts a constructor that
    -- is not the one its hole is for, names the subgoal after it, and the kernel
    -- still calls the development valid.
    --
    -- A pattern that is written out compares already — a literal matches a
    -- 'VText' only when equal — so what is new is comparing two /read/ values.
  | DifferentName Operand Operand
    -- ^ … and its complement — @different-name a b@ (MS9 phase 184).
    --
    -- **A pair of complementary tests and not a negation**, which is what
    -- @let-is-annotated@ / @let-is-bare@ and @lambda-binds-more@ /
    -- @lambda-binds-one@ already are. **It exists so that the arm search has no
    -- choice point**: with one test and an ordering, both clauses match when
    -- the names agree, and a failure anywhere /after/ the search backtracks
    -- into it, walks on through the arms and reports the search instead of the
    -- real error. MS8 phase 170 found exactly that in the application clauses.
  | SplitHasNoArms Operand
    -- ^ … or it has none, which __is a legal split__ and is the whole of a
    -- case analysis on a datatype with no constructors. It is also what the
    -- recursion over arms stops at.
  | AppArgsAreExplicit Operand
    -- ^ a spine with no argument written in braces (MS4 phase 49d).
    --
    -- **The binary clause has no notion of plicity at all**, so it must decline
    -- a written implicit rather than take it as an ordinary argument and report
    -- a type mismatch about a term the user never meant to write explicitly.
  | AppHeadIsName Operand
    -- ^ a spine whose head is a name (MS4 phase 49d) — Brady's split, and the
    -- clause that begins with @EXPAND@.
  | AppHeadIsElim Operand
    -- ^ **a spine whose head is an @elim@** (MS4 phase 55).
    --
    -- @elim D … t@ on its own is a name-headed application already, because
    -- §3.7 generates a wrapper for the eliminator (phase 49e) and
    -- 'ElimSpine' rewrites the node into an application of it. **Applied to
    -- something more** — @elim … t (refl Term x)@, which is how a proof
    -- discharges the equation an unfriendly index carries — the head is the
    -- @elim@ node, not a name, so the binary clause took it: it claims
    -- @f : A -> B@, an /arrow/, and an eliminator\'s type is a telescope, so
    -- @A@ was left unsolved and the declaration silently produced nothing.
  | AppHeadIsTerm Operand
    -- ^ **a spine whose head is neither a name nor an @elim@** — Brady's @e a@,
    -- the head being a term that has to be elaborated in its own right
    -- (MS8 phase 170).
    --
    -- **The third positive test of the three, and it is what stops elaboration
    -- backtracking.** Until phase 170 the binary clause asked only
    -- 'AppArgsAreExplicit', so it matched every name-headed spine too and was
    -- tried whenever 'AppHeadIsName'\'s clause failed. The binary clause claims
    -- @f : A -> B@, so against a dependent head it fails on its own claim
    -- /before/ re-reaching the argument that was actually wrong, and that
    -- spurious failure was what the user got: @refl String "y"@ against
    -- @Eq String "x" "x"@ answered @A2 is not bound before A@, and an object
    -- term with a bracket missing answered @A3 is not bound before A1@ while the
    -- parse error that named the bracket was computed and thrown away.
    --
    -- With this test the three application clauses are mutually exclusive, so
    -- every clause of @elaborate@ names the node it is for and a call to
    -- @elaborate@ has nothing to choose between.
  | LambdaBindsMore Operand        -- ^ a λ whose group has a binder after the
                                   --   first (MS4 phase 49c)
  | LambdaBindsOne Operand         -- ^ … and one whose group has just the one
    -- ^ **Two positive tests, as @let@'s are**: they are how a clause that
    -- peels one binder knows whether to recurse, and the head language has no
    -- negation.
  | LambdaIsAnnotated Operand      -- ^ a λ whose first binder has a written type
  | LambdaIsBare Operand           -- ^ … and one whose first binder has none
    -- ^ **Two positive tests, as @let@\'s are**, and **on the written type and
    -- not on the plicity**: an implicit binder is bare or annotated like an
    -- explicit one, so both shapes still reach @lambda-name@\'s refusal rather
    -- than falling through to no clause at all.
  | LetIsAnnotated Operand         -- ^ a @let@ whose type was written (49b)
  | LetIsBare Operand              -- ^ … and one whose type was not
    -- **The questions @instral@ asks about its own data** (MS5 phase 65). They
    -- are head tests and not ops because a head is how a rule branches: a rule
    -- that walks a list is two clauses, one for each shape, exactly as
    -- @intro-binders@ is two clauses over a surface term. That is what makes
    -- the data usable without @if@, and without a second control structure.
  deriving (Eq, Show)



-- --------------------------------------------------------------------------
-- How an op is written (§2.4, phase 21)
-- --------------------------------------------------------------------------

-- | The word this op is written with, at the REPL and inside a rule body.
--
-- **They are the same word, and that is the whole point** — the user,
-- 2026-08-24: /"they absolutely are the same as in the REPL. That was the whole
-- point of non-colon commands — they are just statements in the instruction
-- language."/ So this is one table where phase 21 found two, and a new op gets
-- its REPL word and its rule-syntax word at once because it gets them here.
--
-- Written as a total case split for 'produces'\' reason: @-Wall@ then makes
-- every op added later say how it is spelled, rather than silently having no
-- written form. "Thena.RuleSyntaxTests" crosses it against the parser, which is
-- code of a different shape — a table checked against itself would agree with
-- itself while being wrong.
--
-- 'Down' answers with its field's word and drops the position, which is all a
-- coverage table needs; 'partOf' below is what actually reads one back.
--
-- **The seven @prim-@ words — DECIDED by the user 2026-08-25, phase 23b.** Ops
-- and rules share one namespace, and the good words belong to the /tactics/:
-- @attack@ is a rule, and an instruction called @attack@ *"would be absurd"*.
-- These seven were named after their rule counterparts by mistake, and the
-- prefix marks them for what they are — temporary machine-level primitives that
-- rules will replace. It invents no vocabulary, which matters because phase 26
-- is where the op set is actually redesigned.
--
-- 'DefineData' has a word and no written form: §3.7 keeps a declaration out of
-- a rule body, and 'Thena.Rules.validate' is what enforces that. The word is
-- here because the case split is total, not because a body may say it.
opKeyword :: Op -> String
opKeyword o = case o of
  Yield _      -> "yield"
  -- Like 'DefineData', a word with no written form of its own: a block is
  -- written @do { … }@ in the surface language and is never spelled in a rule
  -- body. The word is here because the case split is total.
  Block _      -> "do"
  Assume _ _   -> "assume"
  Quantify _ _ -> "quantify"
  Claim  _ _   -> "claim"
  Ask    _ _   -> "ask"
  Say    _     -> "say"
  Concat _ _   -> "concat"
  Value _      -> "value"
  Lambda _ _   -> "lambda"
  NameText _   -> "name-text"
  NameIdent _  -> "name-ident"
  IdentTerm _  -> "ident-term"
  Along        -> "along"
  Into         -> "into"
  CrossType    -> "cross"
  CrossValue   -> "cross"
  Down p       -> partWord p
  Goto _       -> "goto"
  GotoNamed _  -> "goto-named"
  GotoRoot     -> "goto-root"
  NextGoal     -> "next"
  Back         -> "back"
  Reduce       -> "reduce"
  Unify _ _    -> "unify"
  UnifyInto _ _ -> "unify-into"
  DefineData _ -> "data"
  Attack       -> "prim-attack"
  IntroPi _    -> "prim-lambda"
  IntroLet _   -> "prim-let"
  Rename _     -> "prim-rename"
  Try _        -> "prim-try"
  Regret       -> "prim-regret"
  Solve        -> "prim-solve"
  Abandon      -> "prim-abandon"
  Dispatch        -> "prim-step"
  Call _ _     -> "call"
  Return _     -> "return"
  Some _       -> "some"
  CaseSurvivedOp _ -> "case-survived"
  Prepend _ _  -> "prepend"
  None         -> "none"
  FreshName _  -> "fresh-name"
  Here         -> "here"
  Arrow _ _    -> "arrow"
  MakeForall {} -> "make-forall"
  MakeLambda {} -> "make-lambda"
  MakeLet {}    -> "make-let"
  ApplyTo _ _  -> "apply-to"
  FreshLevel     -> "fresh-level"
  LevelOf _      -> "level"
  UniverseAt _   -> "universe-at"
  OneLess _ -> "one-less"
  ResolveName _  -> "resolve-name"
  SurfaceNameOf _ -> "surface-name"
  SurfaceLiteralOf _ -> "surface-literal"
  ObjectTerm _ -> "object-term"
  SurfaceUniverseOf _ -> "surface-universe"
  ArrowDomain _ -> "arrow-domain"
  AppFunction _ -> "app-function"
  AppLastArgument _ -> "app-last-argument"
  LambdaName _ -> "lambda-name"
  LambdaAnnotType _ -> "lambda-annot-type"
  LambdaTail _ -> "lambda-tail"
  LambdaBody _ -> "lambda-body"
  LetName _ -> "let-name"
  LetType _ -> "let-type"
  LetValue _ -> "let-value"
  LetBody _ -> "let-body"
  ForallName _ -> "forall-name"
  ForallDomain _ -> "forall-domain"
  ForallTail _ -> "forall-tail"
  Play _ -> "play"
  ArrowCodomain _ -> "arrow-codomain"
  AscriptionType _ -> "ascription-type"
  TrustedClaim _ -> "trusted-claim"
  TrustedBody _ -> "trusted-body"
  SplitTarget _ -> "split-target"
  SplitArmBody _ -> "split-arm-body"
  SplitTail _ -> "split-tail"
  SplitArmPattern _ -> "split-arm-pattern"
  PatternHead _ -> "pattern-head"
  PatternForName _ -> "pattern-for-name"
  PatternArguments _ -> "pattern-arguments"
  PatternDotTerm _ -> "pattern-dot-term"
  BinderName _ -> "binder-name"
  MakeTrusted {} -> "make-trusted"
  AscriptionTerm _ -> "ascription-term"
  Goal         -> "goal"
  InScopeAt    -> "in-scope"
  Typing _     -> "typeof"
  Define _ _   -> "define"
  Certify _    -> "certify"
  Open {} -> "open"
  LeaveOpen -> "leave-open"
  Reveal {} -> "reveal"
  LeaveReveal -> "leave-reveal"
  PushBase {} -> "push-base"
  PopBase -> "pop-base"
  EnterNamespace {} -> "namespace"
  LeaveNamespace -> "leave-namespace"
  DeclarePrimitive {} -> "declare-primitive"
  DeclareGrammar {} -> "declare-grammar"
  DefineGlobal {} -> "define-global"
  MakeData {} -> "make-data"
  ResolveCore _ -> "resolve-core"
  Expose _ -> "expose"
  PushDevelopment _ -> "push-development"
  PopDevelopment -> "pop-development"
  Eliminate _  -> "prim-eliminate"
  CaseAnalyse _ -> "prim-case"
  EliminateFixed _ -> "prim-eliminate-fixed"
  Specialise _ _ _ -> "specialise"
  TieRecursion _ -> "tie-recursion"
  DatatypeOf _ -> "datatype-of"
  DatatypeParameters _ -> "datatype-parameters"
  DatatypeIndices _ -> "datatype-indices"
  ConstructorsOf _ -> "constructors-of"
  ConstructorDatatype _ -> "constructor-datatype"
  ConstructorArguments _ -> "constructor-arguments"
  ConstructorRecursiveArguments _ -> "constructor-recursive-arguments"
  ApplyNext _ _ -> "apply-next"
  NextArgumentName _ -> "next-argument-name"
  ExpandImplicits _ -> "expand-implicits"
  RecordImplicits _ -> "record-implicits"
  AppHead _ -> "app-head"
  AppFirstArgument _ -> "app-first-argument"
  AppTail _ -> "app-tail"
  ElimSpine _ -> "elim-spine"
  Apply _      -> "prim-apply"

-- | The words that name a field of a core term (§4.3, phase 5). One word per
-- field, so that none of them changes meaning with what is in focus.
partWords :: [String]
partWords =
  [ "fun", "arg", "dom", "cod", "val", "type", "body"
  , "motive", "target", "param", "method", "index"
  , "claimed", "actual"
  ]

-- | A field word, and the position written after it if there was one.
--
-- 'Nothing' covers both mistakes — a word that names no field, and a word given
-- the wrong kind of argument. "Thena.Driver" tells those apart for its own
-- error messages; a rule body has one error for both.
--
-- @arg@ is the one word that means two things: bare it is an application's
-- argument, numbered it is a canonical form's (§4.7).
partOf :: String -> Maybe Int -> Maybe Part
partOf w k = case (w, k) of
  ("fun",    Nothing) -> Just Fun
  ("arg",    Nothing) -> Just Arg
  ("dom",    Nothing) -> Just Dom
  ("cod",    Nothing) -> Just Cod
  ("val",    Nothing) -> Just Val
  ("type",   Nothing) -> Just Type
  ("body",   Nothing) -> Just Body
  ("motive", Nothing) -> Just Motive
  ("target", Nothing) -> Just Target
  -- @body@ already serves @trusted@'s third field: one word, one idea (§4.7).
  ("claimed", Nothing) -> Just Claimed
  ("actual",  Nothing) -> Just Actual
  ("arg",    Just i)  -> Just (CanonArg i)
  ("param",  Just i)  -> Just (Param i)
  ("method", Just i)  -> Just (Method i)
  ("index",  Just i)  -> Just (Index i)
  _                   -> Nothing

-- | The inverse, for 'opKeyword'. Total, so a new field must be spelled.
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
  CanonArg _ -> "arg"
  Param _    -> "param"
  Method _   -> "method"
  Index _    -> "index"

