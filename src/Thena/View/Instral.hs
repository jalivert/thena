-- | What an @instral@ statement looks like to the editor (MS7 phase 115d;
-- @discussion\/editor-display.md@ §7, first half).
--
-- **A statement carries its word and its operands, generically.** 'Op' has
-- more than sixty constructors and 'Thena.Render.renderOp' already found the
-- shape that does not need one case per constructor — the word from
-- 'Thena.Instral.Ops.opKeyword', the operands from
-- 'Thena.Instral.Ops.operandsOf' — and drifted the one time a second table of
-- the same thing was kept beside it (phase 23b, fixed 25c). This reuses that
-- table rather than writing a third one.
--
-- **Addressing does not reach here yet.** 'Thena.View.Address.Move' is
-- exactly the development cursor's own descents, and there is no cursor over
-- an instral block to extend it with — 'Thena.View.Address.follow' would
-- have nothing to call. A 'StatementView' carries its plain position in the
-- block it came from instead of a real 'Thena.View.Address.Address'; see
-- the phase's own plan for the judgement call.
module Thena.View.Instral
  ( StatementView (..)
  , StatementDetail (..)
  , OperandView (..)
  , ValueView (..)
  , ObjectPieceView (..)
  , displayBlock
  , displayValue
  , displayOperand
  , patternText
  ) where

import Data.List (intercalate)

import Thena.Core.Term (Spelling, spelledIn, nameDotted, Ident (..), Literal (..))
import Thena.Global.Env (inductiveName)
import Thena.Instral.Ops
  ( AnswerKind (..)
  , Identifier (..)
  , Instr (..)
  , Op (..)
  , Operand (..)
  , RegionBit (..)
  , Skeleton (..)
  , Value (..)
  , opKeyword
  , operandsOf
  )
import Thena.Tactics.Specialise (binderWord)
import Thena.Instral.Pattern (Pattern (..))
import Thena.Instral.Type (renderTy)
import Thena.Language.Grammar (Grammar)
import Thena.View.Address (Address)
import Thena.View.Core (Budget, Display, displayCore)
import Thena.View.Surface (SurfaceShape, displaySurface)
import Thena.Surface.Zipper (focus)
import Thena.Syntax.Print
  (Env, corePText, escapeChar, escapeString, renderLevel, surfacePattern)
import Thena.Core.Term (Var)

-- | One instruction, positioned.
data StatementView = StatementView
  { statementIndex :: Int
  , statementNext  :: Bool
    -- ^ is this the head of a **live** @pc@ — the instruction that runs next.
    -- Always 'False' for a rule's own body, which has no @pc@ of its own.
  , statementBind  :: Maybe String
    -- ^ the pattern a 'Bind' assigns to, spelled as written. Plain text and
    -- not a structured view: a pattern has no reader here to keep faith with
    -- (@Thena.Repl@'s own line for its display renderers) and nothing in it
    -- is session state — a name it introduces, not one it resolves.
  , statementAnnotation :: Maybe String
    -- ^ the author's own type annotation on a 'Bind', spelled as written —
    -- 'Thena.Instral.Type.renderTy' is already pure and shared, so this is
    -- not a second copy of anything. **Read only by inference** (his ruling,
    -- MS5 phase 77); 'Thena.Engine' never looks at it, and neither does
    -- anything downstream of this field.
  , statementWord     :: String
  , statementOperands :: [OperandView]
  , statementDetail   :: Maybe StatementDetail
  }
  deriving (Eq, Show)

-- | What 'Thena.Instral.Ops.operandsOf' does not carry, for the four ops
-- that are not simply "the word, then its operands" —
-- 'Thena.Render.renderOp's own list, minus 'Unify' (infix is presentation, not
-- structure).
data StatementDetail
  = AsksFor String
    -- ^ 'Thena.Instral.Ops.Ask's 'AnswerKind' — what the frontend should
    -- offer, exactly as the terminal spells it (@:text@, @:name@, @:term@,
    -- @:rule@).
  | Declares String
    -- ^ 'Thena.Instral.Ops.DefineData's name. The declaration itself is not
    -- displayed — a datatype's own display is not this phase's.
  | Calls String
    -- ^ 'Thena.Instral.Ops.Call's target, as written. **Which rule it would
    -- dispatch to is deliberately not resolved here** — it depends on the
    -- local environment a static body does not have, and it is the one fact
    -- §7 names that this phase leaves for the next: see the plan's closing
    -- section.
  | Crosses String
    -- ^ 'Thena.Instral.Ops.CrossType' and 'Thena.Instral.Ops.CrossValue'
    -- share one word, @cross@ — @"type"@ or @"val"@ is the only thing that
    -- tells the two apart, in the terminal and here alike.
  deriving (Eq, Show)

-- | One operand, generically — 'Thena.Instral.Ops.Operand's own five shapes.
data OperandView
  = OpndRef String
    -- ^ a bound name, as written. **Not resolved to its current value** —
    -- Core's own 'Thena.View.Core.AVariable' does not carry one either
    -- until asked; this is the same restraint.
  | OpndLiteral ValueView
  | OpndList [OperandView]
  | OpndPair OperandView OperandView
  | OpndObject String (Maybe String) [ObjectPieceView]
    -- ^ a region of a declared object language, written in a body: the
    -- language, the production to start at if one was written, and the region's
    -- text split at its splices.
    --
    -- **IT WAS A SKELETON UNTIL MS13 PHASE 364**, because the operand had
    -- thrown the region away and kept the constructor application it denoted. It
    -- denotes a surface term now — his ruling of 2026-12-01 — and the region is
    -- what one carries, so this is the shape
    -- 'Thena.View.Surface.ASurfaceObjectTerm' already had for the same node in a
    -- surface term.
  deriving (Eq, Show)

-- | One piece of an object region: literal text, or a splice.
--
-- **The operand at a splice, where the surface's own
-- 'Thena.View.Surface.ASurfacePieceSplice' carries a written term** — that is
-- the one difference between a region in a body and a region in a module.
data ObjectPieceView
  = AnObjectPieceText String
  | AnObjectPieceSplice OperandView
  deriving (Eq, Show)

-- | A runtime value, generically — 'Thena.Instral.Ops.Value's own shapes.
--
-- **A closure and an unresolved core region show their shape and not their
-- contents** — 'Thena.Render.renderValue's own choice, for its own reason: a
-- closure's body and captured environment "would say more than a reader
-- wants and less than they could use", and there is no printer for
-- 'Thena.Syntax.Concrete.Raw', written syntax that has not become a term.
-- 'ValOpaque' is that shape, named, until each has a display of its own.
--
-- **A surface focus is not one of them, and 115d's own comment here was
-- wrong to say so.** 'Thena.Render.renderValue' already shows a 'VSurface'\'s
-- content, not its shape — @"\8249" ++ renderSurface (Zipper.focus z) ++
-- "\8250"@ — because 'Thena.Syntax.Print.renderSurface' has existed since
-- phase 112c. 115h built the structured version of that printer
-- ('Thena.View.Surface'); 'ValSurface' uses it, so this stops being the
-- one place 'ValueView' quietly disagreed with what the terminal shows.
data ValueView
  = ValText String
  | ValName String
    -- ^ **a name, dotted** (MS10) — @Nat.elim@, and a bare word for one at the
    -- root. A case of its own rather than a 'ValText', because a frontend
    -- showing a name as a quoted string says it is a piece of text, and the two
    -- are different types in @instral@.
  | ValInt Int
  | ValChar String
    -- ^ escaped as the lexer reads it back, like 'ValText' — not a bare
    -- 'Char', for the same reason 'Thena.View.Core.ALiteral' stores
    -- its own literals escaped rather than raw.
  | ValBool Bool
  | ValList [ValueView]
  | ValNone
  | ValSome ValueView
  | ValPair ValueView ValueView
  | ValLevel String
  | ValTerm Display
  | ValSurface SurfaceShape
  | ValOpaque String
  deriving (Eq, Show)

-- | A block of instructions, positioned — a rule's own body, a closure's, or
-- a live @pc@.
--
-- @next@ names which position (if any) is the head of a **live** @pc@;
-- 'Nothing' for a body that is not currently running.
--
-- @at@ is where an embedded 'Thena.Instral.Ops.VTerm' is displayed from —
-- there is no address of its own for a value inside an instral statement
-- (see the module header), so it is built at the block's own position, the
-- same "no finer position yet" choice phase 115c made for a constraint's
-- fields.
displayBlock
  :: Spelling
  -> [Grammar]
  -> Budget
  -> Env
  -> [(Var, Address)]
  -> Int
  -> Address
  -> Maybe Int
  -> [Instr]
  -> [StatementView]
displayBlock sp gs budget env bs n at next instrs =
  [ statement k instr | (k, instr) <- zip [0 ..] instrs ]
  where
    statement k instr =
      StatementView
        { statementIndex = k
        , statementNext = Just k == next
        , statementBind = bindOf instr
        , statementAnnotation = annotationOf instr
        , statementWord = opKeyword (opOf instr)
        , statementOperands = map (displayOperand sp gs budget env bs n at) (operandsOf (opOf instr))
        , statementDetail = detailOf (opOf instr)
        }

    bindOf i = case i of
      Bind p _ _ -> Just (patternText p)
      Do _       -> Nothing

    annotationOf i = case i of
      Bind _ (Just t) _ -> Just (renderTy t)
      _                 -> Nothing

    opOf i = case i of
      Bind _ _ o -> o
      Do o       -> o

    detailOf o = case o of
      Ask _ k'     -> Just (AsksFor (answerKindText k'))
      DefineData d -> Just (Declares (spelledIn sp (inductiveName d)))
      Call nm _    -> Just (Calls nm)
      CrossType    -> Just (Crosses "type")
      CrossValue   -> Just (Crosses "val")
      _            -> Nothing

-- | An operand, generically — shared with 'Thena.View.Rules', whose head
-- tests carry operands with no statement around them at all.
displayOperand :: Spelling -> [Grammar] -> Budget -> Env -> [(Var, Address)] -> Int -> Address -> Operand -> OperandView
displayOperand sp gs budget env bs n at o = case o of
  Ref x -> OpndRef x
  Lit v -> OpndLiteral (displayValue sp gs budget env bs n at v)
  ListOf os -> OpndList (map go os)
  PairOf a b -> OpndPair (go a) (go b)
  ObjectRegion lang prod bits -> OpndObject lang prod (map bit bits)
  where
    go = displayOperand sp gs budget env bs n at
    bit b = case b of
      RegionText t    -> AnObjectPieceText t
      RegionSplice o' -> AnObjectPieceSplice (go o')

-- | A runtime value, generically — shared with 'Thena.View.Machine',
-- whose @env@ pane is values with no operand around them at all.
displayValue :: Spelling -> [Grammar] -> Budget -> Env -> [(Var, Address)] -> Int -> Address -> Value -> ValueView
displayValue sp gs budget env bs n at v = case v of
  VText s -> ValText (escapeString s)
  -- **Not escaped, because it is not a literal**: a name's word is
  -- unrestricted and may hold brackets or spaces, so there is no spelling that
  -- reads it back and quoting it would promise one.
  VName g -> ValName (nameDotted g)
  -- **An identifier rides out as 'ValOpaque', carrying its word** (MS12 phase
  -- 353) — the escape 'VPattern' and 'VBinder' use, and for their reason: a
  -- frontend has nothing to do with the token, and a case of its own would
  -- break every total match over 'ValueView' for no present gain. A structured
  -- view is owed when something asks. **Not 'ValName'**, which would say it is
  -- a name, and the two are different types in @instral@.
  VIdent (Identifier (Ident w) _) -> ValOpaque w
  VInt k -> ValInt k
  VChar c -> ValChar (escapeChar c)
  VBool b -> ValBool b
  -- **A pattern goes out as 'ValOpaque', which is the escape this type has for
  -- exactly this** (MS9 phase 183): a frontend has nothing to do with a
  -- pattern yet, and giving 'ValueView' a case of its own would break every
  -- total match over it across the boundary for no present gain. A structured
  -- view is owed when something asks — `~6z6nx`'s stage b is when a pattern
  -- stops being a value a rule carries at all.
  VPattern pt -> ValOpaque (surfacePattern pt)
  -- **And a binder of a specialised method rides out the same way** (MS9 phase
  -- 192), for the same reason: nothing on a frontend displays the report, and a
  -- case of its own would break every total match over 'ValueView' for no
  -- present gain.
  VBinder b -> ValOpaque (binderWord b)
  VMethodShape _ -> ValOpaque "method shape"
  VList vs -> ValList (map go vs)
  VOption Nothing -> ValNone
  VOption (Just v') -> ValSome (go v')
  VPair a b -> ValPair (go a) (go b)
  VLevel l -> ValLevel (renderLevel l)
  VTerm t -> ValTerm (displayCore sp gs budget env bs n at t)
  VClosure {} -> ValOpaque "closure"
  VRaw _ -> ValOpaque "core-region"
  VSurface z -> ValSurface (displaySurface sp (focus z))
  where
    go = displayValue sp gs budget env bs n at

answerKindText :: AnswerKind -> String
answerKindText k = case k of
  AText -> ":text"
  AName -> ":name"
  ATerm -> ":term"
  ARule -> ":rule"

-- | A pattern, spelled as written. **Duplicated from
-- 'Thena.Render.renderPattern' rather than shared**: that function's own module
-- keeps every display renderer, on the stated ground that their output "has
-- no reader" and so is not the kind of thing 'Thena.Syntax.Print' collects —
-- moving it would cross that line for the sake of one caller here. A pattern
-- is small and self-contained (no session state, no address), which is what
-- makes the second copy cheap rather than a second table of the same
-- disagreement 'opKeyword'\/'operandsOf' already had.
patternText :: Pattern -> String
patternText pt = case pt of
  PVar x      -> x
  PWild       -> "_"
  PInt k      -> show k
  PChar c     -> show c
  PBool True  -> "true"
  PBool False -> "false"
  PText t     -> show t
  PPair a b   -> "(" ++ patternText a ++ ", " ++ patternText b ++ ")"
  PSome a     -> "(some " ++ patternText a ++ ")"
  PNone       -> "none"
  PObject sk  -> skeletonText sk
  -- **Shared and not copied** (MS12 phase 352), unlike the rest of this
  -- function: a core pattern's notation reads back, so its printer belongs in
  -- "Thena.Syntax.Print", and a second copy of it here would be a second table
  -- of the development calculus's spelling rather than the cheap duplicate the
  -- note above justifies.
  PCore cp    -> corePText patternText cp
  PList ps mt ->
    "[" ++ intercalate ", " (map patternText ps ++ tl) ++ "]"
    where
      tl = case mt of
        Nothing -> []
        Just t  -> ["..." ++ patternText t]

skeletonText :: Skeleton Pattern -> String
skeletonText sk = case sk of
  SNode n [] -> nameDotted n
  SNode n kids -> nameDotted n ++ "(" ++ commas (map skeletonText kids) ++ ")"
  SLit l -> case l of
    LString s -> escapeString s
    LChar c   -> escapeChar c
    LInt k    -> show k
    LRegex r  -> "/" ++ r ++ "/"
  SHole _ p -> "$" ++ "{" ++ patternText p ++ "}"
  where
    commas = intercalate ", "
