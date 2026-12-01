-- | A 'Display' drawn back to text (MS7 phase 115a, extended 115b) — what an
-- editor is: a function from a display representation to text, and nothing
-- else. No session, no context, no globals, no grammars.
--
-- **Shared, not duplicated** (phase 115c): 'Thena.View.CoreTests' and
-- 'Thena.View.DevelopmentTests' both need to turn a term's 'Display' into
-- text to cross-check it against 'Thena.Repl''s printer, and a second copy of
-- a printer drifts exactly as a second copy of a word table does.
--
-- Notice what 'redraw' has to work out for itself, because that is the seam
-- under test: **where the parentheses go**, **whether a Π is an arrow** (only
-- whether the bound variable occurs, which it can see because occurrences
-- carry their binder), **how to chain consecutive binders**, and, for an
-- object term, **the fence, not its contents** (§6). None of that crosses.
--
-- **'redrawSurface' joined it at 115h**, for the same reason and one more:
-- once 115h gave 'Thena.View.Instral.ValueView' a real
-- 'Thena.View.Surface.SurfaceShape' case, every module that already drew
-- a 'ValueView' (115d, 115f, 115g) needed a 'ValSurface' case too, and a
-- fourth copy of a fifty-line printer is exactly the drift this module
-- exists to stop.
module Thena.View.Redraw
  ( redraw
  , occurs
  , redrawSurface
  , redrawObjectRegion
  , redrawChain
  , chainText
  , markedChainText
  ) where

import Data.List (intercalate)

-- **The printer's own escaper, not a copy of it** (MS10 phase 269): this
-- module exists to rebuild 'Thena.Render''s text from a view tree, and it held
-- a second list of the three characters a region escapes. One list cannot
-- disagree with itself.
import Thena.Syntax.Print (escapeRaw)

import Thena.View.Address (Address)
import Thena.View.Development (ConstraintView (..), LinkShape (..), LinkView (..))
import Thena.View.Core
  ( Binding (..)
  , Display (..)
  , ObjectItem (..)
  , Reachable (..)
  , Shape (..)
  )
import Thena.View.Instral (ObjectPieceView (..), OperandView)
import Thena.View.Surface
  ( SurfaceArgView (..)
  , SurfaceArmView (..)
  , SurfacePatternView (..)
  , SurfaceBinding (..)
  , SurfacePieceView (..)
  , SurfaceShape (..)
  )
import Thena.Surface.Concrete (Analysis (..), Plicity (..))
import Thena.Syntax.Print (tick)

-- | An object region written in a rule body, drawn back as it was written
-- (MS13 phase 364) — the language, the production if one was written, and the
-- text with an operand at each splice.
--
-- **One copy, for this module's own reason.** Three suites draw an
-- 'Thena.View.Instral.OperandView' and each held its own twelve lines for the
-- old skeleton shape; the fence and the escaping are 'Thena.Render''s and a
-- second list of them is what this module exists to stop.
redrawObjectRegion
  :: (OperandView -> String) -> String -> Maybe String -> [ObjectPieceView] -> String
redrawObjectRegion at lang prod ps =
  lang ++ maybe "" (\p -> "[" ++ p ++ "]") prod
    ++ [tick] ++ concatMap piece ps ++ [tick]
  where
    piece pc = case pc of
      AnObjectPieceText txt   -> concatMap escapeRaw txt
      AnObjectPieceSplice a   -> "$" ++ "{" ++ at a ++ "}"

-- | What an editor is: a function from a 'Display' to text, and nothing else.
redraw :: Display -> String
redraw = at Loose
  where
    at prec (Display here s) = case s of
      -- **The mark is the editor's to draw and the flag is what crosses** --
      -- his ruling of 2026-11-20. A word that reaches nothing has to look
      -- different from one that does, or the text this model editor produces
      -- claims the outer binder answers to a word the inner one took.
      AVariable nm reach _ -> nm <> mark reach
      AGlobal g ls -> g <> levels ls
      AUniverse l -> l
      ALiteral t -> t
      ADangling i -> "\8249bound " <> show i <> "\8250"
      AnElision -> "\8230"
      AnApplication f a -> paren (prec > Spine) (at Spine f <> " " <> at Atom a)
      AnAbstraction b body -> paren (prec > Loose) ("\955 " <> chainLam [] here b body)
      AFunction b body
        -- **The editor works this out, and that is the seam being tested.** An
        -- arrow is a Π whose variable does not occur; an occurrence carries the
        -- address of its binder, and a binder binds at its own node — so this is
        -- answerable from the display alone.
        | occurs here body -> paren (prec > Loose) ("\8704 " <> chainPi [] here b body)
        | otherwise -> paren (prec > Loose) (at Spine (bindingType b) <> " -> " <> at Loose body)
      ALet b val body ->
        paren (prec > Loose) $
          "let " <> bindingName b
            <> " = " <> at Loose val
            <> " : " <> at Loose (bindingType b)
            <> " in " <> at Loose body
      AFormer g ls as -> spine (prec > Spine) (g <> levels ls) as
      -- **The slot groups are drawn as groups**, which the editor can do only
      -- because they arrive labelled rather than as one list of arguments.
      --
      -- **It parenthesises at 'Spine' and not only at 'Atom' — MS8 phase 152,
      -- and the corpus is what found it.** An elimination's last slot is its
      -- target, written bare, so an @elim@ standing in an application's
      -- function position swallows the argument that follows it:
      -- @(elim … tgt) arg@ drawn without the parentheses is @elim … tgt arg@,
      -- which the core grammar refuses outright. 'Thena.Render' has always
      -- parenthesised here; nothing in the prelude put an elimination in
      -- function position until @String.dec@ became a definition.
      AnElimination d ls ps m ms is t ->
        paren (prec > Loose) $
          unwords
            [ "elim " <> d <> levels ls
            , bracket ps
            , at Atom m
            , bracket ms
            , bracket is
            , at Atom t
            ]
      -- **The claim, the body's own type and the body** (MS8 phase 149), in
      -- that order and all three — the printer shows both halves of the pair
      -- because the pair is the obligation, and this has to agree with it.
      ATrusted claimed actual body ->
        paren (prec > Spine) $
          unwords ["trusted", at Atom claimed, at Atom actual, at Atom body]
      -- **A tagged region is atomic, at every precedence** (phase 110): the
      -- backticks already delimit it, so nothing here ever parenthesises one.
      --
      -- **The tag and the fences are drawn here and nowhere else** (phase 132).
      -- 'ARegion' is the view's statement that a literal starts at this node, so
      -- this is the whole of the rule; before it, this case drew a tag at every
      -- 'AnObjectTerm' and the *parent* had to reach into an inline child to
      -- suppress it. A frontend that wants the seamless form his 2026-09-29
      -- ruling asks for draws this case as 'layout' alone.
      ARegion d -> case displayShape d of
        AnObjectTerm lang _ items -> lang <> "`" <> layout items <> "`"
        _ -> at Atom d -- unreached: 'ARegion' wraps an 'AnObjectTerm' or nothing
      -- **Reached inline, so no tag**: more of the literal the 'ARegion' above
      -- opened, laid out in the same fences.
      AnObjectTerm _ _ items -> layout items
      AToken txt -> txt

    layout :: [ObjectItem] -> String
    layout items = unwords (map item items)
      where
        item i = case i of
          ObjectText t -> t
          ObjectToken d -> at Atom d
          -- **Compositional since phase 132**: an inline child is drawn by the
          -- same 'at' as anything else, because 'AnObjectTerm' no longer draws a
          -- tag of its own. This case used to destructure the child to suppress
          -- one.
          ObjectChild False d -> at Atom d
          -- **The fence, not its contents, is what crosses** (§6): the editor
          -- still lays this out from the grammar — 'at' does, recursing into
          -- 'AnObjectTerm' for a term still in notation and into the ordinary
          -- shapes for one that fell back to them — this only adds the
          -- boundary phase 110 says is needed.
          ObjectChild True d -> "${" <> at Loose d <> "}"

    bracket xs = "(" <> unwords (map (at Atom) xs) <> ")"

    spine p headText as
      | null as = headText
      | otherwise = paren p (unwords (headText : map (at Atom) as))

    levels [] = ""
    levels ls = " {" <> unwords ls <> "}"

    paren True t = "(" <> t <> ")"
    paren False t = t

    group b = "(" <> bindingName b <> " : " <> at Loose (bindingType b) <> ")"

    -- Consecutive binders are grouped. Presentation, therefore the editor's.
    chainLam acc _ b body = case displayShape body of
      AnAbstraction b' body' -> chainLam (group b : acc) (displayAt body) b' body'
      _ -> unwords (reverse (group b : acc)) <> " -> " <> at Loose body

    chainPi acc _ b body = case displayShape body of
      AnAbstraction {} -> stop
      AFunction b' body' | occurs (displayAt body) body' -> chainPi (group b : acc) (displayAt body) b' body'
      _ -> stop
      where
        stop = unwords (reverse (group b : acc)) <> " -> " <> at Loose body

data Prec = Loose | Spine | Atom
  deriving (Eq, Ord)

-- | Does anything under here point at that binder?
--
-- **The editor's own walk**, and it is possible only because an occurrence says
-- which binder it belongs to. Nothing about the term's internals crosses.
occurs :: Address -> Display -> Bool
occurs a (Display _ s) = case s of
  AVariable _ _ b -> b == Just a
  AnApplication f x -> occurs a f || occurs a x
  AFunction b body -> occurs a (bindingType b) || occurs a body
  AnAbstraction b body -> occurs a (bindingType b) || occurs a body
  ALet b val body -> occurs a (bindingType b) || occurs a val || occurs a body
  AFormer _ _ as -> any (occurs a) as
  AnElimination _ _ ps m ms is t ->
    any (occurs a) (ps <> [m] <> ms <> is <> [t])
  ARegion d -> occurs a d
  AnObjectTerm _ _ items -> any occursItem items
  _ -> False
  where
    occursItem i = case i of
      ObjectChild _ d -> occurs a d
      _               -> False

-- ---------------------------------------------------------------------------
-- A surface term (115h), crossed against 'Thena.Render.renderSurface'. Its own
-- 'SurfacePrec' is not imported from 'Thena.Syntax.Print' — an independent
-- precedence scheme is the whole point of a crossing rather than a round
-- trip.

data SurfacePrec = SLoose | SArrowed | SSpine | STight
  deriving (Eq, Ord)

-- | What an editor is, for a surface term: a function from a 'SurfaceShape'
-- to text, and nothing else.
redrawSurface :: SurfaceShape -> String
redrawSurface = surf SLoose
  where
    surf _ (ASurfaceName x) = x
    surf _ (ASurfaceUniverse l) = "Type" ++ subscriptOf l
    surf _ ASurfaceUniverseOpen = "Type"
    surf _ (ASurfaceLiteral t) = t
    surf _ ASurfacePlaceholder = "_"
    surf _ (ASurfaceHole h) = "?" ++ h
    surf _ (ASurfaceObjectTerm lang prod ps) =
      lang ++ maybe "" (\p -> "[" ++ p ++ "]") prod
        ++ [tick] ++ concatMap piece ps ++ [tick]
    surf p (ASurfaceApplication f as) =
      paren (p >= STight) (surf SSpine f ++ concatMap arg as)
    surf p (ASurfaceFunction bs b) =
      paren (p >= SSpine) ("\955" ++ concatMap binding bs ++ " -> " ++ surf SArrowed b)
    surf p (ASurfaceQuantifier bs b) =
      paren (p >= SSpine) ("\8704" ++ concatMap binding bs ++ " -> " ++ surf SArrowed b)
    surf p (ASurfaceArrow a b) =
      paren (p >= SSpine) (surf STight a ++ " -> " ++ surf SArrowed b)
    surf p (ASurfaceLet x ty v b) =
      paren (p >= SSpine)
        ("let " ++ x ++ maybe "" (\t -> " : " ++ surf SLoose t) ty
           ++ " = " ++ surf SLoose v ++ " in " ++ surf SArrowed b)
    surf p (ASurfaceAnnotation e ty) =
      paren (p >= SArrowed) (surf SArrowed e ++ " : " ++ surf SArrowed ty)
    -- Two operands, both tight, parenthesised in an argument run — the shape
    -- 'Thena.Syntax.Print' gives it, and this has to agree with that printer.
    surf p (ASurfaceTrusted ty e) =
      paren (p >= STight) ("trusted " ++ surf STight ty ++ " " ++ surf STight e)
    surf p (ASurfaceElimination d ps mot ms is tgt) =
      paren (p >= STight)
        ("elim " ++ d ++ " " ++ list ps ++ " " ++ surf STight mot ++ " " ++ list ms
           ++ " " ++ list is ++ " " ++ surf STight tgt)
    surf _ (ASurfaceDo t) = "do { " ++ t ++ " }"
    -- Explicit braces and semicolons, which is the spelling
    -- 'Thena.Syntax.Print' gives it and the one that is unambiguous on a line.
    surf p (ASurfaceSplit a tgt as) =
      paren (p >= STight)
        (word a ++ " " ++ surf STight tgt ++ " of { "
           ++ intercalate " ; " (map arm as) ++ " }")
      where
        word ByInduction = "induction"
        word ByCases     = "case"
        arm (SurfaceArmView pat Nothing)  = pattern' pat ++ " ->"
        arm (SurfaceArmView pat (Just b)) = pattern' pat ++ " -> " ++ surf SLoose b

    pattern' = goPat False
      where
        goPat _ APatternWildcard = "_"
        goPat _ (APatternName x []) = x
        goPat nested (APatternName x ps) =
          paren nested (unwords (x : map (goPat True) ps))
        -- **A dot and then the term**, with brackets around anything that is
        -- not a bare name — 'Thena.Syntax.Print.surfacePattern's two forms.
        goPat _ (APatternDot (ASurfaceName x)) = "." ++ x
        goPat _ (APatternDot e) = ".(" ++ surf SLoose e ++ ")"

    arg (SurfaceArgView Explicit t) = " " ++ surf STight t
    arg (SurfaceArgView Implicit t) = " {" ++ surf SLoose t ++ "}"

    binding (SurfaceBinding Explicit x Nothing) = " " ++ x
    binding (SurfaceBinding Explicit x (Just ty)) = " (" ++ x ++ " : " ++ surf SLoose ty ++ ")"
    binding (SurfaceBinding Implicit x Nothing) = " {" ++ x ++ "}"
    binding (SurfaceBinding Implicit x (Just ty)) = " {" ++ x ++ " : " ++ surf SLoose ty ++ "}"

    list ts = "(" ++ unwords (map (surf STight) ts) ++ ")"

    piece p = case p of
      ASurfacePieceText txt -> concatMap escapeRaw txt
      ASurfacePieceSplice e -> "$" ++ "{" ++ surf SLoose e ++ "}"

    paren True t = "(" ++ t ++ ")"
    paren False t = t

    subscriptOf n = map digit (show n)
      where
        digit c = "\8320\8321\8322\8323\8324\8325\8326\8327\8328\8329" !! (fromEnum c - fromEnum '0')

-- ---------------------------------------------------------------------------
-- The development chain (MS7 phase 125: moved here from
-- 'Thena.View.DevelopmentTests', so that the seam's own crossing uses the
-- same layout rather than a second copy of it)

-- | What an editor is, for a development: a function from '[LinkView]' to
-- text, and nothing else — mirrors 'Thena.Render.goP's own layout (two spaces
-- per guess, the closing @) in@ at the outer indent) because that is the seam
-- under test.
--
-- **Each line comes back with whether its link is the focused one** (MS7 phase
-- 125), because there are two printers on the other side of the crossing and
-- they differ in exactly that: 'Thena.Render.renderPartial' draws the chain,
-- 'Thena.Render.renderCursor' draws it with a gutter. One layout, two joins —
-- 'chainText' and 'markedChainText' below.
coreRegion :: String -> String
coreRegion src = "core`" ++ concatMap escapeRaw src ++ "`"

redrawChain :: [LinkView] -> [(Bool, String)]
redrawChain = go 0
  where
    go ind = concatMap (link' ind)

    -- **Only the link's own first line carries its mark.** A guess's body is
    -- links of its own, each with its own, which is why the recursive call's
    -- pairs are passed through untouched: 'Thena.Render.goP' marks the link the
    -- focus is at, and a focus inside a guess is not at the guess.
    link' ind (LinkView _ marked shape) = case shape of
      AnAssumption name ty ->
        [(marked, pad ind ++ "\955 (" ++ name ++ " : " ++ redraw ty ++ ") ->")]
      AQuantifier name ty ->
        [(marked, pad ind ++ "\8704 (" ++ name ++ " : " ++ redraw ty ++ ") ->")]
      ADefinition name ty val ->
        [(marked, pad ind ++ "let " ++ name ++ " = " ++ redraw val ++ " : " ++ redraw ty ++ " in")]
      AClaimLink { claimName = name, claimType = ty } ->
        [(marked, pad ind ++ "let ? " ++ name ++ " : " ++ redraw ty ++ " in")]
      AGuessLink { guessName = name, guessType = ty, guessBody = body } ->
        (marked, pad ind ++ "let ? " ++ name ++ " : " ++ redraw ty ++ " \8784 (")
          : go (ind + 2) body
          ++ [(False, pad ind ++ ") in")]
      APending (ConstraintView xi lhs rhs ty) ->
        [ ( marked
          , pad ind ++ concatMap group xi
              ++ "\8866 " ++ redraw lhs ++ " \8799 " ++ redraw rhs ++ " : " ++ redraw ty ++ " \9656"
          )
        ]
      -- **A trailing term that is itself a binder is quoted** ('Thena.Render.trailing'):
      -- without the corners it would re-read as another chain link, so this
      -- is longest prefix's escape hatch and not something 'AResult' itself
      -- carries — it is purely how *text* draws a shape that is otherwise
      -- unambiguous once structured.
      AResult t -> case displayShape t of
        -- **Escaped exactly as 'Thena.Render.coreRegion' escapes it** (MS10
        -- phase 269): a region ends at a backtick, so a trailing term holding
        -- a tagged literal of its own has to write @\\`@ — and this is the
        -- mirror that would otherwise drift from the printer it checks.
        AnAbstraction {} -> [(marked, pad ind ++ coreRegion (redraw t))]
        ALet {}          -> [(marked, pad ind ++ coreRegion (redraw t))]
        _                -> [(marked, pad ind ++ redraw t)]

    group (name, ty) = "(" ++ name ++ " : " ++ redraw ty ++ ") "
    pad n = replicate n ' '

-- | The chain as 'Thena.Render.renderPartial' draws it: no gutter.
chainText :: [LinkView] -> String
chainText = intercalate "\n" . map snd . redrawChain

-- | The chain as 'Thena.Render.renderCursor' draws it: a \9654 on the focused
-- link's line, two spaces on every other.
markedChainText :: [LinkView] -> String
markedChainText = intercalate "\n" . map gutter . redrawChain
  where
    gutter (marked, t) = (if marked then "\9654 " else "  ") ++ t

-- | What this editor does with 'Reachable'.
mark :: Reachable -> String
mark r = case r of
  Reachable   -> ""
  Unreachable -> "†"
