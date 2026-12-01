# Thena's languages: what can be written where

Thena has **four languages**, and this document says what each one is, where you
may write it, and how one is embedded in another. It is meant to be enough on its
own — you should not have to read anything else to know where a term goes.

| | what it is | where you write it |
|---|---|---|
| **Surface** | the language you write proofs in — binders, applications, `let`, `data` | `.thena` proof modules; inside `` surface`…` `` |
| **Core** | what the kernel checks — no sugar, no implicits | inside `` core`…` ``; built by ops |
| **development calculus** (DC) | the half-built proof itself: holes, guesses, hypotheses | built by tactics; printed by `:show` |
| **`instral`** | the instruction language — rules, functions, and what you type at the prompt | `.thena.rules` files; `do { … }` blocks; REPL entries |

An object language you declare yourself is a fifth thing, but it is not a fifth
language of Thena's: it is a grammar and the datatype it generates, and §6
covers it.

---

## 1. Untagged means `instral`

Anywhere an argument is written without a fence, it is `instral` — a name, a
number, a string, a list, a pair. There is no privileged bare language.

```
claim n ty                 -- two instral references
say "claimed"              -- a string literal
f [1, 2, 3] (a, b)         -- a list and a pair
```

**A compound argument takes parentheses.** `some-rule (f a) b` is one call and
one variable; without them nobody can tell one argument from two.

## 2. Every other language is written in a fence

```
surface`\ A a -> a`        -- Surface
core`succ zero`            -- Core
LC`( M N )`                -- an object language you declared
```

The fences are self-delimiting, so they nest and need no parentheses of their
own. A tagged region's contents are parsed **when the file loads**, not when the
rule runs, so a syntax error inside one arrives with every other syntax error.

```
thena spine> :theorem id : ∀ (A : Type₀) (a : A) -> A
proving id : ∀ (A : Type₀) -> A -> A
thena spine> elaborate surface`\ A a -> a`
already equal
thena spine> qed
id : ∀ (A : Type₀) -> A -> A   ∎
```

**A written core term is resolved by a visible step.** `` try-core core`x` `` compiles
to `` '1 = resolve-core core`x` ; try-core '1 ``, because the same term written in
two places may resolve to two different things and you should be able to see
which one you got. The name on the left is one you cannot write yourself — a
single quote may continue a name but not start one — which is what keeps it from
colliding with a binding of your own.

## 3. `instral`: declarations

A `.thena.rules` file holds three kinds of declaration, side by side.

```
rule claim ty :-
  do n = ask "name for the new hole?" name
     ; claim n ty

twice : String -> String
twice s = concat s s
```

- **a rule** — `rule ‹name› ‹params› at ‹focus› :- when ‹tests› do ‹body›`. The
  head is the parameters, then the focus (both optional), then a run of shape
  questions; a test with arguments is parenthesised. *The focus* is described
  below.
- **a signature** — `‹name› : ‹type›`, on a line of its own and needing no
  keyword. The arity
  is the arrow chain's, so a signature is about one arity only. Parentheses make
  an arrow a value in either position: `(a -> b) -> a -> b` takes a function and
  `String -> (String -> String)` gives one.
- **a function** — `‹name› ‹params› = ‹expression›` or `‹name› ‹params› = do
  ‹block›`, with no keyword. A function may have several clauses, tried in
  order as in Haskell.

### `at`: the focus, in the head

**`at` says what the machine is looking at**, as one of the five pieces a
development is built from, with a pattern at each position:

```
rule solve at ? h ≐ _ : s          :- do prim-solve
rule shape at ? h : core`∀ (${x} : ${T}) -> ${E}` :- do say "a universal"
rule onward at λ x : s             :- do say "an assumption"
rule name-it n at _                :- do prim-rename n
```

| written | the focus is |
|---|---|
| `at ? ‹x› : ‹S›` | a hole nothing has been tried on |
| `at ? ‹x› ≐ _ : ‹S›` | a hole with a part-built term under it |
| `at λ ‹x› : ‹S›` | an assumption |
| `at ‹x› = ‹v› : ‹S›` | a local definition |
| `at ∀ ‹x› : ‹S›` | a ∀-binder |
| `at ‹x›` | **any** of the five — no shape named |

**`at _` is the last row written out**: a lone pattern names no shape, so it
stands at the piece's own identity and matches all five. `rename` is written
that way, because a word belongs to a binder and every one of the five has one,
while a constraint and a position inside a term have none. Write a word instead
of `_` and it binds that identity, so the body can act on the focused piece:
`rule name-it n at x :- do prim-rename n` is the same rule with the focus's own
word in hand.

**A clause with no `at` at all asks nothing about the focus** and is offered at
every one of them, a constraint and a position inside a term included — which is
the difference between writing no `at` and writing `at _`.

**Each position is an ordinary pattern, so a bare word there binds**: `at ? h :
s` binds `h` to the hole's name and `s` to its type, and the body may use both.
That is the opposite of a `` core`…` `` region, where a bare word names a global
and only `${…}` binds — inside a fence the text belongs to another language, and
after `at` it is still `instral`.

**A type position takes a term pattern**, which is how a rule reads the shape of
its own goal: `` at ? h : core`∀ (${x} : ${T}) -> ${E}` `` matches only when the
goal is a universal, and names the binder, the domain and the body.

**What is under a guess is written `_` and cannot be bound.** A part-built term
is a development rather than a term, and `instral` has no value for one; read it
with `goal` in the body instead.

**A rule is searched; a function is called.** A rule's clauses are alternatives:
the first that matches runs, and if it fails the next is tried, so a rule can
leave a choice point. A function makes no choice point, is never offered by
`:matches`, and is never run by `step`.

**A declaration begins in column 1**, and a block's lines line up under its
first instruction. That is what lets a function need no keyword of its own:

```
rule base indented where

rule f :-
  do say "hi"
     step                -- lined up under say: still the rule above
 g x = concat x x         -- column 2: neither part of f nor a new declaration
```

```
thena spine> :load indented.thena.rules
indented.thena.rules: 6:2: unexpected g
```

Written in column 1, `g x = concat x x` is a new declaration and the file loads.

## 4. `instral`: statements

The body of a rule, a `do { … }` block inside a Surface term, and what you type
at the prompt are all the same language.

```
rule demo :- do p = (1, true)
     ; l = [1, 2, 3]
     ; m = twice "ab"
     ; say m
     ; f = \ z -> concat "<" z
     ; r = f "z"
     ; say r
```

```
thena spine> demo
abab
<z
```

- `‹pattern› = ‹expression›` binds; a bare expression is run for effect.
- `return ‹value›` ends the body and is what the caller gets.
- A word is **an op** if one bears that name at that number of arguments,
  otherwise **the local** if one is bound, otherwise **a call to a rule or
  function** of that name.
- A lambda is `\ x -> e`; in an argument it takes parentheses. **A lambda takes
  at least one parameter** — a value needs no lambda: `x = e` names it and
  `r = x` uses it.
- **A function is not curried.** `join a b = concat a b` takes two arguments,
  and `join "x"` is refused — *join takes 2 arguments, not 1 argument*. A
  function that gives a function says so in its type:
  `adder : String -> (String -> String)`, `adder a = \ b -> concat a b`.
- `‹name› : ‹type›` on its own line, just above a binding, annotates that local.

### Patterns

A parameter and the left of a binding are both **patterns** over `instral`'s own
data: `x`, `_`, a literal, `[]`, `[a, b]`, `[a, ...rest]`, `(x, y)`, `(some x)`,
`none`. A shape is asked in the pattern rather than by a test, so a fold is two
clauses:

```
rule walk [] :- do say "done"
rule walk [x, ...t] :-
  do say x
     walk t

rule go :- do walk ["a", "b"]
```

```
thena spine> go
a
b
done
```

**A pattern that does not match is a failure.** In a rule that means the next
clause is tried, and you can see it:

```
three = ["one", "two", "three"]

rule pick :- do [only] = three ; say only
rule pick :- do [a, b, _] = three ; m = concat a b ; say m
```

```
thena spine> pick
chose 680: pick
backtracking to 680: pick
onetwo
```

**A pattern may also be a term**, written in the same backticks a term is
written in, with `${…}` where something is to be bound. `` core`…` `` is the
development calculus, so it takes a `Core` apart:

```
rule claim-of core`trusted ${c} ${a} ${b}` :- do say "a trusted term"
rule at-star  core`Type₀`                :- do say "the first universe"
```

Three things are worth knowing about it:

- **Only `${…}` binds.** A bare word inside the region names a global and
  matches that and nothing else, so there is no position where a plain word
  quietly becomes a variable. A word that names nothing is refused when the file
  is read.
- **A word with no braces has no level arguments**, exactly as in a term you
  write: `Empty` matches `Empty` at no levels, and `Empty {0}` matches it at the
  first. **A splice in the braces takes whichever level it is at** —
  `Empty {${l}}` matches at every level and binds that level as `l`, which is
  the only way to reach one that has no numeral.
- **The term is tried as written and then reduced and tried again**, so a
  pattern matches the term elaboration actually produced as well as the one you
  wrote.

**A binder is taken apart too**, and its body comes out opened:

```
rule intro-pi at ? _ : _ :-
  do g = goal
     ; core`∀ (${x} : ${T}) -> ${E}` = g
     ; call intro x
```

`${x}` is the binder's identity, `${T}` its domain and `${E}` the inside of the
`∀` with an ordinary variable where the bound occurrences were. **`at` says the
focus is a hole and `goal` answers that hole's own type**, so the `∀` the pattern
takes apart is the one `intro` then opens — `attack` the statement
`∀ (A : Type₀) -> A -> A` and run the rule twice, and the second binder is named
off the inner arrow and not off the statement. `λ` and `let`
read the same way — `` core`let ${x} = ${v} : ${T} in ${E}` `` — and `->` is a
`∀` whose binder you decline to name, dependent or not.

Four more things about a binder:

- **Its name position binds, so it takes a splice.** `` core`∀ (x : ${T}) -> ${E}` ``
  is refused: a bare word inside a region names a global, which a binder's name
  is not, and a binder's word means nothing in a core term anyway — two terms
  that differ only in one are the same term.
- **`_` works there**, as it does anywhere a pattern is written:
  `` core`∀ (${_} : ${S}) -> ${E}` `` matches a universal and names only its
  parts.
- **Several binders in one group are several patterns**, nesting as the term
  does: `` core`∀ (${x} : ${S}) (${y} : ${T}) -> ${E}` ``.
- **Taking a `∀` apart introduces nothing.** The variable `${E}` refers to is
  not in scope, so you cannot `claim` at it or `fill` with it until `intro` has
  made it real — which is the point: a rule looks at the goal's shape and *then*
  chooses between introducing and doing induction.

**Once `intro` has made it real, `ident-term` is how you name it.** `intro x`
opens the binder at the very variable `${x}` carries, and `ident-term x` is the
term that mentions it — so a rule can hand the parameter it just introduced to
an op that wants a term. The shipped base's `by-induction` is three lines of
exactly that:

```
by-induction : ()
rule by-induction at ? _ : core`∀ (${x} : ${T}) -> ${E}` :-
  do intro x
     ; v = ident-term x
     ; call induction-core v
```

```
thena spine> data Nat : Type₀ where { zero : Nat ; succ : Nat -> Nat }
declared Nat
thena spine> open Nat
opened Nat
thena spine> :theorem natRefl : ∀ (n : Nat) -> Eq {0} Nat n n
proving natRefl : ∀ (n : Nat) -> Eq {0} Nat n n
thena spine> attack
thena spine> by-induction
subgoals: zeroMethod, succMethod
subgoals: zeroCase
subgoals: succCase
warning: n shadows an outer binder of the same word, which no word reaches now — walk up to that binder and rename it to give it one
```

The warning is the split doing its job: each case re-binds `n` as the
constructor it stands for, which is what makes `zeroCase` a different goal from
`succCase`, and the outer binder loses its word in the bargain.

**It takes no argument**, which is the whole of it: the rule was told nothing
and the subject of the split is the binder its own head bound. Being nullary it
is also a candidate for a bare `step`, where it sits just below `intro` —
introducing is the less committal move, so a search takes that first and
reaches the case split on the way back.

`ident-term` wants a binder's identity and not a word. A written word carries no
variable, so `ident-term "a"` fails and says so: there is nothing for it to
mean, and inventing a variable would build a term that mentions a binder which
is not there. **A binder position in a pattern is the one thing that hands you
an identity carrying a variable** — `name-ident n` deliberately does not, since
a name is a word and a rule that holds one means that word.

**And a body goes back under a binder with `make-forall`, `make-lambda` or
`make-let`.** This is the reverse of the pattern, for the rule that does *not*
`intro`: it abstracts the variable out of the body again.

```
rule rebind core`∀ (${x} : ${s}) -> ${e}` at ? _ : _ :-
  do g = make-forall x s e
     claim "rebuilt" g
```

```
thena spine> :theorem t : Type₀
proving t : Type₀
thena spine> rebind core`∀ (A : Type₀) -> A`
thena spine> :where
focus
  let ? t : Type₀ in
path
  root ▸ rebuilt
context
  rebuilt : ∀ (A : Type₀) -> A
type
  Type₀
```

`make-lambda` is the same three arguments at a `λ`, and `make-let` takes a
fourth — `make-let x v T E` — because a `let` holds its bound value. The first
argument is the binder's *identity*, which is what `${x}` binds: it carries the
variable the body refers to, and that variable is what says which occurrences
the binder takes. A plain word there, `make-forall "B" s e`, binds nothing — the
binder stands over a body that does not mention it, and if the body came off a
pattern its variable stays loose, so `claim` refuses the term and names the
variable that is not in scope.

**A word your rule read off a binder is renumbered when it lands.** `intro x`
with an `x` that came off the goal treats the word the way a bare `intro` does
— the system found it, so it is made free in the scope the binder lands in. On
a goal `∀ (A : Type₀) -> …` where `A` is already bound you get `A1`, not a
second `A` and a shadowing warning. A word *you* wrote, `intro "A"`, is still
used as given.

**What you type at the prompt is a block**, so a binding lives for the entry and
dies with it:

```
thena spine> h = here ; claim "k" core`Type₀` ; goto h
```

An entry may span lines. Open it with `:{` and close it with `:}`, each alone
on its line, and the lines between are one entry — separated by the offside
rule, so they need no `;`:

```
thena spine> :{
         ... h = here
         ... claim "k" core`Type₀`
         ... goto h
         ... :}
```

`:{` and `:}` are the only place the REPL asks for anything unusual, and they
are GHCi's spelling.

## 5. `instral` has types, and they are checked when a file loads

```
String   Name   Ident   Int   Char   Bool   Level
List a   Option a   (a, b)   a -> b
Surface   Core   Development
```

Nothing is annotated unless you want it to be: a rule's type is inferred from its
head predicates, its patterns and the ops its body uses. **A base that does not type check
is not installed**, and the previous rules stay in place.

```
thena spine> :load bad.thena.rules
the rules do not type check:
  bad, instruction 1: wanted Core, got Surface
```

Two rules about types worth knowing:

- **`Name` is not `String`.** A string literal is accepted at either, so
  `fresh-name "h"` needs nothing; a *variable* going from a name to a string is
  written down, with `name-text`.
- **`Ident` is a binder, not a word.** It is what `intro` takes: a word, and —
  when a rule got it by taking a binder apart — the variable that binder was
  opened at, which `intro` then adopts instead of making a second one. A string
  literal is accepted here too, and means *this word, no variable*; a `Name`
  variable is written down, with `name-ident`.
- **Inference is Hindley-Milner.** A rule or function is generalised, so
  `rule ignore x :- do say "ignored"` can be used at a `Name` in one place and a
  `Core` in another with no signature. **A local is not generalised**: a lambda
  bound in a body is used at one type unless you annotate it.
- **A signature is documentation that is checked.** A promise the body does not
  keep is reported against the signature:

```
thena spine> :load over.thena.rules
the rules do not type check:
  signature f/1: the signature says any type here, but the body needs Core
```

You can ask what fits a type:

```
thena spine> :accepts String
  ignore/1 : a -> ()   (rule)
  twice/1 : String -> String
thena spine> :produces String
  twice/1 : String -> String
```

The signatures shown are the inferred ones, functions included.

`:matches` asks the other question — what applies to *this development* — and a
rule qualifies there because its head passes, not because its signature fits.

## 6. Declaring an object language

A language is declared in a **proof module**, not in a rule file, with a block
of its own notation. The block generates an ordinary datatype, so a term of the
language is an ordinary Thena value:

```
module Stlc where

x : Token String
x = /[a-z][a-zA-Z0-9']*/

language LC, M, N, E where
  var : x as occurrence -> x
  abs : x as binder     -> ( λ x : T . E[x] )
  app                   -> ( M N )
```

- **`` LC`…` `` is a term of it**, in a surface term and in `instral` alike, and
  it is the constructor application the text denotes:
  `` LC`( λ x : ι . x )` `` is `abs "x" base (var "x")`.
- **In a rule it reads two ways, and they are not the same kind of thing.**
  Written in an operand it is a *surface* term, exactly as it is in a module's
  text, so a rule puts one into the proof by elaborating it:
  `` elaborate LC`( ${t} ${t} )` ``. Written in a pattern it matches a `Core`,
  because a term of `LC` *is* a `Core` — there is no type per language and
  nothing to coerce.
- **In a pattern it matches**, and `${…}` binds what stands in its slot:

  ```
  rule beta LC[app]`( ( λ ${x} : ${A} . ${B} ) ${N} )` :- do …
  ```

- **Load the module before the rule file that uses its tag.** A rule file is
  read with the grammars the session already has.
- **A tag resolves like any other name.** A language inside a `namespace` is
  reached by its word wherever that namespace is open — inside the block, or
  after an `open` — and by its path always: `` A.LC`( f g )` ``, brackets
  included. `open … renaming` renames a tag as it renames anything else, and two
  opened namespaces offering one tag is refused rather than chosen.
- **A rule file writes its own `open` lines for this**, in the same five forms,
  and the session's own `open`s do not reach it — a rule base means the same thing
  whatever happened to be open when it was loaded. Without one, write the tag
  whole, which always works:

  ```
  rule base inspecting where

  open Stlc.Syntax

  rule describe LC[var]`${s}` :- do
    say (concat "a variable called " s)
  ```

**A metavariable belongs to its language.** `M`, `N` and `E` above are `LC`'s,
and nothing outside `LC`'s namespace sees them until it is opened — so two
languages may both call a metavariable `e`, and a block that writes another
language's letter opens it first:

```
language Ty, T, S where
  base  -> ι
  arrow -> ( T -> S )

open Ty

language LC, M, N, E where
  abs : x as binder -> ( λ x : T . E[x] )     -- T is Ty's, and Ty is open
```

A language's own name needs no `open`. **Inside a rule or a derivation you open
nothing**: a slot carries its language from the declaration, so at a `Ty`
position only `Ty`'s letters are read. Forget an `open` and the word becomes a
terminal — a legitimate notation — and you are warned rather than refused.
`DECISIONS.md` has the whole decision.

**A token class is scoped the same way.** `x : Token String` may be written
inside a `namespace` beside the block that reads it, and a block that cannot see
a class reads its word as a terminal and is warned, exactly as for a letter. The
names generated from a class carry the class's **whole name**, path included —
`A.LC.fv.A.x` for a class `A.x` — so **one language may reach two classes both
written `x`**, which is what a relation between two modelled languages needs.
What you see is the shortest ending that still means it, so `fv.x` wherever the
language is open.

`language` in a rule file is a syntax error. MS5 declared languages there, with a
type of their own and a coercion `surface-of`; both are gone.

### Naming a premise, and writing it in a later one

A rule's premise may be given a name, and the name is what the argument it binds
is called:

```
judgment check = Γ ⊢ M ⇐ T where

  CheckRule:  p1 : Γ ⊢ M : T
              p2 : ⊢ Γ , M , T by p1 valid
              --------------------------
              Γ ⊢ M ⇐ T
```

**A name is in scope for every premise after it**, on the same line or a later
one, wherever a term of that premise's own type can be written — and in the
conclusion. So
`CheckRule`'s second premise is a statement *about the derivation the first one
names*, which is the dependence a rule needs and could not state before:

```
CheckRule : ∀ (Γ : Ctx) (M : LC) (T : Ty) (p1 : typing`${Γ} ⊢ ${M} : ${T}`)
              -> Valid`⊢ ${Γ} , ${M} , ${T} by ${p1} valid`
              -> check`${Γ} ⊢ ${M} ⇐ ${T}`
```

- **An unnamed premise is still `d1`, `d2`, …** by its position.
- **A name may not be a metavariable of any grammar**, nor a type the rule
  mentions, nor another premise's name — so a name in a premise means exactly
  one thing.

### `notation`: a spelling for a function

A judgment rule writes its indices in object notation, so it can only say what
the grammar's productions build — and those are constructors. A `notation` block
gives a declared **function** a production too.

**A `notation` production names its own arguments, and position is what
identifies them.** The first name is the first argument of the thing being
spelled, and the names are local — nothing requires them to match how the
declaration spells its own binders. A word of the spelling is a slot exactly
when it is one of those names, and every other word is literal text.

```
context Ctx, Γ, Δ where
  empty  -> ·
  bindTm -> Γ , x : T
  bindTy -> Γ , X <: T

append : Ctx -> Ctx -> Ctx
append = …

notation Ctx where
  append a b -> a ∪ b
```

`a ∪ b` then parses wherever a `Ctx` is expected, a rule's index included, and
elaborates to `append` applied to what the two slots read — which is what lets a
rule write the paper's `Γ, X<:Q, Δ ⊢ T <: S`.

**The names need not be metavariables of any grammar, and that is the point.**
They used to have to be: a slot was a word that happened to be some grammar's
metavariable, so `Ctx` had to declare a second one, `Δ`, for a two-argument
function to be spellable at all. A grammar now declares the words the *language*
needs and nothing more.

- **The datatype is untouched.** `Ctx` still has the three constructors its own
  block declared, and the eliminator, the lookup relations and the generated
  substitution all see what they saw before. A joining *constructor* would
  instead make `Ctx` a tree, so a production with two slots of the context's own
  sort stays refused.
- **It is a separate block because of scoping**: `append`'s type mentions `Ctx`,
  which the `context` block declares, so the function cannot be written above
  that block.
- **The function must be declared, must not already be a production, and must
  return the grammar's datatype.** Its arguments are matched to the parameter
  list by position, so there must be exactly as many names as arguments, no name
  twice, and every name written somewhere in the spelling — an argument with
  nowhere to be written could not be given.
- **A slot's type is read off the declaration, not checked against the
  spelling**, so the two cannot disagree. The one thing a declaration cannot say
  is which token class a `String` argument reads, since several classes may share
  `String`; that parameter is ascribed, `( v : X )`, and nothing else may be.
- **Every term a rule mentions must be a named global with a declared notation.**
  No inline lambda, no inline `elim`.
- **A stuck application prints in the notation**, so `:show` of the rule above
  prints ``sub`${Γ} ∪ ${Δ} ⊢ ${T} <: ${S}` ``; a closed context reduces to its
  constructors and prints as a context.

**The substitution notation is one of these.** `E[x -> M]` is a `notation` block
the generator writes for you, beside the substitution functions themselves:

```
notation LC where
  LC.subst.x e (x : x) n -> e [ x -> n ]
```

The middle parameter is the one that is ascribed: it reads a *name* of the class
`x`, and `LC.subst.x`'s declaration says only `String` there.

So it is an ordinary production — it works in a term literal, not only in a rule,
and a stuck substitution prints in it. **The comma list `E[x -> M, y -> N]` is
not**: simultaneous substitution takes a list per class, which no grammar spells,
so that form stays sugar inside a rule.
**And it comes in two spellings, because the bare one names no class.** What you
write between the brackets is a name, not a class, so for a language that reaches
two classes sharing a word — `Source.x` and `Target.x`, which is what a relation
between two modelled languages reaches — the two brackets have the same text and
a term written with one parses two ways. The second spelling says which class:

```
E[x -> M]                            the bare one, unchanged
E[LC.x: x -> M]                      the same substitution, saying which class
C[Source.x: x -> M, Target.x: x -> P]   a comma list, one pair per class
```

The qualifier is the class's **whole name**, and it is written in front of the
name being replaced. Every class gets both spellings, so the bare one stays what
you write whenever it is unambiguous — which is every language that reaches one
class of each word.

## 7. Splices: holes in a written core term

A written core term may have holes, filled from `instral` bindings when the
instruction runs:

```
rule arrow-demo :-
  do d = resolve-core core`Type₀`
     t = resolve-core core`${d} -> ${d}`
     claim "k" t

rule level-demo :-
  do l = level 2
     u = universe-at l
     t = resolve-core core`${u} -> ${u}`
     claim "big" t
```

```
thena spine> arrow-demo
thena spine> level-demo
thena spine> :show
  let ? k : Type₀ -> Type₀ in
  let ? big : Type₂ -> Type₂ in
▶ let ? t : Type₀ in
  t
```

**A splice stands for what the grammar expects in that position**, so the
template is parsed when the file loads and only the values wait. A term position
wants a `Core` and a name position — a binder, a `let`, a claim — wants a
`Name`, and both are checked at load:

```
rule wrong :-
  do d = resolve-core core`Type₀`
     t = resolve-core core`λ (${d} : ${d}) -> ${d}`
```

```
the rules do not type check:
  wrong, instruction 2: wanted Name, got Core
```

**A level argument is the third position**, and it takes a splice of its own:
`core`Empty {${l}}`` is `Empty` at a level the rule is holding. To build a
*universe* at one you need no splice — `level ‹n›` or `fresh-level`, then
`universe-at`, then splice the term — but a global's level arguments are
written out at every use, so nothing composes into those and this is how they
are reached:

```
rule by-reflexivity at ? _ : core`Eq {${l}} ${A} ${a} ${b}` :-
  do t = resolve-core core`refl {${l}} ${A} ${a}`
     ; fill t
     ; solve
```

```
thena spine> :theorem t : Eq {1} Nat zero zero
thena spine> by-reflexivity
already equal
thena spine> qed
t : Eq {1} Nat zero zero   ∎
```

The same clause with `{0}` written in place of both splices proves that theorem
at level zero and is stuck at level one.

**`` surface`…` `` takes no splice.** The core grammar does, and so does an
object language's region (§6).

## 8. REPL commands are not a language

A **bare word acts** and a **word with a colon looks**. The colon commands manage
the session or show you something; `:help` lists them. Everything else you type
is `instral`, which is why there is no separate REPL grammar to learn.

The one exception is `:goal`, which is a colon command that changes the
development. It is known and kept deliberately for now.

## 9. Where this is written down

`DECISIONS.md` at the repository root records each of these as a decision, with
the shortest example that shows it, in the order they were taken.
