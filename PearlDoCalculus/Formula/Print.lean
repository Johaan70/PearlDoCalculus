/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
import PearlDoCalculus.Formula.Conditional

/-!
# Printing an expression

**Display only.** The functions of this file turn an expression of the do-calculus into
text. Nothing about them is proved: they are not verified, and a printed formula is
correct only as far as the printer is (`docs/design-formula.md`, unit 3). The theorems
are about the expressions (`Formula.idFormula_derives`, `Formula.idcFormula_derives`), not
about the text.

**Text** (`render name e`), with the variable names `name : V → String` and the sets
listed in the order of `V`:

* `prob Y Z X` is `P(Y | Z, do(X))`, without the empty parts: `P(y)`, `P(y | z)`,
  `P(y | do(x))`;
* `one` is `1`, `mul` is `·`, `div` is `/`, and `sum S e` is `Σ_{S} e`, with `Σ_∅` for the
  empty set;
* every operand that is not a `prob` term or `1` is put in parentheses, with two
  exceptions: the right factor of a product that is itself a product, so that
  `a · (b · c)` is `a · b · c`, and a sum directly under a sum, `Σ_{m} Σ_{y} …`. So the
  body of a sum is in parentheses unless it is a single term, and `Σ` never reaches
  further than it seems to.

**Bound variables.** `sum S e` reads the variables of `S` at new values. Such a variable
is printed with one more prime than outside the sum when it is already in use there: when
the whole expression reads it (a free variable), or an enclosing sum binds it. So the
front-door formula prints as `Σ_{m} (P(m | x) · (Σ_{x'} (P(y | x', m) · P(x'))))`: the
bound `x` is `x'`, and `m`, bound only once and not free, keeps its name.

**Lean syntax** (`toLean num e`): the expression as a term, `(.sum {2} (.mul …))`, with
the vertex numbers `num v`. The certificates of `lake exe idcheck` contain this term, and
the kernel checks that it is the computed formula. An error in `toLean` makes a certificate
fail to check; it cannot make it state something false.

**Main results.** `Formula.render`, `Formula.toLean`.
-/

open PearlDoCalculus DoCalc

namespace Formula

variable {V : Type*} [LinearOrder V] [DecidableEq V]

/-! ## Text -/

/-- `k` primes. -/
def primes (k : ℕ) : String := String.ofList (List.replicate k '\'')

/-- The names of the variables of `S`, in the order of `V`, separated by commas. -/
def setText (name : V → String) (S : Finset V) : String :=
  ", ".intercalate ((S.sort (· ≤ ·)).map name)

/-- `s` in parentheses unless `e` is a `prob` term or `1`. -/
def parenAtom (e : Expr V) (s : String) : String :=
  match e with
  | .prob _ _ _ | .one => s
  | _ => "(" ++ s ++ ")"

/-- The text of `e`, where `p v` is the number of primes of `v` and `used` the variables
in use outside `e`. -/
def renderAux (name : V → String) : (V → ℕ) → Finset V → Expr V → String
  | p, _, .prob Y Z X =>
    let nm := fun v => name v ++ primes (p v)
    let parts := (if Z = ∅ then [] else [setText nm Z]) ++
      (if X = ∅ then [] else ["do(" ++ setText nm X ++ ")"])
    "P(" ++ setText nm Y ++ (if parts.isEmpty then "" else " | " ++ ", ".intercalate parts) ++
      ")"
  | _, _, .one => "1"
  | p, used, .mul a b =>
    parenAtom a (renderAux name p used a) ++ " · " ++
      (match b with
        | .mul _ _ => renderAux name p used b
        | _ => parenAtom b (renderAux name p used b))
  | p, used, .div a b =>
    parenAtom a (renderAux name p used a) ++ " / " ++ parenAtom b (renderAux name p used b)
  | p, used, .sum S a =>
    let p' := fun v => if v ∈ S ∧ v ∈ used then p v + 1 else p v
    let nm := fun v => name v ++ primes (p' v)
    (if S = ∅ then "Σ_∅ " else "Σ_{" ++ setText nm S ++ "} ") ++
      (match a with
        | .sum _ _ => renderAux name p' (used ∪ S) a
        | _ => parenAtom a (renderAux name p' (used ∪ S) a))

/-- **The text of an expression** (display only, not verified), with the variable names
`name`. -/
def render (name : V → String) (e : Expr V) : String :=
  renderAux name (fun _ => 0) e.free e

/-! ## Lean syntax -/

/-- A `Finset` literal, `∅` or `{a, b, …}`, with the numbers `num v` in the order of `V`. -/
def setLit (num : V → String) (S : Finset V) : String :=
  if S = ∅ then "∅" else "{" ++ ", ".intercalate ((S.sort (· ≤ ·)).map num) ++ "}"

/-- **The expression as a Lean term** (not verified; the certificates check its output). -/
def toLean (num : V → String) : Expr V → String
  | .prob Y Z X => "(.prob " ++ setLit num Y ++ " " ++ setLit num Z ++ " " ++ setLit num X ++ ")"
  | .one => ".one"
  | .mul a b => "(.mul " ++ toLean num a ++ " " ++ toLean num b ++ ")"
  | .div a b => "(.div " ++ toLean num a ++ " " ++ toLean num b ++ ")"
  | .sum S a => "(.sum " ++ setLit num S ++ " " ++ toLean num a ++ ")"

/-! ## Checks of the printer -/

/-- The front-door formula `Σ_m P(m | x) · Σ_x P(y | x, m) · P(x)` over
`x = 1`, `m = 2`, `y = 3`: the inner sum rebinds `x`. -/
private def fdText : Expr (Fin 4) :=
  .sum {2} (.mul (.prob {2} {1} ∅) (.sum {1} (.mul (.prob {3} {1, 2} ∅) (.prob {1} ∅ ∅))))

private def fdName : Fin 4 → String := fun v => #["u", "x", "m", "y"][v.val]!

#guard render fdName fdText = "Σ_{m} (P(m | x) · (Σ_{x'} (P(y | x', m) · P(x'))))"
#guard render fdName (.div (.prob {3} ∅ {1}) (.sum ∅ (.sum {3} (.prob {3, 2} ∅ ∅)))) =
  "P(y | do(x)) / (Σ_∅ Σ_{y'} P(m, y'))"
#guard toLean (fun v : Fin 4 => toString v.val) fdText =
  "(.sum {2} (.mul (.prob {2} {1} ∅) (.sum {1} (.mul (.prob {3} {1, 2} ∅) (.prob {1} ∅ ∅)))))"

end Formula
