# Design note: the identifying formula

*30 November 2026. An owner-approved phase in five units. Simplification of the formulas
is a later phase.*

## Goal

The ID check and the IDC check compute (`docs/design-computable.md`), and the triangles
`DoCalc.docalc_triangle` and `Computable.idcCheckC_triangle` say that a yes gives a
derivation of the effect into an observed expression without `do`. But that expression is
only shown to exist: `DoCalc.docalc_complete` builds it inside a proof, by choices that do
not compute. A vertex of maximal rank comes from `Finset.exists_max_image`, and the list of
c-components from `Finset.toList`. This phase builds the expression with functions that
compute, and proves that the expression they return is the derivable one:

1. **The formula for `P(Y | do(X))`.** A function `Formula.idFormula G U X Y : Expr V` that
   follows the steps of `IdAlgo.idCheck`, with
   `idCheck G U X Y = true → Derives G U (Expr.query Y X) e ∧ e.DoFree ∧ e.vars ⊆ Uᶜ` for
   `e = idFormula G U X Y`, under the hypotheses of `docalc_complete`.
2. **The formula for `P(Y | do(X), W)`.** `Formula.idcFormula G U X Y W`, with the same
   statement for `Computable.idcCheckC` and `.prob Y W X`.
3. **A printer** from `Expr` to text, with the variable names of the input file. It is
   display only and is not verified.
4. **The tool.** `lake exe idcheck` prints the formula after `yes`. `--certify` adds a
   theorem that the printed expression is derivable.
5. **Examples.** On the front-door and back-door graphs, theorems that the computed
   expression evaluates to the textbook formula in every model with a positive observed
   marginal.

Nothing proved changes. The public results and the frozen files stay as they are, and no
constructor is added to `Derives`. The new files are leaves of the import graph.

## Files and names

The new files are in a new folder `PearlDoCalculus/Formula/`, namespace `Formula`. The
root file imports them after `Graphoid`.

* `Formula/Block.lean` (unit 1). `childless`, `blockN`, `blockExpr`, `identN`, `topExpr`,
  with their specifications `blockN_spec`, `identN_spec`, `topExpr_spec`.
* `Formula/Effect.lean` (unit 1). `components`, `effectSet`, `effectComponents`,
  `idFormula`, `idFormula_derives`.
* `Formula/Conditional.lean` (unit 2). `idcFormula`, `idcFormula_derives`.
* `Formula/Print.lean` (units 3 and 4). `render` (text) and `toLean` (Lean syntax), and,
  for the certificates, `Expr.beq` with a `DecidableEq (Expr V)` instance.
* `Examples/Formula.lean` (unit 5).
* `Tool/IdCheck.lean` (unit 4) and `examples/backdoor.txt`.

## The choices, made computable

The functions take a `[LinearOrder V]` next to `[DecidableEq V]`. The order is used only to
choose: `Finset.max'` needs no `DecidableEq`, so every `Finset` operation keeps the
`DecidableEq V` instance that the existing definitions use. A prototype confirmed that the
local `DecidableEq V` is the instance found for `T \ U` when both are in scope. On `Fin n`
the order is the order of the numbers, and the tool numbers the vertices in a topological
order (latents first).

* **The vertex of the block step.** `childless G U T` is the largest vertex in the order
  among those of `T ∖ U` with no child in `T ∖ U`, or `none`. It is `none` exactly when
  `T ∖ U = ∅` (`DoCalc.exists_childless` gives a candidate).
* **The c-components.** `components H U S n D` lists the components of `D` by taking the
  largest `y ∈ D`, putting `C_y = IdAlgo.ccIn H U S {y}` in front, and continuing with
  `D ∖ C_y`. The fuel `n` is `|D|`. The list has no repetition, and it needs neither
  `Finset.toList` nor `Finset.sort`. `List.mergeSort` is defined by well-founded recursion
  and does not reduce in the kernel, while `Finset.max'` does (checked in the prototype).

All recursions are structural on a fuel argument, as in `IdAlgo.identifyN`, so `decide`
and `#eval` both run them.

## Unit 1: the formula for an effect

The function follows the proof of `docalc_complete`, step by step.

* **The block step** (`blockN G U S n T`, the computable form of `Derives.block_step`).
  Tian's recursion on a childless vertex `m` of `T ∖ U`:
  - if there is no such vertex, `1`;
  - otherwise, with `R = Σ_m Q[T]`, the expression `E` for `T ∖ {m}` with `R`
    substituted for its `prob` terms, multiplied by `Q[T] / R` when `m ∈ S`.

  `blockN_spec`: for `S` closed in `T` and `|T ∖ U| ≤ n`, the result is an expression in
  `Q[T]` alone (`OnlyProb`) over observed variables, and `Q[T ∩ S]` derives it. The proof
  is the proof of `block_step` with the chosen vertex.
* **A run of IDENTIFY** (`identN G U n T C`, following `IdAlgo.identifyN`). With
  `A = ancIn G T C`: if `A = C`, the `anc` step `Σ_{(T ∖ A) ∖ U} Q[T]`; otherwise the
  expression for `C` from `T' = ccIn G U A C`, with the block expression of `Q[T']` in
  `Q[A]` substituted, and then the `anc` expression of `Q[A]` in `Q[T]`.
  `identN_spec`: if `identifyN G U n T C = true` (with `C ⊆ T` and `T` closed under latent
  parents), the result is an expression in `Q[T]` and `Q[C]` derives it. The proof follows
  `IdAlgo.identifyN_sound`, with `Derives.anc_step`, `blockN_spec` and
  `Derives.substProb` in place of the constructors of `IdentifyDerives`.
* **From `V`** (`topExpr G U C`, following `IdAlgo.identifyTop`): the block step from
  `V` to `ccIn G U V C`, then the run. When `identifyTop G U C = true`, `Q[C]` derives
  `topExpr G U C`, an expression in `Q[V] = P(O)`, so it has no `do`.
* **The effect.**

  ```lean
  def effectSet (G : DAG V) (U X Y : Finset V) : Finset V :=
    (ancIn (cutIn G X) Finset.univ Y \ U) \ X
  def idFormula (G : DAG V) (U X Y : Finset V) : Expr V :=
    .sum (effectSet G U X Y \ Y) (prodExpr ((effectComponents G U X Y).map (topExpr G U)))

  theorem idFormula_derives (G : DAG V) (U X Y : Finset V)
      (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u) (hXO : X ⊆ Uᶜ) (hY : Y ⊆ Uᶜ)
      (hXY : ∀ y ∈ Y, y ∉ X) (h : idCheck G U X Y = true) :
      Derives G U (Expr.query Y X) (idFormula G U X Y) ∧
        (idFormula G U X Y).DoFree ∧ (idFormula G U X Y).vars ⊆ Uᶜ
  ```

  The hypotheses are those of `docalc_complete`, except that the check replaces
  identifiability. The proof is the proof of `docalc_complete`: the outer frame
  `Derives.query_ancIn`, the factorization `Derives.qExpr_factor_list` over the list of
  `components` (pairwise disjoint, each a `C_y` with `y ∈ D`, covering `D`), and
  `Derives.prodExpr_map` with `topExpr_spec` for each factor.

On the front-door graph (`u → x`, `u → y`, `x → m → y`) the prototype computes

  `Σ_m [Σ_x P(x,m,y) / Σ_y P(x,m,y) · Σ_m Σ_y P(x,m,y) / Σ_x Σ_m Σ_y P(x,m,y) · 1]
     · [Σ_∅ (Σ_y P(x,m,y) / Σ_m Σ_y P(x,m,y) · 1) · 1]`,

which is `Σ_m P(m | x) Σ_{x'} P(y | x', m) P(x')`, written in Tian's c-factors. Removing
the `Σ_∅`, the factors `1` and the ratios of sums is the simplification of the later phase.

## Unit 2: the formula for a conditional effect

With `M = movedSetC G X Y W` and `e = idFormula G U (X ∪ M) (Y ∪ (W ∖ M))`,
`idcFormula G U X Y W = e / Σ_Y e`. `idcFormula_derives` has the hypotheses of
`Idc.idcCheck_derives`, with `idcCheckC G U X Y W = true`. The proof is that of
`idcCheck_derives`: `Idc.derives_frame` (after `Computable.movedSetC_eq`), with
`idFormula_derives` in place of `docalc_complete`.

## Unit 3: the printer

`render (name : V → String) (e : Expr V) : String`, with `[LinearOrder V]` to list each set
in order.

* `prob Y Z X` is `P(Y | Z, do(X))`, leaving out the empty parts: `P(y)`, `P(y | z)`,
  `P(y | do(x))`.
* `one` is `1`, `mul` is `·`, `div` is `/`, and `sum S e` is `Σ_{S} e`, with `Σ_∅` for the
  empty set. Parentheses go around every operand that is not a `prob` or `1`.
* **Bound variables.** `sum S e` reads the variables of `S` at new values. A variable is
  printed with a prime, one more for each enclosing `sum` that binds it, when the
  expression also reads it outside that `sum`: in `Σ_{x'} P(y | x', m) P(x')` the `x` of
  the query stays `x`. Variables that occur only bound keep their names.

The printer is **display only**. It is not verified, and the documentation says so. A
separate printer `toLean` writes the expression as Lean syntax (`.sum {2} (.mul …)`). The
certificates check that output with the kernel (unit 4), so an error in `toLean` makes a
certificate fail rather than state something false. The connection between the text and
the Lean term is still the unverified printers.

## Unit 4: the tool

The generated Lean file imports `PearlDoCalculus.Formula.Print` and also prints
`render names (idFormula …)` (or `idcFormula`) and its `toLean` form. The tool prints

```
yes
P(y | do(x)) = Σ_{m} …
```

and, for IDC, `moved: {…}` and then `P(y | m, do(x)) = …`. For `no` there is no formula.

With `--certify` and the answer `yes`, the certificate also contains

```lean
def formula : DoCalc.Expr (Fin n) := <the toLean output>
theorem formula_eq : Formula.idFormula G U X Y = formula := by decide
theorem formula_derives : DoCalc.Derives G U (DoCalc.Expr.query Y X) formula ∧
    formula.DoFree ∧ formula.vars ⊆ Uᶜ
```

`formula_eq` needs `DecidableEq (Expr V)`. A derived instance gets stuck in the kernel on
the `▸` of its `Finset` cases (checked in the prototype), so `Formula/Print` defines a
Boolean equality `Expr.beq` by structural recursion, proves `Expr.beq_iff_eq`, and builds
the instance with `decidable_of_iff`. On the front-door graph `decide` checks the formula in
about a second.

## Unit 5: examples

`Examples/Formula.lean`, on the front-door graph `Examples.Computable.fdG` (`u = 0`,
`x = 1`, `m = 2`, `y = 3`, `U = {u}`) and a back-door graph `bdG` (`z = 0`, `x = 1`,
`y = 2`, with `z → x`, `z → y`, `x → y`, no latents).

* The textbook formulas as expressions:
  `fdKnown = Σ_m P(m | x) · Σ_x P(y | x, m) · P(x)` (the inner sum rebinds `x`) and
  `bdKnown = Σ_z P(y | z, x) · P(z)`.
* Pearl's derivations of them in the do-calculus, by hand (`fd_derives_known`,
  `bd_derives_known`). They use marginalization, the chain rule, rules 2 and 3, with the
  side conditions by `decide`.
* The computed formulas, by `decide` (`fd_idFormula`, `bd_idFormula`: `idFormula … = …`
  as literals).
* **The theorems of the unit** (`fd_formula_eval`, `bd_formula_eval`): for every family of
  value types and every model on the graph with a positive observed marginal,
  `eval M (idFormula …) = eval M fdKnown` (resp. `bdKnown`). By soundness of derivations,
  both sides equal `P(y | do(x))`.

## Risks

* **Kernel time.** The certificates evaluate `idFormula` in the kernel. On the
  front-door graph this takes about a second. On larger graphs the formula can grow
  exponentially in the depth of the recursion, since substitution copies terms. The tool
  computes it with `#eval`, and only the certificate needs the kernel.
* **Size of the output.** The raw formulas are long (see the front-door example). They are
  correct and derivable. Making them short is the later phase.

## The commits

One commit and tag per unit, each after `scripts/check.sh` says `CHECK OK`: this note
(`v4.274`), unit 1 (`v4.275`), unit 2 (`v4.276`), unit 3 (`v4.277`), unit 4 (`v4.278`),
unit 5 (`v4.279`). Then stop and report.

## Progress

* `v4.274`: this note.
* `v4.275`: unit 1, `Formula/Block` and `Formula/Effect`.
* `v4.276`: unit 2, `Formula/Conditional`.
* `v4.277`: unit 3, `Formula/Print`. A sum keeps the parentheses around its body
  unless the body is a single term or another sum, so `Σ` never reaches further than it
  seems to.
* `v4.278`: unit 4, the tool and `examples/backdoor.txt`; `Expr.beq` and the instance are in
  `Formula/Print`. The tool prints the equation with `Formula.renderEquation`, which also
  primes the variables of the query when a sum binds them: in
  `P(y | m, do(x)) = Σ_{x'} …` the right side alone does not read `x`. All certificates of
  the examples check, Example C (a no) in about 16 seconds, and a certificate with a
  changed term fails at `formula_eq`.
* `v4.279`: unit 5, `Examples/Formula`, in the namespace `Examples.FormulaExamples`
  (`Examples.Formula` would hide the namespace `Formula` inside the file). The file builds
  in about 17 seconds. The phase is done.
