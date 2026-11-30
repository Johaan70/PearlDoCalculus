# PearlDoCalculus

[![Build](https://github.com/Johaan70/PearlDoCalculus/actions/workflows/build.yml/badge.svg?branch=main)](https://github.com/Johaan70/PearlDoCalculus/actions/workflows/build.yml)

A Lean 4 formalization, on Mathlib, of Pearl's causal identification theory for finite
graphs: from d-separation to the completeness of the ID algorithm and of the do-calculus
for identification.

**License:** Apache 2.0 ([LICENSE](LICENSE))  
**Author:** Johan Magnus Aanderaa  
**Status:** v4.279. The proofs are complete: no `sorry`, the main results use only Lean's
three standard axioms, and a clean build prints no warnings. No external expert has
reviewed the definitions yet. The completeness of the do-calculus for identification is
proved as well ([design note](docs/design-docalc-completeness.md), folder
`PearlDoCalculus/DoCalc/`). The IDC check for conditional effects is proved sound, and
when it says yes the effect is derivable in the do-calculus ([design note](docs/design-idc.md),
folder `PearlDoCalculus/Idc/`, audit `verification/AuditIdc.lean`), and it is complete:
the IDC check says yes exactly when the conditional effect is identifiable, exactly when it
is derivable (`Idc.idc_triangle`, `Idc/Complete`).
Next, the checks are made to compute on concrete graphs
([design note](docs/design-computable.md), folder `PearlDoCalculus/Computable/`):
d-separation is decided by the Bayes-ball search (`Computable.dsepSetB_iff`), and the IDC
check computes as `Computable.idcCheckC`, proved equal to `Idc.idcCheck`; both checks run
by `decide` on the bow, the front-door graph and Example C
([Examples/Computable](PearlDoCalculus/Examples/Computable.lean)), and a command-line
tool runs them on a graph in a text file (below).
Next, conditional independence is treated as a graphoid, for joint laws and for
d-separation ([design note](docs/design-graphoid.md), folder `PearlDoCalculus/Graphoid/`):
`Graphoid.CondIndep` for any joint law, with the causal-model version as a special case,
satisfies the semi-graphoid axioms, and intersection under positivity (with a
counterexample without it); d-separation of sets satisfies the same axioms, and
intersection (with no positivity) and composition (`Graphoid/DSep`).
Next, the checks write out the identifying formula: a computed expression, proved
derivable from the effect when the check says yes, printed by the tool
([design note](docs/design-formula.md), folder `PearlDoCalculus/Formula/`). For
`P(Y | do(X))` this is `Formula.idFormula`, with `Formula.idFormula_derives`, and for
`P(Y | do(X), W)` it is `Formula.idcFormula`, with `Formula.idcFormula_derives`.
`Formula.render` prints an expression as text; it is display only and not verified. On
the front-door and back-door graphs the computed expression evaluates to the textbook
formula in every model with a positive observed marginal
([Examples/Formula](PearlDoCalculus/Examples/Formula.lean)).

## What is proved

The headline result is the completeness of the ID algorithm, in
[`Hedge/Complete.lean`](PearlDoCalculus/Hedge/Complete.lean):

```lean
namespace Hedge

variable {V : Type*} [DecidableEq V] [Fintype V]

theorem idCheck_iff (G : DAG V) (U X Y : Finset V) (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u)
    (hXO : X ⊆ Uᶜ) (hY : Y ⊆ Uᶜ) (hXY : ∀ y ∈ Y, y ∉ X) :
    idCheck G U X Y = true ↔
      ∀ (α : V → Type) [∀ v, Nonempty (α v)], Identifiable G α Uᶜ X Y
```

`G` is a finite directed acyclic graph. The vertices in `U` are hidden (latent) and have no
parents (`hroot`); `X` and `Y` are disjoint sets of observed vertices. `idCheck` is a
computable function with the answer yes or no. It is the ID algorithm as a check: Tian's
IDENTIFY, run on each c-component of the ancestors of `Y` in the graph without the edges
into `X`. On a small concrete graph, `by decide` evaluates it.
`Identifiable G α Uᶜ X Y` says that `P(Y | do(X))` is determined by the observed data: any
two causal models on `G` with value types `α` that have the same, everywhere positive,
distribution on the observed vertices `Uᶜ` have the same `P(Y | do(X))`. A causal model
(`CausalModel`) has finite value types and one probability kernel per vertex, given its
parents.

So the theorem says: the check answers yes exactly when the effect is identifiable for every
choice of nonempty value types. For the direction from no to not identifiable, the proof
builds, for every hedge, two models that agree on the data but not on the effect. It needed a
repair of one step of the published argument, as we read it: see
[notes/tails-gap.md](notes/tails-gap.md).

The second headline closes a triangle with it, in
[`DoCalc/Triangle.lean`](PearlDoCalculus/DoCalc/Triangle.lean): the effect is identifiable
exactly when the do-calculus derives it into an expression without `do` over the observed
variables.

```lean
namespace DoCalc

theorem docalc_triangle (G : DAG V) (U X Y : Finset V) (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u)
    (hXO : X ⊆ Uᶜ) (hY : Y ⊆ Uᶜ) (hXY : ∀ y ∈ Y, y ∉ X) :
    List.TFAE [idCheck G U X Y = true,
      ∀ (α : V → Type) [∀ v, Nonempty (α v)], Identifiable G α Uᶜ X Y,
      ∃ e : Expr V, e.DoFree ∧ e.vars ⊆ Uᶜ ∧ Derives G U (Expr.query Y X) e]
```

`Derives G U` is a fixed list of steps: rules 1–3 under their graphical conditions, and
probability steps that hold in every distribution (marginalization, the chain rule, laws of
products and sums, cancellation by a positive divisor). Derivable implies identifiable by
soundness (`derives_sound`); the converse is the completeness of the do-calculus,
`docalc_complete` (Huang and Valtorta 2006; Shpitser and Pearl 2006), proved by turning
each step of a successful ID check into a derivation. Audit: `verification/AuditDoCalc.lean`.

The other main results:

| Name | File (in `PearlDoCalculus/`) | Meaning |
|---|---|---|
| `SetSound.dsep_sound_set` | [Soundness/SetSound](PearlDoCalculus/Soundness/SetSound.lean) | d-separation of sets (`Z` disjoint from `X`, `Y`) implies conditional independence, in every model |
| `Completeness.dsepSet_iff` | [Completeness/SetRules](PearlDoCalculus/Completeness/SetRules.lean) | for disjoint sets, d-separation holds iff independence holds in every model valued in bit vectors (\*) |
| `DoCalculus.rule1`, `DoCalculus.rule2` | [DoCalculus](PearlDoCalculus/DoCalculus.lean) | rules 1 and 2 of the do-calculus, as products, for disjoint sets, without positivity |
| `Rule3Flag.rule3_general` | [Rule3Flag](PearlDoCalculus/Rule3Flag.lean) | rule 3 with Pearl's `Z(W)`, as a product, for disjoint sets, without positivity |
| `Completeness.rule1_iff_set`, `rule2_iff_set` | [Completeness/SetRules](PearlDoCalculus/Completeness/SetRules.lean) | the graphical condition of rule 1 (2) holds iff the rule holds in every model (\*) |
| `Completeness.rule3_iff_set` | [Completeness/Rule3SetIff](PearlDoCalculus/Completeness/Rule3SetIff.lean) | the same for rule 3 (\*) |
| `Adjustment.backdoor_adjustment_criterion` | [Adjustment](PearlDoCalculus/Adjustment.lean) | for disjoint sets, the back-door formula from Pearl's path criterion, if `P(x, z) > 0` for all `z` |
| `Adjustment.frontdoor_adjustment_criterion` | [Adjustment](PearlDoCalculus/Adjustment.lean) | for disjoint sets, the front-door formula from Pearl's path criterion, if `P(x) > 0` and `P(z, x') > 0` for all `z`, `x'` |
| `Identification.CFactor.tian_identifiable_sets` | [Identification/CFactorSets](PearlDoCalculus/Identification/CFactorSets.lean) | if no `x ∈ X` (observed) has a child in its own c-component, `P(Y \| do(X))` is identifiable for every observed `Y` |
| `Identification.CFactor.tian_iff` | [Identification/TianIff](PearlDoCalculus/Identification/TianIff.lean) | one observed `x`, parentless latents, binary variables: the effect on all other observed vertices is identifiable iff `x` has no child in its c-component |
| `IdAlgo.idCheck_sound` | [IdAlgo](PearlDoCalculus/IdAlgo.lean) | if `idCheck` says yes, the effect is identifiable; latents may have parents, and `X`, `Y` may overlap |
| `Hedge.idCheck_false_hedge` | [Hedge/FromID](PearlDoCalculus/Hedge/FromID.lean) | if `idCheck` says no (`X` observed), the graph has a hedge for `P(Y \| do(X))` |
| `Hedge.PM.hedge_not_ident_Y` | [Hedge/Complete](PearlDoCalculus/Hedge/Complete.lean) | a hedge makes `P(Y \| do(X))` not identifiable for the value types `Val2 U` (finite bit vectors), under the hypotheses of `idCheck_iff` |
| `Idc.idc_sound` | [Idc](PearlDoCalculus/Idc.lean) | soundness of one IDC step for `P(Y \| do(X), Z, W)`: if rule 2 moves `Z` into the intervention and `P(Y, X, W \| do(X ∪ Z))` is identifiable, so is the conditional effect |
| `Verma.verma_constraint` | [Verma](PearlDoCalculus/Verma.lean) | on `a → b → c → d`, `b ↔ d`, with positive observed `P`: `Σ_b P(a,b,c,d) P(a,b) / (P(a,b,c) P(a))` does not depend on `a` |

(\*) The models in these equivalences have value type `Fin (k + 1) → Bool` at every vertex,
for all `k`; the direction from the graph holds for all finite value types.

[docs/results.md](docs/results.md) has the results in detail, with the ideas of the proofs.

## Building

```bash
git clone https://github.com/Johaan70/PearlDoCalculus && cd PearlDoCalculus
lake exe cache get    # download the compiled Mathlib
lake build            # must end in "Build completed successfully"
```

Requires Lean 4 (`lean-toolchain`: `leanprover/lean4:v4.30.0-rc2`, installed by elan) and
Mathlib (pinned in `lake-manifest.json`).

## Checking

```bash
lake env lean verification/AuditFinal.lean   # definitions, statements, axioms
lake env lean verification/AxiomCheck.lean   # the axioms of the other main results
scripts/check.sh                             # the gate; must end in "CHECK OK"
```

[AuditFinal.lean](verification/AuditFinal.lean) prints the definitions and statements of the
main results, proves from `idCheck_iff` that on the bow graph identifiability fails for some
value types, and prints 15 axiom lines, which must all read
`[propext, Classical.choice, Quot.sound]`.
[scripts/check.sh](scripts/check.sh) runs before every commit: full build, no `sorry` or
other forbidden constructs, these axioms only, and the statements of the public results
unchanged. The output of a fresh-clone audit is in
[audit_final_output.txt](verification/audit_final_output.txt).

## Running the check on your own graph

`lake exe idcheck FILE` answers whether a causal effect is identifiable in a graph. The
file has one edge per line: `a -> b` for a directed edge, `a <-> b` for a hidden common
cause of `a` and `b`, a bare name for a variable without edges, and `#` for comments.
One line holds the query: `query: Y | do(X)` for `P(Y | do(X))`, or
`query: Y | do(X), W` for the conditional effect `P(Y | do(X), W)`, with comma-separated
names. [examples/frontdoor.txt](examples/frontdoor.txt):

```
x -> m
m -> y
x <-> y
query: y | do(x)
```

```bash
lake build                                   # the tool needs the built library
lake exe idcheck examples/frontdoor.txt      # yes, and the formula
lake exe idcheck examples/backdoor.txt       # yes, and the formula
lake exe idcheck examples/bow.txt            # no
```

The answer is `yes` or `no`; for a query with `W` a second line gives the variables of
`W` that IDC moves into the intervention (for `query: y | do(x), m` on the front-door
graph: `yes` and `moved: {m}`). After `yes` the tool prints the identifying formula, the
expression `Formula.idFormula` (or `Formula.idcFormula`), with the names of the input file.
On [examples/backdoor.txt](examples/backdoor.txt) (`z -> x`, `z -> y`, `x -> y`):

```
yes
P(y | do(x)) = Σ_{z} ((Σ_∅ ((P(z, x, y) / (Σ_{y'} P(z, x, y'))) · 1)) · (Σ_∅ (((Σ_{x'} Σ_{y'} P(z, x', y')) / (Σ_{z'} Σ_{x'} Σ_{y'} P(z', x', y'))) · 1)) · 1)
```

that is, `Σ_z P(y | z, x) · P(z)`. A variable bound by a sum while it is in use outside
gets a prime. The formula is not simplified yet: it is Tian's product of ratios of sums of
`P(O)`, with empty sums and factors `1` left in place. The printed text is display only;
the printer is not verified. The tool writes the graph as a Lean file and evaluates the
library's `IdAlgo.idCheck` or `Computable.idcCheckC`, the functions that the completeness
theorems are about; it takes a few seconds, mostly for loading the library.

With `--certify` (or `--certify=PATH`) the tool also writes a Lean file, by default next to
the input with the extension `.lean`, in which the answer is a theorem proved by `decide`,
with its consequence: `P(Y | do(X))` is identifiable, or it is not identifiable for some
value types. After `yes` it also contains the formula as a Lean term and the theorem
`formula_derives`: the query derives the printed expression in the do-calculus, and the
expression has no `do` and only observed variables (`Formula.idFormula_derives`). The
kernel checks that the printed term is the computed formula (`formula_eq`, by `decide`).
`lake env lean examples/frontdoor.lean` checks it with Lean's kernel. The
translation from the text file to the graph is not verified; the certificate lists the
numbering of the vertices so that it can be read against the input.

## Scope limits

- **Finite and discrete.** Finite graphs and finite value types; no continuous variables.
- **Interventions only.** No counterfactuals, transportability or selection bias.
- **Latents without parents.** The completeness results (`idCheck_iff`,
  `hedge_not_ident_Y`, `docalc_complete`, `docalc_triangle`, `Idc.idcCheck_iff`,
  `Idc.idc_triangle`) and `tian_iff` assume it; the soundness results do not.
- **Disjoint sets.** The completeness results assume that `X` and `Y` are disjoint sets
  of observed variables, and for conditional effects that `X`, `Y` and `W` are pairwise
  disjoint.
- **All value types.** Completeness quantifies over the value types, and the countermodels
  are built from bits (bit vectors for `P(Y | do(X))`, product-model values with the bits
  of a path channel for `P(Y | do(X), W)`). That a no from `idCheck` excludes
  identifiability when all variables are binary is proved only in special cases
  (`tian_iff`, and hedge families).
- **Positivity.** `Identifiable` and `IdentifiableCond` compare only models with a
  positive observed distribution.
- **Formulas, not simplified.** `docalc_complete` and `Idc.idc_triangle` prove that a
  derivation exists; the formula itself is computed by `Formula.idFormula` and
  `Formula.idcFormula`, proved derivable when the check says yes, and printed by the
  tool. It is not simplified, and its printed text is not verified. The tool gives no
  hedge for a no.
- **The tool's input.** `lake exe idcheck` evaluates the proved functions, and its
  certificates are checked by the kernel, but the translation from the text file to the
  graph is not verified; the certificate lists the numbering of the vertices so it can be
  checked by eye.
- **Not proved:** that no conditional independence implies the Verma constraint. (The
  IDC algorithm is proved sound and complete for `P(Y | do(X), W)`, `Idc.idcCheck_iff`,
  and with `Idc.idc_triangle` the do-calculus is complete for these conditional effects.)
- **Definitions.** Lean checks that the proofs follow from the definitions, not that the
  definitions mean what the literature means.

## More

- [EXPLAINER.md](EXPLAINER.md): the project in plain language, for a non-specialist reader.
- [docs/results.md](docs/results.md): the results in detail, scope, related work.
- [notes/tails-gap.md](notes/tails-gap.md): the gap in the published hedge argument, and the
  repair.
- [HANDOFF.md](HANDOFF.md): for those who continue the work: file map, techniques, pitfalls,
  technical debt, release and audit history.
