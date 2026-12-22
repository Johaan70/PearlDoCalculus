# PearlDoCalculus

[![Build](https://github.com/Johaan70/PearlDoCalculus/actions/workflows/build.yml/badge.svg?branch=main)](https://github.com/Johaan70/PearlDoCalculus/actions/workflows/build.yml)
[![External kernel check](https://github.com/Johaan70/PearlDoCalculus/actions/workflows/external-kernel.yml/badge.svg)](https://github.com/Johaan70/PearlDoCalculus/actions/workflows/external-kernel.yml)
[![Cross-check](https://github.com/Johaan70/PearlDoCalculus/actions/workflows/cross-check.yml/badge.svg)](https://github.com/Johaan70/PearlDoCalculus/actions/workflows/cross-check.yml)
[![Gruszka kernel check](https://github.com/Johaan70/PearlDoCalculus/actions/workflows/gruszka.yml/badge.svg)](https://github.com/Johaan70/PearlDoCalculus/actions/workflows/gruszka.yml)
[![Lean4Lean kernel check](https://github.com/Johaan70/PearlDoCalculus/actions/workflows/lean4lean.yml/badge.svg)](https://github.com/Johaan70/PearlDoCalculus/actions/workflows/lean4lean.yml)
[![Rocq](https://github.com/Johaan70/PearlDoCalculus/actions/workflows/rocq.yml/badge.svg?branch=main)](https://github.com/Johaan70/PearlDoCalculus/actions/workflows/rocq.yml)
[![Rocq corpus](https://github.com/Johaan70/PearlDoCalculus/actions/workflows/rocq-corpus.yml/badge.svg)](https://github.com/Johaan70/PearlDoCalculus/actions/workflows/rocq-corpus.yml)

A Lean 4 formalization, on Mathlib, of Pearl's causal identification theory for finite
graphs: from d-separation to the completeness of the ID algorithm and of the do-calculus
for identification.

**License:** Apache 2.0 ([LICENSE](LICENSE))  
**Author:** Johan Magnus Aanderaa  
**Status:** v5.4. No `sorry`, the main results use only Lean's three standard axioms,
and a clean build prints no warnings; no external expert has reviewed the definitions yet.

**For reviewers who know the field:** [verification/Headline.lean](verification/Headline.lean) states
the main results in full in one file; [docs/reviewers-guide.md](docs/reviewers-guide.md) says, in the
terms of Shpitser and Pearl (2008), what is proved, checked, searched, conjectured and known to be
false; [docs/terminology.md](docs/terminology.md) maps those terms to the Lean names;
[docs/audit-definitions.md](docs/audit-definitions.md) sets the definitions behind three headline
results against the literature's, difference by difference.

## The Aanderaa Architecture

The project's verification standard is called the **Aanderaa Architecture**: every lemma
and theorem is to be confirmed by at least three mutually independent checks, each using
the best technology available at the time. Two checks are independent when a fault in one
would have to be repeated, in a different implementation, to pass the other.

**Where it stands today.** Every proof has **three** independent kernel checks: Lean's
own kernel, when the library is built, and on every tag two kernels written from scratch in
Rust by other authors, nanoda and, since v4.389, Gruszka, which decides definitional
equality by another method (normalization by evaluation). A fourth kernel, Lean4Lean,
checks every proof on every tag too, but it is derived from Lean's C++ kernel, as its
authors say, so it is not counted as independent. `leanchecker` does not count either: it
replays the proofs with Lean's own kernel. All three independent kernels trust the same
exporter, which reads Lean's build output with Lean's own code (see the table). The
definitions, which no kernel can check, have their own layers: a definitions sheet beside
the sources, a cross-check of the computed answers against references written from the
papers, and a second formalization in Rocq, still in progress.

| layer | independent? | what it checks | what it does not check | when |
|---|---|---|---|---|
| **Lean's kernel**, no `sorry`, three axioms (`scripts/check.sh`) | the first check, against which the others count | every proof of the library type-checks in Lean's kernel; no `sorry`, `axiom`, `admit`, `native_decide`, `implemented_by`, `extern` or `unsafe` in the code; the public results use only `propext`, `Classical.choice` and `Quot.sound` (the other main results: [AxiomCheck.lean](verification/AxiomCheck.lean)) | a bug in the kernel itself; whether the definitions mean what the literature means | every commit; every push to `main` (Build) |
| **leanchecker** ([kernel_check.sh](verification/kernel_check.sh)) | **no**: it replays with Lean's own kernel | every constant stored in the build output, and in the fresh mode all 404 054 constants of the import closure (Lean core, Mathlib, the library) replayed into an empty environment; catches a declaration that bypassed the kernel, or a corrupted `.olean` | a bug in the kernel itself | by hand on the server; last run at v4.286 |
| **nanoda** (External kernel check) | **yes**: another implementation of Lean's type theory, in Rust, by another author | every declaration of the library (except 43 compiler helpers of `partial` definitions, which no theorem may use) and every declaration of Lean core and Mathlib they depend on; only the three standard axioms are permitted; a negative control: the same export with the proof of `Hedge.idCheck_iff` replaced by another theorem's must be rejected | it trusts the exporter `lean4export`, which reads the build output through Lean's own code, and its own Rust code; nothing about statements or definitions | every tag |
| **Gruszka** (Gruszka kernel check) | **yes**: another implementation of Lean's type theory, in Rust, by another author, with another algorithm for definitional equality (normalization by evaluation) | the same export as nanoda's, converted to Susz by `susz pack`, every declaration checked in full, including Lean core and Mathlib's part; the workflow requires exactly the three standard axioms; a negative control: the same export with the proof of `Hedge.idCheck_iff` replaced by another theorem's must be rejected there | as for nanoda: it trusts the exporter, and here also the converter `susz` (by Gruszka's author), and its own code; nothing about statements or definitions | every tag |
| **Lean4Lean** (Lean4Lean kernel check) | **partly**: another implementation, in Lean, but derived from the C++ kernel, whose algorithms it follows | the same export as nanoda's, every declaration replayed into an empty environment by Lean4Lean's own type checker; the workflow requires exactly the three standard axioms in the export; the same negative control, rejected at `Hedge.idCheck_iff` | as for nanoda; also a design fault shared with the C++ kernel; it is compiled by Lean's own compiler | every tag |
| **Cross-check** against Python references ([cross_check.py](verification/cross_check.py)) | **yes**, for the references written from the papers; [docs/results.md](docs/results.md#cross-check-of-the-computable-procedures) says which are only partly independent | the library's computable procedures (d- and m-separation, ID, IDC, fixing, the formulas, the hedge witness, the counterfactual checks) give the references' answers on about 2 000 random small graphs; formulas by their value in random positive models | not a proof; graphs of at most 7 vertices; the counterfactual references use binary values; IDC\* is checked for soundness only | every tag |
| **Definitions sheet** ([docs/definitions.md](docs/definitions.md)), every equivalence it argued proved in Lean | **yes**: a human reading, beside the sources | each core definition in plain words, beside the source's text with page; the choices that differ from the literature; the six equivalences the sheet first argued in prose are theorems (unit V3b) | it is a reading, not a machine check; no outside expert has done it yet | updated by hand |
| **Rocq formalization**, in progress ([rocq/](rocq/README.md)) | **yes, partly**: another system, kernel and library, written from the papers by an agent that does not read the Lean files; but the same model family writes both sides | so far (R2–R8): d-separation, SP08's causal models, the factorization, `Identifiable`, the bow not identifiable, the back-door and front-door formulas, the front-door effect identifiable, each proved in Rocq with no assumption; the ID algorithm of SP08 Fig. 4 as a computable check, proved to terminate, with the answers SP08 states for its Figs. 1, 2, 3 and 6; since R8, a corpus of 5 499 cases exported from Lean (2 497 d-separation, 2 902 ID and 100 formula cases, each formula in three positive models), checked by `vm_compute` against the Rocq definitions on every tag (Rocq corpus workflow): every case agrees, with three negative controls, which disagree as they must; the probabilities the check computes are proved equal to those of the Rocq causal model | not yet: the review of the Rocq definitions by another model family; never: the completeness theorems, a proof that Rocq's ID check decides Rocq's `Identifiable`, or a theorem that links the Lean and Rocq definitions | pushes that touch `rocq/`, and every tag |
| **Frozen statements** per phase ([public_statements.txt](verification/public_statements.txt), [phases.txt](verification/phases.txt)) | **no**: Lean prints them | the printed statements, definitions and axioms of the public results and of phases 1, 2, 3, 3b and 4, and of the theorems of the reviewers' guide, are unchanged, line for line, so no theorem can be weakened to make its proof pass | that the frozen statements are the right ones | every commit; every push to `main` |

How to audit the library with these layers, step by step: [docs/auditing.md](docs/auditing.md).

**What "identifiable" means here.** In this library a quantity is *identifiable* when it
takes the same value in any two models on the graph that agree on the observed data and
whose observed law is **positive**: every combination of values of the observed variables
has positive probability. For counterfactuals, "agree on the observed data" means agree on
all interventional laws P\*. Models whose observed law gives some combination probability
0 are never compared. This is the setting of Shpitser and Pearl (2008) and of Tian. It
makes "identifiable" a weaker claim and "not identifiable" a stronger one, so the
completeness theorems below are the stronger for it. See
[docs/definitions.md, section 17](docs/definitions.md#17-choices-that-run-through-the-whole-library).

- **ID completeness:** `Hedge.idCheck_iff` (`PearlDoCalculus/Hedge/`); without the hypothesis
  that latents are roots, `ADMG.idCheck_iff_general` (`PearlDoCalculus/ADMG/`).
- **IDC completeness without root latents:** `ADMG.idcCheck_iff_general` (`PearlDoCalculus/ADMG/`).
- **Identification depends only on the causal diagram:** the ID check, and the effect when it says yes, are the same for models on different latent DAGs with the same latent projection and the same positive observed law, `ADMG.idCheck_eq_of_proj`, `ADMG.effect_eq_of_proj` (`PearlDoCalculus/ADMG/Diagram.lean`); also for latent DAGs with separate latent types over the same observed variables, `ADMG.effect_eq_of_proj_sum` (`PearlDoCalculus/ADMG/DiagramUnion.lean`).
- **m-separation completeness:** `ADMG.msepSet_proj_iff`, `ADMG.msepSet_iff` (`PearlDoCalculus/ADMG/MSepComplete.lean`).
- **Do-calculus completeness:** `DoCalc.docalc_complete`, `DoCalc.docalc_triangle` (`PearlDoCalculus/DoCalc/`).
- **IDC completeness:** `Idc.idcCheck_iff`, `Idc.idc_triangle` (`PearlDoCalculus/Idc/`).
- **Computable checks and the `idcheck` tool:** `Computable.dsepSetB_iff`, `Computable.idcCheckC_eq` (`PearlDoCalculus/Computable/`, `Tool/IdCheck.lean`).
- **Graphoid axioms:** `Graphoid.condIndep_intersection`, `Graphoid.dsep_intersection` (`PearlDoCalculus/Graphoid/`).
- **Counterfactual identification (phase 4):** the counterfactual check decides identifiability from all interventional laws, `Ctf.ctfCheck_iff`, `Ctf.ctfCheck_iff_exo`; ID\* as formalized is equivalent to it, `Ctf.idStar_iff`; IDC\* as formalized is sound, `Ctf.idcStar_sound` (`PearlDoCalculus/Ctf/`).
- **Identifying formulas:** `Formula.idFormula_derives`, `Formula.idcFormula_derives`, and simplified by proved steps, `Formula.idFormulaS_derives`, `Formula.idcFormulaS_derives` (`PearlDoCalculus/Formula/`).

## Contributions

Most of the library verifies known theory. This section separates what is new from that,
and from the tool. "New" means: not found in the literature we searched. No outside expert
has reviewed any of it yet.

**New.**
- **The tails-gap repair.** One step of the published proof that a hedge blocks
  identification (Shpitser and Pearl, JMLR 2008, proof of Theorem 17, and the technical
  report's Lemma 12) does not work as written, as we read it: the bit that separates the
  two models at the roots of the hedge must travel to `Y`, and a path that passes back
  through the hedge does not carry it. The theorem holds; the library proves it with a
  repaired construction (`Hedge.idCheck_iff`). The gap, a small graph where it happens,
  and the repair: [notes/tails-gap.md](notes/tails-gap.md).
- **The Verma converse for a latent of any type** (`VermaConverse.verma_converse`): a
  positive law on four binary variables has every conditional independence of the Verma
  ADMG, but no model on the Verma graph has it as its observed law, whatever the type of
  the latent. So the Verma constraint does not follow from the independences.
- **A8, and its failure for infinite value types.** Every model on a DAG whose latents
  have parents is represented on the exogenous form, where the latents are roots, with
  the same observed laws with and without interventions (`ADMG.exo_represent`, for finite
  value types). For countably infinite value types this is false: a counterexample on
  paper, not in Lean ([docs/results.md](docs/results.md#negative-results)).
- **The conditioning set of IDC\* line 4.** As we read SP08's IDC\* (Fig. 7), the test of
  line 4 is printed without the conditioning set. On `Z ↔ C ↔ Y` that test passes but a
  positive model gives `P(y | z, c) = 9/16` and `P(y | c) = 1/2`
  (`Examples.IdcStarG4.g4_witness`); with the conditioning set, IDC\* is sound
  (`Ctf.idcStar_sound`). A suspected erratum until the adversarial review
  ([docs/review-phase4.md](docs/review-phase4.md)) and a check against published errata.
- **The positivity finding in Causalean.** In Causalean's structural models an observed
  node without a latent parent is a function of its parents, so a positive observed law
  forces it to have a single value. The completeness of Causalean's `idAlgorithm` in its
  own sense therefore needs the hypothesis that every observed node has a latent parent,
  and fails without it, with a three-node counterexample. Pull request
  [Jiyuan-Tan/CausalSmith#17](https://github.com/Jiyuan-Tan/CausalSmith/pull/17) proves
  that completeness under this hypothesis and gives the argument for the counterexample,
  which is on paper, not in Lean.
- **`ovG`: the IDC check on overlapping queries.** When `Y` meets `X` or `W`, the IDC
  check run on the query as given can say no where the effect is identifiable
  (`Examples.Overlap.idcCheck_overlap_incomplete`, on the four-vertex graph `ovG`); run on
  the normalized query it is complete for any overlap (`ADMG.idcCheckN_iff`).

**Verification of known theory.** The rest of the results above are known theorems, here
proved in Lean with every hypothesis explicit: the completeness of ID (Shpitser and Pearl
2006, Huang and Valtorta 2006), of the do-calculus for identification and of IDC; the
soundness and completeness of d-separation and of m-separation; the graphoid axioms; the
back-door and front-door formulas; Tian's c-factors; fixing and the nested Markov property
(Richardson, Evans, Robins and Shpitser 2023); the Galles–Pearl axioms, the counterfactual
check of Correa, Lee and Bareinboim (2021), ID\* and IDC\* (SP08), and nested
counterfactuals. Some are stated here with weaker hypotheses than in the sources we
followed (latents with parents, overlapping sets); we do not claim these extensions as
new.

**The tool.** `lake exe idcheck` evaluates the proved checks on a graph from a text file,
prints the identifying formula (simplified by proved steps) or the hedge that blocks
identification, and writes a certificate that Lean's kernel checks
([below](#running-the-check-on-your-own-graph)).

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
| `Hedge.isHedgeSP_iff` | [Hedge/Literal](PearlDoCalculus/Hedge/Literal.lean) | SP08's hedge as written (Defs. 15–16, C-forests as subgraphs) exists exactly when an `IsHedge` exists, under the hypotheses of `idCheck_iff` |
| `Idc.idc_sound` | [Idc](PearlDoCalculus/Idc.lean) | soundness of one IDC step for `P(Y \| do(X), Z, W)`: if rule 2 moves `Z` into the intervention and `P(Y, X, W \| do(X ∪ Z))` is identifiable, so is the conditional effect |
| `Idc.identifiableCond_iff_ratio` | [Idc/Ratio](PearlDoCalculus/Idc/Ratio.lean) | the cross-multiplied `IdentifiableCond` is the equality of the two conditionals wherever both models give the condition positive probability |
| `Verma.verma_constraint` | [Verma](PearlDoCalculus/Verma.lean) | on `a → b → c → d`, `b ↔ d`, with positive observed `P`: `Σ_b P(a,b,c,d) P(a,b) / (P(a,b,c) P(a))` does not depend on `a` |
| `Nested.fixSeqK_eq_Q` | [Nested/TianSeq](PearlDoCalculus/Nested/TianSeq.lean) | parentless latents, positive observed law: fixing along a valid sequence gives Tian's c-factor of the vertices not fixed, so the result does not depend on the order (`fixSeqK_invariant_lat`) |
| `Nested.idCheckF_iff` | [Nested/IdCheck](PearlDoCalculus/Nested/IdCheck.lean) | parentless latents, disjoint `X`, `Y`: the effect is identifiable for all value types iff every district of `Y*` is reachable by fixing; the ID check equals this fixing check (`idCheck_eq_idCheckF`) |
| `Nested.nestedMarkov_lat` | [Nested/MarkovLat](PearlDoCalculus/Nested/MarkovLat.lean) | parentless latents, positive observed law: the law is globally nested Markov for the latent projection |
| `Nested.Verma.verma_nested_iff`, `nested_converse` | [Nested/Verma](PearlDoCalculus/Nested/Verma.lean) | the Verma constraint is the nested independence `d ⊥ {a, b} \| c` in the kernel of `⟨a, c, b⟩`; a law with every ordinary independence of the Verma ADMG need not be nested Markov |
| `ADMG.fixSeqK_invariant` | [Nested/Invariance](PearlDoCalculus/Nested/Invariance.lean) | every positive law that is globally nested Markov for an ADMG: two valid fixing sequences of the same set give the same kernel, so `fixSet` is well defined (`fixSet_eq`) and factorizes over the districts (`fixSet_factor`) |
| `ADMG.nestedMarkov_iff_nestedFactorizes` | [Nested/Separator](PearlDoCalculus/Nested/Separator.lean) | a positive law is globally nested Markov iff it nested-factorizes; the factors can be taken as kernels (`nestedFactorizes_iff_K`) |
| `ADMG.exo_represent` | [ADMG/Represent](PearlDoCalculus/ADMG/Represent.lean) | A8: every model on `G`, whose latents may have parents, is represented on `exo G U` with response functions as latent values, with the same observed laws with and without interventions on observed sets (finite value types; false for infinite ones) |
| `ADMG.msepPath_iff_msep` | [ADMG/MSepPath](PearlDoCalculus/ADMG/MSepPath.lean) | m-separation by paths, as in the literature, is m-separation by walks |
| `ADMG.projLit_eq` | [ADMG/ProjLiteral](PearlDoCalculus/ADMG/ProjLiteral.lean) | the latent projection of RERS Definition A.2, stated with paths, is the library's `proj` |
| `ADMG.effect_eq_of_proj` | [ADMG/Diagram](PearlDoCalculus/ADMG/Diagram.lean), [Examples/Diagram](PearlDoCalculus/Examples/Diagram.lean) | `Identifiable` compares models on one latent DAG, SP08 all models inducing the diagram; when the ID check says yes, models on two latent DAGs with the same projection and the same positive observed law give the same effect, and the check itself depends only on the projection (`idCheck_eq_of_proj`) |
| `ADMG.effect_eq_of_proj_sum` | [ADMG/DiagramUnion](PearlDoCalculus/ADMG/DiagramUnion.lean), [Examples/Diagram](PearlDoCalculus/Examples/Diagram.lean) | the same for two latent DAGs with separate latent types, `O ⊕ L₁` and `O ⊕ L₂`, over the same observed variables `O`, with no condition on the latents |
| `Nested.nestedMarkov_general`, `fixSeqK_eq_do_general` | [Nested/General](PearlDoCalculus/Nested/General.lean) | latents with parents allowed, positive observed law: the law is globally nested Markov for the latent projection, and the kernel of a valid sequence is an interventional law; the ID check is the fixing check (`idCheck_eq_idCheckF_general`) |
| `Ctf.reversibility`, `Ctf.composition`, `Ctf.consistency` | [Ctf/Axioms](PearlDoCalculus/Ctf/Axioms.lean) | phase 4: the Galles–Pearl properties of counterfactuals (effectiveness, composition, reversibility) and consistency, proved from the semantics of structural models |
| `Ctf.ctfCheck_sound`, `Examples.Ctf.ett_identifiable` | [Ctf/Check](PearlDoCalculus/Ctf/Check.lean) | phase 4: the counterfactual check of Correa, Lee and Bareinboim (2021) from the interventional laws, on symbolic queries; if it passes, the query is identifiable for every set of values |
| `Ctf.eval_minimize`, `Ctf.eval_eq_parVal`, `Ctf.eval_doPa` | [Ctf/Ancestral](PearlDoCalculus/Ctf/Ancestral.lean) | phase 4: interventional minimization (Correa, Lee and Bareinboim 2021, Lemma 2), and one event of the ancestral factorization: a ctf-factor event is an event on one response function |
| `Ctf.pr_forall_eq_prod`, `Ctf.pr_factor_eq_marginal` | [Ctf/Factor](PearlDoCalculus/Ctf/Factor.lean) | phase 4: events on disjoint sets of response functions are independent; with root latents a consistent ctf-factor has the interventional law of the kernels |
| `Ctf.keyEqN_trans`, `Ctf.slotW_of_slotName` | [Ctf/Names](PearlDoCalculus/Ctf/Names.lean) | phase 4: the unification of the counterfactual check is an equivalence, and its classes have names; a failed consistency test has different names (the start of completeness) |
| `Ctf.Chain.agree`, `Ctf.Chain.marginal_ne_zero` | [Ctf/SeedModel](PearlDoCalculus/Ctf/SeedModel.lean), [Ctf/Inconsistent](PearlDoCalculus/Ctf/Inconsistent.lean) | phase 4: two models built from an inconsistent chain agree on P\* and have a positive observed law (the countermodels of completeness) |
| `Ctf.ctfCheck_iff`, `Ctf.ctfCheck_complete` | [Ctf/ChainOf](PearlDoCalculus/Ctf/ChainOf.lean), [Ctf/Complete](PearlDoCalculus/Ctf/Complete.lean) | phase 4: the counterfactual check decides identifiability from P\* (root latents, every finite set of values) |
| `Ctf.ctfCheck_iff_exo` | [Ctf/Transfer](PearlDoCalculus/Ctf/Transfer.lean), [Ctf/Exo](PearlDoCalculus/Ctf/Exo.lean) | phase 4: on every latent DAG, the check run on the exogenous form decides identifiability from P\* (A8\* and A4\* pointwise) |
| `Ctf.makeCg_merge` | [Ctf/Graph](PearlDoCalculus/Ctf/Graph.lean), [Examples/CtfGraph](PearlDoCalculus/Examples/CtfGraph.lean) | phase 4: make-cg, the counterfactual graph, with minimized subscripts; merged copies agree wherever the query holds, INCONSISTENT means probability `0` |
| `Ctf.idStar_iff` | [Ctf/IdStar](PearlDoCalculus/Ctf/IdStar.lean) | phase 4: ID\* with the repairs G1–G3 succeeds exactly when the check passes, so it is sound and complete; SP08 Thm 32's criterion (`Ctf.not_identifiable_iff_cgWitness`) |
| `Examples.CtfIdStar.g1_witness`, `g2_witness` | [Examples/CtfIdStar](PearlDoCalculus/Examples/CtfIdStar.lean) | phase 4: witnesses of suspected errata, pending an adversarial review: identifiable queries on which the printed line 8 without minimization fails (G1) and the literal line-6 subscript is ill-formed (G2) |
| `Ctf.idcStar_sound` | [Ctf/Idc](PearlDoCalculus/Ctf/Idc.lean) | phase 4: soundness of IDC\* with line 4 repaired (G4): if it succeeds, the conditional counterfactual `P(γ \| δ)` is identifiable from P\*, in every pair of models where `δ` is possible |
| `Ctf.twin_rule2` | [Ctf/Twin](PearlDoCalculus/Ctf/Twin.lean) | phase 4: the twin model, a causal model on the copies and the response functions; the library's rule 2 in it, read back as a statement about counterfactual copies (IDC\* line 4, repaired) |
| `Ctf.cut`, `Ctf.mediation` | [Ctf/Nested](PearlDoCalculus/Ctf/Nested.lean) | phase 4: nested counterfactuals with natural interventions; CLB21's unnesting theorem (CUT) as an equation, and the mediation formula `P(Y_{x', Z_x} = y) = Σ_z P(Y_{x' z} = y) · P(Z_x = z)` |
| `Examples.IdcStarG4.g4_witness` | [Examples/IdcStarG4](PearlDoCalculus/Examples/IdcStarG4.lean) | phase 4: a witness for a suspected erratum in IDC\* line 4 (its test has no conditioning set): on `Z ↔ C ↔ Y` the printed test passes, but `P(y \| z, c) = 9/16` and `P(y \| c) = 1/2` in a positive model |
| `Ctf.CtfIdentifiable`, `Ctf.minimize_minimize` | [Ctf/Query](PearlDoCalculus/Ctf/Query.lean) | phase 4: symbolic counterfactual queries, their interpretations, and identifiability from the interventional laws |
| `Ctf.ctfIdentifiable_symOf_iff`, `Ctf.prob_relabel` | [Ctf/Pattern](PearlDoCalculus/Ctf/Pattern.lean) | phase V: only the pattern of equal values matters, so a symbolic query is identifiable exactly when the fixed-value query of SP08 and CLB21 is |
| `Ctf.prob_world`, `Examples.Ctf.kernels_not_determine` | [Ctf/Model](PearlDoCalculus/Ctf/Model.lean) | phase 4: in a structural model with response functions, events under one intervention have the interventional law of its kernels; two models with the same kernels can differ on a counterfactual in two worlds |
| `Ctf.NoiseSCM.prob_eq` | [Ctf/Noise](PearlDoCalculus/Ctf/Noise.lean) | phase V: a structural model with finite noise and deterministic equations gives every counterfactual query the probability of its response-function form |
| `Nested.condIndep_of_nestedMarkov` | [Nested/CondIndep](PearlDoCalculus/Nested/CondIndep.lean) | with nothing fixed, a nested independence is an ordinary conditional independence (`kIndep_obsK_iff`), so a nested Markov law has every independence of m-separation in the projection |

(\*) The models in these equivalences have value type `Fin (k + 1) → Bool` at every vertex,
for all `k`; the direction from the graph holds for all finite value types.

[docs/results.md](docs/results.md) has the results in detail, with the ideas of the proofs.

## Building

```bash
git clone https://github.com/Johaan70/PearlDoCalculus && cd PearlDoCalculus
lake exe cache get    # download the compiled Mathlib
lake build            # must end in "Build completed successfully"
```

Requires Lean 4 (`lean-toolchain`: `leanprover/lean4:v4.33.0`, installed by elan) and
Mathlib (pinned in `lake-manifest.json`).

## Checking

```bash
lake env lean verification/Headline.lean     # the main results in one file, and their axioms
lake env lean verification/AuditFinal.lean   # definitions, statements, axioms
lake env lean verification/AxiomCheck.lean   # the axioms of the other main results
scripts/check.sh                             # the gate; must end in "CHECK OK"
scripts/check_phases.sh                      # frozen phase statements; "PHASES OK"
```

[AuditFinal.lean](verification/AuditFinal.lean) prints the definitions and statements of the
main results, proves from `idCheck_iff` that on the bow graph identifiability fails for some
value types, and prints 15 axiom lines, which must all read
`[propext, Classical.choice, Quot.sound]`.
[scripts/check.sh](scripts/check.sh) runs before every commit: full build, no `sorry` or
other forbidden constructs, these axioms only, and the statements of the public results
unchanged. [scripts/check_phases.sh](scripts/check_phases.sh) runs after it: the
definitions, statements and axioms of each finished phase listed in
[phases.txt](verification/phases.txt) must match their frozen reference (phase 1: the
simplification, the hedge witness, A6 and A7; phase 2: overlapping queries, the
completeness of m-separation, the Verma converse; phase 3: fixing, the bridge to
c-factors and the ID check, the global nested Markov property, the Verma constraint as a
nested independence; phase 3b: the general invariance theorem, the nested factorization,
A8 and the law statements for every latent DAG; phase 4: counterfactuals, the check, ID\*
and IDC\*; `guide`: the reviewers' guide's results on IDC\* without and with merging; `guide2`:
the rest of the guide's theorems, among them `docalc_triangle`). The output of a fresh-clone audit is in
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
lake exe idcheck examples/bow.txt            # no, and the hedge
lake exe idcheck --raw examples/frontdoor.txt  # the unsimplified formula
```

The answer is `yes` or `no`; for a query with `W` a second line gives the variables of
`W` that IDC moves into the intervention (for `query: y | do(x), m` on the front-door
graph: `yes` and `moved: {m}`). After `yes` the tool prints the identifying formula with
the names of the input file, simplified by proved steps (`Formula.idFormulaS`, or
`Formula.idcFormulaS`). On the two examples it prints the textbook formulas, and for the
conditional effects of the front-door graph `P(y | m, do(x)) = Σ_{x'} P(y | x', m) P(x')`
and `P(y | x, do(m)) = P(y | m, x)`:

```
$ lake exe idcheck examples/frontdoor.txt
yes
P(y | do(x)) = Σ_m P(m | x) Σ_{x'} P(y | x', m) P(x')
$ lake exe idcheck examples/backdoor.txt
yes
P(y | do(x)) = Σ_z P(y | x, z) P(z)
```

A sum reaches to the end of the group it is in, a variable bound by a sum while it is in
use outside gets a prime, and the intervened variables are listed first. Every step of
the simplification is a derivation in the do-calculus, so the simplified formula is
derivable from the query like the computed one (`Formula.idFormulaS_derives`); on these
two graphs it is exactly the textbook formula, as an expression
(`Examples.FormulaExamples.fd_simplified`, `bd_simplified`). With `--raw` the tool prints
the unsimplified formula instead, Tian's product of ratios of sums of `P(O)` with empty
sums and factors `1` (`Formula.idFormula`). The printed text is display only; the printer
is not verified. The tool writes the graph as a Lean file and evaluates the
library's `IdAlgo.idCheck` or `Computable.idcCheckC`, the functions that the completeness
theorems are about; it takes a few seconds, mostly for loading the library.

After `no` the tool prints the hedge that blocks identification: the pair `F ⊊ F'` that
the completeness proof builds (`Hedge.hedgeFrom`, the witness of
`Hedge.idCheck_false_hedge`), with the roots of `F`. The first line lists the observed
vertices of each set and the bidirected arcs with both ends in it, the second the exact
sets of the certificate, the latents written as their arcs in brackets:

```
$ lake exe idcheck examples/bow.txt
no
hedge for P(y | do(x)), F ⊊ F':
  F = {y}, F' = {x, y} (x <-> y), roots {y}
  as sets in the certificate: F = {y, [x <-> y]}, F' = {x, y, [x <-> y]}
```

For a query with `W` the hedge is that of the failing case of the IDC completeness proof:
for `Y` with the conditioning variables that stay, or for those alone.

With `--certify` (or `--certify=PATH`) the tool also writes a Lean file, by default next to
the input with the extension `.lean`, in which the answer is a theorem proved by `decide`,
with its consequence: `P(Y | do(X))` is identifiable, or it is not identifiable for some
value types. After `yes` it also contains the formula as a Lean term and the theorem
`formula_derives`: the query derives the printed expression in the do-calculus, and the
expression has no `do` and only observed variables (`Formula.idFormulaS_derives`, or with
`--raw` `Formula.idFormula_derives`). The kernel checks that the printed term is the
computed formula (`formula_eq`, by `decide`). After `no` it contains the hedge, with the
theorems that it is the library's witness (`witness`) and a hedge for the query (`hedge`),
by `decide`, and for a query without `W` that it blocks identification on its own
(`not_identifiable_of_hedge`, by `Hedge.PM.hedge_not_ident_Y`).
`lake env lean examples/frontdoor.lean` checks it with Lean's kernel. The
translation from the text file to the graph is not verified; the certificate lists the
numbering of the vertices so that it can be read against the input.

Each `a <-> b` becomes a latent vertex with edges to `a` and `b` only, so a latent has no
parents, the hypothesis under which it stands for the arc and under which the
certificates use `Hedge.idCheck_iff`. The tool checks it before writing the Lean file and
rejects the graph otherwise, and every generated file proves it first
(`latents_roots : ∀ u ∈ U, ∀ w, ¬ G.edge w u`, by `decide`).

## Scope limits

- **Finite and discrete.** Finite graphs and finite value types; no continuous variables.
- **Interventions and counterfactuals.** No transportability or selection bias (phase 5 of the roadmap).
- **Latents with parents.** The completeness of the ID and IDC checks holds for latents
  anywhere in the DAG (A6 `ADMG.idCheck_iff_general`, A7 `ADMG.idcCheck_iff_general`, for
  a vertex type in `Type`; `docs/design-admg.md`). `Hedge.idCheck_iff` and
  `Idc.idcCheck_iff` are the special case of latent roots, and A6 and A7 are proved from
  them through the exogenous form of the graph. The completeness of the do-calculus
  (`docalc_complete`, `docalc_triangle`, `Idc.idc_triangle`), the hedge criterion
  `hedge_not_ident_Y` and `tian_iff` are still stated for latents that are roots; the
  soundness results never assumed it.
- **Overlapping sets.** The completeness results of the earlier phases assume that `X`
  and `Y` are disjoint, and for conditional effects that `X`, `Y` and `W` are pairwise
  disjoint. Phase 2 removes this: the ID check is complete for overlapping `X` and `Y`
  (`ADMG.idCheck_iff_overlap`), and the IDC check on the normalized query (`Y \ (X ∪ W)`,
  `W \ X`) for any overlap (`ADMG.idcCheckN_iff`); the IDC check on the query as given
  is complete when `Y` misses `X ∪ W` (`ADMG.idcCheck_iff_overlapXW`), but not otherwise
  (`Examples.Overlap.idcCheck_overlap_incomplete`). `lake exe idcheck` normalizes the
  query and says so. The variables of `X`, `Y` and `W` must still be observed.
- **Nested Markov models (phases 3 and 3b).** The results about laws assume a positive
  law. Order invariance of the fixed kernels holds for every law that is globally nested
  Markov (`ADMG.fixSeqK_invariant`), not for every law: `Nested.Verma.fix_order_matters`
  shows a law where the kernel depends on the fixing sequence. Latents may have parents
  (`Nested.nestedMarkov_general`), through A8, which needs finite value types; for countably
  infinite ones A8 is false (`docs/results.md`, negative results). Tian's c-factors are
  related to fixing only for parentless latents (`Nested.fixSeqK_eq_Q`). The PR box of
  the design note's check C8, a nested Markov law that no latent DAG with finite latents
  produces, is not in Lean.
- **All value types.** Completeness quantifies over the value types, and the countermodels
  are built from bits (bit vectors for `P(Y | do(X))`, product-model values with the bits
  of a path channel for `P(Y | do(X), W)`). That a no from `idCheck` excludes
  identifiability when all variables are binary is proved only in special cases
  (`tian_iff`, and hedge families).
- **Positivity.** `Identifiable` and `IdentifiableCond` compare only models with a
  positive observed distribution.
- **Formulas.** `docalc_complete` and `Idc.idc_triangle` prove that a derivation exists;
  the formula itself is computed by `Formula.idFormula` and `Formula.idcFormula`, proved
  derivable when the check says yes, and printed by the tool. `Formula.simplify` simplifies
  it by proved steps, and gives the textbook front-door and back-door formulas exactly,
  and the tool prints the simplified formula; but it is a fixed list of steps, not a
  search for the simplest formula. The printed text is not verified. For a no, the
  tool prints the hedge, and its certificate proves by `decide` that it is one.
- **The tool's input.** `lake exe idcheck` evaluates the proved functions, and its
  certificates are checked by the kernel, but the translation from the text file to the
  graph is not verified; the certificate lists the numbering of the vertices so it can be
  checked by eye.
- **The Verma converse** (`VermaConverse.verma_converse`): a positive law on four Boolean
  variables satisfies every conditional independence of the Verma ADMG and violates the
  Verma constraint, so the constraint is not a consequence of the independences; no model
  on the Verma graph has this law, whatever the type of the latent. Only the observed
  variables are Boolean; `verma_converse_bool` is the case of a Boolean latent. (The
  IDC algorithm is proved sound and complete for `P(Y | do(X), W)`, `Idc.idcCheck_iff`,
  and with `Idc.idc_triangle` the do-calculus is complete for these conditional effects.)
- **Definitions.** Lean checks that the proofs follow from the definitions, not that the
  definitions mean what the literature means. [docs/definitions.md](docs/definitions.md)
  sets each definition beside the textbook one, so that a reader can check this.

## More

- [EXPLAINER.md](EXPLAINER.md): the project in plain language, for a non-specialist reader.
- [docs/results.md](docs/results.md): the results in detail, scope, related work.
- [docs/reviewers-guide.md](docs/reviewers-guide.md): the state of the results on counterfactual
  identification for a reader who knows the field, each item marked proved, checked, searched or
  conjectured.
- [docs/audit-definitions.md](docs/audit-definitions.md): an adversarial audit of the
  definitions behind `Hedge.idCheck_iff`, `ADMG.idCheck_iff_general` and `idcStarM_sound`:
  every difference from Tian and Pearl (2002) and Shpitser and Pearl (2006, 2008), with
  pages, the direction in which each one cuts, and the counterexamples attempted.
- [docs/release-v5.0.md](docs/release-v5.0.md): release notes prepared for v5.0: what is new since
  v4.0, and the open questions.
- [docs/terminology.md](docs/terminology.md): the standard terms, with pages in the literature,
  beside the names used here.
- [docs/auditing.md](docs/auditing.md): how to audit the library, step by step, for a
  mathematician who is not a specialist in causal inference.
- [docs/definitions.md](docs/definitions.md): each core definition in plain words, beside
  the textbook formula (with source and page) and the Lean text, with the choices to check.
- [docs/roadmap.md](docs/roadmap.md): what comes next, phase by phase, with the rules every
  phase follows.
- [docs/design-rocq.md](docs/design-rocq.md): the plan for an independent formalization
  of the core definitions in Rocq, checked against Lean on a corpus in CI (approved).
- [docs/design-bridge.md](docs/design-bridge.md): the plan for a bridge to Causalean
  (CausalForge): a dictionary of notions and the target theorems.
- [docs/review-phase4.md](docs/review-phase4.md): the material for an adversarial review of
  the suspected errata and findings of phase 4 (G1, G2, G4, G6, G7), with questions for
  the reviewer.
- [notes/tails-gap.md](notes/tails-gap.md): the gap in the published hedge argument, and the
  repair.
- [HANDOFF.md](HANDOFF.md): for those who continue the work: file map, techniques, pitfalls,
  technical debt, release and audit history.
