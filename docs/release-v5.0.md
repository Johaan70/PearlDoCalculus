# PearlDoCalculus v5.0: release notes

*Draft, prepared at `v4.450` (December 2026). The owner creates the tag `v5.0` and the GitHub
release. No GitHub release has been made before, so these notes cover everything since `v4.0`
(11 November 2026), the last version with a round number.*

PearlDoCalculus is a Lean 4 formalization, on Mathlib, of causal identification for finite causal
diagrams with finite value sets. No outside expert has reviewed its definitions yet.

**Where to start:** [verification/Headline.lean](../verification/Headline.lean) states the main
results in full in one file, and prints their axioms. [reviewers-guide.md](reviewers-guide.md) says
what is proved, checked, searched, conjectured and false. [EXPLAINER.md](../EXPLAINER.md) is for a
reader with no background.

## In short

At `v4.0` the library had d-separation (sound and complete), the three rules of the do-calculus as
exact equivalences, the back-door and front-door formulas, and a first layer on identification. Since
then:

* the ID and IDC algorithms and the do-calculus are proved complete for identification;
* these checks run, print the formula or the obstruction, and write a certificate;
* nested Markov models and counterfactual queries have been added;
* every proof is checked by three independent kernels;
* one question on conditional counterfactual queries is open: conjecture R_M.

The library has grown from 30 files and about 12 200 lines to 207 files and about 65 800 lines.

## What is proved since v4.0

Every theorem named here depends only on Lean's three standard axioms (`propext`,
`Classical.choice`, `Quot.sound`).

**Interventional queries**
* ID is sound and complete for `P(y | do(x))`: `Hedge.idCheck_iff`. One step of the published proof
  needed a repair, as we read it ([notes/tails-gap.md](../notes/tails-gap.md)).
* The do-calculus is complete for identifying `P(y | do(x))`: `DoCalc.docalc_triangle`.
* IDC is sound and complete for `P(y | do(x), w)`: `Idc.idcCheck_iff`.
* ID and IDC also when latent variables have parents: `ADMG.idCheck_iff_general`,
  `ADMG.idcCheck_iff_general`; and for overlapping sets: `ADMG.idCheck_iff_overlap`,
  `ADMG.idcCheckN_iff`.

**Graphs and laws**
* Conditional independence and d-separation as graphoids (`Graphoid/`), and m-separation on ADMGs,
  sound and complete (`ADMG.msepSet_iff`).
* The nested Markov property: fixing does not depend on the order (`ADMG.fixSeqK_invariant`), the
  equivalence with the nested factorization (`ADMG.nestedMarkov_iff_nestedFactorizes`), and the law of
  every model with latent variables and a positive observed law has it (`Nested.nestedMarkov_general`).
* The Verma constraint does not follow from the conditional independences:
  `VermaConverse.verma_converse`.

**Counterfactual queries**, from the set of all experiments `P*` (names in `PearlDoCalculus.Ctf`)
* ID\*, with three repairs of the printed text, is sound and complete for `P(γ)`: `idStar_iff`.
* Two versions of IDC\* are sound for `P(γ | δ)`: `idcStarA_sound` (without merging) and
  `idcStarM_sound` (with merging).
* A failure of either means "not identifiable" outside stated cases: `idcStarA_exact`,
  `idcStarM_exact`.
* Conjecture R, which would have made the version without merging complete, is **false**:
  for example `Examples.RCounter.identifiable_chain`.

**Computation**
* The checks run inside Lean and agree with the definitions: `Computable.dsepSetB_iff`,
  `Computable.idcCheckC_eq`.
* The identifying formula is computed, proved derivable and simplified by proved steps:
  `Formula.idFormulaS_derives`, `Formula.idcFormulaS_derives`.
* `lake exe idcheck FILE` answers for a graph in a text file, prints the formula or the hedge, and
  with `--certify` writes a Lean certificate.

## How it is checked

* **Three independent kernels** check every proof: Lean's own at every build, nanoda and Gruszka on
  every tag. Lean4Lean checks them too, but follows Lean's kernel and is not counted as independent.
  The external checks trust the same exporter.
* **Frozen statements.** The gates compare the printed statements, definitions and axioms of the
  main results, line for line, at every commit.
* **Definitions.** Each core definition stands beside its source in [definitions.md](definitions.md).
  A core of them is restated in Rocq from the papers, without reading the Lean files but by the same
  family of language models, and agrees with Lean on a corpus of 5 499 cases.
* **Cross-checks.** Python references written from the papers agree with the computable procedures on
  about 2 000 random small graphs, on every tag.
* **IDC\*.** Both versions agree with a Python version on 38 817 queries, a search of 49 001 288
  queries on four observed variables found no counterexample to R_M, and the R package cfid 0.2.0 was
  compared. These are computations, not proofs. Their scope is in [results.md](results.md),
  section "Counterfactual queries: ID\* and IDC\*".

## Open questions

1. **Is IDC\* with merging complete?** This is conjecture R_M: whenever it fails, `P(γ | δ)` is not
   identifiable. There is no proof and no known counterexample. Two things are missing:
   * a proof that the query is not identifiable when ID\* fails at line 5 on both `γ′ ∧ δ′` and `δ′`.
     `lemmaJ` covers only a part of this case;
   * a proof that the procedure never fails with `γ′ ∧ δ′` inconsistent at line 5. Such a query has
     probability 0, so a failure would be wrong.
2. **Is IDC\* as printed by Shpitser and Pearl (2008) complete?** Nothing here proves or refutes it.
   Our two versions differ from the printed text, and no query here shows that text incomplete under
   every reading.
3. **Are the suspected errata real?** Three places in the printed ID\* and IDC\* do not work as we read
   them (G1, G2 and G4 in [review-phase4.md](review-phase4.md)). Lean has an example for each, but
   whether the reading is right awaits an outside review and a check against published errata. The
   same holds for our reading of the step repaired in `notes/tails-gap.md`.
4. **Do the definitions mean what the literature means?** A kernel cannot say. Language models have
   reviewed a part of them; no outside expert has.
5. **What holds with binary variables only?** "Not identifiable" here means for some finite value
   sets. With two values per variable the answer can differ, and it is proved only in special cases
   (`Identification.CFactor.tian_iff`, and families of hedges).

## Limits

* Finite causal diagrams and finite value sets; no continuous variables.
* "Identifiable" compares only models with a positive observed law.
* The completeness of the do-calculus is stated for latent variables without parents.
* The search for R_M covers four observed variables, at most two variables in a subscript, and event
  values 0 and 1. Of the queries with four events it covers a part, and five events only at random.
* On the 38 817 queries, one branch of IDC\* with merging (moving an event after the merging step)
  was never exercised. Its soundness is proved; that the two programs agree there is not checked.
* Rocq restates definitions and checks examples. It does not reprove the completeness theorems.
* The translation from a text file to a graph in `idcheck` is not verified.
* Transportability and selection bias are not covered ([roadmap.md](roadmap.md)).

## Building

```bash
git clone https://github.com/Johaan70/PearlDoCalculus && cd PearlDoCalculus
lake exe cache get
lake build                                  # "Build completed successfully"
lake env lean verification/Headline.lean    # the axioms of the main results
scripts/check.sh                            # "CHECK OK"
scripts/check_phases.sh                     # "PHASES OK"
```

Lean v4.33.0, Mathlib `db584cd6`. License: Apache 2.0. The proofs were developed with substantial help
from Claude (Anthropic); every proof is checked by Lean.
