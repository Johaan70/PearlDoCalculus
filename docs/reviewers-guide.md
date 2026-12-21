# A reviewer's guide, in the standard terms

*For a reader who knows identification of counterfactuals and has not seen this repository.
Written at tag `v4.446` (unit D1), revised at `v4.449` (unit D3). The terms are those of SP08
(Shpitser and Pearl, "Complete Identification Methods for the Causal Hierarchy", JMLR 9, 2008).
[terminology.md](terminology.md) gives each term's page in SP08, the Lean name that stands for it,
and the differences in meaning; it also lists the terms that SP08 does not have.
[audit-definitions.md](audit-definitions.md) (unit E1, v5.1) checks the definitions behind
`Hedge.idCheck_iff`, `ADMG.idCheck_iff_general` and `idcStarM_sound` against Tian and Pearl (2002)
and Shpitser and Pearl (2006, 2008): positivity, value sets, latent variables, the model class.*

Every item carries one mark:

| mark | meaning |
|---|---|
| **[proved]** | a theorem in Lean 4, named after the claim, with only Lean's three standard axioms |
| **[checked]** | a finite computation, with its scope stated; not a theorem |
| **[searched]** | a search that found nothing, with its scope stated; not a theorem |
| **[conjectured]** | stated, not proved |

Lean files are given relative to `PearlDoCalculus/`. Lean names are given with their namespace only
where it is not `PearlDoCalculus.Ctf`.

**The question.** Given a causal diagram and conjunctions of counterfactual events γ and δ, is
`P(γ | δ)` identifiable from `P*`, the set of all experiments? Identifiable means: any two models on
the diagram with the same `P*` give `P(γ | δ)` the same value, whenever both give δ positive
probability. The observed law is assumed positive. "Not identifiable" below always means
*not identifiable for some finite value sets*, since a query fixes only which values are equal.

**The two procedures.** Two versions of IDC\* are studied. Both answer yes or no, without an
expression.
* **IDC\* without merging** (`idcStarA`, `Ctf/IdcAmended.lean`): line 4 works on the parallel worlds
  graph with unmerged nodes; line 5 asks ID\* about `γ′ ∧ δ′` and about `δ′`.
* **IDC\* with merging** (`idcStarM`, `Ctf/IdcMerged.lean`): the same, and before line 4 the events
  are rewritten by the node equalities that make-cg finds, and the part of δ that is independent
  of the rest of the query is dropped.

Neither is SP08's Fig. 12 as printed. [terminology.md](terminology.md), section 4, sets the three
side by side, line by line.

**What is not claimed.** Nothing here proves or refutes the completeness of IDC\* as printed in SP08
(Theorem 31). No query in this repository shows the printed IDC\* incomplete under every reading of
the printed text ([design-phase4b.md](design-phase4b.md), C7.4).

## 1. What is proved

For every theorem below, `#print axioms` gives

`[propext, Classical.choice, Quot.sound]`

and nothing else: no `sorry`, no added axiom. Section 1.4 says how to print this yourself.

### 1.1 Interventional queries

| | claim | Lean name | file |
|---|---|---|---|
| P1 **[proved]** | The ID algorithm is sound and complete: it succeeds exactly when `P_x(y)` is identifiable from `P(v)`. | `Hedge.idCheck_iff` | `Hedge/Complete.lean` |
| P2 **[proved]** | The do-calculus is complete for identifying `P_x(y)`: identifiable, accepted by ID, and derivable by the three rules to an expression without `do` are equivalent. | `DoCalc.docalc_triangle` | `DoCalc/Triangle.lean` |
| P3 **[proved]** | The IDC algorithm is sound and complete for `P_x(y \| w)`. | `Idc.idcCheck_iff` | `Idc/Complete.lean` |

### 1.2 Conjunctions of counterfactual events, `P(γ)`

| | claim | Lean name | file |
|---|---|---|---|
| P4 **[proved]** | Nodes that make-cg merges are equal in every unit where γ holds (SP08, Lemma 24). | `makeCg_merge` | `Ctf/Graph.lean` |
| P5 **[proved]** | If make-cg returns INCONSISTENT, then `P(γ) = 0` in every model. | `prob_eq_zero_of_inconsistent` | `Ctf/Graph.lean` |
| P6 **[proved]** | ID\*, with three repairs of the printed text, is sound and complete for `P(γ)` from `P*`. | `idStar_iff` | `Ctf/IdStar.lean` |
| P7 **[proved]** | SP08's graphical criterion (Theorem 32), read on the counterfactual graph of P4, holds exactly when `P(γ)` is not identifiable. | `not_identifiable_iff_cgWitness` | `Ctf/IdStar.lean` |

The three repairs of P6 are listed in [design-phase4.md](design-phase4.md), section 3 (G1 to G3).

### 1.3 Conditional counterfactual queries, `P(γ | δ)`

| | claim | Lean name | file |
|---|---|---|---|
| P8 **[proved]** | Rule 2 of the do-calculus holds on the parallel worlds graph. This is what line 4 of IDC\* uses. | `twin_rule2` | `Ctf/Twin.lean` |
| P9 **[proved]** | IDC\* without merging is sound: if it succeeds, `P(γ \| δ)` is identifiable. | `idcStarA_sound` | `Ctf/IdcAmended.lean` |
| P10 **[proved]** | If IDC\* without merging fails, and at line 5 ID\* fails on only one of `γ′ ∧ δ′` and `δ′`, then `P(γ \| δ)` is not identifiable. | `idcStarA_exact` | `Ctf/IdcAmended.lean` |
| P11 **[proved]** | On `Z ↔ C ↔ Y` with no directed edges, `Y` and `Z` are d-separated without conditioning and not given `C`, and some model has `P(y \| z, c) ≠ P(y \| c)`. | `Examples.IdcStarG4.g4_witness` | `Examples/IdcStarG4.lean` |
| P12 **[proved]** | IDC\* with merging is sound. | `idcStarM_sound` | `Ctf/IdcMerged.lean` |
| P13 **[proved]** | If IDC\* with merging fails, `γ′ ∧ δ′` at line 5 is not inconsistent, and ID\* fails there on only one of `γ′ ∧ δ′` and `δ′`, then `P(γ \| δ)` is not identifiable. | `idcStarM_exact` | `Ctf/IdcMerged.lean` |
| P14 **[proved]** | If a set of events forces two counterfactual variables to be equal by rule 3 and consistency, then they are equal in every unit where the events hold. | `Merged.eval_eq` | `Ctf/Merge.lean` |
| P15 **[proved]** | Rewrite γ by such equalities, forced by δ and by the events of γ that are kept. If the new γ′ is independent of δ, and ID\* succeeds on γ′, then `P(γ \| δ)` is identifiable. | `idcAll_of_rewrite_check` | `Ctf/Merge.lean` |
| P16 **[proved]** | Rewrite δ by the equalities that δ itself forces. If δ then splits into δ₁ and δ₂, with δ₂ independent of γ and δ₁ together, and ID\* succeeds on `γ ∧ δ₁` and on `δ₁`, then `P(γ \| δ)` is identifiable. | `idcAll_of_split_check` | `Ctf/MergeDelta.lean` |
| P17 **[proved]** | Suppose two models have the same `P*`, taken from the completeness proof for `P(γ ∧ δ)`, and `P(γ ∧ δ)` is 0 in one and positive in the other. If δ is possible in both, `P(γ \| δ)` is not identifiable. | `lemmaJ` | `Ctf/LemmaJ.lean` |

* **On P11.** As we read line 4 of Fig. 12, the test `(Y_x ⊥ γ′)` does not condition on the other
  events of δ′. P11 shows that a test without that conditioning can accept a step that changes the
  value. The model is proved; that the printed line means this is our reading, so it is recorded
  as a *suspected* erratum ([design-phase4.md](design-phase4.md), G4). Both versions of IDC\* here
  condition on the other events of δ′.
* **The gap.** P10 and P13 leave out the case where ID\* fails on both `γ′ ∧ δ′` and `δ′`. P17 covers
  a part of it. No theorem covers the rest.
* **Latent variables.** P1 to P3, P6, P9, P10, P12 and P13 are stated for diagrams whose latent
  variables have no parents. `PearlDoCalculus.ADMG.idCheck_iff_general` and `idcCheck_iff_general`
  (`ADMG/Complete.lean`) drop that assumption for P1 and P3. For the others except P2 it is dropped
  by `idStar_iff_exo`, `idcStarA_sound_exo`, `idcStarA_exact_exo`, `idcStarM_sound_exo` and
  `idcStarM_exact_exo`, in the same files as the theorems they extend.

### 1.4 Printing the axioms

After `lake exe cache get` and `lake build`, from the root of the repository:

```bash
cat > /tmp/ReviewAxioms.lean <<'EOF'
import PearlDoCalculus
#print axioms Hedge.idCheck_iff
#print axioms DoCalc.docalc_triangle
#print axioms Idc.idcCheck_iff
#print axioms PearlDoCalculus.ADMG.idCheck_iff_general
#print axioms PearlDoCalculus.ADMG.idcCheck_iff_general
open PearlDoCalculus.Ctf
#print axioms makeCg_merge
#print axioms prob_eq_zero_of_inconsistent
#print axioms idStar_iff
#print axioms idStar_iff_exo
#print axioms not_identifiable_iff_cgWitness
#print axioms twin_rule2
#print axioms idcStarA_sound
#print axioms idcStarA_sound_exo
#print axioms idcStarA_exact
#print axioms idcStarA_exact_exo
#print axioms Examples.IdcStarG4.g4_witness
#print axioms idcStarM_sound
#print axioms idcStarM_sound_exo
#print axioms idcStarM_exact
#print axioms idcStarM_exact_exo
#print axioms Merged.eval_eq
#print axioms idcAll_of_rewrite_check
#print axioms idcAll_of_split_check
#print axioms lemmaJ
#print axioms idcStarMT_eq
#print axioms Examples.RCounter.possible
#print axioms Examples.RCounter.idcStarA_chain
#print axioms Examples.RCounter.residual_chain
#print axioms Examples.RCounter.identifiable_chain
#print axioms Examples.RCounter.idcStarA_chain03
#print axioms Examples.RCounter.residual_chain03
#print axioms Examples.RCounter.identifiable_chain03
#print axioms Examples.RCounter.holds_joint_iff
#print axioms Examples.RCounter.cond_eq
#print axioms Examples.MergeRewrite.merged_b11
#print axioms Examples.MergeRewrite.identifiable_s1
#print axioms Examples.MergeRewrite.identifiable_s2
#print axioms Examples.DeltaSplit.merged_v3
#print axioms Examples.DeltaSplit.merged_v2
#print axioms Examples.DeltaSplit.holds_delta15
#print axioms Examples.DeltaSplit.identifiable_01
#print axioms Examples.DeltaSplit.identifiable_10
#print axioms Examples.IdcStarANo.idcStarA_01
#print axioms Examples.IdcStarANo.idcStarA_10
#print axioms Examples.IdcStarANo.residual_01
#print axioms Examples.IdcStarANo.residual_10
#print axioms Examples.IdcStarANo.idcStarA_s1
#print axioms Examples.IdcStarANo.idcStarA_s2
#print axioms Examples.IdcStarANo.residual_s1
#print axioms Examples.IdcStarANo.residual_s2
EOF
lake env lean /tmp/ReviewAxioms.lean
```

The statements of P1, P3 (in the form `idcCheck_iff_general`), P4 to P8 and P11 are also frozen as
printed text in `verification/`, and the commit gates compare them. So, since `v4.448`, are P9, P10
and P12 to P17, with the `_exo` forms of P9, P10, P12 and P13 and the definitions they all depend on
([StatementsGuide.lean](../verification/StatementsGuide.lean)). Since `v4.449` the rest are too: P2, P3
in its own form, and the theorems marked **[proved]** in sections 2.2 and 5, with the definitions they
depend on ([StatementsGuide2.lean](../verification/StatementsGuide2.lean)). So every theorem marked
**[proved]** in this guide is frozen.

## 2. What is checked by computation

None of this is a theorem about identifiability. The counts of the long runs (K2, K3, K5's sample,
K6, and S1 in section 3) are those reported from the runs on GitHub Actions, whose logs need a sign-in;
the scripts and workflows are in the repository.

### 2.1 The proofs, by other kernels

**K1 [checked].** On every tag, three programs check every proof of the library again, from an export
of the compiled library: nanoda (`external-kernel.yml`), Gruszka (`gruszka.yml`) and Lean4Lean
(`lean4lean.yml`). On `v4.445` all three passed. Each must also reject an export with one proof replaced by another's.
* **Scope.** nanoda and Gruszka are independent implementations. Lean4Lean follows the algorithms of
  Lean's own kernel and is not counted as independent. All three trust the same exporter,
  `lean4export`.
* **What it does not show.** A kernel checks proofs, not definitions. Whether the Lean definitions mean
  what SP08 means is for a reader to judge ([definitions.md](definitions.md)); no outside expert has
  reviewed them.

### 2.2 The Lean procedures against a second implementation

**The corpus.** 38 817 queries `P(γ | δ)`, used by both items below: 1 209 on 300 random causal
diagrams, and 37 608 on the causal diagrams with three observed variables, with two or three events
and at most two variables in a subscript ([design-phase4b.md](design-phase4b.md), B1). The second
implementation is a Python version of the same procedure, written from the Lean text. So these
checks compare two programs; they are not independent evidence that the procedure is right.

**K2 [checked] (unit C3).** For IDC\* without merging, Lean's evaluation gives the Python version's
answer on all 38 817 queries: 13 656 succeed; 16 779 fail with ID\* failing only on `γ′ ∧ δ′`; 163
fail with ID\* failing only on `δ′`; 8 219 fail with ID\* failing on both. (`idcStarA`,
`Ctf/IdcAmended.lean`; `lean-cross-full.yml`.)

**K3 [checked] (unit C5).** For IDC\* with merging, the same on all 38 817 queries, with the same four
counts: 0 disagreements, 0 timeouts, 0 errors. (`idcStarM`, `Ctf/IdcMerged.lean`; `lean-cross-m.yml`,
`lean-cross-m-tabled.yml`.)
* 13 752 of them were evaluated by a faster function. It equals `idcStarM` on every input **[proved]**
  (`idcStarMT_eq`, `Ctf/IdcTable.lean`).
* **Scope, from C10.5.** On this corpus line 4 never moves an event after the merging step, by the
  Python version. So **the branch that moves an event after merging and then starts again was never
  exercised**, and K3 is no evidence that Lean and Python agree there. The soundness of that branch
  does not rest on K3: P12 holds for every input.
* K3 compares the final answer and which of the two ID\* calls fails, not the steps on the way.
* Both K2 and K3 rely on Lean's evaluator, not on a kernel.
* Nothing follows for queries outside the corpus.

**K4 [checked] (unit B1).** On the same corpus every failure is right: each of the failing queries
has an explicit pair of models with the same `P*` and different `P(γ | δ)`, verified in exact
arithmetic (`verification/phase4b_oracle.py`). Which queries fail is taken from the Python version; by
K2 and K3 they are the same for both versions of IDC\*, and the same in Lean.

### 2.3 Against the R package cfid

cfid 0.2.0 (S. Tikka, CRAN) is an implementation of ID\* and IDC\* by another author.

**K5 [checked] (unit C7).** Six named queries and a sample of 20 from the search
of section 3, `cfid.yml`:
* On the counterexamples B11 and B15 of section 5, cfid succeeds. Its expressions equal `P(γ | δ)`
  exactly in the random binary models tried.
* On two further queries, called `s1` and `s2` in section 5.3, cfid answers "not identifiable", while
  Lean proves them identifiable (`Examples.MergeRewrite.identifiable_s1`, `identifiable_s2`,
  `Examples/MergeRewrite.lean`).
* With the sample, the run reports 18 agreements and 3 disagreements. The one new disagreement is a
  query of the same kind as `s1` and `s2`, shown identifiable by hand and by the Python version, not
  in Lean.

**K6 [checked] (unit C8).** A larger sample, `cfid-classes.yml`. The queries come from the search of
section 3 with IDC\* without merging, and all are ones on which that version fails and IDC\* with
merging succeeds.
* 100 sampled queries where the equalities forced by δ alone are enough: cfid succeeds on 100.
* All 114 distinct queries where γ's own events are needed to force the equality: cfid answers "not
  identifiable" on 114. The value found by IDC\* with merging was right in every random model tried,
  and cfid succeeds on all 114 once γ is rewritten.
* **Scope.** For `s1` and `s2` identifiability is a Lean theorem. For the 114 it rests on the Python
  version of a procedure that is proved sound in Lean, and on the models tried. This is about cfid
  0.2.0, whose source states that line 4 merges nodes given δ only. It says nothing about the
  algorithm as printed in SP08.

## 3. What was searched

**S1 [searched] (unit B10, run #6).** The search looks for a query on which IDC\* with merging fails,
with ID\* failing on both `γ′ ∧ δ′` and `δ′`, and for which no pair of models separating `P(γ | δ)` is
found. **It found none.**

| part | scope | coverage | queries |
|---|---|---|---|
| A | all queries with two or three events | complete | 12 031 508 |
| A4 | all queries with four events, one of them in γ | 5 370 of 16 056 units, a seeded random order | 27 155 380 |
| B | random queries with four or five events (236 062 with five) | a random sample | 9 814 400 |
| all | | | 49 001 288 |

The exact scope, for every part:
* causal diagrams with **four observed variables**, all 1 567 up to renaming, with latent variables
  only as bidirected arcs;
* at most **two variables in a subscript**;
* event values named 0 and 1 only, and queries counted up to swapping the two names;
* a *unit* is a causal diagram with a first event of γ.

Six queries of part B ran out of memory in the search; each was later shown not identifiable by an
explicit pair of models (`verification/phase4b_run5_memory.py`).

Qualifications:
* The search uses the Python version of IDC\* with merging (`verification/phase4b_four.py`,
  `four-vertices.yml`), not Lean. That it agrees with Lean's is checked on another corpus (K3), not
  on these queries.
* The counts are those reported from the run. They are recorded in
  [design-phase4b.md](design-phase4b.md), section B10, "Run #6".
* It does not test the other way to contradict the conjecture of section 4, its part (b).

**S2 [searched] (unit B9).** For part (b) of section 4: 706 237 runs of the Python version (the corpus
of K2, and queries on those diagrams with four observed variables that contain a directed path of
three, with one event in γ and at most three in δ) reached no query of that kind
(`verification/phase4b_b94.py`; [design-b9.md](design-b9.md), section 9).

**Not searched:** five or more observed variables; event values other than 0 and 1;
subscripts with three or more variables; four events with two of them in γ, except for random ones in
part B; more than five events.

## 4. What is conjectured

**J1 [conjectured] (conjecture R_M).** *IDC\* with merging is complete: whenever it fails, `P(γ | δ)`
is not identifiable from `P*`.* (About `idcStarM`, `Ctf/IdcMerged.lean`; stated in
[design-phase4b.md](design-phase4b.md), B14.9, not in Lean.)

By P13 it is equivalent to two statements together:
* **(a)** if it fails, and at line 5 ID\* fails on both `γ′ ∧ δ′` and `δ′`, then `P(γ | δ)` is not
  identifiable;
* **(b)** it never fails with `γ′ ∧ δ′` inconsistent at line 5. For such a query `P(γ | δ) = 0`, so a
  failure would be wrong.

**The evidence** is K4 (on that corpus the conjecture holds, by the Python version), S1 for (a), and
S2 for (b). There is no proof. In (a) the open case is the one P17 does not reach: every pair of
models that the completeness proof for `P(γ′ ∧ δ′)` supplies makes δ′ impossible in one of the two.

## 5. What is known to be false

**F1 [proved false] (conjecture R).** *IDC\* **without** merging is complete when, at line 5, ID\*
fails on both `γ′ ∧ δ′` and `δ′`.* It is false. For each query below, Lean proves three things:
the procedure fails; at line 5 ID\* fails on both parts; and `P(γ | δ)` is identifiable for every
choice of value sets. There is no single Lean theorem called the negation of R: the three theorems
together are the refutation.

### 5.1 The two rules, as used here

For every unit `u` of every model on the diagram:
* **Rule 3**, as an equality of variables: `Y_{x,z} = Y_x`, if no variable of `Z` is an ancestor of
  `Y` once the arrows into `X` are cut.
* **Consistency**: if `Z_x = z`, then `Y_x = Y_{x,z}`. This is the form of Malinsky, Shpitser and
  Richardson (2019), Proposition 1: `B(a) = b` implies `V(a, b) = V(a)`.

Neither is a rule of SP08 under these names. SP08's closest statements are the Axiom of Composition
and Lemma 24. The sources of both names are in [terminology.md](terminology.md), section 1.

In Lean both are contained in `Merged` and `Merged.eval_eq` (`Ctf/Merge.lean`).

### 5.2 Counterexample B11

**Diagram.** `V0 → V1 → V2 → V3`, either with no latent variable, or with `V0 ↔ V3`.

**Query.** `P(γ | δ)` with γ: `V3_{v1=0} = 1`, and δ: `V1_{v0=0} = 0`, `V2_{v0=0} = 0`,
`V2_{v0=1} = 1`.

**Derivation.** Take any unit in which δ holds.

| step | statement | by |
|---|---|---|
| 1 | `V2_{v0=0} = V2_{v0=0,v1=0}` | consistency, from `V1_{v0=0} = 0` in δ |
| 2 | `V2_{v0=0,v1=0} = V2_{v1=0}` | rule 3: with `V1` set, `V0` is not an ancestor of `V2` |
| 3 | `V2_{v1=0} = 0` | steps 1 and 2, and `V2_{v0=0} = 0` in δ |
| 4 | `V3_{v1=0} = V3_{v1=0,v2=0}` | consistency, from step 3 |
| 5 | `V3_{v1=0,v2=0} = V3_{v2=0}` | rule 3: with `V2` set, `V1` is not an ancestor of `V3` |

So `γ ∧ δ` holds exactly when `V3_{v2=0} = 1` and δ hold:

| step | statement | by |
|---|---|---|
| 6 | `P(γ \| δ) = P(V3_{v2=0} = 1 \| δ)` | steps 4 and 5 |
| 7 | `V3_{v2=0}` is independent of δ | `V3_{v2=0}` depends only on `V3`'s own `U` variables, the one shared with `V0` included. δ depends only on those of `V1` and `V2`, since its subscripts set `V0`. They have none in common. |
| 8 | `P(γ \| δ) = P(V3_{v2=0} = 1) = P_{v2=0}(V3 = 1)` | step 7; the last term is in `P*` |

**In Lean.**

| claim | no latent variable | with `V0 ↔ V3` |
|---|---|---|
| IDC\* without merging fails **[proved]** | `idcStarA_chain` | `idcStarA_chain03` |
| at line 5, ID\* fails on both parts **[proved]** | `residual_chain` | `residual_chain03` |
| `P(γ \| δ)` is identifiable **[proved]** | `identifiable_chain` | `identifiable_chain03` |

* All are in `Examples/RCounter.lean`, namespace `Examples.RCounter`. Steps 1 to 5 are
  `Examples.RCounter.holds_joint_iff` **[proved]**, and step 8 is `Examples.RCounter.cond_eq`
  **[proved]**. The same equality of `V3_{v1=0}` and `V3_{v2=0}`, from the general rules, is
  `Examples.MergeRewrite.merged_b11` **[proved]** (`Examples/MergeRewrite.lean`).
* `Examples.RCounter.possible` **[proved]**: some model with a positive observed law gives `γ ∧ δ`
  positive probability, so the claim is not vacuous.
* IDC\* with merging succeeds on this query **[checked]**, by the Python version and by Lean's evaluator
  (`verification/phase4b_b14_lean.txt`).

### 5.3 Two smaller relatives

Both are **[proved]** in the same three respects: `identifiable_s1`, `identifiable_s2`
(`Examples/MergeRewrite.lean`), and `idcStarA_s1`, `residual_s1`, `idcStarA_s2`, `residual_s2`
(`Examples/IdcStarANo.lean`). In both, an event of γ itself is needed to force the equality.

* **s1.** Diagram `V0 → V1 → V2 → V3`, `V0 ↔ V3`; query
  `P(V0 = 1, V3 = 1 | V2_{v0=1} = 0, V2_{v1=0} = 1)`. From `V0 = 1` in γ, consistency gives
  `V2 = V2_{v0=1}`, which is 0 by δ. Then `V3 = V3_{v2=0}`, again by consistency.
* **s2.** Diagram `V0 → V1`, `V0 → V2`, `V1 → V2`, `V2 → V3`; query
  `P(V1_{v0=0} = 1, V3_{v0=0} = 1 | V2_{v0=0,v1=1} = 1, V2_{v1=0} = 0)`. From `V1_{v0=0} = 1` in γ,
  consistency gives `V2_{v0=0} = V2_{v0=0,v1=1}`, which is 1 by δ. Then
  `V3_{v0=0} = V3_{v0=0,v2=1}` by consistency, and that is `V3_{v2=1}` by rule 3.

### 5.4 Counterexample B15

**Diagram.** `V0 → V1 → V2`, `V0 → V3`, `V1 → V3`, `V2 → V3`, `V0 ↔ V2`, `V1 ↔ V3`.

**Query.** `P(γ | δ)` with γ: `V0 = a`, and δ: `V1_{v0=a} = 0`, `V2_{v0=a} = 0`,
`V3_{v0=b,v1=0} = 0`, for `(a, b) = (0, 1)` and for `(a, b) = (1, 0)`.

Here γ needs no rewriting. The equalities rewrite δ, and a part of it then cancels.

**Derivation.** First, two equalities, in any unit:

| step | statement | by |
|---|---|---|
| 1 | if `V1_{v0=a} = 0`, then `V2_{v0=a} = V2_{v0=a,v1=0}` | consistency |
| 2 | `V2_{v0=a,v1=0} = V2_{v1=0}` | rule 3: with `V1` set, `V0` is not an ancestor of `V2` |
| 3 | `V2_{v0=b,v1=0} = V2_{v1=0}` | rule 3, likewise |
| 4 | if `V2_{v1=0} = 0`, then `V3_{v0=b,v1=0} = V3_{v0=b,v1=0,v2=0}` | step 3, then consistency |

So, given its first event, δ's second event is `V2_{v1=0} = 0` (steps 1 and 2); given that, its third
is `V3_{v0=b,v1=0,v2=0} = 0` (step 4). Hence δ holds exactly when these three events hold:

`V1_{v0=a} = 0`, `V2_{v1=0} = 0`, `V3_{v0=b,v1=0,v2=0} = 0`.

| step | statement | by |
|---|---|---|
| 5 | `{V0 = a, V2_{v1=0} = 0}` is independent of `{V1_{v0=a} = 0, V3_{v0=b,v1=0,v2=0} = 0}` | The first pair depends only on the `U` variables of `V0` and `V2`, the shared one included. The second depends only on those of `V1` and `V3`, the shared one included. They have none in common. |
| 6 | `P(γ \| δ) = P(V0 = a \| V2_{v1=0} = 0)` | step 5: the factor of the second pair cancels between numerator and denominator |
| 7 | `= P_{v1=0}(V0 = a, V2 = 0) / P_{v1=0}(V2 = 0)` | rule 3: `V0 = V0_{v1=0}`; both terms are in `P*` |

**In Lean.**

| claim | `(a, b) = (0, 1)` | `(a, b) = (1, 0)` | file |
|---|---|---|---|
| IDC\* without merging fails **[proved]** | `idcStarA_01` | `idcStarA_10` | `Examples/IdcStarANo.lean` |
| at line 5, ID\* fails on both parts **[proved]** | `residual_01` | `residual_10` | `Examples/IdcStarANo.lean` |
| `P(γ \| δ)` is identifiable **[proved]** | `identifiable_01` | `identifiable_10` | `Examples/DeltaSplit.lean` |

* In `Examples/DeltaSplit.lean`, steps 1 and 2 are `merged_v2` **[proved]**, step 4 is `merged_v3`
  **[proved]**, and the rewriting of δ is `holds_delta15` **[proved]**. The identifiability follows by P16.
* The expression of step 7 is not stated in Lean. It was compared with `P(γ | δ)` in exact arithmetic
  in 196 cases (a random model and one of the two queries), and was equal in all **[checked]**
  (`verification/phase4b_b15.py`).
* IDC\* with merging succeeds on this query **[checked]**, by the Python version and by Lean's evaluator
  (`verification/phase4b_b14_lean.txt`).

## 6. Where to look next

* [Headline.lean](../verification/Headline.lean): the project's main results in full, in one Lean file,
  with their axioms.
* [terminology.md](terminology.md): the terms, with pages in SP08 and Lean names.
* [auditing.md](auditing.md): how to build the library and run the gates.
* [definitions.md](definitions.md): each core definition beside its source.
* [design-phase4b.md](design-phase4b.md): the working record behind sections 2 to 5, in the
  repository's own vocabulary.
