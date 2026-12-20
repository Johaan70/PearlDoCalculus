# Results in detail

The theorems of the project topic by topic, with their statements, the ideas of the
proofs, the checks of the definitions, the scope and related work. The short overview is
[README.md](../README.md). [HANDOFF.md](../HANDOFF.md) has the file map (section 4) and
the release and audit history (section 9), and [EXPLAINER.md](../EXPLAINER.md) is an
introduction in plain language. File names in the text are relative to the root of the
repository or to `PearlDoCalculus/`. The rounds mentioned in places are the numbered work
rounds of the development.

**In short:** **completeness of the ID algorithm** (`Hedge.idCheck_iff`), and **completeness of the do-calculus for identification**, with the triangle check / identifiable / derivable (`DoCalc.docalc_complete`, `DoCalc.docalc_triangle`); d-separation soundness and completeness (vertices and sets), each rule of the do-calculus as an exact equivalence (all three rules in full, for sets), the three rules of the do-calculus in Pearl's formulation without additional assumptions, and the back-door and front-door adjustment formulas under Pearl's criteria stated in terms of paths, machine-checked; and an identification layer with latent variables (identifiability as a definition; back-door, front-door and fully observed models give identifiable effects; hedge families are not identifiable; c-component factorization, Tian's identification theorem with an explicit formula, and the exact dividing line for a single intervention `x`, `tian_iff`). For counterfactual queries from the set of all experiments `P*`: ID\*, with three repairs of the printed text, is sound and complete (`Ctf.idStar_iff`); two versions of IDC\* are sound (`Ctf.idcStarA_sound`, `Ctf.idcStarM_sound`); the one without merging is proved incomplete, by counterexamples to conjecture R; and the completeness of the one with merging, conjecture R_M, is open. The theorems in one file: `verification/Headline.lean`. No `sorry` in the project, and a clean build prints no warnings. The code has been cleaned up (`docs/history/CLEANUP.md`): one topic per file, an English module docstring on every file, consistent names, no duplicated helpers. Audit of the final state from a fresh clone: `verification/AuditFinal.lean` (see `README.md` and section 9 of `HANDOFF.md`).

## Contents

- [Soundness of d-separation](#soundness-of-d-separation)
- [Do-calculus](#do-calculus)
- [Adjustment formulas](#adjustment-formulas)
- [Completeness of d-separation](#completeness-of-d-separation)
- [D-separation as an exact criterion, and completeness of rules 1 and 2](#d-separation-as-an-exact-criterion-and-completeness-of-rules-1-and-2)
- [Conditional independence as a graphoid](#conditional-independence-as-a-graphoid)
- [Identification with latent variables](#identification-with-latent-variables)
- [Completeness of the do-calculus for identification](#completeness-of-the-do-calculus-for-identification)
- [Conditional effects: the IDC check](#conditional-effects-the-idc-check)
- [Latents with parents: ADMGs](#latents-with-parents-admgs)
- [Nested Markov models: fixing (phase 3)](#nested-markov-models-fixing-phase-3)
- [Nested Markov models: invariance and factorization (phase 3b)](#nested-markov-models-invariance-and-factorization-phase-3b)
- [Counterfactuals (phase 4)](#counterfactuals-phase-4)
- [Counterfactual queries: ID\* and IDC\*](#counterfactual-queries-id-and-idc)
- [The checks, computed](#the-checks-computed)
- [The identifying formula](#the-identifying-formula)
- [Checks of the definitions](#checks-of-the-definitions)
- [Kernel replay with leanchecker](#kernel-replay-with-leanchecker)
- [External kernel check with nanoda](#external-kernel-check-with-nanoda)
- [Third kernel check with Lean4Lean](#third-kernel-check-with-lean4lean)
- [Third independent kernel check with Gruszka](#third-independent-kernel-check-with-gruszka)
- [Cross-check of the computable procedures](#cross-check-of-the-computable-procedures)
- [The core restated in Rocq](#the-core-restated-in-rocq)
- [Proof architecture of d-separation soundness](#proof-architecture-of-d-separation-soundness)
- [Negative results](#negative-results)
- [Other verified results](#other-verified-results)
- [Scope](#scope)
- [Related work](#related-work)

## Soundness of d-separation

```lean
theorem WalkPath.dsep_sound_path (M : CausalModel G α) (Z : Finset V) (x y : V)
    (h : G.DSeparatedPath Z x y) : CondIndep M {x} {y} Z
```

For every `CausalModel` (finite vertex set, finite value types, kernels
P(v | pa(v)) as PMFs): if every *path* between `x` and `y` is blocked by `Z` in
Pearl's sense, then `x` and `y` are conditionally independent given `Z` in the
product-form sense of `CondIndep`. All assumptions are those built into
`CausalModel`; the theorem adds none. This is the classical soundness statement
for d-separation in discrete Bayesian networks, for single vertices `x`, `y`.

The set version:

```lean
theorem SetSound.dsep_sound_set (M : CausalModel G α) (X Y Z : Finset V)
    (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z)
    (h : DSeparatedSet G Z X Y) : CondIndep M X Y Z
```

where `DSeparatedSet G Z X Y` means every pair `x ∈ X`, `y ∈ Y` is d-separated
by `Z` in the path-based sense. Pairwise conditional independence does not imply
set independence in general, so this is not a corollary of the vertex version;
it is proved through separation in the moral graph of An(X ∪ Y ∪ Z), with
Lauritzen's theorem and the separator partition generalised to sets
(`Soundness/SetSound.lean`). `X ∩ Y = ∅` is not assumed: it follows from the hypothesis,
since a vertex is never d-separated from itself.

(Lives in `PearlDoCalculus/Soundness/`: the layers `Basic.lean`, `AssignmentCasts.lean`,
`Factorizes.lean`, `AncestralReduction.lean`, `Separator.lean`, the graph step
`BayesBall.lean` and `Lauritzen.lean`, the theorems `DSepSound.lean`, `WalkPath.lean`
and `SetSound.lean`, and `Counterexample.lean`; `Soundness.lean` only imports them.)

The proof goes through the walk-based formulation (`DSepSound.dsep_sound`) and
the equivalence

```lean
theorem DAG.dsepPath_iff_dsep : G.DSeparatedPath Z x y ↔ G.DSeparated Z x y
```

proved by loop erasure: from an open walk, jump to the last occurrence of the
head vertex, keep its incoming edge, and recurse on the shorter rest
(`exists_open_path`). Openness is preserved at every jump; the case where the
jump creates a new collider uses acyclicity (`descend_of_open`). The joint
distribution is proved equal to the classical Bayesian-network factorisation
(`fullJoint_apply_prod`).

```
'WalkPath.dsep_sound_path' depends on axioms: [propext, Classical.choice, Quot.sound]
'DSepSound.dsep_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
```
(from `lake env lean verification/AxiomCheck.lean`)

---

## Do-calculus

Interventions are modelled by `DoCalculus.doModel M X x`, a causal model on the
mutilated graph `cutIn G X` (Pearl's G_{X̄}) in which the vertices of `X` have
point masses at `x`. Its joint distribution is the truncated factorisation

```
P_x(u) = [u_X = x] · ∏_{v ∉ X} P(u_v | u_pa(v))        (doModel_fullJoint)
```

and two semantic checks confirm that it behaves as an intervention: the marginal
on `X` is a point mass at `x` (`doModel_marginal_self`), and `do(∅)` leaves the
model unchanged (`doModel_empty`).

All three rules are proved in product form, which avoids division and holds also
where the conditional probabilities are undefined.

| Rule | Theorem | Graphical condition |
|---|---|---|
| 1: insert/delete observation | `DoCalculus.rule1` | Y ⊥ Z \| X, W in G_{X̄} |
| 2: action/observation exchange | `DoCalculus.rule2` | Y ⊥ Z \| X, W in G_{X̄Z̲} |
| 3: insert/delete action | `Rule3Flag.rule3_general` | Y ⊥ Z \| X, W in G_{X̄, Z(W)‾} |

Rule 1 is d-separation soundness applied to the intervened model. Rule 2 is
proved without an augmented graph, through a *clamp model* on G_{Z̲}
(`clampModel`): every vertex keeps its kernel, but parents in `Z` are read from
`z₀`. It coincides with the observational model where `Z = z₀`, and with the
intervention off `Z` (the vertices of `Z` are sinks in G_{Z̲}), so d-separation
in the clamp model yields the rule. Rule 3 splits `Z` into the part `Z₁` that is
ancestral to `W` and the rest `Z₂ = Z(W)`: `do(Z₂)` is removed by ancestral
marginalisation, and `do(Z₁)` through a *flag model* (`Rule3Flag.flagModel`).
Pearl's augmented graph adds an intervention node `F_z → z` for each `z ∈ Z`;
since `F_z` has a single child, the flag is placed inside the value of `z`
instead, as `Option (α z)`, with `none` meaning "intervened to `z₀`". The flag
model lives on the original graph and contains both the observational and the
intervened distribution, so d-separation soundness applies to it directly and
yields rule 3 without any positivity assumption (`rule3_nocut`, `rule3_core`).
`Z(W)` is taken in G_{X̄}, as in Pearl (`Z2_cutIn_eq`).

An earlier version (`Rule3.rule3`, tag `v2.0`) removed `do(Z₁)` with rule 2
instead, which required P_x(z₁, x, w) > 0. `Rule3Flag.rule3_general` supersedes
it; no rule carries a positivity assumption.

A semantic check shows that the condition of rule 2 does real work: for a hidden
confounder `Z ← U → Y`, the product identity fails
(`Examples.Rule2.rule2_fails_with_confounder`). A positive check shows that the identity
is not vacuous: for `Z → Y` with `Y` a copy of `Z`, the condition holds and both
sides are non-zero (`Examples.Rule2.rule2_holds_nontrivially`).

The identities in rules 2 and 3 hold for every assignment `t`. They are
informative when the `X`-part of `t` equals the intervention value `x`;
otherwise every marginal under `do(X = x)` is zero and both sides vanish.

---

## Adjustment formulas

The back-door and front-door formulas are derived for a general `CausalModel`
from the rules of the do-calculus (`Adjustment.lean`). Each comes in a product
form without positivity, and in Pearl's form with sums and divisions.

| Result | Theorem | Positivity |
|---|---|---|
| Back-door, product form | `backdoor_stratum` | none |
| Back-door, Pearl's formula | `backdoor_adjustment` | P(x, z) > 0 |
| Back-door, Pearl's path criterion | `backdoor_adjustment_criterion` | P(x, z) > 0 |
| Front-door, product form | `frontdoor_product` | none |
| Front-door, Pearl's formula | `frontdoor_adjustment` | P(x) > 0, P(z, x′) > 0 |
| Front-door, Pearl's path criterion | `frontdoor_adjustment_criterion` | P(x) > 0, P(z, x′) > 0 |

Back-door: P(y | do(x)) = Σ_z P(y, x, z) · P(z) / P(x, z). The product form
P(y, x, z) · P(z) = P_x(y, z) · P(x, z) follows from rule 2 and the fact that
an intervention on `X` leaves the marginal on the non-descendants `Z`
unchanged.

Front-door: P(y | do(x)) = Σ_z [P(z, x) / P(x)] · Σ_{x′} P(y, z, x′) · P(x′) / P(z, x′).
The derivation uses rule 2 twice, the commutation of interventions together
with rule 3, and the back-door formula with `X` as adjustment set; the product
form is P_x(y) · P(x) = Σ_z P_z(y) · P(z, x).

The positivity in Pearl's forms is the textbook one: it is needed for the
divisions to be defined. The hypotheses are d-separation conditions. For
back-door they are exactly those Pearl's derivation uses: no vertex of `Z` is a
descendant of `X`, and Y ⊥ X | Z in G_{X̲}. For front-door, the conditions of
steps 2 and 3 are taken with an empty conditioning set (Y ⊥ Z in G_{X̄Z̲} and
Y ⊥ X in G_{Z̄X̄}), where Pearl conditions on `X` and on `Z` respectively; this
is what the rules need when applied inside the intervened models. Under the
front-door criterion both versions hold. For back-door, the step from the criterion
stated in terms of paths is proved: `cutOut_dsep_of_backdoor` derives
Y ⊥ X | Z in G_{X̲} from Pearl's condition that `Z` blocks every path between
`X` and `Y` with an arrow into `X`, and `backdoor_adjustment_criterion` takes the
criterion itself (`BackdoorCriterion`) as hypothesis. The paths are traversed
from `y` to `x`, ending with an arrow into `x`. For front-door, `FrontdoorCriterion`
states Pearl's three conditions: (i) every directed path from `X` to `Y` meets
`Z`; (ii) every path between `X` and `Z` with an arrow into `X` is blocked by ∅;
(iii) every path between `Z` and `Y` with an arrow into `Z` is blocked by `X`.
The lemmas `fd_h1`–`fd_h4` and `fd_hdesc` derive all five hypotheses of
`frontdoor_adjustment` from it, and `frontdoor_adjustment_criterion` takes the
criterion itself as hypothesis. The key fact is that a path open given ∅ has no
colliders, so in the manipulated graphs it is a directed path, or two directed
paths from a common source, which the criterion rules out.

---

## Completeness of d-separation

(Lives in `PearlDoCalculus/Completeness/Chain.lean`, `SingleRules.lean`, `SetRules.lean`, `Rule3ChainCopy.lean`, `Rule3Iff.lean` and `Rule3SetIff.lean`; `Completeness.lean` only imports them.)

`Completeness.dsep_complete`: if `x, y ∉ Z`, `x ≠ y`, and `x` and `y` are not
d-separated given `Z` in `G`, there is a causal model on `G` in which `x` and `y`
are not conditionally independent given `Z`. Together with `dsep_sound`,
d-separation is exactly the graphical criterion for conditional independence:
it holds in every causal model on `G` precisely when the vertices are
d-separated (Geiger, Verma and Pearl, 1990).

The proof is constructive and uses only zero/non-zero probabilities:

- **Chains.** An open walk yields sources `s₀, …, s_k ∉ Z` and vertices
  `z₁, …, z_k ∈ Z`: `s₀` reaches `x`, `s_k` reaches `y`, and both `s_{j−1}` and
  `s_j` reach a parent of `z_j`, all along directed paths avoiding `Z`. Each
  `z_j` is the first vertex of `Z` below a collider (`chain_of_open`). A chain of
  minimal length has distinct `z_j` (`chain_injective`).
- **The model.** Every vertex carries one bit per source. Outside `Z`, a vertex
  takes a fresh uniform bit in component `i` if it is `s_i`, and otherwise the OR
  of component `i` over its parents outside `Z`. The vertex `z_j` is the XOR of
  components `j − 1` and `j`; other vertices of `Z` are constantly `false`
  (`chainModel`).
- **Dependence.** Component `i` of a vertex outside `Z` equals the bit of `s_i`
  exactly when `s_i` reaches it (`chain_support`), so `z_j = b_{j−1} ⊕ b_j`
  (`chain_z`). Given `Z = 0` all bits are equal, so `x = 0` and `y` showing
  `b_k = 1` cannot occur together, while each is possible with `Z = 0` on its own
  (all bits 0, all bits 1). The product form of `CondIndep` fails
  (`chain_not_condIndep`).

The simplest case is a trek `x ← … ← s → … → y` avoiding `Z`: a chain with one source
and no colliders (`Chain.trek`). Its directed paths outside `Z` (`ReachesAvoiding`) are
in `Completeness/Chain.lean`. (Separate proofs of the trek case and of marginal
independence, which the general theorem covers, were deleted in `v4.211`; they are kept
at tag `v4.210`.)

---

## D-separation as an exact criterion, and completeness of rules 1 and 2

`Completeness.dsepPath_iff`: for `x, y ∉ Z` with `x ≠ y`, `x` and `y` are
d-separated given `Z` (classical, path-based) if and only if they are
conditionally independent given `Z` in every causal model on `G`
(`dsep_iff` is the walk-based version). As a semantic check,
`collider_explaining_away` shows for `0 → 2 ← 1` that `0` and `1` are
independent in every model, but dependent given `2` in some model.

`Completeness.rule1_complete`: if `Y` and `Z` are not d-separated given `X ∪ W`
in G_{X̄}, there is a causal model on `G` and a value `x` such that
P_x(y | z, x, w) = P_x(y | x, w) fails. Together with `rule1`, the graphical
condition of rule 1 is exact. The proof lifts the chain model of
`dsep_complete` from G_{X̄} to `G` (`liftSub`): there the vertices of `X`
are constant, so the lifted model under do(X = false) is the chain model
itself (`doModel_liftSub`).

`Completeness.rule2_complete`: if `y` and `z` are not d-separated given `X ∪ W`
in G_{X̄Z̲}, there is a causal model on `G` and values `x`, `z₀`, `t` at which
the product form of `rule2` fails. The chain model on G_{X̄Z̲} is lifted to `G`
(`liftSub`). There no vertex reads `z`, so do(z) leaves every marginal without
`z` unchanged (`doModel_marginal_of_subset`), and the product form of rule 2
reduces to `CondIndep` in the chain model, which fails. Models on different
graphs are compared through their kernel factors (`marginal_eq_of_kfac`), which
avoids any transport between graphs.

`Completeness.rule3_complete_nonanc`: if `z` is not an ancestor of `W` in
G_{X̄} and the condition of `rule3_general` fails, there is a causal model on
`G` and values at which the product form of rule 3 fails. Here Z(W) = {z}, so
the chain model lives on G_{X̄z̄}, where `z` is a root. For a root, setting `z`
equals conditioning on `z`: P(s, z) = P_z(s) · P(z), which is `frontdoor_step1`
with X := {z} (`z` is isolated in that graph with its out-edges removed). Rule 3
then implies `CondIndep` in the chain model, which fails. No positivity is used.

**The rules as equivalences.** `rule1_iff`, `rule2_iff` and `rule3_iff_nonanc`
state each rule as one equivalence: the graphical condition holds if and only if
the rule holds in every causal model on `G`. With the semi-graphoid
decomposition property (`condIndep_single`: X ⊥ Y | Z gives x ⊥ y | Z for
x ∈ X, y ∈ Y, proved by summing out with `marginal_sum_Z`), the same holds for
sets: `dsepSet_iff` for d-separation of sets, and `rule1_iff_set` for rule 1 in
exactly the form `rule1` is stated. The same holds for rule 2 with sets
(`rule2_iff_set`): in the chain model on G_{X̄Z̲} no vertex reads any vertex of
`Z`, so do(Z) leaves every marginal outside `Z` unchanged. For rule 3 with sets
(`rule3_iff_set_nonanc`), when no vertex of `Z` is an ancestor of `W`, all of `Z`
are roots in G_{X̄Z̄}, and `frontdoor_step1` with X := Z gives
P(s, z) = P_z(s) · P(z) for the whole of `Z` at once.

The same argument shows more (`rule3_complete_root`, `rule3_complete_set_root`):
whenever `Y` and `Z` are d-connected given `X ∪ W` in G_{X̄Z̄}, rule 3 fails in
some model, also when vertices of `Z` are ancestors of `W`. The ancestor
assumption above is only needed to make G_{X̄Z̄} the graph of rule 3.

An earlier second model reached most of the rest (`rule3_complete_copy`, tag
`v3.7`; superseded by the chain copy model below, deleted in `v4.156` and kept at
tag `v4.152`): if some `s ∉ X ∪ W` has directed paths to `y` and to `z` avoiding `X ∪ W` in G_{X̄},
`z` reaches a parent of some `w₁ ∈ W` the same way, and `z` does not reach `y`,
then rule 3 fails. In the model `s` is a fair bit, every vertex outside `X ∪ W`
and `w₁` is the OR of its parents outside `X ∪ W`, and the rest of `X ∪ W` is
`false`. Observing `w₁ = 1` forces the bit to 1 and hence `y = 1`; setting
do(z = 1) makes `w₁ = 1` possible with `y = 0`.

The root model and the chain copy model together close rule 3 for single vertices (`rule3_complete`,
`rule3_iff`). In the remaining case `y` and `z` are d-connected in G_{X̄} but
d-separated in G_{X̄z̄}. Take a chain from `y` to `z` with fewest colliders and
the first vertex `w₁ ∈ W` that `z` reaches. If `w₁` were a collider of the
chain, cutting the chain there and ending it at `z` would give a chain in
G_{X̄z̄}, which is impossible. So `w₁` is not a collider, and the chain model
with `w₁` copying the last component (`rule3_complete_chaincopy`) breaks
rule 3: observing `w₁ = 1` with all colliders 0 forces every bit to 1 and
hence `y ≠ 0`, while under do(z = 1) all bits can be 0.

The same model gives rule 3 for sets (`rule3_complete_set`, `rule3_iff_set`).
Take a chain with fewest colliders over all pairs `y ∈ Y`, `z ∈ Z` in
G_{X̄Z(W)̄}, and let `z` be the vertex of `Z` of highest rank reached by its last
source. Then `z` reaches no other vertex of `Z`, and `z` is an ancestor of `W`
(otherwise the chain would survive in G_{X̄Z̄}). do(Z) sets `z` to 1 and the rest
of `Z` to 0 (`rule3_complete_chaincopy_set`, `set_gap_core`).

---

## Conditional independence as a graphoid

`Graphoid.CondIndep P X Y Z` is conditional independence in an arbitrary joint law
`P : PMF (Assignment univ)`, stated multiplicatively as `CausalModel.CondIndep`:
`P(X ∪ Y ∪ Z) · P(Z) = P(X ∪ Z) · P(Y ∪ Z)` at every assignment of `X ∪ Y ∪ Z`. The
causal-model version is the case of the joint law of the model, by definition
(`Graphoid.condIndep_fullJoint`). Design: `docs/design-graphoid.md`.

**Joint laws** (`Graphoid/Axioms`, `Graphoid/Intersection`). With no positivity and no
finiteness of the value types: symmetry (`condIndep_symm`), decomposition
`X ⊥ Y ∪ W | Z → X ⊥ Y | Z` (`condIndep_decomp`, `W` disjoint from the rest), weak union
`X ⊥ Y ∪ W | Z → X ⊥ Y | Z ∪ W` (`condIndep_weakUnion`, `Y` disjoint from the rest) and
contraction `X ⊥ Y | Z → X ⊥ W | Z ∪ Y → X ⊥ Y ∪ W | Z` (`condIndep_contraction`).
Intersection `X ⊥ Y | Z ∪ W → X ⊥ W | Z ∪ Y → X ⊥ Y ∪ W | Z` holds in a law that is
positive on `X ∪ Y ∪ W ∪ Z` (`condIndep_intersection`), and fails for three equal fair bits
(`intersection_fails_without_positivity`, `equalBits_not_positive`). The proofs work at
one full assignment `ω` with the masses of its restrictions (`Graphoid.mass`), so that sets
written in different ways are compared as `Finset`s; summing out a set is `mass_sum`, and
a factor is cancelled only when it is nonzero.

**d-separation** (`Graphoid/DSep`). `SetSound.DSeparatedSet` is a compositional graphoid.
Decomposition and composition are immediate from the pairwise definition. Symmetry, weak
union and contraction, for pairwise disjoint sets, follow from the axioms for joint laws
through soundness and completeness of d-separation (`Completeness.dsepSet_iff`).
Intersection holds with no positivity, for `X` disjoint from `Y ∪ W`, by cutting an open
walk at its first vertex in `Y ∪ W` (`exists_first_open`, `dsep_intersection`).

---

## Identification with latent variables

(Lives in `PearlDoCalculus/Identification/Basic.lean`, `Identification/Bow.lean`,
`Identification/HedgeChain.lean`, `Identification/HedgeTemplate.lean`, `Identification/LatentTree.lean`, `Identification/RootPathModels.lean`, `Identification/RootPath.lean`, `Identification/RootTree.lean`, `Identification/LatentSplit.lean`, `Identification/CFactor.lean`, `Identification/TianIff.lean` and `Identification/CFactorSets.lean`, `Identification/Identify.lean` and `Identification/IdSound.lean`; `Identification.lean` only imports them,
in order.)

`Identification.Identifiable G α O X Y` says that `P(Y | do(X))` is determined by
the distribution on the observed vertices `O`: any two models on `G` whose
distributions on `O` agree and are positive give the same interventional
distribution on `Y` (the definition of Pearl and Shpitser–Pearl, with positivity).

- `backdoor_identifiable`, `frontdoor_identifiable`: if `X`, `Y` and `Z` are
  observed and `Z` satisfies the back-door (front-door) criterion, the effect is
  identifiable, whatever else is latent.
- `observed_identifiable`: with every vertex observed, every effect is
  identifiable (truncated factorization). `kfac_eq_of_joint` recovers each kernel
  as P(v, ancestors) / P(ancestors) from `marginal_ancestral_apply`.
- `Identifiable.mono`: observing more never hurts.
- (`Parents.parents_identifiable`, a treatment `x` with only observed parents, is
  Tian's case where the c-component of `x` is `{x}`, covered by Tian's theorem below;
  the round 5 block of `Identification/Basic` was deleted in `v4.161` and is kept at
  tag `v4.152`.)
- `Bow.bow_not_identifiable`: for `U → X`, `U → Y`, `X → Y` with `U` latent,
  `P(Y | do(X))` is not identifiable from `{X, Y}`. Two models with the same
  positive `P(X, Y)`: in one `Y` copies `U`, in the other `Y` is a noisy copy of
  `X`. Their joints agree after a bijection that only changes `U`; rule 3 (B2)
  and FD1 then show that `P(Y | do(X))` differs (3/4 against 1/4).
- `BowEmbedded.bow_not_identifiable_general`: the same holds inside any graph. If
  `u → x`, `u → y` and `x → y` are edges of `G`, `u ∉ O` and `x, y ∈ O`, then
  `P(y | do(x))` is not identifiable from `O`. Both models use only those
  three edges and make every other vertex independent uniform noise, so the
  joints again agree after a bijection that only changes `u`.
- `HedgeChain.not_identifiable`: hedge chains of any length. For
  `x ↔ w₀ ↔ … ↔ w_n ↔ y` through latent `u₀, …, u_{n+1}`, with `w_i → w_{i+1}`,
  `w_n → y` and `x → y`, `P(y | do(x))` is not identifiable, whether or not the
  `w_i` are observed. (For `n = 0` this is the hedge with two latent variables,
  `Hedge2.hedge2_not_identifiable`, which had its own proof; `Identification/Hedge2`
  was deleted in `v4.159` and is kept at tag `v4.152`.) Model A propagates `u₀`
  along the chain by xor (`w_i = u₀ xor u_{i+1}`, `y = u₀`); the two systems of
  equations are shown equivalent by induction along the chain (`condA_iff`), and the
  products are compared after splitting the vertex set (`prod_split`).
- `HedgeTemplate.not_identifiable`: a reusable template. Any configuration where model A
  makes `x` a noisy copy of a function `fx` of its latent parents, makes each `w_i` and `y` a deterministic
  function of its parents in a subgraph, and whose equations are equivalent to
  `u_j = off_j(w, y)` with `fx = y` on solutions, gives a non-identifiable effect. Only
  the equivalence (`key`) has to be proved for each new hedge shape.
- `PathTree.not_identifiable`: a latent path
  `x ↔ w₀ ↔ … ↔ w_n ↔ y` whose directed edges form any tree towards `y` (each
  `w_j` points to one `w_i` or to `y`; chains and stars are special cases).
  Model A is the parity model of Shpitser and Pearl, computed in `ZMod 2`: `y`
  sums all latent contributions, every inner `u` counts twice, so `y = u₀`
  (`sum_zero` is the double-counting step).
- `LatentTree.not_identifiable`: the latent connections may form any
  tree over `x` and the observed vertices (`x` may have several latent
  neighbours; it is then a noisy copy of their xor), and the directed edges any
  tree towards `y`. The equations are solved bottom-up in the latent tree
  (`forestSolution`, with a height function so that children lie lower; uniqueness by
  induction on height; the root-path models reuse it), and `fx = y` follows from
  double counting over both trees (`dc`).
  The models use only the edges of the chosen trees; all other vertices are
  independent uniform noise in both models. A latent component with cycles is
  therefore covered by choosing a spanning tree, and extra directed edges are
  harmless.
- `Identifiable.mono_Y` and `not_identifiable_of_mem`: identifiability passes to
  subsets of `Y` (marginalisation), so non-identifiability for one `y` gives it
  for every `Y ∋ y` disjoint from `X`. (Its latent-tree instance,
  `latentTree_not_identifiable_set`, is covered by `Hedge.PM.hedge_not_ident_Y`; it was
  deleted in `v4.163` and is kept at tag `v4.152`.)
- (`HedgeTmpl.Tm.not_ident_X` and `latentTree_not_identifiable_XY`, the same for sets
  `X` that contain `x` and otherwise only vertices outside the hedge, are covered by the
  hedge criterion below; the round 12 block of `Identification/LatentTree` was deleted
  in `v4.162` and is kept at tag `v4.152`.)
- (The smallest c-forest with two roots, `TwoRoot.twoRoot_not_identifiable`: with
  `u₁ → x`, `u₁ → w`, `u₂ → w`, `u₂ → y`, `x → y`, `P(y | do(x))` is identifiable but
  `P(y, w | do(x))` is not. It had its own proof and is the case `n = 0`, `r = 1` of
  `RootTree` below; `Identification/TwoRoot` was deleted in `v4.160` and is kept at
  tag `v4.152`.)
- `MultiRoot.not_identifiable`: c-forests with arbitrarily many roots.
  A latent tree binds `x` (through `u₀`) to the nodes `nd₀, …, nd_{n+1}`, the
  nodes form a directed forest (each node points to a parent or is a root), and
  `x → nd₀` with `nd₀` a root. With the roots and `x` observed and the latents
  not, `P(roots | do(x))` is not identifiable. Model B drops `u₀ → x` and makes
  `nd₀` a noisy copy of `x xor` parity; the bijection changes only `u₀` (to
  `u₀ xor Σ roots`), and a residual identity over all nodes shows the joint
  distributions agree. Model C (uniform nodes, `x = chan(Σ roots)`, latents as
  functions of the nodes) makes the roots and `x` ancestral.
  Since v4.14 the theorem is derived from `RootPath` below (the case `r = 0`), and its
  separate proof is gone.
- `RootPath.not_identifiable`: as above, but `x` may point into any
  root `nd_r`. A path of latents from `u₀` to `u_r` is given by the parity
  condition `pth k + #{children of k on the path} = [k = r]` (mod 2); the
  bijection shifts the whole path by `Σ roots`, which changes the parity only at
  `nd_r`, and model B puts its noisy channel there. `MultiRoot.not_identifiable`
  is the case `r = 0`, path `{u₀}`.
- `RootTree.not_identifiable`: the same without the path hypothesis.
  The path is constructed as the chain `r, bp r, bp (bp r), …`; height grows
  strictly along it, so it never repeats a node and ends at `0`, and the parity
  condition becomes a count (one child on the chain for chain nodes other than
  `r`, none otherwise).
- `RootTree.embedded_not_identifiable`: the structure only has to sit *inside*
  `G` (extra edges, latents and nodes are ignored by the kernels), and `Y` may be
  any superset of the roots disjoint from `x` (via `Identifiable.mono_Y`). This
  covers `x` with several latent neighbours: if `x` is interior to the latent
  tree, `F ∖ {x}` is disconnected, so `(F, F ∖ {x})` is not a hedge; the right
  hedge is the branch containing `nd_r`, with `x` as a leaf. Cycles among the
  latents are handled the same way (a spanning tree with `x` as a leaf).
- (Two earlier results moved a non-identifiable effect down directed paths, for roots
  that are only *ancestors* of `Y`: `Channel.channel_step`, one edge `ρ → y` at a time
  with `y` a noisy copy of `ρ`, and `Channel.path_not_identifiable`, `rootTree_tail`,
  whole paths. The hedge criterion below covers this case directly, since its parity
  models carry the tails from the roots to `Y` (`Hedge/Tails`). `Identification/Channel`
  was deleted in `v4.158` and is kept at tag `v4.152`.)
- `CFactor.marginal_factor` (c-component factorization, Tian's Lemma 1): let `U` be
  the latent vertices and `S` a block that no latent edge crosses. Then
  `P(Uᶜ = a) = Q[S](a) · Q[Sᶜ](a)`, where `Q[T](a)` sums, over the latents in `T`,
  the product of the kernels of the vertices in `T`. Latents need not be roots.
  `CFactor.do_marginal_factor`: an intervention on `X ⊆ S` changes only `Q[S]`;
  `Q[Sᶜ]` is the factor of the unintervened model. First step of the positive side.
- `CFactor.Q_identifiable` (Tian's Lemma 2): two models with the same positive
  distribution on the observed vertices have the same `Q[S]` and `Q[Sᶜ]`. Proved by
  induction over ancestral sets: `anc_factor` gives `P(O ∩ A) = Q[A ∩ S] · Q[A ∩ Sᶜ]`,
  and `Q_step` is the explicit recursion `Q[A ∩ S] = Q[A' ∩ S] · P(O ∩ A) / P(O ∩ A')`
  for `A' = A ∖ {v}`, `v` without children in `A` (written without division).
- `CFactor.tian_identifiable` (Tian's identification theorem): if `x` is observed and
  its closed block `S` contains no child of `x`, then `P(Y | do(x))` is identifiable
  for every observed `Y`, with `tian_formula`:
  `P_x(a) = [a_x = x] · (Σ_{x'} Q[S](a[x := x'])) · Q[Sᶜ](a)`.
  Latents need not be roots. The hedges above are the other side of this line.
- `CFactor.ccomp_isLeast`: the c-component of `x` (`ccomp`, every vertex reachable from
  `x` by edges with a latent tail, in either direction) is the least closed block
  containing `x`. Hence Tian's condition is a condition on the c-component
  (`tian_cond_iff`), and `tian_identifiable_ccomp` states the theorem in that form:
  no child of `x` in the c-component of `x` ⇒ `P(Y | do(x))` identifiable.
- `CFactor.tian_iff` (the dividing line for a single `x`): with latents as roots and
  Bool-valued variables, `P(O ∖ {x} | do(x))` is identifiable if and only if no child
  of `x` lies in the c-component of `x`. The hard direction `not_ident_of_child` takes
  a shortest chain of latent steps from `x` to a child of `x` (no repeated vertices,
  `chain_cut`), shows that it alternates observed/latent (`chain_parity`), and builds
  from it either the bow or a `RootTree` structure for `embedded_not_identifiable`.
- `CFactor.tian_identifiable_set_of_closed` (Tian's theorem for a set `X`): if `X ⊆ S` is observed,
  `S` a closed block and no vertex of `X` has a child in `S`, then `P(Y | do(X))` is
  identifiable. Since v4.23 a corollary of `tian_identifiable_sets` below, as is
  `tian_identifiable_set_ccomp` (`S` = the union of the c-components of `X`).
- `CFactor.marginal_prod` (factorization over many blocks, line 4 of the ID algorithm):
  for pairwise disjoint closed blocks covering all vertices, `P(O) = ∏ᵢ Q[Bᵢ]`
  (`Q_split`, `Q_prod`).
- `CFactor.tian_identifiable_sets`: one sum per c-component,
  `P_X(a) = ∏ᵢ [a_{X∩Bᵢ} = x] · Σ_{x'} Q[Bᵢ](a[X ∩ Bᵢ := x'])` (`tian_formula_blocks`).
  The effect of `X` is identifiable if no `x ∈ X` has a child in its *own*
  c-component (children in other components are allowed). For a single `x` this is
  exactly the condition of `tian_iff`.
- `CFactor.Q_causal` (each factor is a causal effect): fixing all observed vertices
  outside a closed block `S` gives `P_{do(X = x)}(O = a) = [a_X = x] · Q[S](a)`. Uses
  `lat_one`: the kernels of any set of latents sum to 1 (from `sum_compl_kfac_eq_one`).
- `CFactor.Q_marg` (Tian's lemma on marginalising factors, the base of the recursive
  part of ID): if `S` is ancestral inside `T` and `T` contains its latent parents,
  summing `Q[T]` over the observed vertices of `T ∖ S` gives `Q[T ∩ S]`. The
  statement follows Tian & Pearl (2002) and Causalean's `q_factor_marginal_fixing`;
  the proof here is independent and elementary (no sub-model, no rule 3).
- `CFactor.Q_ident_within` (Tian's lemma 11, lemma 2 inside a factor): two models
  with equal positive `Q[T]` have equal `Q[T ∩ S]` and `Q[T ∩ Sᶜ]` for every block
  `S` closed inside `T`. Same induction as `Q_identifiable`, with `Q_marg` in place
  of the marginal; uses `Q_split_rel`, `Q_le_one` (`Q[T] ≤ 1`) and `Q_marg_ne_zero`.
- `CFactor.IdentifyDerives` (Tian's IDENTIFY as an inductive predicate): `C` is reachable from
  `T` by marginalising to a part ancestral inside `T` or moving to a block closed
  inside `T`. The shape follows Causalean's `CFactorReachableRec`; the proof is ours.
  `identifyDerives_sound`: equal positive factors on `T` give equal positive factors on `C`;
  `identifyDerives_ident`: if `C` is reachable from `V`, `Q[C]` is determined by `P(O)`.
- `CFactor.id_sound` (soundness of the ID algorithm for sets, lines 4, 6, 7): if every
  c-component of `G_{X̄}` with an observed vertex outside `X` is reachable from `V`,
  `P(Y | do(X))` is identifiable. Via `marginal_prod` on the intervened model,
  `Q_do_gen` and `identifyDerives_ident`; `id_sound_blocks` is the version for arbitrary blocks.
  Line 2 (restricting to the ancestors of `Y`) is not included here.
- `CFactor.id_sound_anc` (lines 2, 4, 6, 7, in Tian & Pearl's form): for `S ⊇ Y`
  ancestral in `G_{X̄}` (e.g. `An(Y)`), if every c-component of `G_{X̄}[S]` with an
  observed vertex outside `X` is reachable from `V`, `P(Y | do(X))` is identifiable.
  New: `Q_prod_rel` (blocks closed only inside `S`) and a recounting lemma
  (`tsum_updX`, `fiber_eq`): equal sums over the fibres `{a[D := x']}` give equal
  marginals on every `Y` outside `D`.
- `Examples/IdRecursion` (test case): in `x ↔ b ↔ y`, `x → y` the hypothesis of
  `tian_identifiable_sets` fails (`idG_not_tian_sets`), but `P(y | do(x))` is
  identifiable by `id_sound_anc_blocks` (`idG_identifiable`); the recursion first sums out
  `b` and then separates `{u₂, y}` from `{u₁, x}` (`identifyDerives_idG`).
- Verma constraints. `CFactor.Q_local`: `Q[T]` depends only on the observed values in
  `T` and at the parents of `T`; `CFactor.verma_sum`: for `S` ancestral inside `T`, the
  sum of `Q[T]` over the observed vertices of `T ∖ S` depends only on `T ∩ S` and its
  parents. `Verma.verma_constraint` (the classical example `a → b → c → d`, `b ↔ d`):
  for every model with positive `P` and any value types,
  `Σ_b P(a,b,c,d) P(a,b) / (P(a,b,c) P(a))` does not depend on `a`
  (`verma_identify`, `vermaF_eq_Q`). That no conditional independence implies this is
  Verma & Pearl's observation; phase 2 proves it (`VermaConverse`): `Implied X Y Z`, the
  m-separations of disjoint observed sets in the Verma ADMG, are exactly the independences
  of all models on `vG` (`ADMG.msepSet_proj_iff`), and between two observed vertices the only
  one is `a ⊥ c | b` (`implied_pair_iff`). The model `M'` on `vG` plus `a → d` (fair coins,
  and `d = a` with probability `3/4`) keeps it (`implied_dsep`), is positive, and has the
  Verma sum `q(d | a)`, `3/4` or `1/4` depending on `a` (`vermaSum_M'`, through
  `vermaL_eq_Q` and `Q_M'`). So its law is the observed law of no model on the Verma graph,
  whatever the type `β` of the latent (`verma_converse`, with value types `vα β`, the
  observed law transported to Boolean assignments by `castE`; `verma_converse_bool` is
  the Boolean case).
- `IdAlgo` (ID as a computable check): Tian's IDENTIFY as a function to `Bool`
  (`identifyN`, `identifyTop`), with ancestors and c-closure inside `T` computed by
  iteration (`ancIn`, `ccIn`, fixed point by `iter_fix`). Soundness:
  `identifyTop G U D = true → IdentifyDerives G U V D` (`identifyTop_sound`). Checked by
  `decide`: true on `IdAlgo.idG` (`identifyDerives_idG_of_identifyTop` recomputes `Examples.IdRecursion.identifyDerives_idG`), false on
  the bow.
  The whole check for `P(Y | do(X))`: `idCheck` (ancestors of `Y` in `G_{X̄}`, then
  IDENTIFY on each block), `idCheck_sound : idCheck G U X Y = true → Identifiable`,
  bridged to `ccomp` by `ccIn_eq`. `idG_identifiable_of_idCheck` re-proves `Examples.IdRecursion.idG_identifiable` by
  `decide` alone; on the bow `idCheck` is false.
- `Idc` (conditional effects, Shpitser & Pearl's IDC): `IdentifiableCond G α O X Y Z W`
  says `P(Y | do(X), Z, W)` is determined by `P(O)`, in cross-multiplied form
  (`P₁(y,z,w) P₂(z,w) = P₂(y,z,w) P₁(z,w)`). `idc_sound`: if rule 2 moves `Z` into the
  intervention (`Y ⊥ Z | X, W` in `G_{X̄ Z̲}`) and `P(Y, X, W | do(X ∪ Z))` is
  identifiable (e.g. by `idCheck`), then `P(Y | do(X), Z, W)` is identifiable. Built on
  `doModel_doModel_marginal` (two interventions in a row are one) and
  `DoCalc.doModel_marginal_ne_zero` (positive `P` gives positive interventional marginals,
  in `DoCalc/Positivity`).
- `Hedge` (towards completeness of ID): when IDENTIFY says no, it is stuck at a set `T`
  with `D ⊊ T` and all of `T` ancestral to `D` inside `T` (`Stuck`, `identifyN_false`;
  the fuel in `identifyTop` suffices). When the whole `idCheck` says no, this happens for
  one of the blocks (`idCheck_false`), and then `T` meets `X` (`stuck_meets_X`,
  `idCheck_false_meets`). These steps, up to `idCheck_false_hedge` below, are in
  `Hedge/FromID`.
  `IsHedge` is Shpitser–Pearl's hedge in set form (`F ⊊ F'`, both c-connected inside
  themselves, both rooted in the roots of `F`, `F` outside `X`, `F'` meeting `X`, the
  roots ancestral to `Y` in `G_{X̄}`); it is defined in `Hedge/Defs`, together with
  `rootsIn` and `CConn`. `idCheck_false_hedge`: if `idCheck` says no, there
  is a hedge (`bow_hedge` for the bow). The converse direction, that every hedge makes the
  effect non-identifiable (`PM.hedge_not_ident_Y`), is proved in the files below; together
  they give the completeness of the ID algorithm (`idCheck_iff`).
  The forest into the roots of a hedge and its spanning tree (`nxt`, `hedge_spanning`,
  `ParTree`, `inc`) are in `Hedge/Tree`. (The reduction to the subgraph with only those
  edges, `Hedge/Reduce`, was not needed in the end; it was deleted in `v4.157` and is kept
  at tag `v4.152`.)
  The parity models on a hedge (`PM.Data`, `PM.M`, `PM.Good`) are in
  `Hedge/ParityModels`; that they have the same observed distribution (`PM.marg_eq`) is
  in `Hedge/ObsEq`, and that it is positive (`PM.pos_M1`) is in `Hedge/Positivity`.
  The effect of `do(x)` in `M1` (`PM.parR_half`) is in `Hedge/DoGapM1`, and in `M2`
  (`PM.parR_three`) in `Hedge/DoGapM2`. Together they give H3, that every hedge blocks
  identification at its observed roots (`PM.hedge_not_ident`), in `Hedge/Roots`.
  The tails from the roots to `Y` (`tp`, `tI`) used in H4 are in `Hedge/Tails`, and the
  product models (`PM.MP`, `PM.marg2_eq`, `PM.Yb_half`) in `Hedge/Product`; the bias of
  `Yb` in `MP true` (`PM.Yb_biased`) is in `Hedge/ProductBias`. The end of H4
  (`PM.hedge_not_ident_Y`) and the completeness theorem `idCheck_iff` are in
  `Hedge/Complete`; `Hedge` itself only imports the `Hedge/*` files.
  The facts about `ZMod 2` that all parity models share (the Bool coding `ZMod2.ofBool`,
  `ZMod2.toBool`, solving and cancelling in `ZMod 2`, distributions on `ZMod 2`, and the
  involution lemmas `ZMod2.map_ratio_of_invol`, `ZMod2.map_fair_of_invol`) are in
  `Util/ZMod2`. Small facts about `PMF` used in several places (point masses, images
  under `some` and of a uniform distribution, maps that agree on the support) are in
  `Util/PMF`. The cross-multiplication in `ℝ≥0∞` that closes rule 3 and IDC
  (`ENNReal.cross_cancel`) and the sum over an assignment split into two parts
  (`ENNReal.tsum_eq_tsum_tsum_of_iff`, with variants for a fixed part and for summing
  fibre by fibre) are in `Util/ENNReal`. Small facts about
  `Finset` (iterates of a set operator that stay inside a set, erasing a vertex outside
  the other side of an intersection) are in `Util/Finset`. Joining two
  assignments (`Assignment.join`), extending an assignment from a subset
  (`Assignment.restrict_surjective`) and restricting between equal sets are in
  `Util/Assignment`; the facts about marginals on a subset (equal marginals and
  positivity pass to subsets, an injective restriction keeps the mass) are in
  `Util/Marginal`. The kernel factor `kfac` unfolds to the kernel by `kfac_of_mem` (and
  `kfac_univ` on a full assignment), next to `kfac` in
  `Soundness/AncestralReduction`; a model lifted from a subgraph has the same
  kernel factors, with and without an intervention (`Completeness.kfac_liftSub`,
  `Completeness.kfac_doModel_liftSub`, next to `liftSub` in `Completeness/SingleRules`).
  The full assignments that the c-factors read, put together from the observed values
  and the latent values of one or two blocks (`CFactor.fill`, `CFactor.joinBlocks`),
  the overwriting of observed values
  (`CFactor.updX`), and how a sum over them splits into sums over the parts
  (`CFactor.tsum_eq_tsum_joinBlocks`) are in `Identification/LatentSplit`.
  The two facts
  about parents used everywhere, `DAG.mem_parents` (`u ∈ G.parents v ↔ G.edge u v`) and
  `DAG.parents_subset_of_closed` (a set closed under incoming edges contains the parents
  of its vertices), are in `DAG`.

The completeness of the ID algorithm, for sets `X` and `Y`, is proved
(`Hedge.idCheck_iff`, v4.80), and so is the completeness of the do-calculus for
identification (next section). The positive side of ID (rounds 30–35) is stated with the recursion as
a predicate (`IdentifyDerives`) with a computable check (`IdAlgo.identifyTop`, v4.32); the
formula it identifies is computed separately, `Formula.idFormula` (v4.275). CausalSmith/
Causalean (see Related work) has soundness of the full recursive ID algorithm in a
measure-theoretic setting; what it does not have is the hedge side.

---

## Completeness of the do-calculus for identification

(Lives in `PearlDoCalculus/DoCalc/*`; the plan is `docs/design-docalc-completeness.md`.)

Expressions `DoCalc.Expr` are built from terms `P(Y | Z, do(X))` (`prob Y Z X`), `one`,
products, quotients and sums over the values of a set of variables, and are evaluated in
a causal model (`DoCalc.eval`). A derivation `DoCalc.Derives G U e₁ e₂` rewrites `e₁` into
`e₂` by a fixed list of steps: the equality and congruence steps, rules 1–3 under their
graphical conditions in `G` (latents included), and a fixed list of probability steps
that use no graph (marginalization, the chain rule, the laws of `mul`, `one` and the
empty sum, two cancellations by a positive divisor, and pulling out, splitting and
swapping sums). There is no step "any identity valid in every distribution".

Every step is sound in every model with a positive observed distribution
(`DoCalc.derives_sound`), so a derivation of `P(Y | do(X))` into an expression without
`do` over the observed variables gives identifiability (`DoCalc.identifiable_of_derives`).
The converse is `DoCalc.docalc_complete` (Huang and Valtorta 2006; Shpitser and Pearl 2006),
with the hypotheses of `idCheck_iff`. The proof follows a successful run of the ID check:
the effect is `Σ_{D ∖ Y} Q[D]`, where `D` is the set of observed ancestors of `Y` in
`G_{X̄}` outside `X` (rule 3 and marginalization); `Q[D]` factors into the c-factors of the c-components of `D`; and each
`anc` and `block` step of IDENTIFY is a derivation (rule 3 and marginalization for `anc`,
Tian's recursion on a vertex of maximal rank with the chain rule and rules 2 and 3 for
`block`). With `idCheck_iff` this gives the triangle:

```lean
theorem docalc_triangle (G : DAG V) (U X Y : Finset V) (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u)
    (hXO : X ⊆ Uᶜ) (hY : Y ⊆ Uᶜ) (hXY : ∀ y ∈ Y, y ∉ X) :
    List.TFAE [idCheck G U X Y = true,
      ∀ (α : V → Type) [∀ v, Nonempty (α v)], Identifiable G α Uᶜ X Y,
      ∃ e : Expr V, e.DoFree ∧ e.vars ⊆ Uᶜ ∧ Derives G U (Expr.query Y X) e]
```

The result states that a derivation exists (a `Prop`); it does not compute one. The
expression is computed by `Formula.idFormula` (next section). It covers
`P(Y | do(X))`, not conditional effects. The audit is `verification/AuditDoCalc.lean`,
with the fresh-clone output in `verification/audit_docalc_output.txt`.

---

## Conditional effects: the IDC check

(Lives in `PearlDoCalculus/Idc/*`; the plan is `docs/design-idc.md`, the audit
`verification/AuditIdc.lean`.)

The IDC check for `P(Y | do(X), W)` moves every conditioning variable that rule 2 allows
into the intervention and then runs the ID check (`Idc.idcCheck`). It is sound
(`Idc.idcCheck_sound`), and when it says yes the conditional effect is derivable in the
do-calculus (`Idc.idcCheck_derives`). It is complete: the IDC check says yes exactly when
the conditional effect is identifiable for every family of value types, exactly when it
derives an observed expression without `do` (`Idc.idcCheck_iff`, `Idc.idc_triangle`,
`Idc/Complete`). The history of the proof is in `HANDOFF.md`.

---

## Latents with parents: ADMGs

(Lives in `PearlDoCalculus/ADMG/*`; the plan is `docs/design-admg.md`.)

The completeness theorems above assume that the latent vertices are roots. This phase
removes the assumption for the ID check through the *exogenous form* `ADMG.exo G U`: the
same vertices, with an edge `a → c` whenever `c` is observed and `a` reaches `c` by a path
whose interior is latent; its latents are roots (`ADMG.exo_root`).

- **ADMGs and the latent projection** (`ADMG/Defs`, `ADMG/Projection`). `ADMG.proj G U`
  is the projection on the observed vertices, and `exo G U` has the same projection
  (A1, `ADMG.proj_exo`).
- **The embedding** (`ADMG/Embed`, A4 `ADMG.exo_embed`). Every model on `exo G U` is
  simulated by a model on `G` whose latents carry copies of what reaches them through
  latents (value types `ADMG.embedTypes`), with the same marginals on observed sets, with
  and without interventions on observed sets. So identifiability on `G` implies
  identifiability on `exo G U` (`ADMG.identifiable_exo_of_embed`).
- **m-separation** (`ADMG/MSep`). Defined by walks (`ADMG.MSep`) and decided by a ball
  (`ADMG.msep_iff_ball`); in a DAG it is d-separation (`ADMG.dsep_iff_msep_ofDAG`). For
  observed vertices and conditioning sets, d-separation in `G` is m-separation in the
  projection, and hence d-separation in `exo G U` (A3, `ADMG.dsep_iff_msep_proj`,
  `ADMG.dsep_obs_exo`); m-separation is d-separation in the canonical DAG (A2,
  `ADMG.msep_iff_dsep`), which decides it.
- **Completeness of m-separation** (`ADMG/MSepComplete`, phase 2). For pairwise disjoint
  sets of observed variables, m-separation in the latent projection holds exactly when
  `X ⊥ Y | Z` holds in every causal model on `G` with bit vectors as values
  (`ADMG.msepSet_proj_iff`); the soundness half holds for all value types
  (`ADMG.condIndep_of_msepSet_proj`). For an ADMG on its own the models are those of its
  canonical DAG (`ADMG.msepSet_iff`). The proofs go through A3 or A2 to d-separation and
  then `Completeness.dsepSet_iff`. `Examples/ADMG` turns the S-3 separations into
  independences and dependences of models (`colLat_condIndep`, `chainLat_dependent`,
  `bowA_dependent`, `arcA_condIndep`).
- **The ID check** (`ADMG/Complete`). It gives the same answer on `G` and on `exo G U`
  (A5, `ADMG.idCheck_exo`), checked first in Python on every graph with at most 5 vertices
  (`verification/exo_checks.py`). The proof characterizes `IdAlgo.identifyTop` without
  fuel (`ADMG.identifyTop_iff`) and compares the good sets of the two graphs. With A4 this
  gives the completeness of the ID check for latents with parents (A6,
  `ADMG.idCheck_iff_general`, for a vertex type in `Type`).
- **The IDC check** (`ADMG/Complete`). It moves the same vertices on `G` and on
  `exo G U` (`ADMG.movedSet_exo`, by A3) and gives the same answer (`ADMG.idcCheck_exo`);
  with `Idc.idcCheck_iff` on `exo G U` and A4 for conditional effects
  (`ADMG.identifiableCond_exo_of_embed`) this gives the completeness of IDC for latents
  with parents (A7, `ADMG.idcCheck_iff_general`).
- **Identification depends only on the diagram** (`ADMG/Diagram`, phase V, v4.396, after
  the V4 review). `Identification.Identifiable` compares models on one latent DAG, while
  SP08 Def. 2 compares all models that induce the causal diagram. On two latent DAGs with
  the same latents whose projections have the same edges and arcs, the ID check gives the
  same answer (`ADMG.idCheck_eq_of_proj`: both are the fixing check of the projection,
  which does not read the rank, `ADMG.idCheckF_congr`). When each latent has edges in at
  most one of the two graphs and the check says yes, any two models on them with the same
  positive observed law give the same effect (`ADMG.effect_eq_of_proj`). The proof merges
  the two graphs into one with the edges of both and the same projection
  (`ADMG.mergeDAG`, `ADMG.latReach_merge`), on which both models live with their laws
  unchanged (`ADMG.liftModel`), and applies `IdAlgo.idCheck_sound` there.
  `Examples/Diagram` has two latent DAGs with the front-door diagram that satisfy the
  hypotheses (`Examples.DiagramExamples.fd_effect_eq`). `ADMG/DiagramUnion` (v4.403)
  proves the same for latent DAGs with separate latent types, `O ⊕ L₁` and `O ⊕ L₂`
  over the same observed variables, with no condition on the latents
  (`ADMG.effect_eq_of_proj_sum`): both are carried to `O ⊕ (L₁ ⊕ L₂)`, where the
  first theorem applies (`Examples.DiagramExamples.fdu_effect_eq` is an instance).
  `docs/definitions.md`, section 8, discusses the reading.
- **Overlapping queries** (`ADMG/Overlap`, phase 2). Under `do(X = x)` the marginal on `Y`
  is the one on `Y \ X` (`ADMG.marginal_doModel_sdiff`), so identifiability and the ID
  check do not see `X ∩ Y` (`ADMG.identifiable_sdiff_iff`, `ADMG.idCheck_sdiff`), and the
  ID check is complete for overlapping `X` and `Y` (`ADMG.idCheck_iff_overlap`). A
  conditional effect depends on `Y` and `W` only through `Y ∪ Z ∪ (X ∪ W)` and
  `Z ∪ (X ∪ W)` (`ADMG.identifiableCond_congr`), so it is the effect of the normalized
  query `Y \ (X ∪ W)`, `W \ X`, for which the IDC check is complete
  (`ADMG.idcCheckN_iff`). The IDC check on the query as given ignores `X ∩ W`
  (`ADMG.idcCheck_sdiff_X`) but not `Y ∩ X` or `Y ∩ W`: on `u → x`, `u → w`, `x → w`,
  `x → y` it says no to `P(x, y | do x, w)`, which is identifiable
  (`Examples.Overlap.idcCheck_overlap_incomplete`). Checked first in Python
  (`verification/overlap_checks.py`).

---

## Nested Markov models: fixing (phase 3)

(Lives in `PearlDoCalculus/Nested/*`; the plan is `docs/design-phase3.md`, after Richardson,
Evans, Robins and Shpitser, *Nested Markov properties for acyclic directed mixed graphs*.)

- **Fixing on graphs** (`Nested/Fixing`, `Nested/Reach`). A vertex `r` is fixable after
  `W` when no other descendant of `r` lies in its district (`ADMG.Fixable`); fixing cuts
  the edges into `r` and its arcs (`ADMG.fixG`). A set is reachable when a valid sequence
  fixes exactly its complement. Fixability only grows as more is fixed
  (`ADMG.fixable_mono`), so greedy rounds decide reachability (`ADMG.reachCheck_iff`),
  and the districts of a reachable set are intrinsic (`ADMG.intrinsic_of_district`).
- **Fixing on kernels** (`Nested/Kernel`). `fixK` is the Markov-blanket form of the
  source, `q · q(x_mb) / q(x_r, x_mb)`, and `fixSeqK` fixes along a sequence. `KIndep`
  is the source's kernel independence, case (a) or case (b), literally.
- **Laws of latent DAGs** (`Nested/Tian`, `Nested/TianSeq`). For parentless latents and a
  positive observed law, fixing `r` turns Tian's c-factor `Q[latClose Wᶜ]` into
  `Q[latClose (W ∪ {r})ᶜ]` (`Nested.fixK_Q`). So every valid sequence computes the c-factor
  of the vertices it leaves (`Nested.fixSeqK_eq_Q`), which is the effect of holding the
  fixed vertices (`Nested.fixSeqK_eq_do`). The kernel does not depend on the order
  (`Nested.fixSeqK_invariant_lat`), and it factors over the districts
  (`Nested.fixSet_factor_lat`, `Nested.nestedFactorizes_lat`). **Order invariance is
  proved only for these laws.** For a law that is not Markov for the Verma ADMG, the
  valid sequences `⟨a, c⟩` and `⟨c, a⟩` give different kernels
  (`Nested.Verma.fix_order_matters`).
- **The ID check, read through fixing** (`Nested/IdCheck`). For parentless latents,
  `IdAlgo.idCheck` equals the check that every district of `Y*` is reachable in the
  projection (`Nested.idCheck_eq_idCheckF`), so with `Hedge.idCheck_iff` an effect is
  identifiable for all value types exactly when every district of `Y*` is reachable
  (`Nested.idCheckF_iff`). The proof goes through phase 1's `ADMG.identifyTop_iff`:
  IDENTIFY says yes exactly when its set is its only good set, and a set joined by arcs
  inside itself is reachable exactly when it is its only good set on the fixing side
  (`ADMG.reachable_iff_goodF`).
- **The global nested Markov property** (`Nested/Markov`, `Nested/MarkovLat`). A law is
  globally nested Markov (`ADMG.NestedMarkov`) when, for every valid sequence, the kernel
  obeys every m-separation of the fixed graph with the fixed vertices joined by arcs
  (`ADMG.augW`, `ADMG.KGlobalMarkov`). Laws of latent DAGs are
  (`Nested.nestedMarkov_lat`, the source's `thm:dags_in_nested`). In `G^{|W}` the fixed
  vertices form a hub, so an m-separation of `X` and `Y` separates one of them from the
  fixed vertices outside `Z` too (`ADMG.augW_split`, by the ball); with the fixed
  vertices made random, one d-separation in `G_{W̄}` then gives the kernel independence.
- **The Verma constraint** (`Nested/Verma`). Fixing `⟨a, c, b⟩` computes the Verma
  functional (`Nested.Verma.fix_acb_vermaL`), and `d ⊥ {a, b} | c` in that kernel is the
  Verma constraint, for every positive law (`Nested.Verma.verma_nested_iff`). Every nested
  Markov law satisfies it (`Nested.Verma.verma_of_nestedMarkov`), and phase 2's model `M'`
  has every ordinary independence of the Verma ADMG but is not nested Markov
  (`Nested.Verma.nested_converse`). The graph checks were run first in Python
  (`verification/nested_checks.py`).
- **Left for phase 3b.** Invariance for every nested Markov law (`thm:invariant` in
  full), the equivalence of the global property with the nested factorization
  (`ADMG.NestedFactorizes`, not frozen until then), the ordered local property, and
  latents with parents (through A4, and A8 for every model on `G`). Phase 3b (next
  section) proved all but the ordered local property.

## Nested Markov models: invariance and factorization (phase 3b)

(Lives in `PearlDoCalculus/Nested/*` and `ADMG/Represent`; the plan is
`docs/design-phase3b.md`, whose checks C1 to C8 were run first in Python,
`verification/nested3b_checks.py`.)

- **With nothing fixed** (`Nested/CondIndep`). A kernel independence after the empty
  sequence is an ordinary conditional independence of the law (`ADMG.kIndep_empty_iff`,
  `Nested.kIndep_obsK_iff`), so a nested Markov law has every independence that
  m-separation in the projection gives (`Nested.condIndep_of_nestedMarkov`).
- **District factors** (`Nested/KernelCalc`, `Nested/LocalSep`, `Nested/DistFactor`). A
  positive kernel that sums to one (`ADMG.PosKern`) is the product of its chain-rule
  factors `q(x_v | x_pre(v))` along any list of the random vertices. In a topological list
  a vertex is separated from the earlier vertices outside its Markov blanket in the
  ancestral graph (`ADMG.local_msep`), so in a globally Markov kernel its factor reads
  only its blanket. Grouping the factors by districts (`ADMG.distK`, `ADMG.prod_distK`)
  gives factors that do not depend on the topological list (`ADMG.distK_order`): two
  adjacent vertices in different districts can be swapped (`ADMG.swap_msep`). Hence a
  nested Markov law nested-factorizes, with factors that are kernels
  (`ADMG.nestedFactorizes_of_nestedMarkov`, `ADMG.nestedFactorizesK_of_nestedMarkov`).
- **Fixing in either order** (`Nested/Permute`). The divisor of a fixable vertex is its
  chain-rule factor along a list that puts its blanket first (`ADMG.chainK_friendly`), and
  also its district factor over the sum of that factor (`ADMG.divisor_eq_distK`). Fixing
  one vertex keeps the other chain-rule factors (`ADMG.chainK_fixK`), so two fixable
  vertices can be fixed in either order (`ADMG.fixK_comm`). The crossed graph
  (`Examples.Nested3b.cross_no_common_order`) shows why the district factors are needed:
  no single list serves both divisors.
- **The general invariance theorem** (`Nested/Invariance`). For every positive law that
  is globally nested Markov, two valid sequences that fix the same set give the same
  kernel (`ADMG.fixSeqK_invariant`, the source's `thm:invariant`), so `ADMG.fixSet` is
  the kernel of every valid sequence for the set (`ADMG.fixSet_eq`), and the kernel of a
  reachable set is the product of the kernels of its districts (`ADMG.fixSet_factor`,
  `thm:global-reachable-factorization`). The source's `two_fix` example holds for every
  nested Markov law (`Examples.Nested3b.twoFix_invariant_nested`). Phase 3 had both for
  laws of latent DAGs only.
- **Factorization implies the Markov property** (`Nested/Separator`). Given an
  m-separation of `X` and `Y` by `Z` in `G^{|W}`, the margin on the ancestors is the
  kernel of a valid sequence, since fixing a childless vertex of a factorized kernel sums
  it out (`ADMG.fixK_childless`, `ADMG.margin_seq`). The closure of `X` under the districts
  and parents of the induced graph, through vertices outside `Z`, misses `Y`
  (`ADMG.famClosure_disjoint`, by the ball of m-separation), so the margin splits into a
  factor on that closure and `Z` and a factor off it, which is the independence
  (`ADMG.funOf_of_split`). So a positive law is globally nested Markov iff it
  nested-factorizes (`ADMG.nestedMarkov_iff_nestedFactorizes`,
  `prop:nested_global_factorization`), and the definition with kernel factors is the same
  (`ADMG.nestedFactorizes_iff_K`).
- **A8, latents with parents** (`ADMG/Represent`). Every model on `G` is represented on
  `exo G U`, whose latents are roots: a latent's value becomes a response function from
  its parents' values, drawn independently for each parent configuration
  (`ADMG.respLaw`). Evaluating the response functions maps the joint of the
  representation to the joint of the model, with and without interventions on observed
  sets (`ADMG.fullJoint_represent`, `ADMG.fullJoint_do_represent`), so the observed laws
  agree (`ADMG.exo_represent`). This needs finite value types, which every `CausalModel`
  has; for countably infinite types A8 is false (negative results, below).
- **The law statements for every latent DAG** (`Nested/General`). Relabelling the values
  of a kernel coordinatewise commutes with fixing (`ADMG.fixSeqK_relab`) and keeps the
  nested Markov property (`ADMG.nestedMarkov_of_relab`). With A8 and A1, phase 3's
  statements hold without parentless latents: the observed law is nested Markov
  (`Nested.nestedMarkov_general`), the kernel of a valid sequence is an interventional law
  (`Nested.fixSeqK_eq_do_general`), and, by A5, the ID check is the fixing check
  (`Nested.idCheck_eq_idCheckF_general`). The latent chain, whose latent `u₂` has a latent
  parent, is an instance (`Examples.Nested3b.chainLat_nestedMarkov`).
- **Not in Lean.** The PR box of check C8, a positive law on the Verma ADMG that is
  nested Markov (checked in Python) but violates the inequality of the source's
  `ex:chsh`, so that it is the law of no latent-DAG model (deferred with the Bell
  inequality, the owner's decision 4); the ordered local nested Markov property; and
  Tian's c-factors for latents with parents (`Nested.fixSeqK_eq_Q` keeps its
  hypothesis).

## Counterfactuals (phase 4)

(Lives in `PearlDoCalculus/Ctf/*`; the plan, the checks D1 to D9 and the progress of each
unit are in `docs/design-phase4.md`. The checks were run first in Python:
`verification/phase4_*.py`.)

- **The models** (`Ctf/Model`). A structural causal model in response-function form
  (`Ctf.SCM`) gives each vertex of a `DAG V`, latents included, an independent law on its
  response functions, the maps from its parents' values to its own. A unit is one
  response function per vertex. The potential response `Ctf.eval r x v` is defined by
  recursion on the rank, and `Ctf.prob M γ` is the weight of the units on which every
  event of `γ` holds, possibly in several worlds.
  - Every `CausalModel` is the kernel of such a model (`Ctf.toCM_ofCM`).
  - Events in one world are the interventional laws of phases 0 to 3 (`Ctf.prob_world`).
  - Kernels do not determine counterfactuals: two models with the same kernels differ on
    the probability of necessity and sufficiency (`Examples.Ctf.kernels_not_determine`).
- **The Galles-Pearl axioms** (`Ctf/Axioms`), unit by unit: `Ctf.effectiveness`,
  `Ctf.composition`, `Ctf.consistency`, `Ctf.exclusion` and `Ctf.reversibility`.
- **Symbolic queries** (`Ctf/Query`). A query's values and subscript values are labels,
  read through an injective interpretation into the value types. A query is identifiable
  (`Ctf.CtfIdentifiable`) when any two models that agree on P\*, every interventional law
  of the observed vertices (`Ctf.AgreeStar`), with a positive observed law, give it the
  same probability.
- **The counterfactual check** (`Ctf/Check`, `Ctf/Complete`). It is CLB21's criterion on
  the ancestral sets of the query (`Ctf.ctfCheck`). Its components are those of the
  latent graph, read through the key equality of counterfactual variables (`Ctf.keyEqN`).
  - **Sound:** when the check passes, the probability is a sum of products of P\* factors
    (`Ctf.prob_eq_ctfVal`, `Ctf.ctfCheck_sound`).
  - **Complete:** when it fails, a pair of positive models built on a chain of latents
    differs (`Ctf.ctfCheck_complete`).
  - So the check decides identifiability from P\* for every finite set of values, on DAGs
    whose latents are roots (`Ctf.ctfCheck_iff`). Through A8 and A4 it does so on every
    latent DAG, run on the exogenous form (`Ctf.ctfCheck_iff_exo`).
- **The counterfactual graph and ID\*** (`Ctf/Graph`, `Ctf/IdStar`).
  - Make-cg (`Ctf.makeCg`) merges copies of a vertex that must agree wherever the query
    holds (`Ctf.makeCg_merge`). When it reports an inconsistency, the probability is 0
    (`Ctf.prob_eq_zero_of_inconsistent`).
  - ID\*, as formalized (`Ctf.idStar`), returns the check's value
    (`Ctf.idStar_eq`). So it is sound and complete (`Ctf.idStar_iff`,
    `Ctf.idStar_iff_exo`).
  - SP08's criterion of non-identifiability, a conflict in a counterfactual component,
    holds exactly when the query is not identifiable (`Ctf.not_identifiable_iff_cgWitness`).
- **The twin model and IDC\*** (`Ctf/Twin`, `Ctf/Idc`).
  - The twin model is a causal model on the counterfactual copies and the response
    functions, with the joint law of the copies (`Ctf.marginal_twin`). In it, rule 2 of
    the do-calculus reads as a statement about copies (`Ctf.twin_rule2`).
  - IDC\* for `P(γ | δ)`, as formalized (`Ctf.idcStar`), moves events of `δ` into the
    subscripts by that rule, then asks the check for `γ ∧ δ` and for `δ`.
  - It is sound (`Ctf.idcStar_sound`): when it succeeds, any two models that agree on
    P\*, with a positive observed law, give the same conditional probability wherever
    `δ` is possible (`Ctf.CtfIdentifiableCond`).
  - Its examples are checked by `#eval` only: `decide` and `rfl` do not reduce the
    computed d-separation (`Computable.dsepSetB`) on the twin graph, so no theorem states
    the result of a run of `idcStar`.
- **Nested counterfactuals** (`Ctf/Nested`).
  - Natural interventions are trees (`Ctf.NInterv`), evaluated by structural recursion.
  - CLB21's unnesting theorem holds as an equation (`Ctf.cut`), with its easy direction
    for identifiability (`Ctf.cut_agree`).
  - The mediation formula `P(Y_{x', Z_x} = y) = Σ_z P(Y_{x' z} = y) · P(Z_x = z)` holds
    on `X → Z → Y`, `X → Y` (`Ctf.mediation`).
- **The exclusion restriction** (`Ctf/Exclusion`; unit X1, `docs/design-exclusion.md`). For
  `Z ∉ A`, the restriction `Y(z, a) = Y(z', a)` holds in every unit of every model on `G`
  exactly when every directed path from `Z` to `Y` passes through `A`. The probability-one
  version and `P(y | do(z, a)) = P(y | do(a))`, in all models or in all with a positive
  observed law, are equivalent to it (`Ctf.exclusion_tfae`). The value sets may be any with
  at least two values at each vertex.
- **Not in Lean.**
  - The completeness of IDC\* (planned as unit M12, moved to phase 4b). What phase 4b proved,
    and what is still open, is in the next section.
  - CUT's "iff".
  - GP98's completeness of the axioms.

  The formalized ID\* and IDC\* differ from the printed algorithms in places. The
  differences, their Lean witnesses (`Examples/CtfIdStar`, `Examples/IdcStarG4`) and
  check D9's results are documented in `docs/design-phase4.md`. They are not claimed as
  findings here, pending an adversarial review.

  The statements of phase 4 are frozen at v4.363 (`verification/StatementsPhase4.lean`,
  checked by `scripts/check_phases.sh`).

## Counterfactual queries: ID\* and IDC\*

(The terms are those of [terminology.md](terminology.md), after SP08, Shpitser and Pearl 2008. This
is a summary; [reviewers-guide.md](reviewers-guide.md) has the exact statements, scopes and
derivations, and its numbers, such as P12, are given in brackets. Lean names are in
`PearlDoCalculus.Ctf` unless they start with `Examples`. Every theorem named here is frozen:
`scripts/check_phases.sh` compares its printed statement and axioms.)

**The question.** For conjunctions of counterfactual events γ and δ: are `P(γ)` and `P(γ | δ)`
identifiable from `P*`, the set of all experiments? Two versions of IDC\* are studied. *Without
merging* (`idcStarA`), line 4 works on the parallel worlds graph with unmerged nodes. *With merging*
(`idcStarM`), the events are first rewritten by the node equalities that make-cg finds, and the part
of δ that is independent of the rest of the query is dropped. Neither is SP08's Fig. 12 as printed.

**Proved in Lean**, for latent variables that have no parents; the forms named `_exo` drop that
assumption.
- ID\*, with three repairs of the printed text, is sound and complete for `P(γ)`: `idStar_iff`,
  `idStar_iff_exo` (P6).
- Both versions of IDC\* are sound: if they succeed, `P(γ | δ)` is identifiable.
  `idcStarA_sound`, `idcStarM_sound` (P9, P12).
- If they fail, `P(γ | δ)` is not identifiable, provided that at line 5 ID\* fails on only one of
  `γ′ ∧ δ′` and `δ′`, and, with merging, that `γ′ ∧ δ′` is not inconsistent there. `idcStarA_exact`,
  `idcStarM_exact` (P10, P13).
- Where ID\* fails on both, `lemmaJ` (P17) shows non-identifiability in a part of the cases. No
  theorem covers the rest.
- The two rewriting steps behind merging: `idcAll_of_rewrite_check` (on γ, P15) and
  `idcAll_of_split_check` (on δ, P16), from the equality of merged nodes, `Merged.eval_eq` (P14).

**Proved false: conjecture R**, that IDC\* *without* merging is complete where ID\* fails on both.
Lean proves for each query below that the procedure fails, that ID\* fails on both, and that the
query is identifiable.

| query | diagram | identifiable |
|---|---|---|
| B11 | `V0 → V1 → V2 → V3`, also with `V0 ↔ V3` | `Examples.RCounter.identifiable_chain`, `identifiable_chain03` |
| s1, s2 | four observed variables | `Examples.MergeRewrite.identifiable_s1`, `identifiable_s2` |
| B15, two versions | four observed variables, two bidirected arcs | `Examples.DeltaSplit.identifiable_01`, `identifiable_10` |

**Checked by computation**; these are not theorems.
- **C3**: Lean's evaluation of IDC\* without merging and a Python version of it agree on all 38 817
  queries of one corpus.
- **C5**: the same for IDC\* with merging, on the same corpus, with no timeout or error. *Scope:* on
  this corpus line 4 never moves an event after the merging step, so that branch was never
  exercised, and C5 is no evidence that Lean and Python agree there. Its soundness is proved (P12).
  13 752 of the queries were evaluated by a faster function, proved equal (`idcStarMT_eq`).
- **C7**: the R package cfid 0.2.0, by another author, finds B11 and B15 identifiable, with the right
  values, and answers "not identifiable" on s1 and s2.
- **C8**: on all 114 distinct queries of the kind of s1 and s2 that three searches with IDC\* without
  merging found, cfid 0.2.0 answers "not identifiable", and the value found by IDC\* with merging was
  right in every random model tried. On 100 sampled queries of B11's kind, cfid succeeds on all.
  This is about cfid 0.2.0, not about the algorithm as printed.

The counts of C3, C5, C8, C7's sample and B10 are those reported from runs on GitHub Actions.

**Searched: B10** (run #6). 49 001 288 queries on causal diagrams with four observed variables, with
the Python version: none on which IDC\* with merging fails, with ID\* failing on both parts at line 5,
and for which no pair of models shows that `P(γ | δ)` is not identifiable. *Exact scope:*
- all 1 567 diagrams up to renaming, with latent variables only as bidirected arcs; at most two
  variables in a subscript; event values 0 and 1 only;
- all 12 031 508 queries with two or three events;
- with four events, one of them in γ: 27 155 380 queries, from 5 370 of 16 056 units of the search;
- 9 814 400 random queries with four or five events.

Five or more observed variables, and more than five events, were not searched.

**Conjectured: R_M.** IDC\* *with* merging is complete: whenever it fails, `P(γ | δ)` is not
identifiable from `P*`. No counterexample is known, and there is no proof. It is stated in
[design-phase4b.md](design-phase4b.md), B14.9, not in Lean.

**Not claimed.** Nothing here proves or refutes the completeness of IDC\* as printed in SP08
(Theorem 31): no query here shows it incomplete under every reading of the printed text.

## The checks, computed

(Lives in `PearlDoCalculus/Computable/*`; the plan is `docs/design-computable.md`.)

d-separation is decided by the Bayes-ball search (`Computable.dsepSetB_iff`), and the IDC
check computes as `Computable.idcCheckC`, proved equal to `Idc.idcCheck`
(`Computable.idcCheckC_eq`). Both checks run by `decide` on the bow, the front-door graph
and Example C (`Examples/Computable`), and the command-line tool `lake exe idcheck`
(`Tool/IdCheck.lean`) runs them on a graph in a text file.

**The hedge witness** (`Hedge/Witness`, `docs/design-hedge-witness.md`). `Hedge.IsHedge`
is decidable: c-connectedness, stated with the non-computable c-component `ccomp`, is
restated with the closure `ccIn` of the ID check (`Hedge.cconn_iff_ccIn`), and the
instance `Hedge.instDecidableIsHedge` decides the resulting conjunction
(`Hedge.isHedge_iff`). `Hedge.hedgeFrom` computes the hedge that the proof of
`Hedge.idCheck_false_hedge` builds: `Hedge.stuckAt` runs IDENTIFY and returns the set
where it stops, and the block of the first failing candidate with that set is a hedge by
`Hedge.hedge_of_stuck`, the lemma that the proof of H2 now ends with. The witness is a
hedge (`Hedge.hedgeFrom_spec`), and with every vertex in the list it exists exactly when
the ID check says no (`Hedge.hedgeFrom_isSome`). On the bow it is `F = {u, y}`,
`F' = {u, x, y}`; in set form the bow also has the textbook hedge `F = {y}`, and no other
(`Examples.HedgeWitness.bow_hedges`). After `no`, `lake exe idcheck` prints the witness, in
the textbook style (observed vertices, and the arcs with both ends in the set) and exactly
as in the certificate, where `witness`, `roots` and `hedge` are proved by `decide` and, for
a query without `W`, `not_identifiable_of_hedge` follows from the printed hedge by step H4
(`Hedge.PM.hedge_not_ident_Y`). For a query with `W` the hedge is that of the failing case
of `Idc.idc_only_if`, and the conditional non-identifiability still comes from
`Computable.idcCheckC_iff`. On Example C the hedge adds about 13 seconds to the 13 seconds
of the certificate; most of it is `hedge_case`, a second ID check on 9 vertices.

---

## The identifying formula

(Lives in `PearlDoCalculus/Formula/*`; the plan is `docs/design-formula.md`.)

The proof of `docalc_complete` builds the derived expression with choices that do not
compute: a vertex of maximal rank (`Finset.exists_max_image`) and the list of
c-components (`Finset.toList`). The functions of `Formula` make the same choices with a
linear order on `V`: the largest vertex of `T ∖ U` with no child in `T ∖ U`
(`Formula.childless`), and the c-components of the largest remaining vertices
(`Formula.components`). Every recursion is structural on a fuel argument, so `#eval` and
`decide` run them on graphs over `Fin n`.

* `Formula.blockN` is Tian's formula for `Q[T ∩ S]` in `Q[T]`, `Formula.identN` a run of
  IDENTIFY, and `Formula.topExpr` the run from `V`. Each has a specification: the c-factor
  derives the computed expression, which is built from `Q[T]` alone (`blockN_spec`,
  `identN_spec`, `topExpr_spec`). For `T = V` it has no `do`.
* `Formula.idFormula G U X Y = Σ_{D ∖ Y} ∏_C topExpr G U C`, over the c-components `C` of
  the ID check, and

```lean
theorem idFormula_derives (G : DAG V) (U X Y : Finset V)
    (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u) (hXO : X ⊆ Uᶜ) (hY : Y ⊆ Uᶜ)
    (hXY : ∀ y ∈ Y, y ∉ X) (h : idCheck G U X Y = true) :
    Derives G U (Expr.query Y X) (idFormula G U X Y) ∧
      (idFormula G U X Y).DoFree ∧ (idFormula G U X Y).vars ⊆ Uᶜ
```

For a conditional effect, `Formula.idcFormula G U X Y W = e / Σ_Y e`, where `M` is the
moved set of the computed IDC check and `e = idFormula G U (X ∪ M) (Y ∪ (W ∖ M))`;
`Formula.idcFormula_derives` says that `P(Y | do(X), W)` derives it when
`Computable.idcCheckC` says yes, under the hypotheses of `Idc.idcCheck_derives`.

`Formula.render` prints an expression as text, with the variable names, and primes on
bound variables that are in use outside their sum. The printer is display only: it is not
verified, and the theorems are about the expressions, not about the text.

`lake exe idcheck` prints the formula after `yes`, simplified by proved steps
(`Formula.idFormulaS`, `Formula.idcFormulaS`) in a textbook style
(`Formula.renderEquationTextbook`: products by juxtaposition, a sum reaching to the end of
its group, the intervened variables first). On the front-door and back-door examples it
prints `P(y | do(x)) = Σ_m P(m | x) Σ_{x'} P(y | x', m) P(x')` and
`P(y | do(x)) = Σ_z P(y | x, z) P(z)`. With `--raw` it prints the unsimplified formula
with `Formula.render`'s style. Its certificates state that the query derives the printed
expression (`formula_derives`, from `Formula.idFormulaS_derives`, or with `--raw`
`Formula.idFormula_derives`), with the kernel checking that the printed Lean term is the
computed formula (`formula_eq`, by `decide` with the instance `DecidableEq (DoCalc.Expr V)`
built from `DoCalc.Expr.beq`).

For a conditional effect the formula is a ratio `e / Σ_Y e`. The simplification pushes the
sum of the denominator inward when that removes it, and cancels a factor that the
numerator shares with the denominator, both as derivations (steps S8 and S9 of
`docs/design-simplify.md`). On the front-door graph the tool prints
`P(y | m, do(x)) = Σ_{x'} P(y | x', m) P(x')` and `P(y | x, do(m)) = P(y | m, x)`; both
are theorems about the expressions (`Examples.FormulaExamples.fd_idc_simplified`,
`fd_idc_x_simplified`), and both are derivable from the conditional effect
(`fd_idc_derives`, `fd_idc_x_derives`).

On the front-door graph and a back-door graph (`Examples/Formula`), the textbook formulas
`Σ_m P(m | x) Σ_x P(y | x, m) P(x)` and `Σ_z P(y | z, x) P(z)` are derived by hand in the
do-calculus, and the computed expression evaluates to them in every model with a positive
observed marginal (`Examples.FormulaExamples.fd_formula_eval`,
`Examples.FormulaExamples.bd_formula_eval`), by soundness of derivations.

The computed formula is Tian's product of ratios of sums of `P(O)`, with empty sums and
factors `1` left in place. `Formula.simplify` (`Formula/Simplify`,
`docs/design-simplify.md`) removes them by proved steps: empty sums, factors `1`, division
by `1`, marginals of a `prob` term, `P(∅ | Z, do X) = 1`, ratios that are conditionals,
and sum factors last. Each step is a derivation from the constructors of `Derives`, so the
result is derivable from the original in every DAG (`Formula.simplify_derives`), and the
simplified formula is derivable from the query when the check says yes
(`Formula.idFormulaS_derives`, `Formula.idcFormulaS_derives`). On the two graphs the
simplified formula **is** the textbook formula, as an expression, by `decide`
(`Examples.FormulaExamples.fd_simplified`, `Examples.FormulaExamples.bd_simplified`). So
the computed steps give a second derivation of Pearl's formulas with no step written by
hand (`fd_derives_known'`, `bd_derives_known'`). The tool prints the simplified formula
(below).

---

## Checks of the definitions

The build log establishes that `dsep_sound` has no hidden `sorry`. Whether the
formal statement matches the classical one is a separate question, audited here.
The audits of tagged versions are listed in `HANDOFF.md`, section 9.

Checked:
- `fullJoint` equals the product of kernels over all vertices (`fullJoint_apply_prod`).
- `marginal` is the pushforward along restriction (summing out).
- `CondIndep` is the product form P(x,y,z)·P(z) = P(x,z)·P(y,z), equivalent to
  the conditional form wherever P(z) > 0.
- Blocking follows Pearl's criterion: non-colliders block when in `Z`; colliders
  block when no descendant-or-self is in `Z` (`Reaches` is reflexive-transitive).
- The hypothesis is non-vacuous: `DSeparated ∅ 0 1` is proved for the collider
  `0 → 2 ← 1` (`Soundness/Counterexample.lean`); adjacent vertices are never d-separated.
- `CondIndep` can fail: `Examples.DSeparation.not_condIndep_dep` for `x → y` with non-degenerate
  uniform kernels, where P(x=1, y=0) = 0 but P(x=1) > 0 and P(y=0) > 0.
- Regression suite for d-separation semantics, all mechanisms in both directions:
  chain `0 → 1 → 2` open given `∅`, blocked given `{1}` (the latter over all walks,
  including those that bounce through the open collider formed at `1`; `Examples/DSeparation.lean`);
  collider `0 → 2 ← 1` blocked given `∅`, opened given `{2}`
  (`Counterexample.collider_dsep_empty`, `Counterexample.collider_not_dsep_cond`).
- Walk-based and path-based d-separation are equivalent (`dsepPath_iff_dsep`,
  `Soundness/WalkPath.lean`), so the walk formulation is a faithful implementation of
  Pearl's path criterion. Tag `v1.0` states the walk-based theorem; `v1.1` adds
  the equivalence and the classical `dsep_sound_path`.
- Do-calculus semantics: the intervened model sets `X` (`doModel_marginal_self`),
  `do(∅)` is the identity (`doModel_empty`), and rule 2 fails without its
  condition in a confounded model (`Examples.Rule2.rule2_fails_with_confounder`).
  Tag `v2.0`.
- Rule 2 holds non-trivially: for `Z → Y` with `Y` a copy of `Z`, the condition
  holds and both sides of the identity are non-zero
  (`Examples.Rule2.rule2_holds_nontrivially`).
- Rule 3 without positivity (`Rule3Flag.rule3_general`, tag `v2.1`). The flag
  model's joint distribution equals (½)^|Z| · P on observations and
  (½)^|Z| · P_{z₀} on interventions (`flag_fullJoint_obs`, `flag_fullJoint_int`),
  and its marginals are related to those of P and P_{z₀} by explicit reindexing
  (`flag_marginal_obs`, `flag_marginal_int`, `flag_marginal_zero`).
- Back-door in a confounded graph `Z → X, Z → Y, X → Y`: both hypotheses hold,
  and the identity of `backdoor_stratum` has non-zero sides
  (`Examples.Backdoor.backdoor_holds_nontrivially`).

## Kernel replay with leanchecker

The library was checked again by `leanchecker`, the checker that ships with the Lean
toolchain (`v4.33.0`, commit `d8b1897`). It was formerly the separate tool lean4checker:
that repository was deprecated when the checker moved into Lean, and its last tag is
`v4.29.0-rc8`, so no tag matches `v4.33.0` and the toolchain's binary is the matching
version. Run at tag `v4.286` after a full `lake build`, under the machine's limits:

```
systemd-run --user --scope -p MemoryMax=2500M nice -n 19 env LEAN_NUM_THREADS=1 \
  verification/kernel_check.sh            # per-module mode
systemd-run --user --scope -p MemoryMax=2500M nice -n 19 env LEAN_NUM_THREADS=1 \
  verification/kernel_check.sh --fresh    # fresh mode
```

Both pass. The full output is in `verification/kernel_check_output.txt`.

* **Per-module mode** (`lake env leanchecker -v PearlDoCalculus`): **126 of 126 modules,
  OK**, in 5 min 50 s. For each module the checker loads the module's imports from their
  `.olean` files and builds an environment from them. It then sends every constant that
  the module itself declares, private ones included, to the kernel again. Inductive types
  are re-added, and their constructors and recursors must come out identical to the stored
  ones. The imports are trusted as stored.
* **Fresh mode** (`lake env leanchecker --fresh PearlDoCalculus`), the strongest mode, and
  it fits under the 2500 MB cap: **OK**, in 9 min 18 s. It loads the root module with all
  its data and replays every constant of the import closure into an empty environment:
  404 054 constants, of which 258 357 are theorems and 4 184 come from this library. This
  covers Lean core, the part of Mathlib that the library imports, and the library itself.
  Nothing is taken from the `.olean` files except the declarations themselves
  (`verification/KernelCheckCount.lean` counts them).

**What this checks:** `leanchecker` replays with **Lean's own kernel**. Every declaration
of the library and of its dependencies, as stored in the build output, is accepted by
that kernel, so the check guards against everything outside the kernel: a declaration
added to the environment by metaprogramming without passing the kernel, or a corrupted
`.olean`, would be caught. **What it does not check:** it is not an independent
implementation. It is the same kernel as the one in `lean`, so a bug in the kernel itself
would go unnoticed (the external check in the next section addresses this). Axioms are
replayed as declarations: which axioms a theorem uses is checked by `scripts/check.sh`
(step 3) and `verification/AxiomCheck.lean`. And, as with every machine check, it says
nothing about whether the definitions mean what the literature means.

A stale `.olean` of the module `Completeness/Trek`, which was merged into
`Completeness/Chain` in `v4.215`, was still in `.lake/build` from an older toolchain.
`leanchecker` checks every `.olean` under the prefix, so it stopped there with
"incompatible header". The file was moved out of the build directory. The script now
compares the replayed modules with the source files, so a stale file shows up by name.

## External kernel check with nanoda

*Phase V, unit V1 (v4.368, fixed in v4.369). Run on every tag and by hand; the result of
each run is in the job summary of the workflow (see below). The first run, for tag
`v4.368`, failed before checking anything (see "The first run" below); v4.369 fixes it.*

**The checker.** [nanoda](https://github.com/ammkrn/nanoda_lib) (`nanoda_lib`, crate
version 0.4.33, commit `7aa17cf6d5aca6a298db935f5a317076db2d1e25` of 30 November 2026) is a
type checker for Lean 4 written from scratch in Rust, by a different author and in a
different language from Lean's C++ kernel. It reads the NDJSON export format of
`lean4export`, versions 3.1.x. The [Lean Kernel Arena](https://arena.lean-lang.org) runs
this commit:
* it accepts all 148 valid tests it does not decline, among them the whole of Mathlib
  (an export of 5.9 GB from Lean 4.36.0, in 6 minutes with 4 threads and 6.4 GB of
  memory);
* it rejects 96 of the 98 invalid tests and declines the other 2 (they use `unsafe` and
  `partial`), so it accepted no invalid test.

The arena's exports come from Lean 4.29.1 to 4.36.0, all in format 3.1.0.

**The exporter.** [lean4export](https://github.com/leanprover/lean4export) at tag
`v4.33.0` (commit `15f6055e299ad5b89345e533cc2192f4cc00f659`), the tag that matches the
toolchain. It is built with Lean `v4.33.0` and writes format 3.1.0, with the Lean version
`4.33.0` and the toolchain's commit `d8b1897` in the file's header. The workflow stops if
`lean-toolchain` and the exporter's tag disagree.

**Other checkers considered.**
* Lean4Lean (digama0/lean4lean) has a branch `arena-v4.33.0` for this toolchain that reads
  the same exports. Its own arena entry calls it "not really independent": it is derived
  from the C++ kernel. On Mathlib it needs 40 minutes and 9.9 GB. It is kept as a possible
  second checker.
* The arena lists about thirty other checkers. Most are recent, and none was evaluated
  here.

**What is exported.** `verification/ExportNames.lean` imports `PearlDoCalculus` as
`leanchecker --fresh` does, and lists every safe constant declared in a module of the library:
* 6 860 constants, private and auxiliary ones included (match equations, `_simp` lemmas,
  `_sunfold`, `_flat_ctor`);
* left out: 43 definitions marked `partial`, the helpers `f._unsafe_rec` that Lean
  generates for the compiled code of some recursive definitions `f`. nanoda refuses
  `partial` definitions. The kernel forbids a safe declaration to use one, and the program
  checks that no listed constant depends on one, so no theorem relies on them;
* no constant of the library is unsafe;
* each name is checked to read back to itself through the exporter's name parser.

`lean4export` is given the whole list. It writes those constants and, before them,
everything they depend on, transitively. That is 26 317 constants of the 406 773 in the
import closure:

| package | constants |
|---|---|
| Mathlib | 12 081 |
| Init (Lean core) | 7 261 |
| PearlDoCalculus | 6 860 |
| Batteries | 115 |

`ExportNames.lean` computes this closure and writes it to a second file, with the package
of each constant. The exporter's default mode would miss 265 of the library's auxiliary
constants, the ones no other constant uses; giving it the list makes the export cover them
too.

`verification/export_coverage.py` then reads the export and checks four things:
* every listed constant is in it;
* every constant of the closure is in it, counted by package, so the Mathlib dependencies
  are seen to be there;
* no definition in it is marked unsafe or partial;
* the format is 3.1.x.

It prints the size, the declarations by kind and the axioms. The nanoda step then requires
nanoda's count of checked declarations to equal the export's.

**The run** (`.github/workflows/external-kernel.yml`, on a GitHub-hosted runner): it
1. builds the library with the Mathlib cache;
2. builds lean4export and nanoda at the pinned commits;
3. writes the list, exports and checks coverage;
4. runs nanoda with 4 threads.

nanoda's settings:
* **Axioms:** only `propext`, `Classical.choice` and `Quot.sound` are permitted, and
  `unpermitted_axiom_hard_error` is on, so any other axiom in the export is an error.
* **Kernel extensions:** the Nat and String extensions are on, as in Lean's kernel.

The job passes only if every step succeeds and nanoda ends with `Checked N declarations
with no errors`. Its summary ends with a PASS or FAIL line, the export's SHA-256, the counts
and nanoda's time and memory.

**A negative control** (v4.392, as for Gruszka since v4.389):
`verification/tamper_export.py` copies the export, replacing the proof of
`Hedge.idCheck_iff` (the completeness of ID) by the proof of the nearest earlier library
theorem with another statement, and nanoda, with the same settings, must reject the copy.
nanoda does not name the declaration it rejects: a failed definitional equality is a
panic, `assertion failed: self.def_eq(u, v)`, with exit code 101. So the workflow requires
a non-zero exit code, that panic, and no success line. Since nanoda has just accepted the
untampered export in the same job, and the copy differs from it in that one proof only,
the rejection is a rejection of the tampered theorem. The trial run (branch `kc-wip`, the
library at `v4.391`): `thread 'thread_0' panicked at src/tc.rs:1006:71: assertion failed:
self.def_eq(u, v)`, exit code 101, as an annotation of the run. So the run shows that
nanoda reads and checks the library's proofs, not only the file's form.

**Trial on this server** (one small module, `PearlDoCalculus.Util.Finset`, under a
2500 MB memory cap, streamed so that nothing was written to disk):
* default mode (every non-internal constant of the closure): 726 MB, 12.9 million lines,
  165 763 constants, in 69 s;
* with the module's 4 constants listed: 7.2 MB, 2 196 constants, only the three standard
  axioms, every listed constant present.

**Expected size** for the whole library: 26 317 constants. At the trial's 3.3 to 4.4 kB per
constant that is about 100 MB; the library's own proofs may be larger than average, so
allow a few hundred MB. An export of the whole
import closure (406 773 constants, without a list) would be about 2 to 3 GB: Mathlib's
complete export is 5.9 GB. The workflow prints the exact size.

**The first run** (tag `v4.368`) failed. Every step up to the coverage check passed; the
export took 9 seconds. nanoda then stopped at once with exit code 2 and printed nothing.
* **Why nothing was printed:** GitHub runs a step's script with `bash -e`, so the script
  stopped as soon as nanoda failed, before it printed nanoda's error stream.
* **Why nanoda failed:** the list then held the 43 `partial` helpers `f._unsafe_rec`.
  lean4export exports `partial` definitions (it leaves out only unsafe ones), and nanoda
  refuses them with exit code 2 and the message "unsafe and partial definitions not
  supported; found Partial".

Both were reproduced on this server with a tiny export: one such helper of
`PearlDoCalculus.Blocking`, under the memory cap.

**v4.369 fixes this:**
* `ExportNames.lean` leaves `partial` definitions out;
* the coverage check fails on one;
* the nanoda step prints nanoda's output and error stream whatever the exit code, with the
  export's size and declaration count before it;
* nanoda prints the axioms it admitted.

**The fix, tried on this server** (tiny export of `PearlDoCalculus.Blocking`, 5.9 MiB):
* the export has the module's 45 safe constants and all 1 949 constants of their closure:
  Init 1 851, Mathlib 38, PearlDoCalculus 60;
* nanoda prints the three axioms and "Checked 1951 declarations with no errors", the
  export's own count;
* the old export, with the `partial` helper, fails the coverage check, and nanoda's message
  is printed.

The 9 seconds are plausible: the export is about 100 MB, and the exporter wrote 726 MB in
69 seconds in the first trial. The coverage check now proves the content, by counting
the closure's constants in the export package by package.

**What it checks.** A second, independent implementation of Lean's type theory
type-checks:
* every declaration of the library, private and auxiliary ones included, except the 43
  `partial` compiler helpers, which no theorem may use;
* every declaration of Lean core and Mathlib that they depend on.

So a bug in Lean's C++ kernel that let a wrong proof of one of these declarations through
would have to be repeated in nanoda to go unnoticed.

It also confirms, independently of Lean's `#print axioms`, that these declarations need no
axiom beyond the three standard ones: no other axiom is in the export, and nanoda refuses
to add one.

**What it does not check.**
* **It trusts the exporter.** `lean4export` reads the `.olean` files through Lean's own
  `importModules` and writes the terms out. A bug there could make nanoda check something
  other than what Lean built.
  * The coverage check guards against a missing declaration, not against an altered one.
  * The `.olean` files themselves need no trust: they are built on the runner from the
    source and the Mathlib cache, and everything exported is checked again.
* **It trusts nanoda's own code and dependencies:** its Rust code, the Rust compiler, its
  big-number library for the Nat extension, and its string extension.
* **It says nothing about the statements.**
  * It does not check that a name has the statement we mean. The frozen statements are
    checked in Lean, by `scripts/check.sh` and `scripts/check_phases.sh`.
  * It does not check elaboration: that the source text means these terms.
  * It does not check that the definitions mean what the literature means.
* **Its scope is the library and what it uses.** Declarations of Mathlib that the
  library does not use are not checked; they do not bear on the library's results.
* **It runs only on tags and by hand,** not on every commit, so a commit between tags is
  covered only by the next tag's run.

## Third kernel check with Lean4Lean

*Phase V, unit V1b (v4.388). Run on every tag and by hand, in GitHub Actions
(`.github/workflows/lean4lean.yml`); the result is in the job summary and in two
annotations of the run.*

**The checker.** [Lean4Lean](https://github.com/digama0/lean4lean) (Mario Carneiro and
others) is an implementation of the Lean 4 kernel written in Lean, with a metatheory of
Lean's type theory beside it. The workflow uses the branch `arena-v4.33.0`, commit
`f38a4509971938efcad3474120b64c9b54dcde88` of 21 November 2026, built with the same
toolchain as the library (`v4.33.0`). Its option `--import FILE` parses an NDJSON export
of `lean4export` with the exporter's own parser and replays it into an empty environment,
through Lean4Lean's type checker (`Lean4Lean.addDecl`), not Lean's. The Lean Kernel Arena
runs the same mode.

**How independent it is.** Less than nanoda. Its README and its arena entry say the same:
"It is derived directly from the C++ kernel implementation, and as such likely shares some
implementation bugs with it (it's not really an independent implementation)". It is a
second implementation in another language, written separately, and its list of
deliberate divergences from the C++ kernel (`divergences.md` in its repository) is long;
the project has found bugs in the C++ kernel (`bugs-found.md`). But it follows the C++
kernel's algorithms, so a design fault in them could be repeated. It is also compiled by
Lean's own compiler. So it is a third kernel check, but not a third independent one in
the sense of the Aanderaa Architecture.

**A more independent checker,** written from scratch, was added beside it at the owner's
request in v4.389: Gruszka, in the next section.

**What is exported.** The same as for nanoda: the workflow lists the library's
declarations with `verification/ExportNames.lean`, exports them with their dependency
closure by `lean4export` `v4.33.0`, and checks coverage with
`verification/export_coverage.py`. The export is made again in this workflow, not shared
with the nanoda workflow; it is deterministic, and both job summaries give its SHA-256.

**What the workflow requires.**
* Every step succeeds: the build, the list, the export, the coverage check.
* The export's axioms are exactly `propext`, `Classical.choice` and `Quot.sound`. Lean4Lean
  adds any axiom it finds, so this is checked on the export, from the coverage script's
  list.
* Lean4Lean exits with code 0 and its last line is `checked N declarations`, where `N` is
  the number of kernel additions in the export: one per axiom, definition, theorem and
  opaque, one per inductive block (its constructors and recursors are generated by the
  kernel and compared with the stored ones), and one for the quotient constants
  (`export_coverage.py`, "kernel additions").
* **A negative control** (v4.392, as for Gruszka): the copy of the export made by
  `verification/tamper_export.py`, with the proof of `Hedge.idCheck_iff` replaced by that
  of an earlier theorem with another statement, must be rejected. Lean4Lean stops at the
  first declaration it rejects and names it, so the workflow requires a non-zero exit code
  and the message `at Hedge.idCheck_iff: ...`. The trial run (branch `kc-wip`, the library
  at `v4.391`) answered, with exit code 1: `uncaught exception: at Hedge.idCheck_iff:
  (kernel) declaration type mismatch, 'Hedge.idCheck_iff' has type ...`.

**The first run** (branch `v1b-wip`, commit `dfe04d5`, the library at `v4.387`): the export
had 26 765 declarations (165.9 MiB), with the three standard axioms only; Lean4Lean
checked all 25 461 kernel additions, in 1 min 37 s, with at most 1.4 GB of memory. The
whole job took about 10 minutes.

**What it does not check.** As for nanoda: it trusts the exporter, and here also the
exporter's parser, which Lean4Lean uses to read the file; it trusts its own code and
Lean's compiler; it says nothing about the statements or the definitions. Lean4Lean skips
`unsafe` and `partial` constants silently, so the coverage check's refusal of them is what
guarantees that none is left out. The metatheory in `Lean4Lean.Theory` and
`Lean4Lean.Verify` (which still has `sorry`s) is not built or used: only the checker.

## Third independent kernel check with Gruszka

*Phase V, unit V1c (v4.389). Run on every tag and by hand, in GitHub Actions
(`.github/workflows/gruszka.yml`); the result is in the job summary and in three
annotations of the run.*

**The checker.** [Gruszka](https://github.com/jasisz/gruszka) (repository
`jasisz/gruszka`), version 0.2.7, commit
`1eb4f7e219bf32b8c5189f9ca0781f8775bbc1ae` of 30 November 2026, the source the Lean
Kernel Arena lists for its entry. It is a Lean 4 kernel written from scratch in Rust; in
its own words it "checks Lean proofs with its own implementation of Lean's type theory
... without involving Lean itself in the check". Its only input is Susz, a binary form of
lean4export's NDJSON made by the `susz` converter (crate `susz` 0.5.0, the version
Gruszka's `Cargo.lock` pins), by the same author. Both are built from source in the
workflow, with `cargo --locked`.

**How independent it is.** As independent as nanoda, and in one respect more: it is
another implementation, in another language than Lean's kernel, by another author, and it
decides definitional equality by normalization by evaluation, an algorithm different from
both Lean's kernel's and nanoda's. It follows Lean's rules (its README says it follows the
reference kernel "rule by rule"), so a fault in the *rules* of Lean's type theory would not
be caught; a fault in an implementation would have to be repeated in it. It builds every
recursor and the quotient package itself and compares them with the file, and treats the
whole file, the prelude included, as untrusted. The arena lists it with no wrong answer on
its tests and all of Mathlib accepted. Its knowledge of which work to skip comes from
Pestka, another kernel by the same author; that is about speed, and Gruszka's README says
the races between strategies change "the time taken, never the verdict".

**A 4.33.0 export is read.** The exporter's format here is 3.1.0, without the inductive
flags of lean4export 3.2; Gruszka checks such an export "by the old rules". The first trial
packed and accepted it without change.

**What the workflow requires.**
* Every step succeeds: building Gruszka and `susz`, the build of the library, the list, the
  export (the same as for nanoda and Lean4Lean, made again in this workflow), the coverage
  check.
* The export's axioms are exactly `propext`, `Classical.choice` and `Quot.sound`. Gruszka
  checks the types of axioms but assumes them, so this is checked on the export, from the
  coverage script's list.
* `susz pack --no-index` converts the export without error.
* Gruszka, on all of the runner's cores, exits with code 0 and its last line is
  `accepted`. This is a full check: every declaration of the file, in file order, each
  against the environment before it. (Its subset mode, `--only`, which admits earlier
  declarations unchecked, is not used.) Gruszka prints no count; that every declaration
  is in the file is the coverage check's part.
* **A negative control:** `verification/tamper_export.py` copies the export, replacing the
  proof of `Hedge.idCheck_iff` (the completeness of ID) by the proof of the nearest
  earlier library theorem with another statement. Gruszka must reject the copy, with exit
  code 1 and the last line `rejected: Hedge.idCheck_iff: ...`. So the run shows that
  Gruszka reads and checks the library's proofs, not only the file's form.

**The first runs** (branch `v1c-wip`, the library at `v4.388`): the export had 26 765
declarations (165.9 MiB), with the three standard axioms only. Gruszka accepted it in
3.4 to 4.4 s of wall time with at most 0.7 GB of memory, on the runner's four cores. On
the tampered copy it answered `rejected: Hedge.idCheck_iff: value's type does not match
the declared type`. The whole job, mostly the Lean build and compiling Gruszka, took about
8 minutes. (A first form of the control swapped two proofs; `susz pack` refused that copy,
since the earlier theorem then used an expression defined only later in the file. The
control now changes only the later theorem.)

**What it does not check.** It trusts the exporter, which reads the build output with
Lean's own code, as nanoda and Lean4Lean do: so all three checks of the export share that
one link. It trusts `susz`, its own code and the Rust compiler. It says nothing about the
statements or the definitions. The 43 `partial` compiler helpers left out of the export
for nanoda (section "External kernel check with nanoda") are left out here too; no
theorem may use them.

## Cross-check of the computable procedures

*Phase V, unit V2 (v4.370). It runs on every tag and by hand, in GitHub Actions
(`.github/workflows/cross-check.yml`); the result is in the job summary.*

`verification/cross_check.py` runs every computable procedure of the library on random
graphs and queries, drawn with fixed seeds. It compares each answer with a reference
written in Python.
* **The Lean side** is one generated Lean file per procedure, which evaluates the library's
  own function with `#eval` on every case. For overlapping conditional queries, the script
  runs `lake exe idcheck` on a text file instead.
* **The references** are written from the published definition or algorithm, not
  translated from the Lean code. Where a reference is not fully independent, the table
  says so.
* **The verdict:** the job summary gives, for each procedure, the number of cases
  compared and a PASS or FAIL line.

| procedure (Lean) | reference | independent? |
|---|---|---|
| `Computable.dsepSetB` | d-separation by simple paths, Pearl (2009) Def. 1.2.3 | yes |
| `ADMG.MSepSet` (by `decide`) | m-separation by simple paths in the mixed graph, Richardson (2003) | yes |
| `IdAlgo.idCheck` | the ID algorithm, Shpitser & Pearl (2008) Fig. 4, lines 1–7, as a decision | yes |
| `Computable.idcCheckC` | the IDC algorithm, Shpitser & Pearl (2006, UAI) Fig. 3 | yes |
| `idcCheckN`, through `lake exe idcheck` | IDC after the normalization `Y ∖ (X ∪ W)`, `W ∖ X`, which the meaning of the query gives | yes; the normalization is the same step as Lean's, justified by what the query means |
| `ADMG.idCheckF` (fixing) | fixability, reachability by exhaustive search over fixing sequences, and the one-line ID theorem of Richardson et al. (2023) | yes; it must also agree with the ID reference |
| `Formula.idFormulaS`, `Formula.idcFormulaS`, `Formula.idFormula` | the formula's value in random positive models, against `P(y | do(x))` (or `P(y | do(x), w)`) computed in the model by the intervention itself | yes (semantic) |
| `Hedge.hedgeFrom` | the hedge definition of Shpitser & Pearl (2008) Defs 15–16, searching for the root set; a hedge exists exactly when the ID reference fails | yes |
| `Ctf.ctfCheck` | (1) the symbolic prototype of `phase4_symbolic.py`; (2) ctfID of Correa, Lee & Bareinboim (2021) with binary values, from `phase4_checks.py` | (1) partly: written from the same design note, before the Lean code and not translated from it; (2) yes, but with binary values only |
| `Ctf.idStar` | ID\* of SP08 Fig. 12 with minimized subscripts, with binary values (`phase4_checks.py`) | yes, with binary values |
| `Ctf.idcStar` | soundness only: a search for two models with the same P\* that differ on `P(γ | δ)` (`phase4_idc_reference.py`) | yes (semantic); one direction only |

**What each comparison requires.**
* **Decisions** (d- and m-separation, ID, IDC, fixing): Lean and the reference give the
  same answer on every case.
* **Formulas:**
  * the formula has no `do` and only observed variables;
  * evaluated in a random positive model at three random assignments, it equals the
    effect computed in the model, to 10⁻⁹ relative.

  Latents are binary, observed vertices have 2 or 3 values, and every conditional table is
  positive.
* **Hedges:**
  * when Lean gives a hedge, the ID reference must fail, and the pair must be a hedge by the
    definition;
  * when Lean gives none, the ID reference must succeed.
* **`ctfCheck`:**
  * it must agree with the symbolic prototype on every case;
  * when it says yes, binary ctfID must not fail.

  The converse can fail legitimately: a query can be identifiable with binary values only.
  Those cases are counted, not failed.
* **`idStar`:**
  * a Lean answer other than FAIL needs SP08's ID\* to succeed;
  * Lean's `zero` needs the value 0;
  * a Lean FAIL where ID\* succeeds is allowed only when the symbolic check also fails (the
    binary-only case).
* **`idcStar`:** no case where Lean says yes has a witness of non-identifiability.
  `idcStar` is proved sound only, and its completeness is phase 4b's question.

**The references are tested too.** Before the procedures, the script checks the references
on textbook facts:
* d-separation: a chain, a fork, a collider, and a collider opened by its descendant;
* identification: the bow, the front door and the back door, by ID and by fixing;
* IDC: one move;
* hedges: the bow's hedge;
* formulas: the front-door formula's value.

It also runs negative controls, which must fail:
* the bow's `P(y | x)` must differ from `P(y | do(x))`;
* the bow's hedge with its two sets reversed must not be a hedge;
* a set without arcs must not be a C-forest.

**Sizes.** CI uses about 2 000 cases in all: 300 each for d- and m-separation and for ID,
200 for IDC, fixing and hedges, 60 formulas, 80 counterfactual checks, 80 ID\* runs,
50 IDC\* runs, and 25 tool runs.
* **Graphs:** up to 7 vertices for d-separation and up to 6 for the rest, with up to 3
  latent groups (two or three children each).
* **Counterfactual graphs:** up to 4 observed vertices, where Lean's `#eval` of the
  check is still fast.

**Trial on this server** (the `small` scale, under the 2500 MB memory cap, 77 seconds):
every procedure PASSES on 3 to 12 cases each, 120 in all.

One mismatch was found while writing the trial, in the hedge comparison, and the fault was
the reference's. It read SP08's C-forest as a vertex set whose root set must be exactly its
childless vertices. Def. 15 is about a subgraph, though: directed edges may be dropped, so a
root may have children in `G`. Lean's pair was a hedge with roots `{0, 4}`. The reference
now searches for the root set, and the self-test includes that case's lesson.

**What it does not check.**
* **Not a proof.** It tests random small graphs; the theorems prove the procedures
  correct for all graphs. The value of the check is that the references come from the
  papers, not from the Lean code. A mismatch between the papers and what the Lean
  procedures compute would have to survive about 2 000 random cases to go unnoticed.
* **The counterfactual references use binary values**, while Lean decides for every set of
  values. So for `ctfCheck` and `idStar` the comparison is exact in one direction only,
  and the symbolic prototype closes the gap only as far as it is independent.
* **`idcStar` is checked for soundness only.**
* **The tool's text output** (the printed formula and hedge) is not compared. The formulas
  are compared as expressions, printed by a small printer in the generated file.

---

## The core restated in Rocq

*Phase V, unit V5 (v4.379–v4.395; design note `docs/design-rocq.md`). The Rocq files build
in GitHub Actions on pushes that touch `rocq/` and on every tag (`.github/workflows/rocq.yml`);
the corpus is checked on every tag (`.github/workflows/rocq-corpus.yml`).*

The core definitions of the library are written again in Rocq, from the published sources,
and the textbook facts about them are proved there. A corpus of answers and formulas
computed by Lean is then checked against the Rocq definitions by computation.

**How it was written.**
* **Toolchain:** Rocq 9.3.0, MathComp 2.6.0 and Rocq's Stdlib 9.2.0, from the official image,
  pinned by digest. Probabilities are in a general MathComp number field (`numFieldType`),
  so the rationals and the reals are both instances.
* **The clean room:** a separate agent (`rocq-writer`) wrote the Rocq side in a sparse
  worktree that holds only `rocq/` and `.github/`, from four papers: Pearl (2009),
  Shpitser and Pearl (2006, 2008) and Richardson, Evans, Robins and Shpitser (2023). It
  did not read the Lean files, the design notes or `docs/definitions.md`. This is a rule
  kept by the agent's instructions, not a lock (design note, section 8, R0).
* **The source pack:** `rocq/SOURCES.md` quotes each definition from the papers, with
  page; `rocq/DEFINITIONS.md` sets each Rocq definition beside its source and records 77
  readings of ambiguous sentences, each with its reason.
* **Size:** 6 621 lines in 32 files; 143 theorems are listed in `rocq/audit.txt`, and the
  gate `rocq/check.sh` requires each to be closed under the global context. No
  `Admitted`, `Axiom`, `native_compute` or other escape hatch (`rocq/scan.py`).

**Different formulations, by design**, so that a shared slip would have to happen twice in
different shapes:

| concept | Lean | Rocq |
|---|---|---|
| acyclicity | a rank that increases along edges | no directed cycle |
| d-separation | walks, proved equal to paths | simple paths, Pearl (2009) Def. 1 |
| causal model | a kernel per vertex; the joint law by recursion on the rank | SP08 Def. 1: functions and independent noise; the joint law is the law of the solution |
| factorization | a lemma | a theorem, Pearl (2009) eq. (15) |
| ID check | Tian's non-recursive form | SP08 Fig. 4, lines 1–7, recursively |

**Proved in Rocq**, for every number field, with no assumption:
* d-separation: chain, fork and collider (`chain_dsep`, `fork_dsep`, `collider_dsep`,
  `collider_dconnected_given_child`, ...); a computable check that reflects the
  definition (`dsepP`);
* the factorization of the law of a structural model, Pearl (2009) eq. (15), and the
  truncated factorization under `do`, eq. (17) (`factorization`,
  `truncated_factorization`);
* the bow is not identifiable: two positive models with the same observed law and
  different effects (`bow_not_identifiable`);
* the back-door formula on the back-door graph and the front-door formula on the
  front-door graph, in every model with a positive observed law (`backdoor_formula`,
  `frontdoor_formula`), and the front-door effect identifiable (`frontdoor_identifiable`);
* the ID algorithm of SP08 Fig. 4 as a computable function, proved to terminate
  (`ID_total`, `ID_terminates`), with the answers SP08 states for its Figs. 1, 2, 3 and 6
  (`fig1_id`, ..., `fig6_id`) and the lines that fire on Fig. 3 (a) and Fig. 5 (a);
* for the corpus: fast d-separation and ID checks proved equal to the definitions
  (`dsepf_dsepb`, `id_case_fastE`), and an exact evaluator of formulas over `Q` whose
  `P_x(w)` is proved equal, over every number field, to the probability under `do` of the
  structural model (`px_def_Pdo`, `model_eval_spec`).

**The corpus** (`verification/RocqCorpus.lean`, from a fixed seed; it is not committed,
its seed and sizes are):

| kind | cases | what Rocq checks |
|---|---|---|
| d-separation | 2 497 | the answer of `Computable.dsepSetB` equals Rocq's d-separation |
| ID | 2 902 | the answer of `IdAlgo.idCheck` equals Rocq's ID check (SP08 Fig. 4) |
| formula | 100, each in three positive models | Lean's formula `Formula.idFormulaS`, evaluated exactly in `Q`, equals `P_x(y)` computed in the Rocq model, at every value of `X`, `Y` and of the formula's other free vertices |

The graphs: the textbook graphs; for d-separation, every graph on 2 and 3 vertices with
every triple of disjoint sets and every graph on 4 vertices with single-vertex pairs; for
ID, every graph with at most 3 observed vertices and at most 2 latents with every query,
and every such graph with 4 observed vertices with one query; for both, 400 random graphs
with 5 to 7 observed vertices; for formulas, random graphs with 2 to 5 observed vertices.
Every graph is relabelled by a random permutation. Three negative controls, made wrong on
purpose (a flipped d-separation answer, the bow with its ID answer flipped, the
front-door formula with a factor dropped), must disagree; any zero denominator fails a
case.

**Result** (first full run, before v4.394, and again on that tag): **all 5 499 cases agree, except
the three negative controls, which disagree; no zero denominator.** The Rocq check takes
about a minute (`vm_compute`). No case needed triage, so no definition on either side was
changed after the comparison.

**What this shows.**
* A second formal reading of the core definitions, from the sources, in another system,
  logic and library, in different formulations.
* The textbook facts hold for that reading: if a Rocq definition were wrong, the bow, the
  front-door formula or SP08's figures would most likely fail there.
* On 5 499 cases, Lean's d-separation, ID answers and identifying formulas agree with the
  Rocq definitions and with SP08's algorithm as transcribed in Rocq. Since Lean proves
  `idCheck` equivalent to its `Identifiable`, a disagreement on an ID case would have
  meant that Lean's `Identifiable` is not what SP08's algorithm decides, or a fault in the
  transcription or the exporter. None occurred.

**What it does not show.**
* No theorem connects Lean's definitions with Rocq's; the link is by cases, and by SP08's
  paper proof that its algorithm decides identifiability.
* Rocq's ID check is not proved to decide Rocq's `Identifiable`; the completeness theorems
  are not proved again.
* One model family wrote both sides. The clean room prevents copying, not the same
  misreading of the same sentence. The defence is the review of the Rocq definitions by
  models of other families (unit V4, `docs/review-rocq.md`), which unit V5 needs before it
  is done.
* Nothing about IDC, the do-calculus, nested models, counterfactuals, or graphs larger
  than the corpus's.

**Readings, not findings.** Some readings in `rocq/DEFINITIONS.md` treat a printed sentence
of Pearl (2009) or SP08 as an apparent misprint, or note that a sentence or a figure, read
literally, does not fit the paper's own example (for instance reading 57, on SP08's
walk-through of Fig. 3 (a)). They are readings taken for the formalization; none has been
checked against published errata, and none is claimed here as an error in the literature.

## Proof architecture of d-separation soundness

1. **Graph side (Lauritzen).** D-separation implies separation in the moral graph
   of the ancestral set of `{x, y} ∪ Z` — `Lauritzen.moral_sep_of_dsep_lauritzen`,
   proved via the Bayes-Ball algorithm (`Soundness/BayesBall.lean`).
2. **Separator partition.** `separator_partition` splits the ancestral set into
   two sides separated by `Z`.
3. **Ancestral marginalisation.** `marginal_eq_restricted_joint`: the marginal on
   an ancestrally closed set equals the marginal of the restricted model. Proved
   via an explicit product form of the joint (`kfac`, `jointUpTo_apply_prod`,
   `fullJoint_apply_prod`) and a normalisation argument through an auxiliary model
   with pinned kernels (`pinTo`, `sum_compl_kfac_eq_one`).
4. **Factorisation.** `joint_splits`, `product_form_mono`.
5. **Conditional independence.** `condIndep_of_product_form`, `condIndep_transfer`.

---

## Negative results

The naive graph-side statement — d-separation implies separation in the moral
graph of the *whole* DAG — is false. `Soundness/Counterexample.lean` gives an explicit
counterexample (`moral_sep_of_dsep_counterexample`). The correct statement
restricts to the ancestral set, as in step 1 above. An auxiliary converse
(`open_walk_of_moral`) was likewise shown false and removed.

**A8 fails for infinite value types** (a finding of the phase-3b design note,
`docs/design-phase3b.md`, item 3; an argument on paper, not in Lean). A8 says that every
model on a DAG `G` with latents `U` has a model on `exo G U`, where the latents are roots,
with the same observed and interventional laws. Take `a → u → b`, `u → c`, `u` latent, all
values in `ℕ`; let `a` have full support on `ℕ ∖ {0}`, `u | a` be uniform on `{1, …, a}`,
and `b = c = u`. A model on `exo G U` with the same observed law makes `b` and `c` equal
given `a`, so for each value `ε` of the latents both are a point mass `g(a, ε)`, and
`ν{ε : g(a, ε) = j} = 1/a` for every `j ≤ a`. A latent value `ε₀` with mass `w > 0` gives
`g(a, ε₀)` mass at least `w > 1/a` once `a > 1/w`, a contradiction. The same holds for
every DAG with root latents and the same projection. The library is not affected: a
`CausalModel` has finite value types (`CausalModel.fin`), and for those A8 holds
(`ADMG.exo_represent`, phase 3b, unit 9). **It matters for phase 6**, where Causalean's laws are measures: a
response-function representation of latents with parents then needs a measurable product
of kernels, not a discrete one, and fails for discrete laws on infinite types. Whether a
positive variant can be represented is open.

---

## Other verified results

- **Adjustment:** `backdoor_general`; front-door: `frontdoor_structural`,
  `frontdoor_X_cancellation`, `frontdoor_adjustment_observable`.
- **Bayes-Ball:** `exists_open_walk_of_bbReachable`, `not_bbReachable_of_dSeparated`.

---

## Scope

Covered for identification: non-identifiability for every hedge of the form
`(F, F ∖ {x})` with any number of roots, embedded in any larger graph, for any
`Y` containing the roots (`embedded_not_identifiable`), and, through the hedge
criterion (`Hedge.PM.hedge_not_ident_Y`), every hedge whose roots are only ancestors of
`Y`. (The earlier channel step along directed paths, `channel_step`,
`path_not_identifiable` and `rootTree_tail`, was deleted in `v4.158` and is kept at tag
`v4.152`.)

Positive side: c-component factorization for any closed block, and the fact
that an intervention inside a block leaves the other factor unchanged
(`marginal_factor`, `do_marginal_factor`); each factor determined by the observed
distribution (`Q_identifiable`); and Tian's theorem: for a single observed `x` whose
block contains no child of `x`, the effect is identifiable with an explicit formula
(`tian_identifiable`, `tian_formula`), stated with the c-component of `x`, which is
the least closed block containing `x` (`ccomp_isLeast`, `tian_identifiable_ccomp`).

Dividing line for a single `x` (`tian_iff`): with latents as roots and Bool-valued
variables, `P(O ∖ {x} | do(x))` is identifiable if and only if no child of `x` lies in
the c-component of `x`.

For a set `X`: identifiable when no `x ∈ X` has a child in its own c-component, with
an explicit formula (`tian_identifiable_sets`, `tian_formula_blocks`). Not the exact
line for sets: e.g. `x → c` with `x ↔ o ↔ c` and `o ∈ X` is identifiable but not
covered; that needs the recursion of the ID algorithm.

The exact line for sets `X` and `Y` is the completeness of the ID algorithm
(`Hedge.idCheck_iff`, see Identification with latent variables): with latents as roots, `X`, `Y` observed and
disjoint, the effect is identifiable for all value types exactly when `idCheck` says yes.
This covers the cases the hedge families above did not (paths from several roots that
merge before reaching `Y`, `X` meeting the hedge in more than one vertex).

Latents with parents are covered for the ID and IDC checks by A6 and A7
(`ADMG.idCheck_iff_general`, `ADMG.idcCheck_iff_general`, see Latents with parents:
ADMGs). Counterfactual queries have their own section (Counterfactual queries: ID\* and
IDC\*). Not covered: continuous variables. The
completeness of the do-calculus for identification (Shpitser–Pearl, Huang–Valtorta) is
proved as a separate statement (`DoCalc.docalc_complete`, see the section on it).

---

## Related work

- **CausalSmith / Causalean** (github.com/Jiyuan-Tan/CausalSmith; Tan &
  Syrgkanis, arXiv:2607.22511) — a much larger library on measure-theoretic
  structural causal models: global Markov property (`full_globalMarkov`,
  corresponding to `dsep_sound` here), rule 1, restricted forms of rules 2 and
  3 (its own documentation states that Pearl's full rule 3 premise is not
  formalised), back-door and front-door identification almost everywhere
  under positivity, and soundness of the ID algorithm, including the recursive version with Tian's
  IDENTIFY fixing sequence (`id_sound_rec`), c-components, and a runnable ID
  checker proved sound. The c-component factorization and Tian's theorem here
  (rounds 20–28) therefore overlap with it, in a more elementary finite `PMF`
  setting. As of its commit `a7085d8` (2026-10-12), a text search found no
  non-identifiability results for hedges (its checker states that a `false`
  result carries no non-identifiability claim), no completeness of
  d-separation or of individual do-calculus rules, and no back-door/front-door
  criteria stated in terms of paths. Those, the hedge families (rounds 14–19)
  and the exact dividing line `tian_iff` are the parts of this project not found
  there. This comparison is based on searching source and documentation, not
  on building that project.
- **Cubical Agda** (Sargsyan, arXiv:2606.20351, 2026; from the abstract):
  soundness of d-separation and the three rules of the do-calculus in kernel
  form; no completeness, no identification.
- **Rocq** (Zhang, Luo, Bielicke, Jun, Chlipala, arXiv:2604.22041, 2026, and
  Zhang's MIT thesis 2025; from the abstracts): d-separation is equivalent to a
  semantic separation property; no do-calculus, no identification.
- **Shpitser** ("When does the ID algorithm fail?", arXiv:2307.03750, 2023): Corollary 3 of the AAAI 2006 paper is false as stated, and ID fails iff there is a hedge for `p(Y | do(a))` itself (Proposition 1), the form of hedge used here; this is a different issue from the proof gap in `notes/tails-gap.md`.
- **Statlib** — ongoing discussion at leanprover.zulipchat.com (#Statlib) of a
  unified Lean library for causal inference and potential outcomes.
