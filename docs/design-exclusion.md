# Design note: the exclusion restriction and the graph (unit X1)

*10 December 2026, after v4.417. A question raised on the Lean Zulip: the exclusion
restriction of instrumental variables is stated in potential outcomes, `Y(z, a) = Y(z', a)`;
which condition on the graph is it? A theorem that relates the two is a test that the
library's counterfactuals mean what the potential-outcome literature means by them.*

Marks: **[proved]** is a Lean theorem (file and name given); **[argued]** is an argument on
paper in this note; **[checked]** is an exhaustive check in
`verification/exclusion_checks.py`.

## 1. Setting

The counterfactual layer of phase 4 (`Ctf/Model`). `G` is a finite DAG on observed and
latent vertices, and a model (`SCM`) gives each vertex an independent law on its response
functions. A *unit* `r` (`Profile`) is one response function per vertex, and `eval r x Y` is
the potential response `Y_x(r)`. `Z` and `Y` are vertices, and `A` is a set of vertices with
`Z ∉ A`. The intervention `do(Z = z, A = a)` is written `(z, a)`.

The owner's setting also has `Y ∉ A`, `Y ≠ Z`, every vertex of `Z, A, Y` observed and every
latent a root. The theorem needs none of these:
* if `Y ∈ A`, every path to `Y` passes through `A` and `Y_{z,a} = a_Y`: both sides hold;
* if `Y = Z`, the path of length 0 avoids `A` and `Y_{z,a} = z`: both sides fail;
* a latent on a directed path from `Z` to `Y` counts as any other vertex. With root latents
  there is none, since no edge enters a latent.

**The path condition**, `PathThrough G A Z Y`: every directed path in `G` from `Z` to `Y`
contains a vertex of `A`. Equivalently, `Z` is not an ancestor of `Y` in `G_{Ā}`, the graph
without the edges into `A`. [proved: `pathThrough_iff`; computable, `pathThrough_iff_ancSet`]

**Unit-level exclusion** in the unit `r`, `UnitExcl A Z Y r`: for all `z`, `z'`, `a`,
`Y_{z,a}(r) = Y_{z',a}(r)`.

## 2. The theorem

**Soundness.** If every directed path from `Z` to `Y` passes through `A`, unit-level exclusion
holds in every unit, so in every model on `G`. [proved: `unitExcl_of_pathThrough`]

*Proof.* Let `S` be the set of vertices that `Z` does not reach in `G_{Ā}`. If `u ∈ S` is not
intervened on, then `u ∉ A`, so every parent of `u` is in `S`: otherwise `Z` would reach the
parent in `G_{Ā}`, and then `u`. `Z ∉ S`, so the two interventions agree on `S`. By locality
(`eval_local_cut`) the potential responses agree on `S`, and `Y ∈ S`. ∎

**Completeness.** Let some directed path from `Z` to `Y` avoid `A`. For every family of value
sets with at least two values at each vertex, binary ones included:
1. there is a model on `G`, and values `z`, `z'`, `a`, with `P(Y_{z,a} ≠ Y_{z',a}) = 1`;
   [proved: `pr_orSCM_ne`]
2. there is a model on `G` with a positive observed law, and values with
   `P(Y_{z,a} ≠ Y_{z',a}) > 0`. In the same model `P(y | do(z, a)) ≠ P(y | do(z', a))` for
   some `y`. [proved: `exists_model_of_path`]

*Proof.* Choose two values `0_v ≠ 1_v` at each vertex. In the **OR model** every vertex, with
probability one, takes `1_v` if some parent has its value `1`, and `0_v` otherwise. Let
`a = 0`.
* Under `z = 0` every vertex is `0`, by induction on the rank.
* Under `z = 1` every vertex that `Z` reaches in `G_{Ā}` is `1`, by induction on the path:
  a vertex of the path after `Z` is not in `A` and has a parent with value `1`.

So `Y_{0,0} = 0` and `Y_{1,0} = 1`, which is (1). For (2), take lemma N's noise
(`Ctf/NoiseTransfer`): with probability `ε` an observed vertex uses a uniformly random
response function. The observed law is positive for every `ε > 0`
(`marginal_noisy_ne_zero`). As `ε → 0` every probability converges to its value in the OR
model (`tendsto_pr_noisyN`), so for small `ε` the probability of `Y_{z,a} ≠ Y_{z',a}` is
still positive and the two effects still differ. ∎

The proof does not choose a path, and uses no property of the latents.

## 3. Corollary: six equivalent statements

For `Z ∉ A` and value sets with at least two values at each vertex, these are equivalent
[proved: `exclusion_tfae`]:

1. **path:** every directed path from `Z` to `Y` passes through `A`;
2. **unit level:** `Y_{z,a}(r) = Y_{z',a}(r)` in every unit;
3. **probability one:** `P(Y_{z,a} = Y_{z',a}) = 1` in every model;
4. the same in every model with a positive observed law;
5. **distribution level:** `P(y | do(z, a)) = P(y | do(a))` in every model;
6. the same in every model with a positive observed law.

**In one fixed model** the three kinds of statement differ in strength:
* unit level implies probability one (for that model) and the distribution level.
  [proved: `pr_eq_one_of_unitExcl`, `do_eq_of_unitExcl`; the second by composition,
  `Y_a(r) = Y_{Z_a(r), a}(r)`]
* The distribution level does not imply probability one. In `Examples.Ctf.mB`, `Z → Y` with
  `Y = Z xor ε` and `ε` a fair coin, and `A = ∅`: `Y` is a fair coin under every intervention
  on `Z`, but `Y_0 ≠ Y_1` in every unit of positive weight. [argued, from
  `Examples.Ctf.toCM_mA_eq_mB` and `prob_mB_pns_ne_zero`, both proved]

So the equivalence of 3 and 5 is about all models on `G`. A model in which an effect of `Z`
cancels in distribution satisfies 5's equation and violates exclusion.

**Relation to rule 3.** The distribution-level statement is rule 3 with `X := A`, `Z := {Z}`,
`W := ∅`. Its side condition is `(Y ⊥ Z | A)` in `G_{Ā Z̄}`, and here it is the path condition:
[proved: `dsep_rule3_iff`]
* No edge enters `A` or `Z` in `G_{Ā Z̄}`. So a vertex with a parent there is neither in `A`
  nor an ancestor of `A`.
* A walk open given `A` therefore has no collider. Its end at `Z` is the tail of an edge, so
  the walk is a directed path from `Z` to `Y` that avoids `A`.

**Do the existing rule 3 results already give the distribution-level equivalence?** Yes, 1 ⟺ 5
with "every model" read as `Completeness.rule3_iff` reads it: all models whose value sets are
`Fin (k + 1) → Bool`, for every `k`. `dsep_rule3_iff` [proved] turns the condition of
`rule3_iff` [proved] into the path condition. The equation of `rule3_iff` is the product form
`P_{a,z}(y, a) · P_a(a) = P_a(y, a) · P_{a,z}(a)`, and `P_a(a) = P_{a,z}(a) = 1` [argued; not
written in Lean, since the corollary has a direct proof]. They also give the completeness
of unit-level exclusion for those value sets: a model that violates 5 violates 2, by the
implication above. [argued] They do not give:
* a counter-model with *given* value sets, binary ones in particular (the chain models need
  `k` bits per vertex);
* a *positive* observed law (4 and 6; the chain models are partly deterministic);
* unit-level soundness, 1 ⟹ 2, which no statement about kernels can give.

So the corollary is proved from the OR model directly.

## 4. Against the references

**Read for this note:**
* **AIR96:** Angrist, Imbens and Rubin, *JASA* 91 (1996), 444–455.
* **GP97:** Galles and Pearl, "Axioms of causal relevance", *Artificial Intelligence* 97
  (1997), 9–43.
* **Pearl09s:** Pearl, "Causal inference in statistics: an overview", *Statistics Surveys* 3
  (2009), 96–146.

**Not read:** chapter 7 of Pearl's *Causality* (2009), of which I found no copy. Its exclusion
rule is quoted from Pearl09s, which cites p. 232 of the book (first edition) for it. The
owner may want to check section 7.3 of the book against this section.

**GP97 has the theorem, up to details.** Their path interception (Def. 10, p. 24) is
`PathThrough`, for sets `X` and `Y`. Their Theorem 11 (p. 24) says that in a *stable* model
(one whose irrelevances hold in every model with the same arguments of the functions) `X` is
probabilistically irrelevant to `Y` given `Z` iff `Z` intercepts all directed paths. Its proof
shows `Y_{xz}(u) = Y_z(u)` in one direction, and changes the functions on the path to
disjunctions in the other: the OR model. So the theorem is not new. What this unit adds is a
machine-checked proof, the equivalence of the versions, a positive law, and every family of
value sets.

| Source | Their statement | Difference from ours |
|---|---|---|
| AIR96, Assumption 3 (p. 447) | `Y(Z, D) = Y(Z', D)` for all `Z, Z'` and all `D` | `Z`, `D` are vectors over a finite population; with SUTVA (Assumption 1) it is `Y_i(1, d) = Y_i(0, d)` for every person `i`. That is ours with `A = {D}`, both binary. No graph, and no model over which to quantify. A unit in the library is a response function per vertex, so SUTVA is built in. |
| Pearl09s, eq. (41) (p. 131) | `Y_{pa_Y} = Y_{pa_Y, s}` for every set `S` of endogenous variables disjoint from `PA_Y` | Every parent of `Y` is held fixed, and `S` may be a set. Ours with `A = PA_Y`, one vertex in place of `S`, and exclusion read as "adding `do(z)` changes nothing" (equivalent by composition). For a general `A` it is a theorem, not a reading of the missing arrows. |
| Pearl09s, p. 128 | `Y_{xz} = Y_x` | The same reading, with `A = {X}`. |
| GP97, Def. 13 (p. 26) | `Y_{xzw}(u) = Y_{x'zw}(u)` for all `u` **and every further set `W`** | Stronger in one model: their Figure 8 has `Y_x = Y_{x'}` but not `Y_{xw} = Y_{x'w}`. The same when quantified over all models on `G`, since a set that contains an intercepting set intercepts. [argued] |
| GP97, Def. 7 and Theorem 11 | probabilistic irrelevance, in stable models | Stability is a quantifier over all models on the graph, which is how 5 is stated. |

Two remarks for readers from the IV side.
* **Exclusion says nothing about confounding.** A latent common cause of `Z` and `Y` does not
  violate it. The graphical criterion for an instrument, `(Z ⊥ Y)` in `G_{X̄}`, contains both
  exclusion and the absence of open confounding paths; the path condition is the first part
  alone. AIR96 separate the two in the same way (p. 448).
* **The restriction to all models on `G` matters.** Exclusion can hold in one model although
  the graph has a path (an arrow whose function ignores its argument). The theorem says when
  the *graph* guarantees it.

## 5. Lean

`Ctf/Exclusion.lean`, estimated at 300 lines before it was written; it has 444, with another
75 in `Examples/Exclusion.lean`. Standard axioms only, and no new `Derives` constructor.

| Part | Lines, estimated | Lines |
|---|---|---|
| docstring, the path condition | 90 | 110 |
| exclusion in a unit, soundness | 30 | 46 |
| the OR model | 90, with the next row's completeness | 70 |
| laws under `do`; completeness with a positive law, `exclusion_tfae` | 60 | 159 |
| rule 3's side condition | 50 | 59 |

**Sanity theorems** (`Examples/Exclusion.lean`, by `decide` through
`pathThrough_iff_ancSet`), with `A = {D}`: exclusion holds in every unit on the IV graph
(`iv_unitExcl`) and with a confounded instrument (`conf_unitExcl`), and fails for binary
values with a direct edge `Z → Y` (`direct_not_unitExcl`).

## 6. Cross-check

`verification/exclusion_checks.py` compares the path condition with an exact search for a
binary unit that violates exclusion. The search reads no path: it goes through the two worlds
`(z, a)` and `(z', a)` in topological order. A response function is read at no more than two
arguments, so a vertex whose arguments agree in both worlds gets one value, and otherwise two
free ones. Every unit gives such a pair of worlds, and every such pair comes from a unit, so
the search is exact. The results are in section 7.

## 7. Results of the cross-check

`verification/exclusion_checks_output.txt`: **no disagreement**, in 44 seconds. It runs in
`.github/workflows/cross-check.yml`, on every tag.

| | Graphs | Cases `(Z, A, Y)` | Both hold | Both fail |
|---|---|---|---|---|
| Part A: every labelled DAG, every unit; 2 vertices | 3 | 6 | 4 | 2 |
| 3 vertices | 25 | 300 | 198 | 102 |
| 4 vertices | 543 | 26 064 | 17 052 | 9 012 |
| Part B: root latents, up to renaming; 2 observed vertices | 4 | 8 | 6 | 2 |
| 3 observed vertices | 72 | 864 | 639 | 225 |
| 4 observed vertices | 7 296 | 350 208 | 255 474 | 94 734 |

* **Part A** decides exclusion by the definition: it goes through every unit. The search of
  section 6 is run beside it and agrees.
* **Part B** takes the observed DAGs up to renaming, and for the latents every family of child
  sets of size two or more with none inside another. Those represent every DAG with root
  latents: a latent with one child is part of that child's response function, and a latent
  whose child set lies inside another's can be merged into it. [argued]
* **Part C** (3 172 cases, exact fractions, no latents): in the noisy OR model
  `P(Y = 1 | do(z, a))` differs for `z = 0, 1` whenever a path avoids `A`; otherwise
  `P(y | do(z, a)) = P(y | do(a))` in it and in a random positive model. Rule 3's side
  condition agrees with the path condition in every case.
* **Control.** Two wrong conditions are caught: "`Z` is not an ancestor of `Y`" in 6 963 cases
  of part B, and the instrument criterion (`Z` and `Y` d-separated by `A` in `G_{Ā}`) in
  210 785. In every one of the latter, exclusion holds and the criterion does not: it is
  strictly stronger.
