# Design note: phase 4, counterfactuals

*4 December 2026, after the phase-3b freeze at v4.344. Phase 4 of `docs/roadmap.md`. The
note covers six items, as the owner asked:*

1. *the model: structural models with deterministic functions, and how they relate to
   `CausalModel`, A8's `respTypes`, `respSCM` and Causalean's `SCM`; which counterfactual
   statements do not depend on the choice of structural model for given kernels;*
2. *the semantics: potential outcomes, joint counterfactuals across worlds, and the
   Galles–Pearl axioms proved from the semantics;*
3. *twin networks and counterfactual graphs (`make-cg`), and what is proved about them;*
4. *ID\* and IDC\*, soundness and completeness, with a close reading of the completeness
   proofs;*
5. *nested counterfactuals (Correa, Lee and Bareinboim), and whether they belong here;*
6. *how this fits Causalean.*

*Each item gives definitions, target theorems as Lean sketches, sanity theorems, units
with sizes, and risks, largest first. Then come what is essential and in which order, all
units in one table, the questions for the owner, and the freeze plan. No Lean has been
written for this note.*

Sizes: S is up to about 150 lines of Lean, M is 150 to 400, and L is more than 400.

## 0. Sources, marking and checks

**Primary sources.** I read each one myself, as text extracted from the PDF or, where
available, as LaTeX. The SHA-256 prefixes identify the copies I read; all were downloaded
on 4 December 2026.

| key | source | copy read | SHA-256 prefix |
|---|---|---|---|
| **SP08** | I. Shpitser and J. Pearl, "Complete identification methods for the causal hierarchy", *JMLR* 9 (2008) 1941–1979 | PDF from jmlr.org, text extracted | `07579e765c025044` |
| **SP07** | I. Shpitser and J. Pearl, "What counterfactuals can be tested", *UAI 2007* | PDF, text extracted | `899d3189444298d1` |
| **GP98** | D. Galles and J. Pearl, "An axiomatic characterization of causal counterfactuals", *Foundations of Science* 3 (1998); UCLA report R-250 | `R250.pdf` from ftp.cs.ucla.edu; a scan, read as page images (its text layer is garbled) | `7e44334989f4d25a` |
| **CLB21** | J. Correa, S. Lee and E. Bareinboim, "Nested counterfactual identification from arbitrary surrogate experiments", *NeurIPS 2021*; arXiv 2107.03190 | the arXiv LaTeX `main.tex` (main text), and the full report R-79 from causalai.net (main text plus appendices A–F, revised March 2025), text extracted | tar `60d5a01e16093175`, `main.tex` `e6b46c72ca22dd3b`, R-79 `bb83cda13f060923` |

**Secondary sources**, used for one point each:
* **T22**: S. Tikka, "Identifying counterfactual queries with the R package cfid",
  arXiv 2210.14745, LaTeX `tikka.tex` (tar `e3c789ed62c52313`). It is an implementation
  of ID\* and IDC\* and says where the published ID\* needs a step that is not written down.
* **Causalean** at `a7085d8`, the commit the bridge note read (`docs/design-bridge.md`),
  and the fork `~/CausalSmith`, branch `id-completeness` at `0253111f`, for `respSCM`.

I did not read Halpern's axiomatization (GP98 cites a suggestion of his for its
completeness proof), Avin, Shpitser and Pearl (2005) on the parallel-worlds graph, or Lee,
Correa and Bareinboim (2019) on gID and thickets. What this note says about them comes
from the sources above.

**Results are cited by source and number**, for example SP08 Thm 31 or CLB21 Lemma 5. The
two papers by Shpitser and Pearl number the same results differently:

| SP07 | SP08 |
|---|---|
| Lemma 2 (merging) | Lemma 24 |
| Lemma 6 (agreement on P\* by c-components) | Lemma 43 |
| Lemma 9 (contraction) | Lemma 30 |
| Lemma 10 (downward extension) | Lemma 29 |

**Marks**, as in phases 3 and 3b.
* **[source]** means read in the source, with the number. Text in quotation marks is
  verbatim, except that formulas extracted from PDFs are written in plain text and
  ligatures are restored.
* **[checked]** means tested numerically by the script below.
* **[analysis]** means my own argument, given in the note but not checked by Lean.
* **[guess]** means an estimate or an expectation, with no argument.

All Lean in this note is a sketch: it has not been compiled, and the names are proposals.

### The checks behind [checked]

`verification/phase4_checks.py`, committed with this note together with its output,
`verification/phase4_checks_output.txt`. It runs in about 40 seconds:
`python3 verification/phase4_checks.py` (seed 20261204).

**The models.** All arithmetic is exact (`fractions.Fraction`). A model is a finite SCM on
an ADMG over vertices `0..n−1` in topological order, with `n` from 3 to 4 and binary
observed values. Each vertex `v` has:
* a private noise `ε_v` with 3 values;
* a shared latent `U_e` with 2 values for each bidirected edge `e` at `v`;
* a random function table.

Random graphs have each directed edge with probability 1/2 and each bidirected edge with
probability 0.35. Random queries have 1 to 3 events, each with 0 to 2 subscript
variables.

**The algorithms implemented:**
* `make-cg`, following SP08 Fig. 10, by union–find over copies (vertex, world). Two copies
  merge when every parent pair is one node or has the same known value. A known value is
  fixed by a subscript or observed in γ.
* ID\* with its readings made explicit (item 4): with or without subscript minimization,
  and with the line-6 subscript read literally or as the parents' values.
* `ctfID`, the algorithm of CLB21 specialised to P\*: Lemma 2, Theorem 1, Theorem 2 and
  Theorem 3, with Def. 6 as the failure test.
* IDC\* with the two readings of line 4.
* The direct value `P(γ) = Σ_{u ⊨ γ} P(u)`, computed by enumerating the noise.

**The results:**
* **D1. Kernels do not determine counterfactuals.** Take `X → Y`, binary, with two
  models:
  * in A, `Y = ε_Y`;
  * in B, `Y = X xor ε_Y`;
  * with `ε_Y` uniform in both.

  Both have `P(Y = 1 | do(X = x)) = 1/2` for both `x`, so the same kernels. The
  probability of necessity and sufficiency `P(y_x, y'_{x'})` is `0` in A and `1/2` in B.
* **D2. Galles–Pearl, pointwise.** 40 random models, up to 60 noise values each, every
  intervention on at most 2 variables. Composition and effectiveness are tested at every
  vertex. Reversibility is tested in 271 512 instances, with `Y ≠ W` outside `X`. No
  failure.
* **D3. Invariance under the coupling.** 2 400 queries on 400 random models. Each query
  is computed under three couplings of the same kernels:
  * *orig*: the model's own coupling;
  * *indep*: the response functions at different parent values are independent, which is
    A8's `respLaw`;
  * *como*: comonotone (binary).

  The criterion of item 1 is "every vertex has at most one non-fixed node in the
  counterfactual graph".
  * When the criterion holds (2 132 cases), the three values are equal every time.
  * When it fails (268 cases), they differ in 201.
* **D4. `make-cg` merges.** 1 701 merged nodes, each tested on every noise value where γ
  holds. All the merged copies take one value. No failure.
* **D5. ID\* against `ctfID`.** On the 2 400 queries:
  * 2 060 are identified and 340 fail, with the same decision every time;
  * every identified value equals the direct `P(γ)`;
  * ID\* *without* subscript minimization fails on 72 identifiable queries;
  * the literal line-6 subscript `v(G′) ∖ s_i` assigns two values to one variable in 241
    queries (ill-formed), 81 of them identifiable;
  * no identified query violates the D3 criterion;
  * of the 340 failures, 201 already have a change of coupling alone that changes `P(γ)`,
    which witnesses non-identifiability.
  * **D5a, D5b**: the two instances of G1 and G2 in item 4, with their values.
* **D6. IDC\*, four readings of line 4.** 972 conditional queries with `P(δ) > 0`:

  | reading of line 4 | wrong values | FAIL |
  |---|---|---|
  | as printed: `(Y_x ⊥ γ′)` with no conditioning set, γ′ re-subscripted, δ′ not | 10 | 254 |
  | as printed, with δ′ also re-subscripted | 12 | 244 |
  | conditioning on `δ′ ∖ {y_x}`, δ′ not re-subscripted | 1 | 260 |
  | conditioning on `δ′ ∖ {y_x}`, δ′ re-subscripted (**the repair**) | **0** | 241 |

  * The order in which line 4 picks `y_x` never changed the answer (972 queries, 4 random
    orders).
  * Two small hand-built cases are given in item 4: `Z ↔ C ↔ Y` (D6a) and
    `D → Z → Y` (D6b).
* **D7. SP08 Lemma 28 (the zig-zag), with its parity models.** For `k` = 0, 1, 2
  intermediate vertices, with and without flip noise of 1/10 that makes P\* positive:
  * the two models agree on every `P_x(v ∖ x)`;
  * they differ on `P(y_x, w_1, …, w_k, z_{x'})` for some values.

## 1. The model

### What the sources say [source]

* GP98 Def. 2 and Def. 4–5:
  * **submodel**: "M_x = ⟨U, V, F_x⟩, F_x = {f_i : V_i ∉ X} ∪ {X = x}";
  * **potential response**: "Y_x(u)", the solution for Y in M_x;
  * **counterfactual**: "Y_x(u)" read as "the value Y would have had, had X been x".

  Probabilities come from a distribution `P(u)` (Eqs. 3–6).
* SP08 Def. 1 is a probabilistic causal model `M = ⟨U, V, F, P(u)⟩`. SP08 restricts to
  models where "P(u) = ∏ P(u_i), and each U_i ∈ U is used in at most two functions in F"
  and the graph is acyclic: "Models in which these two assumptions hold are called
  recursive semi-Markovian".
* SP08 and CLB21 Eq. (1): "P(Y_* = y_*) = Σ_{u | Y_*(u) = y_*} P(u)".
* SP08: the experiments are "P∗ … formally defined as {P_x | x is any set of value
  assignments to X ⊆ V}".

### Kernels do not determine counterfactuals [checked: D1]

A `CausalModel` gives each vertex `v` a kernel `P(v | pa)`, one law for each parent value.
A structural model gives one random response function `r_v : (parent values) → α v`, with
a *joint* law over all parent values. The kernel is the marginal of that law at each
parent value. Many joint laws, *couplings*, have the same marginals. A single-world query
`P_x(y)` reads each `r_v` at one argument per unit, so it sees only marginals. A
cross-world query can read one `r_v` at two arguments, so it sees the coupling. D1 shows
this on two vertices.

### The choice: response-function SCMs on the library's DAGs [analysis]

**The proposal.**
* The model is a `DAG V`, latents included, as everywhere in this library.
* Each vertex `v` has a law `resp v : PMF (PaVal G α v → α v)` on its response functions.
* The units are the profiles `r : ∀ v, PaVal G α v → α v`, with weight `∏ v, resp v (r v)`.
* A latent is an ordinary vertex with its own response function. A latent with parents is
  allowed.

This is the canonical form of Balke and Pearl. Any finite SCM in which every vertex has a
private noise, independent of the others, maps to it pointwise: `r_v := f_v(·, ε_v)`.
Every potential response and every joint counterfactual law is preserved [analysis: one
induction on rank]. SP08's shared `U_i`, "used in at most two functions", are latents
that are roots with two children here, as in the canonical DAG of an ADMG. So SP08's
semi-Markovian models are exactly the response-function SCMs on the canonical DAG whose
latents are roots.

**Why not a general noise space.** The library's value types are finite (`CausalModel.fin`),
so the profiles form a finite type and `P(γ)` is a finite sum. Nothing needs measure
theory, and the counterfactual law of any finite SCM is the law of one of these models.
Phase 6 (continuous variables) is the place for measures, with Causalean.

**The relation to the existing models:**
* **`CausalModel`.** The forgetful map `toCM` keeps the marginals:
  `kernel v pa := (resp v).map (· pa)`. Every `CausalModel` has a preimage: `ofCM`, with
  independent coupling. This is exactly the construction of A8's `respLaw`
  (`ADMG/Represent.lean`), a `PMF.ofFintype` of `∏ π, kernel (π) (ε π)`.
* **A8, `respTypes`.** A8 gives each *latent* `u` the value type
  `RIn → α u`, a response function, with law `respLaw` (independent coupling), and keeps
  the observed vertices as kernels. So `represent M` is a halfway house. Its latents are
  structural, its observed vertices are not. A8's equalities are equalities of
  interventional laws, which hold for every coupling. For counterfactuals, phase 4 needs a
  pointwise analogue of A8 (below), not A8 itself.
* **`respSCM`** (the fork, `Causalean/SCM/ID/DiscreteID/Completeness/RespModel.lean`)
  [read]. It turns a model of this library on `G.toPearlDAG` into a Causalean `SCM`:
  * it needs `hlat`, "every observed node has a latent parent";
  * each observed `n` picks a latent parent `latPar n`;
  * that latent's value type becomes `RespΩ = α n × RespFns`, a value with the response
    functions of the observed children that picked it;
  * the law is a product of kernels, `respWeight`.

  So it is the independent coupling again, built to reach Causalean's form, in which only
  latent roots are random. It serves the bridge of interventional statements. It does not
  fix a coupling a user could have meant.
* **Causalean's `SCM`** [read: `Causalean/SCM/Model/SCM.lean`]. It extends `SWIGGraph N`,
  with:
  * a deterministic, measurable `structFun` for each observed node;
  * a `latentDist`, a probability measure on each latent root.

  A response-function SCM is a Causalean `SCM` with one extra latent root `ε_v` per vertex
  [analysis]:
  * `ε_v` has the law `resp v`;
  * `structFun v (pa, ε_v) := ε_v pa`.

  The map is direct. It needs no `hlat`, because the private latent is added rather than
  borrowed.

### Which statements do not depend on the choice of structural model

The question is which counterfactual statements are the same for every structural model
with given kernels, i.e. invariant under every coupling.

* **Single-world statements: always [analysis; Lean target `prob_world`].** If every event
  of γ has the same subscript `x`, then `P(γ) = P_x(·)`, which `toCM` determines. These are
  the statements of phases 0 to 3. They stay true, unchanged, of every structural model.
* **The structural criterion [checked: D3; analysis for sufficiency].** `P(γ)` is
  invariant if, in the counterfactual graph of γ (item 3), every vertex has at most one
  *non-fixed* node.

  The argument: in the ancestral set, each vertex's response function is then read at
  one argument per unit, and the arguments are themselves functions of other vertices'
  responses. Summing out vertex by vertex in topological order, each step integrates one
  `r_v` at one point, which uses only the marginal.

  The cases:
  * the criterion holds for all single-world queries;
  * it holds for the zig-zag `P(y_x, w, z_{x'})`, two different vertices, each with one
    copy;
  * it fails for the probability of necessity and sufficiency `P(y_x, y'_{x'})`, which
    has two copies of `Y`.
* **Necessity of the criterion: [guess] yes for generic models, not for every model.** In
  D3 the three couplings differ in 201 of the 268 cases where the criterion fails. The
  other 67 may need a fourth coupling, or be degenerate (a zero query, a deterministic
  kernel). Phase 4 does not need the converse.
* **Identifiability and invariance [analysis].**
  * Identifiable from P\* implies invariant: P\* is a function of the kernels.
  * The converse fails: the zig-zag is invariant but not identifiable (SP08 Lemma 28;
    D7). The parity models of D7 have *different kernels* with the same P\* restricted to
    the observed vertices, so they differ in the latents' laws, not in the coupling.
  * D5 found no identifiable query that violates the criterion. The reason: two non-fixed
    copies of one vertex lie in one c-component (they share `ε_v`) with different parent
    values. That is CLB21 Def. 6 (ii), so the query is not identifiable [analysis].
  * So, among the queries the criterion covers: identifiable ⊂ invariant, and both
    inclusions are strict.

This answers the owner's question in one sentence. **A counterfactual statement is
meaningful for a `CausalModel` alone exactly when its value does not depend on the
coupling. Every identifiable one is, every single-world one is, the zig-zag is, and
`P(y_x, y'_{x'})` is not.** Phase 4 states its theorems for structural models, so the
question never arises inside them. The invariance theorem is an optional unit.

### Latents with parents: counterfactual versions of A4 and A8 [analysis]

ID\* and `ctfID` are stated on ADMGs, so on the canonical DAG whose latents are roots,
that is on `exo G U`. The library allows latents with parents. Phase 1 (A4, `exo_embed`)
and phase 3b (A8, `exo_represent`) carried interventional statements across. Phase 4
needs the same two directions for counterfactual laws:
* **A8\* (forward).** A structural model on `G` gives one on `exo G U` with the same
  potential responses for every observed intervention, *pointwise*.
  * A latent `u` of `exo G U` is a root whose value is the response function `r_u` of
    `G`.
  * An observed `v` evaluates its latent parents' response functions through `evalL`, as
    A8 does.

  Pointwise statements have no coupling to preserve, so this is easier than A8 itself.
  The infinite-type counterexample to A8 does not arise: the library's types are finite.
* **A4\* (backward).** Every structural model on `exo G U` is simulated, pointwise, by one
  on `G`. Take A4's `embed`: the latents carry the values they pass on. Its kernels are
  deterministic given the carried values and one private choice, so it is already a
  structural model. The proof is A4's argument, read pointwise.

### Definitions (`Ctf/Model.lean`)

```lean
namespace PearlDoCalculus.Ctf
variable {V : Type} [DecidableEq V] [Fintype V] (G : DAG V) (α : V → Type)

/-- The parent values of `v`: the argument of its response function. -/
abbrev PaVal (v : V) : Type := ∀ u : {u // u ∈ G.parents v}, α u.1

/-- A structural causal model in response-function form, latents included: a law on the
response functions of each vertex, independent across vertices. -/
structure SCM where
  fin : ∀ v, Fintype (α v)
  deq : ∀ v, DecidableEq (α v)
  resp : ∀ v, PMF (PaVal G α v → α v)

/-- A unit: one response function for each vertex. -/
abbrev Profile : Type := ∀ v, PaVal G α v → α v

/-- An intervention: a value for some of the vertices. -/
abbrev Interv : Type := ∀ v, Option (α v)

/-- **The potential response** `V_x(r)` of every vertex, by recursion on the rank. -/
def eval (r : Profile G α) (x : Interv α) (v : V) : α v :=
  match x v with
  | some a => a
  | none => r v (fun u => eval r x u.1)
termination_by G.rank v

/-- A counterfactual event `V_x = a`. -/
structure Atom where
  v : V
  x : Interv α
  val : α v

/-- **`P(γ)`**: the total weight of the units on which every event of `γ` holds. -/
noncomputable def prob (M : SCM G α) (γ : List (Atom α)) : ENNReal :=
  letI := M.fin; letI := M.deq
  ∑ r : Profile G α, if ∀ e ∈ γ, eval G r e.x e.v = e.val then ∏ v, M.resp v (r v) else 0

/-- The kernels of a structural model. -/
noncomputable def toCM (M : SCM G α) : G.CausalModel α
/-- The structural model with independent coupling (A8's `respLaw`, at every vertex). -/
noncomputable def ofCM (M : G.CausalModel α) : SCM G α
```

`Interv` as a partial function makes the merging of subscripts (`Function.update`, and a
union of compatible interventions) and decidable equality of worlds easy. A conversion
to the library's `(X : Finset V) (x : Assignment X)` connects it to `doModel`.

### Target theorems

```lean
theorem toCM_ofCM (M : G.CausalModel α) : (ofCM M).toCM = M

/-- Single-world events are interventional laws. -/
theorem prob_world (M : SCM G α) (X Y : Finset V) (hXY : Disjoint X Y)
    (x : Assignment (α := α) X) (y : Assignment (α := α) Y) :
    prob M (world x y) = (doModel M.toCM X x).marginal Y y

/-- Kernels do not determine counterfactuals (D1). -/
theorem kernels_not_determine :
    ∃ (M₁ M₂ : SCM twoG twoα), M₁.toCM = M₂.toCM ∧ prob M₁ pns ≠ prob M₂ pns

/-- A8*: forward, pointwise. -/
theorem exo_represent_ctf (M : SCM G α) :
    ∃ M' : SCM (exo G U) (respTypes G U α),
      ∀ γ, (∀ e ∈ γ, e.v ∉ U ∧ ∀ w ∈ U, e.x w = none) → prob M' (wrapγ γ) = prob M γ

/-- A4*: backward, pointwise. -/
theorem exo_embed_ctf (M : SCM (exo G U) α) :
    ∃ M' : SCM G (embedTypes G U α), ∀ γ, (observed events) → prob M' (wrapγ γ) = prob M γ
```

Optional: `prob_invariant_of_single` (the criterion), and `prob_eq_of_coupling` (a
statement over all couplings with the same `toCM`).

### Sanity theorems

* `kernels_not_determine`, by computation with `1/2` weights.
* `prob_world` on the front-door graph: `P(Y_x = y)` equals the front-door formula's value,
  through `doModel` and the existing `FrontDoor` theorem.
* `toCM_ofCM` on a two-vertex example by `decide` on the weights' support.

### Units

| unit | content | size |
|---|---|---|
| M1 | `Ctf/Model.lean`: `SCM`, `Profile`, `Interv`, `eval`, `Atom`, `prob`, `toCM`, `ofCM`, `toCM_ofCM`, `prob_world` | M–L |
| M2 | `Ctf/Exo.lean`: A8\* and A4\* pointwise, and the relabelling of queries | L |

### Risks, largest first

1. **`prob_world`** needs the potential responses at one world to have the joint law of
   `doModel`'s `fullJoint`. The library builds `fullJoint` rank by rank with
   `verticesUpTo`. The proof sums the profile weights rank by rank in the same order:
   bookkeeping, as in `fullJoint_do_embed` [guess: 300–500 lines]. It is the one place
   where the new semantics meets the old, so it must be right.
2. **A4\*.** A4's `embed` is a long construction (`ADMG/Embed.lean`). The pointwise
   version should reuse its `carry` and `readPa`, but the proof is new [guess: L].
3. **Universe and `Fintype` plumbing.** `Profile` is a dependent function type over
   dependent function types. `letI := M.fin` everywhere, as the library already does.

## 2. Semantics: potential outcomes, joint counterfactuals, the Galles–Pearl axioms

### What the source says [source: GP98, read from the page images]

* GP98 Property 1 (composition): "W_x(u) = w ⟹ Y_{xw}(u) = Y_x(u)", for single variables
  `Y` and `W`.
* GP98 Def. 7, the null action: "Y_∅(u) ≐ Y(u)". GP98 Corollary 1 (consistency):
  "X(u) = x ⟹ Y(u) = Y_x(u)".
* GP98 Property 2 (effectiveness): "X_{xw}(u) = x".
* GP98 Property 3 (reversibility): "(Y_{xw}(u) = y) & (W_{xy}(u) = w) ⟹ Y_x(u) = y".
* GP98 Theorems 1–3: each property holds in every causal model.
* GP98 p. 11: "In recursive systems, reversibility follows directly from composition".
* GP98 abstract: composition and effectiveness are "sound and complete … when recursive
  (i.e., feedback-less) models are considered", and reversibility "holds in nonrecursive
  causal models but not in Lewis's closest-world semantics".
* GP98 Def. 8 is causal ordering. GP98 Theorem 4: "Composition, together with
  effectiveness, are complete for causally ordered systems, relative to conjunctions of
  counterfactual statements".
  * The proof uses Properties 4 and 5 (definiteness, uniqueness) and maximally consistent
    sets of formulas.
  * It credits the idea to Halpern.

### What the semantics is

**Potential outcomes.** These are `eval G r x v`, for a unit `r` and an intervention `x`.
"Worlds" are interventions.

**A joint counterfactual** is a list of events, possibly in different worlds, all read on
the *same* unit `r`. That is the whole content of "joint across several worlds": `prob`
sums the weight of the units on which every event holds. The twin network (item 3) is a
picture of this sum, not an extra assumption.

### The proofs [analysis]

* **Effectiveness** is the first clause of `eval`.
* **Composition** for sets is the substantial lemma. If `z` assigns to `Z` the values
  `eval r x` gives them, then `eval r (x ⊔ z) = eval r x`. It goes by induction on the
  rank: at a vertex in `Z` both sides are the value; outside, both apply `r v` to equal
  parent values. Property 1 is the case `Z = {W}`.
* **Consistency** (GP98 Cor. 1) is composition with `x = ∅`.
* **Exclusion.** If `w` is not an ancestor of `v` in the graph cut at `x`, then
  `eval r (x[w ↦ b]) v = eval r x v`. Induction on the rank.
* **Reversibility.** Take `y ≠ w`, both outside `x`. In a DAG, `w` is not an ancestor of
  `y`, or `y` is not an ancestor of `w`.
  * In the first case, `Y_{xw} = Y_x` by exclusion, so `Y_x = y`.
  * In the second case, `W_{xy} = W_x` by exclusion, so `W_x = w`. Composition then gives
    `Y_{xw} = Y_x`, so `Y_x = y`.

  This is GP98's remark on p. 11, made explicit. D2 tests reversibility in 271 512
  instances.
* **Probabilistic forms** follow by summing over units. Examples: `P(Y_x = y, X = x) =
  P(Y = y, X = x)`, and `P(X_{xw} = x) = 1`.

### Definitions (`Ctf/Axioms.lean`)

No new definitions beyond item 1. Possibly `Interv.union` (compatible merge) and
`Interv.ofAssignment`.

### Target theorems

```lean
theorem effectiveness (r : Profile G α) (x : Interv α) {v : V} {a : α v}
    (h : x v = some a) : eval G r x v = a

theorem composition (r : Profile G α) (x z : Interv α)
    (hz : ∀ v a, z v = some a → x v = none → eval G r x v = a)
    (hxz : ∀ v a b, x v = some a → z v = some b → a = b) :
    eval G r (x.union z) = eval G r x

theorem consistency (r : Profile G α) (x : Interv α)
    (h : ∀ v a, x v = some a → eval G r ∅ v = a) : eval G r x = eval G r ∅

theorem exclusion (r : Profile G α) (x : Interv α) {w v : V} (b : α w)
    (h : ¬ (cutInI G x).Reach w v) : eval G r (Function.update x w (some b)) v = eval G r x v

theorem reversibility (r : Profile G α) (x : Interv α) {y w : V} (hyw : y ≠ w)
    (hy : x y = none) (hw : x w = none) {c : α y} {b : α w}
    (h₁ : eval G r (Function.update x w (some b)) y = c)
    (h₂ : eval G r (Function.update x y (some c)) w = b) : eval G r x y = c
```

**Optional: GP98 Theorem 4** (completeness of composition and effectiveness for recursive
models, relative to conjunctions). In Lean this needs:
* a syntax of conjunctions of atoms `Y_x = y`;
* a derivability relation from the two axioms plus definiteness and uniqueness;
* a canonical model built from a maximally consistent set.

It is a logic development, independent of identification [guess: L, 600–1 000 lines]. I
recommend leaving it out of phase 4 (question 7).

### Sanity theorems

* D1's two models satisfy all five theorems (instances, by `decide` on `Bool` types).
* `P(Y_x = y | X = x) = P(Y = y | X = x)`, the probabilistic consistency rule, on `X → Y`.
* The bound `P(y_x, y'_{x'}) ≤ min(P_x(y), P_{x'}(y'))` (Tian–Pearl's upper bound), proved
  from the semantics. It is a cheap test that `prob` is a probability across worlds.

### Units

| unit | content | size |
|---|---|---|
| M3 | `Ctf/Axioms.lean`: effectiveness, composition (sets), consistency, exclusion, reversibility; probabilistic forms; sanity | M |

### Risks, largest first

1. **Composition for sets with overlapping interventions.** The statement must say what
   happens when `x` and `z` disagree. Causalean's `CompositionConsistency` uses disjoint
   regimes. I propose the same: disjoint domains, plus a corollary for compatible ones.
2. **Exclusion needs "ancestor in the graph cut at `x`"** as a decidable relation on the
   library's `DAG`. Phase 0 has `cutIn` and reachability; the glue is small.

## 3. Twin networks and counterfactual graphs

### What the sources say [source]

* **The parallel-worlds graph.** SP08 credits it to Avin, Shpitser and Pearl (2005). It
  has one copy of the observed graph for each world in γ, with shared latents. The twin
  network of Balke and Pearl is the case of two worlds.
* **SP08 Lemma 24** (merging): two nodes α, β are "the same random variable" in `M_x`
  with observations `z` if:
  * they have the same domain;
  * there is a bijection of parents with "the functional mechanisms … the same";
  * "for each γ ∈ Pa(α), either f(γ) = γ, or γ and f(γ) attain the same values (whether
    by observation or intervention)".

  Proof: "This follows from the fact that variables in a causal model are functionally
  determined from their parents."
* **SP08 Lemma 25** merges such a pair into one node ω, "which inherits all parents and
  the functional mechanism of α". Then "Mx, M′x agree on any distribution consistent with
  z being observed". Proof: "a direct consequence of Lemma 24."
* **SP08 make-cg (Fig. 10).** It builds the parallel-worlds graph, applies Lemmas 24 and
  25 "inductively" from the top, returns INCONSISTENT if a merge identifies two events
  with different values, and keeps only the ancestors of γ′. On the parents of a merged
  node: "we pick one of the parents arbitrarily to become the parent of the new node."
* **Soundness of make-cg.** SP08 Thm 26 outline: "The soundness of make-cg has already
  been established, which implies the soundness of line 4."
* **The counterfactual graph as a causal diagram.** SP08 Thm 26(b) proof: "the
  counterfactual graph is just a causal diagram for a model where some nodes share
  functions, so the same reasoning applies."
* **T22** fills in one detail: when merged copies have different parents, one fixed and
  one random, with the same value, "we simply omit the fixed version of the parent
  variable from the graph".

### What is actually proved in the sources [analysis]

**Lemma 24 is pointwise and correct.** If every pair of corresponding parents is equal on
the units where `z` holds, then the two nodes are equal there. D4 checks it, 1 701 merges.

**The step from Lemma 25 to "the cg is a causal diagram" is asserted, not proved.** Two
facts are needed:
1. The joint law of the cg's nodes, restricted to the units where the observed values
   hold, factorizes along the cg as a semi-Markovian model.
2. Hence d-separation in the cg implies conditional independence.

The second is what IDC\* line 4 uses. The first holds because each cg node is a function
of its cg parents and of its vertex's noise. Nodes of the same vertex share that noise:
it is the latent that SP08's bidirected edges between copies stand for. Merged nodes
whose parents differ only by known values are handled by Lemma 24 *on the event*, not
everywhere. So the cg is a causal diagram of a model *conditioned on* the values used in
merging.

This matters for IDC\*. There, a value used to merge is itself in δ, and the d-separation
test is done in a graph that already conditions on it. I found no wrong answer from this
in D6 once line 4 is repaired (item 4). But it is a place where the proof must be careful.

### The route for Lean [analysis]

Phase 4 needs the cg for two things:
* ID\* in its published form (item 4), as an algorithm on cg's;
* IDC\* line 4, a d-separation test in a cg.

**`ctfID` does not need the cg at all.** It works with the ancestral set of item 4 and the
c-components of the *observed* graph. So the graph object can be lean:
* **`makeCg`, computable.** Union–find over copies `(v, world)` with the merge rule above,
  restricted to ancestors of γ, returning the merged nodes, their parents, their known
  values, or `none` for INCONSISTENT.
* **`makeCg_sound` (Lemma 24 in the aggregate).** On every unit `r` where the events of γ
  hold, every copy in a merged node evaluates to the node's value. INCONSISTENT implies
  `prob M γ = 0`.
* **The twin model.** For a cg `H` without INCONSISTENT, a `CausalModel` on a DAG built
  from `H`:
  * the nodes of `H`;
  * one root latent per vertex with two or more non-fixed nodes, carrying the vertex's
    response function;
  * one root latent per bidirected edge of the ADMG used.

  Its joint law on the nodes equals the joint counterfactual law, `prob` of the
  corresponding events. Then the library's d-separation soundness (`DSeparation`,
  `dsepSet` ⇒ `CondIndep`) and do-calculus rule 2 (`DoCalculus`) apply to it directly.

  This is the formal content of "the counterfactual graph is just a causal diagram". With
  it, IDC\* line 4 is rule 2 in the twin model, and nothing new about d-separation is
  needed.

The fixed nodes of the cg become constants: a parent that is fixed is not a node of the
twin DAG, and its value is built into the child's kernel. This is T22's "omit the fixed
version", made precise.

### Definitions (`Ctf/Graph.lean`, `Ctf/Twin.lean`)

```lean
/-- A counterfactual graph: merged copies, their parents, and known values. -/
structure Cg (V : Type) where
  nodes : List (V × Interv₀)          -- representatives; Interv₀ is a symbolic world
  par   : (V × Interv₀) → List (V × Interv₀)
  known : (V × Interv₀) → Option ℕ    -- a label (item 4's symbolic values)

def makeCg (A : ADMG V) (γ : SymQuery V) : Option (Cg V)   -- none = INCONSISTENT

noncomputable def twin (M : SCM G α) (H : Cg V) (ι : Interp) : (twinDAG H).CausalModel β
```

### Target theorems

```lean
theorem makeCg_merge (M : SCM G α) (ι : Interp γ α) (r : Profile G α)
    (hγ : ∀ e ∈ γ.inst ι, eval G r e.x e.v = e.val) {H} (hH : makeCg A γ = some H)
    {c c'} (h : H.find c = H.find c') : eval G r c.world c.v = eval G r c'.world c'.v

theorem prob_eq_zero_of_inconsistent (hH : makeCg A γ = none) : prob M (γ.inst ι) = 0

theorem twin_joint (M : SCM G α) (hH : makeCg A γ = some H) :
    (twin M H ι).marginal H.nodes = jointOf M H ι

theorem twin_condIndep (hH : makeCg A γ = some H) (h : (twinDAG H).dsepSet X Y Z) :
    CondIndep (twin M H ι) X Y Z
```

### Sanity theorems

These are SP08's examples, as `decide` on the computable `makeCg`:
* Fig. 9, the query `P(y_x | x', z_d, d)`: the cg of SP08 Fig. 9(c);
* the w-graph `P(y_x, y'_{x'})` on `X → Y`: two `Y` nodes, no merge;
* the merge of `Z, Z_x, Z_d` in T22's run of the same example.

### Units

| unit | content | size |
|---|---|---|
| M6 | `Ctf/Graph.lean`: `makeCg` (computable), `makeCg_merge`, `prob_eq_zero_of_inconsistent`, SP08's examples | L |
| M9 | `Ctf/Twin.lean`: the twin model, `twin_joint`, d-separation and rule 2 transferred | L |

### Risks, largest first

1. **Parents of merged nodes.** SP08 picks "arbitrarily". The twin model needs a
   definite DAG. T22's rule (drop the fixed parent) and mine in the script (prefer a
   random parent) both give a DAG. The twin model's joint law is the same for any choice
   on the event. The d-separation statements may differ, because an edge from a random
   parent can open paths that an edge from a constant cannot. D6 used "prefer random" and
   found no wrong value once line 4 is repaired. [guess] that the choice does not change
   any IDC\* answer; if it does, the owner decides.
2. **Union–find in Lean with a termination proof.** Use a plain fixpoint over lists with
   a fuel bound of `n · #worlds`, as the library's computable checks do. Correctness is
   then about the result, not the procedure.
3. **The twin DAG is built from data**, so its `Fintype` vertex type is a subtype of a
   list. The library's `DAG` wants `rank`; a topological rank comes from the vertex rank
   in `G` plus the world index.

## 4. ID\* and IDC\*: soundness and completeness

### What the sources say [source]

**ID\*, SP08 Fig. 12** (SP07 Fig. 2 is the same except where noted):

```
function ID*(G, γ)
1 if γ = ∅, return 1
2 if (∃x_{x′..} ∈ γ), return 0
3 if (∃x_{x..} ∈ γ), return ID*(G, γ \ {x_{x..}})
4 (G′, γ′) = make-cg(G, γ)
5 if γ′ = INCONSISTENT, return 0
6 if C(G′) = {S1, ..., Sk},
    return Σ_{V(G′)\γ′} ∏_i ID*(G, s^i_{v(G′)\s^i})
7 if C(G′) = {S} then,
8   if (∃x, x′) s.t. x ≠ x′, x ∈ sub(S), x′ ∈ ev(S), throw FAIL
9   else, let x = ∪ sub(S); return P_x(var(S))
```

**IDC\*, SP08 Fig. 12:**

```
function IDC*(G, γ, δ)
1 if ID*(G, δ) = 0, return UNDEFINED
2 (G′, γ′ ∧ δ′) = make-cg(G, γ ∧ δ)
3 if γ′ ∧ δ′ = INCONSISTENT, return 0
4 if (∃y_x ∈ δ′) s.t. (Y_x ⊥⊥ γ′)_{G′_{y_x}}, return IDC*(G, γ′_{y_x}, δ′ \ {y_x})
5 else, let P′ = ID*(G, γ′ ∧ δ′). return P′/P′(δ)
```

**Soundness, SP08 Thm 26.**
* The main-text outline goes line by line: lines 2–3 "follow by the Axiom of
  Effectiveness", line 4 by make-cg, line 6 "using c-component factorization".
* Line 9 is SP08 Lemma 42. Its proof is a paragraph: "any variable in (Pa(S) \ S) ∩
  An(Y_w)_S is already in w, while any variable in (Pa(S) \ S) \ An(Y_w)_S can be added to
  the subscript of Y_w without changing the variable".
* IDC\* soundness, SP08 Thm 26(b), whole proof: "Theorem 20 shows how an operation similar
  to line 4 is sound by rule 2 of do-calculus … the counterfactual graph is just a causal
  diagram for a model where some nodes share functions, so the same reasoning applies.
  The rest is straightforward."

**Completeness, SP08 Thm 31.** "If ID\* or IDC\* fail, then the corresponding query is
not identifiable from P∗." Its ingredients:
* **Lemma 27**, the w-graph: proof "See Avin et al.".
* **Lemma 28**, the zig-zag: parity models, one page.
* **Lemma 29**, downward extension: add a child `W`. Its first case ends: "it is possible
  to set ε in such a way that if P1(…) ≠ P2(…), however minutely, then P1(W…) ≠ P2(W…)".
  Its second case is one sentence: "let |W| = ∏|Y^i|, and let P(W|Y^1,…,Y^n) be an
  invertible stochastic matrix. Our result follows."
* **Lemma 30**, contraction: merge two nodes into one, under four restrictions. Its proof
  is one paragraph over five rewriting conditions. It includes "P(δ, y_z | x_z) … Since
  this is not identifiable, then neither is P(δ, y_z, x_z)".
* **Thm 31(a)**, about a page. It assumes:
  * "Assume no other node in sub(S) affects S (effectively we delete all edges from
    parents of S to S except from X)";
  * "Assume S has no directed edges at all";
  * "If S is not a forest, we can simply disregard extra edges so effectively it is a
    forest";
  * "We can apply this step inductively".
* **Thm 31(b)**: "The difficult step is to show that after line 5 is reached, if P∗, G
  ⊬ P(γ, δ) then P∗, G ⊬ P(γ|δ)". After one constructed case: "In case 1 … The proof
  follows closely the one in Theorem 21. In case 2, we duplicate the nodes in G′ which
  lead from Y to δ′ … We obtain our result by applying Lemma 30."
* **SP08 Thm 32**, the graphical criterion: "P∗, G ⊬ P(γ) if and only if there exists a
  C-component S ⊆ An(γ′)_{Gγ} where some X ∈ Pa(S) is set to x while at the same time
  either X is also a parent of another node in S and is set to another value x′, or S
  contains a variable derived from X which is observed to be x′." Proof: "This follows
  from Theorem 31 and the construction of ID\*."

**CLB21's route** (the same problem with P\* replaced by any set of experiments). Its
steps:
* **Lemma 2** (interventional minimization): `Y_x = Y_z` where "Z = X ∩ An(Y)_{G_{\bar X}}".
* **Def. "ancestors of a counterfactual"**: `W_z` for "W ∈ An(Y)_{G_{\underline X}}" and
  "z = x ∩ An(W)_{G_{\bar X}}".
* **Def. ctf-factor**: "P(W_{1[pa_1]} = w_1, …, W_{l[pa_l]} = w_l)", each variable
  subscripted by exactly its parents.
* **Thm 1** (ancestral set factorization): an ancestral set's probability is a
  ctf-factor. Each variable's parents take their values from the subscript or from the
  other events.
* **Thm 2** (counterfactual factorization): a ctf-factor is the product of its
  restrictions to the c-components of `G[V(W_*)]`. Each factor is recovered from the
  whole by the ratio formula (Eq. 8).
* **Def. 6** (inconsistent ctf-factor): one c-component, and either "(i) there exist
  W_t ∈ W_*, Z ∈ T ∩ V(W_*) such that z ∈ t, z′ ∈ w_* and z ≠ z′", or "(ii) there exists
  W_{i[t_i]}, W_{j[t_j]} ∈ W_* and T ∈ T_i ∩ T_j such that t ∈ t_1, t′ ∈ t_2 and t ≠ t′".
* **Thm 3**: "A ctf-factor P(W_* = w) is identifiable from Z if and only if it is
  consistent. If consistent … P(W_* = w_*) is equal to P_{w′}(w)".
* **Lemma 1**: the sum over the non-query part of an ancestral ctf-factor is identifiable
  iff the factor is.
* **Corollary 1**: a non-identifiable component factor makes the whole factor
  non-identifiable.
* **Lemma 4**: domain enlargement, one parent bit at a time.
* **Lemma 5**: "Let P(W_* = w_*) be an inconsistent ctf-factor. Then, P(W_* = w_*) is not
  identifiable from P⋆." Explicit parity and ternary models, about three pages.
* **Thm 5** (CTFIDU completeness, unconditional). For P\* it needs only Thm 3, Lemma 5,
  Lemma 1 and Cor. 1. The IDENTIFY and thicket part handles experiments other than P\*.
* **Lemma 3 and Thm 6**, conditional queries. "P(Y_* = y_* | X_* = x_*)" reduces to the
  "ancestral components" that contain `Y_*`, and is "identifiable from Z if and only if"
  the reduced ctf-factor is.
* **Appendix F, gID\*.** ID\* rewritten in CLB21's notation, with completeness from Thm 5
  through Lemma 7.

### Five problems in the published ID\* and IDC\* [source, analysis, checked]

* **G1. Line 8 needs minimized subscripts.** [source: T22; checked: D5]
  * T22, verbatim: "when line 7 is reached, redundant subscripts should be removed, i.e.,
    those subscript variables that are not ancestors of the counterfactual variables in
    γ′ in the counterfactual graph G′. Otherwise, a conflict may be found erroneously on
    line 8. This operation was not formally included in the algorithm by shpitser2007,
    but nonetheless carried out in a running example by shpitser2008."
  * A small instance [checked: D5a]: `X → Z → Y`, `X ↔ Y`, and the query `P(y_{x,z}, x')`. It
    is identifiable: minimized, it is `P(y_z, x')`, one c-component `{X, Y}` with
    `sub = {z}`, so `P_z(y, x')`. Line 8 on the unminimized subscript sees `x ∈ sub(S)`
    and `x' ∈ ev(S)` and fails.
  * In D5, 72 of 2 060 identifiable queries fail this way.
  * SP08 Thm 32 says "X ∈ Pa(S)", so it already assumes minimization. The fix is CLB21
    Lemma 2, applied before line 7 or at every call.
* **G2. The line-6 subscript can assign two values to one variable.** [analysis;
  checked: D5]
  * `s^i_{v(G′)∖s^i}` subscripts the events of `S_i` with the values of all other cg
    nodes. Two nodes outside `S_i` can be copies of one variable with different values,
    and a node's own subscript can disagree with them. Then the subscript is not an
    intervention.
  * Instance [checked: D5b]: `X → W → Y`, `X ↔ Y`, the query `P(x', y_x)`, the effect of the
    treatment on the treated through a mediator. The cg has `X` (value `x'`), `W_x`
    (summed) and `Y_x`. The components are `{X, Y_x}` and `{W_x}`. The literal subscript
    of `W_x` contains `X = x'` from the other component and `X = x` from `W_x`'s own world.
  * T22 reads the subscript as "merging of the subscripts", which does not say what to do
    with a conflict.
  * The query is identifiable, `Σ_w P_x(w) P_w(x', y)` (D5b: `8/63` three ways). That is
    what the *parents* reading gives: subscript each node by the values of its own cg
    parents, exactly CLB21 Thm 1's ctf-factor.
  * In D5 the literal reading is ill-formed in 241 queries, 81 of them identifiable. With
    the parents reading, all 2 060 identified values are correct.
* **G3. When does line 6 apply?** [analysis]
  * "if C(G′) = {S1, ..., Sk}" holds for every G′ with `k ≥ 1`, so read literally line 7
    is never reached.
  * Read as `k > 1`, a single c-component whose nodes are not all in γ′ goes to line 7
    with unvalued nodes. Then line 8 cannot see their conflicts, and line 9's `P_x(var(S))`
    has free variables.
  * The reading that works, and that the script uses: line 6 applies when `k > 1` *or*
    some node of G′ has no value in γ′. The sum then assigns all values and recurses; in
    the recursive call every node has a value, and line 7 applies.
  * Termination: the recursive call's cg has no unvalued ancestors [analysis].
* **G4. IDC\* line 4 appears to be missing its conditioning set: a suspected erratum**,
  until the Lean witness exists and an adversarial review has been done (owner's decision,
  question 4). [source, checked: D6]
  * Line 4 reads "(Y_x ⊥⊥ γ′)_{G′_{y_x}}", with no conditioning set, in SP07 and in SP08.
    Its interventional model, IDC line 1 in SP08, reads "(Y ⊥⊥ Z|X, Z \ {Z})_{G_{x,z}}": it
    conditions on the remaining evidence. Rule 2 of the do-calculus needs that set.
  * Hand-built instance D6a [checked]: no directed edges, `Z ↔ C ↔ Y`, the query
    `P(y | z, c)`.
    * Unconditionally, `Z ⊥ Y` (the path is blocked at the collider `C`), so the printed
      line 4 moves `z` to a subscript. This gives `P(y | c)`, which is `1/12` in the test
      model.
    * The true value is `1/9`, since `C` is observed and opens the path.
  * In D6 the printed reading, as this note implements it, gives 10 wrong values in 972
    queries.
  * **The repair** has two parts:
    * test `(Y_x ⊥ γ′ | δ′ ∖ {y_x})` in `G′_{\underline{y_x}}`;
    * subscript by `y` every event of γ′ *and of δ′* that descends from `Y_x`.

    The second part is the counterfactual form of what IDC does silently: there the
    remaining conditioning set lives in `P_{x,z}`.
  * Without it, D6b [checked]: `D → Z → Y`, the query `P(y | d, z)`, with `d` moved first.
    The δ′ event `z` must become `z_d`. Left as the factual `z`, it shares `ε_Z` with
    `Z_d` in the next cg, and the query fails although it is identifiable (`4/9` in the
    test model).
  * D6 with both parts: 0 wrong values. With only the conditioning set: 1 wrong value and
    19 false FAILs more.
  * I found no published statement of this problem, which is why it stays a suspected
    erratum for now. A web search found none, and a 2026
    paper (arXiv 2602.23541) restates IDC\* as complete. [guess] Implementations repair it
    silently.
* **G5. The two versions differ** [source].
  * SP07 IDC\* line 5 calls "ID\*(G, γ ∧ δ)" where SP08 has "γ′ ∧ δ′".
  * SP07's line-6 sum runs over "V(G′) \ γ" where SP08 has "\ γ′".

  SP08's versions are the right ones: the sum must range over the nodes of G′ without a
  value, which are named in γ′, not γ. This note follows SP08 throughout.
* **G6. IDC\*, with G4 repaired, appears to be incomplete: a suspected finding**, until a
  Lean witness exists and an adversarial review has been done (owner's decision of
  4 December 2026, after M11). [checked: D9, hand argument]
  * The instance is D8's `m_only` query, E2 in D9. The graph is `0 → 1 → 2` with
    `0 ↔ 1` and `1 ↔ 2`; the query is `P(γ | δ)` with
    `γ = (V1_{v2=1} = 1, V2 = 0)` and `δ = (V1 = 1, V2_{v0=1} = 1, V2_{v1=1} = 0)`.
  * It is identifiable for every set of values: γ follows from δ, so `P(γ | δ) = 1`
    whenever δ is possible.
    * Vertex 2 is not an ancestor of vertex 1, so `V1_{v2=1} = V1`, which is 1 by δ.
    * By composition, `V2 = V2_{v1=V1} = V2_{v1=1} = 0`.
  * The Lean `idcStar` (`Ctf/Idc`, proved sound) returns `false` on it (`#eval`):
    * line 4 moves no event of δ;
    * line 5's check fails for `γ ∧ δ` and for `δ`.
  * The cause: line 5 asks for the joint and the marginal separately, and here neither is
    identifiable, although their ratio is. The merged reading of line 4 (D6's, on the
    merged counterfactual graph) solves this query, because merging puts γ's copies on
    δ's. But in D9 that reading fails on 22 other queries that are certainly identifiable
    (Progress, v4.360).
    * 20 of the 22 come from its line 5, the sum of `P′` over γ's values (SP08 p. 1963),
      not from line 4 (v4.364).
    * The other 2 remain. On one of them, (198, 2), the failure comes from G4's
      conditioning set (`docs/review-phase4.md`).
  * **The amendment** (D9's algorithm `a`): before line 4, at every step, drop the events
    of γ that are in a make-cg node with an event of δ. They are implied (SP08 Lemma 24,
    `Ctf.makeCg_merge`). In D9 it fails on no query that is certainly identifiable. Its
    completeness is not shown: 83 of its failures are open.
  * I found no statement of this problem. It may follow from G4's repair rather than
    from the printed algorithm, so it is called a *suspected* finding.
* **G7. CLB21 Lemma 3's "if and only if" appears to fail in one direction under each
  reading of "the factor is identifiable": a suspected finding**, until an adversarial
  review has been done. The name is the owner's (after v4.363). [checked: D9, hand
  argument]
  * Read as identifiable at every value, including γ's values, the "only if" half fails
    (E1, with `|X| ≥ 3`).
  * Read as identifiable at the given values, the "if" half fails (E3).
  * Under a distribution-level reading of both the query and the factor, no
    counterexample is known.

  Details, examples and questions: `docs/review-phase4.md`, and Progress v4.360.

### Where the completeness proofs are long, and where they are terse [analysis]

**SP08, ID\* (Thm 31(a)).** The proof is short where it should be long:
* The case analysis "If Gγ contains the w-graph … If not" reduces a general c-component
  to a forest. It does so by four "assume" steps that delete edges ("we can simply
  disregard extra edges").
* Each deletion needs an argument that the countermodels on the smaller graph are models
  on the larger. Their functions ignore the deleted parents. That is easy, but a deleted
  edge can be one that makes `S` a *single* c-component, and the proof does not say that
  it keeps a spanning tree. The forest reduction is the same one phase 2's binary-variable
  note analysed (`docs/design-phase2.md` §4). The two-children reduction it relies on is
  where that note found the binary claim may fail.
* Lemma 29's continuity argument ("it is possible to set ε") is sound but unquantified.
  A Lean proof needs an explicit ε, or an algebraic argument: the difference is a
  nonzero polynomial in ε.
* Lemma 30's step from the conditional to the joint is valid only because its third
  restriction makes `An(X) = ∅`, so `P(x_z) = P(x)` is in P\* and positive. The proof
  does not say so.
* Lemma 27's proof is a citation.

**SP08, IDC\* (Thm 31(b)).** This is the weakest proof in the paper.
* It treats one case (Y a parent of a node of δ′) with an ε-perturbation. The other two
  are by reference to "Theorem 21", SP08's IDC completeness, and to Lemma 30.
* SP08 Thm 21 is the interventional proof whose gap this project found and repaired:
  `notes/tails-gap.md`, and `docs/design-idc.md` Part B. IDC\* completeness inherits that
  gap, on a graph (the cg) where rule 2 has the extra subtlety of item 3.
* It also proves completeness of the printed line 4, which G4 suggests is unsound (a
  suspected erratum). So the proof cannot be followed as written.

**CLB21 (Lemmas 1, 4, 5, Thm 3, Thm 5).** This route is better, and the proofs are
explicit models with numbers. The weak points:
* **Lemma 5**, the core.
  * It begins "Without loss of generality, let us ignore parents (intervened) that are
    consistent". It then works on a *path* `W_1 ↔ U_1 ↔ … ↔ W_l` of the c-component, with
    only the two inconsistent events at its ends. The reduction from a general
    c-component to such a path is the same kind of edge deletion as SP08's, and it is not
    written.
  * Case (i), `l = 2`, takes "U_1 and W_1 … ternary", an observed variable with three
    values. Case (i), `l > 2`, mixes ternary and binary.
  * Positivity: "Adding independent noises excluding Y ensures that the distributions are
    positive for P⋆". D7 checks this for the zig-zag with flip noise. Lemma 5's own
    models were not checked numerically for this note.
* **Lemma 4** (domain enlargement) is careful, with explicit probabilities (Eqs. 45–51).
  Its sums reuse the index `a_1` for two things, but the inequality chain is right: it
  needs only `≥` at (48) and `<` at (50) [analysis]. Each application adds a bit to one
  variable's domain. So the countermodels have larger value types than the query's, which
  fits this library's `∀ α` form (below).
* **Lemma 1** is three sentences: "we can use Lemma 4 in a topological order". The
  induction is clear, but each step changes the query's values (the new bit). The
  bookkeeping must be done once, carefully.
* **Corollary 1** uses Thm 2's ratio formula, Eq. 8. Its denominators must be nonzero,
  which needs positive countermodels. It also needs values at every assignment, not only
  at the query's.
* **Thm 3's "if" half** is one paragraph of composition and is fine. Its "only if" half is
  "follows immediately from Lemma 5".
* **Appendix F, Lemma 7**, claims that ID\*'s cg nodes are `An(Y_*)`. That holds only after
  CLB21's normalization (minimized subscripts, ctf-factor form), which is G1 and G2 again.
* **Lemma 3** (conditional reduction) has the longest proof, R-79 pp. 19–23.
  * The "if" half is a factorization (Lemma 6), straightforward.
  * The "only if" half builds models with a free parameter γ and shows that the
    conditional differs for some γ unless a polynomial identity holds. The case where it
    holds is handled separately (Eqs. 82–84 and after).
  * I read it once. It is careful but long, and it is the likeliest place for a gap in
    the conditional case [guess].

### The route for Lean [analysis]

**Formalize CLB21 restricted to P\*, call it `ctfCheck`, as the primary algorithm.** It is
`ctfID` with the IDENTIFY step replaced by Thm 3: every consistent ctf-factor is
`P_{v∖c}(c)`, an element of P\*. Then:
1. **Prove `ctfCheck` sound and complete for P\*.**
   * Soundness: Lemma 2, Thm 1, Thm 2, and Thm 3's "if" half. All pointwise or a
     factorization, on root latents.
   * Completeness: Lemma 5, Lemma 4, Lemma 1, Cor. 1, on root latents with enlarged
     types, then A4\* for general latents.
   * No hedges, thickets or IDENTIFY are needed.
2. **Prove ID\*, with G1–G3 repaired, equivalent to `ctfCheck`:** same decision, same
   value. Soundness and completeness of ID\* follow. D5 checks the equivalence on 2 400
   queries. The proof: the cg's merged nodes are CLB21's ancestral set under
   minimization (Lemma 7), and line 6's components are Thm 2's. This keeps the roadmap's
   "soundness and completeness of ID\*" and records exactly which repairs make it true.
3. **For conditional queries, prove IDC\* sound, with G4 repaired.** Use the twin model
   (item 3) and rule 2. Its completeness goes through **CLB21 Lemma 3**, not SP08 Thm
   31(b): show that the repaired IDC\* fails only when the reduced ctf-factor of Lemma 3
   fails.

**Identifiability, with symbolic values.** The decision depends on values only through
*equalities* between values of one variable: `x` against `x'` in a subscript and an
event. A query is therefore symbolic, with a label `ℕ` in place of each value.
* An *interpretation* `ι` maps the labels at each vertex injectively into `α v`.
* Identifiability quantifies over interpretations.
* The main theorem then has the shape of `Hedge.idCheck_iff`: `ctfCheck` is true iff the
  query is identifiable for every `α`.

This is how completeness can choose larger value types (CLB21 Lemma 4, and Lemma 5's
ternary variables), as the hedge theorem does with `Val2`. If `α v` is too small for an
injective interpretation, the statement is vacuous there.

**Hypotheses, as in `Identification.Identifiable`:**
* agreement on P\*: every `doModel` marginal on the observed set, for every observed `X`;
* a positive observed law. On a latent DAG, `P(v) > 0` implies `P_x(v∖x) > 0` for every
  `x` [analysis: the same unit term bounds both], so all of P\* is positive.

### Definitions (`Ctf/Query.lean`, `Ctf/Check.lean`, `Ctf/IdStar.lean`, `Ctf/Idc.lean`)

```lean
/-- A symbolic counterfactual event: vertex, subscript (vertex, label), label. -/
structure SAtom (V : Type) where
  v : V
  sub : List (V × ℕ)
  val : ℕ

abbrev SQuery (V : Type) := List (SAtom V)

/-- An interpretation of the labels, injective at each vertex on the labels used. -/
structure Interp (q : SQuery V) (α : V → Type) where
  val : ∀ v, ℕ → α v
  inj : ∀ v, Set.InjOn (val v) (q.labelsAt v)

def SQuery.inst (q : SQuery V) (ι : Interp q α) : List (Atom α)

/-- Agreement on P*: every interventional law on the observed vertices. -/
def AgreeStar (U : Finset V) (M₁ M₂ : SCM G α) : Prop :=
  ∀ X ⊆ Uᶜ, ∀ x : Assignment (α := α) X,
    (doModel M₁.toCM X x).marginal Uᶜ = (doModel M₂.toCM X x).marginal Uᶜ

def CtfIdentifiable (G : DAG V) (U : Finset V) (α : V → Type) (q : SQuery V) : Prop :=
  ∀ ι : Interp q α, ∀ M₁ M₂ : SCM G α, AgreeStar U M₁ M₂ →
    (∀ a, M₁.toCM.marginal Uᶜ a ≠ 0) → prob M₁ (q.inst ι) = prob M₂ (q.inst ι)

def CtfIdentifiableCond (G U α) (q d : SQuery V) : Prop :=
  ∀ ι M₁ M₂, AgreeStar U M₁ M₂ → (positivity) → prob M₁ (d.inst ι) ≠ 0 →
    prob M₁ ((q ++ d).inst ι) / prob M₁ (d.inst ι) =
      prob M₂ ((q ++ d).inst ι) / prob M₂ (d.inst ι)

/-- CLB21 restricted to P*: minimize, take the ancestral set, factor by c-components,
fail on an inconsistent factor (Def. 6). Computable, on the ADMG `proj G U`. -/
def ctfCheck (A : ADMG O) (q : SQuery O) : Bool
/-- Its formula: a sum over labels of products of `P_{v∖c}(c)`. -/
def ctfFormula (A : ADMG O) (q : SQuery O) : Formula

/-- ID* with G1–G3 repaired; `idcStar` with G4 repaired. -/
def idStar (A : ADMG O) (q : SQuery O) : Option Formula
def idcStar (A : ADMG O) (q d : SQuery O) : Option Formula
```

`Formula` is the library's existing expression type (`PearlDoCalculus/Formula`), extended
if needed with an evaluation of `P_x(y)` terms at symbolic values.

### Target theorems

```lean
/-- Soundness of the P*-restricted ctfID. -/
theorem ctfCheck_sound (hq : q.Observed U) (h : ctfCheck (proj G U) q = true)
    (M : SCM G α) (ι : Interp q α) :
    prob M (q.inst ι) = (ctfFormula (proj G U) q).eval M.toCM ι

/-- Completeness: a failure has countermodels, for some value types. -/
theorem ctfCheck_complete (hq : q.Observed U) (h : ctfCheck (proj G U) q = false) :
    ∃ α : V → Type, ¬ CtfIdentifiable G U α q

/-- The main theorem, in the shape of `Hedge.idCheck_iff`. -/
theorem ctfCheck_iff (hq : q.Observed U) :
    ctfCheck (proj G U) q = true ↔ ∀ α : V → Type, CtfIdentifiable G U α q

/-- CLB21 Thm 3: a consistent ctf-factor is an interventional law. -/
theorem prob_ctfFactor (hc : Consistent A f) : prob M (f.inst ι) = (doModel …).marginal … …

/-- CLB21 Lemma 5: an inconsistent factor is not identifiable. -/
theorem not_identifiable_of_inconsistent (hf : Inconsistent A f) :
    ∃ α, ¬ CtfIdentifiable G U α f

/-- SP08 Thm 31(a) and 26(a), through the equivalence. -/
theorem idStar_eq (q) : (idStar (proj G U) q).isSome = ctfCheck (proj G U) q
theorem idStar_iff (hq) : (idStar (proj G U) q).isSome ↔ ∀ α, CtfIdentifiable G U α q

/-- SP08 Thm 32, the graphical criterion, as a decidable statement on the cg. -/
theorem not_identifiable_iff_cgWitness (hq) :
    (∃ α, ¬ CtfIdentifiable G U α q) ↔ CgWitness (proj G U) q

/-- IDC*, repaired: sound; complete through CLB21 Lemma 3. -/
theorem idcStar_sound (h : idcStar A q d = some F) … : prob … / prob … = F.eval …
theorem idcStar_iff (hq hd) :
    (idcStar (proj G U) q d).isSome ↔ ∀ α, CtfIdentifiableCond G U α q d
```

### Sanity theorems

By `decide` on the computable checks, with the values checked numerically where a value
is claimed:

| query | graph | expected |
|---|---|---|
| `P(y_x, y'_{x'})`, the w-graph (SP08 Lemma 27) | `X → Y` | fails |
| `P(y_x, y')` | `X → Y` | fails |
| `P(y_x, x')`, the effect of the treatment on the treated | `X → Y` | identified, `P(y|x) P(x')` |
| ETT with a confounder | bow `X → Y`, `X ↔ Y` | fails |
| ETT through a mediator (G2's instance) | `X → W → Y`, `X ↔ Y` | identified, `Σ_w P_x(w) P_w(x', y)` |
| the zig-zag `P(y_x, w, z_{x'})` (SP08 Lemma 28) | `X → Y`, `X → Z`, `Y ↔ W ↔ Z` | fails; D7's countermodels in Lean, Lemma 28 for `k = 0` and `1` |
| `P(y_{x,z}, x')` (G1's instance) | `X → Z → Y`, `X ↔ Y` | identified; the unminimized ID\* fails, a Lean witness of G1 |
| SP08's running example `P(y_x | x', z_d, d)` (Fig. 9) | SP08 Fig. 9 | identified by the repaired IDC\*, with SP08's formula |
| D6a, `P(y | z, c)` | `Z ↔ C ↔ Y` | the printed line 4, as read here, gives a wrong value; a Lean witness of the suspected erratum G4 |
| a natural direct effect term `P(y_{x' z}, z_x)` | `X → Z → Y`, `X → Y` | identified |

### Units

| unit | content | size |
|---|---|---|
| M4 | `Ctf/Ancestral.lean`: CLB21 Lemma 2 (minimization), counterfactual ancestors, Thm 1 (ancestral set factorization), pointwise | M |
| M5 | `Ctf/Factor.lean`: Thm 2 for root latents (independence of c-component blocks of the profile), Thm 3's "if" half; `ctfCheck`, `ctfFormula`, `ctfCheck_sound`; sanity table | L |
| M7 | `Ctf/Inconsistent.lean`: Lemma 5 (cases (i) and (ii), with the path reduction written out and positivity), the zig-zag as an instance | L |
| M8 | `Ctf/Complete.lean`: Lemma 4, Lemma 1, Cor. 1; `ctfCheck_complete`, `ctfCheck_iff` on root latents, then on every latent DAG with A4\* and A8\* (unit M2) | L |
| M10 | `Ctf/IdStar.lean`: `idStar` with G1–G3, `idStar_eq`, `idStar_iff`, Thm 32's criterion; G1 and G2 witnesses | L |
| M11 | `Ctf/Idc.lean`: `idcStar` with G4, `idcStar_sound` through the twin model, G4's witness | M–L |
| M12 | `Ctf/IdcComplete.lean`: CLB21 Lemmas 6 and 3, `idcStar_iff` | L |

### Risks, largest first

1. **M12, conditional completeness.**
   * SP08's proof cannot be used (the suspected erratum G4, and the inherited tails gap).
   * CLB21 Lemma 3's proof is long and has the free-parameter argument, which must be
     made exact in Lean.
   * [guess] 1 500–3 000 lines, and the likeliest unit to stall. If it stalls, the
     fallback is the soundness of IDC\* (M11) and completeness only for queries whose
     ancestral component of γ is all of the query, where Lemma 3 reduces to the
     unconditional case. The owner decides (question 5).
2. **M7, Lemma 5's reduction to a path.** It must be written in full: choose a bidirected
   path in the c-component between the two inconsistent events, and make every other
   variable's function ignore its other parents. This is where SP08 and CLB21 are both
   terse. Phase 2's two-children issue appears if a latent has three children on the
   path. [guess] Building the countermodels on the canonical DAG of the ADMG, whose
   latents have two children, avoids it. How they then reach `exo G U` must be settled
   when M7 starts.
3. **M10, the equivalence of ID\* and `ctfCheck`.** It is a statement about two
   recursions over different objects. If it is longer than ID\* deserves, a fallback is
   to prove only "`idStar` fails ⇒ `ctfCheck` fails", which gives completeness of
   `idStar`, plus `idStar`'s soundness directly. D5 makes the equivalence itself
   [checked] but not proved.
4. **Positivity in the countermodels.** Lemma 5's models and Lemma 4's bits must give a
   positive observed law. The flip-noise trick of D7 works for the zig-zag. For Lemma 5's
   ternary case it is asserted, not checked.
5. **Symbolic queries.** The label discipline must be right at once, or every statement
   changes:
   * which labels must be distinct;
   * how the labels of subscripts and events of one vertex interact;
   * how minimization drops labels.

   The sanity table is the test.

## 5. Nested counterfactuals

### What the source says [source: CLB21]

* **Def. 1, derived model**: "M_{\hat X} … identical to M, except that the function f_X is
  replaced with a function \hat f_X identical to \hat X".
* **Def. 2, potential response**, for interventions by functions. "If the intervention
  replaces a function f_X with a potential response of X in M, we say the intervention is
  *natural*." Example: the nested counterfactual `Y_{x', Z_x}`, the natural direct effect
  term.
* **Thm 4, CUT** (counterfactual unnesting theorem), in R-79: "Let \hat X, \hat Z be any
  natural interventions on disjoint sets X, Z ⊆ V. Then, for Y ⊆ V disjoint from X and Z
  such that X ⊆ An(Y)_{G_{\bar Z}}, P(Y_{\hat Z, \hat X} = y) is identifiable iff
  P(Y_{\hat Z, x} = y, \hat X = x) is identifiable for every x, and given by
  P(Y_{\hat Z,\hat X} = y) = Σ_x P(Y_{\hat Z,x} = y, \hat X = x)."
  * The NeurIPS `main.tex` states only the equation, without the ancestor condition or
    the "iff".
  * The equation's proof is a partition of the units by `x = \hat X(u)`.
  * The "iff" uses Lemma 4 along a directed path from `X` to `Y`, in two sentences.

### Does it belong in phase 4? [analysis]

**The semantics and CUT: yes, cheaply.** A natural intervention is a world whose
subscript is itself a counterfactual variable. In `eval`, that is a world in which a
vertex is set to `eval r x' w` instead of a constant. CUT's equation is a partition of a
finite sum, pointwise by composition [S–M]. With it, every nested query over P\* reduces
to `ctfCheck` on a finite sum of unnested queries.

**Identifiability of nested queries: only in the direction CUT gives for free.** If every
unnested term is identifiable, so is the sum. The converse needs:
* the ancestor condition `X ⊆ An(Y)_{G_{\bar Z}}`;
* Lemma 4 along a path, one more induction of the kind M8 does.

[guess] M, if M8's Lemma 4 is reusable as is.

**CLB21's general setting (identification from an arbitrary set of experiments `Z`, with
IDENTIFY and thickets): later.** It needs gID and the thicket completeness of Lee, Correa
and Bareinboim (2019), which this note did not read, and a generalized hedge argument.
That is a phase of its own, naturally after phase 5's transportability, which shares its
machinery. Mediation formulas (NDE, NIE) become sanity theorems of the P\* case.

### Definitions, theorems, units, risks

```lean
/-- A natural intervention: each intervened vertex follows a counterfactual. -/
inductive NInterv (α) | const (x : Interv α) | nat (w : V) (inner : NInterv α) …

def evalN (r : Profile G α) (x : NInterv α) (v : V) : α v

/-- CUT (CLB21 Thm 4), the equation. -/
theorem cut (M : SCM G α) (Zh Xh) (hdisj) (y) :
    probN M (Y_{Zh,Xh} = y) = ∑ x, probN M (Y_{Zh,x} = y ∧ Xh = x)

/-- CUT, identifiability (the "iff"), under X ⊆ An(Y)_{G_{bar Z}}. -/
theorem cut_identifiable_iff …
```

* Sanity: `P(Y_{x', Z_x} = y) = Σ_z P(y_{x' z}, z_x)`. On `X → Z → Y`, `X → Y`, this is
  the mediation formula `Σ_z P(y | x', z) P(z | x)`.
* Unit **M13**, `Ctf/Nested.lean`: M.
* Risk: the inductive type of natural interventions and its evaluation's termination,
  since a natural intervention nests worlds. The depth is bounded by the syntax, so
  structural recursion on `NInterv` works [guess].

## 6. How this fits Causalean

**What Causalean has** [read, `a7085d8`]:
* `SCM N Ω`, with deterministic `structFun` and `latentDist`.
* `POSystem`, a potential-outcome system with `eval : Regime V X → Ω → ∀ v, X v`.
* `Regime`, with `target : Finset V` and `assign`.
* `crossWorldEval` and `counterfactualDist`, joint laws across regimes as pushforwards,
  with `counterfactualDist_marginal`.
* Two assumptions as structures:
  * `Consistency.factual`;
  * `CompositionConsistency.composition`, for disjoint regimes, "automatic for a
    potential-outcome system induced by an SCM".
* `POSystem.ofSCM`, with `ofSCM_consistency` and `ofSCM_compositionConsistency`.
* `SCM.evalMap_fixSet_factual_eq` and `evalMap_fixSet_union_eq`
  (`SCM/Model/CounterfactualLemmas.lean`).

**What it does not have:** effectiveness and reversibility as named results, make-cg,
counterfactual graphs, ID\*, IDC\*, ctf-factors, or any counterfactual identification.

**The fit** [analysis]:
* **Semantics.** Causalean's cross-world law is the right general semantics, with
  measures and any noise. This repository's `prob` is its finite, discrete special case.
  A response-function SCM maps to a Causalean `SCM` with one private latent root per
  vertex (item 1). Under that map, `prob` should equal `counterfactualDist` of
  `POSystem.ofSCM` at the corresponding events. That theorem belongs in the bridge
  (`docs/design-bridge.md`), not here. This repository does not depend on Causalean:
  `lakefile.lean` requires only Mathlib.
* **The Galles–Pearl axioms.** Composition and consistency are already in Causalean, for
  `ofSCM`. Effectiveness and reversibility are not.
  * Effectiveness is one line there.
  * Reversibility needs acyclicity, which Causalean's `SCM` has through its `DAG`.

  Both are natural pull requests to Causalean, following roadmap rule 5 ("Causalean
  first, where it fits"). Phase 4 still proves them here, for its own `eval`. The PR is
  a port, offered after M3, with the owner's agreement, like PR #17.
* **ID\*, `ctfCheck`, `make-cg`, the completeness theory.** These are discrete and
  combinatorial, and built on this library's ID machinery (`proj`, `exo`, A1–A8, the
  hedge countermodels). They stay here. Causalean's executable ID checker
  (`idAlgorithm_sound`) is the place where a counterfactual checker would eventually go.
  The bridge note's plan, Causalean's check plus this repository's completeness, extends
  to counterfactuals in the same way once the bridge exists.
* **What to avoid:** building phase 4 on `respSCM`.
  * It needs `hlat`.
  * It fixes the independent coupling.
  * It lives in a fork.

  The independent coupling is right for interventional transfer, but phase 4's models
  must allow every coupling.

## Essential, optional, and the order

| part | status |
|---|---|
| (1) `SCM`, `eval`, `prob`, `toCM`, `ofCM`, `prob_world`, `kernels_not_determine` | essential: the foundation, and the link to phases 0–3 |
| (2) effectiveness, composition, consistency, exclusion, reversibility | essential, and needed by every later proof |
| (4) `ctfCheck` sound and complete for P\* (M4, M5, M7, M8) | essential: the headline of the phase |
| (1) A4\*, A8\* | essential for "every latent DAG"; without them the results hold for root latents only |
| (3) `makeCg` and its soundness; (4) `idStar` with G1–G3 and its equivalence to `ctfCheck` | essential for the roadmap's "ID\*". It can be cut to "`idStar` fails ⇒ `ctfCheck` fails" if the equivalence is long |
| (3) the twin model; (4) `idcStar` with G4, sound | essential: IDC\* soundness, and the documented repair |
| (4) IDC\* completeness through CLB21 Lemma 3 (M12) | essential for the roadmap, but the largest risk; may slip to a phase 4b |
| (5) natural interventions and CUT, over P\* | optional, cheap, recommended as the last unit |
| (1) the coupling-invariance criterion as a theorem | optional |
| (2) GP98 Thm 4, completeness of the axioms | optional, a logic development; later |
| (5) nested identification from arbitrary experiments (gID, thickets) | a later phase, after phase 5 |
| (6) effectiveness and reversibility as a pull request to Causalean; `prob = counterfactualDist` in the bridge | outside this repository |

**The order.**
1. **Model and semantics first** (M1, M3). Everything depends on `eval`, and `prob_world`
   is the check that the new semantics agrees with the old.
2. **The unconditional theory on root latents** (M4, M5, M7, M8). M5 ends with soundness
   and the sanity table, so the algorithm is tested before the completeness work starts.
   M7 (Lemma 5) is the core risk of this part and comes before M8.
3. **Every latent DAG** (M2), once M8 is done: A4\* and A8\* lift the root-latent theorems.
4. **The cg and ID\*** (M6, M10). They come after `ctfCheck`, so that the equivalence has
   a target.
5. **Conditional queries** (M9, M11, then M12). The twin model, IDC\* soundness, and the
   conditional completeness last, so a stall there does not block anything.
6. **Nested** (M13), last.

## Units

| unit | content | size | tag |
|---|---|---|---|
| M1 | `Ctf/Model.lean`: `SCM`, `eval`, `prob`, `toCM`, `ofCM`, `prob_world`, `kernels_not_determine` | M–L | v4.346 |
| M3 | `Ctf/Axioms.lean`: the Galles–Pearl properties, exclusion, the probabilistic forms, sanity | M | v4.347 |
| M4 | `Ctf/Ancestral.lean`: minimization, counterfactual ancestors, ancestral set factorization | M | v4.348 |
| M5 | `Ctf/Factor.lean`: c-component factorization, consistent factor = `P_{v∖c}(c)`, `ctfCheck`, `ctfCheck_sound`, sanity table | L | v4.349 |
| M7 | `Ctf/Inconsistent.lean`: CLB21 Lemma 5 in full; SP08 Lemma 28 as an instance | L | v4.350 |
| M8 | `Ctf/Complete.lean`: Lemmas 4 and 1, Cor. 1, `ctfCheck_complete`, `ctfCheck_iff` on root latents | L | v4.351 |
| M2 | `Ctf/Exo.lean`: A4\*, A8\*, `ctfCheck_iff` on every latent DAG | L | v4.352 |
| M6 | `Ctf/Graph.lean`: `makeCg`, `makeCg_merge`, `prob_eq_zero_of_inconsistent`, SP08's examples | L | v4.353 |
| M10 | `Ctf/IdStar.lean`: `idStar` with G1–G3, `idStar_eq`, `idStar_iff`, SP08 Thm 32; G1, G2 witnesses | L | v4.354 |
| M9 | `Ctf/Twin.lean`: the twin model, `twin_joint`, d-separation and rule 2 | L | v4.355 |
| M11 | `Ctf/Idc.lean`: `idcStar` with G4, `idcStar_sound`; G4 witness | M–L | v4.356 |
| M12 | `Ctf/IdcComplete.lean`: CLB21 Lemmas 6 and 3, `idcStar_iff` | L | moved to phase 4b (v4.360) |
| M13 | `Ctf/Nested.lean`: natural interventions, CUT, the mediation formula | M | v4.361 |
| M14 | Docs (HANDOFF, README, `results.md`, roadmap), axioms in `verification/AxiomCheck.lean`, the freeze proposal; stop | S | v4.359 |

* The checks script is already committed with this note (v4.345), so no unit is needed
  for it. Each unit that formalizes a [checked] claim cites its D-number.
* Each unit is one commit and one tag, after `CHECK OK` and `PHASES OK`.
* As in phases 3 and 3b, the units run without a stop, unless a check finds a
  counterexample or something needs the owner's decision.
* The tags shift if a unit is split, which the large ones may be.
* The phase stops before the freeze.

**[guess]** In total, about 7 000 to 10 000 lines of Lean with M12, and 5 000 to 7 500
without it. That is about twice phase 3b. The roadmap's April to August 2027 is plausible
at the pace of phases 3 and 3b.

## Questions for the owner

1. **The model.** Response-function SCMs on the library's `DAG V`, latents included, as
   in item 1 (recommended)? The alternative is a general noise type per vertex. It
   changes no statement, since every finite SCM with independent private noises has the
   same counterfactual laws as its response-function form, but every proof would carry
   it.
2. **Symbolic queries.** Query values as labels, with identifiability quantified over
   injective interpretations and the main theorem `ctfCheck_iff : … ↔ ∀ α, …` in the
   shape of `Hedge.idCheck_iff` (recommended)? The alternative is concrete values in a
   fixed `α`, with completeness stated only for `α` large enough. It is closer to the
   papers but awkward to state.
3. **The route.** CLB21's ctf-factor check as the primary algorithm, with ID\* (repaired
   as G1–G3) proved equivalent to it (recommended)? Or ID\* directly, following SP08's
   completeness proof? The latter is not advisable: Thm 31(a) is terse exactly where its
   reductions are, and the literal algorithm is wrong (G1, G2).
4. **The repairs.** Formalize the repaired ID\* and IDC\* and record the printed versions'
   failures as Lean witnesses (G1, G2, G4) in `Examples/`? They are findings, so before
   they are claimed, the roadmap's adversarial review applies. I would write them up in
   `docs/results.md` only after the Lean witnesses exist.
5. **Conditional completeness (M12).** In phase 4, with a stop and an owner decision if
   it passes about 3 000 lines? Or planned as phase 4b from the start?
6. **Nested counterfactuals.** Natural interventions and CUT over P\* as the last unit of
   phase 4 (M13), and identification from arbitrary experiments in a later phase
   (recommended)?
7. **GP98 Theorem 4** (completeness of the axioms). Leave it out of phase 4
   (recommended)? It is a logic development unrelated to identification.
8. **Causalean.** Offer effectiveness and reversibility as a pull request after M3, and
   leave `prob = counterfactualDist` to the bridge (recommended)?
9. **Positivity.** The hypothesis "the observed law is positive", as in
   `Identification.Identifiable`, which then makes all of P\* positive (recommended)? Or
   positivity of P\* stated directly?

## Freeze plan

At the end of the phase, `verification/phases.txt` gets a line

```
phase4  v4.3NN     verification/StatementsPhase4.lean  verification/statements_phase4.txt
```

where `v4.3NN` is the tag of the freezing commit. `StatementsPhase4.lean`, with
`set_option pp.fullNames true` and `pp.proofs false` as in phases 2 to 3b, prints the
following.

* **Definitions:**
  * the model and semantics: `Ctf.SCM`, `Ctf.PaVal`, `Ctf.Profile`, `Ctf.Interv`,
    `Ctf.eval`, `Ctf.Atom`, `Ctf.prob`, `Ctf.toCM`, `Ctf.ofCM`;
  * the queries and identifiability: `Ctf.SAtom`, `Ctf.Interp`, `Ctf.SQuery.inst`,
    `Ctf.AgreeStar`, `Ctf.CtfIdentifiable`, `Ctf.CtfIdentifiableCond`;
  * the algorithms: `Ctf.ctfCheck`, `Ctf.makeCg`, `Ctf.idStar`, `Ctf.idcStar` and the
    helpers they depend on, as the earlier phases did for `idCheck`;
  * the nested semantics, if M13 is done: `Ctf.NInterv`, `Ctf.evalN`;
  * the helpers they depend on that no earlier phase prints.
* **Statements:**
  * item 1: `toCM_ofCM`, `prob_world`, `kernels_not_determine`, `exo_represent_ctf`,
    `exo_embed_ctf`;
  * item 2: `effectiveness`, `composition`, `consistency`, `exclusion`, `reversibility`;
  * item 3: `makeCg_merge`, `prob_eq_zero_of_inconsistent`, `twin_joint`;
  * item 4: `ctfCheck_sound`, `ctfCheck_complete`, `ctfCheck_iff`, `prob_ctfFactor`,
    `not_identifiable_of_inconsistent`, `idStar_eq`, `idStar_iff`,
    `not_identifiable_iff_cgWitness`, `idcStar_sound`, and `idcStar_iff` if M12 is done;
  * item 5: `cut`, `cut_identifiable_iff`;
  * the sanity theorems of the table in item 4, including the witnesses G1, G2 and G4.
* **Their axioms**, which must be the standard three.

**Earlier freezes are untouched.**
* Nothing in `StatementsPhase{1,2,3,3b}.lean` or `verification/public_statements.txt`
  changes.
* Phase 4 adds new files under `PearlDoCalculus/Ctf/` and imports the library. It changes
  no existing definition.
* If a unit needs an existing statement to change, that is the owner's decision.

**Who writes what**, as `CLAUDE.md` requires.
* `phases.txt` and the phase files are the owner's.
* M14 proposes the content of `StatementsPhase4.lean` in this note. With the owner's
  go-ahead, it writes the file and the manifest line in one commit.
* The owner runs `scripts/check_phases.sh --baseline phase4`.
* The freezing commit is tagged, and `check_phases.sh` is run again after the tag.

## Freeze proposal (M14, v4.362)

The proposed `verification/StatementsPhase4.lean` is below. It was run with
`lake env lean` at v4.362: 1220 lines of output, no errors, no `brecOn` or
`WellFounded.fix`, and all 40 `#print axioms` lines standard. Compared with the freeze plan
above:

* **Renamed or replaced**, as the units found:
  * `kernels_not_determine` is `Examples.Ctf.kernels_not_determine`.
  * `exo_represent_ctf` and `exo_embed_ctf` became the transfer of identifiability
    (`Ctf/Transfer`, `Ctf/Exo`). The proposal freezes the results it gives,
    `ctfCheck_iff_exo` and `idStar_iff_exo`. The steps `ctfIdentifiable_of_exo` and
    `ctfIdentifiable_exo_of` are in `AxiomCheck.lean`.
  * `twin_joint` is `marginal_twin`, with `twin_rule2`.
  * `prob_ctfFactor` is `pr_factor_eq_marginal`, with `prob_eq_ctfVal`.
  * `not_identifiable_of_inconsistent` is a step of `ctfCheck_complete`, which is frozen.
* **Not done:** `idcStar_iff` (M12, moved to phase 4b) and `cut_identifiable_iff` (CUT's
  "iff"). Added instead: `cut_agree` and `mediation`.
* **Added definitions**, on which the printed ones depend and which no earlier phase
  prints:
  * `Computable.dsepSetB`, with the statement `Computable.dsepSetB_iff`, used by `test4`;
  * the helpers of the check, of its value, of make-cg, ID\*, the twin model and IDC\*, as
    found by a dependency search over the printed statements;
  * the example graphs, models and queries of the sanity theorems.
* **Recursive definitions** (`eval`, `keyEqN`, `idcStarN`, `NInterv.world`) by their
  defining equations, as phase 3b did.
* **Sanity theorems added:** `pns_check`, `ett_check`, `ett_identifiable`,
  `bow_ett_check`, `bow_eff_check`, `fig_check`, `fig2_check`, `incons_makeCg`, and the
  witnesses `g1_witness`, `g2_witness`, `pns_not_identifiable`, `g4_witness`.

**Decisions for the owner.**

1. **Who writes the files.** With the owner's go-ahead, the next step writes this file to
   `verification/StatementsPhase4.lean` and appends the line
   `phase4  v4.363  verification/StatementsPhase4.lean  verification/statements_phase4.txt`
   to `verification/phases.txt`, in one commit tagged `v4.363` (or the owner does it).
   The owner then runs `scripts/check_phases.sh --baseline phase4`, and
   `check_phases.sh` again after the tag.
2. **IDC\* in the freeze.** `idcStar` and `idcStar_sound` are frozen as they are: G4
   repaired, without D9's amendment. Phase 4b would add the amended algorithm under a new
   name, beside the frozen one. Alternatively, `idcStar` waits for phase 4b, and phase 4
   freezes only the twin model.
3. **The witnesses.** `g4_witness` is the witness of a *suspected* erratum. `g1_witness`
   and `g2_witness` are witnesses of repairs that have not yet had the adversarial review.
   Each is frozen as a statement about one graph or model, which holds whatever the
   review decides. The owner may prefer to freeze them after the review.
4. **Internal helpers are left out**, as in phase 3b:
   * the steps of completeness (`Chain.*`, `nameOf_eq_of_slots`, `exists_chain`);
   * the steps of IDC\* (`ratio_step`, `holds_iff_copies`, `holds_move_iff`);
   * the factor calculus (`pr_and_of_disjoint`, `pr_forall_eq_prod`).

   Their axioms are in `AxiomCheck.lean`. The owner may want some of them frozen.
5. **No sanity theorem about `idcStar` itself.** `decide` and `rfl` do not reduce
   `dsepSetB` on the twin graph, so IDC\*'s examples are checked by `#eval` only (v4.359,
   D9). `test4` is frozen through its definition, and the G4 witness is about the
   printed test (`DSeparated`, by `decide`).

```lean
/-
The frozen statements of phase 4 (v4.346–v4.361): structural causal models in
response-function form and their counterfactuals, the Galles-Pearl axioms, the
counterfactual graph and the twin model, the counterfactual check (sound and complete for
identifiability from P*), ID* repaired and equivalent to it, IDC* repaired and sound, and
CLB21's unnesting theorem. `scripts/check_phases.sh` runs this file and compares its
output with `verification/statements_phase4.txt` (see `verification/phases.txt`). No later
step may change any line of that output; only the owner changes this file and the
reference.

The definitions printed are those the statements depend on and that
`verification/PublicStatements.lean` and the earlier phase files do not already freeze
(recursive ones by their defining equations, since `#print` shows their recursion as
`brecOn` and `WellFounded.fix`). The example definitions are those of the sanity
theorems. `Examples.IdcStarG4.g4_witness` is the witness of a *suspected* erratum (G4),
frozen as a statement about one model, not as a claim about the source. The
`#print axioms` lines freeze the axioms as well.
-/
import PearlDoCalculus

set_option pp.fullNames true
set_option pp.proofs false

/-! ## Definitions -/

-- computed d-separation of sets, used by IDC* line 4
#print Computable.dsepSetB
-- the model and its semantics
#print PearlDoCalculus.Ctf.PaVal
#print PearlDoCalculus.Ctf.Resp
#print PearlDoCalculus.Ctf.Profile
#print PearlDoCalculus.Ctf.SCM
#print PearlDoCalculus.Ctf.Interv
#print PearlDoCalculus.Ctf.Atom
#check @PearlDoCalculus.Ctf.eval.eq_def
#print PearlDoCalculus.Ctf.weight
#print PearlDoCalculus.Ctf.Holds
#print PearlDoCalculus.Ctf.prob
#print PearlDoCalculus.Ctf.SCM.toCM
#print PearlDoCalculus.Ctf.indepLaw
#print PearlDoCalculus.Ctf.ofCM
#print PearlDoCalculus.Ctf.ofAssign
#print PearlDoCalculus.Ctf.world
#print PearlDoCalculus.Ctf.noInt
#print PearlDoCalculus.Ctf.Interv.union
-- subscripts
#print PearlDoCalculus.Ctf.Interv.dom
#print PearlDoCalculus.Ctf.ancCut
#print PearlDoCalculus.Ctf.minimize
-- symbolic queries and identifiability
#print PearlDoCalculus.Ctf.SInterv
#print PearlDoCalculus.Ctf.SAtom
#print PearlDoCalculus.Ctf.SQuery
#print PearlDoCalculus.Ctf.SQuery.labelsAt
#print PearlDoCalculus.Ctf.Interp
#print PearlDoCalculus.Ctf.instSub
#print PearlDoCalculus.Ctf.SAtom.inst
#print PearlDoCalculus.Ctf.SQuery.inst
#print PearlDoCalculus.Ctf.SQuery.instF
#print PearlDoCalculus.Ctf.SQuery.Observed
#print PearlDoCalculus.Ctf.ObsSub
#print PearlDoCalculus.Ctf.AgreeStar
#print PearlDoCalculus.Ctf.CtfIdentifiable
#print PearlDoCalculus.Ctf.CtfIdentifiableCond
-- the counterfactual check
#print PearlDoCalculus.Ctf.qvars
#print PearlDoCalculus.Ctf.cstW
#print PearlDoCalculus.Ctf.veqW
#print PearlDoCalculus.Ctf.slotW
#print PearlDoCalculus.Ctf.keyW
#check @PearlDoCalculus.Ctf.keyEqN.eq_def
#print PearlDoCalculus.Ctf.kTop
#print PearlDoCalculus.Ctf.vars
#print PearlDoCalculus.Ctf.verts
#print PearlDoCalculus.Ctf.comp
#print PearlDoCalculus.Ctf.comps
#print PearlDoCalculus.Ctf.slotVarW
#print PearlDoCalculus.Ctf.def6
#print PearlDoCalculus.Ctf.zeroQ
#print PearlDoCalculus.Ctf.ctfCheck
-- the value of an identified query
#print PearlDoCalculus.Ctf.pr
#print PearlDoCalculus.Ctf.doObsPa
#print PearlDoCalculus.Ctf.Asg
#print PearlDoCalculus.Ctf.aval
#print PearlDoCalculus.Ctf.slotVal
#print PearlDoCalculus.Ctf.Good
#print PearlDoCalculus.Ctf.zOf
#print PearlDoCalculus.Ctf.Zero1
#print PearlDoCalculus.Ctf.pstar
#print PearlDoCalculus.Ctf.ctfVal
-- the counterfactual graph (make-cg)
#print PearlDoCalculus.Ctf.cgClass
#print PearlDoCalculus.Ctf.cgNodes
#print PearlDoCalculus.Ctf.cgKnown
#print PearlDoCalculus.Ctf.cgPar
#print PearlDoCalculus.Ctf.Cg
#print PearlDoCalculus.Ctf.makeCg
-- ID*, repaired, and the printed lines it departs from
#print PearlDoCalculus.Ctf.CgVal
#print PearlDoCalculus.Ctf.pval
#print PearlDoCalculus.Ctf.cgEq
#print PearlDoCalculus.Ctf.line8
#print PearlDoCalculus.Ctf.IdStarOut
#print PearlDoCalculus.Ctf.idStar
#print PearlDoCalculus.Ctf.CgWitness
#print PearlDoCalculus.Ctf.lit8Fail
#print PearlDoCalculus.Ctf.nodeVal
#print PearlDoCalculus.Ctf.lit6IllFormed
-- the twin model
#print PearlDoCalculus.Ctf.TwinOK
#print PearlDoCalculus.Ctf.TNode
#print PearlDoCalculus.Ctf.tEdge
#print PearlDoCalculus.Ctf.tRank
#print PearlDoCalculus.Ctf.twinG
#print PearlDoCalculus.Ctf.tβ
#print PearlDoCalculus.Ctf.emptyPa
#print PearlDoCalculus.Ctf.copyArg
#print PearlDoCalculus.Ctf.copyResp
#print PearlDoCalculus.Ctf.twinSCM
#print PearlDoCalculus.Ctf.twinUnit
#print PearlDoCalculus.Ctf.Desc
#print PearlDoCalculus.Ctf.xOf
#print PearlDoCalculus.Ctf.tSet
-- IDC*, repaired
#print PearlDoCalculus.Ctf.copyOf
#print PearlDoCalculus.Ctf.SQuery.copies
#print PearlDoCalculus.Ctf.moveAtom
#print PearlDoCalculus.Ctf.dropC
#print PearlDoCalculus.Ctf.step4
#print PearlDoCalculus.Ctf.subSet
#print PearlDoCalculus.Ctf.test4
#check @PearlDoCalculus.Ctf.idcStarN.eq_def
#print PearlDoCalculus.Ctf.idcStar
-- nested counterfactuals
#print PearlDoCalculus.Ctf.NInterv
#check @PearlDoCalculus.Ctf.NInterv.world.eq_def
#print PearlDoCalculus.Ctf.evalN
#print PearlDoCalculus.Ctf.oneI
-- the example models and queries
#print Examples.Ctf.twoG
#print Examples.Ctf.B2
#print Examples.Ctf.doX
#print Examples.Ctf.pns
#print Examples.Ctf.sx
#print Examples.Ctf.snone
#print Examples.Ctf.pnsQ
#print Examples.Ctf.ettQ
#print Examples.Ctf.g1G
#print Examples.Ctf.bowG
#print Examples.CtfGraph.figG
#print Examples.CtfGraph.figG2
#print Examples.CtfGraph.s0
#print Examples.CtfGraph.s1
#print Examples.CtfGraph.figQ
#print Examples.CtfIdStar.sXZ
#print Examples.CtfIdStar.g1Q
#print Examples.CtfIdStar.g2G
#print Examples.CtfIdStar.g2Q
#print Examples.IdcStarG4.g4G
#print Examples.IdcStarG4.cnt
#print Examples.IdcStarG4.wt
#print Examples.IdcStarG4.quarter
#print Examples.IdcStarG4.getPa
#print Examples.IdcStarG4.g4M
#print Examples.IdcStarG4.asg

/-! ## Statements -/

#check @Computable.dsepSetB_iff
-- the model (item 1)
#check @PearlDoCalculus.Ctf.toCM_ofCM
#check @PearlDoCalculus.Ctf.prob_world
-- the Galles-Pearl axioms (item 2)
#check @PearlDoCalculus.Ctf.effectiveness
#check @PearlDoCalculus.Ctf.composition
#check @PearlDoCalculus.Ctf.consistency
#check @PearlDoCalculus.Ctf.exclusion
#check @PearlDoCalculus.Ctf.reversibility
-- make-cg and the twin model (item 3)
#check @PearlDoCalculus.Ctf.minimize_minimize
#check @PearlDoCalculus.Ctf.makeCg_merge
#check @PearlDoCalculus.Ctf.prob_eq_zero_of_inconsistent
#check @PearlDoCalculus.Ctf.marginal_twin
#check @PearlDoCalculus.Ctf.twin_rule2
-- the check, ID* and IDC* (item 4)
#check @PearlDoCalculus.Ctf.pr_factor_eq_marginal
#check @PearlDoCalculus.Ctf.prob_eq_ctfVal
#check @PearlDoCalculus.Ctf.ctfCheck_sound
#check @PearlDoCalculus.Ctf.ctfCheck_complete
#check @PearlDoCalculus.Ctf.ctfCheck_iff
#check @PearlDoCalculus.Ctf.ctfCheck_iff_exo
#check @PearlDoCalculus.Ctf.idStar_eq
#check @PearlDoCalculus.Ctf.idStar_iff
#check @PearlDoCalculus.Ctf.idStar_iff_exo
#check @PearlDoCalculus.Ctf.not_identifiable_iff_cgWitness
#check @PearlDoCalculus.Ctf.idcStar_sound
-- nested counterfactuals (item 5)
#check @PearlDoCalculus.Ctf.cut
#check @PearlDoCalculus.Ctf.cut_agree
#check @PearlDoCalculus.Ctf.mediation
-- sanity theorems, and the witnesses G1, G2 and G4
#check @Examples.Ctf.kernels_not_determine
#check @Examples.Ctf.pns_check
#check @Examples.Ctf.ett_check
#check @Examples.Ctf.ett_identifiable
#check @Examples.Ctf.bow_ett_check
#check @Examples.Ctf.bow_eff_check
#check @Examples.CtfGraph.fig_check
#check @Examples.CtfGraph.fig2_check
#check @Examples.CtfGraph.incons_makeCg
#check @Examples.CtfIdStar.g1_witness
#check @Examples.CtfIdStar.g2_witness
#check @Examples.CtfIdStar.pns_not_identifiable
#check @Examples.IdcStarG4.g4_witness

/-! ## Axioms -/

#print axioms Computable.dsepSetB_iff
#print axioms PearlDoCalculus.Ctf.toCM_ofCM
#print axioms PearlDoCalculus.Ctf.prob_world
#print axioms PearlDoCalculus.Ctf.effectiveness
#print axioms PearlDoCalculus.Ctf.composition
#print axioms PearlDoCalculus.Ctf.consistency
#print axioms PearlDoCalculus.Ctf.exclusion
#print axioms PearlDoCalculus.Ctf.reversibility
#print axioms PearlDoCalculus.Ctf.minimize_minimize
#print axioms PearlDoCalculus.Ctf.makeCg_merge
#print axioms PearlDoCalculus.Ctf.prob_eq_zero_of_inconsistent
#print axioms PearlDoCalculus.Ctf.marginal_twin
#print axioms PearlDoCalculus.Ctf.twin_rule2
#print axioms PearlDoCalculus.Ctf.pr_factor_eq_marginal
#print axioms PearlDoCalculus.Ctf.prob_eq_ctfVal
#print axioms PearlDoCalculus.Ctf.ctfCheck_sound
#print axioms PearlDoCalculus.Ctf.ctfCheck_complete
#print axioms PearlDoCalculus.Ctf.ctfCheck_iff
#print axioms PearlDoCalculus.Ctf.ctfCheck_iff_exo
#print axioms PearlDoCalculus.Ctf.idStar_eq
#print axioms PearlDoCalculus.Ctf.idStar_iff
#print axioms PearlDoCalculus.Ctf.idStar_iff_exo
#print axioms PearlDoCalculus.Ctf.not_identifiable_iff_cgWitness
#print axioms PearlDoCalculus.Ctf.idcStar_sound
#print axioms PearlDoCalculus.Ctf.cut
#print axioms PearlDoCalculus.Ctf.cut_agree
#print axioms PearlDoCalculus.Ctf.mediation
#print axioms Examples.Ctf.kernels_not_determine
#print axioms Examples.Ctf.pns_check
#print axioms Examples.Ctf.ett_check
#print axioms Examples.Ctf.ett_identifiable
#print axioms Examples.Ctf.bow_ett_check
#print axioms Examples.Ctf.bow_eff_check
#print axioms Examples.CtfGraph.fig_check
#print axioms Examples.CtfGraph.fig2_check
#print axioms Examples.CtfGraph.incons_makeCg
#print axioms Examples.CtfIdStar.g1_witness
#print axioms Examples.CtfIdStar.g2_witness
#print axioms Examples.CtfIdStar.pns_not_identifiable
#print axioms Examples.IdcStarG4.g4_witness
```

**The owner's decisions on the proposal** (4 December 2026, after v4.362):
1. Write `verification/StatementsPhase4.lean` and the `phase4` line in `phases.txt` at
   v4.363. The owner runs the baseline.
2. Option A: `idcStar` is frozen as it is, with G4 repaired, and `idcStar_sound`. Phase 4b
   adds the amended algorithm under a new name.
3. The witnesses of G1, G2 and G4 are frozen now, still worded as suspected errata.
4. The internal helpers are left out.
5. The docs say that IDC\*'s examples are checked by `#eval` only.

## Decisions

The owner's answers, 4 December 2026:

1. **The model**: response-function SCMs on the library's `DAG V`, latents included.
2. **Symbolic queries**, with identifiability over injective interpretations and the main
   theorem in the `∀ α` form of `Hedge.idCheck_iff`.
3. **The route**: CLB21's ctf-factor check as the primary algorithm; ID\*, repaired as in
   G1–G3, proved equivalent to it.
4. **The repairs**: Lean witnesses for G1, G2 and G4 in `Examples/`. Nothing goes into
   `docs/results.md` as a finding until the witnesses exist and an adversarial review has
   been done. G4 may be unpublished, so it is called a *suspected erratum* everywhere
   until then.
5. **M12** (conditional completeness) is in phase 4. The work stops for the owner's
   decision if it passes about 3 000 lines. *Superseded on 4 December 2026, after M11:*
   D9 first, then M12 moves to a phase 4b (Progress, v4.360; G6).
6. **Nested counterfactuals**: natural interventions and CUT over P\* as the last unit
   (M13); identification from arbitrary experiments in a later phase.
7. **GP98 Theorem 4** is left out.
8. **Causalean**: no pull request for now; PR #17 must be reviewed first.
9. **Positivity**: of the observed law, as in `Identification.Identifiable`.

The units run in the order of the note without a stop, unless a check finds a
counterexample or something needs the owner's decision; the phase stops before the
freeze.

## Progress

* `v4.345`: this note, with `verification/phase4_checks.py` and its output.
* `v4.346`, **M1**: `Ctf/Model.lean` and `Examples/Ctf.lean`. `SCM` (with `resp` only),
  `Profile`, `Interv`, `eval` (`eval_of_some`, `eval_of_none`), `Atom`, `weight`,
  `Holds`, `prob`, `SCM.toCM`, `indepLaw`, `ofCM`, `toCM_ofCM`, `evalAll_eq_iff`,
  `sum_evalAll` and `prob_world`. In `Examples/Ctf`: `kernels_not_determine` (D1) on
  `X → Y`, with `toCM_mA_eq_mB`, `prob_mA_pns = 0` and `prob_mB_pns_ne_zero`.
  Changes from the sketch:
  * `SCM` has no `fin` and `deq` fields. `prob` is a `tsum`, which needs no `Fintype`,
    and the theorems take `[∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)]` as instance
    arguments. So `CtfIdentifiable` will take them too, and `∀ α` in the main theorem
    will quantify over them.
  * `prob_world` needs no disjointness of `X` and `Y`: on `X ∩ Y` both sides are point
    masses at `x`.
  * `cm_ext`: two causal models with the same kernels are equal.
* `v4.347`, **M3**: `Ctf/Axioms.lean`. `effectiveness`; composition in its general form
  `eval_eq_of_agrees` (at every vertex the second intervention agrees with the first or
  sets the value it produces), with `composition_single` (GP98 Property 1) and
  `composition` for sets through `Interv.union`; `consistency` (Corollary 1, with the
  factual world `noInt`); `eval_local` and `exclusion`; `reversibility` (Property 3).
  In probability: `prob_congr`, `prob_cons_of_eq` and `prob_cons_of_ne` (effectiveness:
  ID\* lines 2 and 3), `obs` with `holds_obs_iff`, `prob_consistency`
  (`P(Y_x = y, X = x) = P(Y = y, X = x)`), `prob_append_le`, `prob_append_comm` and
  `prob_two_worlds_le` (`P(y_x, y'_{x'}) ≤ min(P_x(y), P_{x'}(y'))`). Changes from the
  sketch:
  * `exclusion` takes a set `S` closed under parents and a `w ∉ S`, rather than
    reachability in a cut graph. It is the form the proofs need, and it needs no new graph
    notion.
  * `reversibility` needs only `y ≠ w`, no hypothesis on `x`. It splits on the ranks: if
    `w` does not have smaller rank than `y`, exclusion with the vertices below `y`; if it
    does, exclusion with the vertices below `w`, then composition.
  * Composition for sets needs no disjointness: where both interventions set a vertex,
    the first wins, and the hypothesis makes the second agree.
* `v4.348`, **M4**: `Ctf/Ancestral.lean`. `eval_local_cut` (locality with closure only
  at vertices not intervened); `Interv.dom`; `ancCut G X v`, the ancestors of `v` in
  `G_{X̄}`, computed by the library's `IdAlgo.ancIn` on `cutIn G X`, with `ancCut_closed`;
  `minimize` and `eval_minimize` (CLB21 Lemma 2); `parVal` and `eval_eq_parVal`, and
  `doPa` with `eval_doPa` and `eval_eq_doPa` (CLB21 Theorem 1, one event at a time: a
  ctf-factor event `W_{pa} = w` is the response event `r_W(pa) = w`); `prob_eq_sum`
  (marginalization). In `Examples/Ctf`: G1's graph `g1G` and `g1_ancCut`, by `decide`.
  Theorem 1 for a whole ancestral set needs the ancestral closure, which is part of the
  check, so it moves to M5.
* `v4.349`, **M5a**: `Ctf/Factor.lean`, the semantic half of M5. M5 is split in two:
  M5a has the probability facts, M5b the symbolic check and its soundness.
  * `pr M E`, the probability of an event given as a predicate (`prob_eq_pr`);
    `sum_weight`; marginalization over a finite family (`pr_eq_sum_fun`).
  * CLB21 Theorem 2: events that depend on disjoint sets of response functions are
    independent (`DependsOn`, `pr_and_of_disjoint`, `pr_forall_eq_prod`), by the
    involution on pairs of units that swaps their response functions on one set.
  * CLB21 Theorem 3, the "if" half: with root latents, the ctf-factor events of an
    observed set `C`, with the observed parents set to `z` (`doObsPa`), hold exactly when
    `C = z` under `do(Uᶜ ∖ C = z)` (`factor_iff_world`), so their probability is that
    marginal of the kernels (`pr_factor_eq_marginal`). A factor of `C` depends only on
    the response functions of `C` and of its latent parents (`dependsOn_factor`).
  * The symbolic check, prototyped before the Lean version in
    `verification/phase4_symbolic.py`. The check: forced unification of labels (a fresh
    label takes the label of an atom with the same vertex and parent labels; two
    constants give 0), then Def. 6 on the generic term. On 18 000 random queries it
    agrees with the concrete ctfID of `phase4_checks.py` except in 2 cases. In both, the
    symbolic check fails and the binary concrete check passes, because two values
    exhaust a fresh label: with a third value the summand is a joint of one response
    function at three inputs. That is the dependence on the value sets that the `∀ α`
    form removes. In no case does the symbolic check pass where the concrete one fails.
    Identifying labels keeps Def. 6 or makes the term 0, so the generic term decides
    for every interpretation.
* `v4.350`, **M5b**: `Ctf/Query.lean` and `Ctf/Check.lean`, the symbolic check and its
  soundness `ctfCheck_sound : ctfCheck G U q = true → ∀ α, CtfIdentifiable G U α q`, for
  root latents and observed queries. Deviations from the plan above:
  * The check runs on `(G, U)` with root latents (`hroot`), as `IdAlgo.idCheck` does,
    not on an ADMG `proj G U`. General latents come through `exo` (unit M2).
  * A symbolic intervention is a function `SInterv V := V → Option ℕ`, not a list; the
    name `Sub` clashes with Mathlib's subtraction class.
  * The formula is semantic: `ctfVal ι Pst`, a sum over consistent assignments `Good`,
    which does not depend on the model, of products over the c-components of the P\*
    terms `pstar U M C z = P_{z}(C = z)` under `do(Uᶜ ∖ C = z)`
    (`prob_eq_ctfVal`). There is no syntactic `ctfFormula`; identifiability follows
    from `AgreeStar` directly.
  * The unification of labels is computed once per rank, by a key equality with fuel
    (`keyEqN`): two variables of one vertex are key-equal when every observed parent
    has equal labels, where a parent's labels are equal when they are equal constants,
    key-equal variables, or a variable with a constant (an event key-equal to it).
    Soundness holds at every fuel, so it needs no bound; completeness (M8) will need the
    fuel `Fintype.card V` to be enough.
  * Definition 6 is checked pairwise over the variables of one c-component (`def6`):
    equal parent labels, and parent labels equal to the variables of the parents in the
    component. The check also answers yes when the query is `0` (`zeroQ`, with
    `prob_zero_of_zeroQ`).
  * Positivity is not used by soundness.
  * Sanity theorems by `decide` in `Examples/Ctf`: PNS fails on `X → Y`; the effect of
    treatment on the treated passes on `X → Y` and fails on the bow; `P(Y_x)` passes on
    the bow.
* `v4.351`, **M7a**, and a change of route for completeness. CLB21's chain Lemma 5,
  Lemma 4, Lemma 1, Cor. 1 transforms models four times. Lemma 4's domain enlargement
  also leaves open which bit the *other* variables of the enlarged vertex take: with
  several worlds of one vertex, a summed variable can take a value that another variable
  of that vertex is set to, and the weights `(α−β)/4` need not dominate that term
  [analysis, not checked numerically; it is not needed below, so it stays a question].
  The route used instead is one direct construction, **completeness by success bits**:
  * The value of an observed vertex is a *name* or junk. Names are the classes of the
    check's unification: a variable's constant, or a representative of its key class
    (`nameOf`), and a parent slot is named by its constant or variable (`slotName`).
  * At an argument whose observed parents carry the names of a key class of the vertex,
    the response is that class's name if its *success bit* is 1 and junk if it is 0. At
    every other argument it is junk. Junk spreads to every descendant that reads it, so
    an event holds only if every variable below it succeeds: the sum over the summed
    variables collapses to one term, and the query holds exactly when every success bit
    of the check's variables is 1. Label sharing between variables of different key
    classes needs no special case: they have different success bits and one name.
  * Every success bit is 1 except along a chain `(W_0, τ_0), …, (W_m, τ_m)` of key
    classes: the two ends are a failed Definition 6 pair, consecutive vertices share a
    latent parent (or `m = 1` and `W_0 = W_1`, through the vertex's own randomness), and
    the vertices are distinct. With independent uniform edge bits `y_j`, `s_0 = y_0`,
    `s_i = y_{i-1} ⊕ y_i`, `s_m = y_{m-1} ⊕ c`. One choice of `c` gives the query
    probability `2^{-m}`, the other `0`.
  * P\* is the same for both `c`: one world puts each vertex at one argument, and the
    failed Definition 6 pair cannot be at its two arguments in one world (D1: a common
    parent with two names; D2: a parent whose name is not the other end's). So a world
    reads a proper subset of the chain bits, and flipping every edge bit (or none) maps
    one model's units to the other's.
  * Positivity: every observed vertex answers, with probability `δ`, a uniform constant.
    The observed law is then positive; P\* agreement survives (the flip does not touch the
    noise), and for small `δ` the query probabilities stay apart
    (`≥ (1-δ)^n 2^{-m}` against `≤ 1 - (1-δ)^n`).
  * Prototype: `verification/phase4_complete.py` ports the check from the Lean text and
    tests the construction on every failed Definition 6 pair of 250 random failing
    queries (1 239 countermodel pairs, chains of length 1 to 3): names well defined,
    all-success evaluation equal to the names, P\* equal under every intervention at
    every value including junk, query `2^{-m}` against `0`. Output in
    `phase4_complete_output.txt`.

  The units become M7a (`Ctf/Names.lean`: the unification is an equivalence, and its
  names), M7b (`Ctf/Inconsistent.lean`: the success-bit models, the collapse, P\*
  agreement) and M8 (`Ctf/Complete.lean`: the chain from a failed pair, positivity,
  `ctfCheck_complete`, `ctfCheck_iff`). No ternary variables and no case analysis (i)/(ii)
  are needed.

  M7a itself: key equality reads its fuel only at the parents, so it is constant once the
  fuel reaches the number of ancestors (`keyEqN_stable`, `keyW_kTop`); it is reflexive
  with enough fuel, symmetric at every fuel and, when the query is not `0`, transitive
  (`keyEqN_trans`; two constants of one variable would be a `zeroQ` pair,
  `cstW_unique`). Names (`Name`, `nameOf`, `slotName`): equal names give a true slot test
  (`slotW_of_slotName`, `slotVarW_of_slotName`), equal parent names give equal names
  (`nameOf_eq_of_slots`), an event is named by its value (`nameOf_qvars`).
* `v4.352`, **the Lean witness of G4** (`Examples/IdcStarG4.lean`), done before M7b at the
  owner's request. On `Z ↔ C ↔ Y` (two latent roots, no directed edges between observed
  vertices) and the query `P(y | z, c)`, line 4's test for the evidence `z`, as printed
  (no conditioning set; `Z` has no outgoing edges), holds: `Y` and `Z` are d-separated
  given `∅` (`g4_line4_test`, by `decide`). Given `C` they are not
  (`g4_line4_test_cond`). So line 4 moves `z` into the subscript, and its answer
  `P(y_z | c)` is `P(y | c)` in every model of this graph. In a model with a positive
  observed law (`g4M`, `g4_positive`: fair latent coins, `Z`, `C`, `Y` equal to `U₁`,
  `U₁ xor U₂`, `U₂` with probability `3/4`), `P(Y = 0 | Z = 0, C = 0) = 9/16` and
  `P(Y = 0 | C = 0) = 1/2` (`g4_values`, `g4_witness`). The values are not D6a's `1/9`
  and `1/12`: that model is random, and this one has kernels in quarters, so every
  marginal is a count over 1 024, checked by `decide`. G4 remains a *suspected* erratum
  until the adversarial review the owner asked for (question 4); nothing goes into
  `docs/results.md` before that. The witness shows the printed test passing and the two
  conditionals differing; that the step from `P(y | z, c)` to `P(y_z | c)` is line 4's
  action is read from the published pseudocode, not formalized (there is no `idcStar` in
  Lean yet; unit M11).
* `v4.353`, **unit M7b** (`Ctf/SeedModel.lean`, `Ctf/Inconsistent.lean`): the
  countermodels, built from an abstract chain (`Chain`) rather than from the query, so
  that M8 only has to produce a chain and the table of names. Values are
  `Option N × (Fin m → Bool)`: a name or junk, and the bits of a latent. Each vertex
  draws a seed (bits, a noise flag with probability `δ`, a uniform noise value);
  `pr_seedSCM` writes every probability as a sum over seeds. The edge bit `yⱼ` is
  coordinate `j` of the seed of the source `z j` (the coordinate trick, so a latent shared
  by two links needs no special case), `yₘ = c`, and the success bits are `s₀ = y₀`,
  `sᵢ = (yᵢ₋₁ == yᵢ)`; they are all `1` only when `c = true`. P\* agreement
  (`Chain.agree`) is proved world by world through `holds_world_iff_resp`: if the world
  does not read the first element, the flip of every edge bit is a weight-preserving
  bijection of the seeds; if it does, D1 makes reading the last element impossible, and
  D2 makes the last vertex's condition false in both models unless its noise flag is
  set. Positivity (`Chain.marginal_ne_zero`) uses the noise flags; `Chain.pr_ge` and
  `Chain.pr_le` bound the effect of noise by `1 - (1 - δ)ⁿ`. The query side (the collapse,
  the all-success evaluation, and the chain from a failed Definition 6 pair) is unit M8.
* `v4.354`, **unit M8** (`Ctf/ChainOf.lean`, `Ctf/Complete.lean`): **completeness**,
  `ctfCheck_complete`, and the decision theorem `ctfCheck_iff`: for root latents and an
  observed query, `ctfCheck G U q = true` exactly when the query is identifiable from P\*
  for every finite set of values. The chain comes from a failed Definition 6 pair
  (`bad_of_def6`, `exists_chain`): a shortest path in the c-component (`reach_of_comp`,
  through `ccIn`, and `exists_inj_path`, by minimal length, so its vertices are distinct),
  or `W`'s own randomness when both variables are of `W`. The table of names `tab` names
  a variable by its name (`tab_eq`, from `nameOf_eq_of_slots`) and answers junk to junk
  (`tab_none`). The labels are interpreted as their own names (`iota`). Without noise and
  with the flags off: every variable takes its name or junk (`named_or_junk`); if the
  query holds, every variable takes its name, by `ancCut_least` from each event
  (`named_of_holds`), so every chain element is read with success bit `1`
  (`sg_of_holds`); conversely, all success bits `1` give all names and the query
  (`named_of_sg`, `holds_of_sg`). So the query has probability `0` with `c = false` and
  at least the weight of the seeds of ones with `c = true`; `exists_delta` (continuity in
  `ℝ≥0∞`) picks the noise. The question about CLB21 Lemma 4 recorded under `v4.351` does
  not arise: the route does not use Lemma 4. Unit M2 (every latent DAG) is next.
* `v4.355`, **unit M2** (`Ctf/Transfer.lean`, `Ctf/Exo.lean`): **every latent DAG**,
  `ctfCheck_iff_exo`: the check run on `exo G U` passes exactly when the query is
  identifiable from P\* on `G` for every finite set of values. `Ctf/Transfer` proves once
  that identifiability transfers back along a *pointwise simulation* (`Sim`: lifted
  response functions, bijections of the observed values, and the same observed potential
  responses under every observed intervention): the lifted models (`liftM`, seed models)
  have the same probabilities of observed queries and worlds, agree on P\* and keep a
  positive observed law (`ctfIdentifiable_of_sim`). A8\* (`simA8`) lifts a unit on `G` to
  `exo G U` with response functions as latent values (`respTypes`, `evalL`); A4\*
  (`simA4`) lifts a unit on `exo G U` to `G` with carried values (`embedTypes`,
  `outVal`, `readPa`; every carried value is the potential response, `eval_liftA4`).
  Both are proved by induction on the rank, pointwise, with no coupling to preserve, as
  the design note expected; the queries need no relabelling, since they mention only
  observed vertices, whose value types are mapped by bijections.
* `v4.356`, **unit M6** (`Ctf/Graph.lean`, `Examples/CtfGraph.lean`): **make-cg**. The
  copies are the check's variables, each with its subscript minimized, which is the
  repair G1. Two copies of one vertex are merged by the check's key equality, SP08
  Lemma 24 iterated from the top. That equality is an equivalence when the query is not
  `0` (`Ctf/Names`), so the nodes are its classes (`cgClass`, `cgNodes`). A node has a
  known value when it is merged with an event (`cgKnown`). Parents fixed by the subscript
  are not nodes (T22's "omit the fixed version"), and the other parents are copies
  (`cgPar`). make-cg returns `none`, INCONSISTENT, exactly when the query is `0`.
  Soundness is pointwise:
  * merged copies are equal wherever the query holds (`makeCg_merge`);
  * a known value is taken (`makeCg_known`);
  * INCONSISTENT has probability `0` (`prob_eq_zero_of_inconsistent`).

  The design note's `twin_joint` and `twin_condIndep` are unit M9.

  **The sanity example is T22's, not SP08 Fig. 9.** The source copies read for this note
  do not give Fig. 9's graph in a form I could check. So the running example is T22's:
  * the graph `Y ↔ X → W → Y ← Z ← D`;
  * the query `P(y_x, x', z_d, d)`, which is the conjunction γ ∧ δ of SP08's
    `P(y_x | x', z_d, d)`.

  By `decide`, the result matches T22's text:
  * `Z` and `Z_d` merge (T22's `Z_x` is `Z` after minimization);
  * `W_x` and `Y_x` stay separate;
  * the graph has five nodes;
  * the query passes the check, and fails with `X → Y` added, as T22's `identifiable`
    reports for `g1` and `g2`.

  Two smaller examples: the w-graph has two `Y` nodes, and `P(y_x, y'_x)` is INCONSISTENT.
* `v4.357`, **unit M10** (`Ctf/IdStar.lean`, `Examples/CtfIdStar.lean`): **ID\*, repaired,
  is the check.** ID\* runs on the graph of `Ctf/Graph`, which applies G1. With G2,
  line 6 subscripts each node by its own parents' values in the graph (`pval`). With G3,
  line 6 sums over the nodes without a known value and splits the graph into its
  c-components, and each component then goes to lines 7–9. A value in the graph is a label
  or a summed node, and two values are equal when they are the same label, the same node,
  or a node and its known label (`cgEq`).
  * **The equivalence.** Line 8 (`line8`) equals Definition 6 value by value
    (`line8_eq_def6`):
    * equality of nodes is the check's key equality (`cgClass_eq_iff`);
    * a known label is a constant (`cgKnown_eq_some_iff`).

    So ID\* succeeds exactly when the check passes (`idStar_eq`). Its decision on every
    latent DAG (`idStar_iff_exo`) and its value (`prob_of_idStar_prod`, the check's
    `ctfVal`) follow. SP08 Thm 32's criterion is the failure of line 8 (`CgWitness`,
    `not_identifiable_iff_cgWitness`).
  * **This is ID\* unrolled one level.** The recursive call of line 6 is not re-run
    through make-cg. It is evaluated as lines 7–9 on the component, whose nodes all have
    values and which is one c-component [analysis, in the module docstring]. A recursive
    run on symbolic labels would be wrong: distinct labels mean distinct values, but the
    sum in line 6 includes the terms where two summed nodes are equal.
  * **The reading of line 8.** The printed line is "x ∈ sub(S), x′ ∈ ev(S)". It does not
    see a conflict between two subscript values. On the w-graph `P(y_x, y'_{x'})` on
    `X → Y` it passes (`pns_lit8`), although the query is not identifiable
    (`pns_not_identifiable`). The formalization reads line 8 as SP08 Thm 32 states the
    criterion ("X is also a parent of another node in S and is set to another value x′"),
    as `verification/phase4_checks.py` did all along. This is a reading, like G3, not a
    new problem: Thm 32 in the same paper has both conflicts.
  * **The witnesses**, by `decide` together with the repaired ID\*:
    * G1 (`g1_witness`): on `X → Z → Y`, `X ↔ Y`, the printed line 8 on the unminimized
      events fails on `P(y_{x,z}, x')`, which is identifiable.
    * G2 (`g2_witness`): on `X → W → Y`, `X ↔ Y`, the literal line-6 subscript of `W_x`
      sets `X` to both `x'` and `x` in `P(x', y_x)`, which is identifiable.

    Per the owner's decision (question 4), G1 and G2 go into `docs/results.md` only after
    an adversarial review.
* `v4.358`, **unit M9** (`Ctf/Twin.lean`): **the twin model.**
  * **The graph** (`twinG`): one node for each copy in a set `K`, and one response node
    for each vertex. `K` satisfies `TwinOK`, as the check's variables do. A copy's parents
    are its vertex's response node, its latent parents' response nodes, and the copies of
    its free observed parents.
  * **The model** (`twinSCM`): the response nodes are drawn from `M`, and the copies are
    deterministic. Its probabilities are those of `M` (`pr_twin`).
  * **Every copy is its potential response** (`eval_twin`), also under `do(Y_t = a)`.
    The copies whose `Y`-copy is `Y_t` (`Desc`) get `Y := a` added to their subscripts
    (`xOf`), and the others keep theirs. This is the substitution of the repaired line 4
    (G4), for γ and δ alike, here as a theorem about the model.
  * **Rule 2 transferred** (`twin_rule2`): the library's `rule2_core` in the twin model,
    read back in `M` as a product identity between probabilities of copies. With `A` the
    copies of γ and `B` those of δ, this is IDC\* line 4.

  **A change from this note: the unmerged copies.** The note proposed the twin model on
  the merged counterfactual graph. A merge holds only on the event of the query, so that
  graph is a causal diagram of a conditioned model; this is item 3's caveat. The copies
  themselves form a causal model outright.

  **D8** (`verification/phase4_twin_check.py`, output committed) compares the two readings
  of line 4 on D6's random queries, 300 graphs and 1 209 queries:
  * both succeed on 929 queries and both fail on 277;
  * one query succeeds only with merges, and two only without;
  * neither reading gives a wrong value.

  So neither reading contains the other. Whether IDC\* is complete under either reading is
  M12's question.
* `v4.359`, **unit M11** (`Ctf/Idc.lean`): **IDC\*, repaired, and its soundness.**
  * **Line 4** (`test4`, `step4`). An event `e ∈ δ` with copy `c` (its vertex under its
    subscript minimized) moves when:
    * `e` does not set its own vertex;
    * `c` is not a copy of γ;
    * the copies of γ and `c` are d-separated by the other copies of δ, in the twin
      graph of the check's variables without the edges out of `c`.

    Moving drops the events of δ with copy `c`. Every remaining event of γ and δ whose
    copy has `c` as its `Y`-copy (`Desc`) gets `Y := e.val` in its subscript
    (`moveAtom`). This is item 4's repair, both parts: the conditioning set in the test,
    and the substitution in δ as well as in γ.
  * **Lines 3 and 5.** Line 3: if the check's `zeroQ` holds for `γ ∧ δ`, the answer is
    `0`. Line 5: the check (`ctfCheck`) for `γ ∧ δ` and for `δ`. `idcStar` runs line 4 at
    most `|δ|` times.
  * **The definition of success** (`CtfIdentifiableCond`). Any two models that agree on
    P\*, the first with a positive observed law, give `P(γ | δ)` the same value, whenever
    both give δ a positive probability.
  * **Soundness** (`idcStar_sound`). One step of line 4 keeps the conditional
    probability in every model where δ is possible, and keeps δ possible (`ratio_step`).
    The proof reads the events through their copies (`holds_iff_copies`,
    `holds_move_iff`) and applies `twin_rule2`. Composition gives `P(c, B) ≤ P(B')`, which
    keeps the denominator positive.
  * **Examples, by evaluation only.** `decide` and `rfl` do not reduce `dsepSetB` on the
    twin graph: the kernel gets stuck. So the following were checked with `#eval`, not
    in Lean proofs:
    * `P(y_x | x′)` on `X → Y` is identifiable (line 4 moves `x′`);
    * on the bow graph it is not;
    * `P(y_x | y′_{x′})` on `X → Y` is not;
    * on G4's graph `Z ↔ C ↔ Y`, line 4 does **not** move `z` in `P(y | z, c)`. This is
      the case where the printed line 4 errs (`Examples/IdcStarG4`). The query still
      succeeds by line 5.

    Finding why the reduction gets stuck is left as a separate item.
  * **Also in this unit:** the edge relation's decidability instance in `Ctf/Twin` is now
    by cases on the nodes, so that it reduces.
* `v4.360`, **check D9** (`verification/phase4_idc_reference.py`, output and Lean cache
  committed): **a reference for conditional identifiability, by CLB21 Lemma 3**, against
  IDC\*. This is the owner's decision on M12 of 4 December 2026: D9 first, M12 to a
  phase 4b, then M13 and M14.
  * **The queries** are D8's: 1 209 queries on 300 random graphs.
  * **(a) Lean against D8's Python.**
    * Lean's `#eval` is slow:
      * subscripts are closures, and `minimize` recomputes ancestor sets each time one is
        applied, so `vars` takes 8–20 s on six vertices;
      * the check's key equality recurses with fuel `|V|` without memoization, about
        80 s for one check.

      So Lean runs on a fixed sample of 37 queries on at most six Lean vertices,
      including every small query where D8's readings or line-5 variants differ. It runs
      lines 3 and 4 with its own definitions (`zeroQ`, `test4`, `step4`), and the pair
      that line 5 gets is compared with Python's.
    * **36 of 36 pairs agree** (one query timed out). With line 5 applied by Python's
      check, the decision agrees with the Python reading `t` on all 36.
    * D8's own line 5 is not Lean's: its denominator is a sum over the values of γ.
      They differ on 20 of the 1 209 queries (14 in the sample).
    * The full `idcStar` was run on 9 small queries: 7 agree, 1 timed out, and 1
      differs. The difference is in the values, not the algorithm: Python decides with
      binary values, Lean for every set of values. On that query the binary case split
      over `V1` makes the probability 0, but a third value of `V1` frees `V2_{v1}`.
      **So D9's counts are for binary values.** E1–E3 below are argued for every set of
      values.
  * **(b) The reference, and a suspected gap in CLB21 Lemma 3.** The reference
    implements Def. 7 (ancestral components), D\* and the ctf-factor of Lemma 3, and
    decides the factor with Python's check. Eq. (25) itself is also computed in each
    model and compared with the true conditional.
    * **Def. 7 must merge copies of one vertex.** With merges only on a shared
      counterfactual variable or a bidirected edge (`lit`), Eq. (25) is wrong on 45
      queries. With merges also on a shared vertex (`litv`, `mrg`), it is right on every
      query checked. The two copies share `ε_V`, and Lemma 6's proof needs them in one
      component.
    * **"The factor is identifiable" has two readings, and Lemma 3's "if and only if"
      fails under each.**
      * Read as *a function of every value of d\* ∖ x\**, including γ's values (`mrg`),
        the "only if" half fails. **E1**: on `X → Y`, `X ↔ Y`, the query is
        `P(X = x | Y_x = y)`.
        * It is identifiable, as `P(x, y) / P_x(y)`. IDC\* returns that value: 48/91
          in the test model.
        * But Lemma 3's factor `P(X = x′, Y_x = y)` is not identifiable at `x′ ≠ x`, when
          `X` has at least three values. *Corrected at v4.364:* with binary `X` the factor
          is identifiable, as `P_x(y) − P(x, y)`.
        * The proof's step "ρ(y, x) = P(y | x) ρ(x)" (R-79, Eq. 64) uses only the given
          y. In D9, 19 queries are of this kind: `mrg` says non-identifiable, and the
          twin IDC\* identifies them.
      * Read as *identifiable at the given y\** (`mrgg`), the "if" half fails. **E3**:
        `1 → 2`, `1 → 3`, `2 → 3`, `0 ↔ 1`, `1 ↔ 3`, and the query
        `P(V1 = 0 | V2 = 0, V3 = 1, V3_{v1=0, v2=0} = 1)`.
        * At `V1 = 0` the factor merges `V3` with `V3_{v1=0,v2=0}` and is identifiable.
        * At `V1 = 1`, which the denominator needs, it is not.
        * A coupling witness shows the query is not identifiable. D9 has 5 such queries.
      * The correct criterion seems to be in between: it needs the numerator and the
        denominator of Eq. (25), or their ratio. It is not decidable term by term.
    * This is reported as a **suspected gap in CLB21 Lemma 3**. The owner named it
      **G7** after v4.363. It needs an adversarial review, and nothing goes into
      `docs/results.md`.
  * **(c) Witnesses of non-identifiability.** Three couplings of one model's response
    functions share all kernels, so they agree on P\*. Positivity of the observed law
    and the possibility of δ are checked. 174 queries have a witness.
  * **(d) The algorithms.** "Certainly identifiable" means one of:
    * `mrg` says so (the "if" half under `mrg` is a ratio of sums of identifiable terms);
    * `t` succeeds (`idcStar_sound`).

    | | succeeds | fails, with a witness | fails, certainly identifiable | fails, open | wrong values |
    |---|---|---|---|---|---|
    | `m`, merged line 4 (D6) | 930 | 174 | 22 | 83 | 0 |
    | `t`, as in Lean | 951 | 174 | 1 (E2, G6) | 83 | 0 |
    | `a`, amended | 952 | 174 | 0 | 83 | 0 |

    No algorithm succeeds on a query with a witness.
  * **Consequences.**
    * G6 (above) is a suspected finding.
    * The amendment closes every certain gap D9 found. The 83 open failures are queries
      where the reference says "not identifiable", but under the reading shown wrong by
      E1. So D9 cannot decide them.
    * **M12 moves to a phase 4b** (`docs/roadmap.md`). It needs:
      * a correct conditional criterion (Lemma 3 repaired);
      * the amended IDC\* in Lean, with its soundness (`idcStar_sound` plus
        `makeCg_merge`);
      * an exact decision procedure for the 83 open queries, before any completeness
        proof is attempted.
* `v4.361`, **unit M13** (`Ctf/Nested.lean`, 187 lines): **nested counterfactuals**.
  * `NInterv` is a tree: a plain intervention, a constant at `w`, or a natural node
    `w := w_m`. Its world in a unit (`NInterv.world`) is a plain intervention, by
    structural recursion; the risk the note named (termination) did not arise.
  * `Ctf.cut`: CUT's equation (CLB21 Thm 4), for any event on the unit beside the query,
    so it can be applied once per natural node. `Ctf.cut_agree`: if two models agree on
    every term, they agree on the nested query. CUT's "iff" (Lemma 4 along a path) is
    not formalized, as the note planned.
  * `Ctf.mediation`, the sanity theorem: on `X → Z → Y`, `X → Y`, with no other parents
    of `Z` and `Y`, `P(Y_{x', Z_x} = y) = Σ_z P(Y_{x' z} = y) · P(Z_x = z)`. The two
    worlds read disjoint response functions (`Ctf.pr_and_of_disjoint`).
  * Standard axioms only.
* `v4.362`, **unit M14**: the close of the phase, without M12.
  * **Axioms.** `verification/AxiomCheck.lean` gets a phase 4 section of 63 lines, all
    standard (output regenerated, 266 `#print axioms` lines).
  * **Documents.**
    * `docs/results.md` gets a section on phase 4. It states the proved results only;
      the repairs, G4, G6 and D9's suspected gap in CLB21 Lemma 3 (G7) stay in this note
      until the adversarial review.
    * `HANDOFF.md`, `README.md` and the roadmap are updated.
  * **Freeze proposal.** The proposed `StatementsPhase4.lean` is in the section *Freeze
    proposal* above, with five decisions for the owner.
  * The phase stops before the freeze.
* `v4.363`, **the freeze** of phase 4, as the owner decided after v4.362.
  * `verification/StatementsPhase4.lean` is the proposal above, with two changes, both in
    comments only:
    * G1, G2 and G4 are named as witnesses of suspected errata;
    * the header says that `idcStar` is frozen as it is and that its examples are
      checked by `#eval` only.

    The output is unchanged: 1 220 lines.
  * `phases.txt` gets the `phase4` line, and the owner writes the reference
    `statements_phase4.txt` with `scripts/check_phases.sh --baseline phase4`.
  * `CLAUDE.md` gets the owner's rule on writing files: the Write tool, or a heredoc with a
    quoted delimiter, never unquoted shell strings.
* `v4.364`, **the review document** `docs/review-phase4.md`: material for the
  adversarial review of G1, G2, G4, G6 and G7 (owner's decision after v4.363; documents
  only, no Lean). It is meant to be checkable without the repository.
  * **Contents.** For each item it gives:
    * the published text with page numbers (SP08, SP07, CLB21 R-79 and arXiv v2, T22),
      read again from the PDFs, and from page images where the extracted text lost a
      decoration;
    * our reading, and the claimed problem;
    * the smallest example, with values;
    * what Lean proves, and what is only computed;
    * the strongest argument that we are wrong.

    It ends with 16 questions for the reviewer. G4's section records that Shpitser has
    confirmed by email that line 4 has a glitch, and has been told about the
    conditioning-set part.
  * The Lemma 3 gap is named **G7**, by the owner.
  * **Found while preparing the review**, and recorded there:
    * **G1** is already in T22 ("This operation was not formally included in the
      algorithm by shpitser2007"). SP08 p. 1958 minimizes the subscripts of merged nodes,
      and p. 1963 removes redundant subscripts.
    * **G2**: a convention that a node's own subscript takes precedence over the outer
      intervention would make the literal line 6 well-formed on D5b. SP08's own example
      (p. 1963) uses the parents reading.
    * **G6, part 1.** 20 of reading `m`'s 22 certain failures succeed, with the right
      value, when line 5 is `ID*(γ′ ∧ δ′)/ID*(δ′)` instead of the sum of `P′` over γ's
      values. That sum is SP08's own reading, p. 1963 and IDC line 2. [then a scratch
      computation; committed as D10 at v4.365]
    * **G6, part 2.** The clearest remaining failure, (198, 2), is a latent-free chain
      with `P(γ | δ) = P(V0 = 0)`. Reading `m` fails on it only because of G4's
      conditioning set; reading `t` succeeds (Lean `#eval`, and `idcStar_sound`).
    * **G7, E1.** E1 needs `|X| ≥ 3`. With binary `X` the factor is identifiable. A
      ternary witness is given by hand.
    * **G7, E3.** E3's mechanism already appears on `X → Y`, `X ↔ Y`, with an explicit
      binary witness (`1/2` against `2/3`).
  * `.gitignore` gets `verification/__pycache__/`.
* `v4.365`, **check D10** (`verification/phase4_review_checks.py`, output committed). It
  prints every number in `docs/review-phase4.md` that D5, D6, D9 and Lean do not, so each
  number there now comes from a committed script (owner's decision after v4.364). It
  uses D6's and D9's code unchanged, on D9's 1 209 queries, with exact arithmetic. In
  about 15 seconds it prints:
  * **(a)** E1 with ternary `X`. The two explicit models agree on P\*, both have a
    positive observed law, and both give the query `4/9`; the factor is `4/15` against
    `1/15`.
  * **(b)** E3 on two vertices. The explicit binary models agree on P\*, and the query is
    `1/2` against `2/3`.
  * **(c)** E3 on D9's four vertices. The conditionals under the three couplings are
    `23/29`, `46/67` and `23/38`. The factor is `23/150` at `V1 = 0`, and `1/25`, `7/100`,
    `1/10` at `V1 = 1`.
  * **(d)** E2. The truth is 1; `t` fails, `a = 1`, `m = 1`; the check fails both on
    γ ∧ δ and on δ.
  * **(e)** Reading `m`'s 22 certain failures. With Lean's line 5, 20 succeed with the
    right value, and (143, 2) and (198, 2) remain. The reading closest to the printed
    text succeeds on 950 queries, fails on those 2 certainly identifiable queries and on
    257 others, and gives no wrong value.
  * **(f)** (198, 2). Reading `m` fails with G4's conditioning set and succeeds without
    it. In three positive models, `P(γ | δ) = P(V0 = 0)`: `3/8`, `1/2` and `5/9`.

  All of these agree with the numbers in the review, which now cites D10 by part, and
  drops the mark [scratch].
