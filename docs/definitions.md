# Definitions sheet

*Phase V, unit V3 (v4.371); unit V3b turns its argued equivalences into theorems
(v4.372 onward); v4.396 adds, after the V4 review, the theorem that identification depends
only on the latent projection (section 8), and v4.403 its form for latent DAGs with
separate latent types.*

The theorems of this library are only as good as its definitions. A proof that
`idCheck` says yes exactly when an effect is `Identifiable` is worth something only if
`Identifiable` means what Pearl and Shpitser mean by identifiability. This sheet lets a
reader who knows mathematics, but not causal inference, check that.

For each core definition it gives:
* **in plain words**: what the definition says;
* **in the literature**: the textbook formula, with its source and page;
* **in Lean**: the definition verbatim, with its file and line (as of the last tag that
  updated this sheet);
* **sanity theorems**: results that would fail if the definition were wrong, for
  example on a small example where the answer is known;
* **choices to check**: every place where the definition differs from the literature or
  could be questioned.

The Lean quotations leave out the doc comments, which are in the files. Most quoted
definitions are also frozen: their printed form is compared on every commit with
`verification/public_statements.txt`, `verification/statements_phase*.txt`,
`verification/statements_guide.txt` and `verification/statements_guide2.txt` (by
`scripts/check.sh` and `scripts/check_phases.sh`). So the quotations here cannot drift
silently from the statements the theorems use. The line numbers can drift, though, when
a file is edited.

## Contents

1. [DAGs and latent variables](#1-dags-and-latent-variables)
2. [Causal models and their joint law](#2-causal-models-and-their-joint-law)
3. [The intervention do(X = x)](#3-the-intervention-dox--x)
4. [Conditional independence](#4-conditional-independence)
5. [d-separation](#5-d-separation)
6. [ADMGs and the latent projection](#6-admgs-and-the-latent-projection)
7. [m-separation](#7-m-separation)
8. [Identifiability](#8-identifiability)
9. [Conditional identifiability](#9-conditional-identifiability)
10. [Do-calculus expressions and the Derives rules](#10-do-calculus-expressions-and-the-derives-rules)
11. [The ID check](#11-the-id-check)
12. [Hedges](#12-hedges)
13. [Fixing](#13-fixing)
14. [The nested Markov property](#14-the-nested-markov-property)
15. [Structural models and counterfactual probability](#15-structural-models-and-counterfactual-probability)
16. [Counterfactual identifiability](#16-counterfactual-identifiability)
17. [Choices that run through the whole library](#17-choices-that-run-through-the-whole-library)
18. [Citation corrections found while writing this sheet](#18-citation-corrections-found-while-writing-this-sheet)

## Sources

The page numbers below were checked against the text of each source, except where
marked.

| short name | source | pages used |
|---|---|---|
| **Pearl09** | J. Pearl, "Causal inference in statistics: An overview", *Statistics Surveys* 3 (2009) 96–146 | journal pages |
| **Causality** | J. Pearl, *Causality*, Cambridge University Press (1st ed. 2000) | only as Pearl09 cites it; not checked here |
| **SP08** | I. Shpitser, J. Pearl, "Complete identification methods for the causal hierarchy", *JMLR* 9 (2008) 1941–1979 | journal pages |
| **SP06** | I. Shpitser, J. Pearl, "Identification of conditional interventional distributions", *UAI 2006*; arXiv:1206.6876 | pages of the arXiv PDF |
| **RERS** | T. S. Richardson, R. J. Evans, J. M. Robins, I. Shpitser, "Nested Markov properties for acyclic directed mixed graphs", *Annals of Statistics* 51 (2023) 334–361; arXiv:1701.06686v6 with its supplement | journal pages; the supplement by its own page numbers ("suppl. p.") |
| **CLB21** | J. D. Correa, S. Lee, E. Bareinboim, "Nested counterfactual identification from arbitrary surrogate experiments", *NeurIPS 2021*; arXiv:2107.03190v2 | pages of the arXiv PDF |

Notation in this sheet: `U` is the set of latent (unobserved) vertices, and `Uᶜ`, its
complement, the observed ones. `P_x(y)` is `P(Y = y | do(X = x))`.

---

## 1. DAGs and latent variables

**In plain words.** A causal graph is a finite directed graph without directed cycles.
An arrow `u → v` means that `u` is a direct cause of `v`. Some vertices are *latent*: they
exist in the model but are never observed. In this library the latents are ordinary
vertices of the same graph, collected in a set `U`. Every definition and theorem that
needs to know which vertices are observed takes `U` as an argument.

**In the literature.** SP08 Def. 1, p. 1943: a probabilistic causal model
`M = ⟨U, V, F, P(u)⟩`, where `U` are background (exogenous) variables that "cannot be
observed or experimented on", `V` are the observable variables, and each `fᵢ ∈ F` maps a
subset of `U ∪ V ∖ {Vᵢ}` to `Vᵢ`. SP08 p. 1944: the causal diagram has a vertex for each
`Vᵢ` and an arrow from every variable that appears in `fⱼ` to `Vⱼ`. SP08 also assumes,
p. 1944:
* that `P(u) = ∏ P(uᵢ)` and that each `Uᵢ` is used in at most two functions;
* that the induced graph is acyclic ("recursive semi-Markovian" models).

**In Lean.** `PearlDoCalculus/DAG.lean:49`:

```lean
structure DAG (V : Type*) [DecidableEq V] [Fintype V] where
  edge : V → V → Prop
  decEdge : DecidableRel edge
  rank : V → ℕ
  rank_strict_mono : ∀ u v, edge u v → rank u < rank v
```

`PearlDoCalculus/DAG.lean:66`:

```lean
def parents (G : DAG V) (v : V) : Finset V :=
  (Finset.univ : Finset V).filter (fun u => G.edge u v)
```

The latents are a `Finset V` argument named `U` throughout. The hypothesis "the latents
are roots" is written `(hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u)`.

**Sanity theorems.**
* `DAG.not_self_edge` (`DAG.lean:80`): no vertex is its own parent.
* `ADMG.proj_exo` (`ADMG/Projection.lean:126`): moving the latents' parents onto their
  observed children (the *exogenous form* `exo G U`) does not change the latent
  projection (section 6).

**Choices to check.**
* **Acyclicity by a rank.** Acyclicity is given by a function `rank` that increases
  strictly along every edge, rather than by "no directed cycle". For a finite graph the
  two are equivalent: a rank exists exactly when there is a topological order. The rank is
  part of the data, so two DAGs with the same edges but different ranks are different
  values of the type. No theorem depends on which rank is chosen.
* **Latents as vertices.** SP08 keeps the background variables `U` outside the graph and
  draws a bidirected arc for a shared one. Here a latent is a vertex with arrows to its
  children, as in RERS's hidden-variable DAG models (RERS p. 343). The two pictures agree through
  the latent projection (section 6).
* **Parentless latents.** Several theorems assume that the latents have no parents
  (`hroot`), which matches SP08's exogenous `U`. The general case, where a latent may have
  parents, is reduced to this one by the exogenous form (`exo`, `proj_exo`):
  * for the ID and IDC checks, the assumption has been removed (`ADMG.idCheck_iff_general`,
    `ADMG/Complete.lean:562`; `ADMG.idcCheck_iff_general`, `ADMG/Complete.lean:688`);
  * for the counterfactual check, likewise: run on `exo G U`, it decides identifiability
    on `G` (`Ctf.ctfCheck_iff_exo`, `Ctf/Exo.lean:202`);
  * for the nested Markov property and the causal reading of fixing, there are general
    forms too (`Nested.nestedMarkov_general`, `Nested.fixSeqK_eq_do_general`,
    `Nested/General.lean:174`, `:187`).

  (v4.371 said wrongly that the counterfactual and nested results still assumed it; this
  was corrected in v4.372.)
* **No limit on the children of a latent.** SP08 allows each `Uᵢ` in at most two
  functions, so a latent has at most two children. Here a latent may have any number of
  children, which is more general. SP08's footnote 1 (p. 1944) says its results generalize.

## 2. Causal models and their joint law

**In plain words.** A causal model on a DAG gives each vertex `v` a finite set of values
`α v`, and, for each assignment of values to the parents of `v`, a probability
distribution on the values of `v`: the *kernel* `P(v | pa(v))`. The joint law of all
vertices, latents included, is the product of the kernels. Observed laws are marginals of
this joint.

**In the literature.** Pearl09, Theorem 1 (the causal Markov condition), p. 110, eq. (15):

  `P(v₁, …, vₙ) = ∏ᵢ P(vᵢ | paᵢ)`.

Pearl states this for "Markovian" models, in which the error terms are independent.
A model with latent confounders becomes Markovian once the latents are added to the graph
as vertices, which is the picture of section 1.

**In Lean.** `PearlDoCalculus/CausalModel.lean:57`:

```lean
structure CausalModel (G : DAG V) (α : V → Type v) where
  fin : ∀ v, Fintype (α v)
  deq : ∀ v, DecidableEq (α v)
  kernel : ∀ v, (∀ u : {u // u ∈ G.parents v}, α u.1) → PMF (α v)
```

The joint law is built by recursion on the rank (`jointUpTo`, `CausalModel.lean:284–310`:
the vertices of rank 0 are drawn first, then each rank level given the previous ones).
`CausalModel.lean:318` and `:328`:

```lean
noncomputable def fullJoint (M : CausalModel G α) :
    PMF (Assignment (α := α) (Finset.univ : Finset V)) :=
  cast (congrArg (fun S => PMF (Assignment (α := α) S)) G.verticesUpTo_maxRank)
    (jointUpTo M G.maxRank)

noncomputable def marginal (M : CausalModel G α) (S : Finset V) :
    PMF (Assignment (α := α) S) :=
  (M.fullJoint).map (Assignment.restrict (Finset.subset_univ S))
```

Because the recursion is not easy to read, the product formula is proved as a lemma,
`Soundness/AncestralReduction.lean:204`:

```lean
lemma fullJoint_apply_prod (M : CausalModel G α)
    (u : Assignment (α := α) (Finset.univ : Finset V)) :
    (M.fullJoint) u = ∏ v, kfac M Finset.univ u v
```

Here `kfac M univ u v` is `M.kernel v (u restricted to the parents of v) (u v)`
(`Soundness/AncestralReduction.lean:67`). This lemma is Pearl's eq. (15), letter for
letter.

**Sanity theorems.**
* `fullJoint_apply_prod` (above): the joint is the product of the kernels.
* `CausalModel.marginal_restrict` (`CausalModel.lean:344`): a marginal of a marginal is
  the smaller marginal.
* `Examples.Ctf.kernels_not_determine` (`Examples/Ctf.lean:160`): two structural models
  with the same kernels give a counterfactual query different probabilities. So the
  kernels are exactly the interventional information, and no more (section 15).

**Choices to check.**
* **Finite value sets.** Every `α v` is a finite type (`Fintype`). Pearl allows any
  variables, continuous ones included. CLB21 (p. 3) assumes "the domain of every variable
  is finite", and SP08's algorithms and examples use finite (often binary) variables. The
  identification theorems quantify over all finite value types, so their scope is
  discrete models. Continuous variables are not covered (`docs/results.md`, "Scope").
* **Values in `ℝ≥0∞`.** Probabilities are `PMF`s of Mathlib: functions into the extended
  non-negative reals `[0, ∞]` that sum to 1. A ratio of two probabilities is computed in
  `[0, ∞]`, where `a / 0 = ∞` for `a ≠ 0` and `0 / 0 = 0`. Section 10 says where this
  matters.
* **Kernels, not equations.** A `CausalModel` gives laws, not functions with noise. This
  is enough for everything up to section 14. Counterfactuals need the structural models of
  section 15, and `toCM_ofCM` (section 15) shows that every causal model is the kernel
  part of a structural one.

## 3. The intervention do(X = x)

**In plain words.** To intervene on a set `X` and set it to `x` means to replace the
mechanism of each vertex of `X` by the constant `x`. Every other mechanism stays the
same. The graph of the intervened model is `G` with the arrows into `X` removed, written
`G_{X̄}`.

**In the literature.** Pearl09, p. 108, eq. (7): `P_M(y | do(x)) := P_{M_x}(y)`, where
`M_x` is the model with the equation of `X` replaced by `X = x`. In a Markovian model
this gives the truncated factorization, Pearl09 Corollary 1, p. 111, eq. (17):

  `P(v₁, …, v_k | do(x₀)) = ∏_{i : Vᵢ ∉ X} P(vᵢ | paᵢ)` at `x = x₀`.

The graph of `M_x` is `G` with the arrows into `X` removed (Pearl09 Fig. 2(b), p. 106).

**In Lean.** `PearlDoCalculus/DoCalculus.lean:46` and `:78`:

```lean
def cutIn (G : DAG V) (X : Finset V) : DAG V where
  edge u v := G.edge u v ∧ v ∉ X
  decEdge := by infer_instance
  rank := G.rank
  rank_strict_mono := fun u v h => G.rank_strict_mono u v h.1

noncomputable def doModel {α : V → Type*} (M : G.CausalModel α) (X : Finset V)
    (x : Assignment (α := α) X) : (cutIn G X).CausalModel α where
  fin := M.fin
  deq := M.deq
  kernel := fun v p =>
    if hv : v ∈ X then PMF.pure (x ⟨v, hv⟩)
    else M.kernel v (fun u => p ⟨u.1, mem_parents_cutIn.mpr ⟨u.2, hv⟩⟩)
```

`cutOut G X` (`DoCalculus.lean:53`) removes the arrows *out of* `X` instead (Pearl's
`G_{X̲}`). It is used by the rules of section 10.

**Sanity theorems.**
* `DoCalculus.doModel_fullJoint` (`DoCalculus.lean:107`): the joint law under `do(X = x)`
  is the indicator of `u_X = x` times the product of the kernels outside `X`. This is
  Pearl's eq. (17).
* `doModel_marginal_self` (`DoCalculus.lean:130`): the intervened model gives `X` the
  value `x` with probability 1.
* `doModel_empty` (`DoCalculus.lean:146`): `do(∅)` changes nothing.

**Choices to check.**
* The definition allows intervening on latents. The theorems about identification always
  assume `X ⊆ Uᶜ`.
* The intervened model is a model on the graph `G_{X̄}`, not on `G`. Rank, value types
  and the other kernels are unchanged.

## 4. Conditional independence

**In plain words.** `X` and `Y` are independent given `Z` when, once the value of `Z` is
known, learning `X` tells nothing more about `Y`. In a formula:
`P(x, y | z) = P(x | z) · P(y | z)` at every value with `P(z) > 0`.

**In the literature.** The conditional form above, for example as used in Pearl09 p. 106
("X and Y are independent given S, written X ⊥⊥ Y | S").

**In Lean.** `PearlDoCalculus/CausalModel.lean:372`:

```lean
def CondIndep (M : CausalModel G α) (X Y Z : Finset V) : Prop :=
  ∀ w : Assignment (α := α) (X ∪ Y ∪ Z),
    (M.marginal (X ∪ Y ∪ Z) w) * (M.marginal Z (w.restrict (subset_union3_right X Y Z)))
      = (M.marginal (X ∪ Z) (w.restrict (subset_union3_left_right X Y Z)))
        * (M.marginal (Y ∪ Z) (w.restrict (subset_union3_mid_right X Y Z)))
```

That is, `P(x, y, z) · P(z) = P(x, z) · P(y, z)` at every assignment.

**Sanity theorems.**
* `Examples.DSeparation.not_condIndep_dep` (`Examples/DSeparation.lean:169`): for `x → y`
  with a non-degenerate kernel, `x` and `y` are not independent. So the definition is not
  trivially true.
* `Graphoid.condIndep_fullJoint` (`Graphoid/CondIndep.lean:138`): it agrees with the
  graphoid version of conditional independence for laws, used to prove the graphoid axioms
  (`docs/results.md`, "Conditional independence as a graphoid").

**Choices to check.**
* **The product form.** Multiplying out avoids dividing by `P(z)`. Where `P(z) > 0`,
  dividing both sides by `P(z)²` gives the conditional form. Where `P(z) = 0`, both sides
  are 0, because `P(x, z) ≤ P(z)`. So the two definitions agree, with the usual convention
  that anything is independent given an event of probability 0.
* `X`, `Y` and `Z` may overlap in the definition. The theorems that compare with
  d-separation assume the usual disjointness.

## 5. d-separation

**In plain words.** d-separation reads independence from the graph. A path between `x`
and `y` is *blocked* by a set `Z` if it has a middle vertex that stops it:
* a vertex where the arrows do not collide (`→ m →`, `← m ←` or `← m →`) blocks when it is
  in `Z`;
* a *collider* `→ m ←` blocks when neither it nor any of its descendants is in `Z`.

`x` and `y` are d-separated by `Z` when every path between them is blocked.

**In the literature.** Pearl09, Definition 1, p. 106: "A set S of nodes is said to block a
path p if either (i) p contains at least one arrow-emitting node that is in S, or (ii) p
contains at least one collision node that is outside S and has no descendant in S. If S
blocks all paths from X to Y, it is said to 'd-separate X and Y'." Also SP08 Def. 4,
p. 1945.

**In Lean.** A walk keeps the direction of each edge. `PearlDoCalculus/Walks.lean:53`:

```lean
inductive Walk (G : DAG V) : V → V → Type u
  | nil (v : V) : Walk G v v
  | fwd {a b c : V} : G.edge a b → Walk G b c → Walk G a c
  | bwd {a b c : V} : G.edge b a → Walk G b c → Walk G a c
```

`PearlDoCalculus/Blocking.lean:65` and `:79` (`Incoming` records the direction of the step
into the current vertex; `start` means the first vertex, which is not a middle vertex):

```lean
def blockedAux {G : DAG V} (Z : Finset V) :
    Incoming → {m t : V} → Walk G m t → Prop
  | _,      _, _, .nil _      => False
  | .start, _, _, .fwd _ rest => blockedAux Z .fwd rest
  | .start, _, _, .bwd _ rest => blockedAux Z .bwd rest
  | .fwd,   m, _, .fwd _ rest => m ∈ Z ∨ blockedAux Z .fwd rest
  | .bwd,   m, _, .fwd _ rest => m ∈ Z ∨ blockedAux Z .fwd rest
  | .fwd,   m, _, .bwd _ rest => (∀ z ∈ Z, ¬ G.Reaches m z) ∨ blockedAux Z .bwd rest
  | .bwd,   m, _, .bwd _ rest => m ∈ Z ∨ blockedAux Z .bwd rest

def Blocked {G : DAG V} (Z : Finset V) {s t : V} (p : Walk G s t) : Prop :=
  blockedAux Z .start p
```

The case `.fwd, m, _, .bwd` is the collider `→ m ←`. `G.Reaches m z`
(`Reachability.lean:41`) means that there is a directed path from `m` to `z`, possibly
empty, so `m` counts as its own descendant. `PearlDoCalculus/DSeparation.lean:48`:

```lean
def DSeparated (G : DAG V) (Z : Finset V) (x y : V) : Prop :=
  ∀ p : Walk G x y, Walk.Blocked Z p
```

The path version and the version for sets, `Soundness/WalkPath.lean:55` and
`Soundness/SetSound.lean:39`:

```lean
def DSeparatedPath (G : DAG V) (Z : Finset V) (x y : V) : Prop :=
  ∀ p : Walk G x y, p.IsPath → Walk.Blocked Z p

def DSeparatedSet (G : DAG V) (Z X Y : Finset V) : Prop :=
  ∀ x ∈ X, ∀ y ∈ Y, G.DSeparatedPath Z x y
```

with `IsPath p := p.support.Nodup` (no vertex visited twice).

**Sanity theorems.**
* `dsepPath_iff_dsep` (`Soundness/WalkPath.lean:312`): the walk and path definitions are
  equivalent.
* The textbook examples:
  * a chain `0 → 1 → 2` is open given `∅` (`chain_not_dsep_empty`,
    `Examples/DSeparation.lean:46`) and blocked given `{1}` (`chain_dsep_cond`, `:114`);
  * a collider `0 → 2 ← 1` is blocked given `∅` (`Counterexample.collider_dsep_empty`,
    `Soundness/Counterexample.lean:95`) and opened given `{2}`
    (`collider_not_dsep_cond`, `:99`);
  * adjacent vertices are never d-separated (`not_dSeparated_of_edge`,
    `DSeparation.lean:62`).
* Soundness and completeness:
  * soundness: d-separation gives conditional independence in every model
    (`DSepSound.dsep_sound`, `Soundness/DSepSound.lean:276`; for sets,
    `SetSound.dsep_sound_set`, `Soundness/SetSound.lean:201`);
  * completeness: when the independence holds in every model with bit-vector values, the
    vertices are d-separated (`Completeness.dsep_iff`, `Completeness/Chain.lean:685`;
    `Completeness.dsepSet_iff`, `Completeness/SetRules.lean:156`).

  Together these say that the definition captures exactly the independences that the
  graph forces.

**Choices to check.**
* **Walks instead of paths.** `DSeparated` quantifies over walks, which may visit a
  vertex twice. That is stronger in form, since there are more walks than paths, but
  `dsepPath_iff_dsep` proves the two equivalent. The set version `DSeparatedSet` uses
  paths, as Pearl does.
* **Completeness with bit vectors.** The completeness theorems use value types
  `Fin (k + 1) → Bool`. A d-connected pair is dependent in *some* model; the theorem names
  a family of models that is always large enough. It does not say that binary values
  suffice.
* `dsep_iff` assumes `x ∉ Z`, `y ∉ Z` and `x ≠ y`, the cases in which the textbook
  criterion is meant.

## 6. ADMGs and the latent projection

**In plain words.** An acyclic directed mixed graph (ADMG) has two kinds of edges:
directed edges `a → b`, without directed cycles, and bidirected arcs `a ↔ b`. An arc
stands for a hidden common cause. The *latent projection* turns a DAG with latents into an
ADMG on the observed vertices:
* `a → b` when there is a directed path from `a` to `b` whose middle vertices are all
  latent;
* `a ↔ b` when some latent has directed paths to both `a` and `b`, with every middle vertex
  latent.

**In the literature.** RERS suppl. p. 2: "An acyclic directed mixed graph (ADMG) is a mixed
graph containing no directed cycles." RERS Definition A.2 (latent projection), suppl.
p. 3. For distinct observed `a`, `b`:
* "(i) G(V) contains an edge a → b if there is a directed path a → ··· → b on which every
  non-endpoint vertex is in L";
* "(ii) G(V) contains an edge a ↔ b if there exists a path between a and b such that the
  non-endpoints are all non-colliders in L, and such that the edge adjacent to a and the
  edge adjacent to b both have arrowheads at those vertices."

The construction is due to Verma and Pearl (1990).

**In Lean.** `PearlDoCalculus/ADMG/Defs.lean:33`:

```lean
structure ADMG (O : Type*) [DecidableEq O] [Fintype O] where
  dir : O → O → Prop
  decDir : DecidableRel dir
  bi : O → O → Prop
  decBi : DecidableRel bi
  bi_symm : ∀ a b, bi a b → bi b a
  bi_irrefl : ∀ a, ¬ bi a a
  rank : O → ℕ
  rank_strict_mono : ∀ a b, dir a b → rank a < rank b
```

`PearlDoCalculus/ADMG/Projection.lean:42`, `:49` and `:115`:

```lean
def latEdge (G : DAG V) (U : Finset V) (b c : V) : Prop := b ∈ U ∧ G.edge b c

def latReach (G : DAG V) (U : Finset V) (a : V) : Finset V :=
  Computable.reachSet (latEdge G U) (Finset.univ.filter (G.edge a))

def proj (G : DAG V) (U : Finset V) : ADMG {v // v ∉ U} where
  dir a b := b.1 ∈ latReach G U a.1
  decDir := fun _ _ => inferInstanceAs (Decidable (_ ∈ _))
  bi a b := a ≠ b ∧ ∃ u ∈ U, a.1 ∈ latReach G U u ∧ b.1 ∈ latReach G U u
  decBi := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))
  bi_symm := fun _ _ ⟨hne, u, hu, ha, hb⟩ => ⟨Ne.symm hne, u, hu, hb, ha⟩
  bi_irrefl := fun _ h => h.1 rfl
  rank a := G.rank a.1
  rank_strict_mono := fun _ _ h => rank_lt_of_mem_latReach h
```

`latReach G U a` is the set of vertices reached from `a` by one edge followed by any
number of edges out of latents (`mem_latReach`, `Projection.lean:53`). Equivalently, these
are the ends of the directed paths from `a` whose middle vertices are all latent.

**Sanity theorems.**
* On a small DAG with two latents, the projection has exactly the expected edges
  `a → x`, `a → y`, `x → y` and the arc `x ↔ y` (`Examples.ADMG.chainLat_proj_dir`,
  `chainLat_proj_bi`, `Examples/ADMG.lean:87`, `:92`).
* `ADMG.dsep_iff_msep_proj` (`ADMG/MSep.lean:699`): for observed `x`, `y` and `Z`,
  d-separation in the DAG is m-separation in the projection. This is the property the
  projection is designed to have (RERS p. 344).
* `ADMG.proj_exo` (`Projection.lean:126`): the exogenous form has the same projection.

**Choices to check.**
* **Rule (ii) in the form "a latent reaches both".** In a DAG, a path whose middle
  vertices are non-colliders and which has arrowheads at both ends has exactly one vertex
  where both edges point away, its *source*. All other middle vertices pass the direction
  on. The source is a middle vertex, so it is latent, and the path is
  `a ← ··· ← u → ··· → b` with every middle vertex latent. That is the Lean condition.
  This is a theorem (v4.377), in `ADMG/ProjLiteral.lean`:
  * `ADMG.LitDir` (`:297`) and `ADMG.LitBi` (`:304`) state RERS's (i) and (ii) as written,
    with paths in the DAG (walks that visit no vertex twice);
  * `ADMG.litDir_iff` (`:308`): (i) is `latReach`; `ADMG.litBi_iff` (`:323`): for
    observed `a` and `b`, (ii) is "`a ≠ b` and some latent reaches both". From a path, the
    source `u` is the latent where the steps turn from backwards to forwards. To a path,
    take the latent of greatest rank that reaches both: its two directed paths meet only
    at it;
  * `ADMG.projLit_eq` (`:396`): the ADMG `projLit G U` defined by (i) and (ii) is
    `proj G U`.

  No assumption is made on the latents; they may have parents.
* **Rank.** As for DAGs, acyclicity is given by a rank.
* **At most one edge of each kind.** `dir` and `bi` are relations, so between two vertices
  there is at most one `a → b` and at most one `a ↔ b`. Both may be present at once (the
  "bow"). This is standard for ADMGs.
* The projection lives on the subtype `{v // v ∉ U}` of observed vertices. Sets of
  observed vertices are carried over with `obsSet U`.

## 7. m-separation

**In plain words.** m-separation is d-separation for ADMGs. A vertex on a path is a
collider when both edges at it have an arrowhead there (`→ m ←`, `↔ m ↔`, `↔ m ←`,
`→ m ↔`). A path is open given `Z` when:
* every collider has a descendant (itself included) in `Z`;
* every other middle vertex is outside `Z`.

**In the literature.** RERS suppl. p. 2: "A path between vertices a and b in a mixed graph
G is said to be m-connecting given a set C in G if every non-collider on the path is not
in C, and every collider on the path is an ancestor of C in G. If there is no path
m-connecting a and b given C, then a and b are said to be m-separated given C." For sets:
every pair is m-separated.

**In Lean.** `PearlDoCalculus/ADMG/MSep.lean:79`, `:89`, `:95`, `:102`, `:109`, `:113`:

```lean
inductive MWalk (A : ADMG O) : O → O → Type u
  | nil (v : O) : MWalk A v v
  | fwd {a b c : O} : A.dir a b → MWalk A b c → MWalk A a c
  | bwd {a b c : O} : A.dir b a → MWalk A b c → MWalk A a c
  | bi {a b c : O} : A.bi a b → MWalk A b c → MWalk A a c

def pass (A : ADMG O) (Z : Finset O) : Bool → Bool → O → Prop
  | true, true, m => ∃ z ∈ Z, A.Reaches m z
  | _, _, m => m ∉ Z

def blocksAt (A : ADMG O) (Z : Finset O) : Option Bool → Bool → O → Prop
  | none, _, _ => False
  | some h, o, m => ¬ A.pass Z h o m

def blockedAux (A : ADMG O) (Z : Finset O) : Option Bool → {m t : O} → MWalk A m t → Prop
  | _, _, _, .nil _ => False
  | i, m, _, .fwd _ r => A.blocksAt Z i false m ∨ blockedAux A Z (some true) r
  | i, m, _, .bwd _ r => A.blocksAt Z i true m ∨ blockedAux A Z (some false) r
  | i, m, _, .bi _ r => A.blocksAt Z i true m ∨ blockedAux A Z (some true) r

def MSep (A : ADMG O) (Z : Finset O) (x y : O) : Prop :=
  ∀ p : MWalk A x y, A.blockedAux Z none p

def MSepSet (A : ADMG O) (Z X Y : Finset O) : Prop :=
  ∀ x ∈ X, ∀ y ∈ Y, A.MSep Z x y
```

The two `Bool`s record whether the edge into `m` and the edge out of `m` have an arrowhead
at `m`. `pass` is the textbook rule: a collider (`true, true`) passes when it has a
descendant in `Z`, any other vertex when it is outside `Z`. `A.Reaches` is the reflexive
and transitive closure of `dir` (`MSep.lean:76`).

**Sanity theorems.**
* `ADMG.dsep_iff_msep_proj` (`MSep.lean:699`): d-separation in the DAG is m-separation in
  its projection.
* `ADMG.msep_iff_dsep` (`MSep.lean:841`): m-separation in an ADMG is d-separation in its
  *canonical DAG*, which puts a latent root on every arc.
* Soundness and completeness for sets of observed vertices:
  * soundness: `ADMG.condIndep_of_msepSet_proj` (`ADMG/MSepComplete.lean:77`);
  * completeness: `ADMG.msepSet_proj_iff` (`:69`): m-separation in the projection holds
    exactly when the independence holds in every model on the DAG.
* Examples on latent chains and colliders: `Examples.ADMG.chainLat_sep`, `colLat_sep`
  (`Examples/ADMG.lean:117`, `:166`).

**Choices to check.**
* **Walks instead of paths**, as for d-separation. The path definition is the same:
  `ADMG.MSepPath` (`ADMG/MSepPath.lean:147`) asks that every path, a walk that visits no
  vertex twice, be blocked, and `ADMG.msepPath_iff_msep` (`:267`) proves it equivalent to
  `MSep` (v4.376). A shortest open walk is a path: cutting out a loop keeps the walk
  open, and acyclicity settles the one case where the cut makes a new collider.

## 8. Identifiability

**In plain words.** A causal effect `P(Y = y | do(X = x))` is *identifiable* when it is
determined by the law of the observed variables, whatever the hidden parts of the model
are. Formally, in this library: any two models on the same latent DAG with the same
observed law give the same effect. The literature compares all models that induce the same
causal diagram, which may come from different latent DAGs; the last of the choices below
says how the two are related. When an effect is not identifiable, no amount of
observational data can settle it without further assumptions.

**In the literature.** Pearl09, Definition 2, p. 109 (citing Causality, p. 77): "A quantity
Q(M) is identifiable, given a set of assumptions A, if for any two models M₁ and M₂ that
satisfy A, we have P(M₁) = P(M₂) ⇒ Q(M₁) = Q(M₂)." SP08 Def. 2, p. 1945, says the same
for a class of models: φ is θ-identified if all models in the class that agree on θ agree
on φ. Both papers assume a positive observed law in the identification setting (SP08
p. 1962: "we can assume P(v) is positive"; p. 1967).

**In Lean.** `PearlDoCalculus/Identification/Basic.lean:54`:

```lean
def Identifiable (G : DAG V) (α : V → Type*) (O X Y : Finset V) : Prop :=
  ∀ M₁ M₂ : G.CausalModel α, M₁.marginal O = M₂.marginal O →
    (∀ a, M₁.marginal O a ≠ 0) →
    ∀ t : Assignment (α := α) (Y ∪ X),
      (doModel M₁ X (t.restrict (show X ⊆ Y ∪ X by
          intro v hv; simp only [Finset.mem_union]; tauto))).marginal Y
          (t.restrict (show Y ⊆ Y ∪ X by
            intro v hv; simp only [Finset.mem_union]; tauto)) =
      (doModel M₂ X (t.restrict (show X ⊆ Y ∪ X by
          intro v hv; simp only [Finset.mem_union]; tauto))).marginal Y
          (t.restrict (show Y ⊆ Y ∪ X by
            intro v hv; simp only [Finset.mem_union]; tauto))
```

In words: for any two models `M₁` and `M₂` on `G` with value types `α`, if they have the
same marginal on the observed set `O`, and that marginal is positive everywhere, then
`P₁(Y = y | do(X = x)) = P₂(Y = y | do(X = x))` for every `y` and `x`. The theorems take
`O = Uᶜ`.

**Sanity theorems.**
* `Identification.bow_not_identifiable` (`Identification/Bow.lean:287`): in the "bow"
  `X → Y` with a hidden common cause of `X` and `Y`, the effect of `X` on `Y` is not
  identifiable. This is the standard first example of a non-identifiable effect.
* `observed_identifiable` (`Identification/Basic.lean:228`): with every vertex observed,
  every effect is identifiable (Pearl09 p. 110: "all causal effects are identifiable
  whenever the model is Markovian").
* The back-door and front-door criteria give identifiability (`backdoor_identifiable`,
  `frontdoor_identifiable`, `Identification/Basic.lean:69`, `:105`).
* `Hedge.idCheck_iff` (`Hedge/Complete.lean:152`): the definition agrees with the
  graphical characterization of Shpitser and Pearl (section 11).
* `ADMG.effect_eq_of_proj` (`ADMG/Diagram.lean:340`) and `ADMG.effect_eq_of_proj_sum`
  (`ADMG/DiagramUnion.lean:680`): when the ID check says yes, models on different latent
  DAGs with the same diagram and the same positive observed law give the same effect (the
  last choice below).

**Choices to check.**
* **Positivity.** Only models with a positive observed law are compared. This is the
  usual setting of SP08 and Tian. SP06 (p. 2) explicitly does *not* assume positivity and
  restricts to events of positive probability instead. With positivity the definition is
  weaker (fewer pairs of models must agree), so "identifiable" is easier to satisfy.
  Completeness (`idCheck_iff`) then says more: even among positive models, an effect that
  the check rejects has two models that disagree. The positivity hypothesis names only
  `M₁`; since the two observed marginals are equal, `M₂` is positive too.
* **Fixed value types.** `Identifiable G α O X Y` is about models with the value types
  `α`. The main theorems quantify over all of them: "`idCheck` says yes ⇔ for every
  family `α` of nonempty types (in `Type`), the effect is identifiable". In the
  literature the value sets are usually fixed but arbitrary. The proofs of
  non-identifiability, there and here, construct models with particular (binary or
  bit-vector) values. So a rejected effect is non-identifiable for *some* value sets, not
  necessarily for every one. Whether binary values always suffice is a separate question
  (it was deferred for counterfactuals, `docs/design-phase4b.md`).
* **Assignments of `Y ∪ X`.** The effect is read at an assignment `t` of `Y ∪ X`, so `Y`
  and `X` may overlap. The completeness theorems assume `Y ∩ X = ∅`. The case with
  overlap is handled separately (`ADMG.idCheck_iff_overlap`, phase 2).
* **Kernel models.** The models compared are `CausalModel`s (kernels). For interventional
  quantities this loses nothing: every structural model has a kernel model with the same
  interventional laws (`prob_world`, section 15).
* **One latent DAG, not the class of the diagram.** `Identifiable G α O X Y` compares two
  models on the same latent DAG `G`, with the same value types `α`. The literature compares
  the models of a larger class:
  * SP08 Def. 2 (p. 1945) compares all models of a class, and "T corresponds to a given
    graph": the causal diagram, with a bidirected arc for each hidden common cause;
  * SP06 Def. 2 (p. 3) asks for the same value "in any causal model which induces G".

  Two latent DAGs with different latents can induce the same diagram, that is, have the
  same latent projection (section 6). One example is a front door whose `x → m` is a direct
  edge, beside one where it passes through a latent `u₃` with the observed parent `x`. So
  the class of SP08 is larger than the models on one `G`, and `Identifiable` asks less. The
  V4 review (by Gemini) raised this as its most serious finding.

  The difference matters only when the check says yes, and there a theorem closes it
  (v4.396, `ADMG/Diagram.lean`):
  * `ADMG.idCheck_eq_of_proj` (`:318`): on two latent DAGs with the same latents whose
    projections have the same edges and arcs, the ID check gives the same answer, with no
    condition on the latents. The ranks of the two projections may differ.
  * `ADMG.effect_eq_of_proj` (`:340`): moreover, let each latent have edges in at most one of
    the two graphs (`ADMG.Isolated`, `:128`), and let `X` and `Y` be observed and disjoint.
    If the check says yes on `G₁`, then any model `M₁` on `G₁` and any model `M₂` on `G₂`
    with the same positive observed law give the same `P(Y = y | do(X = x))`, for every
    `x` and `y`.
  * The proof merges the two graphs into one with the edges of both (`ADMG.mergeDAG`,
    `:232`). A path through latents of the merged graph stays in one of the two graphs, so
    it has the same projection. Each model is a model on the merged graph whose kernels
    ignore the new parents, with the same laws. `IdAlgo.idCheck_sound` on the merged graph
    compares the two lifted models.
  * A sanity instance (`Examples/Diagram.lean`): the two front doors above satisfy every
    hypothesis, by `decide`, and `Examples.DiagramExamples.fd_effect_eq` (`:92`) is the
    conclusion for them.

  `effect_eq_of_proj` puts both graphs on one vertex type with one latent set. Two latent
  DAGs over the same observed variables, each with its own latents, are put in this form by
  taking the disjoint union of their latents; this step is proved too (v4.403,
  `ADMG/DiagramUnion.lean`):
  * `ADMG.effect_eq_of_proj_sum` (`:680`): let `G₁` be a latent DAG on `O ⊕ L₁` and `G₂`
    one on `O ⊕ L₂`, with the same observed variables `O`, their own latents `L₁` and `L₂`
    (the vertices `inr l`, `ADMG.latents`, `:552`), the value types `α` on `O`, and
    `β₁`, `β₂` on the latents. If their projections have the same edges and arcs on `O`,
    `X` and `Y ⊆ O` are disjoint, and the check says yes on `G₁`, then any model `M₁` on
    `G₁` and any model `M₂` on `G₂` with the same positive law of `O` give the same
    `P(Y = y | do(X = x))`. There is no condition on the latents: each graph's latents are
    its own.
  * The proof carries both graphs to `O ⊕ (L₁ ⊕ L₂)` (`ADMG.liftDAG`, `:222`), where each
    has the other's latents as isolated vertices and the same projection
    (`ADMG.latReach_liftDAG`, `:250`); each model becomes a model there whose kernels at
    the other's latents are point masses, with the same observed and interventional laws
    (`ADMG.liftModelF`, `:426`; `ADMG.marginal_do_liftModelF`, `:527`). The ID check is
    unchanged by the lift, since the fixing check does not depend on the names of the
    vertices (`ADMG.idCheckF_map`, `:178`). Then `effect_eq_of_proj` applies.
  * A sanity instance (`Examples/Diagram.lean`): `fdu₁` on `Fin 3 ⊕ Unit` (one latent) and
    `fdu₂` on `Fin 3 ⊕ Fin 2` (two latents, one with the observed parent `x`) have the
    front-door diagram; `Examples.DiagramExamples.fdu_effect_eq` (`:158`) is the conclusion
    for them.

  The vertex type `O ⊕ L` is how a latent DAG with separate latents is stated here: a
  latent DAG on another vertex type `V` with latent set `U` is the same graph on
  `{v // v ∉ U} ⊕ {v // v ∈ U}` after renaming its vertices. That renaming is not a Lean
  theorem; it changes only the names. With the latents at separate types, the value types
  of the latents of `M₁` and of `M₂` are independent of each other.

  So the main theorem reads the same under SP08's class. When the check says yes, every two
  models that induce the diagram and have the same positive observed law agree on the effect
  (`effect_eq_of_proj`, `effect_eq_of_proj_sum`). When it says no, two models on one latent DAG already disagree
  (`ADMG.idCheck_iff_general`), and both induce the diagram. The Rocq restatement's
  `Identifiable` (`rocq/theories/Identifiable.v`) is per graph in the same way, and the
  theorem above is in Lean only.

## 9. Conditional identifiability

**In plain words.** The conditional effect `P(Y = y | do(X = x), W = w)` is the effect on
`Y` among the units in which `W` turns out to equal `w`, after the intervention. It is
identifiable when any two models with the same positive observed law give it the same
value, wherever it is defined.

**In the literature.** SP08 p. 1953: conditional effects `P(y | do(x), z)` "are defined to
be equal to `P(y, z | do(x)) / P(z | do(x))`". The IDC algorithm decides their
identifiability: SP08 Fig. 7, p. 1954; SP06 Fig. 3, p. 5.

**In Lean.** `PearlDoCalculus/Idc.lean:125`:

```lean
def IdentifiableCond (G : DAG V) (α : V → Type*) (O X Y Z W : Finset V) : Prop :=
  ∀ M₁ M₂ : G.CausalModel α, M₁.marginal O = M₂.marginal O → (∀ a, M₁.marginal O a ≠ 0) →
    ∀ (x : Assignment (α := α) X) (t : Assignment (α := α) (Y ∪ Z ∪ (X ∪ W))),
      (doModel M₁ X x).marginal (Y ∪ Z ∪ (X ∪ W)) t *
          (doModel M₂ X x).marginal (Z ∪ (X ∪ W)) (t.restrict (show Z ∪ (X ∪ W) ⊆
            Y ∪ Z ∪ (X ∪ W) by intro v hv; simp only [Finset.mem_union] at hv ⊢; tauto)) =
        (doModel M₂ X x).marginal (Y ∪ Z ∪ (X ∪ W)) t *
          (doModel M₁ X x).marginal (Z ∪ (X ∪ W)) (t.restrict (show Z ∪ (X ∪ W) ⊆
            Y ∪ Z ∪ (X ∪ W) by intro v hv; simp only [Finset.mem_union] at hv ⊢; tauto))
```

This is the query `P(Y | do(X), Z, W)`, conditioning on `Z ∪ W`. The completeness theorems
use `Z = ∅`, so the query is `P(Y | do(X), W)`. The second set `Z` is there for the
soundness proof of IDC's first line (`Idc.idc_sound`, `Idc.lean:138`), which moves a set
from the condition into the intervention.

**Sanity theorems.**
* `Idc.idcCheck_iff` (`Idc/Complete.lean:226`), and its form without root latents,
  `ADMG.idcCheck_iff_general` (`ADMG/Complete.lean:688`): the IDC check decides this
  property exactly.
* Examples where the answer is known:
  * the front door conditioned on its mediator is identifiable
    (`Examples.Computable.fd_identifiableCond`, `Examples/Computable.lean:100`);
  * two queries are not (`exC_not_identifiableCond`, `:147`; `chainLat_not_identifiableCond`,
    `Examples/ADMG.lean:237`).

**Choices to check.**
* **Cross-multiplied, like `CondIndep`.** The equation is
  `P₁(y, z, x, w) · P₂(z, x, w) = P₂(y, z, x, w) · P₁(z, x, w)` under `do(x)`:
  * where both models give the condition positive probability, it says that the two
    conditional probabilities are equal;
  * where one of them gives it probability 0, both sides are 0.

  So it is "equal wherever both are defined", which is SP08's reading. This is a theorem:
  `Idc.identifiableCond_iff_ratio` (`Idc/Ratio.lean:83`) proves `IdentifiableCond`
  equivalent to `Idc.IdentifiableCondRatio`, which states the equality of the two
  quotients `P(y, z, x, w) / P(z, x, w)` under `do(x)` wherever both models give the
  condition positive probability (v4.372).
* `X` is part of the conditioning set `Z ∪ (X ∪ W)`. Under `do(X = x)` the event `X = x`
  has probability 1, so this changes nothing.
* Positivity and value types as in section 8.

## 10. Do-calculus expressions and the Derives rules

**In plain words.** The do-calculus is a set of three rewriting rules for expressions like
`P(y | do(x), z)`. Each rule may be applied when a d-separation holds in a modified graph:
* rule 1 removes an observation;
* rule 2 turns an observation into an intervention;
* rule 3 removes an intervention.

Together with ordinary probability calculus, the rules rewrite an effect into a formula
without `do`, when that is possible. The library represents expressions as syntax trees
(`Expr`) and derivations as an inductive relation (`Derives`).

**In the literature.** SP08 pp. 1946–1947 (also Causality, Theorem 3.4.1, page not
checked here):
* Rule 1: `P_x(y | z, w) = P_x(y | w)` if `(Y ⊥⊥ Z | X, W)` in `G_{X̄}`.
* Rule 2: `P_{x,z}(y | w) = P_x(y | z, w)` if `(Y ⊥⊥ Z | X, W)` in `G_{X̄Z̲}`.
* Rule 3: `P_{x,z}(y | w) = P_x(y | w)` if `(Y ⊥⊥ Z | X, W)` in `G_{X̄, Z(W)‾}`, where
  `Z(W) = Z ∖ An(W)_{G_X̄}`.

The completeness of the calculus for identification is due to Huang and Valtorta (2006)
and Shpitser and Pearl (2006). It says that every identifiable effect can be rewritten by
the three rules and probability calculus into a formula without `do`.

**In Lean.** The syntax and its meaning, `PearlDoCalculus/DoCalc/Expr.lean:72` and `:204`
(with `doProb` at `:200`):

```lean
inductive Expr (V : Type*) where
  | prob (Y Z X : Finset V)
  | one
  | mul (e₁ e₂ : Expr V)
  | div (e₁ e₂ : Expr V)
  | sum (S : Finset V) (e : Expr V)

noncomputable def doProb (M : G.CausalModel α) (X S : Finset V) (σ : ∀ v, α v) : ℝ≥0∞ :=
  (doModel M X (valuesOn σ X)).marginal S (valuesOn σ S)

noncomputable def eval (M : G.CausalModel α) : Expr V → (∀ v, α v) → ℝ≥0∞
  | .prob Y Z X, σ => doProb M X (Y ∪ Z) σ / doProb M X Z σ
  | .one, _ => 1
  | .mul e₁ e₂, σ => eval M e₁ σ * eval M e₂ σ
  | .div e₁ e₂, σ => eval M e₁ σ / eval M e₂ σ
  | .sum S e, σ => ∑' τ : Assignment (α := α) S, eval M e (updateOn σ S τ)
```

`prob Y Z X` is `P(Y | Z, do(X))`, read at the values the assignment `σ` gives. The rules,
`PearlDoCalculus/DoCalc/Derives.lean:73` (the three do-calculus rules are `rule1`, `rule2`,
`rule3`; `Rule3.Z2 G Z W` is `Z ∖ An(W)_G`, `Rule3.lean:145`):

```lean
inductive Derives (G : DAG V) (U : Finset V) : Expr V → Expr V → Prop where
  | refl (e : Expr V) : Derives G U e e
  | symm {e₁ e₂ : Expr V} : Derives G U e₁ e₂ → Derives G U e₂ e₁
  | trans {e₁ e₂ e₃ : Expr V} : Derives G U e₁ e₂ → Derives G U e₂ e₃ → Derives G U e₁ e₃
  | mul {a a' b b' : Expr V} : Derives G U a a' → Derives G U b b' →
      Derives G U (.mul a b) (.mul a' b')
  | div {a a' b b' : Expr V} : Derives G U a a' → Derives G U b b' →
      Derives G U (.div a b) (.div a' b')
  | sum (S : Finset V) {e e' : Expr V} : Derives G U e e' →
      Derives G U (.sum S e) (.sum S e')
  | rule1 (X Y Z W : Finset V) (hY : Disjoint Y (X ∪ Z)) (hW : Disjoint W (X ∪ Z))
      (hO : Z ∪ W ∪ X ⊆ Uᶜ) (h : SetSound.DSeparatedSet (cutIn G X) (X ∪ Z) Y W) :
      Derives G U (.prob Y (Z ∪ W) X) (.prob Y Z X)
  | rule2 (X Y Z W : Finset V) (hYZ : Disjoint Y Z) (hXWZ : Disjoint (X ∪ W) Z)
      (hYXW : Disjoint Y (X ∪ W)) (hO : Z ∪ W ∪ X ⊆ Uᶜ)
      (h : SetSound.DSeparatedSet (cutOut (cutIn G X) Z) (X ∪ W) Y Z) :
      Derives G U (.prob Y (Z ∪ W) X) (.prob Y W (X ∪ Z))
  | rule3 (X Y Z W : Finset V) (hYZ : Disjoint Y Z) (hXWZ : Disjoint (X ∪ W) Z)
      (hYXW : Disjoint Y (X ∪ W)) (hO : Z ∪ W ∪ X ⊆ Uᶜ)
      (h : SetSound.DSeparatedSet (cutIn (cutIn G X) (Rule3.Z2 (cutIn G X) Z W)) (X ∪ W) Y Z) :
      Derives G U (.prob Y W (X ∪ Z)) (.prob Y W X)
  | marg (Y Z X W : Finset V) (h : Disjoint W (Y ∪ Z ∪ X)) :
      Derives G U (.prob Y Z X) (.sum W (.prob (Y ∪ W) Z X))
  | chain (Y W Z X : Finset V) :
      Derives G U (.prob (Y ∪ W) Z X) (.mul (.prob Y (W ∪ Z) X) (.prob W Z X))
  | mul_comm (a b : Expr V) : Derives G U (.mul a b) (.mul b a)
  | mul_assoc (a b c : Expr V) : Derives G U (.mul (.mul a b) c) (.mul a (.mul b c))
  | one_mul (a : Expr V) : Derives G U (.mul .one a) a
  | sum_empty (e : Expr V) : Derives G U (.sum ∅ e) e
  | div_self (e : Expr V) (he : e.Positive U) : Derives G U (.div e e) .one
  | mul_div_cancel (a b : Expr V) (hb : b.Positive U) : Derives G U (.div (.mul a b) b) a
  | sum_mul (S : Finset V) (a e : Expr V) (h : Disjoint S a.free) :
      Derives G U (.sum S (.mul a e)) (.mul a (.sum S e))
  | sum_union (S T : Finset V) (e : Expr V) (h : Disjoint S T) :
      Derives G U (.sum (S ∪ T) e) (.sum S (.sum T e))
  | sum_comm (S T : Finset V) (e : Expr V) (h : Disjoint S T) :
      Derives G U (.sum S (.sum T e)) (.sum T (.sum S e))
```

Lean's `rule1` uses the names the other way round from SP08: Lean's `W` is SP08's `Z` (the
set removed), and Lean's `Z` is SP08's `W`. The rule is the same.

**Sanity theorems.**
* `DoCalc.derives_sound` (`DoCalc/Soundness.lean:126`): every derivation is valid. Two
  expressions related by `Derives` have the same value in every model with a positive
  observed law.
* `DoCalc.docalc_complete` (`DoCalc/Complete.lean:59`): completeness. Every effect that is
  identifiable for all value types derives a `do`-free expression in the observed
  variables.
* The rules are exactly as strong as their graphical conditions:
  * `Completeness.rule1_iff_set`, `rule2_iff_set` (`Completeness/SetRules.lean:187`,
    `:235`) and `rule3_iff_set` (`Completeness/Rule3SetIff.lean:658`): the d-separation
    condition of each rule holds exactly when the rule's identity holds in every model on
    the graph;
  * rule 2 fails without its condition (`Examples.Rule2.rule2_fails_with_confounder`,
    `Examples/Rule2.lean:71`), and it can hold with both sides non-zero
    (`rule2_holds_nontrivially`, `:158`).
* The front-door and back-door formulas are derived and evaluated to the effect
  (`Examples.Formula.fd_derives_formula`, `fd_formula_effect`, `Examples/Formula.lean:121`,
  `:133`).

**Choices to check.**
* **Observed sets only.** Each rule requires the sets it conditions or intervenes on to
  be observed (`hO : Z ∪ W ∪ X ⊆ Uᶜ`). Pearl's rules hold for any sets. The restriction
  keeps every denominator positive in a model with a positive observed law. It does not
  weaken completeness, which is proved with it.
* **The probability steps are a fixed list.** The literature allows "the axioms of
  probability" without listing them. Here the allowed steps are:
  * marginalization and the chain rule;
  * the commutative monoid laws of `mul` and `one`;
  * the unit law of an empty sum;
  * two cancellations;
  * pulling a factor out of a sum, and splitting and swapping sums.

  Completeness is proved with this list, so it is enough.
* **Division in `[0, ∞]`.** `eval` divides in `ℝ≥0∞`, where `a / 0 = ∞`. The cancellations
  `e / e = 1` and `(a · b) / b = a` are allowed only for divisors that are `Positive U`
  (made of `prob` terms over observed variables, `DoCalc/Positivity`). So no step relies
  on `0 / 0`. `docs/design-docalc-completeness.md` gives the side conditions.
* **Expressions are read at one total assignment.** A `prob` term is evaluated at the
  current values of its variables, and `sum S e` sums over the values of `S`. This is the
  usual reading of formulas like `Σ_z P(y | x, z) P(z)`.

## 11. The ID check

**In plain words.** The ID algorithm of Shpitser and Pearl decides whether an effect
`P(Y | do(X))` is identifiable, and if so produces a formula. The library's `idCheck` is
the decision part, written without recursion:
1. take the ancestors `D` of `Y` in `G_{X̄}`;
2. for each observed `y ∈ D ∖ X`, take its *c-component* inside `D`: the vertices joined
   to `y` through latents;
3. ask whether Tian's IDENTIFY succeeds for that block.

IDENTIFY shrinks a set to its ancestors and to the c-component, alternately, until it
reaches the block (success) or stops (failure). The formula is computed separately
(`Formula.idFormula`).

**In the literature.**
* The ID algorithm: SP08 Fig. 4, p. 1952 (also SP06 Fig. 2). Line 5 is the failure line,
  which returns a hedge.
* The non-recursive form, closest to `idCheck`, is RERS Theorem 48, p. 365. With
  `Y* = An(Y)` in `G(V)_{V∖A}`, the effect is identifiable exactly when every district of
  `G(V)_{Y*}` is intrinsic. Then
  `p(x_Y | do(x_A)) = Σ_{x_{Y*∖Y}} ∏_{D} φ_{V∖D}(p(x_V); G(V))`.
* Tian's IDENTIFY, for one c-component: SP06 Fig. 4 (taken from Tian 2004).

**In Lean.** `PearlDoCalculus/IdAlgo.lean:86`, `:90`, `:93`, `:97`, `:141`, `:191`, `:288`:

```lean
def ancStep (G : DAG V) (T A : Finset V) : Finset V :=
  A ∪ T.filter (fun v => ∃ a ∈ A, G.edge v a)

def ancIn (G : DAG V) (T C : Finset V) : Finset V := (ancStep G T)^[T.card] C

def ccStep (G : DAG V) (U T B : Finset V) : Finset V :=
  B ∪ T.filter (fun w => ∃ b ∈ B, (b ∈ U ∧ G.edge b w) ∨ (w ∈ U ∧ G.edge w b))

def ccIn (G : DAG V) (U T C : Finset V) : Finset V := (ccStep G U T)^[T.card] C

def identifyN (G : DAG V) (U : Finset V) : ℕ → Finset V → Finset V → Bool
  | 0, _, _ => false
  | n + 1, T, C =>
    if ancIn G T C = C then true
    else if ancIn G T C = T then false
    else identifyN G U n (ccIn G U (ancIn G T C) C) C

def identifyTop (G : DAG V) (U D : Finset V) : Bool :=
  identifyN G U (Fintype.card V + 1) (ccIn G U Finset.univ D) D

def idCheck (G : DAG V) (U X Y : Finset V) : Bool :=
  decide (∀ y ∈ ancIn (cutIn G X) Finset.univ Y, y ∉ U → y ∉ X →
    identifyTop G U (ccIn (cutIn G X) U (ancIn (cutIn G X) Finset.univ Y) {y}) = true)
```

`ancIn G T C` is the set of ancestors of `C` inside `T`. `ccIn G U T C` closes `C` inside
`T` under "a latent and its child": the c-component.

**Sanity theorems.**
* `Hedge.idCheck_iff` (`Hedge/Complete.lean:152`): with root latents and `X`, `Y` observed
  and disjoint, `idCheck` says yes exactly when the effect is identifiable for every
  family of value types. `ADMG.idCheck_iff_general` (`ADMG/Complete.lean:562`) proves the
  same without the root assumption. This is the main theorem of the library.
* `Nested.idCheck_eq_idCheckF` (`Nested/IdCheck.lean:481`): `idCheck` gives the same
  answer as the fixing-based check of RERS Theorem 48 (section 13). The two are written
  independently.
* Examples where the answer is known:
  * the bow is rejected (`IdAlgo.bow_idCheck`, `IdAlgo.lean:315`);
  * the front door is accepted (`Examples.Computable.fd_idCheck`,
    `Examples/Computable.lean:85`);
  * a graph that needs the recursion is accepted (`Examples.IdRecursion.idG_identifiable`,
    `Examples/IdRecursion.lean:63`).
* The cross-check in CI (`docs/results.md`, "Cross-check of the computable procedures")
  compares `idCheck` on 300 random graphs with a Python reference written from SP08's ID.

**Choices to check.**
* **A decision, not the recursive algorithm.** `idCheck` checks the condition of RERS
  Theorem 48 in Tian's form, not SP08's recursion line by line. The two agree by the
  completeness of each; Lean proves `idCheck`'s agreement with identifiability directly
  (`idCheck_iff`).
* **Fuel.** `identifyN` carries a step counter, and `identifyTop` gives it `|V| + 1`
  steps. Each step either stops or removes a vertex, so the counter does not run out. If
  it did, the check would answer no. That cannot make it unsound, and completeness
  (`idCheck_iff`) shows that it never answers no wrongly.

## 12. Hedges

**In plain words.** A hedge is the graphical obstruction to identifiability. It is a pair
of sets `F ⊊ F'` of vertices such that:
* each is held together by hidden common causes;
* both drain into the same "roots", which are ancestors of `Y`;
* the larger set meets `X`, and the smaller one does not.

Intuitively, the intervention cuts `F'` down to something the observed data cannot tell
apart from `F`.

**In the literature.** SP08 Def. 15, p. 1950: a *C-forest* is a graph that is both a
C-component and a forest, in which each vertex has at most one child. Its *roots* `R` are
the vertices without children. SP08 Def. 16, p. 1950: "Let X, Y be sets of variables in G.
Let F, F′ be R-rooted C-forests in G such that F′ is a subgraph of F, X only occur in F,
and R ⊆ An(Y)_{G_X̄}. Then F and F′ form a hedge for P(y | do(x))." SP08 Theorem 19,
p. 1953 (the hedge criterion): `P_x(y)` is not identifiable exactly when the graph
contains a hedge for some `P_{x'}(y')` with `y' ⊆ y`, `x' ⊆ x`.

**In Lean.** `PearlDoCalculus/Hedge/Defs.lean:44`, `:48`, `:67`:

```lean
def rootsIn (G : DAG V) (F : Finset V) : Finset V := F.filter (fun v => ∀ w ∈ F, ¬ G.edge v w)

def CConn (G : DAG V) (U F : Finset V) : Prop :=
  ∀ a ∈ F, ∀ b ∈ F, b ∈ ccomp (DAG.induce G F) U a

structure IsHedge (G : DAG V) (U X Y F F' : Finset V) : Prop where
  sub : F ⊆ F'
  ne : F ≠ F'
  rootF : ancIn G F (rootsIn G F) = F
  rootF' : ancIn G F' (rootsIn G F) = F'
  out : ∀ v ∈ F, v ∉ X
  meet : ∃ x ∈ X, x ∈ F'
  anc : rootsIn G F ⊆ ancIn (cutIn G X) Finset.univ Y
  conn : CConn G U F
  conn' : CConn G U F'
```

`ccomp G U x` is the c-component of `x`: the vertices reached from `x` by steps between a
latent and one of its children, in either direction (`Identification/CFactor.lean:437`).

**Sanity theorems.**
* `Hedge.idCheck_false_hedge` (`Hedge/FromID.lean:436`): when `idCheck` says no, there is
  a hedge.
* `Hedge.PM.hedge_not_ident` and `hedge_not_ident_Y` (`Hedge/Roots.lean:236`,
  `Hedge/Complete.lean:123`): a hedge makes the effect non-identifiable, with explicit
  models.
* On examples:
  * the bow has a hedge (`Hedge.bow_hedge`, `Hedge/FromID.lean:442`;
    `Examples.HedgeWitness.bow_isHedge`, `Examples/HedgeWitness.lean:48`);
  * there is none once the latent is observed (`bow_not_isHedge_observed`, `:66`), nor in
    the front door (`fd_no_hedge`, `:97`).
* The cross-check in CI compares `hedgeFrom` on 200 random graphs with a reference that
  searches for a root set, by SP08 Defs. 15–16.

**Choices to check.**
* **Sets instead of subgraphs.** SP08's C-forests are subgraphs: some edges of `G` may be
  dropped, so that each vertex keeps at most one child. Here a C-forest is given by its
  vertex set, with two conditions:
  * every vertex reaches the root set `R` along edges inside the set (`rootF`,
    `rootF'`);
  * the set is c-connected (`conn`, `conn'`).

  SP08 draws hidden causes as bidirected arcs. The library reads a C-forest as the set of
  its observed vertices together with the latent vertices of its arcs. In the bow, for
  example, `F = {L, y}`, where `L` is the latent of `x ↔ y`. An observed vertex of such a
  set keeps one edge towards `R` in SP08's forest; here it is only required to reach `R`
  inside the set. This is a theorem (v4.375), in `Hedge/Literal.lean`:
  * `Hedge.IsCForest` (`:64`) is SP08's Def. 15 as written, with latents as vertices: a
    subgraph `(S, E)` of `G` in which each observed vertex keeps at most one child, any two
    observed vertices are joined by arcs `a ← u → b` through latents `u` of the forest,
    and the roots `R` are the observed vertices with no child. "Each vertex" is read as
    each observed vertex: the edges out of a latent are its bidirected arcs, and a latent
    keeps all of them;
  * `Hedge.IsHedgeSP` (`:78`) is SP08's Def. 16 with these forests;
  * `Hedge.isHedgeSP_iff` (`:327`): with parentless latents and `X` observed, as in
    `idCheck_iff`, such a hedge exists exactly when sets with `IsHedge` exist. From the
    sets, the forest keeps the edges out of the latents and gives each observed vertex
    outside the roots one child, inside the smaller set when it lies there. From the
    forests, the sets are the observed vertices and the latents with a child in the
    forest.

  The V2 cross-check also compares the library's hedges with a reference written from
  SP08's definition.
* **The names `F` and `F'` are swapped.** In SP08, `F` is the larger set and `F'` the
  smaller. Here `F` is the smaller set and `F'` the larger.
* **The roots are taken from `F`.** `R := rootsIn G F` is computed from the smaller set
  and must serve both. In SP08 both forests have the same root set `R`. A root of `F'`
  need not be childless in `G[F']`, since a forest may drop edges. Going from SP08's
  forests to the sets, the roots of the smaller set lie in SP08's `R` but may be fewer,
  since a root of the forest may have a child in `G` that the forest drops; the theorem
  above accounts for this.
* **`X` meets the larger set.** SP08's "X only occur in F", where `F` is SP08's larger
  set, is read as: the larger set meets `X` (`meet`) and the smaller avoids it (`out`).
  "Meets" is implicit in SP08. A pair whose larger set avoided `X` would not obstruct
  anything.
* **Latents may be in the hedge.** `F` and `F'` may contain latent vertices, as SP08's
  C-components do, through the `U` nodes.

## 13. Fixing

**In plain words.** *Fixing* is an operation on an ADMG and a probability kernel which
imitates an intervention using only observed data. A vertex `r` is *fixable* when no other
vertex is both a descendant of `r` and in the same district as `r`. (A *district* is a
maximal set joined by arcs.) Fixing `r` removes the edges with an arrowhead at `r`, and
divides the kernel by the conditional law of `r` given its Markov blanket. A set `R` is
*reachable* when the vertices outside it can be fixed one after the other. It is
*intrinsic* when, in addition, it is a single district of the graph reached.

**In the literature.**
* RERS Definition 3, p. 346: districts.
* RERS Definition 17, p. 354: `F(G) ≡ {v ∈ V | dis_G(v) ∩ de_G(v) = {v}}`.
* RERS Definition 19, p. 354: `φ_r(G)` has "precisely the subset of edges in G(V, W) that
  do not have arrowheads at r". On kernels, eq. (20):
  `φ_r(q_V; G) ≡ q_V(x_V | x_W) / q_V(x_r | x_{mb_G(r)})`.
* RERS eq. (11), p. 351: the Markov blanket is
  `mb_G(t) ≡ pa_G(dis_G(t)) ∪ (dis_G(t) ∖ {t})`.
* RERS p. 356, valid sequences, and Definition 26: reachable graphs.
* RERS Definition 33, p. 359: intrinsic sets.

**In Lean.** `PearlDoCalculus/Nested/Fixing.lean:54`, `:105`, `:201`, `:256`, `:268`,
`:271`:

```lean
def fixG (A : ADMG O) (W : Finset O) : ADMG O where
  dir a b := A.dir a b ∧ b ∉ W
  decDir := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))
  bi a b := A.bi a b ∧ a ∉ W ∧ b ∉ W
  decBi := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))
  bi_symm := fun a b h => ⟨A.bi_symm a b h.1, h.2.2, h.2.1⟩
  bi_irrefl := fun a h => A.bi_irrefl a h.1
  rank := A.rank
  rank_strict_mono := fun a b h => A.rank_strict_mono a b h.1

def mb (W : Finset O) (r : O) : Finset O :=
  (A.fixG W).paSet ((A.fixG W).dis r) ∪ ((A.fixG W).dis r).erase r

def Fixable (W : Finset O) (r : O) : Prop :=
  r ∉ W ∧ (A.fixG W).desc r ∩ (A.fixG W).dis r = {r}

def ValidSeq : Finset O → List O → Prop
  | _, [] => True
  | W, r :: l => A.Fixable W r ∧ ValidSeq (insert r W) l

def Reachable (R : Finset O) : Prop := ∃ l : List O, A.ValidSeq ∅ l ∧ l.toFinset = Rᶜ

def Intrinsic (D : Finset O) : Prop :=
  A.Reachable D ∧ D.Nonempty ∧ ∀ d ∈ D, (A.fixG Dᶜ).dis d = D
```

On kernels, `PearlDoCalculus/Nested/Kernel.lean:58`, `:66`, `:71`, `:75`, `:79`:

```lean
abbrev Kern (α : O → Type*) : Type _ := Assignment (α := α) (Finset.univ : Finset O) → ℝ≥0∞

noncomputable def sumOut (T : Finset O) (q : Kern α) : Kern α :=
  fun x => ∑' y : Assignment (α := α) T, q (setOn x y)

noncomputable def margK (W S : Finset O) (q : Kern α) : Kern α := sumOut (Wᶜ \ S) q

noncomputable def fixK (A : ADMG O) (W : Finset O) (r : O) (q : Kern α) : Kern α :=
  fun x => q x * margK W (A.mb W r) q x / margK W (insert r (A.mb W r)) q x

noncomputable def fixSeqK (A : ADMG O) : Finset O → List O → Kern α → Kern α
  | _, [], q => q
  | W, r :: l, q => fixSeqK A (insert r W) l (A.fixK W r q)
```

`fixK` writes `q / q(x_r | x_mb)` as `q · q(x_mb) / q(x_r, x_mb)`, which is the same
quotient.

**Sanity theorems.**
* `ADMG.fixable_mono`, `ADMG.exists_fixable` (`Nested/Fixing.lean:226`, `:233`): RERS's
  no-backtracking lemma and its Proposition 18 (every district has a fixable vertex).
* `Nested.fixSeqK_eq_do` (`Nested/TianSeq.lean:215`): fixing along a valid sequence, in
  the observed law of a model, gives the law under the intervention on the fixed vertices.
  This is RERS's causal reading of fixing, and the reason fixing matters.
* `ADMG.idCheckF_iff_reachable` and `Nested.idCheckF_iff` (`Nested/Reach.lean:284`,
  `Nested/IdCheck.lean:505`): RERS Theorem 48. The fixing-based check accepts exactly when
  every district of `Y*` is reachable, which happens exactly when the effect is
  identifiable.
* Examples (`Examples/Nested.lean`):
  * the fixable vertices of the Verma graph are the expected ones (`vA_fixable`, `:59`);
  * in the bow, `y` is not reachable (`bowF_not_reachable_y`, `:93`);
  * in the front door, `{m, y}` is not reachable, while `{y}` is intrinsic
    (`frontDoor_intrinsic`, `:118`).

**Choices to check.**
* **The set `W` is carried along.** Instead of RERS's CADMG `G(V, W)` with fixed vertices
  `W`, the library keeps the ADMG `A` on all vertices and the fixed set `W` as a separate
  argument. `A.fixG W` removes the arrowheads at `W`, and the fixed vertices keep their
  outgoing edges, as in a CADMG.
* **Kernels are functions on full assignments.** A kernel is a function of all
  coordinates, the fixed ones included as inputs. `margK W S` sums out the random
  vertices outside `S`.
* **Division in `[0, ∞]`.** `fixK` divides in `ℝ≥0∞`. The theorems that use it assume a
  positive observed law (`hpos`), where the denominators are positive.

## 14. The nested Markov property

**In plain words.** A law is *nested Markov* for an ADMG when every kernel that can be
reached by fixing obeys the m-separations of the graph reached. This is stronger than the
ordinary (global) Markov property, which reads only the m-separations of the ADMG itself.
It captures equality constraints such as Verma's, which no independence in the observed
law expresses.

**In the literature.**
* RERS Definition 4, p. 347: independence in a kernel, by case (a) or case (b).
* RERS Definition 12, p. 351: `G|W` adds a bidirected edge between every two fixed
  vertices. The global Markov property for a CADMG is m-separation in `G|W`.
* RERS Definition 27, p. 357: "a distribution p(x_V) is globally nested Markov with
  respect to G(V) if for all fixing sequences w valid in G, the kernel φ_w(p(x_V); G) obeys
  the global Markov property for φ_w(G)."

**In Lean.** `PearlDoCalculus/Nested/Kernel.lean:84`, `:92`:

```lean
def FunOf (W : Finset O) (q : Kern α) (X Y Z : Finset O) : Prop :=
  ∀ x x' : Assignment (α := α) (Finset.univ : Finset O),
    (∀ v ∈ X ∪ Z, x ⟨v, Finset.mem_univ v⟩ = x' ⟨v, Finset.mem_univ v⟩) →
      margK W (X ∪ Y ∪ Z) q x / margK W (Y ∪ Z) q x =
        margK W (X ∪ Y ∪ Z) q x' / margK W (Y ∪ Z) q x'

def KIndep (W : Finset O) (q : Kern α) (X Y Z : Finset O) : Prop :=
  (Disjoint X W ∧ FunOf W q X Y Z) ∨ (Disjoint Y W ∧ FunOf W q Y X Z)
```

`PearlDoCalculus/Nested/Markov.lean:42`, `:63`, `:70`:

```lean
def augW (A : ADMG O) (W : Finset O) : ADMG O where
  dir := A.dir
  decDir := A.decDir
  bi a b := A.bi a b ∨ (a ∈ W ∧ b ∈ W ∧ a ≠ b)
  decBi := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))
  bi_symm := fun a b h => h.elim (fun h => Or.inl (A.bi_symm a b h))
    fun ⟨ha, hb, hab⟩ => Or.inr ⟨hb, ha, Ne.symm hab⟩
  bi_irrefl := fun a h => h.elim (A.bi_irrefl a) fun ⟨_, _, h⟩ => h rfl
  rank := A.rank
  rank_strict_mono := A.rank_strict_mono

def KGlobalMarkov (A : ADMG O) (W : Finset O) (q : Kern α) : Prop :=
  ∀ X Y Z : Finset O, Disjoint X Y → Disjoint X Z → Disjoint Y Z →
    ((A.fixG W).augW W).MSepSet Z X Y → KIndep W q X Y Z

def NestedMarkov (A : ADMG O) (p : Kern α) : Prop :=
  ∀ l, A.ValidSeq ∅ l → A.KGlobalMarkov l.toFinset (A.fixSeqK ∅ l p)
```

`FunOf W q X Y Z` says that `q(x_X | x_Y, x_Z, x_W)` depends only on `x_X` and `x_Z`, which
is RERS Def. 4 (a).

**Sanity theorems.**
* `Nested.nestedMarkov_lat` (`Nested/MarkovLat.lean:525`): the observed law of every
  model with root latents and a positive observed law is nested Markov for the latent
  projection. This is RERS's main motivation: hidden-variable DAG models lie in the nested
  model.
* `Nested.Verma.verma_nested` and `verma_nested_iff` (`Nested/Verma.lean:296`, `:253`):
  on the Verma graph, the nested independence obtained by fixing `⟨a, c, b⟩` is exactly
  Verma's constraint (`Verma.verma_constraint`, `Verma.lean:133`). So the definition
  catches the constraint it was designed for.
* `Nested.Verma.fix_order_matters` (`Nested/Verma.lean:431`): for a law that is *not*
  from the model, two valid orders for the same set give different kernels. This shows
  why the definition must quantify over sequences.

**Choices to check.**
* **Sequences, not reachable sets.** `NestedMarkov` asks the property of every valid
  fixing sequence, as RERS Def. 27 does. RERS later shows (p. 357) that for nested Markov
  laws the kernel depends only on the set fixed. Off the model it can depend on the order
  (`fix_order_matters`), so quantifying over sets would change the definition.
* **Disjoint sets.** `KGlobalMarkov` asks for pairwise disjoint `X`, `Y`, `Z`, as RERS
  does.
* **Division in `[0, ∞]`.** As in section 13. `FunOf` compares two quotients, which are
  meaningful where the denominators are positive. The theorems assume positivity.
* The phase 3b results (`docs/results.md`, "Nested Markov models: invariance and
  factorization") show invariance of the kernel and the factorization under this
  definition.

## 15. Structural models and counterfactual probability

**In plain words.** A structural causal model says how each variable is *computed*: as a
function of its parents and of private noise. The noise is random, and the noises of
different vertices are independent. A *unit* is one draw of all the noises. Equivalently,
a unit is one choice of a *response function* for each vertex, a function from parent
values to a value. Under an intervention `x`, the unit determines a value for every
vertex: its *potential response*. A counterfactual event such as "`Y` would have been 1
had `X` been 0, and `X` is in fact 1" mixes several interventions, but is read on the
*same* unit. Its probability is the total weight of the units on which it holds.

**In the literature.**
* SP08 Def. 1, p. 1943 (the model `⟨U, V, F, P(u)⟩`) and p. 1944:
  `P(γ) = Σ_{u : u ⊨ γ} P(u)`, "where u ⊨ γ is taken to mean that each variable assignment
  in γ holds true in the corresponding submodel of M when the exogenous variables U assume
  values u."
* Pearl09, Definition 4, p. 120 (citing Causality, p. 98): the unit-level counterfactual
  `Y_x(u) := Y_{M_x}(u)`, the value of `Y` in the model with `X = x` substituted, for the
  unit `u`.
* CLB21 Definition 2, p. 4: the potential response.

**In Lean.** `PearlDoCalculus/Ctf/Model.lean:62`, `:65`, `:68`, `:72`, `:77`, `:81`,
`:96`, `:123`, `:127`, `:132`:

```lean
abbrev PaVal (v : V) : Type := ∀ u : {u // u ∈ G.parents v}, α u.1

abbrev Resp (v : V) : Type := PaVal G α v → α v

abbrev Profile : Type := ∀ v, Resp G α v

structure SCM where
  resp : ∀ v, PMF (Resp G α v)

abbrev Interv : Type := ∀ v, Option (α v)

structure Atom where
  v : V
  x : Interv α
  val : α v

def eval (r : Profile G α) (x : Interv α) (v : V) : α v :=
  match x v with
  | some a => a
  | none => r v (fun u => eval r x u.1)
termination_by G.rank v
decreasing_by exact G.rank_strict_mono _ _ (mem_parents.mp u.2)

noncomputable def weight (M : SCM G α) (r : Profile G α) : ℝ≥0∞ :=
  ∏ v, M.resp v (r v)

def Holds (r : Profile G α) (γ : List (Atom α)) : Prop :=
  ∀ e ∈ γ, eval r e.x e.v = e.val

noncomputable def prob (M : SCM G α) (γ : List (Atom α)) : ℝ≥0∞ :=
  ∑' r, if Holds r γ then weight M r else 0
```

The kernel model of an SCM, `Ctf/Model.lean:141`:

```lean
noncomputable def SCM.toCM (M : SCM G α) : G.CausalModel α where
  fin := inferInstance
  deq := inferInstance
  kernel v pa := (M.resp v).map (fun f => f pa)
```

**Sanity theorems.**
* The axioms of counterfactuals (Galles and Pearl 1998) hold for `eval`: effectiveness,
  composition, consistency, exclusion and reversibility (`Ctf/Axioms.lean:68`, `:105`,
  `:123`, `:149`, `:167`).
* `Ctf.prob_world` (`Ctf/Model.lean:343`): events under a single intervention have the
  law of `doModel M.toCM X x`. So counterfactuals in one world are the interventional
  quantities of sections 3–11.
* `Ctf.toCM_ofCM` (`Ctf/Model.lean:215`): every causal model is the kernel part of a
  structural model.
* `Examples.Ctf.kernels_not_determine` (`Examples/Ctf.lean:160`): two SCMs with the same
  kernels give the "probability of necessity and sufficiency" different values. So the
  structural layer carries information that the kernels do not.

**Choices to check.**
* **Response functions instead of noise.** SP08's model has exogenous variables `U` and
  functions `F`. Here each vertex has a law on its response functions, independent across
  vertices. A model in which each vertex has its own noise, independent of the others,
  has this form: replace the noise of `v` by the response function it induces. This is a
  theorem (v4.373): `Ctf/Noise.lean:48` defines `NoiseSCM`, a model with any finite noise
  type `N v`, a law on it, and an equation `f v : N v → PaVal G α v → α v` for each vertex.
  Its equations are solved under an intervention by recursion on the rank
  (`NoiseSCM.solve`, `:66`), and `NoiseSCM.prob` (`:75`) gives a query the total weight of
  the noise values on which it holds (SP08 p. 1944). `NoiseSCM.prob_eq` (`:131`) proves
  that the noise model and its response-function form `NoiseSCM.toSCM` give every query
  the same probability. Conversely every `SCM` is a noise model (`NoiseSCM.ofSCM`,
  `NoiseSCM.prob_ofSCM`, `:162`). Shared noise (confounding) is modelled by latent
  vertices, as in section 1.
* **Latents are vertices of the SCM too.** A latent `u` has a response function like
  every vertex. When it has no parents, that is just a value with a law.
* **Finite values.** `Resp` is a finite type because the value types are. So a unit is a
  finite object, and `prob` is a finite sum, written as `tsum`.
* **Interventions are partial assignments.** `Interv` gives `some` value to the
  intervened vertices and `none` to the others. One `Atom` is one event `v_x = val`. A
  query is a list of atoms, read as their conjunction.

## 16. Counterfactual identifiability

**In plain words.** A counterfactual query is *identifiable* when every two structural
models that agree on all interventional laws of the observed variables give it the same
probability. Here "all interventional laws" means every intervention on observed
variables, with every value; SP08 calls this set `P*`. The conditional form
`P(γ | δ)` asks the same of a ratio, wherever both models give `δ` positive probability.

**In the literature.**
* SP08 Theorem 26, p. 1963, and Theorem 31, p. 1966: soundness and completeness of ID*
  and IDC* for identification of `P(γ)` and `P(γ | δ)` from `P*`, "the set of all
  interventional distributions" (SP08 p. 1964, Lemma 29).
* CLB21 Definition 5, p. 6: "A query P(Y* = y*) is said to be identifiable from Z in G, if
  P(Y* = y*) is uniquely computable from the distributions {P_{z_j}(V)} … in any causal
  model which induces G." With every subset of `V` as an experiment, this is
  identifiability from `P*`.

**In Lean.** `PearlDoCalculus/Ctf/Query.lean:46`, `:49`, `:55`, `:63`, `:74`, `:86`, `:94`:

```lean
abbrev SInterv (V : Type) : Type := Interv (fun _ : V => ℕ)

structure SAtom (V : Type) where
  v : V
  sub : SInterv V
  val : ℕ

abbrev SQuery (V : Type) : Type := List (SAtom V)

structure Interp (q : SQuery V) (α : V → Type) where
  val : ∀ v, ℕ → α v
  inj : ∀ v, Set.InjOn (val v) (q.labelsAt v)

def SQuery.inst (q : SQuery V) (ι : Interp q α) : List (Atom α) := q.map (SAtom.inst ι.val)

def AgreeStar [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)] (U : Finset V)
    (M₁ M₂ : SCM G α) : Prop :=
  ∀ X : Finset V, X ⊆ Uᶜ → ∀ x : Assignment (α := α) X,
    (doModel M₁.toCM X x).marginal Uᶜ = (doModel M₂.toCM X x).marginal Uᶜ

def CtfIdentifiable (G : DAG V) (U : Finset V) (β : V → Type) [∀ v, Fintype (β v)]
    [∀ v, DecidableEq (β v)] (q : SQuery V) : Prop :=
  ∀ ι : Interp q β, ∀ M₁ M₂ : SCM G β, AgreeStar U M₁ M₂ →
    (∀ a, M₁.toCM.marginal Uᶜ a ≠ 0) → prob M₁ (q.inst ι) = prob M₂ (q.inst ι)
```

`PearlDoCalculus/Ctf/Idc.lean:143`:

```lean
def CtfIdentifiableCond (G : DAG V) (U : Finset V) (β : V → Type) [∀ v, Fintype (β v)]
    [∀ v, DecidableEq (β v)] (γ δ : SQuery V) : Prop :=
  ∀ ι : Interp (γ ++ δ) β, ∀ M₁ M₂ : SCM G β, AgreeStar U M₁ M₂ →
    (∀ a, M₁.toCM.marginal Uᶜ a ≠ 0) →
    prob M₁ (δ.instF ι.val) ≠ 0 → prob M₂ (δ.instF ι.val) ≠ 0 →
    prob M₁ ((γ ++ δ).instF ι.val) / prob M₁ (δ.instF ι.val) =
      prob M₂ ((γ ++ δ).instF ι.val) / prob M₂ (δ.instF ι.val)
```

**Sanity theorems.**
* `Ctf.ctfCheck_sound` and `Ctf.ctfCheck_complete` (`Ctf/Check.lean:689`,
  `Ctf/Complete.lean:398`):
  * with root latents and an observed query, `ctfCheck` says yes ⇒ identifiable for every
    family of value sets;
  * `ctfCheck` says no ⇒ not identifiable for some family of value sets.
* `Ctf.idStar_eq` (`Ctf/IdStar.lean:208`): the repaired ID* of SP08 succeeds exactly when
  `ctfCheck` says yes.
* `Ctf.idcStar_sound` (`Ctf/Idc.lean:775`): the repaired IDC* is sound for the conditional
  form. Its completeness is the open question of phase 4b.
* Examples where the answer is known:
  * the effect of treatment on the treated is identifiable without confounding
    (`Examples.Ctf.ett_identifiable`, `Examples/Ctf.lean:197`);
  * the probability of necessity and sufficiency is not, on the w-graph
    (`Examples.CtfIdStar.pns_not_identifiable`, `Examples/CtfIdStar.lean:102`).
* `Examples.IdcStarG4.g4_witness` (`Examples/IdcStarG4.lean:206`): line 4 of IDC*, as
  printed in SP08, is unsound on a concrete model. This is why IDC* had to be repaired
  (`docs/review-phase4.md`).

**Choices to check.**
* **Symbolic values.** A query is written with natural-number labels instead of values. An
  interpretation maps the labels at each vertex *injectively* into the value set, and the
  definition asks for every interpretation. Equal labels mean equal values and different
  labels different values. SP08 and CLB21 state their theorems for a query with fixed
  values. Identification depends on the values only through which of them are equal, so
  the symbolic form asks the same question for every pattern of equalities at once. This
  is a theorem (v4.374), in `Ctf/Pattern.lean`:
  * `Ctf.CtfIdentifiableVal` (`:235`) is SP08's and CLB21's definition, for a query `γ`
    with fixed values;
  * `Ctf.prob_relabel` (`:179`): permuting the values of every vertex, in the model and in
    the query together, changes no counterfactual probability; so
    `Ctf.ctfIdentifiableVal_relabel_iff` (`:258`): only the pattern of equal values
    matters;
  * `Ctf.ctfIdentifiable_symOf_iff` (`:388`): the symbolic pattern `symOf γ` of a query
    with fixed values (`:280`) is identifiable exactly when `γ` is. It assumes that every
    value set is nonempty, to read labels back;
  * `Ctf.ctfIdentifiable_iff_forall_val` (`:242`): a symbolic query is identifiable
    exactly when each of its interpretations is.

  This is the owner's reading (V) of the phase 4b note, with (D) as a corollary
  (`docs/design-phase4b.md`, "The owner's answers").
* **Every value set, existentially in completeness.** `ctfCheck_sound` holds for every
  family of finite value sets. `ctfCheck_complete` gives a family for which the query is
  not identifiable. Whether binary values always suffice is deferred (owner's answer 2).
* **Positivity.** As for effects: `M₁` has a positive observed law. For the conditional
  form, `δ` must have positive probability in both models, so that the ratio is defined.
  This matches SP08 Theorem 26 (b), where IDC* returns "UNDEFINED" for an undefined
  conditional.
* **Agreement on `P*`, not on `P`.** Two models must agree on *every* intervention on
  observed variables, not only on the observed law. This is SP08's setting for ID* and
  IDC*. CLB21 also allows a smaller set of experiments `Z`. That more general case is not
  formalized.
* **Observed queries.** The theorems assume that the query's events are on observed
  vertices and that its subscripts set no latent (`SQuery.Observed`).
* **Root latents.** `ctfCheck_sound` and `ctfCheck_complete` assume parentless latents
  (`hroot`). As for ID and IDC, the assumption is removed by the exogenous form:
  `Ctf.ctfCheck_iff_exo` (`Ctf/Exo.lean:202`) says that the check, run on `exo G U`,
  decides identifiability on any latent DAG `G` (section 1).

## 17. Choices that run through the whole library

**Positivity.** The identification definitions (sections 8, 9, 16) compare only models
whose observed law is positive. The README states this near the top. This is the setting
of SP08 (pp. 1962, 1967) and of Tian.
It makes "identifiable" easier to satisfy and "not identifiable" harder, so the
completeness theorems are the stronger for it. The do-calculus rules themselves need no
positivity (`docs/results.md`, "Do-calculus"), and neither do d-separation and its
completeness. The do-calculus *derivations* (section 10) are sound in every model with a
positive observed law.

**Finite value types.** Every variable has finitely many values, and the main theorems
quantify over all families of nonempty finite types (in `Type`). Continuous variables are
out of scope. Non-identifiability is always witnessed by particular value types: binary,
bit vectors, or `PM.Val2 U` for hedges.

**One latent DAG.** The identification definitions compare models on one latent DAG.
The literature compares all models that induce the causal diagram. For the ID check the
two readings agree: the check, and the effect when it says yes, depend only on the latent
projection (`ADMG.idCheck_eq_of_proj`, `ADMG.effect_eq_of_proj`, and for latent DAGs with
separate latent types `ADMG.effect_eq_of_proj_sum`; section 8).

**Parentless latents.** The latents are vertices. Many theorems assume they have no
parents. For d-separation and m-separation nothing is assumed. For ID, IDC, the
counterfactual check and the nested Markov property, general forms remove the assumption
through the exogenous form `exo G U` (section 1).

**`ℝ≥0∞`.** Probabilities and the values of formulas are extended non-negative reals.
Every division is guarded by positivity where it matters (sections 10, 13, 14).

**Walks.** d- and m-separation are defined with walks and proved equal to the path
definitions (sections 5, 7).

## 18. Citation corrections found while writing this sheet

Checking the page numbers against the sources showed that some figure and definition
numbers cited elsewhere in the repository were wrong. In SP08 (JMLR 2008):
* ID is Fig. 4 (p. 1952), not Fig. 3;
* IDC is Fig. 7 (p. 1954);
* the C-forest and the hedge are Defs. 15 and 16 (p. 1950), not Defs. 4 and 5.

In SP06 (UAI 2006), ID is Fig. 2 and IDC is Fig. 3, not Fig. 2.

v4.371 corrects the V2 section of `docs/results.md`, `verification/cross_check.py` and
`docs/design-hedge-witness.md`. One place still carries the wrong number: the doc comment
of `Hedge.IsHedge` (`Hedge/Defs.lean:21`, `:51`, "JMLR 2008, Def. 5"). Correcting it
changes a Lean file and rebuilds everything that imports it, so it is left for the next
commit that touches `Hedge/Defs.lean`. "Def. 5" may be the number in the AAAI 2006 paper on joint
interventions, which this sheet has not checked. The definitions themselves are correct;
only the numbers were wrong.
