# Design note: phase 3, nested Markov models

*3 December 2026. Approved by the owner on the same day, with the decisions at the end.
Phase 3 of `docs/roadmap.md`: "Fixing, reachable sets and the nested factorization.
Identification of a c-factor is the same as a fixing sequence." The note has six items, as
the owner asked: (1) fixing; (2) order invariance; (3) nested factorization and the global
nested Markov property; (4) the bridge to Tian's c-factors and the ID check; (5) the Verma
constraint as a nested independence; (6) where the definitions live, and Causalean. Each
item gives definitions, target theorems as Lean statements, sanity theorems on textbook
examples, and risks, largest first. Then come what is essential and what could wait, the
units with sizes, the freeze plan and the questions for the owner.*

Sizes: S is up to about 150 lines of Lean, M is 150 to 400, and L is more than 400.

## 0. Sources and marking

**The primary source** is T. S. Richardson, R. J. Evans, J. M. Robins and I. Shpitser,
"Nested Markov properties for acyclic directed mixed graphs", *Annals of Statistics* 51(1),
2023; arXiv 1701.06686. I read the LaTeX source of the arXiv e-print (the latest version,
`main.tex` and the supplement `supp.tex`), not the typeset journal version. Results are
cited here by their LaTeX labels (`thm:invariant`, `lem:permute`, …), because the numbers in
the journal version may differ.

**Marks.**
* **[source]** means read in the source, with the label. Text in quotation marks is
  verbatim from the source, with LaTeX macros written out.
* **[checked]** means tested numerically by a scratch script for this note (below).
* **[analysis]** means my own argument, given in the note but not checked by Lean.
* **[guess]** means an estimate or an expectation, with no argument.

All Lean in this note is a sketch: it has not been compiled, and the names are proposals.

**The checks behind [checked].** A scratch script, run on 3 December 2026, transcribes the
fixing operations and reuses the Python transcription of `IdAlgo.idCheck` from
`verification/overlap_checks.py`, which phase 2 compared with Lean. Unit 1 commits it as
`verification/nested_checks.py`, with its output. It checked:

* **G1.** On every ADMG with at most 4 vertices (4 096 graphs with 4 vertices), and on 300
  random ADMGs with 5 vertices, for every set `R` (71 201 cases): greedy fixing reaches `R`
  exactly when an exhaustive search over fixing sequences does. Greedy fixing means fixing
  any fixable vertex outside `R` until none is left. No failure.
* **G2.** On the same graphs, for every pair of disjoint `X`, `Y` (330 777 queries):
  `idCheck` on the canonical DAG says yes exactly when every district of `G_{Y*}` is
  reachable, where `Y*` is the set of ancestors of `Y` in `G_{V \ X}`. No failure.
* **G3.** For each call `identifyTop G U D` that `idCheck` makes (700 961 calls): the
  observed part of `D` is the district of `y` in `G_{Y*}`, and `identifyTop` says yes
  exactly when that district is reachable. No failure.
* **K1.** For 3 130 valid fixing sequences, in random latent-DAG models with binary values
  (all ADMGs with 2 and 3 vertices, 150 with 4): the fixed kernel equals Tian's `Q[R]`.
  This holds under both definitions of the kernel fixing step (item 1). No failure.
* **K2.** The Verma example of item 5, including the off-model behaviour described there.
* **K3.** The paper's example `two_fix` (item 2).

---

## 1. Fixing on CADMGs and on kernels

### What the source says [source]

* **CADMG** (§ `subsec:cadmgs`): "We define a conditional acyclic directed mixed graph
  (CADMG) G(V,W) to be an ADMG with two disjoint sets of vertices V and W, which we call
  random and fixed, respectively. We require that for all w ∈ W, pa_G(w) = ∅ and there are
  no bidirected edges involving w."
* **District** (Def. 3): "A maximal bidirected-connected set of vertices in V(G) is referred
  to as a district in G." Districts contain random vertices only.
* **Kernel**: "a nonnegative function q_V(x_V | x_W) satisfying Σ_{x_V} q_V(x_V | x_W) = 1,
  for all x_W". Marginals and conditionals are taken over the random vertices only:
  q_V(x_A | x_W) = Σ_{x_{V∖A}} q_V(x_V | x_W).
* **Markov blanket** (eq. `mb2`): "mb_G(t) ≡ pa_G(dis_G(t)) ∪ (dis_G(t) ∖ {t})".
* **Fixable vertices**: "F(G) ≡ { v ∈ V | dis_G(v) ∩ de_G(v) = {v} }". "In words, a vertex v
  is fixable in G if there is no other vertex t that is both a descendant of v and in the
  same district as v in G."
* **Fixing a graph**: φ_r(G) ≡ G*(V∖{r}, W∪{r}), which "has precisely the subset of edges
  in G(V,W) that do not have arrowheads at r".
* **Fixing a kernel** (eq. `fix-kernel`): φ_r(q_V; G) ≡ q_V(x_V | x_W) / q_V(x_r | x_{mb_G(r)}).
* **Fixing under the Markov property.**
  * Prop. `prop:fix-with-mb`: if q_V is Markov and r is fixable, then
    φ_r(q_V) = q_V / q_V(x_r | x_{nd_G(r)}).
  * Prop. `prop:barren-fixable`: if ch(r) = ∅, then φ_r(q_V) = Σ_{x_r} q_V.
* **Fixability across fixing steps.**
  * Lemma `lem:no-backtracking`: "If r ∈ F(G), then F(G) ∖ {r} ⊆ F(φ_r(G))."
  * Prop. `prop:sub`: a subgraph has more fixable vertices.
  * Prop. `prop:exists-fixable-descendant`: de_G(v) ∩ dis_G(v) ∩ F(G) ≠ ∅, so "every
    district contains at least one vertex that is fixable".
* **Districts after fixing** (Prop. `prop:districts-after-fixing`):
  D(φ_r(G)) = (D(G) ∖ {D^r}) ∪ D(G_{D^r∖{r}}).
* **Valid sequences and reachability**: a sequence is valid if it is empty, or if its first
  vertex is fixable and the rest is valid in the fixed graph. "A CADMG G(V,W) is reachable
  from an ADMG G*(V∪W) if there exists a valid fixing sequence w of the vertices in W such
  that G = φ_w(G*)." "A set C is intrinsic if it is a district in a reachable graph derived
  from G."

### Design

**One type, no new structure.** The graph after fixing a set `W` depends only on `W`: it is
the ADMG with the directed edges into `W` and the arcs at `W` removed. So the graph side is
the phase-1 `ADMG O` together with a `Finset O` of fixed vertices.

* Every CADMG is of this form: if `A` has no edge into `W` and no arc at `W`, then
  `A.fixG W = A` (`fixG_self`).
* Fixing twice is fixing the union: `(A.fixG W).fixG W' = A.fixG (W ∪ W')`.

This is why the graph half of the invariance theorem (item 2) is free.

**Descendants and districts** are computed as `Finset` closures by iteration, as
`IdAlgo.ancIn` and `ccIn` are, so that everything is decidable and the examples are proved
by `decide`.

**Kernels** are functions `Assignment (α := α) (Finset.univ : Finset O) → ENNReal` on full
assignments. The coordinates in `W` are the inputs, and the rest are the random part.
`Identification.CFactor.Q` and `Verma.vermaF` already have this shape. Normalization is a
separate predicate, not part of the type.

**Which definition of the kernel fixing step.** The paper defines φ_r(q) with the Markov
blanket (mb). The non-descendant form (nd) of `prop:fix-with-mb` is equal to it when q is
Markov.

* **[checked, K2]** Off the model the two differ. For the phase-2 law `M'` on the Verma
  ADMG, the sequences ⟨1,3⟩ and ⟨3,1⟩ give the same kernel under mb and different kernels
  under nd. For a generic positive law, both definitions give different kernels.
* **[analysis]** They still define the same nested model. The nested Markov property asks
  that every prefix of every valid sequence give a Markov kernel. By induction on the
  prefix, mb and nd then agree at every step.

**Recommendation:** define `fixK` with the mb form, as in the paper, so that the frozen
definition is the source's, and prove the nd form as a lemma under the Markov property.
This is question 1 for the owner.

**Positivity.** The paper handles zero probabilities with "whenever this kernel is defined".
Here, as in `Verma.verma_constraint` and phase 2, every kernel theorem assumes a positive
law. Fixing then keeps kernels positive and finite (`fixK_pos`). This is question 4.

### Definitions (`PearlDoCalculus/Nested/Fixing.lean` and `Nested/Kernel.lean`, namespace `PearlDoCalculus.ADMG`)

```lean
variable {O : Type*} [DecidableEq O] [Fintype O] (A : ADMG O)

/-- φ_W on graphs: drop the directed edges into `W` and the arcs at `W`. -/
def fixG (W : Finset O) : ADMG O where
  dir a b := A.dir a b ∧ b ∉ W
  bi a b := A.bi a b ∧ a ∉ W ∧ b ∉ W
  rank := A.rank
  -- decidability, symmetry, irreflexivity, rank: from `A`

def desc (v : O) : Finset O            -- v and its descendants, by iteration
def dis (v : O) : Finset O             -- the bidirected component of v
def paSet (S : Finset O) : Finset O    -- the parents of the members of S
def mb (W : Finset O) (r : O) : Finset O :=
  (A.fixG W).paSet ((A.fixG W).dis r) ∪ ((A.fixG W).dis r).erase r

def Fixable (W : Finset O) (r : O) : Prop :=
  r ∉ W ∧ (A.fixG W).desc r ∩ (A.fixG W).dis r = {r}       -- decidable

def ValidSeq : Finset O → List O → Prop
  | _, [] => True
  | W, r :: l => A.Fixable W r ∧ ValidSeq (insert r W) l

def Reachable (R : Finset O) : Prop := ∃ l, A.ValidSeq ∅ l ∧ l.toFinset = Rᶜ
def reachCheck (R : Finset O) : Bool    -- greedy: fix any fixable vertex outside R
def Intrinsic (D : Finset O) : Prop :=
  A.Reachable D ∧ D.Nonempty ∧ ∀ d ∈ D, (A.fixG Dᶜ).dis d = D

variable {α : O → Type*}
abbrev Kern (α : O → Type*) := Assignment (α := α) (Finset.univ : Finset O) → ENNReal

/-- q(x_{S ∩ V} | x_W), V = Wᶜ: sum over the random vertices outside S. -/
noncomputable def margK (W S : Finset O) (q : Kern α) : Kern α :=
  fun x => ∑' y : Assignment (α := α) (Wᶜ \ S), q (setOn x y)

/-- The paper's φ_r(q; G), eq. `fix-kernel`: divide by q(x_r | x_mb). -/
noncomputable def fixK (W : Finset O) (r : O) (q : Kern α) : Kern α :=
  fun x => q x / (margK W (insert r (A.mb W r)) q x / margK W (A.mb W r) q x)

noncomputable def fixSeqK : Finset O → List O → Kern α → Kern α
  | _, [], q => q
  | W, r :: l, q => fixSeqK (insert r W) l (A.fixK W r q)
```

Here `setOn x y` overwrites `x` on the domain of `y`. It is a small helper with its
extensionality lemmas, in the spirit of `updX` and `fill`.

### Target theorems

```lean
theorem fixG_fixG (W W' : Finset O) : (A.fixG W).fixG W' = A.fixG (W ∪ W')
theorem fixG_self (W : Finset O) (h1 : ∀ a w, w ∈ W → ¬ A.dir a w)
    (h2 : ∀ a w, w ∈ W → ¬ A.bi a w) : A.fixG W = A
/-- `lem:no-backtracking` and `prop:sub` in one: fixability is antitone in the fixed set. -/
theorem fixable_mono {W W' : Finset O} (h : W ⊆ W') (hr : r ∉ W') :
    A.Fixable W r → A.Fixable W' r
/-- `prop:exists-fixable-descendant`. -/
theorem exists_fixable (W : Finset O) (v : O) (hv : v ∉ W) :
    ∃ r ∈ (A.fixG W).desc v ∩ (A.fixG W).dis v, A.Fixable W r
/-- Greedy fixing decides reachability [checked, G1]. -/
theorem reachCheck_iff (R : Finset O) : A.reachCheck R = true ↔ A.Reachable R
/-- Every district of a reachable graph is intrinsic. -/
theorem intrinsic_of_district (hR : A.Reachable R) (d : O) (hd : d ∈ R) :
    A.Intrinsic ((A.fixG Rᶜ).dis d)
/-- `fixK` is positive and finite on positive kernels. -/
theorem fixK_pos (q : Kern α) (hq : ∀ x, q x ≠ 0 ∧ q x ≠ ⊤) (x) :
    A.fixK W r q x ≠ 0 ∧ A.fixK W r q x ≠ ⊤
```

`fixable_mono` is the one fact the greedy proof needs.

* **[analysis]** If greedy stops at `T ⊋ R` while a valid sequence `w` for `Rᶜ` exists,
  take the first vertex `t` of `w` that is in `T \ R`. It is fixable after the vertices
  before it, which all lie outside `T`. By `fixable_mono` it is then fixable at `T`, a
  contradiction.
* **[analysis]** `intrinsic_of_district` holds because the other vertices of `R` can be
  fixed in reverse topological order. A vertex that is last in its district, in a
  topological order, has no other descendant in that district.

### Sanity theorems (`Examples/Nested.lean`, by `decide`)

* **Verma ADMG** (item 5): the fixable vertices are `a`, `c`, `d`. The valid sequences
  for `{a, b, c}` are exactly ⟨a,c,b⟩, ⟨c,a,b⟩ and ⟨c,b,a⟩ [checked; the source says,
  for its figure: "it is not valid to fix 2 before 3"]. `{d}` is reachable.
* **Bow** (`x → y`, `x ↔ y`): only `y` is fixable, `{x}` is reachable, and `{y}` is not.
* **Front door** (`x → m → y`, `x ↔ y`): `{m}` and `{y}` are reachable, and `{m, y}` is
  not [checked]. This matters for item 4.
* **The paper's `two_fix`** (1→2, 2→3, 1→3, 3→4, 4→5, 2→5, 2↔5, 1↔4): the valid sequences
  for `{1, 3, 4}` are ⟨3,1,4⟩, ⟨3,4,1⟩, ⟨4,1,3⟩ and ⟨4,3,1⟩ [checked]. The source discusses
  ⟨4,3,1⟩ and ⟨3,4,1⟩.
* **A DAG** (no arcs): every set is reachable [source, `lem:fixing_in_dags`]. Tested on a
  four-vertex DAG.

### Risks, largest first

1. **Finset closures and `decide`.** `desc` and `dis` by iteration must stay fast under
   `decide` on the vertex subtypes that `proj` produces (`{v : Fin 5 // v ∉ {0}}`). Phase 2
   needed `synthInstance.maxSize` and `decide +kernel` for the Bayes ball (7 s).
   Mitigation: Boolean versions with `_iff` lemmas, as `Computable.dsepB` does.
2. **Sums over assignments of subsets.** `margK` reindexes sums over `Assignment` of
   varying sets. Phase 2 ran into a missing `Fintype (Assignment S)` instance and a `▸`
   timeout. Mitigation: one helper `setOn` with its lemmas, and `tsum` throughout, as `Q`
   does.
3. **The kernel definition.** It is frozen at the end of the phase, so the choice of mb
   against nd, and positivity, are the owner's decision before unit 4.

---

## 2. Order invariance

### What the source says [source]

* The graph: "It is not hard to see that if there are two valid fixing sequences w and u
  for W then φ_w(G) = φ_u(G). However, it requires more work to show that
  φ_w(q_V;G) = φ_u(q_V;G)."
* Theorem `thm:invariant`: "Let p(x_V) be a distribution that is nested Markov with respect
  to an ADMG G (in either the sense of Definitions …). Let u,w be different valid fixing
  sequences for the same set W ⊂ V. Then φ_u(G) = φ_w(G) and φ_u(p(x_V);G) = φ_w(p(x_V);G)."
* On latent DAGs: "were we to assume the existence of a DAG with latent variables, then
  the soundness of the ID algorithm would directly imply the equality (invar-thm)". And:
  "for distributions which obey the nested Markov property for an ADMG, but which are not
  derived from any hidden variable DAG, the claim is far less obvious".
* **The proof** (supplement, § "Invariance to the order of fixing in an ADMG") has two
  parts.
  * Lemma `lem:permute`: "Let G(V,W) be a CADMG with r,s ∈ F(G) and let q_V be a kernel
    Markov w.r.t. G. Then φ_⟨r,s⟩(G) = φ_⟨s,r⟩(G) and φ_⟨r,s⟩(q_V; G) = φ_⟨s,r⟩(q_V; G)."
    Its proof shows that the product of the two divisors is symmetric in r and s. There
    are two cases:
    * (i) r and s are in the same district. This case uses m-separation in G^{|W},
      Prop. `prop:ind-preserve-1` (Ordering) and eq. `invariance-marg`.
    * (ii) r and s are in different districts. This case uses Prop.
      `prop:fix-dist-marg`, which says that fixing r "is solely to marginalize the
      variable X_r from the density q_{D^r} associated with the district D^r".
      Prop. `prop:fix-dist-marg` in turn rests on the district factorization (eq.
      `district-factor-ident`, Lemma 15) and on the equivalence of the CADMG Markov
      properties, Theorem `cadmg-equiv`: P^c_f = P^c_l = P^c_m = P^c_a.
  * The theorem itself: take the first position where u and w differ, and bubble that
    vertex forward in w with `lem:permute`. The vertex stays fixable along the way, by
    `lem:no-backtracking`. Then repeat.

### What this means for us

* **The graph half is free.** `fixG` depends only on the set, so `φ_u(G) = φ_w(G)` holds by
  definition.
* **The kernel half for laws of latent-DAG models is a corollary of item 4.** If every
  valid sequence for `Rᶜ` gives Tian's `Q[R]` (`fixSeqK_eq_Q`), then two sequences for the
  same set give the same kernel. This is the paper's remark, and it is what all of this
  library's identification results need: `Identifiable` quantifies over latent-DAG models.
  The cost is the cost of item 4.
* **The kernel half for every nested Markov law is the hard theorem.** It is needed only
  for laws that are nested Markov but come from no latent DAG, for example the laws of
  `ex:chsh` that violate Bell inequalities. Its proof needs most of the CADMG Markov
  theory:
  * kernel independence (Def. 4) and the m-separation lemmas on G^{|W};
  * the preservation propositions (Ordering, Modularity);
  * the district factorization and Lemma 15;
  * at least one direction of `cadmg-equiv`, whose proof in the supplement goes through
    augmented (moral) graphs, after Richardson (2003).

  This library has walk-based m-separation and no moral graphs.
  **[guess]** 2 000 to 4 000 lines.
* **Recommendation:** prove invariance for latent-DAG laws in phase 3 (essential), and put
  the general theorem in a phase 3b (question 2).

### Target theorems

```lean
-- graph half: by definition
theorem fixG_seq (l l' : List O) (h : l.toFinset = l'.toFinset) :
    A.fixG l.toFinset = A.fixG l'.toFinset

-- kernel half, latent-DAG laws (item 4 notation): `Nested/Tian.lean`
theorem fixSeqK_invariant_lat (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u) (M : G.CausalModel α)
    (hpos : ∀ b, M.marginal Uᶜ b ≠ 0) {l l' : List {v // v ∉ U}}
    (hl : (ADMG.proj G U).ValidSeq ∅ l) (hl' : (ADMG.proj G U).ValidSeq ∅ l')
    (h : l.toFinset = l'.toFinset) :
    (ADMG.proj G U).fixSeqK ∅ l (obsK M) = (ADMG.proj G U).fixSeqK ∅ l' (obsK M)

-- phase 3b, not in phase 3: the paper's theorem
theorem fixSeqK_invariant (p : Kern α) (hp : A.NestedMarkov p) (hpos : ∀ x, p x ≠ 0)
    (hl : A.ValidSeq ∅ l) (hl' : A.ValidSeq ∅ l') (h : l.toFinset = l'.toFinset) :
    A.fixSeqK ∅ l p = A.fixSeqK ∅ l' p
```

With invariance, the paper's φ_{V∖R} can be defined by choice: `fixSet A R p` is
`fixSeqK ∅ l p` for some valid `l` with `l.toFinset = Rᶜ`, and `0` if `R` is not reachable.
For latent-DAG laws, the choice does not matter.

### Sanity theorems

* **`two_fix`** [source]: the paper gives the kernels of ⟨4,3,1⟩ and ⟨3,4,1⟩ explicitly
  (q¹₂₅ and q²₂₅) and says that they "are both valid, and these two kernels are therefore
  the same, in the context of our model. This is not entirely obvious from inspecting
  these expressions."
  * [checked, K3] On a random latent-DAG model both equal `Q[{2,5}]`.
  * In Lean: an instance of `fixSeqK_invariant_lat` on a concrete DAG `twoFixG : DAG
    (Fin 7)`, with the latents `5` and `6`, one for each arc.
* **The hypothesis cannot be dropped** [checked, K2]. Take the Verma ADMG and the law with
  `a`, `b`, `d` fair coins and `c = a xor b` with probability `3/4`. Under the mb
  definition, the valid sequences ⟨a,c⟩ and ⟨c,a⟩ give different kernels
  (`fix_order_matters`). The law violates `a ⊥ c | b`, so it is not Markov. Under the nd
  definition the phase-2 law `M'` does the same.

### Risks, largest first

1. **Scope.** If the owner wants the general theorem in phase 3, the phase roughly doubles,
   and its largest unit, `cadmg-equiv`, has no counterpart in the library yet.
2. **The `fixSet` by choice.** Statements with `Classical.choose` print badly in the frozen
   statements. Mitigation: freeze the statements in the `fixSeqK` form, and keep `fixSet`
   for the factorization theorem only.

---

## 3. Nested factorization and the global nested Markov property

### What the source says [source]

* **Kernel independence** (Def. `def:ind`). For disjoint A, B, C ⊆ V ∪ W, X_A ⊥⊥ X_B | X_C
  in q_V holds if either:
  * "(a) A ∩ W = ∅ and q_V(x_A | x_B, x_C, x_{W∖(B∪C)}) is a function only of x_A and x_C
    (whenever this kernel is defined)", or
  * "(b) B ∩ W = ∅ and q_V(x_B | x_A, x_C, x_{W∖(A∪C)}) is a function only of x_B and x_C".

  "This definition reduces to ordinary conditional independence in the case W = ∅."
* **G^{|W}** adds w ↔ w′ for all pairs of fixed vertices. "A kernel q_V satisfies the global
  Markov property for a CADMG G(V,W) if for arbitrary disjoint sets A,B,C, (C may be empty),
  A is m-separated from B given C in G^{|W} ⟹ X_A ⊥⊥ X_B | X_C [q_V]."
* **Global nested Markov** (Def. `dfn:global-definition`): "p(x_V) is globally nested Markov
  with respect to G(V) if for all fixing sequences w valid in G, the kernel φ_w(p(x_V);G)
  obeys the global Markov property for φ_w(G)."
* **Nested factorization** (Def. `dfn:factorization-definition`): for every valid w there
  are kernels f^w_D with φ_w(p; G) = ∏_{D ∈ D(φ_w(G))} f^w_D(x_D | x_{pa(D)∖D}).
  * Prop. `prop:nested_global_factorization`: the two are equivalent. The proof is "This
    follows immediately by equivalence of the CADMG global property and CADMG
    factorization", that is, Theorem `cadmg-equiv` for each reachable graph.
* Theorem `thm:global-reachable-factorization`, the simplified form: if p nested Markov
  factorizes, then for every reachable R,
  φ_{V∖R}(p; G) = ∏_{D ∈ D(φ_{V∖R}(G))} φ_{V∖D}(p; G).
* Theorem `thm:dags_in_nested`: laws of latent DAGs are in the nested model.
* Lemma `lem:fixing_in_dags`, for a DAG:
  φ_{V∖S}(p) = ∏_{a∈S} p(x_a | x_{pa(a)}).
* Also in the paper: the ordered local nested property (Theorem `thm:global_local`) and
  saturation of complete ADMGs (`cor:complete-saturated`).

**A remark in the source that does not hold literally [analysis].** After Def. 4 the paper
says that if (A ∪ B) ∩ W = ∅, "both definitions hold (or fail to hold) at the same time".
Here is a counterexample: W = {w}, V = {a, b}, the single edge w → a, A = {a}, B = {b},
C = ∅, and a law in which a depends on w and b is independent of both.

* Condition (b) holds: q(x_b | x_a, x_w) = q(x_b).
* Condition (a) fails: q(x_a | x_b, x_w) = q(x_a | x_w) depends on x_w.

The definition itself is an "either … or", so it is consistent. We implement it literally,
(a) ∨ (b), and do not use the remark.

### Which equivalences belong in phase 3

**In phase 3:**
* the definitions of kernel independence, the CADMG global Markov property, the global
  nested Markov property (the paper's main definition) and the nested factorization;
* for laws of latent DAGs, the simplified factorization (`thm:global-reachable-factorization`).
  It is cheap after item 4: φ_{V∖R}(p) = Q[R], Tian's Lemma 2 splits Q[R] into Q[D]
  over the districts, and φ_{V∖D}(p) = Q[D];
* the Verma instance of the global property (item 5).

**Optional in phase 3** (unit 9, L): `thm:dags_in_nested` in the global form, that is,
laws of latent DAGs are globally nested Markov. The step is: φ_w(p) = Q[R] is the law of
the do-model (`Q_causal`), and m-separation in G[R]^{|W} gives the kernel independence. The
kernel independence needs two facts:
* an ordinary conditional independence in the do-model, which is d-separation in the
  canonical DAG with the edges into W cut;
* insensitivity to the values of W outside C, which is rule 3 of the do-calculus.

**[analysis]** The graph lemma that turns m-separation in G^{|W} into these two
d-separations is the risk. The paper does this with `lem:fix_marg_commute_graph` and
`cor:commute`, which says that latent projection commutes with fixing.

**Could wait (phase 3b):**
* the equivalences global ⇔ factorization ⇔ ordered local (`cadmg-equiv` for each
  reachable graph);
* general invariance;
* saturation;
* `thm:tian_equals_nested`, which says that Tian's constraint algorithm defines the
  nested model.

These matter only for laws outside the latent-DAG model.

### Definitions (`Nested/Kernel.lean` and `Nested/Markov.lean`)

```lean
/-- Def. 4, literally: (a) ∨ (b). `FunOf W q X Y Z`: q(x_X | x_Y, x_Z, x_W) does not
change when only coordinates outside X ∪ Z change. -/
def FunOf (W : Finset O) (q : Kern α) (X Y Z : Finset O) : Prop :=
  ∀ x x', (∀ v ∈ X ∪ Z, x ⟨v, Finset.mem_univ v⟩ = x' ⟨v, Finset.mem_univ v⟩) →
    margK W (X ∪ Y ∪ Z) q x / margK W (Y ∪ Z) q x =
      margK W (X ∪ Y ∪ Z) q x' / margK W (Y ∪ Z) q x'
def KIndep (W : Finset O) (q : Kern α) (X Y Z : Finset O) : Prop :=
  (Disjoint X W ∧ FunOf W q X Y Z) ∨ (Disjoint Y W ∧ FunOf W q Y X Z)

def augW (W : Finset O) : ADMG O        -- G^{|W}: arcs between distinct fixed vertices
def KGlobalMarkov (W : Finset O) (q : Kern α) : Prop :=
  ∀ X Y Z : Finset O, Disjoint X Y → Disjoint X Z → Disjoint Y Z →
    ((A.fixG W).augW W).MSepSet Z X Y → KIndep W q X Y Z
def NestedMarkov (p : Kern α) : Prop :=
  ∀ l, A.ValidSeq ∅ l → A.KGlobalMarkov l.toFinset (A.fixSeqK ∅ l p)
def NestedFactorizes (p : Kern α) : Prop :=
  ∀ l, A.ValidSeq ∅ l → ∃ f : Finset O → Kern α,
    (∀ D, DependsOn (f D) (D ∪ (A.fixG l.toFinset).paSet D)) ∧
    ∀ x, A.fixSeqK ∅ l p x =
      ∏ D ∈ (A.fixG l.toFinset).districtsIn l.toFinsetᶜ, f D x
```

### Target theorems

```lean
/-- `thm:global-reachable-factorization` for laws of latent DAGs. -/
theorem fixSet_factor_lat (hroot) (M) (hpos) (R) (hR : (ADMG.proj G U).Reachable R) :
    (ADMG.proj G U).fixSet R (obsK M) =
      fun x => ∏ D ∈ ((ADMG.proj G U).fixG Rᶜ).districtsIn R,
        (ADMG.proj G U).fixSet D (obsK M) x
theorem nestedFactorizes_lat (hroot) (M) (hpos) :
    (ADMG.proj G U).NestedFactorizes (obsK M)
-- optional, unit 9: `thm:dags_in_nested`, global form
theorem nestedMarkov_lat (hroot) (M) (hpos) : (ADMG.proj G U).NestedMarkov (obsK M)
```

### Sanity theorems

* **`KIndep` with `W = ∅` is `CondIndep`.** For the positive observed law of a model, on
  disjoint sets, this is a short lemma: `FunOf` is a ratio form, `CondIndep` a
  cross-multiplied one. It makes the "reduces to ordinary conditional independence" claim
  of the source a theorem.
* **The two-vertex example above**: (b) holds and (a) fails, on an explicit kernel.
* **For a DAG** (no arcs), `fixSet S p = ∏ a ∈ S, p(x_a | x_pa(a))` on a three-vertex
  chain [source, `lem:fixing_in_dags`].

### Risks, largest first

1. **Unit 9's graph lemma** (m-separation in G[R]^{|W} versus d-separation in the
   canonical DAG with fixed vertices). Mitigation: it is optional, and it can move to 3b
   without touching the rest.
2. **Definitions frozen without their equivalence theorems.** If `NestedMarkov` and
   `NestedFactorizes` are frozen before 3b proves them equivalent, a mistake in one of them
   shows up late. Mitigation: freeze `NestedMarkov`, which item 5 tests. Keep
   `NestedFactorizes` out of the freeze until 3b, or freeze it with the latent-law theorem
   as its test.

---

## 4. The bridge: c-factors and the ID check

### What the source says [source]

* Lemma D.3 of the supplement, cited in the main text: φ_W(p) is p(x_V | do(x_W)) for laws
  of latent DAGs.
* "a valid fixing sequence corresponds to a sequence of steps in the ID algorithm of Tian
  (2002)" (§ `subsec:id`).
* Theorem `thm:1-line-id`: "For A∪Y ⊆ V, let Y* = an_{G(V)_{V∖A}}(Y). Then if
  D(G(V)_{Y*}) ⊆ I(G(V)), p(x_Y | do(x_A)) = Σ_{x_{Y*∖Y}} ∏_{D ∈ D(G(V)_{Y*})}
  φ_{V∖D}(p(x_V); G(V)). If not, there exists D ∈ D(G(V)_{Y*}) that is not intrinsic in
  G(V), and p(x_Y | do(x_A)) is not identifiable."
* § `subsec:tian`: Tian's q-factors Q[V] are "the kernel objects obtained in intermediate
  steps", and his algorithm "alternates between steps corresponding to the application of
  the g-formula (division by a conditional density), and steps corresponding to
  marginalization".

### The two statements, and what was checked

**Kernels.** For a positive law of a latent DAG with root latents, every valid sequence
for `Rᶜ` gives Tian's `Q[R]` [checked, K1: 3 130 sequences, both definitions].

**[analysis] One step**, for `r` fixable in `G[S]`, with `D` the district of `r`. The
argument:

1. `de(r) ∩ D = {r}`, so `{r} ∪ nd(r)` is ancestral in `G[S]`.
2. Tian's Lemma 1 (`anc_factor`, `Q_marg`) and Lemma 2 (district factorization) give
   `q(x_r | x_nd) = Q[D] / Q[D ∖ {r}]`.
3. That ratio depends only on `x_D` and `x_pa(D)`, which lie in `{r} ∪ mb(r) ∪ W`, so it is
   also `q(x_r | x_mb)`.
4. Dividing by it and splitting by districts again gives `Q[S ∖ {r}]`.

So the mb and nd forms agree here, and the step is Tian's own. Induction gives the
sequence.

**Decisions.**
* [checked, G2] `idCheck` says yes exactly when every district of `G_{Y*}` is reachable.
* [checked, G3] For each district `D` that `idCheck` passes to `identifyTop`, `identifyTop`
  says yes exactly when `D` is reachable.
* **[analysis]** A reason for G3:
  * Each IDENTIFY step is a fixing sequence. In the ancestral step, a vertex of
    `T ∖ An(C)` that is a sink there is fixable. In the district step, a vertex of
    `A ∖ T′` that comes last in a topological order of its district is fixable.
  * When IDENTIFY fails, `T` is one district and `An_{G_T}(C) = T`. Then no vertex of
    `T ∖ C` is fixable, and by `fixable_mono` no valid sequence for `Cᶜ` exists.

**A caution [checked].** A reachable set `S` gives `Q[S] = φ_{V∖S}(p)`, but `Q[S]` can be
identifiable when `S` is not reachable. In the front door, `S = {m, y}`: `P(m, y | do(x))`
is identified as the product of the reachable districts `{m}` and `{y}`, while `{m, y}`
itself is not reachable. So the bridge for effects goes through the districts, as
`thm:1-line-id` does, not through `S`.

### Definitions (`Nested/Tian.lean`, `Nested/IdCheck.lean`)

```lean
variable {V : Type*} [DecidableEq V] [Fintype V] {α : V → Type*} (G : DAG V) (U : Finset V)

/-- Full assignments of the projection's vertices are assignments of `Uᶜ`. -/
def toObs : Assignment (α := fun o : {v // v ∉ U} => α o.1) Finset.univ ≃
    Assignment (α := α) Uᶜ
noncomputable def obsK (M : G.CausalModel α) : Kern (fun o : {v // v ∉ U} => α o.1) :=
  fun x => M.marginal Uᶜ (toObs U x)
/-- An observed set with the latents that point into it. -/
def latClose (R : Finset {v // v ∉ U}) : Finset V :=
  R.map (Function.Embedding.subtype _) ∪ U.filter (fun u => ∃ r ∈ R, G.edge u r)

-- on any ADMG
def ystar (A : ADMG O) (X Y : Finset O) : Finset O  -- ancestors of Y in A restricted to Xᶜ
def districtsIn (A : ADMG O) (S : Finset O) : Finset (Finset O)
def idCheckF (A : ADMG O) (X Y : Finset O) : Bool :=
  decide (∀ D ∈ A.districtsIn (A.ystar X Y), A.reachCheck D = true)
```

### Target theorems

```lean
/-- One step: fixing `r` turns `Q[S]` into `Q[S ∖ {r}]`. -/
theorem fixK_Q (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u) (M : G.CausalModel α)
    (hpos : ∀ b, M.marginal Uᶜ b ≠ 0) (W : Finset {v // v ∉ U}) (r : {v // v ∉ U})
    (hr : (ADMG.proj G U).Fixable W r) (x) :
    (ADMG.proj G U).fixK W r (fun x => Q M U (latClose G U Wᶜ) (toObs U x)) x =
      Q M U (latClose G U (insert r W)ᶜ) (toObs U x)
/-- **Tian's c-factor is the fixed kernel.** -/
theorem fixSeqK_eq_Q (hroot) (M) (hpos) (l : List {v // v ∉ U})
    (hl : (ADMG.proj G U).ValidSeq ∅ l) (x) :
    (ADMG.proj G U).fixSeqK ∅ l (obsK G U M) x =
      Q M U (latClose G U l.toFinsetᶜ) (toObs U x)
/-- φ_{V∖R}(p) is the effect of holding the rest fixed (`Q_causal`, Lemma D.3). -/
theorem fixSeqK_eq_do (hroot) (M) (hpos) (l) (hl) (xv) (a) :
    (doModel M (l.toFinset.map (Function.Embedding.subtype _)) xv).marginal Uᶜ a =
      indicator xv a * (ADMG.proj G U).fixSeqK ∅ l (obsK G U M) ((toObs U).symm a)
-- `indicator xv a`: 1 if `a` agrees with `xv` on the fixed vertices, else 0, as in `Q_causal`
/-- **The ID check, read through fixing** [checked, G2]. -/
theorem idCheck_eq_idCheckF (hroot) (X Y : Finset {v // v ∉ U}) (hXY : Disjoint X Y) :
    IdAlgo.idCheck G U (X.map (Function.Embedding.subtype _))
        (Y.map (Function.Embedding.subtype _)) =
      (ADMG.proj G U).idCheckF X Y
theorem idCheckF_iff (hroot) (X Y : Finset {v // v ∉ U}) (hXY : Disjoint X Y) :
    (ADMG.proj G U).idCheckF X Y = true ↔
      ∀ (α : V → Type) [∀ v, Nonempty (α v)],
        Identifiable G α Uᶜ (X.map (Function.Embedding.subtype _))
          (Y.map (Function.Embedding.subtype _))
```

`idCheckF_iff` is `idCheck_eq_idCheckF` composed with `Hedge.idCheck_iff`, and it is the
fixing-based reading of ID completeness: an effect is identifiable exactly when every
district of `G_{Y*}` is reachable. With `msepSet_iff`, the same can be stated for an ADMG
`A` on its own, through `canon A` (`ADMG.idCheckF_canon`). **[guess]** This needs a lemma
that `proj (canon A) canonU` is `A` up to `canonEquiv`; phase 1 may already have it.

**Optional, could wait:** the formula of `thm:1-line-id` as an equation between
`fixSet` and the formulas of `Formula.idFormulaS`. It is about M; the decision-level
statements above come first.

### Sanity theorems

* **Front door**: `idCheckF = true`, the districts `{m}` and `{y}` are reachable, and
  `{m, y}` is not.
* **Bow**: `idCheckF = false`, and `{y}` is not reachable.
* **The paper's ID example** (`subsec:id`), `p(x_4 | do(x_2))` on the Verma ADMG:
  `idCheckF vA {b} {d} = true`, compared with `idCheck Verma.vG {0} {2} {4}` by `decide`.
* The three-step computation of the example in the paper (⟨2,3,4⟩, ⟨1,2,4⟩, ⟨2,3,1⟩ giving
  `p(x_1)`, `p(x_3 | x_2, x_1)` and `Σ_{x_2} p(x_4 | x_3, x_2, x_1) p(x_2 | x_1)`) is a
  kernel sanity check for unit 4.

### Risks, largest first

1. **Latent bookkeeping.** This is the largest risk of the phase. `Q M U T` sums over the
   latents in `T`, and `ccIn` and `ancIn` work on sets that contain latents. The fixing side
   lives on the subtype `{v // v ∉ U}`. The translation (`latClose`, `toObs`, `obsSet`) is
   where phase 1 spent its effort (tight sets, `exo`). Mitigation: root latents only, and a
   first lemma that on `latClose` sets `ccIn` and `ancIn` are `dis` and `desc` of the
   projection.
2. **Division in `ENNReal`.** `fixK_Q` is an equation between ratios. Mitigation: prove it
   cross-multiplied, as `Verma.verma_identify` is, and divide once, with positivity from
   `Q_marg_ne_zero`.
3. **Non-root latents.** They are left out (decision 4). How phase 1 can bring them in
   later is recorded under the decisions at the end.

---

## 5. The Verma constraint as a nested independence

### What the source says [source]

* The ADMG of Figure `fig:verma1`(i) is the latent projection of the DAG of Figure
  `fig:mut`(i), with edges 1→2, 2→3, 1→3, 3→4, and 0→2, 0→4 with 0 latent. So the ADMG is
  1→2→3→4, 1→3, 2↔4.
* "the p(x_1,x_2,x_3,x_4) margin of any distribution p(x_0,…,x_4), which factorizes
  according to the DAG in Figure fig:mut(i), obeys the constraint that
  Σ_{x_2} p(x_4 | x_1,x_2,x_3) p(x_2 | x_1) is a function of only x_3 and x_4".
* After fixing 3, 1 and 2 (in an order where 2 comes after 3), "The kernel in this graph is
  q_4(x_4 | x_3) = Σ_{x_2} p(x_4 | x_3, x_2, x_1) p(x_2 | x_1). The quantity on the RHS … is
  a function only of x_3 and x_4, and not x_1. This is precisely the constraint (verma)".
  "This constraint characterizes the nested Markov model corresponding to the ADMG in
  Figure fig:verma1(i)."

### How it maps onto the library

`Verma.vG` uses the same numbering: `0 = u` latent, `1 = a`, `2 = b`, `3 = c`, `4 = d`.
`Verma.vermaF M` is `P(b | a) · P(d | a, b, c)`, and `Verma.verma_constraint` says that its
sum over `b` depends only on `c` and `d`: the source's constraint, word for word.

**One difference [source].** The paper's DAG has the edge `1 → 3`, and `Verma.vG` does not.
`proj vG {0}` is therefore the paper's ADMG without `a → c`, and it has the ordinary
independence `a ⊥ c | b` (`VermaConverse.implied_pair_iff`). The constraint is the same,
and so is the fixing structure.

* [checked] The fixable vertices are `a`, `c` and `d`.
* [checked] The valid sequences for `{a, b, c}` are ⟨a,c,b⟩, ⟨c,a,b⟩ and ⟨c,b,a⟩.

**The order ⟨a,c,b⟩ gives the Verma functional for every positive law** [checked, both
definitions]. The fixing sequence turns any positive `p` into
`Σ_b P(b | a) P(d | a, b, c)`, as a function of `(a, b, c, d)` that does not depend on `b`.
The paper fixes in the order ⟨c,a,b⟩.

* [checked] On the paper's graph, ⟨c,a,b⟩ gives the functional for every positive law
  under mb, but not under nd.
* [checked] On ours, under either definition, ⟨c,a,b⟩ gives it only on the model. Without
  the edge `a → c`, the first divisor is `P(c | b)` instead of `P(c | a, b)`.

So the Lean statement uses ⟨a,c,b⟩, and the identity needs no Markov hypothesis.

**The phase-2 converse, nested** [checked, K2]. The law `M'` of `VermaConverse` satisfies
every independence of `Implied`. Its kernel along ⟨a,c,b⟩ is `3/4` when `d = a` and `1/4`
otherwise, so it depends on `a`, and the nested independence fails. So `M'` is in the
ordinary Markov model of the Verma ADMG and not in its nested model. This makes
`VermaConverse.verma_converse` a statement about the nested model: its independences are
strictly more than the ordinary ones.

### Definitions and target theorems (`Nested/Verma.lean`, namespace `Nested.Verma`)

```lean
abbrev vA : ADMG {v : Fin 5 // v ∉ ({0} : Finset (Fin 5))} := ADMG.proj Verma.vG {0}
-- a b c d : the four observed vertices

/-- The fixing sequence ⟨a, c, b⟩ computes the Verma functional, for every positive law. -/
theorem fix_acb (P : PMF (Assignment (α := α) ({0} : Finset (Fin 5))ᶜ))
    (hpos : ∀ b, P b ≠ 0) (x) :
    vA.fixSeqK ∅ [a, c, b] (fun x => P (toObs {0} x)) x =
      ∑' y, VermaConverse.vermaL P (updX {0} {2} (toObs {0} x) y)
/-- **The Verma constraint is a nested independence**: in the kernel of ⟨a, c, b⟩,
`d ⊥ {a, b} | c`. -/
theorem verma_nested (M : Verma.vG.CausalModel α) (hpos : ∀ b, M.marginal {0}ᶜ b ≠ 0) :
    ADMG.KIndep {a, b, c} (vA.fixSeqK ∅ [a, c, b] (obsK Verma.vG {0} M)) {d} {a, b} {c}
/-- … and it is the same as the constraint, for every positive law. -/
theorem verma_nested_iff (P) (hpos) :
    ADMG.KIndep {a, b, c} (vA.fixSeqK ∅ [a, c, b] (fun x => P (toObs {0} x))) {d} {a, b} {c} ↔
      ∀ x x' : Assignment (α := α) ({0} : Finset (Fin 5))ᶜ,
        x ⟨3, _⟩ = x' ⟨3, _⟩ → x ⟨4, _⟩ = x' ⟨4, _⟩ →
          (∑' y, VermaConverse.vermaL P (updX {0} {2} x y)) =
            ∑' y, VermaConverse.vermaL P (updX {0} {2} x' y)
/-- Every nested Markov law satisfies it: `d` and `{a, b}` are m-separated by `c` in
`(vA.fixG {a, b, c}).augW {a, b, c}`, by `decide`. -/
theorem verma_of_nestedMarkov (p : Kern _) (h : vA.NestedMarkov p) :
    ADMG.KIndep {a, b, c} (vA.fixSeqK ∅ [a, c, b] p) {d} {a, b} {c}
/-- **The nested model is strictly smaller than the ordinary one** (from phase 2). -/
theorem nested_converse :
    ∃ P : PMF (Assignment (α := fun _ : Fin 5 => Bool) ({0} : Finset (Fin 5))ᶜ),
      (∀ b, P b ≠ 0) ∧ (∀ X Y Z, VermaConverse.Implied X Y Z → IndepIn P X Y Z) ∧
      ¬ vA.NestedMarkov (fun x => P (toObs {0} x))
```

`IndepIn P` is the cross-multiplied independence of `CausalModel.CondIndep`, stated for a
law. **[guess]** The phase-2 statement may have to be restated slightly for this, since
`verma_converse` speaks of a model `M'` on `vG'`. The proof transports `M'.marginal`.

### Sanity theorems

* `fix_acb` itself, and the paper's ⟨2,3,4⟩, ⟨1,2,4⟩, ⟨2,3,1⟩ computations of item 4.
* `fix_order_matters` (item 2): the law with `c = a xor b` with probability `3/4`.

### Risks, largest first

1. **Transport between `Assignment {0}ᶜ` and the subtype's full assignments.** Phase 2
   needed `castE` for a change of value types. Here the value types are definitionally
   equal (`α o.1`), so `toObs` should be a plain `Equiv` with `rfl` lemmas **[guess]**.
2. **`ENNReal` conditionals in `verma_nested_iff`.** It compares ratios of sums. The
   cross-multiplied form, with positivity, is the fallback.

---

## 6. Where the definitions live, and Causalean

### In this repository

* **The graph side** is on the phase-1 `ADMG O`, with the fixed set as a `Finset O`.
  There is no `CADMG` structure (item 1 says why), and every new graph function is a
  function of an `ADMG`.
* **The kernel side** works with functions on full assignments, as `Q` does. It does not
  use `PMF`, since a kernel is not a distribution.
* **The bridge** uses `proj G U` with root latents.
* **New directory `PearlDoCalculus/Nested/`:** `Fixing`, `Kernel`, `Tian`, `IdCheck`,
  `Markov`, `Verma`, plus `Examples/Nested.lean`.
* **Docs.** README and HANDOFF (file map, status) change with the layout, as `CLAUDE.md`
  requires.

### Causalean

I searched the owner's clone `~/CausalSmith` (directory `Causalean/`, commit `0253111f`)
with grep, but did not read it in full.

* **What it lacks:** no fixing operation, no fixable vertices, no reachable or intrinsic
  sets, and no nested Markov definitions. A grep for `fixab`, `nested`, `CADMG`, `fixing
  sequence` and `intrinsic` finds nothing in the causal files.
* **What it has:**
  * `SWIGGraph` with random and fixed copies of each variable (`SWIGNode`). The fixed copies
    are roots with no confounding, so a SWIG is structurally a CADMG with W the fixed
    copies.
  * `KernelGlobalMarkovOn` (d-separation in a SWIG implies `CondIndepFun` of a measure) and
    Tian's district densities `tianDistrictDensity` (`SCM/ID/Density/QFactor/Defs.lean`),
    both measure-theoretic.
  * IDENTIFY as `cFactorReachableRecB`, related to our `identifyN` by
    `cFactorReachableRecB_eq_identifyN` (`SCM/ID/DiscreteID/Completeness/PearlRecursion.lean`).
    There "reachable" means reachable by Tian's recursion, not by fixing.

**Fit, under roadmap rule 5:**

* **The graph side.** `fixG`, `Fixable`, `Reachable`, `reachCheck` and
  `idCheck ↔ reachable districts` are pure combinatorics on ADMGs. Causalean has no ADMG
  type, the same situation as in `docs/design-admg.md`. A later pull request could state
  the graph side on `SWIGGraph`'s observed nodes. **[guess]** Through
  `cFactorReachableRecB_eq_identifyN` and `identifyTop ↔ Reachable` it would say that
  Causalean's checker accepts exactly the fixing-reachable districts.
* **The kernel side.** It is finite here. In Causalean it would be measure-theoretic
  (ratios of `condDistrib` as Radon–Nikodym densities), which is phase 6.

**Recommendation:** build phase 3 here, and offer the graph side to Causalean as a pull
request after the phase, as phase 1 planned for the latent projection.

---

## Essential, optional, and what could wait

| part | status |
|---|---|
| (1) fixing on graphs and kernels, `reachCheck_iff`, `fixable_mono`, `intrinsic_of_district` | essential |
| (2) graph invariance (free); kernel invariance for latent-DAG laws | essential |
| (2) kernel invariance for every nested Markov law (`thm:invariant` in full) | phase 3b |
| (3) `KIndep`, `KGlobalMarkov`, `NestedMarkov`, `NestedFactorizes`; simplified factorization for latent-DAG laws | essential |
| (3) latent-DAG laws are globally nested Markov (`thm:dags_in_nested`) | optional (unit 9) |
| (3) global ⇔ factorization ⇔ ordered local; `cadmg-equiv`; saturation; Tian's constraint algorithm | phase 3b |
| (4) `fixSeqK_eq_Q`, `fixSeqK_eq_do`, `idCheck_eq_idCheckF`, `idCheckF_iff` | essential |
| (4) the one-line ID formula as an equation | could wait |
| (5) `fix_acb`, `verma_nested`, `verma_nested_iff`, `verma_of_nestedMarkov`, `nested_converse` | essential |
| non-root latents; Bell inequalities (`ex:chsh`); parameterization | later phases |

## Units

| unit | content | size | tag |
|---|---|---|---|
| 1 | `verification/nested_checks.py` and its output: the checks G1–G3 and K1–K3 of this note, made reproducible, plus the concrete laws of items 2 and 5. No Lean. | S | v4.321 |
| 2 | `Nested/Fixing`: `fixG`, `desc`, `dis`, `paSet`, `mb`, `Fixable`, `ValidSeq`, `Reachable`, `Intrinsic`; `fixG_fixG`, `fixG_self`, `fixable_mono`, `exists_fixable`. `Examples/Nested`: the graph sanity theorems of item 1, by `decide` | M | v4.322 |
| 3 | `reachCheck`, `reachCheck_iff`, `intrinsic_of_district`, `ystar`, `districtsIn`, `idCheckF`; sanity: front door, bow, Verma (graph level) | M | v4.323 |
| 4 | `Nested/Kernel`: `setOn`, `margK`, `fixK`, `fixSeqK`, `FunOf`, `KIndep`, `fixK_pos`, `KIndep` with `W = ∅`; sanity: `fix_acb` and `fix_order_matters` (the owner's choice of mb or nd is needed before this unit) | M–L | v4.324 |
| 5 | `Nested/Tian`, part 1: `toObs`, `obsK`, `latClose`, the correspondence of `ccIn`/`ancIn` with `dis`/`desc` on `latClose` sets, and the one-step theorem `fixK_Q` | L | v4.325 |
| 6 | `Nested/Tian`, part 2: `fixSeqK_eq_Q`, `fixSeqK_invariant_lat`, `fixSeqK_eq_do`, `fixSet`, `fixSet_factor_lat`, `nestedFactorizes_lat`; the `two_fix` instance | M | v4.326 |
| 7 | `Nested/IdCheck`: `identifyTop` ↔ reachable, `idCheck_eq_idCheckF`, `idCheckF_iff`; sanity by `decide` against `idCheck` | L | v4.327 |
| 8 | `Nested/Markov` and `Nested/Verma`: `augW`, `KGlobalMarkov`, `NestedMarkov`, `NestedFactorizes`; `verma_nested`, `verma_nested_iff`, `verma_of_nestedMarkov`, `nested_converse` | M | v4.328 |
| 9 | Optional: `nestedMarkov_lat` (`thm:dags_in_nested`, global form) | L | v4.329 |
| 10 | Docs (HANDOFF, README, `results.md`, roadmap), axioms in `verification/AxiomCheck.lean`, and the freeze proposal; stop | S | v4.329 or v4.330 |

Each unit is one commit and one tag after `CHECK OK` and `PHASES OK`. As in phase 2, the
units run without a stop unless a check finds a counterexample or something needs the
owner's decision. The phase stops before the freeze.

**[guess]** In total, about 2 500 to 3 500 lines of Lean without unit 9, and 3 000 to
4 500 with it. Phase 3b, if the owner wants it, is of the same order again.

## Freeze plan

At the end of the phase, `verification/phases.txt` gets a line

```
phase3   v4.3NN     verification/StatementsPhase3.lean   verification/statements_phase3.txt
```

where `v4.3NN` is the tag of the freezing commit. `StatementsPhase3.lean`, with
`set_option pp.fullNames true` and `pp.proofs false` as in phase 2, prints the following.

* **Definitions:**
  * graph side: `ADMG.fixG`, `ADMG.desc`, `ADMG.dis`, `ADMG.paSet`, `ADMG.mb`,
    `ADMG.Fixable`, `ADMG.ValidSeq`, `ADMG.Reachable`, `ADMG.reachCheck`,
    `ADMG.Intrinsic`, `ADMG.ystar`, `ADMG.districtsIn`, `ADMG.idCheckF`;
  * kernel side: `ADMG.setOn`, `ADMG.margK`, `ADMG.fixK`, `ADMG.fixSeqK`, `ADMG.FunOf`,
    `ADMG.KIndep`, `ADMG.augW`, `ADMG.KGlobalMarkov`, `ADMG.NestedMarkov`;
  * bridge: `toObs`, `obsK`, `latClose`, `Nested.Verma.vA`.
  * `NestedFactorizes` and `fixSet` only if the owner wants them frozen before phase 3b
    (item 3, risk 2).
* **Statements:**
  * graph side: `reachCheck_iff`, `fixable_mono`, `exists_fixable`,
    `intrinsic_of_district`;
  * bridge: `fixSeqK_eq_Q`, `fixSeqK_invariant_lat`, `fixSeqK_eq_do`, `fixSet_factor_lat`,
    `idCheck_eq_idCheckF`, `idCheckF_iff`;
  * Verma: `fix_acb`, `verma_nested`, `verma_nested_iff`, `verma_of_nestedMarkov`,
    `nested_converse`;
  * `nestedMarkov_lat`, if unit 9 is done.
* **Their axioms.**

Where a statement contains `decide` proofs (the vertex names of `vA`), the declaration
gets `set_option backward.proofsInPublic true in`, as in `Verma.lean` and
`VermaConverse.lean`, and HANDOFF says why.

**Who writes what**, as `CLAUDE.md` requires:
* `phases.txt` and the phase files are the owner's. Unit 10 proposes the content of the
  Lean file in this note, or, with the owner's go-ahead, writes
  `StatementsPhase3.lean` and the line in the manifest.
* The owner runs `scripts/check_phases.sh --baseline phase3`.
* The freezing commit is tagged, and `check_phases.sh` is run again after the tag.

## Questions for the owner

1. **The kernel fixing step:** the paper's Markov-blanket form (recommended) or the
   non-descendant form? They agree on the nested model and differ off it (item 1, K2).
2. **Scope of invariance:** latent-DAG laws in phase 3, and the paper's general
   `thm:invariant` with the CADMG Markov theory in a phase 3b (recommended)? Or all of it in
   phase 3?
3. **Unit 9** (`thm:dags_in_nested`, the global form): in phase 3, or in 3b?
4. **Standing hypotheses:** positive laws, and root latents in the bridge, as in
   `Verma.verma_constraint` and `Hedge.idCheck_iff`?
5. **`NestedFactorizes`:** frozen in phase 3 with its latent-law theorem, or kept out of
   the freeze until 3b proves it equivalent to `NestedMarkov`?

## Decisions

The owner's answers, 3 December 2026:

1. **The kernel fixing step** is the paper's Markov-blanket form (`fixK` as in item 1). The
   non-descendant form is a lemma under the Markov property.
2. **General invariance** (`thm:invariant` for every nested Markov law, with the CADMG
   Markov theory) goes to phase 3b. Until then the documentation says plainly that order
   invariance of the fixed kernels is proved **only for laws of latent-DAG models**
   (`fixSeqK_invariant_lat`); for other laws the kernel depends on the chosen sequence as
   far as the library knows, and `fix_order_matters` shows that without a hypothesis it
   really does.
3. **Unit 9** (`nestedMarkov_lat`, latent-DAG laws are globally nested Markov) is part of
   phase 3: it is the best sanity check on the definition of `NestedMarkov`.
4. **Standing hypotheses:** positive laws, and latents without parents in the bridge.
   *Removing the second later.* The statements about graphs and about the ID check carry
   over to latents with parents through phase 1's A1 (`proj (exo G U) U = proj G U`) and
   A5 (`idCheck G U X Y = idCheck (exo G U) U X Y`). Statements about the laws of models
   (`fixSeqK_eq_Q`, `nestedMarkov_lat`) also need the models moved: A4 (`exo_embed`)
   moves a model on `exo G U` to one on `G` with the same observed and interventional
   laws, so it shows that every law the theorems cover is a law of a model on `G`. To
   cover *every* model on `G`, the forward direction is needed, A8 (`exo_represent` in
   `docs/design-admg.md`), which phase 1 left optional and did not start.
5. **`NestedFactorizes`** stays out of the freeze until phase 3b proves it equivalent to
   `NestedMarkov`.

Unit 1 comes first, so that the scratch script is in the repository. Units 2 to 10 then
run without a stop, unless a check finds a counterexample or something needs the owner's
decision; the phase stops before the freeze.

**At the freeze** (the owner's answers, 3 December 2026): the agent writes
`verification/StatementsPhase3.lean` and the `phase3 v4.331` line, and the owner runs the
baseline; `fixSet` and `fixSet_factor_lat` stay out of the freeze, and the statements
about laws are frozen in the `fixSeqK` form; the lifted proof names in `va` to `vd` are
accepted, as in phase 2; A8 goes on the phase-3b list of the roadmap.

## Progress

* `v4.320`: this note.
* `v4.321`, unit 1: `verification/nested_checks.py` and `nested_checks_output.txt`, the
  checks of section 0 made reproducible (about 2 minutes), with G4 (a reachable set has
  reachable districts; 309 sets with reachable districts are not reachable themselves, the
  first being the front door's `{m, y}`), K2 extended to both graphs and both definitions
  of the fixing step, and K4. All as in the note; no counterexample.
* `v4.322`, unit 2: `Nested/Fixing` and `Examples/Nested`, as planned. `Fixable` uses
  `Computable.reachSet` for `desc` and `dis`. The sanity theorems list the orders of a set
  explicitly, since `List.permutations` does not reduce under `decide`.
* `v4.323`, unit 3: `Nested/Reach`. `reachCheck` fixes, in each round, every vertex
  outside `R` that is fixable then (no choice of a vertex is needed, since by
  `fixable_mono` any order of them is valid). `reachCheck_iff`, `intrinsic_of_district`
  and `idCheckF` as planned; the examples decide them on the textbook graphs, and
  `idCheckF` on the Verma ADMG agrees with `IdAlgo.idCheck` on `Verma.vG`.
* `v4.324`, unit 4: `Nested/Kernel` and `Nested/Verma`. Marginals are sums `sumOut T` over
  the values on `T`, with `margK W S = sumOut (Wᶜ \ S)`. `fixK` is the mb form, written
  `q · q(x_mb) / q(x_r, x_mb)` to avoid nested division. Positivity as `fixK_ne_zero` and
  `fixK_ne_top`, with explicit finiteness of the marginals (the value types are arbitrary,
  so sums can be infinite). `KIndep` with `W = ∅` is `funOf_empty_iff`, in the
  cross-multiplied form of `CondIndep`; the link to `CausalModel.CondIndep` itself comes
  with `IndepIn` in unit 8. `fix_acb` is stated, for now, for a positive law on the
  observed vertices of `vA`, with the Verma functional written through `margK`
  (`Σ_b P(abcd) P(ab) / (P(a) P(abc))`); the form with `toObs` and `vermaL` of item 5
  follows in unit 8. `fix_order_matters` is proved with exact values: the weights are
  natural numbers, `decide` computes their sums, and the two kernels are `1/4` and `3/8`
  at the point where every value is `false`.
* `v4.325`, unit 5: `Nested/Tian`, part 1. `fixK_Q` as planned, for every `W` with `r`
  fixable after `W` (reachability of `W` is not needed for the step). The proof sums out
  the strict descendants `De` of `r` first: they avoid the Markov blanket, and in
  `Q[latClose (Wᶜ ∖ De)]` the vertex `r` has no children, so the factor outside the block
  of its district does not depend on `x_r` and cancels from the ratio. The planned
  correspondence of `ccIn`/`ancIn` with `dis`/`desc` was not needed here; the step uses
  only `proj_dir`, `proj_bi` and the closure lemmas of `latClose`. It moves to unit 7,
  where `identifyTop` uses `ccIn` and `ancIn`. Also `obsK_eq_Q` (the base of unit 6) and
  `Q_ne_zero` (positivity of every latent-closed factor).
* `v4.326`, unit 6: `Nested/TianSeq`. As planned, with two changes. `fixSeqK_eq_do` states
  the indicator as one `if` over the fixed vertices instead of a product of indicators; it
  is proved like `Q_causal`, in `cutIn G X`, where `Xᶜ` is a closed block and, with root
  latents, `Q[Xᶜ] = Q[latClose R]`. `NestedFactorizes` is defined here (not in unit 8), and
  its dependence condition is asked of the factors of the districts only: over every `D`
  it would fail for sets that contain fixed vertices. The `two_fix` instance is
  `Examples.Nested.twoFix_invariant`, on `twoFixG : DAG (Fin 7)` whose projection is
  checked to be `twoFix` by `decide`.
* `v4.327`, unit 7: `Nested/IdCheck`. `idCheck_eq_idCheckF` and `idCheckF_iff` as planned
  (with `Disjoint X Y`). The proof does not follow IDENTIFY round by round as the analysis
  of item 4 sketched; it goes through phase 1's `ADMG.identifyTop_iff` (IDENTIFY says yes
  exactly when `D` is its only good set) and a fixing-side counterpart,
  `reachable_iff_goodF`, for sets joined by arcs inside themselves. So the correspondence
  of `ccIn`/`ancIn` with `dis`/`desc` is needed only for good sets, and for the ancestors
  and blocks of `idCheck` (`mem_ancIn_cut_iff`, `ccIn_cut_eq`). The form for an ADMG on its
  own, through `canon A` (`idCheckF_canon`), is not done; it was marked as a guess, and
  nothing later depends on it.
* `v4.328`, unit 8: `Nested/Markov` and `Nested/Verma`. `augW`, `KGlobalMarkov` and
  `NestedMarkov` as planned (`NestedFactorizes` came in unit 6). `verma_nested`,
  `verma_nested_iff`, `verma_of_nestedMarkov` as planned; `fix_acb` in the form with
  `toObs` and `vermaL` is `fix_acb_vermaL`. `verma_nested` is proved directly, not through
  unit 9: the kernel is `Q[{d, u}]` (`fixSeqK_eq_Q`), which depends only on `c` and `d`.
  Two changes. `nested_converse` speaks of the phase-2 model `M'` on `vG'` and its
  `CausalModel.CondIndep` (as `verma_converse_bool` does) instead of a new `IndepIn P` on
  laws, which the analysis marked as a guess; the law is `M'`'s observed law, and the
  ordinary independences are those of the Verma ADMG (`VermaConverse.Implied`). The sanity
  theorem "`KIndep` with `W = ∅` is `CondIndep`" stays in the kernel form of
  `funOf_empty_iff` (unit 4); the link to `CausalModel.CondIndep` needs a marginal lemma for
  models, and it moves to 3b.
* `v4.329`, unit 9: `Nested/MarkovLat`. `nestedMarkov_lat` as planned, for positive laws
  and root latents. The graph lemma the analysis called the risk turned out smaller than
  feared: no general commutation of projection and fixing is needed. In `G^{|W}` the fixed
  vertices form a hub, and a ball argument (`hub_connect`) shows that an m-separation of
  `X` and `Y` given `Z` also separates one of them, say `X`, from the fixed vertices
  outside `Z` (`augW_split`); then `X` is m-separated from `Y ∪ (W ∖ Z)` in the fixed
  projection, which is the projection of `G_{W̄}` (`fixG_proj`). The rule-3 step is not
  used separately: the fixed vertices are made random, each with its positive observed
  marginal (`softDo`), so one d-separation in `G_{W̄}` gives both the independence and the
  insensitivity to the fixed values outside `Z`. Case (a) or (b) of `KIndep` is chosen by
  the side that `augW_split` separates.
* `v4.330`, unit 10, closing: the axioms of the phase-3 results in
  `verification/AxiomCheck.lean` (30 lines, all standard; 164 in
  `axiom_check_output.txt`), HANDOFF, README, `results.md` and the roadmap, with the
  plain statement that order invariance is proved only for laws of latent-DAG models,
  and the freeze proposal below. `verma_nested_iff` got
  `set_option backward.proofsInPublic true`, so that its statement prints its `by decide`
  proofs inline. The phase stops here, before the freeze.

* `v4.331`: the freeze, as the owner decided: `verification/StatementsPhase3.lean` (the
  proposal below without `fixSet` and `fixSet_factor_lat`; 299 lines of output, 18
  `#print axioms` lines, all standard) and the line `phase3 v4.331` in
  `verification/phases.txt`. The reference `statements_phase3.txt` is written by the
  owner with `scripts/check_phases.sh --baseline phase3`. The roadmap's phase-3b list
  gets A8.

## Freeze proposal (v4.330)

The proposed `verification/StatementsPhase3.lean` is below. It was run with
`lake env lean` at v4.330: 317 lines of output, no errors, and all 19 `#print axioms`
lines standard. Compared with the freeze plan above:

* **Added definitions**, on which the printed ones depend: `Computable.reachStep` and
  `reachSet` (used by `desc`, `dis` and `ystar`), `ADMG.fixRound`, `ADMG.upOut`,
  `ADMG.Kern`, `ADMG.sumOut`, `Nested.obsα`, and `Nested.Verma.Ob` with the vertices
  `va` to `vd`.
* **Added statements:** `idCheckF_iff_reachable` (unit 3), `fix_acb_vermaL` (the form of
  `fix_acb` with `toObs` and `vermaL`), and `fix_order_matters`, which records that
  invariance fails off the model.
* **`NestedFactorizes`** is left out (the owner's decision 5). `fixSet` is printed,
  because `fixSet_factor_lat` is stated with it; it is `fixSeqK` along a sequence chosen
  by `Classical.choose`, and `0` for a set that is not reachable.
* `ValidSeq` and `fixSeqK` are printed by their defining equations (`#check @….eq_def`),
  as `blockedAux` is in phase 2.

**Decisions for the owner.**

1. **Who writes the files.** With the owner's go-ahead, the next step writes this file to
   `verification/StatementsPhase3.lean` and appends the manifest line

   ```
   phase3   v4.331     verification/StatementsPhase3.lean   verification/statements_phase3.txt
   ```

   in one commit tagged `v4.331`. The owner then runs
   `scripts/check_phases.sh --baseline phase3`. Or the owner writes both files.
2. **`fixSet` and `fixSet_factor_lat`.** They are in the proposal. If the owner prefers to
   freeze only statements in the `fixSeqK` form (item 2, risk 2 of this note), both lines
   can go; `fixSeqK_eq_Q` already says the same for every valid sequence.
3. **Auxiliary proof names.** The bodies of `va` to `vd` print their lifted proofs
   (`Nested.Verma.va._proof_1`, …), as `VermaConverse.vG'` does in phase 2. No statement
   prints one.

**A point for later (decision 4).** The bridge assumes latents without parents. Phase 1's
A1 and A5 carry the graph statements and the ID check over to latents with parents. For
the statements about laws, A4 (`exo_embed`) moves every model on `exo G U` to a model on
`G` with the same observed and interventional laws. So every law that `fixSeqK_eq_Q` and
`nestedMarkov_lat` cover is a law of a model on `G`. The converse, that every model on `G`
has its law covered, needs A8 (`exo_represent`), which phase 1 left optional.

```lean
/-
The frozen statements of phase 3 (v4.321–v4.329): fixing, the nested Markov property, and
its bridge to Tian's c-factors and the ID check, for laws of DAGs whose latents are roots.
`scripts/check_phases.sh` runs this file and compares its output with
`verification/statements_phase3.txt` (see `verification/phases.txt`). No later step may
change any line of that output; only the owner changes this file and the reference.

The definitions printed are those the statements depend on and that
`verification/PublicStatements.lean`, `StatementsPhase1.lean` and `StatementsPhase2.lean`
do not already freeze (`ValidSeq` and `fixSeqK` by their defining equations, since
`#print` shows their structural recursion as `brecOn`). `NestedFactorizes` is not frozen
(the owner's decision 5): phase 3b is to prove it equivalent to `NestedMarkov` first. The
`#print axioms` lines freeze the axioms as well.

Order invariance of the fixed kernels is frozen only for laws of latent-DAG models
(`fixSeqK_invariant_lat`); `fix_order_matters` shows that it fails for other laws.
-/
import PearlDoCalculus

set_option pp.fullNames true
set_option pp.proofs false

/-! ## Definitions -/

-- reachability, by rounds
#print Computable.reachStep
#print Computable.reachSet
-- fixing on graphs
#print PearlDoCalculus.ADMG.fixG
#print PearlDoCalculus.ADMG.desc
#print PearlDoCalculus.ADMG.dis
#print PearlDoCalculus.ADMG.paSet
#print PearlDoCalculus.ADMG.mb
#print PearlDoCalculus.ADMG.Fixable
#check @PearlDoCalculus.ADMG.ValidSeq.eq_def
#print PearlDoCalculus.ADMG.Reachable
#print PearlDoCalculus.ADMG.Intrinsic
#print PearlDoCalculus.ADMG.fixRound
#print PearlDoCalculus.ADMG.reachCheck
#print PearlDoCalculus.ADMG.upOut
#print PearlDoCalculus.ADMG.ystar
#print PearlDoCalculus.ADMG.districtsIn
#print PearlDoCalculus.ADMG.idCheckF
-- fixing on kernels
#print PearlDoCalculus.ADMG.Kern
#print PearlDoCalculus.ADMG.setOn
#print PearlDoCalculus.ADMG.sumOut
#print PearlDoCalculus.ADMG.margK
#print PearlDoCalculus.ADMG.fixK
#check @PearlDoCalculus.ADMG.fixSeqK.eq_def
#print PearlDoCalculus.ADMG.fixSet
-- the nested Markov property
#print PearlDoCalculus.ADMG.FunOf
#print PearlDoCalculus.ADMG.KIndep
#print PearlDoCalculus.ADMG.augW
#print PearlDoCalculus.ADMG.KGlobalMarkov
#print PearlDoCalculus.ADMG.NestedMarkov
-- the bridge to latent DAGs
#print PearlDoCalculus.Nested.obsα
#print PearlDoCalculus.Nested.toObs
#print PearlDoCalculus.Nested.obsK
#print PearlDoCalculus.Nested.latClose
-- the Verma ADMG
#print Nested.Verma.Ob
#print Nested.Verma.vA
#print Nested.Verma.va
#print Nested.Verma.vb
#print Nested.Verma.vc
#print Nested.Verma.vd

/-! ## Statements -/

-- fixing on graphs
#check @PearlDoCalculus.ADMG.fixable_mono
#check @PearlDoCalculus.ADMG.exists_fixable
#check @PearlDoCalculus.ADMG.reachCheck_iff
#check @PearlDoCalculus.ADMG.intrinsic_of_district
#check @PearlDoCalculus.ADMG.idCheckF_iff_reachable
-- fixing a latent-DAG law gives Tian's c-factors
#check @PearlDoCalculus.Nested.fixSeqK_eq_Q
#check @PearlDoCalculus.Nested.fixSeqK_invariant_lat
#check @PearlDoCalculus.Nested.fixSeqK_eq_do
#check @PearlDoCalculus.Nested.fixSet_factor_lat
-- the ID check read through fixing
#check @PearlDoCalculus.Nested.idCheck_eq_idCheckF
#check @PearlDoCalculus.Nested.idCheckF_iff
-- laws of latent DAGs are nested Markov
#check @PearlDoCalculus.Nested.nestedMarkov_lat
-- the Verma constraint as a nested independence
#check @Nested.Verma.fix_acb
#check @Nested.Verma.fix_acb_vermaL
#check @Nested.Verma.fix_order_matters
#check @Nested.Verma.verma_nested
#check @Nested.Verma.verma_nested_iff
#check @Nested.Verma.verma_of_nestedMarkov
#check @Nested.Verma.nested_converse

/-! ## Axioms -/

#print axioms PearlDoCalculus.ADMG.fixable_mono
#print axioms PearlDoCalculus.ADMG.exists_fixable
#print axioms PearlDoCalculus.ADMG.reachCheck_iff
#print axioms PearlDoCalculus.ADMG.intrinsic_of_district
#print axioms PearlDoCalculus.ADMG.idCheckF_iff_reachable
#print axioms PearlDoCalculus.Nested.fixSeqK_eq_Q
#print axioms PearlDoCalculus.Nested.fixSeqK_invariant_lat
#print axioms PearlDoCalculus.Nested.fixSeqK_eq_do
#print axioms PearlDoCalculus.Nested.fixSet_factor_lat
#print axioms PearlDoCalculus.Nested.idCheck_eq_idCheckF
#print axioms PearlDoCalculus.Nested.idCheckF_iff
#print axioms PearlDoCalculus.Nested.nestedMarkov_lat
#print axioms Nested.Verma.fix_acb
#print axioms Nested.Verma.fix_acb_vermaL
#print axioms Nested.Verma.fix_order_matters
#print axioms Nested.Verma.verma_nested
#print axioms Nested.Verma.verma_nested_iff
#print axioms Nested.Verma.verma_of_nestedMarkov
#print axioms Nested.Verma.nested_converse
```
