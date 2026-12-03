/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.ADMG.Projection
public import PearlDoCalculus.Identification.Basic

/-!
# The embedding of the exogenous form into the graph (A4)

Every model on the exogenous form `exo G U`, where the latents have no parents, is
simulated by a model on `G`, whose latents may have parents, with the same observed law
and the same laws under interventions on observed sets (`docs/design-admg.md`, A4). This
is the direction of the projection lemma that completeness needs: the two models that
disagree on an effect are built on a graph with parentless latents, and here they become
models on `G`.

**The construction.** A vertex `v` of `G` *needs* the vertices that reach it through
latents (`needs`): for an observed `v` these are its parents in `exo G U`; for a latent
`v`, the vertices whose values it must pass on. Each needed vertex is *carried* by a
parent of `v` in `G` (`exists_parent_carry`): a latent carries itself and what it needs,
an observed vertex only itself (`carry`). The embedded model `embed M` has at `v` the value
type `embedTypes G U α v`, a value for every vertex `v` carries. Its kernel reads the
needed values from the parents (`readPa`, through a chosen parent `src`), draws the value
of `v` from the kernel of `M` on these values, and passes the rest on (`outVal`). For an
observed `v` the type is the one-point function type on `{v}`, in bijection with `α v`
through `wrapS`.

**Why the joints agree.** A full assignment `s` of the embedded model is *consistent*
(`Cons`) when every copy of a value equals the value at its own vertex. On a consistent
`s` each kernel factor of `embed M` is the kernel factor of `M` at the values of `s`
(`kfac_embed_of_cons`). On an inconsistent `s`, a latent of least rank with a wrong copy
has a factor `0`, since its parent carries the right copy (`exists_kfac_embed_eq_zero`).
So the joint of `embed M` is the joint of `M` pushed forward by the injective `expand`
(`fullJoint_embed`), and the same holds under `do(X = x)` for observed `X`, since the
kernels on `X` become point masses in both models and the zero factor sits at a latent
(`fullJoint_do_embed`). Marginals on observed sets follow (`marginal_embed`,
`marginal_do_embed`).

**The transfer.** If `P(Y | do(X))` is identifiable on `G` with the value types
`embedTypes G U α`, it is identifiable on `exo G U` with `α`
(`identifiable_exo_of_embed`): two models on `exo G U` that agree on the observed law
embed into two models on `G` that agree on it, and their effects are those of the
embedded models.

The vertex type is in `Type`, so that the value types `embedTypes G U α` are in `Type`
like `α`, as the completeness theorems require (they quantify over `α : V → Type`).

**Main results.** `needs`, `carry`, `embedTypes`, `embed`, `expand`, `flat`, `Cons`,
`wrapS`, `kfac_embed_of_cons`, `exists_kfac_embed_eq_zero`, `fullJoint_embed`,
`fullJoint_do_embed`, `marginal_embed`, `marginal_do_embed`, `exo_embed` (A4),
`identifiable_exo_of_embed`, `not_identifiable_of_exo`.
-/

@[expose] public section

open PearlDoCalculus DAG DAG.CausalModel DoCalculus Identification
open scoped ENNReal

namespace PearlDoCalculus.ADMG

variable {V : Type} [DecidableEq V] [Fintype V]

/-! ## What a vertex needs and carries -/

section carry

variable (G : DAG V) (U : Finset V)

/-- The vertices that reach `v` through latents: what `v` needs from its parents. -/
def needs (v : V) : Finset V := Finset.univ.filter (fun w => v ∈ latReach G U w)

/-- What `v` carries in the embedded model: itself, and for a latent also what it needs. -/
def carry (v : V) : Finset V := if v ∈ U then insert v (needs G U v) else {v}

lemma self_mem_carry (v : V) : v ∈ carry G U v := by
  unfold carry
  split_ifs
  · exact Finset.mem_insert_self v _
  · exact Finset.mem_singleton_self v

lemma mem_needs_of_carry {v w : V} (hw : w ∈ carry G U v) (hne : w ≠ v) :
    w ∈ needs G U v := by
  unfold carry at hw
  split_ifs at hw
  · rcases Finset.mem_insert.mp hw with h | h
    · exact absurd h hne
    · exact h
  · exact absurd (Finset.mem_singleton.mp hw) hne

lemma eq_of_mem_carry_of_notMem {v w : V} (hv : v ∉ U) (hw : w ∈ carry G U v) : w = v := by
  unfold carry at hw
  rw [if_neg hv] at hw
  exact Finset.mem_singleton.mp hw

/-- An observed vertex needs exactly its parents in `exo G U`; in general, a parent in
`exo G U` is needed. -/
lemma mem_needs_of_exo_parent {v w : V} (h : w ∈ (exo G U).parents v) : w ∈ needs G U v :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_parents.mp h).2⟩

/-- **A needed vertex is carried by a parent**: the last edge of a path through latents
from `w` to `v` comes from `w` itself or from a latent that `w` reaches. -/
lemma exists_parent_carry {v w : V} (h : w ∈ needs G U v) :
    ∃ q ∈ G.parents v, w ∈ carry G U q := by
  obtain ⟨b, hwb, hbv⟩ := mem_latReach.mp (Finset.mem_filter.mp h).2
  rcases Relation.ReflTransGen.cases_tail hbv with hb | ⟨q, hbq, hqv⟩
  · subst hb
    exact ⟨w, mem_parents.mpr hwb, self_mem_carry G U w⟩
  · refine ⟨q, mem_parents.mpr hqv.2, ?_⟩
    have hq : q ∈ latReach G U w := mem_latReach.mpr ⟨b, hwb, hbq⟩
    unfold carry
    rw [if_pos hqv.1]
    exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩)

/-- The parent from which `v` reads a needed vertex. -/
noncomputable def src {v w : V} (h : w ∈ needs G U v) : {q // q ∈ G.parents v} :=
  ⟨Classical.choose (exists_parent_carry G U h),
    (Classical.choose_spec (exists_parent_carry G U h)).1⟩

lemma mem_carry_src {v w : V} (h : w ∈ needs G U v) : w ∈ carry G U (src G U h).1 :=
  (Classical.choose_spec (exists_parent_carry G U h)).2

/-- The parent `src` has a smaller rank. -/
lemma rank_src_lt {v w : V} (h : w ∈ needs G U v) : G.rank (src G U h).1 < G.rank v :=
  G.rank_strict_mono _ _ (mem_parents.mp (src G U h).2)

end carry

/-! ## The embedded model -/

section model

variable (G : DAG V) (U : Finset V) {α : V → Type}

/-- **The value types of the embedded model**: a value for every vertex `v` carries. -/
abbrev embedTypes (α : V → Type) (v : V) : Type := ∀ w : {w // w ∈ carry G U v}, α w.1

/-- Transport a value along an equality of vertices. -/
def castTo {w v : V} (h : w = v) (a : α v) : α w := h ▸ a

/-- Read a needed vertex from the parents, at the chosen parent `src`. -/
noncomputable def readPa {v : V} (pa : ∀ q : {q // q ∈ G.parents v}, embedTypes G U α q.1)
    {w : V} (h : w ∈ needs G U v) : α w :=
  pa (src G U h) ⟨w, mem_carry_src G U h⟩

/-- The value of `v` in the embedded model: `a` at `v`, and the copies read from the
parents at the other carried vertices. -/
noncomputable def outVal {v : V} (pa : ∀ q : {q // q ∈ G.parents v}, embedTypes G U α q.1)
    (a : α v) : embedTypes G U α v :=
  fun w => if hw : w.1 = v then castTo hw a else readPa G U pa (mem_needs_of_carry G U w.2 hw)

/-- **The embedded model** on `G` of a model `M` on `exo G U`. -/
noncomputable def embed (M : (exo G U).CausalModel α) : G.CausalModel (embedTypes G U α) where
  fin := fun v => by
    letI := M.fin
    letI := M.deq
    infer_instance
  deq := fun v => by
    letI := M.fin
    letI := M.deq
    infer_instance
  kernel := fun v pa =>
    (M.kernel v (fun e => readPa G U pa (mem_needs_of_exo_parent G U e.2))).map
      (outVal G U pa)

end model

/-! ## Consistent assignments -/

section cons

variable {G : DAG V} {U : Finset V} {α : V → Type}

/-- The value of every vertex at its own place. -/
def flat (s : Assignment (α := embedTypes G U α) (Finset.univ : Finset V)) :
    Assignment (α := α) (Finset.univ : Finset V) :=
  fun v => s v ⟨v.1, self_mem_carry G U v.1⟩

variable (G U) in
/-- Every vertex carries copies of the values of the vertices it carries. -/
def expand (s : Assignment (α := α) (Finset.univ : Finset V)) :
    Assignment (α := embedTypes G U α) (Finset.univ : Finset V) :=
  fun _ w => s ⟨w.1, Finset.mem_univ _⟩

/-- **Consistency**: every copy equals the value at its own vertex. -/
def Cons (s : Assignment (α := embedTypes G U α) (Finset.univ : Finset V)) : Prop :=
  ∀ v w, s v w = s ⟨w.1, Finset.mem_univ _⟩ ⟨w.1, self_mem_carry G U w.1⟩

lemma flat_expand (s : Assignment (α := α) (Finset.univ : Finset V)) :
    flat (expand G U s) = s := rfl

lemma cons_expand (s : Assignment (α := α) (Finset.univ : Finset V)) :
    Cons (expand G U s) := fun _ _ => rfl

lemma expand_flat {s : Assignment (α := embedTypes G U α) (Finset.univ : Finset V)}
    (h : Cons s) : expand G U (flat s) = s :=
  funext fun v => funext fun w => (h v w).symm

lemma expand_injective : Function.Injective (expand (α := α) G U) := fun a b h => by
  rw [← flat_expand a, ← flat_expand b, h]

open Classical in
/-- The pushforward by `expand` at `s`: the weight of `flat s` if `s` is consistent, and
`0` otherwise. -/
lemma map_expand_apply (p : PMF (Assignment (α := α) (Finset.univ : Finset V)))
    (s : Assignment (α := embedTypes G U α) (Finset.univ : Finset V)) :
    (p.map (expand G U)) s = if Cons s then p (flat s) else 0 := by
  rw [PMF.map_apply]
  split_ifs with h
  · rw [tsum_eq_single (flat s)]
    · rw [if_pos (expand_flat h).symm]
    · intro a ha
      rw [if_neg]
      intro e
      exact ha (by rw [e, flat_expand])
  · refine ENNReal.tsum_eq_zero.mpr fun a => ?_
    rw [if_neg]
    intro e
    exact h (e ▸ cons_expand a)

end cons

/-! ## The kernel factors -/

section kfac

variable {G : DAG V} {U : Finset V} {α : V → Type}

/-- **On a consistent assignment the kernel factors agree.** -/
theorem kfac_embed_of_cons (M : (exo G U).CausalModel α)
    {s : Assignment (α := embedTypes G U α) (Finset.univ : Finset V)} (h : Cons s) (v : V) :
    kfac (embed G U M) Finset.univ s v = kfac M Finset.univ (flat s) v := by
  rw [kfac_univ, kfac_univ]
  show ((M.kernel v _).map (outVal G U _)) _ = _
  rw [PMF.map_apply, tsum_eq_single (flat s ⟨v, Finset.mem_univ v⟩)]
  · rw [if_pos]
    · congr 1
      exact congrArg (M.kernel v) (funext fun e => h _ _)
    · funext w
      unfold outVal
      split_ifs with hw
      · obtain ⟨w, hwc⟩ := w
        simp only at hw
        subst hw
        rfl
      · unfold readPa
        rw [h ⟨v, Finset.mem_univ v⟩ w]
        exact (h ⟨(src G U (mem_needs_of_carry G U w.2 hw)).1, Finset.mem_univ _⟩
          ⟨w.1, mem_carry_src G U (mem_needs_of_carry G U w.2 hw)⟩).symm
  · intro a ha
    rw [if_neg]
    intro e
    apply ha
    have := congrFun e ⟨v, self_mem_carry G U v⟩
    unfold outVal at this
    rw [dif_pos rfl] at this
    exact this.symm

/-- **On an inconsistent assignment some latent has a kernel factor `0`**: a latent of
least rank with a wrong copy, since the parent it reads the copy from has the right one. -/
theorem exists_kfac_embed_eq_zero (M : (exo G U).CausalModel α)
    {s : Assignment (α := embedTypes G U α) (Finset.univ : Finset V)} (h : ¬ Cons s) :
    ∃ v ∈ U, kfac (embed G U M) Finset.univ s v = 0 := by
  classical
  let B : Finset V := Finset.univ.filter fun v => ¬ ∀ w : {w // w ∈ carry G U v},
    s ⟨v, Finset.mem_univ v⟩ w = s ⟨w.1, Finset.mem_univ _⟩ ⟨w.1, self_mem_carry G U w.1⟩
  have hB : B.Nonempty := by
    simp only [Cons, not_forall] at h
    obtain ⟨v, w, hw⟩ := h
    exact ⟨v.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hall => hw (hall w)⟩⟩
  obtain ⟨v, hvB, hmin⟩ := Finset.exists_min_image B G.rank hB
  have hv := (Finset.mem_filter.mp hvB).2
  simp only [not_forall] at hv
  obtain ⟨⟨w, hwc⟩, hw⟩ := hv
  have hwv : w ≠ v := by
    rintro rfl
    exact hw rfl
  have hvU : v ∈ U := by
    by_contra hvU
    exact hwv (eq_of_mem_carry_of_notMem G U hvU hwc)
  have hn := mem_needs_of_carry G U hwc hwv
  -- the parent it reads `w` from has the right copy
  have hq : s ⟨(src G U hn).1, Finset.mem_univ _⟩ ⟨w, mem_carry_src G U hn⟩ =
      s ⟨w, Finset.mem_univ _⟩ ⟨w, self_mem_carry G U w⟩ := by
    by_contra hne
    have hqB : (src G U hn).1 ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun hall => hne (hall ⟨w, mem_carry_src G U hn⟩)⟩
    exact absurd (hmin _ hqB) (not_le.mpr (rank_src_lt G U hn))
  refine ⟨v, hvU, ?_⟩
  rw [kfac_univ]
  show ((M.kernel v _).map (outVal G U _)) _ = 0
  rw [PMF.map_apply]
  refine ENNReal.tsum_eq_zero.mpr fun a => ?_
  rw [if_neg]
  intro e
  have := congrFun e ⟨w, hwc⟩
  unfold outVal at this
  rw [dif_neg hwv] at this
  exact hw (this.trans hq)

end kfac

/-! ## The joints -/

section joint

variable {G : DAG V} {U : Finset V} {α : V → Type}

/-- **A4, the observed joint**: the joint of `embed M` is the joint of `M` pushed forward
by `expand`. -/
theorem fullJoint_embed (M : (exo G U).CausalModel α) :
    (embed G U M).fullJoint = M.fullJoint.map (expand G U) := by
  ext s
  rw [fullJoint_apply_prod, map_expand_apply]
  split_ifs with h
  · rw [fullJoint_apply_prod]
    exact Finset.prod_congr rfl fun v _ => kfac_embed_of_cons M h v
  · obtain ⟨v, _, hv⟩ := exists_kfac_embed_eq_zero M h
    exact Finset.prod_eq_zero (Finset.mem_univ v) hv

variable (G U) in
/-- An assignment of observed vertices, in the value types of the embedded model. -/
def wrapS {S : Finset V} (hS : S ⊆ Uᶜ) (a : Assignment (α := α) S) :
    Assignment (α := embedTypes G U α) S :=
  fun v w => castTo (eq_of_mem_carry_of_notMem G U (Finset.mem_compl.mp (hS v.2)) w.2) (a v)

lemma wrapS_injective {S : Finset V} (hS : S ⊆ Uᶜ) :
    Function.Injective (wrapS (α := α) G U hS) := fun a b h => by
  funext v
  have := congrFun (congrFun h v) ⟨v.1, self_mem_carry G U v.1⟩
  exact this

/-- On an observed vertex, a value of the embedded model is the wrapped value at the
vertex itself. -/
lemma eq_wrapS_iff {S : Finset V} (hS : S ⊆ Uᶜ) (a : Assignment (α := α) S)
    (v : {v // v ∈ S}) (b : embedTypes G U α v.1) :
    b = wrapS G U hS a v ↔ b ⟨v.1, self_mem_carry G U v.1⟩ = a v := by
  constructor
  · intro e
    rw [e]
    rfl
  · intro e
    funext w
    obtain ⟨w, hw⟩ := w
    obtain rfl := eq_of_mem_carry_of_notMem G U (Finset.mem_compl.mp (hS v.2)) hw
    exact e

/-- **A4, under an intervention** on an observed set `X`: the joint of
`do(X = wrapS x)` in `embed M` is the joint of `do(X = x)` in `M`, pushed forward by
`expand`. -/
theorem fullJoint_do_embed (M : (exo G U).CausalModel α) {X : Finset V} (hX : X ⊆ Uᶜ)
    (x : Assignment (α := α) X) :
    (doModel (embed G U M) X (wrapS G U hX x)).fullJoint =
      (doModel M X x).fullJoint.map (expand G U) := by
  ext s
  rw [fullJoint_apply_prod, map_expand_apply]
  split_ifs with h
  · rw [fullJoint_apply_prod]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [kfac_doModel, kfac_doModel]
    split_ifs with hv hs hs' hs'
    · rfl
    · exact absurd ((eq_wrapS_iff hX x ⟨v, hv⟩ _).mp hs) hs'
    · exact absurd ((eq_wrapS_iff hX x ⟨v, hv⟩ _).mpr hs') hs
    · rfl
    · exact kfac_embed_of_cons M h v
  · obtain ⟨v, hvU, hv⟩ := exists_kfac_embed_eq_zero M h
    refine Finset.prod_eq_zero (Finset.mem_univ v) ?_
    rw [kfac_doModel, dif_neg (fun hvX => Finset.mem_compl.mp (hX hvX) hvU)]
    exact hv

/-- Restricting an expanded assignment to an observed set is wrapping its restriction. -/
lemma restrict_expand {S : Finset V} (hS : S ⊆ Uᶜ)
    (s : Assignment (α := α) (Finset.univ : Finset V)) :
    (expand G U s).restrict (Finset.subset_univ S) =
      wrapS G U hS (s.restrict (Finset.subset_univ S)) := by
  funext v w
  obtain ⟨w, hw⟩ := w
  obtain rfl := eq_of_mem_carry_of_notMem G U (Finset.mem_compl.mp (hS v.2)) hw
  rfl

/-- A pushed-forward joint, restricted to an observed set. -/
lemma map_expand_restrict {S : Finset V} (hS : S ⊆ Uᶜ)
    (p : PMF (Assignment (α := α) (Finset.univ : Finset V))) :
    (p.map (expand G U)).map (Assignment.restrict (Finset.subset_univ S)) =
      (p.map (Assignment.restrict (Finset.subset_univ S))).map (wrapS G U hS) := by
  rw [PMF.map_comp, PMF.map_comp]
  congr 1
  funext s
  exact restrict_expand hS s

/-- **The observed marginals of the embedded model** are those of `M`, wrapped. -/
theorem marginal_embed (M : (exo G U).CausalModel α) {S : Finset V} (hS : S ⊆ Uᶜ) :
    (embed G U M).marginal S = (M.marginal S).map (wrapS G U hS) := by
  unfold marginal
  rw [fullJoint_embed, map_expand_restrict hS]

/-- **The marginals of the embedded model under an intervention** on an observed set are
those of `M`, wrapped. -/
theorem marginal_do_embed (M : (exo G U).CausalModel α) {X S : Finset V} (hX : X ⊆ Uᶜ)
    (hS : S ⊆ Uᶜ) (x : Assignment (α := α) X) :
    (doModel (embed G U M) X (wrapS G U hX x)).marginal S =
      ((doModel M X x).marginal S).map (wrapS G U hS) := by
  unfold marginal
  rw [fullJoint_do_embed M hX x, map_expand_restrict hS]

/-- The pushforward by the injective `wrapS`, at a wrapped assignment. -/
lemma map_wrapS_apply {S : Finset V} (hS : S ⊆ Uᶜ) (p : PMF (Assignment (α := α) S))
    (a : Assignment (α := α) S) : (p.map (wrapS G U hS)) (wrapS G U hS a) = p a := by
  rw [PMF.map_apply, tsum_eq_single a]
  · rw [if_pos rfl]
  · intro b hb
    rw [if_neg]
    intro e
    exact hb (wrapS_injective hS e).symm

/-- Every assignment of an observed set in the embedded value types is a wrapped one. -/
lemma exists_wrapS {S : Finset V} (hS : S ⊆ Uᶜ)
    (b : Assignment (α := embedTypes G U α) S) : ∃ a, wrapS G U hS a = b :=
  ⟨fun v => b v ⟨v.1, self_mem_carry G U v.1⟩, funext fun v =>
    ((eq_wrapS_iff hS _ v (b v)).mpr rfl).symm⟩

/-- **A4, the backward projection lemma**: every model on `exo G U` is simulated by a model
on `G`, with the value types `embedTypes G U α`, with the same marginals on observed sets,
with and without an intervention on an observed set. -/
theorem exo_embed (M : (exo G U).CausalModel α) :
    ∃ M' : G.CausalModel (embedTypes G U α),
      (∀ (S : Finset V) (hS : S ⊆ Uᶜ), M'.marginal S = (M.marginal S).map (wrapS G U hS)) ∧
      ∀ (X : Finset V) (hX : X ⊆ Uᶜ) (x : Assignment (α := α) X) (S : Finset V)
        (hS : S ⊆ Uᶜ), (doModel M' X (wrapS G U hX x)).marginal S =
          ((doModel M X x).marginal S).map (wrapS G U hS) :=
  ⟨embed G U M, fun _ hS => marginal_embed M hS,
    fun _ hX x _ hS => marginal_do_embed M hX hS x⟩

end joint

/-! ## The transfer of identifiability -/

section transfer

variable {G : DAG V} {U : Finset V}

/-- Restricting a wrapped assignment is wrapping the restriction. -/
lemma restrict_wrapS {α : V → Type} {S T : Finset V} (hS : S ⊆ Uᶜ) (hT : T ⊆ Uᶜ)
    (hTS : T ⊆ S) (a : Assignment (α := α) S) :
    (wrapS G U hS a).restrict hTS = wrapS G U hT (a.restrict hTS) := rfl

/-- **Identifiability passes from `G` to `exo G U`**: if `P(Y | do(X))` is identifiable on
`G` with the value types `embedTypes G U α`, it is identifiable on `exo G U` with `α`. -/
theorem identifiable_exo_of_embed {α : V → Type} {X Y : Finset V} (hX : X ⊆ Uᶜ)
    (hY : Y ⊆ Uᶜ) (h : Identifiable G (embedTypes G U α) Uᶜ X Y) :
    Identifiable (exo G U) α Uᶜ X Y := by
  intro M₁ M₂ hM hpos t
  have hO : (Uᶜ : Finset V) ⊆ Uᶜ := subset_rfl
  have hYX : Y ∪ X ⊆ Uᶜ := Finset.union_subset hY hX
  have hM' : (embed G U M₁).marginal Uᶜ = (embed G U M₂).marginal Uᶜ := by
    rw [marginal_embed M₁ hO, marginal_embed M₂ hO, hM]
  have hpos' : ∀ a, (embed G U M₁).marginal Uᶜ a ≠ 0 := by
    intro a
    obtain ⟨b, rfl⟩ := exists_wrapS hO a
    rw [marginal_embed M₁ hO, map_wrapS_apply]
    exact hpos b
  have key := h (embed G U M₁) (embed G U M₂) hM' hpos' (wrapS G U hYX t)
  rw [restrict_wrapS hYX hX, restrict_wrapS hYX hY, marginal_do_embed M₁ hX hY,
    marginal_do_embed M₂ hX hY, map_wrapS_apply, map_wrapS_apply] at key
  exact key

/-- **The contrapositive, for completeness**: a non-identifiable effect on `exo G U` is
non-identifiable on `G`, with the value types `embedTypes G U α`. -/
theorem not_identifiable_of_exo {α : V → Type} {X Y : Finset V} (hX : X ⊆ Uᶜ)
    (hY : Y ⊆ Uᶜ) (h : ¬ Identifiable (exo G U) α Uᶜ X Y) :
    ¬ Identifiable G (embedTypes G U α) Uᶜ X Y :=
  fun hG => h (identifiable_exo_of_embed hX hY hG)

end transfer

end PearlDoCalculus.ADMG
