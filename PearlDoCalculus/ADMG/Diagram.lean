/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.Nested.General

/-!
# Identification depends only on the latent projection

`Identification.Identifiable G α O X Y` compares two models on the *same* latent DAG `G`.
SP08's Definition 2 compares all models that induce the same causal diagram, and two latent
DAGs with different latents can have the same diagram, the latent projection. This file
proves that, when the ID check says yes, the effect does not depend on which latent DAG
produced the diagram: two models on latent DAGs `G₁` and `G₂` with the same latent
projection and the same positive observed law give the same `P(Y | do(X))`
(`ADMG.effect_eq_of_proj`). It answers a finding of the V4 review.

**The setting.** Both graphs are DAGs on one vertex type `V`, with the same latent set `U`
and so the same observed vertices `Uᶜ`. A latent may be used by at most one of the two
graphs: each latent is isolated in `G₁` or in `G₂` (`Isolated`). Two latent DAGs over the
same observed variables are put in this form by taking the disjoint union of their latents;
`ADMG/DiagramUnion` proves that step (`effect_eq_of_proj_sum`).
The projections must have the same edges and arcs; their ranks may differ.

**The proof.** The merged graph `mergeDAG` has the edges of both graphs. A path through latents
in it stays in one of the two graphs, since a latent with an edge of one graph is isolated in
the other (`latReach_merge`); so it has the same projection as `G₁` and `G₂`
(`proj_merge_dir`, `proj_merge_bi`). Its rank (`mergeRank`) puts each latent of `G₂` just
above the observed vertices that reach it in `G₂`; that the projections agree makes this
consistent with the rank of `G₁`. A model on a graph is a model on any graph with more edges,
whose kernels ignore the new parents (`liftModel`), with the same joint law and the same
interventional laws (`fullJoint_liftModel`, `doModel_liftModel`). The ID check of the merged
graph is that of `G₁`: both are the fixing check of the same projection
(`Nested.idCheck_eq_idCheckF_general`), which reads only the edges and arcs of an ADMG, not
its rank (`idCheckF_congr`); so the ID check depends only on the projection, for any two
latent DAGs (`idCheck_eq_of_proj`). So `IdAlgo.idCheck_sound` on the merged graph, applied
to the two lifted models, gives the theorem.

**Main results.** `ADMG.idCheckF_congr`, `ADMG.liftModel`, `ADMG.fullJoint_liftModel`,
`ADMG.doModel_liftModel`, `ADMG.Isolated`, `ADMG.mergeDAG`, `ADMG.latReach_merge`,
`ADMG.proj_merge_dir`, `ADMG.proj_merge_bi`, `ADMG.idCheck_eq_of_proj`,
`ADMG.effect_eq_of_proj`.
-/

@[expose] public section

open PearlDoCalculus PearlDoCalculus.DAG PearlDoCalculus.DAG.CausalModel DoCalculus
  Identification IdAlgo

namespace PearlDoCalculus.ADMG

/-! ## The fixing check does not read the rank -/

section rank

variable {O : Type*} [DecidableEq O] [Fintype O]

/-- **The fixing check reads only the edges and arcs**: two ADMGs with the same edges and
arcs, and possibly different ranks, give the same answer. -/
theorem idCheckF_congr {A B : ADMG O} (hd : ∀ a b, A.dir a b ↔ B.dir a b)
    (hb : ∀ a b, A.bi a b ↔ B.bi a b) (X Y : Finset O) :
    A.idCheckF X Y = B.idCheckF X Y := by
  obtain ⟨d, dd, b, db, s, i, r, m⟩ := A
  obtain ⟨d', dd', b', db', s', i', r', m'⟩ := B
  have h1 : d = d' := funext fun x => funext fun y => propext (hd x y)
  have h2 : b = b' := funext fun x => funext fun y => propext (hb x y)
  subst h1 h2
  have h4 : dd = dd' := Subsingleton.elim _ _
  have h5 : db = db' := Subsingleton.elim _ _
  subst h4 h5
  rfl

end rank

/-! ## A model on a graph with more edges -/

section lift

variable {V : Type*} [DecidableEq V] [Fintype V] {α : V → Type*} {G H : DAG V}

/-- **A model on `G` as a model on `H ⊇ G`**: each kernel reads only the parents it had in
`G`. -/
noncomputable def liftModel (hGH : ∀ a b, G.edge a b → H.edge a b) (M : G.CausalModel α) :
    H.CausalModel α where
  fin := M.fin
  deq := M.deq
  kernel v p := M.kernel v fun u => p ⟨u.1, mem_parents.mpr (hGH _ _ (mem_parents.mp u.2))⟩

/-- The lifted model has the joint law of the model. -/
theorem fullJoint_liftModel (hGH : ∀ a b, G.edge a b → H.edge a b) (M : G.CausalModel α) :
    (liftModel hGH M).fullJoint = M.fullJoint := by
  ext u
  rw [fullJoint_apply_prod, fullJoint_apply_prod]
  refine Finset.prod_congr rfl fun v _ => ?_
  unfold kfac
  rw [dif_pos ⟨Finset.mem_univ v, Finset.subset_univ _⟩,
    dif_pos ⟨Finset.mem_univ v, Finset.subset_univ _⟩]
  rfl

/-- The lifted model has the marginals of the model. -/
theorem marginal_liftModel (hGH : ∀ a b, G.edge a b → H.edge a b) (M : G.CausalModel α)
    (S : Finset V) : (liftModel hGH M).marginal S = M.marginal S := by
  unfold marginal
  rw [fullJoint_liftModel]

/-- Cutting the edges into `X` keeps `G ⊆ H`. -/
theorem cutIn_mono (hGH : ∀ a b, G.edge a b → H.edge a b) (X : Finset V) :
    ∀ a b, (cutIn G X).edge a b → (cutIn H X).edge a b :=
  fun a b h => ⟨hGH a b h.1, h.2⟩

/-- **An intervention commutes with the lift.** -/
theorem doModel_liftModel (hGH : ∀ a b, G.edge a b → H.edge a b) (M : G.CausalModel α)
    (X : Finset V) (x : Assignment (α := α) X) :
    doModel (liftModel hGH M) X x = liftModel (cutIn_mono hGH X) (doModel M X x) :=
  rfl

end lift

/-! ## Merging two latent DAGs -/

section merge

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- **`u` has no edge in `G`.** -/
def Isolated (G : DAG V) (u : V) : Prop := ∀ w, ¬ G.edge u w ∧ ¬ G.edge w u

instance (G : DAG V) (u : V) : Decidable (Isolated G u) :=
  inferInstanceAs (Decidable (∀ w, ¬ G.edge u w ∧ ¬ G.edge w u))

/-- A path through latents goes on along an edge out of a latent. -/
theorem latReach_step {G : DAG V} {U : Finset V} {a c d : V} (h : c ∈ latReach G U a) (hc : c ∈ U)
    (hcd : G.edge c d) : d ∈ latReach G U a := by
  obtain ⟨b, hab, hbc⟩ := mem_latReach.mp h
  exact mem_latReach.mpr ⟨b, hab, hbc.tail ⟨hc, hcd⟩⟩

/-- A vertex with no edge out reaches nothing. -/
theorem latReach_eq_empty {G : DAG V} {U : Finset V} {u : V} (h : ∀ w, ¬ G.edge u w) :
    latReach G U u = ∅ := by
  ext c
  simp only [Finset.notMem_empty, iff_false]
  intro hc
  obtain ⟨b, hub, _⟩ := mem_latReach.mp hc
  exact h b hub

/-- The bound `K` of the merged rank: above every rank of `G₂`, plus one. -/
def mergeK (G₂ : DAG V) : ℕ := (Finset.univ.sup G₂.rank) + 2

/-- The observed vertices that reach `v` through latents in `G₂`, ranked by `G₁`: the
largest `G₁.rank o + 1` over them, or `0`. -/
def mergeM (G₁ G₂ : DAG V) (U : Finset V) (v : V) : ℕ :=
  (Finset.univ.filter (fun o => o ∉ U ∧ v ∈ latReach G₂ U o)).sup (fun o => G₁.rank o + 1)

/-- `v` is a latent with an edge of `G₂`. -/
def UsedBy₂ (G₂ : DAG V) (U : Finset V) (v : V) : Prop :=
  v ∈ U ∧ ∃ w, G₂.edge v w ∨ G₂.edge w v

instance (G₂ : DAG V) (U : Finset V) (v : V) : Decidable (UsedBy₂ G₂ U v) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- **The rank of the merged graph**: a latent of `G₂` sits above the observed vertices
that reach it in `G₂`; every other vertex keeps its rank in `G₁`, spread out by `K`. -/
def mergeRank (G₁ G₂ : DAG V) (U : Finset V) (v : V) : ℕ :=
  if UsedBy₂ G₂ U v then mergeK G₂ * mergeM G₁ G₂ U v + 1 + G₂.rank v
  else mergeK G₂ * (G₁.rank v + 1)

variable {G₁ G₂ : DAG V} {U : Finset V}

/-- The bound of the merged rank exceeds every rank of `G₂` by more than one. -/
theorem rank_lt_mergeK (v : V) : G₂.rank v + 1 < mergeK G₂ := by
  have := Finset.le_sup (f := G₂.rank) (Finset.mem_univ v)
  unfold mergeK
  omega

/-- The merged rank increases along every edge of either graph. -/
theorem mergeRank_mono (hsep : ∀ u ∈ U, Isolated G₁ u ∨ Isolated G₂ u)
    (hdir : ∀ a c, a ∉ U → c ∉ U → c ∈ latReach G₂ U a → c ∈ latReach G₁ U a)
    (a b : V) (h : G₁.edge a b ∨ G₂.edge a b) :
    mergeRank G₁ G₂ U a < mergeRank G₁ G₂ U b := by
  have hK := rank_lt_mergeK (G₂ := G₂)
  -- a vertex with an edge of `G₁` is not a latent of `G₂`
  have not₂ : ∀ v w, G₁.edge v w ∨ G₁.edge w v → ¬ UsedBy₂ G₂ U v := by
    rintro v w hvw ⟨hv, w', hw'⟩
    rcases hsep v hv with h1 | h2
    · rcases hvw with e | e
      · exact (h1 w).1 e
      · exact (h1 w).2 e
    · rcases hw' with e | e
      · exact (h2 w').1 e
      · exact (h2 w').2 e
  unfold mergeRank
  rcases h with e | e
  · rw [if_neg (not₂ a b (Or.inl e)), if_neg (not₂ b a (Or.inr e))]
    have := G₁.rank_strict_mono a b e
    exact Nat.mul_lt_mul_of_pos_left (by omega) (by have := hK a; omega)
  · by_cases ha : a ∈ U <;> by_cases hb : b ∈ U
    · -- latent to latent, both in `G₂`
      rw [if_pos ⟨ha, b, Or.inl e⟩, if_pos ⟨hb, a, Or.inr e⟩]
      have hm : mergeM G₁ G₂ U a ≤ mergeM G₁ G₂ U b := by
        refine Finset.sup_mono fun o ho => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ho ⊢
        exact ⟨ho.1, latReach_step ho.2 ha e⟩
      have := Nat.mul_le_mul_left (mergeK G₂) hm
      have := G₂.rank_strict_mono a b e
      omega
    · -- latent to observed: every observed vertex that reaches `a` is below `b`
      rw [if_pos ⟨ha, b, Or.inl e⟩, if_neg fun h => hb h.1]
      have hm : mergeM G₁ G₂ U a + 1 ≤ G₁.rank b + 1 := by
        refine Nat.succ_le_succ (Finset.sup_le fun o ho => ?_)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ho
        exact rank_lt_of_mem_latReach (hdir o b ho.1 hb (latReach_step ho.2 ha e))
      have := Nat.mul_le_mul_left (mergeK G₂) hm
      rw [Nat.mul_succ] at this
      have := hK a
      omega
    · -- observed to latent: `a` reaches `b`
      rw [if_neg fun h => ha h.1, if_pos ⟨hb, a, Or.inr e⟩]
      have hm : G₁.rank a + 1 ≤ mergeM G₁ G₂ U b := by
        refine Finset.le_sup (f := fun o => G₁.rank o + 1) ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨ha, mem_latReach.mpr ⟨b, e, .refl⟩⟩
      have := Nat.mul_le_mul_left (mergeK G₂) hm
      omega
    · -- observed to observed: an edge of the projection of `G₂`, so of `G₁`
      rw [if_neg fun h => ha h.1, if_neg fun h => hb h.1]
      have := rank_lt_of_mem_latReach (hdir a b ha hb (mem_latReach.mpr ⟨b, e, .refl⟩))
      exact Nat.mul_lt_mul_of_pos_left (by omega) (by have := hK a; omega)

/-- **The merged graph**: the edges of `G₁` and of `G₂`. -/
def mergeDAG (G₁ G₂ : DAG V) (U : Finset V) (hsep : ∀ u ∈ U, Isolated G₁ u ∨ Isolated G₂ u)
    (hdir : ∀ a c, a ∉ U → c ∉ U → c ∈ latReach G₂ U a → c ∈ latReach G₁ U a) : DAG V where
  edge a b := G₁.edge a b ∨ G₂.edge a b
  decEdge := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))
  rank := mergeRank G₁ G₂ U
  rank_strict_mono := mergeRank_mono hsep hdir

/-- A path through latents in a graph whose edges are those of `Ga` or `Gb`, starting with
an edge of `Ga`, is a path of `Ga`: a latent with an edge of `Ga` has none in `Gb`. -/
theorem rtg_of_merge {Ga Gb : DAG V} {E : V → V → Prop}
    (hE : ∀ a b, E a b → Ga.edge a b ∨ Gb.edge a b)
    (hsep : ∀ u ∈ U, Isolated Ga u ∨ Isolated Gb u) {p b c : V} (hpb : Ga.edge p b)
    (h : Relation.ReflTransGen (fun x y => x ∈ U ∧ E x y) b c) :
    Relation.ReflTransGen (latEdge Ga U) b c := by
  suffices key : Relation.ReflTransGen (latEdge Ga U) b c ∧ ∃ q, Ga.edge q c from key.1
  induction h with
  | refl => exact ⟨.refl, p, hpb⟩
  | @tail x y _ hxy ih =>
    obtain ⟨hrt, q, hqx⟩ := ih
    obtain ⟨hx, e⟩ := hxy
    have he : Ga.edge x y := by
      rcases hE x y e with e | e
      · exact e
      · rcases hsep x hx with h1 | h2
        · exact absurd hqx (h1 q).2
        · exact absurd e (h2 y).1
    exact ⟨hrt.tail ⟨hx, he⟩, x, he⟩

/-- **A path through latents of the merged graph is one of `G₁` or of `G₂`.** -/
theorem latReach_merge (hsep : ∀ u ∈ U, Isolated G₁ u ∨ Isolated G₂ u)
    (hdir : ∀ a c, a ∉ U → c ∉ U → c ∈ latReach G₂ U a → c ∈ latReach G₁ U a) (s : V) :
    latReach (mergeDAG G₁ G₂ U hsep hdir) U s = latReach G₁ U s ∪ latReach G₂ U s := by
  ext c
  rw [Finset.mem_union, mem_latReach, mem_latReach, mem_latReach]
  constructor
  · rintro ⟨b, e | e, hbc⟩
    · exact Or.inl ⟨b, e, rtg_of_merge (Ga := G₁) (Gb := G₂) (fun _ _ h => h) hsep e hbc⟩
    · exact Or.inr ⟨b, e, rtg_of_merge (Ga := G₂) (Gb := G₁) (fun _ _ h => h.symm)
        (fun u hu => (hsep u hu).symm) e hbc⟩
  · rintro (⟨b, e, hbc⟩ | ⟨b, e, hbc⟩)
    · exact ⟨b, Or.inl e, rtg_map id (fun _ _ h => ⟨h.1, Or.inl h.2⟩) hbc⟩
    · exact ⟨b, Or.inr e, rtg_map id (fun _ _ h => ⟨h.1, Or.inr h.2⟩) hbc⟩

/-- **The merged graph has the edges of the projection of `G₁`.** -/
theorem proj_merge_dir (hsep : ∀ u ∈ U, Isolated G₁ u ∨ Isolated G₂ u)
    (hdir : ∀ a c, a ∉ U → c ∉ U → c ∈ latReach G₂ U a → c ∈ latReach G₁ U a)
    (a b : {v // v ∉ U}) :
    (proj (mergeDAG G₁ G₂ U hsep hdir) U).dir a b ↔ (proj G₁ U).dir a b := by
  show b.1 ∈ latReach _ U a.1 ↔ b.1 ∈ latReach G₁ U a.1
  rw [latReach_merge, Finset.mem_union]
  exact ⟨fun h => h.elim id (hdir a.1 b.1 a.2 b.2), Or.inl⟩

/-- **The merged graph has the arcs of the projection of `G₁`**, when the projection of
`G₂` has the same arcs. -/
theorem proj_merge_bi (hsep : ∀ u ∈ U, Isolated G₁ u ∨ Isolated G₂ u)
    (hdir : ∀ a c, a ∉ U → c ∉ U → c ∈ latReach G₂ U a → c ∈ latReach G₁ U a)
    (hbi : ∀ a b, (proj G₂ U).bi a b → (proj G₁ U).bi a b) (a b : {v // v ∉ U}) :
    (proj (mergeDAG G₁ G₂ U hsep hdir) U).bi a b ↔ (proj G₁ U).bi a b := by
  show (a ≠ b ∧ ∃ u ∈ U, a.1 ∈ latReach _ U u ∧ b.1 ∈ latReach _ U u) ↔
    (a ≠ b ∧ ∃ u ∈ U, a.1 ∈ latReach G₁ U u ∧ b.1 ∈ latReach G₁ U u)
  simp only [latReach_merge, Finset.mem_union]
  constructor
  · rintro ⟨hne, u, hu, ha, hb⟩
    rcases hsep u hu with h1 | h2
    · -- `u` is a latent of `G₂`
      rw [latReach_eq_empty fun w => (h1 w).1] at ha hb
      simp only [Finset.notMem_empty, false_or] at ha hb
      exact hbi a b ⟨hne, u, hu, ha, hb⟩
    · rw [latReach_eq_empty (G := G₂) fun w => (h2 w).1] at ha hb
      simp only [Finset.notMem_empty, or_false] at ha hb
      exact ⟨hne, u, hu, ha, hb⟩
  · rintro ⟨hne, u, hu, ha, hb⟩
    exact ⟨hne, u, hu, Or.inl ha, Or.inl hb⟩

end merge

/-! ## The main theorem -/

section main

variable {V : Type*} [DecidableEq V] [Fintype V] {α : V → Type*}

/-- **The ID check depends only on the latent projection**: on two latent DAGs with the
same latents whose projections have the same edges and arcs, it gives the same answer for
observed, disjoint `X` and `Y`. Both are the fixing check of the projection, which does not
read the rank. No condition on the latents is needed. -/
theorem idCheck_eq_of_proj {G₁ G₂ : DAG V} {U X Y : Finset V}
    (hdir : ∀ a b, (proj G₁ U).dir a b ↔ (proj G₂ U).dir a b)
    (hbi : ∀ a b, (proj G₁ U).bi a b ↔ (proj G₂ U).bi a b)
    (hXO : X ⊆ Uᶜ) (hY : Y ⊆ Uᶜ) (hXY : Disjoint X Y) :
    idCheck G₁ U X Y = idCheck G₂ U X Y := by
  have hX : (X.subtype (· ∉ U)).map (Function.Embedding.subtype _) = X :=
    Finset.subtype_map_of_mem fun x hx => Finset.mem_compl.mp (hXO hx)
  have hYm : (Y.subtype (· ∉ U)).map (Function.Embedding.subtype _) = Y :=
    Finset.subtype_map_of_mem fun x hx => Finset.mem_compl.mp (hY hx)
  have hd : Disjoint (X.subtype (· ∉ U)) (Y.subtype (· ∉ U)) :=
    Finset.disjoint_left.mpr fun a ha hb =>
      Finset.disjoint_left.mp hXY (Finset.mem_subtype.mp ha) (Finset.mem_subtype.mp hb)
  have e₁ := Nested.idCheck_eq_idCheckF_general (G := G₁) hd
  have e₂ := Nested.idCheck_eq_idCheckF_general (G := G₂) hd
  rw [hX, hYm] at e₁ e₂
  rw [e₁, e₂, idCheckF_congr hdir hbi]

/-- **Identification depends only on the latent projection.** Let `G₁` and `G₂` be latent
DAGs on `V` with the same latents `U`, each latent used by at most one of them, whose latent
projections have the same edges and arcs. If the ID check says yes on `G₁`, then any model
`M₁` on `G₁` and any model `M₂` on `G₂` with the same positive observed law give the same
`P(Y = y | do(X = x))`, for every `x` and `y`. -/
theorem effect_eq_of_proj {G₁ G₂ : DAG V} {U X Y : Finset V}
    (hsep : ∀ u ∈ U, Isolated G₁ u ∨ Isolated G₂ u)
    (hdir : ∀ a b, (proj G₁ U).dir a b ↔ (proj G₂ U).dir a b)
    (hbi : ∀ a b, (proj G₁ U).bi a b ↔ (proj G₂ U).bi a b)
    (hXO : X ⊆ Uᶜ) (hY : Y ⊆ Uᶜ) (hXY : Disjoint X Y) (h : idCheck G₁ U X Y = true)
    (M₁ : G₁.CausalModel α) (M₂ : G₂.CausalModel α)
    (hM : M₁.marginal Uᶜ = M₂.marginal Uᶜ) (hpos : ∀ a, M₁.marginal Uᶜ a ≠ 0)
    (t : Assignment (α := α) (Y ∪ X)) :
    (doModel M₁ X (t.restrict Finset.subset_union_right)).marginal Y
        (t.restrict Finset.subset_union_left) =
      (doModel M₂ X (t.restrict Finset.subset_union_right)).marginal Y
        (t.restrict Finset.subset_union_left) := by
  have hdir' : ∀ a c, a ∉ U → c ∉ U → c ∈ latReach G₂ U a → c ∈ latReach G₁ U a :=
    fun a c ha hc h => (hdir ⟨a, ha⟩ ⟨c, hc⟩).mpr h
  set H := mergeDAG G₁ G₂ U hsep hdir'
  -- the ID check of the merged graph is that of `G₁`
  have hH : idCheck H U X Y = true := by
    rw [idCheck_eq_of_proj (proj_merge_dir hsep hdir')
      (proj_merge_bi hsep hdir' fun a b => (hbi a b).mpr) hXO hY hXY]
    exact h
  -- the two models, lifted to the merged graph
  have hne : ∀ v, Nonempty (α v) := fun v =>
    let ⟨u, _⟩ := M₁.fullJoint.support_nonempty
    ⟨u ⟨v, Finset.mem_univ v⟩⟩
  have h₁ : ∀ a b, G₁.edge a b → H.edge a b := fun _ _ e => Or.inl e
  have h₂ : ∀ a b, G₂.edge a b → H.edge a b := fun _ _ e => Or.inr e
  have hid : Identifiable H α Uᶜ X Y := idCheck_sound H U X Y hXO hY hH
  have key := hid (liftModel h₁ M₁) (liftModel h₂ M₂)
    (by rw [marginal_liftModel, marginal_liftModel, hM])
    (by rw [marginal_liftModel]; exact hpos) t
  rw [doModel_liftModel, doModel_liftModel, marginal_liftModel, marginal_liftModel] at key
  exact key

end main

end PearlDoCalculus.ADMG
