/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.ADMG.Diagram

/-!
# Two latent DAGs with separate latent types

`ADMG.effect_eq_of_proj` (`ADMG/Diagram`) compares two latent DAGs on one vertex type, each
latent used by at most one of them. This file removes that restriction: two latent DAGs
`G₁` on `O ⊕ L₁` and `G₂` on `O ⊕ L₂` have the same observed variables `O` and their own
latents `L₁` and `L₂`, of any types. If their latent projections have the same edges and
arcs on `O` and the ID check says yes on `G₁`, any model on `G₁` and any model on `G₂` with
the same positive law of `O` give the same `P(Y | do(X))` (`effect_eq_of_proj_sum`). The
disjoint-union step that `ADMG/Diagram` describes is proved here.

**The union.** Both graphs are carried to `O ⊕ (L₁ ⊕ L₂)` along the injective maps
`Sum.map id Sum.inl` and `Sum.map id Sum.inr` (`liftDAG`). The latents of one graph are
isolated in the lift of the other (`isolated_liftDAG`), paths through latents are carried
along the map (`latReach_liftDAG`), and so the lifted graphs have the projections of `G₁`
and `G₂` (`mem_latReach_liftDAG`, `bi_liftDAG`). Then `effect_eq_of_proj` applies on the
union.

**The ID check.** The ID check of the lift of `G₁` is that of `G₁`: both are the fixing check
of their projection (`Nested.idCheck_eq_idCheckF_general`), the two projections are the same
graph on `O` up to the names of the vertices, and the fixing check does not depend on the
names (`idCheckF_map`, through `reachSet_map`, `fixable_map`, `validSeq_map`,
`reachable_map`).

**The models.** A model on `G₁` is carried to the union (`liftModelF`): at the image of a
vertex the kernel of the vertex, and at the latents of `G₂` a point mass. Its joint law is
that of the model pushed along the map (`fullJoint_eq_map_pushA`, `fullJoint_liftModelF`),
also under an intervention on observed vertices (`fullJoint_do_liftModelF`), so it has the
same observed and interventional marginals (`marginal_liftModelF`,
`marginal_do_liftModelF`). The value types of the union are `α` on `O` and `β₁`, `β₂` on
the latents; a vertex of `G₁` reads them through `eqv₁`, the identity in each case.

**The statement.** The latents of `O ⊕ L` are `latents O L`, the vertices of `L`; the
observed vertices are `Finset.univ.map inl` (`compl_latents`), in bijection with `O` and so
with the vertices of the projection (`obsEquiv`). Values `a` of a set `S ⊆ O` become
values `asg S a` of `S.map inl` in either graph, and this is a bijection (`exists_asg`).
So the hypotheses and the conclusion are stated with the library's `proj`, `idCheck`,
`marginal` and `doModel` on each graph, read on `O`.

**Main results.** `ADMG.idCheckF_map`, `ADMG.liftDAG`, `ADMG.latReach_liftDAG`,
`ADMG.liftModelF`, `ADMG.fullJoint_eq_map_pushA`, `ADMG.marginal_do_liftModelF`,
`ADMG.latents`, `ADMG.obsEquiv`, `ADMG.asg`, `ADMG.effect_eq_of_proj_sum`.
-/

@[expose] public section

open PearlDoCalculus PearlDoCalculus.DAG PearlDoCalculus.DAG.CausalModel DoCalculus
  Identification IdAlgo

namespace PearlDoCalculus.ADMG

/-! ## The fixing check under a relabelling of the vertices -/

section iso

variable {O O' : Type*} [DecidableEq O] [Fintype O] [DecidableEq O'] [Fintype O']

/-- **A search commutes with a relabelling** that carries the relation. -/
theorem reachSet_map (e : O ≃ O') {r : O → O → Prop} {r' : O' → O' → Prop} [DecidableRel r]
    [DecidableRel r'] (hr : ∀ a b, r' (e a) (e b) ↔ r a b) (S : Finset O) :
    Computable.reachSet r' (S.map e.toEmbedding) = (Computable.reachSet r S).map e.toEmbedding := by
  have hrtg : ∀ a b, Relation.ReflTransGen r' (e a) (e b) ↔ Relation.ReflTransGen r a b := by
    intro a b
    refine ⟨fun h => ?_, fun h => rtg_map e (fun _ _ h => (hr _ _).mpr h) h⟩
    have := rtg_map e.symm (q := r) (fun x y h => by
      rw [← hr, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact h) h
    simpa only [Equiv.symm_apply_apply] using this
  ext t
  obtain ⟨t, rfl⟩ := e.surjective t
  rw [Computable.mem_reachSet, Finset.mem_map_equiv, Equiv.symm_apply_apply,
    Computable.mem_reachSet]
  constructor
  · rintro ⟨s, hs, h⟩
    obtain ⟨s, rfl⟩ := e.surjective s
    rw [Finset.mem_map_equiv, Equiv.symm_apply_apply] at hs
    exact ⟨s, hs, (hrtg s t).mp h⟩
  · rintro ⟨s, hs, h⟩
    exact ⟨e s, Finset.mem_map_of_mem _ hs, (hrtg s t).mpr h⟩

variable {A : ADMG O} {A' : ADMG O'} (e : O ≃ O')
  (hd : ∀ a b, A'.dir (e a) (e b) ↔ A.dir a b) (hb : ∀ a b, A'.bi (e a) (e b) ↔ A.bi a b)

include hd hb

omit hb in
/-- Fixing commutes with the relabelling: the edges. -/
theorem fixG_map_dir (W : Finset O) (a b : O) :
    (A'.fixG (W.map e.toEmbedding)).dir (e a) (e b) ↔ (A.fixG W).dir a b := by
  show A'.dir (e a) (e b) ∧ e b ∉ W.map e.toEmbedding ↔ A.dir a b ∧ b ∉ W
  rw [hd, Finset.mem_map_equiv, Equiv.symm_apply_apply]

omit hd in
/-- Fixing commutes with the relabelling: the arcs. -/
theorem fixG_map_bi (W : Finset O) (a b : O) :
    (A'.fixG (W.map e.toEmbedding)).bi (e a) (e b) ↔ (A.fixG W).bi a b := by
  show A'.bi (e a) (e b) ∧ e a ∉ W.map e.toEmbedding ∧ e b ∉ W.map e.toEmbedding ↔
    A.bi a b ∧ a ∉ W ∧ b ∉ W
  rw [hb, Finset.mem_map_equiv, Finset.mem_map_equiv, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply]

/-- **Fixability commutes with the relabelling.** -/
theorem fixable_map (W : Finset O) (r : O) :
    A'.Fixable (W.map e.toEmbedding) (e r) ↔ A.Fixable W r := by
  have hdesc : (A'.fixG (W.map e.toEmbedding)).desc (e r) = ((A.fixG W).desc r).map e.toEmbedding := by
    unfold desc
    rw [← reachSet_map e (fixG_map_dir e hd W), Finset.map_singleton]
    rfl
  have hdis : (A'.fixG (W.map e.toEmbedding)).dis (e r) = ((A.fixG W).dis r).map e.toEmbedding := by
    unfold dis
    rw [← reachSet_map e (fixG_map_bi e hb W), Finset.map_singleton]
    rfl
  unfold Fixable
  rw [hdesc, hdis, Finset.mem_map_equiv, Equiv.symm_apply_apply, ← Finset.map_inter,
    show ({e r} : Finset O') = ({r} : Finset O).map e.toEmbedding by simp,
    (Finset.map_injective e.toEmbedding).eq_iff]

/-- Valid sequences commute with the relabelling. -/
theorem validSeq_map (l : List O) (W : Finset O) :
    A'.ValidSeq (W.map e.toEmbedding) (l.map e) ↔ A.ValidSeq W l := by
  induction l generalizing W with
  | nil => exact Iff.rfl
  | cons r l ih =>
    show A'.Fixable _ (e r) ∧ A'.ValidSeq (insert (e r) (W.map e.toEmbedding)) (l.map e) ↔
      A.Fixable W r ∧ A.ValidSeq (insert r W) l
    have : insert (e r) (W.map e.toEmbedding) = (insert r W).map e.toEmbedding := by
      rw [Finset.map_insert]
      rfl
    rw [this, ih, fixable_map e hd hb]

/-- **Reachable sets commute with the relabelling.** -/
theorem reachable_map (R : Finset O) :
    A'.Reachable (R.map e.toEmbedding) ↔ A.Reachable R := by
  have hc : (R.map e.toEmbedding)ᶜ = Rᶜ.map e.toEmbedding := by
    ext t
    obtain ⟨t, rfl⟩ := e.surjective t
    simp only [Finset.mem_compl, Finset.mem_map_equiv, Equiv.symm_apply_apply]
  unfold Reachable
  rw [hc]
  constructor
  · rintro ⟨l, hl, hlt⟩
    have hl' : l = (l.map e.symm).map e := by
      rw [List.map_map, Equiv.self_comp_symm, List.map_id]
    rw [hl', ← Finset.map_empty e.toEmbedding, validSeq_map e hd hb] at hl
    refine ⟨l.map e.symm, hl, ?_⟩
    ext t
    simp only [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨s, hs, rfl⟩
      have : s ∈ l.toFinset := List.mem_toFinset.mpr hs
      rw [hlt, Finset.mem_map_equiv] at this
      exact this
    · intro ht
      refine ⟨e t, ?_, e.symm_apply_apply t⟩
      rw [← List.mem_toFinset, hlt, Finset.mem_map_equiv, e.symm_apply_apply]
      exact ht
  · rintro ⟨l, hl, hlt⟩
    refine ⟨l.map e, ?_, ?_⟩
    · rw [← Finset.map_empty e.toEmbedding, validSeq_map e hd hb]
      exact hl
    · rw [← hlt]
      ext t
      simp only [List.mem_toFinset, List.mem_map, Finset.mem_map_equiv]
      constructor
      · rintro ⟨s, hs, rfl⟩
        simpa using hs
      · intro h
        exact ⟨e.symm t, h, Equiv.apply_symm_apply e t⟩

/-- **The fixing check commutes with the relabelling.** -/
theorem idCheckF_map (X Y : Finset O) :
    A'.idCheckF (X.map e.toEmbedding) (Y.map e.toEmbedding) = A.idCheckF X Y := by
  have hup : ∀ a b, A'.upOut (X.map e.toEmbedding) (e a) (e b) ↔ A.upOut X a b := by
    intro a b
    show A'.dir (e b) (e a) ∧ e b ∉ X.map e.toEmbedding ↔ A.dir b a ∧ b ∉ X
    rw [hd, Finset.mem_map_equiv, Equiv.symm_apply_apply]
  have hys : A'.ystar (X.map e.toEmbedding) (Y.map e.toEmbedding) =
      (A.ystar X Y).map e.toEmbedding :=
    reachSet_map e hup Y
  have hdist : ∀ S : Finset O,
      A'.districtsIn (S.map e.toEmbedding) = (A.districtsIn S).image (·.map e.toEmbedding) := by
    intro S
    have hc : (S.map e.toEmbedding)ᶜ = Sᶜ.map e.toEmbedding := by
      ext t
      obtain ⟨t, rfl⟩ := e.surjective t
      simp only [Finset.mem_compl, Finset.mem_map_equiv, Equiv.symm_apply_apply]
    unfold districtsIn
    rw [hc, Finset.map_eq_image e.toEmbedding S, Finset.image_image, Finset.image_image]
    refine Finset.image_congr fun v _ => ?_
    show (A'.fixG (Sᶜ.map e.toEmbedding)).dis (e v) = ((A.fixG Sᶜ).dis v).map e.toEmbedding
    unfold dis
    rw [← reachSet_map e (fixG_map_bi e hb Sᶜ), Finset.map_singleton]
    rfl
  apply Bool.eq_iff_iff.mpr
  rw [idCheckF_iff_reachable, idCheckF_iff_reachable, hys, hdist]
  constructor
  · intro h D hD
    exact (reachable_map e hd hb D).mp
      (h _ (Finset.mem_image_of_mem (fun x => x.map e.toEmbedding) hD))
  · intro h D hD
    obtain ⟨D, hD', rfl⟩ := Finset.mem_image.mp hD
    exact (reachable_map e hd hb D).mpr (h D hD')

end iso

/-! ## A latent DAG along an injective map of the vertices -/

section liftGraph

variable {V W : Type*} [DecidableEq V] [Fintype V] [DecidableEq W] [Fintype W]
  {F : V → W} (hF : Function.Injective F)

/-- **`G` carried to `W` along the injective `F`**: the edges `F a → F b` for the edges
`a → b` of `G`; the vertices outside the image of `F` have no edges. -/
def liftDAG (G : DAG V) : DAG W where
  edge a b := ∃ a' b', F a' = a ∧ F b' = b ∧ G.edge a' b'
  decEdge := fun _ _ => inferInstanceAs (Decidable (∃ a', ∃ b', _))
  rank w := (Finset.univ.filter (fun v => F v = w)).sup G.rank
  rank_strict_mono := by
    rintro _ _ ⟨a, b, rfl, rfl, e⟩
    have hf : ∀ v, Finset.univ.filter (fun x => F x = F v) = {v} := fun v => by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => hF h, fun h => h ▸ rfl⟩
    rw [hf, hf, Finset.sup_singleton, Finset.sup_singleton]
    exact G.rank_strict_mono a b e

variable {G : DAG V}

/-- The edges of the lifted graph between images are those of `G`. -/
theorem edge_liftDAG (a b : V) : (liftDAG hF G).edge (F a) (F b) ↔ G.edge a b :=
  ⟨fun ⟨_, _, ha, hb, e⟩ => hF ha ▸ hF hb ▸ e, fun e => ⟨a, b, rfl, rfl, e⟩⟩

/-- **A vertex outside the image is isolated** in the lifted graph. -/
theorem isolated_liftDAG {w : W} (hw : ∀ v, F v ≠ w) : Isolated (liftDAG hF G) w :=
  fun _ => ⟨fun ⟨a, _, ha, _, _⟩ => hw a ha, fun ⟨_, b, _, hb, _⟩ => hw b hb⟩

variable {U : Finset V} {U' : Finset W} (hU : ∀ v, F v ∈ U' ↔ v ∈ U)

include hU in
/-- **Paths through latents are carried along `F`**, when `F` carries the latents to the
latents. -/
theorem latReach_liftDAG (v : V) :
    latReach (liftDAG hF G) U' (F v) = (latReach G U v).map ⟨F, hF⟩ := by
  ext c
  rw [Finset.mem_map, mem_latReach]
  constructor
  · rintro ⟨b, ⟨v', b₀, hv', rfl, e⟩, hbc⟩
    obtain rfl := hF hv'
    -- every vertex on the path is an image
    suffices key : ∃ c₀, F c₀ = c ∧ Relation.ReflTransGen (latEdge G U) b₀ c₀ by
      obtain ⟨c₀, rfl, h⟩ := key
      exact ⟨c₀, mem_latReach.mpr ⟨b₀, e, h⟩, rfl⟩
    induction hbc with
    | refl => exact ⟨b₀, rfl, .refl⟩
    | @tail x y _ hxy ih =>
      obtain ⟨x₀, rfl, h⟩ := ih
      obtain ⟨hx, x₁, y₀, hx₁, rfl, e'⟩ := hxy
      have hx₀ : x₀ = x₁ := (hF hx₁).symm
      subst hx₀
      exact ⟨y₀, rfl, h.tail ⟨(hU x₀).mp hx, e'⟩⟩
  · rintro ⟨c₀, hc, rfl⟩
    obtain ⟨b, e, h⟩ := mem_latReach.mp hc
    exact ⟨F b, (edge_liftDAG hF v b).mpr e,
      rtg_map F (fun x y h => ⟨(hU x).mpr h.1, (edge_liftDAG hF x y).mpr h.2⟩) h⟩

include hU in
/-- The edges of the projection are carried along `F`. -/
theorem mem_latReach_liftDAG (a b : V) :
    F b ∈ latReach (liftDAG hF G) U' (F a) ↔ b ∈ latReach G U a := by
  rw [latReach_liftDAG hF hU, Finset.mem_map]
  exact ⟨fun ⟨b₀, hb, e⟩ => hF e ▸ hb, fun h => ⟨b, h, rfl⟩⟩

include hU in
/-- The arcs of the projection are carried along `F`, when every latent of `W` outside the
image of `F` is no image. -/
theorem bi_liftDAG (hlat : ∀ u ∈ U', ∀ v, F v = u → v ∈ U) (a b : V) :
    (∃ u ∈ U', F a ∈ latReach (liftDAG hF G) U' u ∧ F b ∈ latReach (liftDAG hF G) U' u) ↔
      ∃ u ∈ U, a ∈ latReach G U u ∧ b ∈ latReach G U u := by
  constructor
  · rintro ⟨u, hu, ha, hb⟩
    by_cases hr : ∃ v, F v = u
    · obtain ⟨u₀, rfl⟩ := hr
      exact ⟨u₀, hlat _ hu u₀ rfl, (mem_latReach_liftDAG hF hU u₀ a).mp ha,
        (mem_latReach_liftDAG hF hU u₀ b).mp hb⟩
    · push Not at hr
      rw [latReach_eq_empty fun w => ((isolated_liftDAG hF hr) w).1] at ha
      exact absurd ha (Finset.notMem_empty _)
  · rintro ⟨u, hu, ha, hb⟩
    exact ⟨F u, (hU u).mpr hu, (mem_latReach_liftDAG hF hU u a).mpr ha,
      (mem_latReach_liftDAG hF hU u b).mpr hb⟩

end liftGraph

/-! ## A model along an injective map of the vertices -/

section liftModel

variable {V W : Type*} [DecidableEq V] [Fintype V] [DecidableEq W] [Fintype W]
  {F : V → W} (hF : Function.Injective F) {δ : V → Type*} {γ : W → Type*}
  (e : ∀ v, γ (F v) ≃ δ v) (d : ∀ w, γ w)

/-- **A full assignment of `δ` pushed to `W`**: at `F v` the value at `v`, elsewhere the
default `d`. -/
def pushAt (u : Assignment (α := δ) (Finset.univ : Finset V)) (v : V) (w : W) (h : F v = w) :
    γ w := by
  subst h
  exact (e v).symm (u ⟨v, Finset.mem_univ v⟩)

/-- The pushed assignment. -/
noncomputable def pushA (u : Assignment (α := δ) (Finset.univ : Finset V)) :
    Assignment (α := γ) (Finset.univ : Finset W) := fun w =>
  if h : ∃ v, F v = w.1 then pushAt e u h.choose w.1 h.choose_spec else d w.1

/-- A full assignment of `γ` read back on `V`. -/
def pullA (u : Assignment (α := γ) (Finset.univ : Finset W)) :
    Assignment (α := δ) (Finset.univ : Finset V) := fun v => e v.1 (u ⟨F v.1, Finset.mem_univ _⟩)

omit [DecidableEq V] in
include hF in
theorem pushA_apply (u : Assignment (α := δ) (Finset.univ : Finset V)) (v : V) :
    pushA e d u ⟨F v, Finset.mem_univ _⟩ = (e v).symm (u ⟨v, Finset.mem_univ v⟩) := by
  have h : ∃ x, F x = F v := ⟨v, rfl⟩
  unfold pushA
  rw [dif_pos h]
  have key : ∀ x (hx : F x = F v), pushAt e u x (F v) hx = (e v).symm (u ⟨v, Finset.mem_univ v⟩) := by
    intro x hx
    obtain rfl := hF hx
    rfl
  exact key _ _

omit [DecidableEq V] in
theorem pushA_apply_of_notMem (u : Assignment (α := δ) (Finset.univ : Finset V)) {w : W}
    (hw : ∀ v, F v ≠ w) : pushA e d u ⟨w, Finset.mem_univ w⟩ = d w := by
  unfold pushA
  rw [dif_neg fun ⟨v, hv⟩ => hw v hv]

omit [DecidableEq V] in
include hF in
theorem pullA_pushA (u : Assignment (α := δ) (Finset.univ : Finset V)) :
    pullA e (pushA e d u) = u := by
  funext v
  show e v.1 (pushA e d u ⟨F v.1, _⟩) = u v
  rw [pushA_apply hF, Equiv.apply_symm_apply]

omit [DecidableEq V] in
include hF in
theorem pushA_pullA (u : Assignment (α := γ) (Finset.univ : Finset W))
    (hu : ∀ w, (∀ v, F v ≠ w) → u ⟨w, Finset.mem_univ w⟩ = d w) :
    pushA e d (pullA e u) = u := by
  funext w
  obtain ⟨w, hw⟩ := w
  by_cases h : ∃ v, F v = w
  · obtain ⟨v, rfl⟩ := h
    rw [pushA_apply hF]
    exact Equiv.symm_apply_apply _ _
  · push Not at h
    rw [pushA_apply_of_notMem e d _ h, hu w h]

variable {G : DAG V} {G' : DAG W}

include hF in
/-- **A model on `G'` that copies a model on `G` along `F`**: at `F v` the kernel of `v`,
read through `e`, and a point mass at `d` outside the image. Then its joint law is that of
the model, pushed along `F`. -/
theorem fullJoint_eq_map_pushA (N : G.CausalModel δ) (N' : G'.CausalModel γ)
    (hpar : ∀ q v, G.edge q v → G'.edge (F q) (F v))
    (hK : ∀ v p, N'.kernel (F v) p = (N.kernel v (fun q => e q.1
      (p ⟨F q.1, mem_parents.mpr (hpar _ _ (mem_parents.mp q.2))⟩))).map (e v).symm)
    (hiso : ∀ w, (∀ v, F v ≠ w) → ∀ p, N'.kernel w p = PMF.pure (d w)) :
    N'.fullJoint = N.fullJoint.map (pushA e d) := by
  classical
  ext u'
  rw [fullJoint_apply_prod, PMF.map_apply]
  have hfac : ∀ w, (∀ v, F v ≠ w) →
      kfac N' Finset.univ u' w = if u' ⟨w, Finset.mem_univ w⟩ = d w then 1 else 0 := by
    intro w hw
    rw [kfac_univ, hiso w hw, PMF.pure_apply]
  by_cases hc : ∀ w, (∀ v, F v ≠ w) → u' ⟨w, Finset.mem_univ w⟩ = d w
  · rw [tsum_eq_single (pullA e u') (fun u hu => by
      rw [if_neg]
      rintro rfl
      exact hu (pullA_pushA hF e d u).symm), if_pos (pushA_pullA hF e d u' hc).symm,
      fullJoint_apply_prod]
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun w => ∃ v, F v = w)]
    have h1 : ∏ w ∈ Finset.univ.filter (fun w => ¬ ∃ v, F v = w), kfac N' Finset.univ u' w = 1 := by
      refine Finset.prod_eq_one fun w hw => ?_
      have hw : ∀ v, F v ≠ w := by
        simpa using (Finset.mem_filter.mp hw).2
      rw [hfac w hw, if_pos (hc w hw)]
    have hfilt : Finset.univ.filter (fun w => ∃ v, F v = w) = Finset.univ.image F := by
      ext w
      simp
    rw [h1, mul_one, hfilt, Finset.prod_image fun a _ b _ h => hF h]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [kfac_univ, kfac_univ, hK, PMF.map_apply, tsum_eq_single (e v (u' ⟨F v, _⟩))
      (fun x hx => by
        rw [if_neg]
        rintro h
        exact hx (by rw [h, Equiv.apply_symm_apply])), if_pos (Equiv.symm_apply_apply _ _).symm]
    rfl
  · push Not at hc
    obtain ⟨w, hw, hne⟩ := hc
    rw [Finset.prod_eq_zero (Finset.mem_univ w) (by rw [hfac w hw, if_neg hne])]
    symm
    refine ENNReal.tsum_eq_zero.mpr fun u => if_neg ?_
    rintro rfl
    exact hne (pushA_apply_of_notMem e d u hw)

/-- The kernel of the lifted model at `F v`, for any proof that `F v = w`. -/
noncomputable def kerAt {G : DAG V} (M : G.CausalModel δ) (v : V) (w : W) (h : F v = w)
    (p : ∀ q : {q // q ∈ (liftDAG hF G).parents w}, γ q.1) : PMF (γ w) := by
  subst h
  exact (M.kernel v (fun q => e q.1
    (p ⟨F q.1, mem_parents.mpr ((edge_liftDAG hF _ _).mpr (mem_parents.mp q.2))⟩))).map (e v).symm

/-- **A model on `G` carried to `W` along `F`**: at `F v` the kernel of `v`, read through
`e`; outside the image a point mass at the default `d`. -/
noncomputable def liftModelF {G : DAG V} (fin : ∀ w, Fintype (γ w))
    (deq : ∀ w, DecidableEq (γ w)) (M : G.CausalModel δ) : (liftDAG hF G).CausalModel γ where
  fin := fin
  deq := deq
  kernel w p := if h : ∃ v, F v = w then kerAt hF e M h.choose w h.choose_spec p
    else PMF.pure (d w)

variable {G : DAG V} (fin : ∀ w, Fintype (γ w)) (deq : ∀ w, DecidableEq (γ w))

theorem liftModelF_kernel (M : G.CausalModel δ) (v : V) (p) :
    (liftModelF hF e d fin deq M).kernel (F v) p = (M.kernel v (fun q => e q.1
      (p ⟨F q.1, mem_parents.mpr ((edge_liftDAG hF _ _).mpr (mem_parents.mp q.2))⟩))).map
        (e v).symm := by
  show (if h : ∃ x, F x = F v then kerAt hF e M h.choose (F v) h.choose_spec p
    else PMF.pure (d (F v))) = _
  rw [dif_pos ⟨v, rfl⟩]
  have key : ∀ x (hx : F x = F v), kerAt hF e M x (F v) hx p = kerAt hF e M v (F v) rfl p := by
    intro x hx
    obtain rfl := hF hx
    rfl
  exact key _ _

theorem liftModelF_kernel_of_notMem (M : G.CausalModel δ) {w : W} (hw : ∀ v, F v ≠ w) (p) :
    (liftModelF hF e d fin deq M).kernel w p = PMF.pure (d w) := by
  show (if h : ∃ x, F x = w then _ else _) = _
  rw [dif_neg fun ⟨v, hv⟩ => hw v hv]

/-- **The lifted model has the joint law of the model, pushed along `F`.** -/
theorem fullJoint_liftModelF (M : G.CausalModel δ) :
    (liftModelF hF e d fin deq M).fullJoint = M.fullJoint.map (pushA e d) :=
  fullJoint_eq_map_pushA hF e d M _ (fun q v h => (edge_liftDAG hF q v).mpr h)
    (liftModelF_kernel hF e d fin deq M)
    (fun _ hw p => liftModelF_kernel_of_notMem hF e d fin deq M hw p)

/-- **An intervention on an image set commutes with the lift**: the joint law under
`do(X' = x')` of the lifted model is that under `do(X = x)` of the model, pushed along `F`,
when `X'` is the image of `X` and `x'` the value of `x`. -/
theorem fullJoint_do_liftModelF (M : G.CausalModel δ) {X : Finset V} {X' : Finset W}
    (hX : ∀ w, w ∈ X' ↔ ∃ v ∈ X, F v = w) (x : Assignment (α := δ) X)
    (x' : Assignment (α := γ) X')
    (hx : ∀ v (hv : v ∈ X), x' ⟨F v, (hX _).mpr ⟨v, hv, rfl⟩⟩ = (e v).symm (x ⟨v, hv⟩)) :
    (doModel (liftModelF hF e d fin deq M) X' x').fullJoint =
      (doModel M X x).fullJoint.map (pushA e d) := by
  have hFX : ∀ v, F v ∈ X' ↔ v ∈ X := fun v =>
    ⟨fun h => by obtain ⟨v', hv', e'⟩ := (hX _).mp h; exact hF e' ▸ hv',
      fun h => (hX _).mpr ⟨v, h, rfl⟩⟩
  refine fullJoint_eq_map_pushA hF e d (doModel M X x) _
    (fun q v h => ⟨(edge_liftDAG hF q v).mpr h.1, fun h' => h.2 ((hFX v).mp h')⟩)
    (fun v p => ?_) (fun w hw p => ?_)
  · by_cases hv : v ∈ X
    · dsimp only [doModel]
      rw [dif_pos ((hFX v).mpr hv), dif_pos hv, PMF.pure_map, hx v hv]
    · dsimp only [doModel]
      rw [dif_neg (fun h => hv ((hFX v).mp h)), dif_neg hv, liftModelF_kernel]
  · have hwX : w ∉ X' := fun h => by
      obtain ⟨v, -, hv⟩ := (hX w).mp h
      exact hw v hv
    dsimp only [doModel]
    rw [dif_neg hwX, liftModelF_kernel_of_notMem hF e d fin deq M hw]

omit [DecidableEq V] in
include hF in
/-- **Marginals through the push**: the law pushed along `F`, restricted to an image set,
is the law restricted to the set. -/
theorem map_pushA_marginal (P : PMF (Assignment (α := δ) (Finset.univ : Finset V)))
    {S : Finset V} {S' : Finset W} (hS : ∀ w, w ∈ S' ↔ ∃ v ∈ S, F v = w)
    (s : Assignment (α := δ) S) (s' : Assignment (α := γ) S')
    (hs : ∀ v (hv : v ∈ S), s' ⟨F v, (hS _).mpr ⟨v, hv, rfl⟩⟩ = (e v).symm (s ⟨v, hv⟩)) :
    (P.map (pushA e d)).map (Assignment.restrict (Finset.subset_univ S')) s' =
      P.map (Assignment.restrict (Finset.subset_univ S)) s := by
  classical
  rw [PMF.map_comp, PMF.map_apply, PMF.map_apply]
  refine tsum_congr fun u => if_congr ?_ rfl rfl
  constructor
  · intro h
    funext ⟨v, hv⟩
    have h1 := congrFun h ⟨F v, (hS _).mpr ⟨v, hv, rfl⟩⟩
    rw [hs v hv] at h1
    have h2 : (Assignment.restrict (Finset.subset_univ S') (pushA e d u))
        ⟨F v, (hS _).mpr ⟨v, hv, rfl⟩⟩ = (e v).symm (u ⟨v, Finset.mem_univ v⟩) :=
      pushA_apply hF e d u v
    exact (e v).symm.injective (h1.trans h2)
  · intro h
    funext ⟨w, hw⟩
    obtain ⟨v, hv, rfl⟩ := (hS w).mp hw
    rw [hs v hv]
    show _ = pushA e d u ⟨F v, _⟩
    rw [pushA_apply hF e d u v, h]
    rfl

/-- **The lifted model has the marginals of the model on image sets.** -/
theorem marginal_liftModelF (M : G.CausalModel δ) {S : Finset V} {S' : Finset W}
    (hS : ∀ w, w ∈ S' ↔ ∃ v ∈ S, F v = w) (s : Assignment (α := δ) S)
    (s' : Assignment (α := γ) S')
    (hs : ∀ v (hv : v ∈ S), s' ⟨F v, (hS _).mpr ⟨v, hv, rfl⟩⟩ = (e v).symm (s ⟨v, hv⟩)) :
    (liftModelF hF e d fin deq M).marginal S' s' = M.marginal S s := by
  unfold marginal
  rw [fullJoint_liftModelF]
  exact map_pushA_marginal hF e d _ hS s s' hs

/-- **The lifted model has the interventional marginals of the model on image sets.** -/
theorem marginal_do_liftModelF (M : G.CausalModel δ) {X S : Finset V} {X' S' : Finset W}
    (hX : ∀ w, w ∈ X' ↔ ∃ v ∈ X, F v = w) (x : Assignment (α := δ) X)
    (x' : Assignment (α := γ) X')
    (hx : ∀ v (hv : v ∈ X), x' ⟨F v, (hX _).mpr ⟨v, hv, rfl⟩⟩ = (e v).symm (x ⟨v, hv⟩))
    (hS : ∀ w, w ∈ S' ↔ ∃ v ∈ S, F v = w) (s : Assignment (α := δ) S)
    (s' : Assignment (α := γ) S')
    (hs : ∀ v (hv : v ∈ S), s' ⟨F v, (hS _).mpr ⟨v, hv, rfl⟩⟩ = (e v).symm (s ⟨v, hv⟩)) :
    (doModel (liftModelF hF e d fin deq M) X' x').marginal S' s' =
      (doModel M X x).marginal S s := by
  unfold marginal
  rw [fullJoint_do_liftModelF hF e d fin deq M hX x x' hx]
  exact map_pushA_marginal hF e d _ hS s s' hs

end liftModel

/-! ## Two latent DAGs over the same observed variables -/

section sum

universe w

variable {O L : Type*} [DecidableEq O] [Fintype O] [DecidableEq L] [Fintype L]

variable (O L) in
/-- **The latents of a latent DAG on `O ⊕ L`**: the vertices of `L`. -/
def latents : Finset (O ⊕ L) := Finset.univ.filter (fun v => v.isRight)

omit [DecidableEq O] [DecidableEq L] in
theorem inl_notMem_latents (o : O) : (Sum.inl o : O ⊕ L) ∉ latents O L := by
  simp [latents]

omit [DecidableEq O] [DecidableEq L] in
theorem inr_mem_latents (l : L) : (Sum.inr l : O ⊕ L) ∈ latents O L := by
  simp [latents]

/-- The observed vertices are those of `O`. -/
theorem compl_latents : (latents O L)ᶜ = Finset.univ.map Function.Embedding.inl := by
  ext v
  cases v <;> simp [latents]

variable (O L) in
/-- **The observed vertices of a latent DAG on `O ⊕ L` are `O`**, as a bijection with the
vertex type of its projection. -/
def obsEquiv : O ≃ {v : O ⊕ L // v ∉ latents O L} where
  toFun o := ⟨.inl o, inl_notMem_latents o⟩
  invFun v := match v with
    | ⟨.inl o, _⟩ => o
    | ⟨.inr l, h⟩ => absurd (inr_mem_latents l) h
  left_inv _ := rfl
  right_inv v := by
    rcases v with ⟨o | l, h⟩
    · rfl
    · exact absurd (inr_mem_latents l) h

omit [DecidableEq O] [DecidableEq L] in
theorem obsEquiv_val (o : O) : (obsEquiv O L o).1 = Sum.inl o := rfl

omit [DecidableEq O] [DecidableEq L] in
/-- The image of `S ⊆ O` in `O ⊕ L`, through the observed vertices. -/
theorem map_inl_eq_map_obsEquiv (S : Finset O) :
    S.map (Function.Embedding.inl : O ↪ O ⊕ L) =
      (S.map (obsEquiv O L).toEmbedding).map (Function.Embedding.subtype _) := by
  rw [Finset.map_map]
  rfl

omit [DecidableEq O] [Fintype O] [DecidableEq L] [Fintype L] in
/-- A map that fixes the observed vertices carries `S.map inl` onto `S.map inl`. -/
theorem mem_map_inl_iff {L' : Type*} (S : Finset O) {F : O ⊕ L → O ⊕ L'}
    (h1 : ∀ o, F (.inl o) = .inl o) (w : O ⊕ L') :
    w ∈ S.map Function.Embedding.inl ↔ ∃ v ∈ S.map Function.Embedding.inl, F v = w := by
  constructor
  · intro hw
    obtain ⟨o, ho, rfl⟩ := Finset.mem_map.mp hw
    exact ⟨.inl o, Finset.mem_map_of_mem _ ho, h1 o⟩
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨o, ho, rfl⟩ := Finset.mem_map.mp hv
    rw [show (Function.Embedding.inl : O ↪ O ⊕ L) o = .inl o from rfl, h1]
    exact Finset.mem_map_of_mem _ ho

/-- The value at a vertex of `S.map inl` of an assignment of `S`. -/
def asgAt {α : O → Type w} {β : L → Type w} {S : Finset O} (a : Assignment (α := α) S) :
    ∀ w : O ⊕ L, w ∈ S.map Function.Embedding.inl → Sum.elim α β w
  | .inl o, h => a ⟨o, by simpa using h⟩
  | .inr _, h => absurd h (by simp)

/-- **An assignment of observed variables `S ⊆ O`, as an assignment of the vertices
`S.map inl` of `O ⊕ L`.** -/
def asg {α : O → Type w} {β : L → Type w} (S : Finset O) (a : Assignment (α := α) S) :
    Assignment (α := Sum.elim α β) (S.map Function.Embedding.inl) := fun v => asgAt a v.1 v.2

omit [DecidableEq O] [Fintype O] [DecidableEq L] [Fintype L] in
/-- `asg` is a bijection: every assignment of `S.map inl` is one. -/
theorem exists_asg {α : O → Type w} {β : L → Type w} (S : Finset O)
    (s : Assignment (α := Sum.elim α β) (S.map Function.Embedding.inl)) :
    ∃ a : Assignment (α := α) S, asg S a = s := by
  refine ⟨fun o => s ⟨.inl o.1, by simp⟩, funext fun ⟨w, hw⟩ => ?_⟩
  rcases w with o | l
  · rfl
  · exact absurd hw (by simp)

/-- The value of `y` on `Y` and of `x` on `X`, on `Y.map inl ∪ X.map inl`. -/
def joinAt {α : O → Type w} {β : L → Type w} {X Y : Finset O} (x : Assignment (α := α) X)
    (y : Assignment (α := α) Y) :
    ∀ w : O ⊕ L, w ∈ Y.map Function.Embedding.inl ∪ X.map Function.Embedding.inl →
      Sum.elim α β w
  | .inl o, h => if hy : o ∈ Y then y ⟨o, hy⟩ else x ⟨o, by
      rcases Finset.mem_union.mp h with h | h
      · exact absurd (by simpa using h) hy
      · simpa using h⟩
  | .inr _, h => absurd h (by simp)

omit [Fintype O] [Fintype L] in
theorem joinAt_of_mem_Y {α : O → Type w} {β : L → Type w} {X Y : Finset O}
    (x : Assignment (α := α) X) (y : Assignment (α := α) Y) {o : O} (hy : o ∈ Y) (h) :
    joinAt (β := β) x y (.inl o) h = y ⟨o, hy⟩ :=
  dif_pos hy

omit [Fintype O] [Fintype L] in
theorem joinAt_of_mem_X {α : O → Type w} {β : L → Type w} {X Y : Finset O}
    (hXY : Disjoint X Y) (x : Assignment (α := α) X) (y : Assignment (α := α) Y) {o : O}
    (hx : o ∈ X) (h) : joinAt (β := β) x y (.inl o) h = x ⟨o, hx⟩ :=
  dif_neg (Finset.disjoint_left.mp hXY hx)

variable {L₁ L₂ : Type*} [DecidableEq L₁] [Fintype L₁] [DecidableEq L₂] [Fintype L₂]
  {α : O → Type w} {β₁ : L₁ → Type w} {β₂ : L₂ → Type w}

/-- The value types of the union, read at a vertex of the first graph. -/
def eqv₁ (β₂ : L₂ → Type w) :
    ∀ v : O ⊕ L₁, Sum.elim α (Sum.elim β₁ β₂) (Sum.map id Sum.inl v) ≃ Sum.elim α β₁ v
  | .inl _ => Equiv.refl _
  | .inr _ => Equiv.refl _

/-- The value types of the union, read at a vertex of the second graph. -/
def eqv₂ (β₁ : L₁ → Type w) :
    ∀ v : O ⊕ L₂, Sum.elim α (Sum.elim β₁ β₂) (Sum.map id Sum.inr v) ≃ Sum.elim α β₂ v
  | .inl _ => Equiv.refl _
  | .inr _ => Equiv.refl _

/-- A family on the union from one on the first graph and one on the latents of the
second. -/
def sumPick {T : O ⊕ (L₁ ⊕ L₂) → Sort*} (f₁ : ∀ v : O ⊕ L₁, T (Sum.map id Sum.inl v))
    (f₂ : ∀ l : L₂, T (Sum.inr (Sum.inr l))) : ∀ w, T w
  | .inl o => f₁ (.inl o)
  | .inr (.inl l) => f₁ (.inr l)
  | .inr (.inr l) => f₂ l

/-- **Identification depends only on the latent projection, for latent DAGs with separate
latent types.** Let `G₁` and `G₂` be latent DAGs on `O ⊕ L₁` and `O ⊕ L₂`: the same
observed variables `O`, and their own latents `L₁` and `L₂`, with value types `α` on `O`
and `β₁`, `β₂` on the latents. Suppose their latent projections have the same edges and
arcs on `O`, and the ID check says yes for `P(Y | do(X))` on `G₁`, for disjoint `X, Y ⊆ O`.
Then any model `M₁` on `G₁` and any model `M₂` on `G₂` with the same positive law of `O`
give the same `P(Y = y | do(X = x))`, for every `x` and `y`. -/
theorem effect_eq_of_proj_sum {G₁ : DAG (O ⊕ L₁)} {G₂ : DAG (O ⊕ L₂)} {X Y : Finset O}
    (hdir : ∀ a b, (proj G₁ (latents O L₁)).dir (obsEquiv O L₁ a) (obsEquiv O L₁ b) ↔
      (proj G₂ (latents O L₂)).dir (obsEquiv O L₂ a) (obsEquiv O L₂ b))
    (hbi : ∀ a b, (proj G₁ (latents O L₁)).bi (obsEquiv O L₁ a) (obsEquiv O L₁ b) ↔
      (proj G₂ (latents O L₂)).bi (obsEquiv O L₂ a) (obsEquiv O L₂ b))
    (hXY : Disjoint X Y)
    (h : idCheck G₁ (latents O L₁) (X.map .inl) (Y.map .inl) = true)
    (M₁ : G₁.CausalModel (Sum.elim α β₁)) (M₂ : G₂.CausalModel (Sum.elim α β₂))
    (hM : ∀ a : Assignment (α := α) (Finset.univ : Finset O),
      M₁.marginal (Finset.univ.map .inl) (asg Finset.univ a) =
        M₂.marginal (Finset.univ.map .inl) (asg Finset.univ a))
    (hpos : ∀ a, M₁.marginal (Finset.univ.map .inl) (asg Finset.univ a) ≠ 0)
    (x : Assignment (α := α) X) (y : Assignment (α := α) Y) :
    (doModel M₁ (X.map .inl) (asg X x)).marginal (Y.map .inl) (asg Y y) =
      (doModel M₂ (X.map .inl) (asg X x)).marginal (Y.map .inl) (asg Y y) := by
  classical
  -- the two graphs on the union `O ⊕ (L₁ ⊕ L₂)`
  have hF₁ : Function.Injective (Sum.map id Sum.inl : O ⊕ L₁ → O ⊕ (L₁ ⊕ L₂)) :=
    Sum.map_injective.mpr ⟨Function.injective_id, Sum.inl_injective⟩
  have hF₂ : Function.Injective (Sum.map id Sum.inr : O ⊕ L₂ → O ⊕ (L₁ ⊕ L₂)) :=
    Sum.map_injective.mpr ⟨Function.injective_id, Sum.inr_injective⟩
  have hU₁ : ∀ v, Sum.map id Sum.inl v ∈ latents O (L₁ ⊕ L₂) ↔ v ∈ latents O L₁ := by
    intro v; cases v <;> simp [latents]
  have hU₂ : ∀ v, Sum.map id Sum.inr v ∈ latents O (L₁ ⊕ L₂) ↔ v ∈ latents O L₂ := by
    intro v; cases v <;> simp [latents]
  have hsep : ∀ u ∈ latents O (L₁ ⊕ L₂),
      Isolated (liftDAG hF₁ G₁) u ∨ Isolated (liftDAG hF₂ G₂) u := by
    rintro (o | l | l) hu
    · exact absurd hu (inl_notMem_latents o)
    · exact Or.inr (isolated_liftDAG hF₂ (by rintro (o' | l') h <;> simp at h))
    · exact Or.inl (isolated_liftDAG hF₁ (by rintro (o' | l') h <;> simp at h))
  -- their projections are those of `G₁` and `G₂`
  have hd₁ : ∀ a b, (proj (liftDAG hF₁ G₁) (latents O (L₁ ⊕ L₂))).dir
      (obsEquiv O (L₁ ⊕ L₂) a) (obsEquiv O (L₁ ⊕ L₂) b) ↔
        (proj G₁ (latents O L₁)).dir (obsEquiv O L₁ a) (obsEquiv O L₁ b) :=
    fun a b => mem_latReach_liftDAG hF₁ hU₁ (.inl a) (.inl b)
  have hd₂ : ∀ a b, (proj (liftDAG hF₂ G₂) (latents O (L₁ ⊕ L₂))).dir
      (obsEquiv O (L₁ ⊕ L₂) a) (obsEquiv O (L₁ ⊕ L₂) b) ↔
        (proj G₂ (latents O L₂)).dir (obsEquiv O L₂ a) (obsEquiv O L₂ b) :=
    fun a b => mem_latReach_liftDAG hF₂ hU₂ (.inl a) (.inl b)
  have hb₁ : ∀ a b, (proj (liftDAG hF₁ G₁) (latents O (L₁ ⊕ L₂))).bi
      (obsEquiv O (L₁ ⊕ L₂) a) (obsEquiv O (L₁ ⊕ L₂) b) ↔
        (proj G₁ (latents O L₁)).bi (obsEquiv O L₁ a) (obsEquiv O L₁ b) :=
    fun a b => and_congr ((obsEquiv O _).injective.ne_iff.trans
        (obsEquiv O L₁).injective.ne_iff.symm)
      (bi_liftDAG hF₁ hU₁ (fun u hu v hv => (hU₁ v).mp (hv ▸ hu)) (.inl a) (.inl b))
  have hb₂ : ∀ a b, (proj (liftDAG hF₂ G₂) (latents O (L₁ ⊕ L₂))).bi
      (obsEquiv O (L₁ ⊕ L₂) a) (obsEquiv O (L₁ ⊕ L₂) b) ↔
        (proj G₂ (latents O L₂)).bi (obsEquiv O L₂ a) (obsEquiv O L₂ b) :=
    fun a b => and_congr ((obsEquiv O _).injective.ne_iff.trans
        (obsEquiv O L₂).injective.ne_iff.symm)
      (bi_liftDAG hF₂ hU₂ (fun u hu v hv => (hU₂ v).mp (hv ▸ hu)) (.inl a) (.inl b))
  have hdirW : ∀ a b, (proj (liftDAG hF₁ G₁) (latents O (L₁ ⊕ L₂))).dir a b ↔
      (proj (liftDAG hF₂ G₂) (latents O (L₁ ⊕ L₂))).dir a b := by
    intro a b
    obtain ⟨a, rfl⟩ := (obsEquiv O (L₁ ⊕ L₂)).surjective a
    obtain ⟨b, rfl⟩ := (obsEquiv O (L₁ ⊕ L₂)).surjective b
    rw [hd₁, hdir, hd₂]
  have hbiW : ∀ a b, (proj (liftDAG hF₁ G₁) (latents O (L₁ ⊕ L₂))).bi a b ↔
      (proj (liftDAG hF₂ G₂) (latents O (L₁ ⊕ L₂))).bi a b := by
    intro a b
    obtain ⟨a, rfl⟩ := (obsEquiv O (L₁ ⊕ L₂)).surjective a
    obtain ⟨b, rfl⟩ := (obsEquiv O (L₁ ⊕ L₂)).surjective b
    rw [hb₁, hbi, hb₂]
  -- the ID check on the lifted `G₁` is that on `G₁`
  have hcheck : idCheck (liftDAG hF₁ G₁) (latents O (L₁ ⊕ L₂)) (X.map .inl) (Y.map .inl) =
      true := by
    have hmap : ∀ S : Finset O, S.map (Function.Embedding.inl : O ↪ O ⊕ (L₁ ⊕ L₂)) =
          (S.map (obsEquiv O (L₁ ⊕ L₂)).toEmbedding).map (Function.Embedding.subtype _) :=
      fun S => map_inl_eq_map_obsEquiv S
    have hmap₁ : ∀ S : Finset O, S.map (Function.Embedding.inl : O ↪ O ⊕ L₁) =
          (S.map (obsEquiv O L₁).toEmbedding).map (Function.Embedding.subtype _) :=
      fun S => map_inl_eq_map_obsEquiv S
    set e := (obsEquiv O L₁).symm.trans (obsEquiv O (L₁ ⊕ L₂))
    have he : ∀ S : Finset O, (S.map (obsEquiv O L₁).toEmbedding).map e.toEmbedding =
        S.map (obsEquiv O (L₁ ⊕ L₂)).toEmbedding := by
      intro S
      rw [Finset.map_map]
      congr 1
    have hde : ∀ a b, (proj (liftDAG hF₁ G₁) (latents O (L₁ ⊕ L₂))).dir (e a) (e b) ↔
        (proj G₁ (latents O L₁)).dir a b := by
      intro a b
      obtain ⟨a, rfl⟩ := (obsEquiv O L₁).surjective a
      obtain ⟨b, rfl⟩ := (obsEquiv O L₁).surjective b
      simp only [e, Equiv.trans_apply, Equiv.symm_apply_apply]
      exact hd₁ a b
    have hbe : ∀ a b, (proj (liftDAG hF₁ G₁) (latents O (L₁ ⊕ L₂))).bi (e a) (e b) ↔
        (proj G₁ (latents O L₁)).bi a b := by
      intro a b
      obtain ⟨a, rfl⟩ := (obsEquiv O L₁).surjective a
      obtain ⟨b, rfl⟩ := (obsEquiv O L₁).surjective b
      simp only [e, Equiv.trans_apply, Equiv.symm_apply_apply]
      exact hb₁ a b
    rw [hmap, hmap, Nested.idCheck_eq_idCheckF_general
      ((Finset.disjoint_map _).mpr hXY), ← he, ← he, idCheckF_map e hde hbe]
    rw [hmap₁, hmap₁, Nested.idCheck_eq_idCheckF_general
      ((Finset.disjoint_map _).mpr hXY)] at h
    exact h
  -- the two models on the union
  obtain ⟨u₁, -⟩ := M₁.fullJoint.support_nonempty
  obtain ⟨u₂, -⟩ := M₂.fullJoint.support_nonempty
  let d : ∀ w, Sum.elim α (Sum.elim β₁ β₂) w :=
    sumPick (fun v => (eqv₁ β₂ v).symm (u₁ ⟨v, Finset.mem_univ v⟩))
      (fun l => u₂ ⟨.inr l, Finset.mem_univ _⟩)
  let fin : ∀ w, Fintype (Sum.elim α (Sum.elim β₁ β₂) w) :=
    sumPick (fun v => haveI := M₁.fin v; Fintype.ofEquiv _ (eqv₁ β₂ v).symm)
      (fun l => M₂.fin (.inr l))
  let deq : ∀ w, DecidableEq (Sum.elim α (Sum.elim β₁ β₂) w) :=
    sumPick (fun v => haveI := M₁.deq v; (eqv₁ β₂ v).decidableEq)
      (fun l => M₂.deq (.inr l))
  let N₁ := liftModelF hF₁ (eqv₁ β₂) d fin deq M₁
  let N₂ := liftModelF hF₂ (eqv₂ β₁) d fin deq M₂
  -- the sets and the values on the union
  have hS₁ := fun (S : Finset O) => mem_map_inl_iff (L := L₁) (L' := L₁ ⊕ L₂) S (F := Sum.map id Sum.inl)
    (fun _ => rfl)
  have hS₂ := fun (S : Finset O) => mem_map_inl_iff (L := L₂) (L' := L₁ ⊕ L₂) S (F := Sum.map id Sum.inr)
    (fun _ => rfl)
  have hobs : (latents O (L₁ ⊕ L₂))ᶜ = Finset.univ.map .inl := compl_latents
  have hmarg : ∀ s, N₁.marginal (Finset.univ.map .inl) s = N₂.marginal (Finset.univ.map .inl) s ∧
      N₁.marginal (Finset.univ.map .inl) s ≠ 0 := by
    intro s
    obtain ⟨a, rfl⟩ := exists_asg (β := Sum.elim β₁ β₂) Finset.univ s
    rw [marginal_liftModelF hF₁ (eqv₁ β₂) d fin deq M₁ (hS₁ _) (asg Finset.univ a) _
        (by rintro (o | l) hv <;> rfl),
      marginal_liftModelF hF₂ (eqv₂ β₁) d fin deq M₂ (hS₂ _) (asg Finset.univ a) _
        (by rintro (o | l) hv <;> rfl)]
    exact ⟨hM a, hpos a⟩
  have hM' : N₁.marginal (latents O (L₁ ⊕ L₂))ᶜ = N₂.marginal (latents O (L₁ ⊕ L₂))ᶜ := by
    rw [hobs]
    ext s
    exact (hmarg s).1
  have hpos' : ∀ s, N₁.marginal (latents O (L₁ ⊕ L₂))ᶜ s ≠ 0 := by
    rw [hobs]
    exact fun s => (hmarg s).2
  have hXO : X.map .inl ⊆ (latents O (L₁ ⊕ L₂))ᶜ := by
    rw [hobs]
    exact Finset.map_subset_map.mpr (Finset.subset_univ X)
  have hYO : Y.map .inl ⊆ (latents O (L₁ ⊕ L₂))ᶜ := by
    rw [hobs]
    exact Finset.map_subset_map.mpr (Finset.subset_univ Y)
  -- the effect on the union, at the values `x` and `y`
  let t : Assignment (α := Sum.elim α (Sum.elim β₁ β₂)) (Y.map .inl ∪ X.map .inl) :=
    fun w => joinAt x y w.1 w.2
  have key := effect_eq_of_proj hsep hdirW hbiW hXO hYO ((Finset.disjoint_map _).mpr hXY)
    hcheck N₁ N₂ hM' hpos' t
  have hx : ∀ o (ho : o ∈ X), t ⟨.inl o, Finset.mem_union_right _ (by simpa using ho)⟩ =
      x ⟨o, ho⟩ := by
    intro o ho
    exact joinAt_of_mem_X hXY x y ho _
  have hy : ∀ o (ho : o ∈ Y), t ⟨.inl o, Finset.mem_union_left _ (by simpa using ho)⟩ =
      y ⟨o, ho⟩ := by
    intro o ho
    exact joinAt_of_mem_Y x y ho _
  rw [marginal_do_liftModelF hF₁ (eqv₁ β₂) d fin deq M₁ (hS₁ X) (asg X x) _
      (by rintro (o | l) hv
          · exact hx o (by simpa using hv)
          · exact absurd hv (by simp))
      (hS₁ Y) (asg Y y) _
      (by rintro (o | l) hv
          · exact hy o (by simpa using hv)
          · exact absurd hv (by simp)),
    marginal_do_liftModelF hF₂ (eqv₂ β₁) d fin deq M₂ (hS₂ X) (asg X x) _
      (by rintro (o | l) hv
          · exact hx o (by simpa using hv)
          · exact absurd hv (by simp))
      (hS₂ Y) (asg Y y) _
      (by rintro (o | l) hv
          · exact hy o (by simpa using hv)
          · exact absurd hv (by simp))] at key
  exact key

end sum

end PearlDoCalculus.ADMG
