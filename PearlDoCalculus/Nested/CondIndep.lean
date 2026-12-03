/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.Nested.MarkovLat
public import PearlDoCalculus.Graphoid.CondIndep

/-!
# Independence in a kernel with nothing fixed

`docs/design-phase3b.md`, item 4. After Def. `def:ind` the source says: "This definition
reduces to ordinary conditional independence in the case W = ∅." This file proves it.

* For a positive law `P` on full assignments, `KIndep ∅ ⇑P X Y Z` is
  `Graphoid.CondIndep P X Y Z` (`ADMG.kIndep_empty_iff`). Both cases of `KIndep` are the
  cross-multiplied form, by `ADMG.funOf_empty_iff` and its symmetric instance
  (`ADMG.kIndep_empty_iff_cross`), and the marginal `margK ∅ S` is the mass of
  `Graphoid` (`ADMG.mass_eq_margK`).
* For a causal model with latents `U` and a positive observed law, `KIndep ∅` of its
  kernel `obsK U M` is `CausalModel.CondIndep` of the corresponding sets of vertices of `G`
  (`Nested.kIndep_obsK_iff`). No hypothesis on the latents is needed.
* So the empty sequence of the nested Markov property is the ordinary global Markov
  property for m-separation (`Nested.condIndep_of_nestedMarkov`).

**Main results.** `ADMG.mass_eq_margK`, `ADMG.kIndep_empty_iff_cross`,
`ADMG.kIndep_empty_iff`, `Nested.margK_obsK`, `Nested.kIndep_obsK_iff`,
`ADMG.augW_empty`, `Nested.condIndep_of_nestedMarkov`, `Nested.condIndep_of_msep_lat`.
-/

@[expose] public section

open PearlDoCalculus PearlDoCalculus.DAG PearlDoCalculus.DAG.CausalModel
open scoped ENNReal

namespace PearlDoCalculus.ADMG

variable {O : Type*} [DecidableEq O] [Fintype O] {α : O → Type*}
  (P : PMF (Assignment (α := α) (Finset.univ : Finset O)))

/-- **The marginal of a law with nothing fixed is its mass.** -/
theorem mass_eq_margK (S : Finset O) (x : Assignment (α := α) (Finset.univ : Finset O)) :
    Graphoid.mass P S x = margK ∅ S (⇑P) x := by
  have hd : Disjoint S ((∅ : Finset O)ᶜ \ S) := Finset.disjoint_sdiff
  rw [← Graphoid.mass_sum P hd x, margK_eq, sumOut]
  refine tsum_congr fun y => ?_
  have hfull : ∀ z : Assignment (α := α) (Finset.univ : Finset O),
      Graphoid.mass P (S ∪ ((∅ : Finset O)ᶜ \ S)) z = P z := fun z => by
    rw [Graphoid.mass_eq_tsum, tsum_eq_single z]
    · exact if_pos fun _ _ => rfl
    · intro z' hz'
      refine if_neg fun h => hz' (funext fun v => (h v.1 ?_).symm)
      by_cases hv : v.1 ∈ S
      · exact Finset.mem_union_left _ hv
      · exact Finset.mem_union_right _ (by simp [hv])
  rw [hfull]
  rfl

variable {P}

/-- **Both cases of `KIndep` with nothing fixed are the cross-multiplied form**, for a
positive law and pairwise disjoint sets. -/
theorem kIndep_empty_iff_cross (hpos : ∀ x, P x ≠ 0) {X Y Z : Finset O}
    (hXY : Disjoint X Y) (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z) :
    KIndep ∅ (⇑P) X Y Z ↔ ∀ x, margK ∅ (X ∪ Y ∪ Z) (⇑P) x * margK ∅ Z (⇑P) x =
      margK ∅ (X ∪ Z) (⇑P) x * margK ∅ (Y ∪ Z) (⇑P) x := by
  have hsym : Y ∪ X ∪ Z = X ∪ Y ∪ Z := by rw [Finset.union_comm Y X]
  constructor
  · rintro (⟨-, h⟩ | ⟨-, h⟩)
    · exact (funOf_empty_iff hpos hXY hYZ).mp h
    · intro x
      have := (funOf_empty_iff hpos hXY.symm hXZ).mp h x
      rw [hsym] at this
      rw [this, mul_comm]
  · intro h
    exact Or.inl ⟨Finset.disjoint_empty_right X, (funOf_empty_iff hpos hXY hYZ).mpr h⟩

/-- **With nothing fixed, independence in a kernel is ordinary conditional independence**
(the source's remark after Def. `def:ind`), for a positive law and pairwise disjoint
sets. -/
theorem kIndep_empty_iff (hpos : ∀ x, P x ≠ 0) {X Y Z : Finset O}
    (hXY : Disjoint X Y) (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z) :
    KIndep ∅ (⇑P) X Y Z ↔ Graphoid.CondIndep P X Y Z := by
  rw [kIndep_empty_iff_cross hpos hXY hXZ hYZ, Graphoid.condIndep_iff_mass]
  simp only [mass_eq_margK]

/-- With nothing fixed, `G^{|W}` is `G`. -/
theorem augW_empty (A : ADMG O) : A.augW ∅ = A :=
  ADMG.ext (fun _ _ => Iff.rfl)
    (fun a _ => ⟨fun h => h.elim id fun h => absurd h.1 (Finset.notMem_empty a), Or.inl⟩)
    (fun _ => rfl)

end PearlDoCalculus.ADMG

namespace PearlDoCalculus.Nested

open Identification.CFactor

variable {V : Type*} [DecidableEq V] [Fintype V] {α : V → Type*} {G : DAG V} {U : Finset V}

/-- **A marginal of the kernel of a model** is the model's marginal on the same vertices of
`G`. -/
theorem margK_obsK (M : G.CausalModel α) (S : Finset {v // v ∉ U})
    (x : Assignment (α := obsα α U) Finset.univ) :
    ADMG.margK ∅ S (obsK U M) x =
      M.marginal (S.map (Function.Embedding.subtype _))
        ((toObs U x).restrict (map_subtype_subset S)) := by
  rw [← marginal_restrict _ (map_subtype_subset S), map_restrict_eq_tsum' _ _, ADMG.margK_eq]
  exact sumOut_toObs (F := ⇑(M.marginal Uᶜ)) Finset.sdiff_subset (fun v h => by
    simp only [Finset.mem_sdiff, Finset.mem_compl, h, not_false_eq_true, true_and,
      mem_map_subtype h, Finset.notMem_empty]) x

/-- The kernel of a model is a law on the full observed assignments. -/
theorem obsK_eq_pmf (M : G.CausalModel α) :
    obsK U M = ⇑((M.marginal Uᶜ).map (toObs U).symm) := by
  funext x
  rw [PMF.map_apply, tsum_eq_single (toObs U x)]
  · rw [if_pos (by simp)]
    rfl
  · intro a ha
    refine if_neg fun h => ha ?_
    rw [h, Equiv.apply_symm_apply]

/-- **`KIndep ∅` of the kernel of a model is conditional independence in the model**, for
a positive observed law and pairwise disjoint observed sets. -/
theorem kIndep_obsK_iff (M : G.CausalModel α) (hpos : ∀ b, M.marginal Uᶜ b ≠ 0)
    {X Y Z : Finset {v // v ∉ U}} (hXY : Disjoint X Y) (hXZ : Disjoint X Z)
    (hYZ : Disjoint Y Z) :
    ADMG.KIndep ∅ (obsK U M) X Y Z ↔
      M.CondIndep (X.map (Function.Embedding.subtype _)) (Y.map (Function.Embedding.subtype _))
        (Z.map (Function.Embedding.subtype _)) := by
  set e := Function.Embedding.subtype (fun v : V => v ∉ U)
  have hP : ∀ x, ((M.marginal Uᶜ).map (toObs U).symm) x ≠ 0 := fun x => by
    rw [← obsK_eq_pmf]
    exact hpos _
  rw [obsK_eq_pmf, ADMG.kIndep_empty_iff_cross hP hXY hXZ hYZ, ← obsK_eq_pmf,
    Graphoid.condIndep_fullJoint, Graphoid.condIndep_iff_mass]
  have hmass : ∀ (S : Finset {v // v ∉ U}) (ω : Assignment (α := α) (Finset.univ : Finset V)),
      Graphoid.mass M.fullJoint (S.map e) ω =
        ADMG.margK ∅ S (obsK U M) ((toObs U).symm (ω.restrict (Finset.subset_univ Uᶜ))) := by
    intro S ω
    rw [margK_obsK, Equiv.apply_symm_apply, Assignment.restrict_restrict]
    rfl
  have hne : ∀ v, Nonempty (α v) := Graphoid.nonempty_of_law M.fullJoint
  constructor
  · intro h ω
    simp only [← Finset.map_union, hmass]
    exact h _
  · intro h x
    classical
    let ω : Assignment (α := α) (Finset.univ : Finset V) := fun v =>
      if hv : v.1 ∈ Uᶜ then toObs U x ⟨v.1, hv⟩ else Classical.choice (hne v.1)
    have hω : (toObs U).symm (ω.restrict (Finset.subset_univ Uᶜ)) = x := by
      rw [Equiv.symm_apply_eq]
      funext v
      simp only [Assignment.restrict, ω, dif_pos v.2]
    have := h ω
    simp only [← Finset.map_union, hmass, hω] at this
    exact this

/-- **The empty sequence of the nested Markov property is the ordinary global Markov
property**: in a model whose kernel is nested Markov for the projection, every
m-separation of the projection is a conditional independence. -/
theorem condIndep_of_nestedMarkov (M : G.CausalModel α) (hpos : ∀ b, M.marginal Uᶜ b ≠ 0)
    (h : (ADMG.proj G U).NestedMarkov (obsK U M)) {X Y Z : Finset {v // v ∉ U}}
    (hXY : Disjoint X Y) (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z)
    (hsep : (ADMG.proj G U).MSepSet Z X Y) :
    M.CondIndep (X.map (Function.Embedding.subtype _)) (Y.map (Function.Embedding.subtype _))
      (Z.map (Function.Embedding.subtype _)) := by
  have h0 := h [] trivial X Y Z hXY hXZ hYZ
  simp only [List.toFinset_nil, ADMG.fixG_empty, ADMG.augW_empty, ADMG.fixSeqK_nil] at h0
  exact (kIndep_obsK_iff M hpos hXY hXZ hYZ).mp (h0 hsep)

/-- **m-separation is sound for models whose latents are roots**, a second proof, through
the nested Markov property (`nestedMarkov_lat`) and its empty sequence. Phase 1 proved it
through A3 and `dsep_sound_set`. -/
theorem condIndep_of_msep_lat (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u) (M : G.CausalModel α)
    (hpos : ∀ b, M.marginal Uᶜ b ≠ 0) {X Y Z : Finset {v // v ∉ U}}
    (hXY : Disjoint X Y) (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z)
    (hsep : (ADMG.proj G U).MSepSet Z X Y) :
    M.CondIndep (X.map (Function.Embedding.subtype _)) (Y.map (Function.Embedding.subtype _))
      (Z.map (Function.Embedding.subtype _)) :=
  have : ∀ v, Nonempty (α v) := Graphoid.nonempty_of_law M.fullJoint
  condIndep_of_nestedMarkov M hpos (nestedMarkov_lat hroot M hpos) hXY hXZ hYZ hsep

end PearlDoCalculus.Nested
