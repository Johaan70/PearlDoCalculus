/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.ADMG.Complete

/-!
# Queries whose `X`, `Y` and `W` overlap

`docs/design-phase2.md`, item 1. The completeness theorems A6 and A7
(`ADMG.idCheck_iff_general`, `ADMG.idcCheck_iff_general`) assume that `X`, `Y` and `W` are
disjoint. This file removes the assumption.

**ID.** Under `do(X = x)` the vertices of `X` are point masses at `x`, so the marginal on
`Y` at a value that agrees with `x` on `X ∩ Y` is the marginal on `Y \ X`
(`marginal_doModel_sdiff`). Hence `P(Y | do(X))` is identifiable exactly when
`P(Y \ X | do(X))` is (`identifiable_sdiff_iff`). The ID check agrees: in `G_{X̄}` a vertex
of `X` is its own only ancestor and never enters a c-closure, so the check gives the same
answer for `Y` and `Y \ X` (`idCheck_sdiff`). With A6 this gives `idCheck_iff_overlap`,
A6 without `hXY`.

**Main results.** `marginal_doModel_sdiff`, `identifiable_sdiff_iff`, `idCheck_sdiff`,
`idCheck_iff_overlap`.
-/

@[expose] public section

open PearlDoCalculus DAG DAG.CausalModel DoCalculus Identification IdAlgo

namespace PearlDoCalculus.ADMG

/-! ## The do-marginal on `Y` and on `Y \ X` -/

section marginal

variable {V : Type*} [DecidableEq V] [Fintype V] {G : DAG V}

/-- Under `do(X = x)`, every full assignment of positive probability agrees with `x` on
`X`. -/
lemma fullJoint_doModel_eq_zero {α : V → Type*} (M : G.CausalModel α) (X : Finset V)
    (x : Assignment (α := α) X) (a : Assignment (α := α) (Finset.univ : Finset V))
    (ha : a.restrict (Finset.subset_univ X) ≠ x) : (doModel M X x).fullJoint a = 0 := by
  have h1 := doModel_marginal_self M X x
  rw [PMF.apply_eq_one_iff] at h1
  have h0 : (doModel M X x).marginal X (a.restrict (Finset.subset_univ X)) = 0 := by
    rw [PMF.apply_eq_zero_iff, h1]
    exact ha
  have hle : (doModel M X x).fullJoint a ≤
      (doModel M X x).marginal X (a.restrict (Finset.subset_univ X)) := by
    unfold CausalModel.marginal
    rw [PMF.map_apply]
    exact (le_of_eq (if_pos rfl).symm).trans (ENNReal.le_tsum a)
  exact le_antisymm (hle.trans h0.le) bot_le

/-- **The do-marginal on `Y` is the one on `Y \ X`**, at a value that agrees with the
intervention on `X ∩ Y`. -/
theorem marginal_doModel_sdiff {α : V → Type*} (M : G.CausalModel α) (X Y : Finset V)
    (x : Assignment (α := α) X) (s : Assignment (α := α) Y)
    (hs : ∀ v (hX : v ∈ X) (hY : v ∈ Y), s ⟨v, hY⟩ = x ⟨v, hX⟩) :
    (doModel M X x).marginal Y s =
      (doModel M X x).marginal (Y \ X) (s.restrict Finset.sdiff_subset) := by
  unfold CausalModel.marginal
  rw [PMF.map_apply, PMF.map_apply]
  refine tsum_congr fun a => ?_
  by_cases hJ : (doModel M X x).fullJoint a = 0
  · simp only [hJ, ite_self]
  have hax : a.restrict (Finset.subset_univ X) = x := by
    by_contra hne
    exact hJ (fullJoint_doModel_eq_zero M X x a hne)
  by_cases h1 : s = a.restrict (Finset.subset_univ Y)
  · rw [if_pos h1, if_pos (by rw [h1]; rfl)]
  · rw [if_neg h1, if_neg]
    intro h2
    refine h1 (funext fun ⟨v, hv⟩ => ?_)
    by_cases hvX : v ∈ X
    · rw [hs v hvX hv, ← hax]
      rfl
    · exact congrFun h2 ⟨v, Finset.mem_sdiff.mpr ⟨hv, hvX⟩⟩

/-- **`P(Y | do(X))` is identifiable exactly when `P(Y \ X | do(X))` is**, for every
choice of value types and observed set. -/
theorem identifiable_sdiff_iff {α : V → Type*} (G : DAG V) (O X Y : Finset V) :
    Identifiable G α O X Y ↔ Identifiable G α O X (Y \ X) := by
  have hU : ∀ v, v ∈ Y ∪ X ↔ v ∈ Y \ X ∪ X := by
    intro v
    simp only [Finset.mem_union, Finset.mem_sdiff]
    tauto
  constructor
  · intro h M₁ M₂ hM hpos t
    let t' : Assignment (α := α) (Y ∪ X) := fun v => t ⟨v.1, (hU v.1).mp v.2⟩
    have e := h M₁ M₂ hM hpos t'
    have k₁ := marginal_doModel_sdiff M₁ X Y (t'.restrict Finset.subset_union_right)
      (t'.restrict Finset.subset_union_left) (fun _ _ _ => rfl)
    have k₂ := marginal_doModel_sdiff M₂ X Y (t'.restrict Finset.subset_union_right)
      (t'.restrict Finset.subset_union_left) (fun _ _ _ => rfl)
    exact k₁.symm.trans (e.trans k₂)
  · intro h M₁ M₂ hM hpos t
    let t' : Assignment (α := α) (Y \ X ∪ X) := fun v => t ⟨v.1, (hU v.1).mpr v.2⟩
    have e := h M₁ M₂ hM hpos t'
    have k₁ := marginal_doModel_sdiff M₁ X Y (t.restrict Finset.subset_union_right)
      (t.restrict Finset.subset_union_left) (fun _ _ _ => rfl)
    have k₂ := marginal_doModel_sdiff M₂ X Y (t.restrict Finset.subset_union_right)
      (t.restrict Finset.subset_union_left) (fun _ _ _ => rfl)
    exact k₁.trans (e.trans k₂.symm)

end marginal

/-! ## The ID check on `Y` and on `Y \ X` -/

section check

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- **The ID check ignores `X ∩ Y`**, for observed `X`. -/
theorem idCheck_sdiff (G : DAG V) (U X Y : Finset V) (hXO : X ⊆ Uᶜ) :
    idCheck G U X Y = idCheck G U X (Y \ X) := by
  unfold idCheck
  set H := cutIn G X
  set S := ancIn H Finset.univ Y
  set S' := ancIn H Finset.univ (Y \ X)
  have hS'S : S' ⊆ S := ancIn_subset_of H (Finset.sdiff_subset.trans (anc_sup H _ Y))
    fun v _ a ha e => anc_closed H _ Y (Finset.subset_univ Y) v (Finset.mem_univ v) ⟨a, ha, e⟩
  have hSS' : ∀ v ∈ S, v ∉ X → v ∈ S' := by
    have key : S ⊆ S' ∪ X := by
      refine ancIn_subset_of H (fun y hy => ?_) fun v _ a ha e => ?_
      · by_cases hyX : y ∈ X
        · exact Finset.mem_union_right _ hyX
        · exact Finset.mem_union_left _ (anc_sup H _ _ (Finset.mem_sdiff.mpr ⟨hy, hyX⟩))
      · have ha' : a ∈ S' := (Finset.mem_union.mp ha).resolve_right e.2
        exact Finset.mem_union_left _
          (anc_closed H _ _ (Finset.subset_univ _) v (Finset.mem_univ v) ⟨a, ha', e⟩)
    intro v hv hvX
    exact (Finset.mem_union.mp (key hv)).resolve_right hvX
  have hcc : ∀ y ∈ S', ccIn H U S {y} = ccIn H U S' {y} := by
    intro y hy
    have hyS' : ({y} : Finset V) ⊆ S' := Finset.singleton_subset_iff.mpr hy
    refine Finset.Subset.antisymm
      (ccIn_subset_of H U (cc_sup H U S' {y}) fun w hw b hb hr => ?_)
      (ccIn_mono H U hyS' hS'S)
    have hwX : w ∉ X := by
      intro hwX
      rcases hr with ⟨-, e⟩ | ⟨hwU, -⟩
      · exact e.2 hwX
      · exact Finset.mem_compl.mp (hXO hwX) hwU
    exact cc_closed H U S' {y} hyS' w (hSS' w hw hwX) ⟨b, hb, hr⟩
  rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
  constructor
  · intro h y hy hyU hyX
    rw [← hcc y hy]
    exact h y (hS'S hy) hyU hyX
  · intro h y hy hyU hyX
    have hy' := hSS' y hy hyX
    rw [hcc y hy']
    exact h y hy' hyU hyX

end check

/-! ## A6 without `hXY` -/

section general

variable {V : Type} [DecidableEq V] [Fintype V]

/-- **A6 without disjointness: the completeness of the ID check for overlapping `X` and
`Y`.** For observed `X` and `Y`, the check says yes exactly when `P(Y | do(X))` is
identifiable for all value types. The vertex type lies in `Type`, as in A6. -/
theorem idCheck_iff_overlap (G : DAG V) (U X Y : Finset V) (hXO : X ⊆ Uᶜ) (hY : Y ⊆ Uᶜ) :
    idCheck G U X Y = true ↔
      ∀ (α : V → Type) [∀ v, Nonempty (α v)], Identifiable G α Uᶜ X Y := by
  rw [idCheck_sdiff G U X Y hXO, idCheck_iff_general G U X (Y \ X) hXO
    (Finset.sdiff_subset.trans hY) fun y hy => (Finset.mem_sdiff.mp hy).2]
  exact forall_congr' fun α => forall_congr' fun _ => (identifiable_sdiff_iff G Uᶜ X Y).symm

end general

end PearlDoCalculus.ADMG
