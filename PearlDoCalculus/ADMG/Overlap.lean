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

/-! ## IDC: the definition depends on `Y` and `W` only through two unions -/

section cond

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- `IdentifiableCond` with the two sets it compares, `S = Y ∪ Z ∪ (X ∪ W)` and
`T = Z ∪ (X ∪ W)`, as parameters. -/
def CondOn (G : DAG V) (α : V → Type*) (O X S T : Finset V) (h : T ⊆ S) : Prop :=
  ∀ M₁ M₂ : G.CausalModel α, M₁.marginal O = M₂.marginal O → (∀ a, M₁.marginal O a ≠ 0) →
    ∀ (x : Assignment (α := α) X) (t : Assignment (α := α) S),
      (doModel M₁ X x).marginal S t * (doModel M₂ X x).marginal T (t.restrict h) =
        (doModel M₂ X x).marginal S t * (doModel M₁ X x).marginal T (t.restrict h)

lemma condOn_congr {G : DAG V} {α : V → Type*} {O X S S' T T' : Finset V} (hS : S = S')
    (hT : T = T') (h : T ⊆ S) (h' : T' ⊆ S') : CondOn G α O X S T h ↔ CondOn G α O X S' T' h' := by
  subst hS hT
  rfl

/-- **`IdentifiableCond` depends on `Y` and `W` only through `Y ∪ Z ∪ (X ∪ W)` and
`Z ∪ (X ∪ W)`.** -/
theorem identifiableCond_congr {α : V → Type*} {G : DAG V} {O X Y Y' Z W W' : Finset V}
    (h₁ : Y ∪ Z ∪ (X ∪ W) = Y' ∪ Z ∪ (X ∪ W')) (h₂ : Z ∪ (X ∪ W) = Z ∪ (X ∪ W')) :
    Idc.IdentifiableCond G α O X Y Z W ↔ Idc.IdentifiableCond G α O X Y' Z W' :=
  condOn_congr (G := G) (α := α) (O := O) (X := X) h₁ h₂
    (fun v hv => by simp only [Finset.mem_union] at hv ⊢; tauto)
    (fun v hv => by simp only [Finset.mem_union] at hv ⊢; tauto)

end cond

/-! ## IDC: the raw check ignores `X ∩ W` -/

section rounds

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- A walk that ends at a vertex without edges is empty. -/
lemma eq_of_walk_isolated {H : DAG V} {w : V} (h : ∀ u, ¬ H.edge u w ∧ ¬ H.edge w u) :
    ∀ {a : V} (_ : Walk H a w), a = w := by
  intro a p
  induction p with
  | nil => rfl
  | fwd e _ ih =>
    obtain rfl := ih h
    exact absurd e (h _).1
  | bwd e _ ih =>
    obtain rfl := ih h
    exact absurd e (h _).2

/-- A vertex of `X ∩ W` is movable at once: in `G_{X̄ ∪ M, w̲}` it has no edges. -/
lemma movable_of_mem_X {G : DAG V} {X Y M W' : Finset V} {w : V} (hYX : Disjoint Y X)
    (hw : w ∈ W') (hwX : w ∈ X) : Idc.Movable G X Y M W' w := by
  refine ⟨hw, fun y hy w' hw' p _ => ?_⟩
  rw [Finset.mem_singleton] at hw'
  subst w'
  have hiso : ∀ u, ¬ (cutOut (cutIn G (X ∪ M)) {w}).edge u w ∧
      ¬ (cutOut (cutIn G (X ∪ M)) {w}).edge w u := fun u =>
    ⟨fun e => e.1.2 (Finset.mem_union_left _ hwX), fun e => e.2 (Finset.mem_singleton_self w)⟩
  have := eq_of_walk_isolated hiso p
  rw [this] at hy
  exact absurd hwX (Finset.disjoint_left.mp hYX hy)

open Classical in
/-- **One round on `W` is one round on `W \ X`, plus `W ∩ X`**, from a set `M ∪ A` with
`M ⊆ W \ X` and `A ⊆ W ∩ X`. -/
lemma moveRound_sdiff (G : DAG V) {X Y W M A : Finset V} (hYX : Disjoint Y X)
    (hM : M ⊆ W \ X) (hA : A ⊆ W ∩ X) :
    Idc.moveRound G X Y W (M ∪ A) = Idc.moveRound G X Y (W \ X) M ∪ (W ∩ X) := by
  have hAX : ∀ v ∈ A, v ∈ X := fun v hv => (Finset.mem_inter.mp (hA hv)).2
  have hMX : ∀ v ∈ M, v ∉ X := fun v hv => (Finset.mem_sdiff.mp (hM hv)).2
  have hXMA : X ∪ (M ∪ A) = X ∪ M := by
    ext v
    simp only [Finset.mem_union]
    constructor
    · rintro (h | h | h)
      · exact Or.inl h
      · exact Or.inr h
      · exact Or.inl (hAX v h)
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
  have hmov : ∀ v, v ∉ X → (Idc.Movable G X Y (M ∪ A) (W \ (M ∪ A)) v ↔
      Idc.Movable G X Y M ((W \ X) \ M) v) := by
    intro v hvX
    have hmem : v ∈ W \ (M ∪ A) ↔ v ∈ (W \ X) \ M := by
      simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, hvX⟩, fun h => h2 (Or.inl h)⟩
      · rintro ⟨⟨h1, -⟩, h2⟩
        exact ⟨h1, fun h => h.elim h2 fun h => hvX (hAX v h)⟩
    have hZ : X ∪ (M ∪ A) ∪ ((W \ (M ∪ A)) \ {v}) = X ∪ M ∪ (((W \ X) \ M) \ {v}) := by
      rw [hXMA]
      ext u
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton]
      by_cases huX : u ∈ X
      · simp only [huX, true_or]
      · have huA : u ∉ A := fun h => huX (hAX u h)
        simp only [huX, huA, false_or, or_false, not_false_eq_true, and_true]
    unfold Idc.Movable
    rw [hmem, hZ, hXMA]
  ext v
  simp only [Idc.moveRound, Finset.mem_union, Finset.mem_filter, Finset.mem_inter]
  by_cases hvX : v ∈ X
  · have hvM : v ∉ M := fun h => hMX v h hvX
    constructor
    · rintro ((h | h) | ⟨h, -⟩)
      · exact absurd h hvM
      · exact Or.inr ⟨(Finset.mem_inter.mp (hA h)).1, hvX⟩
      · exact Or.inr ⟨(Finset.mem_sdiff.mp h).1, hvX⟩
    · rintro ((h | ⟨h, -⟩) | ⟨hW, -⟩)
      · exact absurd h hvM
      · exact absurd hvX (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).2
      · by_cases hvA : v ∈ A
        · exact Or.inl (Or.inr hvA)
        · have hv : v ∈ W \ (M ∪ A) := by
            simp only [Finset.mem_sdiff, Finset.mem_union]
            exact ⟨hW, fun h => h.elim hvM hvA⟩
          exact Or.inr ⟨hv, movable_of_mem_X hYX hv hvX⟩
  · have hvA : v ∉ A := fun h => hvX (hAX v h)
    constructor
    · rintro ((h | h) | ⟨h, hm⟩)
      · exact Or.inl (Or.inl h)
      · exact absurd h hvA
      · have hm' := (hmov v hvX).mp hm
        exact Or.inl (Or.inr ⟨hm'.1, hm'⟩)
    · rintro ((h | ⟨h, hm⟩) | ⟨-, h⟩)
      · exact Or.inl (Or.inl h)
      · have hm' := (hmov v hvX).mpr hm
        exact Or.inr ⟨hm'.1, hm'⟩
      · exact absurd h hvX

/-- After the first round, the run on `W` is the run on `W \ X`, plus `W ∩ X`. -/
lemma iterate_moveRound_sdiff (G : DAG V) {X Y W : Finset V} (hYX : Disjoint Y X) :
    ∀ k, (Idc.moveRound G X Y W)^[k + 1] ∅ =
      (Idc.moveRound G X Y (W \ X))^[k + 1] ∅ ∪ (W ∩ X)
  | 0 => by
    have := moveRound_sdiff G hYX (Finset.empty_subset (W \ X)) (Finset.empty_subset (W ∩ X))
    rw [Finset.empty_union] at this
    exact this
  | k + 1 => by
    rw [Function.iterate_succ_apply' (Idc.moveRound G X Y W) (k + 1),
      iterate_moveRound_sdiff G hYX k,
      moveRound_sdiff G hYX (Finset.iterate_subset (W \ X) _
        (Idc.moveRound_subset G X Y (W \ X)) ∅ (Finset.empty_subset _) (k + 1)) subset_rfl,
      Function.iterate_succ_apply' (Idc.moveRound G X Y (W \ X)) (k + 1)]

/-- The moved set on `W` is the moved set on `W \ X`, plus `W ∩ X`. -/
lemma movedSet_sdiff (G : DAG V) {X Y W : Finset V} (hYX : Disjoint Y X) :
    Idc.movedSet G X Y W = Idc.movedSet G X Y (W \ X) ∪ (W ∩ X) := by
  rcases Nat.eq_zero_or_pos W.card with h0 | hpos
  · have hW : W = ∅ := Finset.card_eq_zero.mp h0
    subst hW
    simp [Idc.movedSet]
  · obtain ⟨k, hk⟩ : ∃ k, W.card = k + 1 := ⟨W.card - 1, by omega⟩
    unfold Idc.movedSet
    rw [hk, iterate_moveRound_sdiff G hYX k]
    congr 1
    have hle : (W \ X).card ≤ k + 1 := hk ▸ Finset.card_le_card Finset.sdiff_subset
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hle
    rw [hj, add_comm, Function.iterate_add_apply]
    exact Function.iterate_fixed (Idc.moveRound_movedSet G X Y (W \ X)) j

/-- **The raw IDC check ignores `X ∩ W`**, when `Y` misses `X`. -/
theorem idcCheck_sdiff_X (G : DAG V) (U X Y W : Finset V) (hYX : Disjoint Y X) :
    Idc.idcCheck G U X Y W = Idc.idcCheck G U X Y (W \ X) := by
  unfold Idc.idcCheck
  rw [movedSet_sdiff G hYX]
  congr 1
  · ext v
    simp only [Finset.mem_union, Finset.mem_inter]
    tauto
  · ext v
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    tauto

end rounds

/-! ## A7 without disjointness -/

section generalIdc

variable {V : Type} [DecidableEq V] [Fintype V]

/-- **The normalized IDC check**: the query `P(Y | do(X), W)` with `Y` replaced by
`Y \ (X ∪ W)` and `W` by `W \ X`, which has the same meaning
(`identifiableCond_congr`). -/
noncomputable def idcCheckN (G : DAG V) (U X Y W : Finset V) : Bool :=
  Idc.idcCheck G U X (Y \ (X ∪ W)) (W \ X)

/-- **A7 without disjointness: the completeness of the normalized IDC check.** For observed
`X`, `Y` and `W`, which may overlap, the normalized check says yes exactly when
`P(Y | do(X), W)` is identifiable for all value types. The vertex type lies in `Type`, as
in A7. -/
theorem idcCheckN_iff (G : DAG V) (U X Y W : Finset V) (hXO : X ⊆ Uᶜ) (hY : Y ⊆ Uᶜ)
    (hWO : W ⊆ Uᶜ) :
    idcCheckN G U X Y W = true ↔
      ∀ (α : V → Type) [∀ v, Nonempty (α v)], Idc.IdentifiableCond G α Uᶜ X Y ∅ W := by
  unfold idcCheckN
  have d1 : Disjoint (Y \ (X ∪ W)) X := Finset.disjoint_left.mpr fun v hv hv' => by
    simp only [Finset.mem_sdiff, Finset.mem_union] at hv
    exact hv.2 (Or.inl hv')
  have d2 : Disjoint (Y \ (X ∪ W)) (W \ X) := Finset.disjoint_left.mpr fun v hv hv' => by
    simp only [Finset.mem_sdiff, Finset.mem_union] at hv hv'
    exact hv.2 (Or.inr hv'.1)
  have d3 : Disjoint X (W \ X) := Finset.disjoint_left.mpr fun v hv hv' =>
    (Finset.mem_sdiff.mp hv').2 hv
  rw [idcCheck_iff_general G U X _ _ hXO (Finset.sdiff_subset.trans hY)
    (Finset.sdiff_subset.trans hWO) d1 d2 d3]
  refine forall_congr' fun α => forall_congr' fun _ => identifiableCond_congr ?_ ?_
  · ext v
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.notMem_empty, or_false]
    tauto
  · ext v
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.notMem_empty, false_or]
    tauto

/-- On a disjoint query the normalized check is the raw one. -/
theorem idcCheckN_eq (G : DAG V) (U X Y W : Finset V) (hYX : Disjoint Y X)
    (hYW : Disjoint Y W) (hXW : Disjoint X W) :
    idcCheckN G U X Y W = Idc.idcCheck G U X Y W := by
  unfold idcCheckN
  rw [Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_union_right.mpr ⟨hYX, hYW⟩),
    Finset.sdiff_eq_self_of_disjoint hXW.symm]

/-- **A7 without `hXW`, for the raw check.** When `Y` misses `X` and `W`, the IDC check
itself is complete, whether or not `X` and `W` overlap. (`Y ∩ X` and `Y ∩ W` must stay
empty for the raw check: `Examples.Overlap.idcCheck_overlap_incomplete`.) -/
theorem idcCheck_iff_overlapXW (G : DAG V) (U X Y W : Finset V) (hXO : X ⊆ Uᶜ)
    (hY : Y ⊆ Uᶜ) (hWO : W ⊆ Uᶜ) (hYX : Disjoint Y X) (hYW : Disjoint Y W) :
    Idc.idcCheck G U X Y W = true ↔
      ∀ (α : V → Type) [∀ v, Nonempty (α v)], Idc.IdentifiableCond G α Uᶜ X Y ∅ W := by
  have h := idcCheckN_iff G U X Y W hXO hY hWO
  unfold idcCheckN at h
  rwa [Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_union_right.mpr ⟨hYX, hYW⟩),
    ← idcCheck_sdiff_X G U X Y W hYX] at h

end generalIdc

end PearlDoCalculus.ADMG
