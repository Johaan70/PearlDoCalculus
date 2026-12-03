/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.Nested.TianSeq
public import PearlDoCalculus.ADMG.MSep

/-!
# The global nested Markov property

`docs/design-phase3.md`, item 3. A kernel `q` after fixing `W` obeys the global Markov
property for the fixed graph (`KGlobalMarkov`) when every m-separation in `G^{|W}` gives a
kernel independence (`KIndep`, the source's Def. `def:ind`). `G^{|W}` (`augW`) joins every
two distinct fixed vertices by an arc, so that they are treated as dependent. A law is
**globally nested Markov** (`NestedMarkov`, the source's Def. `dfn:global-definition`)
when, for every valid fixing sequence, the kernel it computes obeys the global Markov
property for the graph it reaches.

`NestedMarkov` asks this of every valid sequence, not of every reachable set: off the
model, two sequences for the same set can give different kernels
(`Nested.Verma.fix_order_matters`).

**A kernel that depends only on `X ∪ Z`** makes `X` independent of every `Y` given `Z`
(`kIndep_of_dependsOn`): every marginal of it is then a function of `X ∪ Z`.

**Main definitions.** `ADMG.augW`, `ADMG.KGlobalMarkov`, `ADMG.NestedMarkov`.

**Main results.** `ADMG.funOf_of_dependsOn`, `ADMG.kIndep_of_dependsOn`.
-/

@[expose] public section

open PearlDoCalculus PearlDoCalculus.DAG.CausalModel

namespace PearlDoCalculus.ADMG

variable {O : Type*} [DecidableEq O] [Fintype O] {α : O → Type*}

/-- **`G^{|W}`**: the graph with an arc between every two distinct vertices of `W` added. -/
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

theorem augW_dir {A : ADMG O} {W : Finset O} {a b : O} : (A.augW W).dir a b ↔ A.dir a b :=
  Iff.rfl

theorem augW_bi {A : ADMG O} {W : Finset O} {a b : O} :
    (A.augW W).bi a b ↔ A.bi a b ∨ (a ∈ W ∧ b ∈ W ∧ a ≠ b) :=
  Iff.rfl

/-- **The global Markov property of a kernel after fixing `W`**: every m-separation in the
fixed graph with the fixed vertices joined, `(A.fixG W)^{|W}`, of disjoint sets gives a
kernel independence. -/
def KGlobalMarkov (A : ADMG O) (W : Finset O) (q : Kern α) : Prop :=
  ∀ X Y Z : Finset O, Disjoint X Y → Disjoint X Z → Disjoint Y Z →
    ((A.fixG W).augW W).MSepSet Z X Y → KIndep W q X Y Z

/-- **The global nested Markov property** (the source's Def. `dfn:global-definition`): for
every valid fixing sequence, the kernel it computes obeys the global Markov property for
the graph it reaches. -/
def NestedMarkov (A : ADMG O) (p : Kern α) : Prop :=
  ∀ l, A.ValidSeq ∅ l → A.KGlobalMarkov l.toFinset (A.fixSeqK ∅ l p)

/-- Summing out keeps the dependence on `S`. -/
theorem sumOut_eq_of_dependsOn {q : Kern α} {S : Finset O} (hq : DependsOn q S) (T : Finset O)
    {x x' : Assignment (α := α) (Finset.univ : Finset O)}
    (h : ∀ v ∈ S, x ⟨v, Finset.mem_univ v⟩ = x' ⟨v, Finset.mem_univ v⟩) :
    sumOut T q x = sumOut T q x' := by
  unfold sumOut
  refine tsum_congr fun y => hq _ _ fun v hv => ?_
  by_cases hvT : v ∈ T
  · rw [setOn_apply_mem _ _ ⟨v, Finset.mem_univ v⟩ hvT,
      setOn_apply_mem _ _ ⟨v, Finset.mem_univ v⟩ hvT]
  · rw [setOn_apply_notMem _ _ ⟨v, Finset.mem_univ v⟩ hvT,
      setOn_apply_notMem _ _ ⟨v, Finset.mem_univ v⟩ hvT]
    exact h v hv

/-- A kernel that depends only on `X ∪ Z` has its conditional of `X` a function of
`X ∪ Z`. -/
theorem funOf_of_dependsOn {q : Kern α} {W X Y Z : Finset O} (hq : DependsOn q (X ∪ Z)) :
    FunOf W q X Y Z := fun _ _ h => by
  rw [margK_eq, margK_eq, sumOut_eq_of_dependsOn hq _ h, sumOut_eq_of_dependsOn hq _ h]

/-- **A kernel that depends only on `X ∪ Z`** makes `X` independent of every `Y` given
`Z`, if `X` is not fixed. -/
theorem kIndep_of_dependsOn {q : Kern α} {W X Y Z : Finset O} (hXW : Disjoint X W)
    (hq : DependsOn q (X ∪ Z)) : KIndep W q X Y Z :=
  Or.inl ⟨hXW, funOf_of_dependsOn hq⟩

end PearlDoCalculus.ADMG

namespace PearlDoCalculus.Nested

open Identification.CFactor

variable {V : Type*} [DecidableEq V] [Fintype V] {α : V → Type*} {U : Finset V}

/-- **A marginal of a law on the observed vertices** is the sum over the observed vertices
outside the set. -/
theorem map_restrict_eq_tsum (P : PMF (Assignment (α := α) Uᶜ)) (S' : Finset V)
    (a : Assignment (α := α) Uᶜ) :
    (P.map (Assignment.restrict (compl_inter_subset_compl U S')))
        (a.restrict (compl_inter_subset_compl U S')) =
      ∑' x' : Assignment (α := α) (Uᶜ \ S'), P (updX U (Uᶜ \ S') a x') := by
  classical
  have hD : Uᶜ \ S' ⊆ Uᶜ := Finset.sdiff_subset
  have hr : ∀ (a' : Assignment (α := α) Uᶜ) (x' : Assignment (α := α) (Uᶜ \ S')),
      (updX U (Uᶜ \ S') a' x').restrict (compl_inter_subset_compl U S') =
        a'.restrict (compl_inter_subset_compl U S') := fun a' x' => by
    funext ⟨v, hv⟩
    have : v ∉ Uᶜ \ S' := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp hv).2
    simp only [Assignment.restrict, updX, dif_neg this]
  rw [PMF.map_apply, tsum_updX U _ hD (a.restrict hD)
    (fun a' => if a.restrict (compl_inter_subset_compl U S') =
      a'.restrict (compl_inter_subset_compl U S') then P a' else 0)]
  rw [tsum_eq_single a]
  · rw [if_pos rfl]
    refine tsum_congr fun x' => ?_
    rw [hr, if_pos rfl]
  · intro a' hne
    by_cases h1 : a'.restrict hD = a.restrict hD
    · rw [if_pos h1]
      refine ENNReal.tsum_eq_zero.mpr fun x' => if_neg fun h2 => hne ?_
      rw [hr] at h2
      funext v
      by_cases hv : v.1 ∈ S'
      · exact (congrFun h2 ⟨v.1, Finset.mem_inter.mpr ⟨v.2, hv⟩⟩).symm
      · exact congrFun h1 ⟨v.1, Finset.mem_sdiff.mpr ⟨v.2, hv⟩⟩
    · rw [if_neg h1]

/-- **A marginal of a kernel read through `toObs`** is the marginal of the law. -/
theorem margK_toObs (P : PMF (Assignment (α := α) Uᶜ)) {S : Finset {v // v ∉ U}}
    {S' : Finset V} (hS : ∀ v (h : v ∉ U), v ∈ S' ↔ (⟨v, h⟩ : {v // v ∉ U}) ∈ S)
    (x : Assignment (α := obsα α U) Finset.univ) :
    ADMG.margK ∅ S (fun z => P (toObs U z)) x =
      (P.map (Assignment.restrict (compl_inter_subset_compl U S')))
        ((toObs U x).restrict (compl_inter_subset_compl U S')) := by
  rw [map_restrict_eq_tsum, ADMG.margK_eq]
  exact sumOut_toObs (F := ⇑P) Finset.sdiff_subset
    (fun v h => by simp [Finset.mem_sdiff, h, hS v h]) x

end PearlDoCalculus.Nested
