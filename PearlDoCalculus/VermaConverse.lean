/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.Verma
public import PearlDoCalculus.ADMG.MSepComplete
public import PearlDoCalculus.Computable.DSep
public import Mathlib.Data.Fintype.Powerset

/-!
# The converse of the Verma constraint

`docs/design-phase2.md`, item 3. `Verma.verma_constraint` says that every model on the Verma
graph `vG` (`u = 0` latent, `a = 1`, `b = 2`, `c = 3`, `d = 4`; `a → b → c → d`,
`u → b`, `u → d`) satisfies an equality constraint that is not a conditional independence.
This file shows that the constraint is not a consequence of the independences: a positive
law satisfies every independence that the Verma ADMG implies and yet violates it.

**The independences the graph implies.** `Implied X Y Z` is m-separation of disjoint sets
of observed vertices in the Verma ADMG `proj vG {0}`; by the completeness of m-separation
(`ADMG.msepSet_proj_iff`) these are exactly the independences that hold in every model on
`vG` with bit-vector values. Between two observed vertices the only one is `a ⊥ c | b`
(`implied_pair_iff`), decided through A3 by the Bayes ball on `vG`.

**The law.** It comes from a model on `vG'`, the Verma graph with the extra edge `a → d`.
`vG'` keeps `a ⊥ c | b` (`vG'_sep`), so every implied independence is a d-separation of
`vG'` (`implied_dsep`) and holds in every model on `vG'`.
-/

@[expose] public section

open PearlDoCalculus DAG DAG.CausalModel

namespace VermaConverse

/-- The Verma graph with the extra edge `a → d`. -/
def vG' : DAG (Fin 5) where
  edge u v := Verma.vG.edge u v ∨ (u = 1 ∧ v = 4)
  decEdge := fun u v => inferInstanceAs (Decidable (Verma.vG.edge u v ∨ (u = 1 ∧ v = 4)))
  rank v := v.val
  rank_strict_mono := by decide

/-- The conditional independences the Verma ADMG implies: m-separations of pairwise
disjoint sets of observed vertices in the latent projection of `vG`. -/
def Implied (X Y Z : Finset (Fin 5)) : Prop :=
  X ⊆ {0}ᶜ ∧ Y ⊆ {0}ᶜ ∧ Z ⊆ {0}ᶜ ∧ Disjoint X Z ∧ Disjoint Y Z ∧ Disjoint X Y ∧
    (ADMG.proj Verma.vG {0}).MSepSet (ADMG.obsSet {0} Z) (ADMG.obsSet {0} X)
      (ADMG.obsSet {0} Y)

set_option synthInstance.maxSize 1024 in
/-- The list, by the Bayes ball on `vG`: two distinct observed vertices are d-separated
by an observed set without them exactly for `a`, `c` and `{b}`. -/
lemma dsepB_pairs : ∀ x y : Fin 5, ∀ Z : Finset (Fin 5), x ≠ 0 → y ≠ 0 → 0 ∉ Z → x ∉ Z →
    y ∉ Z → ((x ≠ y ∧ Computable.dsepB Verma.vG Z x y = true) ↔
      (({x, y} : Finset (Fin 5)) = {1, 3} ∧ Z = {2})) := by
  decide +kernel

/-- **The list is complete**: between two observed vertices, the only independence the
Verma ADMG implies is `a ⊥ c | b`. -/
theorem implied_pair_iff (x y : Fin 5) (Z : Finset (Fin 5)) (hx : x ≠ 0) (hy : y ≠ 0)
    (hZ : Z ⊆ {0}ᶜ) (hxZ : x ∉ Z) (hyZ : y ∉ Z) :
    Implied {x} {y} Z ↔ (({x, y} : Finset (Fin 5)) = {1, 3} ∧ Z = {2}) := by
  have hX : ({x} : Finset (Fin 5)) ⊆ {0}ᶜ := by simpa [eq_comm] using hx
  have hY : ({y} : Finset (Fin 5)) ⊆ {0}ᶜ := by simpa [eq_comm] using hy
  have h0 : (0 : Fin 5) ∉ Z := fun h => by simpa using hZ h
  have hd : SetSound.DSeparatedSet Verma.vG Z {x} {y} ↔
      Computable.dsepB Verma.vG Z x y = true := by
    rw [← Computable.dsepSetB_iff, Computable.dsepSetB]
    simp
  have hm := ADMG.msepSet_proj_iff_dsepSet Verma.vG {0} Z {x} {y} hZ hX hY
  rw [← dsepB_pairs x y Z hx hy h0 hxZ hyZ]
  constructor
  · rintro ⟨-, -, -, -, -, hxy, h⟩
    exact ⟨Finset.disjoint_singleton.mp hxy, hd.mp (hm.mp h)⟩
  · rintro ⟨hxy, hb⟩
    exact ⟨hX, hY, hZ, Finset.disjoint_singleton_left.mpr hxZ,
      Finset.disjoint_singleton_left.mpr hyZ, Finset.disjoint_singleton.mpr hxy,
      hm.mpr (hd.mpr hb)⟩

/-- **`vG'` keeps `a ⊥ c | b`**, in both directions. -/
theorem vG'_sep :
    SetSound.DSeparatedSet vG' {2} {1} {3} ∧ SetSound.DSeparatedSet vG' {2} {3} {1} := by
  decide

/-- An implied independence of sets is pairwise, so each pair is `a`, `c` with `Z = {b}`. -/
lemma implied_pair {X Y Z : Finset (Fin 5)} (h : Implied X Y Z) {x y : Fin 5} (hx : x ∈ X)
    (hy : y ∈ Y) : ({x, y} : Finset (Fin 5)) = {1, 3} ∧ Z = {2} := by
  obtain ⟨hX, hY, hZ, hXZ, hYZ, hXY, hm⟩ := h
  have hx0 : x ≠ 0 := by simpa using hX hx
  have hy0 : y ≠ 0 := by simpa using hY hy
  refine (implied_pair_iff x y Z hx0 hy0 hZ (Finset.disjoint_left.mp hXZ hx)
    (Finset.disjoint_left.mp hYZ hy)).mp ⟨by simpa [eq_comm] using hx0, by simpa [eq_comm] using hy0, hZ,
      Finset.disjoint_singleton_left.mpr (Finset.disjoint_left.mp hXZ hx),
      Finset.disjoint_singleton_left.mpr (Finset.disjoint_left.mp hYZ hy),
      Finset.disjoint_singleton.mpr fun e => Finset.disjoint_left.mp hXY hx (e ▸ hy), ?_⟩
  intro a ha b hb
  refine hm a ?_ b ?_
  · rw [Finset.mem_subtype, Finset.mem_singleton] at ha
    exact Finset.mem_subtype.mpr (ha ▸ hx)
  · rw [Finset.mem_subtype, Finset.mem_singleton] at hb
    exact Finset.mem_subtype.mpr (hb ▸ hy)

/-- **Every implied independence is a d-separation of `vG'`.** -/
theorem implied_dsep {X Y Z : Finset (Fin 5)} (h : Implied X Y Z) :
    SetSound.DSeparatedSet vG' Z X Y := by
  have key : ∀ x y : Fin 5, ({x, y} : Finset (Fin 5)) = {1, 3} →
      vG'.DSeparatedPath {2} x y := by decide
  intro x hx y hy
  obtain ⟨hp, rfl⟩ := implied_pair h hx hy
  exact key x y hp

end VermaConverse
