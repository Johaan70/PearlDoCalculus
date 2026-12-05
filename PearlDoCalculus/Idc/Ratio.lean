/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.Idc

/-!
# Conditional identifiability as an equality of conditionals (phase V, unit V3b)

`Idc.IdentifiableCond` states the identifiability of `P(Y | do(X), Z, W)` cross-multiplied:
`P₁(y, z, x, w) · P₂(z, x, w) = P₂(y, z, x, w) · P₁(z, x, w)` under `do(x)`. The textbook
reading (SP08 p. 1953) is a quotient: `P(y | do(x), z) = P(y, z | do(x)) / P(z | do(x))`,
defined when the condition has positive probability. `IdentifiableCondRatio` says that the
two models give the conditional the same value wherever both give the condition positive
probability, and `identifiableCond_iff_ratio` proves the two definitions equivalent.

The point is that a probability is at most the probability of a weaker event
(`marginal_le_restrict`), so a condition of probability `0` makes both sides of the
cross-multiplied equation `0`.

**Main results.** `Idc.IdentifiableCondRatio`, `Idc.identifiableCond_iff_ratio`.
-/

@[expose] public section

open PearlDoCalculus DAG DAG.CausalModel DoCalculus

namespace Idc

variable {V : Type*} [DecidableEq V] [Fintype V] {G : DAG V} {α : V → Type*}

omit [Fintype V] in
/-- The condition `Z ∪ (X ∪ W)` lies inside the event `Y ∪ Z ∪ (X ∪ W)`. -/
theorem cond_subset (X Y Z W : Finset V) : Z ∪ (X ∪ W) ⊆ Y ∪ Z ∪ (X ∪ W) := by
  intro v hv
  simp only [Finset.mem_union] at hv ⊢
  tauto

/-- **A marginal is at most the marginal of a smaller set**: the event `T = a|_T` contains
the event `S = a`. -/
theorem marginal_le_restrict {G : DAG V} (M : G.CausalModel α) {S T : Finset V} (h : T ⊆ S)
    (a : Assignment (α := α) S) : M.marginal S a ≤ M.marginal T (a.restrict h) := by
  rw [← marginal_restrict M h, PMF.map_apply]
  refine le_trans (le_of_eq ?_) (ENNReal.le_tsum a)
  simp

/-- Cross-multiplication in `[0, ∞]`: for `a ≤ b` and `c ≤ d` with `b`, `d` finite,
`a · d = c · b` exactly when `a / b = c / d` whenever `b` and `d` are not `0`. -/
theorem mul_eq_mul_iff_div (a b c d : ENNReal) (hab : a ≤ b) (hcd : c ≤ d) (hb : b ≠ ⊤)
    (hd : d ≠ ⊤) : a * d = c * b ↔ (b ≠ 0 → d ≠ 0 → a / b = c / d) := by
  constructor
  · intro h hb0 hd0
    rw [ENNReal.div_eq_div_iff hd0 hd hb0 hb, mul_comm d a, mul_comm b c]
    exact h
  · intro h
    by_cases hb0 : b = 0
    · have ha : a = 0 := by simpa [hb0] using hab
      rw [ha, hb0, zero_mul, mul_zero]
    by_cases hd0 : d = 0
    · have hc : c = 0 := by simpa [hd0] using hcd
      rw [hc, hd0, zero_mul, mul_zero]
    have e := h hb0 hd0
    rw [ENNReal.div_eq_div_iff hd0 hd hb0 hb, mul_comm d a, mul_comm b c] at e
    exact e

/-- **Conditional identifiability as an equality of conditionals.** Any two models on `G`
with the same positive observed law give `P(Y | do(X), Z, W)` the same value at every
point where both give the condition `Z ∪ (X ∪ W)` positive probability under `do(X)`. -/
def IdentifiableCondRatio (G : DAG V) (α : V → Type*) (O X Y Z W : Finset V) : Prop :=
  ∀ M₁ M₂ : G.CausalModel α, M₁.marginal O = M₂.marginal O → (∀ a, M₁.marginal O a ≠ 0) →
    ∀ (x : Assignment (α := α) X) (t : Assignment (α := α) (Y ∪ Z ∪ (X ∪ W))),
      (doModel M₁ X x).marginal (Z ∪ (X ∪ W)) (t.restrict (cond_subset X Y Z W)) ≠ 0 →
      (doModel M₂ X x).marginal (Z ∪ (X ∪ W)) (t.restrict (cond_subset X Y Z W)) ≠ 0 →
      (doModel M₁ X x).marginal (Y ∪ Z ∪ (X ∪ W)) t /
          (doModel M₁ X x).marginal (Z ∪ (X ∪ W)) (t.restrict (cond_subset X Y Z W)) =
        (doModel M₂ X x).marginal (Y ∪ Z ∪ (X ∪ W)) t /
          (doModel M₂ X x).marginal (Z ∪ (X ∪ W)) (t.restrict (cond_subset X Y Z W))

/-- **The cross-multiplied definition is the textbook one.** `IdentifiableCond` holds
exactly when the two conditionals agree wherever both are defined. -/
theorem identifiableCond_iff_ratio (O X Y Z W : Finset V) :
    IdentifiableCond G α O X Y Z W ↔ IdentifiableCondRatio G α O X Y Z W := by
  have key : ∀ (M₁ M₂ : G.CausalModel α) (x : Assignment (α := α) X)
      (t : Assignment (α := α) (Y ∪ Z ∪ (X ∪ W))),
      ((doModel M₁ X x).marginal (Y ∪ Z ∪ (X ∪ W)) t *
          (doModel M₂ X x).marginal (Z ∪ (X ∪ W)) (t.restrict (cond_subset X Y Z W)) =
        (doModel M₂ X x).marginal (Y ∪ Z ∪ (X ∪ W)) t *
          (doModel M₁ X x).marginal (Z ∪ (X ∪ W)) (t.restrict (cond_subset X Y Z W))) ↔
      ((doModel M₁ X x).marginal (Z ∪ (X ∪ W)) (t.restrict (cond_subset X Y Z W)) ≠ 0 →
        (doModel M₂ X x).marginal (Z ∪ (X ∪ W)) (t.restrict (cond_subset X Y Z W)) ≠ 0 →
        (doModel M₁ X x).marginal (Y ∪ Z ∪ (X ∪ W)) t /
            (doModel M₁ X x).marginal (Z ∪ (X ∪ W)) (t.restrict (cond_subset X Y Z W)) =
          (doModel M₂ X x).marginal (Y ∪ Z ∪ (X ∪ W)) t /
            (doModel M₂ X x).marginal (Z ∪ (X ∪ W)) (t.restrict (cond_subset X Y Z W))) :=
    fun M₁ M₂ x t => mul_eq_mul_iff_div _ _ _ _
      (marginal_le_restrict _ (cond_subset X Y Z W) t)
      (marginal_le_restrict _ (cond_subset X Y Z W) t) (PMF.apply_ne_top _ _)
      (PMF.apply_ne_top _ _)
  constructor
  · intro h M₁ M₂ hM hpos x t
    exact (key M₁ M₂ x t).mp (h M₁ M₂ hM hpos x t)
  · intro h M₁ M₂ hM hpos x t
    exact (key M₁ M₂ x t).mpr (h M₁ M₂ hM hpos x t)

end Idc
