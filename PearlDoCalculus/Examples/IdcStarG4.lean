/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.Computable.DSep
public import PearlDoCalculus.Soundness.AncestralReduction

/-!
# A witness for G4, the suspected erratum in IDC\* line 4

`docs/design-phase4.md`, "Five problems in the published ID\* and IDC\*", item G4, instance
D6a. This is a witness for a **suspected erratum** (owner's decision, question 4): line 4
of IDC\* (Shpitser and Pearl 2007 and 2008) moves an evidence event `y_x ∈ δ′` into the
subscripts when "(Y_x ⊥⊥ γ′)_{G′_{y_x}}", a test with no conditioning set.

The graph `g4G` has no directed edges between observed vertices: `Z ↔ C ↔ Y`, written with
two latent roots, `U₁ → Z`, `U₁ → C`, `U₂ → C`, `U₂ → Y` (`Z = 0`, `C = 1`, `Y = 2`,
`U₁ = 3`, `U₂ = 4`). The query is `P(y | z, c)`: `γ′ = {y}`, `δ′ = {z, c}`. It has one
world, so the counterfactual graph is `g4G` itself. Line 4's evidence event is `z`, and `Z`
has no outgoing edges to remove.

* **The printed test holds for `z`**: `Y` and `Z` are d-separated with no conditioning set
  (`g4_line4_test`). The only path `Y ← U₂ → C ← U₁ → Z` has a collider at `C`. So line 4,
  as printed, moves `z` to a subscript and answers `P(y_z | c)`, which is `P(y | c)` in
  every model of this graph, since `Z` has no descendants.
* **The test with the remaining evidence fails**: given `C`, the collider is open
  (`g4_line4_test_cond`). That is the repaired test of the design note.
* **The two answers differ** in a concrete model with a positive observed law
  (`g4M`, `g4_positive`): `U₁`, `U₂` are fair coins, and `Z`, `C`, `Y` equal `U₁`,
  `U₁ xor U₂`, `U₂` with probability `3/4`. There `P(Y = 0 | Z = 0, C = 0) = 9/16` and
  `P(Y = 0 | C = 0) = 1/2` (`g4_values`, `g4_witness`).

The values differ from the `1/9` and `1/12` reported for D6a in
`verification/phase4_checks.py`: that model is drawn at random, and this one is chosen so
that every kernel is a multiple of `1/4`. Then every marginal is a natural number over
`4⁵ = 1024` (`marginal_eq_count`), and the counts are checked by `decide`.

**Main results.** `g4G`, `g4_line4_test`, `g4_line4_test_cond`, `g4M`, `g4_positive`,
`g4_values`, `g4_witness`.
-/

@[expose] public section

open PearlDoCalculus DAG DAG.CausalModel
open scoped ENNReal

namespace Examples.IdcStarG4

/-- `Z ↔ C ↔ Y` with latent roots: `U₁ → Z`, `U₁ → C`, `U₂ → C`, `U₂ → Y`; `Z = 0`,
`C = 1`, `Y = 2`, `U₁ = 3`, `U₂ = 4`. -/
def g4G : DAG (Fin 5) where
  edge u v := (u = 3 ∧ v = 0) ∨ (u = 3 ∧ v = 1) ∨ (u = 4 ∧ v = 1) ∨ (u = 4 ∧ v = 2)
  decEdge := fun u v => inferInstanceAs
    (Decidable ((u = 3 ∧ v = 0) ∨ (u = 3 ∧ v = 1) ∨ (u = 4 ∧ v = 1) ∨ (u = 4 ∧ v = 2)))
  rank v := if v.val < 3 then 1 else 0
  rank_strict_mono := by decide

/-- **IDC\* line 4 as printed passes for the evidence `z`**: `Y` and `Z` are d-separated
with no conditioning set (`Z` has no outgoing edges to remove). -/
theorem g4_line4_test : g4G.DSeparated ∅ 2 0 := by decide

/-- With the remaining evidence `C` as conditioning set, the test fails: the collider at
`C` is open. -/
theorem g4_line4_test_cond : ¬ g4G.DSeparated {1} 2 0 := by decide

/-! ## The model -/

/-- The number of quarters of probability that `v` takes `true`, from the values `g` of
the other vertices (only its parents are read). -/
def cnt (v : Fin 5) (g : Fin 5 → Bool) : ℕ :=
  if v = 0 then (if g 3 then 3 else 1)
  else if v = 1 then (if xor (g 3) (g 4) then 3 else 1)
  else if v = 2 then (if g 4 then 3 else 1)
  else 2

theorem cnt_le (v : Fin 5) (g : Fin 5 → Bool) : cnt v g ≤ 4 := by
  unfold cnt
  split_ifs <;> omega

/-- The weight, in quarters, of the value `b` at `v`. -/
def wt (v : Fin 5) (g : Fin 5 → Bool) (b : Bool) : ℕ := if b then cnt v g else 4 - cnt v g

/-- A law on `Bool` in quarters. -/
noncomputable def quarter (v : Fin 5) (g : Fin 5 → Bool) : PMF Bool :=
  PMF.ofFintype (fun b => (wt v g b : ℝ≥0∞) / 4) (by
    rw [Fintype.sum_bool, ENNReal.div_add_div_same, ← Nat.cast_add]
    simp only [wt, if_true, Bool.false_eq_true, if_false]
    rw [Nat.add_sub_cancel' (cnt_le v g)]
    exact ENNReal.div_self (by norm_num) (by norm_num))

/-- The parents' values, as a function on all vertices. -/
def getPa {v : Fin 5} (pa : {w // w ∈ g4G.parents v} → Bool) (w : Fin 5) : Bool :=
  if h : w ∈ g4G.parents v then pa ⟨w, h⟩ else false

/-- **The model**: `U₁`, `U₂` fair coins; `Z`, `C`, `Y` equal `U₁`, `U₁ xor U₂`, `U₂` with
probability `3/4`. -/
noncomputable def g4M : g4G.CausalModel (fun _ => Bool) where
  fin _ := inferInstance
  deq _ := inferInstance
  kernel v pa := quarter v (getPa pa)

/-! ## Marginals as counts -/

/-- The weight of a full assignment, in units of `1/1024`. -/
def W (f : Fin 5 → Bool) : ℕ := ∏ v, wt v (fun w => if w ∈ g4G.parents v then f w else false) (f v)

/-- The weight of the assignments that agree with `a` on `S`, in units of `1/1024`. -/
def N (S : Finset (Fin 5)) (a : Fin 5 → Bool) : ℕ :=
  ∑ f : Fin 5 → Bool, if ∀ v ∈ S, f v = a v then W f else 0

/-- An assignment of `S`, read from a function on all vertices. -/
def asg (S : Finset (Fin 5)) (a : Fin 5 → Bool) : Assignment (α := fun _ : Fin 5 => Bool) S :=
  fun v => a v.1

/-- A function on all vertices, read from an assignment of `S`. -/
def ext {S : Finset (Fin 5)} (a : Assignment (α := fun _ : Fin 5 => Bool) S) (v : Fin 5) : Bool :=
  if h : v ∈ S then a ⟨v, h⟩ else false

theorem kernel_apply (v : Fin 5) (f : Fin 5 → Bool) :
    g4M.kernel v (fun u => f u.1) (f v) =
      (wt v (fun w => if w ∈ g4G.parents v then f w else false) (f v) : ℝ≥0∞) / 4 := by
  have e : getPa (fun u : {u // u ∈ g4G.parents v} => f u.1) =
      fun w => if w ∈ g4G.parents v then f w else false := by
    funext w
    unfold getPa
    split_ifs <;> rfl
  simp only [g4M, quarter, PMF.ofFintype_apply, e]

instance : Fintype (Assignment (α := fun _ : Fin 5 => Bool) (Finset.univ : Finset (Fin 5))) :=
  inferInstanceAs (Fintype ({v // v ∈ (Finset.univ : Finset (Fin 5))} → Bool))

/-- **Every marginal is a count over `1024`.** -/
theorem marginal_eq_count (S : Finset (Fin 5)) (a : Assignment (α := fun _ : Fin 5 => Bool) S) :
    g4M.marginal S a = (N S (ext a) : ℝ≥0∞) / 1024 := by
  let e : (Fin 5 → Bool) ≃ Assignment (α := fun _ : Fin 5 => Bool) (Finset.univ : Finset (Fin 5)) :=
    { toFun := fun f v => f v.1
      invFun := fun t v => t ⟨v, Finset.mem_univ v⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [marginal, PMF.map_apply, tsum_fintype, ← e.sum_comp]
  simp only [N, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun f _ => ?_
  have hc : (a = Assignment.restrict (Finset.subset_univ S) (e f)) ↔ ∀ v ∈ S, f v = ext a v := by
    constructor
    · rintro rfl v hv
      simp [ext, hv, e, Assignment.restrict]
    · intro h
      funext v
      have := h v.1 v.2
      simp only [ext, dif_pos v.2] at this
      exact this.symm
  by_cases h : ∀ v ∈ S, f v = ext a v
  · rw [if_pos (hc.mpr h), if_pos h, fullJoint_apply_prod]
    simp only [W, Nat.cast_prod]
    have hk : ∀ v, kfac g4M Finset.univ (e f) v =
        (wt v (fun w => if w ∈ g4G.parents v then f w else false) (f v) : ℝ≥0∞) * 4⁻¹ := by
      intro v
      rw [kfac_of_mem _ _ _ _ (Finset.mem_univ _) (Finset.subset_univ _), ← div_eq_mul_inv,
        ← kernel_apply]
      rfl
    rw [Finset.prod_congr rfl fun v _ => hk v, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    congr 1
    rw [← ENNReal.inv_pow]
    norm_num
  · rw [if_neg (fun h' => h (hc.mp h')), if_neg h, zero_mul]

/-! ## The witness -/

/-- **The observed law is positive.** -/
theorem g4_positive : ∀ a : Assignment (α := fun _ : Fin 5 => Bool) ({0, 1, 2} : Finset (Fin 5)),
    g4M.marginal {0, 1, 2} a ≠ 0 := by
  intro a
  rw [marginal_eq_count]
  have hN : ∀ g : Fin 5 → Bool, 0 < N {0, 1, 2} g := by decide
  exact ENNReal.div_ne_zero.mpr ⟨by exact_mod_cast (hN _).ne', by norm_num⟩

theorem count_div (a b : ℕ) :
    ((a : ℝ≥0∞) / 1024) / ((b : ℝ≥0∞) / 1024) = (a : ℝ≥0∞) / b := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
    ENNReal.mul_inv (Or.inr (by norm_num)) (Or.inl (by simp)), inv_inv]
  calc (a : ℝ≥0∞) * 1024⁻¹ * ((b : ℝ≥0∞)⁻¹ * 1024)
      = a * (b : ℝ≥0∞)⁻¹ * (1024⁻¹ * 1024) := by ring
    _ = a * (b : ℝ≥0∞)⁻¹ := by rw [ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]

/-- **The values**: `P(Y = 0 | Z = 0, C = 0) = 9/16` and `P(Y = 0 | C = 0) = 1/2`. -/
theorem g4_values :
    g4M.marginal {0, 1, 2} (asg _ fun _ => false) / g4M.marginal {0, 1} (asg _ fun _ => false)
      = 9 / 16 ∧
    g4M.marginal {1, 2} (asg _ fun _ => false) / g4M.marginal {1} (asg _ fun _ => false)
      = 1 / 2 := by
  simp only [marginal_eq_count]
  have h1 : N {0, 1, 2} (ext (asg {0, 1, 2} fun _ => false)) = 144 := by decide
  have h2 : N {0, 1} (ext (asg {0, 1} fun _ => false)) = 256 := by decide
  have h3 : N {1, 2} (ext (asg {1, 2} fun _ => false)) = 256 := by decide
  have h4 : N {1} (ext (asg {1} fun _ => false)) = 512 := by decide
  rw [h1, h2, h3, h4, count_div, count_div]
  constructor <;>
  · rw [ENNReal.div_eq_div_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num

/-- **A witness for the suspected erratum G4**: line 4's test, as printed, holds, but
`P(y | z, c) ≠ P(y | c)` in a model with a positive observed law. -/
theorem g4_witness :
    g4G.DSeparated ∅ 2 0 ∧ ¬ g4G.DSeparated {1} 2 0 ∧
      (∀ a, g4M.marginal {0, 1, 2} a ≠ 0) ∧
      g4M.marginal {0, 1, 2} (asg _ fun _ => false) / g4M.marginal {0, 1} (asg _ fun _ => false) ≠
        g4M.marginal {1, 2} (asg _ fun _ => false) / g4M.marginal {1} (asg _ fun _ => false) := by
  refine ⟨g4_line4_test, g4_line4_test_cond, g4_positive, ?_⟩
  rw [g4_values.1, g4_values.2]
  intro h
  rw [ENNReal.div_eq_div_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)] at h
  norm_num at h

end Examples.IdcStarG4
