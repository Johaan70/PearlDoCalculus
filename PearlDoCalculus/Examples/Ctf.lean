/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.Ctf.Model
public import PearlDoCalculus.Ctf.Ancestral
public import PearlDoCalculus.Ctf.Check

/-!
# Sanity theorems of phase 4

`docs/design-phase4.md`. On graphs where the answer is known; they agree with
`verification/phase4_checks.py`.

* **Kernels do not determine counterfactuals** (check D1). On `X → Y` with Boolean values,
  the model `mA` has `Y = ε` and the model `mB` has `Y = X xor ε`, with `X` and `ε` fair
  coins. Their kernels are equal (`toCM_mA_eq_mB`): `Y` is a fair coin under either
  intervention. The probability of necessity and sufficiency `P(y_x, y'_{x'})`, here
  `P(Y_{X=1} = 1, Y_{X=0} = 0)`, is `0` in `mA` (`prob_mA_pns`) and positive in `mB`
  (`prob_mB_pns_ne_zero`): `kernels_not_determine`.
* **Minimization on G1's graph** (check D5a): `X = 0 → Z = 1 → Y = 2`, with a latent
  `U = 3` and `U → X`, `U → Y`. Under the intervention on `{X, Z}`, the ancestors of `Y` in
  `G_{X̄}` are `{Z, Y, U}` (`g1_ancCut`), so `Y_{x,z}` minimizes to `Y_z`: `X` is not an
  ancestor of `Y` once the edge into `Z` is cut.
* **The counterfactual check on small graphs**, by `decide`. On `X → Y`, the probability
  of necessity and sufficiency fails the check (`pns_check`; it is not identifiable,
  `kernels_not_determine`), and the effect of treatment on the treated
  `P(Y_x = y, X = x')` passes (`ett_check`, `ett_identifiable`). On the bow, `X → Y` with
  a latent common parent, the effect of treatment on the treated fails (`bow_ett_check`)
  and `P(Y_x = y)` passes, being itself a P\* term (`bow_eff_check`).
-/

@[expose] public section

namespace Examples.Ctf

open PearlDoCalculus PearlDoCalculus.Ctf PearlDoCalculus.DAG
open scoped ENNReal

/-! ## Kernels do not determine counterfactuals (D1) -/

/-- `X = 0 → Y = 1`. -/
def twoG : DAG (Fin 2) where
  edge a b := a = 0 ∧ b = 1
  decEdge := fun a b => inferInstanceAs (Decidable (a = 0 ∧ b = 1))
  rank v := v.val
  rank_strict_mono := by decide

/-- Boolean values everywhere. -/
abbrev B2 : Fin 2 → Type := fun _ => Bool

theorem zero_mem_parents_one : (0 : Fin 2) ∈ twoG.parents 1 :=
  mem_parents.mpr ⟨rfl, rfl⟩

/-- The only parent of `Y` is `X`. -/
theorem parent_one (u : {u // u ∈ twoG.parents 1}) : u.1 = 0 :=
  (mem_parents.mp u.2).1

/-- Some parent is `true`: for `Y` this is the value of `X`, for `X` it is `false`. -/
def parOr {v : Fin 2} (pa : PaVal twoG B2 v) : Bool := decide (∃ u, pa u = true)

/-- A fair coin. -/
noncomputable def coin : PMF Bool :=
  PMF.ofFintype (fun _ => (2 : ℝ≥0∞)⁻¹) (by rw [Fintype.sum_bool]; exact ENNReal.inv_two_add_inv_two)

theorem coin_apply (b : Bool) : coin b = (2 : ℝ≥0∞)⁻¹ := rfl

/-- Flipping a fair coin by a fixed bit leaves it fair. -/
theorem coin_map_xor (c : Bool) : coin.map (fun e => xor c e) = coin := by
  ext b
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  cases c <;> cases b <;> simp [coin_apply]

/-- **Model A**: every vertex is a fair coin that ignores its parents, so `Y = ε`. -/
noncomputable def mA : SCM twoG B2 where
  resp _ := coin.map (fun e _ => e)

/-- **Model B**: every vertex is its parents' `or`, flipped by a fair coin, so `X = ε_X`
and `Y = X xor ε_Y`. -/
noncomputable def mB : SCM twoG B2 where
  resp _ := coin.map (fun e pa => xor (parOr pa) e)

/-- **The two models have the same kernels.** -/
theorem toCM_mA_eq_mB : mA.toCM = mB.toCM := by
  refine cm_ext ?_
  funext v pa
  change (coin.map _).map _ = (coin.map _).map _
  rw [PMF.map_comp, PMF.map_comp]
  change coin.map (fun e => e) = coin.map (fun e => xor (parOr pa) e)
  rw [coin_map_xor]
  exact PMF.map_id _

/-- The intervention `do(X = b)`. -/
def doX (b : Bool) : Interv B2 := fun v => if v = 0 then some b else none

/-- **The probability of necessity and sufficiency** `P(Y_{X=1} = 1, Y_{X=0} = 0)`. -/
def pns : List (Atom B2) := [⟨1, doX true, true⟩, ⟨1, doX false, false⟩]

/-- Under `do(X = b)`, the parent of `Y` has the value `b`. -/
theorem parOr_eval_doX (r : Profile twoG B2) (b : Bool) :
    parOr (fun u : {u // u ∈ twoG.parents 1} => eval r (doX b) u.1) = b := by
  have e : ∀ u : {u // u ∈ twoG.parents 1}, eval r (doX b) u.1 = b := fun u =>
    eval_of_some r (by rw [parent_one u]; simp [doX])
  simp only [parOr, e]
  cases b
  · simp
  · exact decide_eq_true ⟨⟨0, zero_mem_parents_one⟩, rfl⟩

theorem doX_one (b : Bool) : doX b 1 = none := by simp [doX]

/-- In model A, `Y` does not respond to `X`: the probability of necessity and sufficiency
is `0`. -/
theorem prob_mA_pns : prob mA pns = 0 := by
  refine ENNReal.tsum_eq_zero.mpr fun r => ?_
  by_cases h : Holds r pns
  · rw [if_pos h]
    refine Finset.prod_eq_zero (Finset.mem_univ 1) ?_
    by_contra hne
    have hs : r 1 ∈ (mA.resp 1).support := (PMF.mem_support_iff _ _).mpr hne
    rw [show mA.resp 1 = coin.map (fun e _ => e) from rfl, PMF.support_map] at hs
    obtain ⟨e, -, he⟩ := hs
    have key : ∀ b, eval r (doX b) 1 = e := fun b => by
      rw [eval_of_none r (doX_one b), ← he]
    have h1 : eval r (doX true) 1 = true := h _ List.mem_cons_self
    have h2 : eval r (doX false) 1 = false :=
      h _ (List.mem_cons_of_mem _ List.mem_cons_self)
    rw [key] at h1 h2
    exact absurd (h1.symm.trans h2) (by decide)
  · rw [if_neg h]

/-- In model B, `Y` follows `X` in the unit with `ε = false` everywhere, which has positive
weight: the probability of necessity and sufficiency is positive. -/
theorem prob_mB_pns_ne_zero : prob mB pns ≠ 0 := by
  let r₀ : Profile twoG B2 := fun _ pa => xor (parOr pa) false
  have hw : weight mB r₀ ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun v _ => (PMF.mem_support_iff _ _).mp ?_
    rw [show mB.resp v = coin.map (fun e pa => xor (parOr pa) e) from rfl, PMF.support_map]
    exact ⟨false, (PMF.mem_support_iff _ _).mpr (by simp [coin_apply]), rfl⟩
  have hev : ∀ b, eval r₀ (doX b) 1 = b := fun b => by
    rw [eval_of_none r₀ (doX_one b)]
    change xor (parOr _) false = b
    rw [parOr_eval_doX]
    cases b <;> rfl
  have hh : Holds r₀ pns := by
    intro e he
    simp only [pns, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact hev true
    · exact hev false
  have hle : weight mB r₀ ≤ prob mB pns := by
    classical
    have := ENNReal.le_tsum (f := fun r => if Holds r pns then weight mB r else 0) r₀
    simp only [if_pos hh] at this
    exact this
  exact ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr hw) hle)

/-- **Kernels do not determine counterfactuals** (`docs/design-phase4.md`, D1). -/
theorem kernels_not_determine :
    ∃ M₁ M₂ : SCM twoG B2, M₁.toCM = M₂.toCM ∧ prob M₁ pns ≠ prob M₂ pns :=
  ⟨mA, mB, toCM_mA_eq_mB, by rw [prob_mA_pns]; exact (prob_mB_pns_ne_zero).symm⟩

/-! ## Minimization on G1's graph (D5a) -/

/-- `X = 0 → Z = 1 → Y = 2`, `U = 3 → X`, `U → Y`. -/
def g1G : DAG (Fin 4) where
  edge a b := (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 3 ∧ b = 0) ∨ (a = 3 ∧ b = 2)
  decEdge := fun a b => inferInstanceAs
    (Decidable ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 3 ∧ b = 0) ∨ (a = 3 ∧ b = 2)))
  rank := ![1, 2, 3, 0]
  rank_strict_mono := by decide

/-- **Minimization on G1's graph**: under an intervention on `{X, Z}`, the ancestors of
`Y` in `G_{X̄}` are `{Z, Y, U}`; `X` is not among them. -/
theorem g1_ancCut : ancCut g1G {0, 1} 2 = {1, 2, 3} := by decide

/-! ## The counterfactual check on small graphs -/

/-- The symbolic intervention `do(X = c)`, `X = 0`. -/
def sx {n : ℕ} (c : ℕ) : SInterv (Fin (n + 1)) := fun v => if v = 0 then some c else none

/-- No intervention. -/
def snone {n : ℕ} : SInterv (Fin n) := fun _ => none

/-- `P(Y_{x₁} = y₁, Y_{x₀} = y₀)`, with distinct labels. -/
def pnsQ : SQuery (Fin 2) := [⟨1, sx 1, 1⟩, ⟨1, sx 0, 0⟩]

/-- `P(Y_{x₁} = y₁, X = x₀)`. -/
def ettQ : SQuery (Fin 2) := [⟨1, sx 1, 1⟩, ⟨0, snone, 0⟩]

theorem pns_check : ctfCheck twoG ∅ pnsQ = false := by decide

theorem ett_check : ctfCheck twoG ∅ ettQ = true := by decide

/-- **The effect of treatment on the treated is identifiable** without confounding. -/
theorem ett_identifiable (β : Fin 2 → Type) [∀ v, Fintype (β v)] [∀ v, DecidableEq (β v)] :
    CtfIdentifiable twoG ∅ β ettQ :=
  ctfCheck_sound (by simp) (by simp [SQuery.Observed]) ett_check β

/-- The bow: `X = 0 → Y = 1`, with a latent `U = 2` and `U → X`, `U → Y`. -/
def bowG : DAG (Fin 3) where
  edge a b := (a = 0 ∧ b = 1) ∨ (a = 2 ∧ b = 0) ∨ (a = 2 ∧ b = 1)
  decEdge := fun a b => inferInstanceAs (Decidable ((a = 0 ∧ b = 1) ∨ (a = 2 ∧ b = 0) ∨ (a = 2 ∧ b = 1)))
  rank := ![1, 2, 0]
  rank_strict_mono := by decide

theorem bow_ett_check : ctfCheck bowG {2} [⟨1, sx 1, 1⟩, ⟨0, snone, 0⟩] = false := by decide

theorem bow_eff_check : ctfCheck bowG {2} [⟨1, sx 1, 1⟩] = true := by decide

end Examples.Ctf
