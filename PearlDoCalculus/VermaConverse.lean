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
`vG'` (`implied_dsep`) and holds in every model on `vG'`. The model `M'`: `u`, `a`, `b`, `c`
are fair coins that ignore their parents, and `d = a` with probability `3/4`.

**The violation.** `vermaL P` is the Verma functional `P(a,b,c,d) P(a,b) / (P(a,b,c) P(a))`
of a law `P` on the observed vertices; `Verma.vermaF M` is `vermaL` of the observed law of
`M` (`vermaF_eq_vermaL`). The proof of `Verma.verma_identify` works on `vG'` unchanged, so
for positive laws `vermaL` is the factor `Q[{u, b, d}]` on `vG'` too (`vermaL_eq_Q`). For
`M'` that factor is `q(d | a) / 2` (`Q_M'`), so the Verma sum over `b` is `q(d | a)`
(`vermaSum_M'`): `3/4` when `d = a` and `1/4` otherwise. All values are computed in
`ENNReal` from the kernels, with `2⁻¹ + 2⁻¹ = 1` and `3/4 + 1/4 = 1`. As a check of the
arithmetic, the model `M0` on `vG` itself, all fair coins, has the Verma sum `1/2` for every
`a` (`vermaSum_M0`).

**A latent of any type.** The value types `vα β` give the latent `u` the type `β` and the
observed vertices `Bool`; `obsLaw M` is the observed law of a model with them, transported
to Boolean assignments by `castE`. The Verma functional and the Verma sum commute with the
transport (`vermaL_castE`, `vermaSum_castE`), so the argument of the Boolean case
(`M'_not_vG`) applies to every `β`.

**Main results.** `verma_converse`: the law of `M'` is positive, satisfies every implied
independence, violates the constraint, and so is the observed law of no model on the Verma
graph, whatever the type of the latent. `verma_converse_bool` is the case of Boolean
values throughout.
-/

@[expose] public section

open PearlDoCalculus DAG DAG.CausalModel Identification Identification.CFactor

open scoped ENNReal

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
    (Finset.disjoint_left.mp hYZ hy)).mp ⟨by simpa [eq_comm] using hx0,
      by simpa [eq_comm] using hy0, hZ,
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

/-! ## The Verma functional of an observed law -/

section functional

variable {α : Fin 5 → Type*}

/-- **The Verma functional of a law `P` on the observed vertices**: the formula of
`Verma.vermaF`, `P(a,b,c,d) P(a,b) / (P(a,b,c) P(a))`, with the marginals taken from `P`. -/
noncomputable def vermaL (P : PMF (Assignment (α := α) ({0} : Finset (Fin 5))ᶜ))
    (a : Assignment (α := α) ({0} : Finset (Fin 5))ᶜ) : ENNReal :=
  (P.map (Assignment.restrict (compl_inter_subset_compl {0} Finset.univ)))
        (a.restrict (compl_inter_subset_compl {0} Finset.univ)) *
      (P.map (Assignment.restrict (compl_inter_subset_compl {0} {0, 1, 2})))
        (a.restrict (compl_inter_subset_compl {0} {0, 1, 2})) /
    ((P.map (Assignment.restrict (compl_inter_subset_compl {0} {0, 1, 2, 3})))
        (a.restrict (compl_inter_subset_compl {0} {0, 1, 2, 3})) *
      (P.map (Assignment.restrict (compl_inter_subset_compl {0} {1})))
        (a.restrict (compl_inter_subset_compl {0} {1})))

/-- **`vermaF` depends on the model only through its observed law.** -/
theorem vermaF_eq_vermaL [∀ v, Nonempty (α v)] (M : Verma.vG.CausalModel α) :
    Verma.vermaF M = vermaL (M.marginal ({0} : Finset (Fin 5))ᶜ) := by
  funext a
  simp only [vermaL, marginal_restrict]
  rfl

variable [∀ v, Nonempty (α v)]

/-- `Verma.verma_identify` on `vG'`: the extra edge `a → d` changes none of the ancestral
sets the proof uses. -/
theorem vG'_identify (M : vG'.CausalModel α)
    (a : Assignment (α := α) ({0} : Finset (Fin 5))ᶜ) :
    M.marginal (({0} : Finset (Fin 5))ᶜ ∩ {0, 1, 2, 3})
          (a.restrict (compl_inter_subset_compl {0} {0, 1, 2, 3})) *
        M.marginal (({0} : Finset (Fin 5))ᶜ ∩ {1}) (a.restrict (compl_inter_subset_compl {0} {1})) *
        Q M {0} {0, 2, 4} a =
      M.marginal (({0} : Finset (Fin 5))ᶜ ∩ Finset.univ)
          (a.restrict (compl_inter_subset_compl {0} Finset.univ)) *
        M.marginal (({0} : Finset (Fin 5))ᶜ ∩ {0, 1, 2})
          (a.restrict (compl_inter_subset_compl {0} {0, 1, 2})) := by
  have hT : ∀ u ∈ ({0} : Finset (Fin 5)), ∀ v, vG'.edge u v →
      (u ∈ ({0, 2, 4} : Finset (Fin 5)) ↔ v ∈ ({0, 2, 4} : Finset (Fin 5))) := by decide
  have E1 := anc_factor M {0} {0, 1, 2} {0, 2, 4} (by decide) hT a
  have E2 := anc_factor M {0} {0, 1, 2, 3} {0, 2, 4} (by decide) hT a
  have E3 := anc_factor M {0} {1} {0, 2, 4} (by decide) hT a
  have E4 := anc_factor M {0} Finset.univ {0, 2, 4} (by decide) hT a
  rw [show ({0, 1, 2} ∩ {0, 2, 4} : Finset (Fin 5)) = {0, 2} by decide,
    show ({0, 1, 2} ∩ ({0, 2, 4} : Finset (Fin 5))ᶜ : Finset (Fin 5)) = {1} by decide] at E1
  rw [show ({0, 1, 2, 3} ∩ {0, 2, 4} : Finset (Fin 5)) = {0, 2} by decide,
    show ({0, 1, 2, 3} ∩ ({0, 2, 4} : Finset (Fin 5))ᶜ : Finset (Fin 5)) = {1, 3} by decide] at E2
  rw [show ({1} ∩ {0, 2, 4} : Finset (Fin 5)) = ∅ by decide, Q_empty,
    show ({1} ∩ ({0, 2, 4} : Finset (Fin 5))ᶜ : Finset (Fin 5)) = {1} by decide] at E3
  rw [show (Finset.univ ∩ ({0, 2, 4} : Finset (Fin 5))ᶜ : Finset (Fin 5)) = {1, 3} by decide,
    show (Finset.univ ∩ {0, 2, 4} : Finset (Fin 5)) = {0, 2, 4} by decide] at E4
  rw [E1, E2, E3, E4]
  ring

/-- On `vG'` too, with positive `P`, the Verma functional is the factor `Q[{u, b, d}]`. -/
theorem vermaL_eq_Q (M : vG'.CausalModel α)
    (hpos : ∀ b, M.marginal ({0} : Finset (Fin 5))ᶜ b ≠ 0)
    (a : Assignment (α := α) ({0} : Finset (Fin 5))ᶜ) :
    vermaL (M.marginal ({0} : Finset (Fin 5))ᶜ) a = Q M {0} {0, 2, 4} a := by
  simp only [vermaL, marginal_restrict]
  have h1 := marginal_restrict_ne_zero M (compl_inter_subset_compl {0} {0, 1, 2, 3}) a (hpos a)
  have h2 := marginal_restrict_ne_zero M (compl_inter_subset_compl {0} {1}) a (hpos a)
  symm
  rw [ENNReal.eq_div_iff (mul_ne_zero h1 h2)
    (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
  exact vG'_identify M a

end functional

/-! ## The model on `vG'` -/

/-- `3/4 + 1/4 = 1`. -/
lemma three_quarters_add : (3 / 4 : ℝ≥0∞) + 1 / 4 = 1 := by
  rw [ENNReal.div_add_div_same, show (3 : ℝ≥0∞) + 1 = 4 by norm_num]
  exact ENNReal.div_self (by norm_num) (by norm_num)

/-- A fair coin. -/
noncomputable def coin : PMF Bool :=
  PMF.ofFintype (fun _ => 2⁻¹) (by rw [Fintype.sum_bool]; exact ENNReal.inv_two_add_inv_two)

/-- The kernel of `d`: `d = a` with probability `3/4`. -/
noncomputable def dKernel (x : Bool) : PMF Bool :=
  PMF.ofFintype (fun d => if d = x then 3 / 4 else 1 / 4) (by
    rw [Fintype.sum_bool]
    cases x
    · simp only [Bool.true_eq_false, if_false, if_true]
      rw [add_comm]
      exact three_quarters_add
    · simp only [Bool.false_eq_true, if_false, if_true]
      exact three_quarters_add)

/-- **The model**: `u`, `a`, `b`, `c` are fair coins that ignore their parents, and
`d = a` with probability `3/4`, whatever `u` and `c` are. -/
noncomputable def M' : vG'.CausalModel (fun _ => Bool) where
  fin := fun _ => inferInstance
  deq := fun _ => inferInstance
  kernel v par := if h : v = 4 ∧ (1 : Fin 5) ∈ vG'.parents v then dKernel (par ⟨1, h.2⟩)
    else coin

/-- The probability of `d` given `a`. -/
noncomputable def qd (a : Assignment (α := fun _ : Fin 5 => Bool) ({0} : Finset (Fin 5))ᶜ) :
    ℝ≥0∞ :=
  if a ⟨4, by decide⟩ = a ⟨1, by decide⟩ then 3 / 4 else 1 / 4

/-- The kernel factors of `M'`. -/
lemma kfac_M' (u : Assignment (α := fun _ : Fin 5 => Bool) (Finset.univ : Finset (Fin 5)))
    (v : Fin 5) :
    kfac M' Finset.univ u v = if v = 4 then
      (if u ⟨4, Finset.mem_univ _⟩ = u ⟨1, Finset.mem_univ _⟩ then 3 / 4 else 1 / 4)
      else 2⁻¹ := by
  rw [kfac_univ]
  by_cases hv : v = 4
  · subst hv
    show (if h : (4 : Fin 5) = 4 ∧ (1 : Fin 5) ∈ vG'.parents 4 then dKernel _ else coin) _ = _
    rw [dif_pos ⟨rfl, by decide⟩, if_pos rfl]
    rfl
  · show (if h : v = 4 ∧ (1 : Fin 5) ∈ vG'.parents v then dKernel _ else coin) _ = _
    rw [dif_neg (fun h => hv h.1), if_neg hv]
    rfl

/-- Every kernel factor of `M'` is positive. -/
lemma kfac_M'_ne_zero (u : Assignment (α := fun _ : Fin 5 => Bool) (Finset.univ : Finset (Fin 5)))
    (v : Fin 5) : kfac M' Finset.univ u v ≠ 0 := by
  rw [kfac_M']
  split_ifs <;> simp

/-- **`M'` is positive** on the observed vertices. -/
theorem M'_pos (b : Assignment (α := fun _ : Fin 5 => Bool) ({0} : Finset (Fin 5))ᶜ) :
    M'.marginal ({0} : Finset (Fin 5))ᶜ b ≠ 0 :=
  marginal_ne_zero_of_kfac_ne_zero M' _ b
    (fun v => if h : v.1 ∈ ({0} : Finset (Fin 5))ᶜ then b ⟨v.1, h⟩ else false)
    (funext fun v => dif_pos v.2) (kfac_M'_ne_zero _)

/-- A sum over the assignments of a one-vertex set of Bools is twice the summand, when it
is constant. -/
lemma tsum_const_one {S : Finset (Fin 5)} (hS : S.card = 1) (c : ℝ≥0∞) :
    ∑' _ : Assignment (α := fun _ : Fin 5 => Bool) S, c = 2 * c := by
  show ∑' _ : (∀ v : {v // v ∈ S}, Bool), c = 2 * c
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_pi]
  simp [hS, nsmul_eq_mul]

/-- **`Q[{u, b, d}]` of `M'`** is `P(b) q(d | a) = q(d | a) / 2`. -/
theorem Q_M' (a : Assignment (α := fun _ : Fin 5 => Bool) ({0} : Finset (Fin 5))ᶜ) :
    Q M' {0} {0, 2, 4} a = 2⁻¹ * qd a := by
  unfold Q
  have hterm : ∀ w, ∏ v ∈ ({0, 2, 4} : Finset (Fin 5)),
      kfac M' Finset.univ (fill {0} {0, 2, 4} a w) v = 2⁻¹ * (2⁻¹ * qd a) := by
    intro w
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
      kfac_M', kfac_M', kfac_M']
    simp [fill, qd]
  simp_rw [hterm]
  rw [tsum_const_one (by decide), ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num)
    (by norm_num), one_mul]

/-- The `b`-sets of the Verma sum: `({0, 2, 4} ∩ {0, 4}ᶜ) \ {0}`, that is, `{b}`. -/
abbrev bSet : Finset (Fin 5) := ({0, 2, 4} ∩ ({0, 4} : Finset (Fin 5))ᶜ) \ {0}

/-- **The Verma sum of `M'`** is `q(d | a)`, which depends on `a`. -/
theorem vermaSum_M' (a : Assignment (α := fun _ : Fin 5 => Bool) ({0} : Finset (Fin 5))ᶜ) :
    ∑' x' : Assignment (α := fun _ : Fin 5 => Bool) bSet,
        vermaL (M'.marginal {0}ᶜ) (updX {0} bSet a x') = qd a := by
  have hq : ∀ x', qd (updX {0} bSet a x') = qd a := fun x' => by
    simp [qd, updX]
  simp_rw [vermaL_eq_Q M' M'_pos, Q_M', hq]
  rw [tsum_const_one (by decide), ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num)
    (by norm_num), one_mul]

/-! ## Sanity: a model on the Verma graph itself -/

/-- The model on `vG` whose kernels are all fair coins: `d` ignores `a`, as it must. -/
noncomputable def M0 : Verma.vG.CausalModel (fun _ => Bool) where
  fin := fun _ => inferInstance
  deq := fun _ => inferInstance
  kernel _ _ := coin

/-- **The arithmetic against the theorem**: the Verma sum of `M0` is `1/2` for every `a`,
as `Verma.verma_constraint` says it must not depend on `a`. -/
theorem vermaSum_M0 (a : Assignment (α := fun _ : Fin 5 => Bool) ({0} : Finset (Fin 5))ᶜ) :
    ∑' x' : Assignment (α := fun _ : Fin 5 => Bool) bSet,
        Verma.vermaF M0 (updX {0} bSet a x') = 2⁻¹ := by
  have hk : ∀ u v, kfac M0 Finset.univ u v = 2⁻¹ := fun u v => by
    rw [kfac_univ]
    rfl
  have hpos : ∀ b, M0.marginal ({0} : Finset (Fin 5))ᶜ b ≠ 0 := fun b =>
    marginal_ne_zero_of_kfac_ne_zero M0 _ b
      (fun v => if h : v.1 ∈ ({0} : Finset (Fin 5))ᶜ then b ⟨v.1, h⟩ else false)
      (funext fun v => dif_pos v.2) (fun u => by rw [hk]; simp)
  have hQ : ∀ a', Q M0 {0} {0, 2, 4} a' = 2⁻¹ * 2⁻¹ := fun a' => by
    unfold Q
    simp_rw [hk, Finset.prod_const]
    rw [tsum_const_one (by decide), show ({0, 2, 4} : Finset (Fin 5)).card = 3 by decide,
      pow_succ, pow_succ, pow_one, ← mul_assoc, ← mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  simp_rw [Verma.vermaF_eq_Q M0 hpos, hQ]
  rw [tsum_const_one (by decide), ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num)
    (by norm_num), one_mul]

/-- `3/4 ≠ 1/4`. -/
lemma three_quarters_ne : (3 / 4 : ℝ≥0∞) ≠ 1 / 4 := by
  intro h
  have := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_div, ENNReal.toReal_div] at this
  norm_num at this

/-- The assignment with all observed values `false`. -/
def aF : Assignment (α := fun _ : Fin 5 => Bool) ({0} : Finset (Fin 5))ᶜ := fun _ => false

/-- The assignment with `a = true` and the other observed values `false`. -/
def aT : Assignment (α := fun _ : Fin 5 => Bool) ({0} : Finset (Fin 5))ᶜ :=
  fun v => decide (v.1 = 1)

/-- **`M'` violates the Verma constraint**: `aF` and `aT` agree on `c` and `d`, and the
Verma sums are `3/4` and `1/4`. -/
theorem vermaSum_M'_ne :
    ∑' x' : Assignment (α := fun _ : Fin 5 => Bool) bSet,
        vermaL (M'.marginal {0}ᶜ) (updX {0} bSet aF x') ≠
      ∑' x' : Assignment (α := fun _ : Fin 5 => Bool) bSet,
        vermaL (M'.marginal {0}ᶜ) (updX {0} bSet aT x') := by
  rw [vermaSum_M', vermaSum_M']
  simpa [qd, aF, aT] using three_quarters_ne

/-- **`M'` satisfies every independence the Verma ADMG implies.** -/
theorem M'_condIndep (X Y Z : Finset (Fin 5)) (h : Implied X Y Z) : M'.CondIndep X Y Z :=
  SetSound.dsep_sound_set M' X Y Z h.2.2.2.1 h.2.2.2.2.1 (implied_dsep h)

/-- **No model on the Verma graph with the same value types has the law of `M'`**: it
would satisfy the constraint (`Verma.verma_constraint`), and `M'` does not. -/
theorem M'_not_vG {α : Fin 5 → Type*} (M : Verma.vG.CausalModel α)
    (e : Assignment (α := α) ({0} : Finset (Fin 5))ᶜ ≃
      Assignment (α := fun _ : Fin 5 => Bool) ({0} : Finset (Fin 5))ᶜ)
    (hpos : ∀ b, M.marginal ({0} : Finset (Fin 5))ᶜ b ≠ 0)
    (hsum : ∀ a, ∑' x' : Assignment (α := α) bSet,
        vermaL (M.marginal {0}ᶜ) (updX {0} bSet (e.symm a) x') =
      ∑' x' : Assignment (α := fun _ : Fin 5 => Bool) bSet,
        vermaL (M'.marginal {0}ᶜ) (updX {0} bSet a x'))
    (h3 : e.symm aF ⟨3, by decide⟩ = e.symm aT ⟨3, by decide⟩)
    (h4 : e.symm aF ⟨4, by decide⟩ = e.symm aT ⟨4, by decide⟩) : False := by
  have : ∀ v, Nonempty (α v) := DSepSound.nonempty_of_model M
  have hc := Verma.verma_constraint M hpos (e.symm aF) (e.symm aT) h3 h4
  rw [vermaF_eq_vermaL M, hsum, hsum] at hc
  exact vermaSum_M'_ne hc

-- In a module, Lean lifts the `by decide` proofs of a statement into auxiliary lemmas and
-- shares them between declarations, so `#check` would print this statement with the names
-- of proofs lifted from earlier declarations (`M'_not_vG._proof_1`, `qd._proof_1`), even
-- with `pp.proofs false`. This option keeps them inline, as in `Verma.lean`.
set_option backward.proofsInPublic true in
/-- **The Verma converse, with Boolean values.** A positive law, the observed law of a model
on `vG'`, that satisfies every independence the Verma ADMG implies, violates the Verma
constraint, and so is the observed law of no model on the Verma graph with Boolean
values. -/
theorem verma_converse_bool :
    ∃ M' : vG'.CausalModel (fun _ => Bool),
      (∀ b, M'.marginal ({0} : Finset (Fin 5))ᶜ b ≠ 0) ∧
      (∀ X Y Z, Implied X Y Z → M'.CondIndep X Y Z) ∧
      (∃ a a' : Assignment (α := fun _ : Fin 5 => Bool) ({0} : Finset (Fin 5))ᶜ,
        a ⟨3, by decide⟩ = a' ⟨3, by decide⟩ ∧ a ⟨4, by decide⟩ = a' ⟨4, by decide⟩ ∧
        ∑' x' : Assignment (α := fun _ : Fin 5 => Bool)
            (({0, 2, 4} ∩ ({0, 4} : Finset (Fin 5))ᶜ) \ {0}),
            vermaL (M'.marginal {0}ᶜ) (updX {0} _ a x') ≠
          ∑' x' : Assignment (α := fun _ : Fin 5 => Bool)
            (({0, 2, 4} ∩ ({0, 4} : Finset (Fin 5))ᶜ) \ {0}),
            vermaL (M'.marginal {0}ᶜ) (updX {0} _ a' x')) ∧
      ∀ M : Verma.vG.CausalModel (fun _ => Bool),
        M.marginal ({0} : Finset (Fin 5))ᶜ ≠ M'.marginal ({0} : Finset (Fin 5))ᶜ := by
  refine ⟨M', M'_pos, M'_condIndep, ⟨aF, aT, rfl, rfl, vermaSum_M'_ne⟩, fun M hM => ?_⟩
  refine M'_not_vG M (Equiv.refl _) (fun b => ?_) (fun a => by rw [hM]; rfl) rfl rfl
  rw [hM]
  exact M'_pos b

/-! ## A latent of any type -/

section transport

universe u

variable {α α' : Fin 5 → Type u}

/-- Transport of assignments along value types that are equal on `S`. -/
def castE {S : Finset (Fin 5)} (h : ∀ v ∈ S, α v = α' v) :
    Assignment (α := α) S ≃ Assignment (α := α') S :=
  Equiv.piCongrRight fun v => Equiv.cast (h v.1 v.2)

/-- The inverse transport, at a vertex. -/
lemma castE_symm_apply {S : Finset (Fin 5)} (h : ∀ v ∈ S, α v = α' v)
    (a : Assignment (α := α') S) (v : {v // v ∈ S}) :
    (castE h).symm a v = cast (h v.1 v.2).symm (a v) :=
  rfl

/-- The law pushed along a bijection, at the image of a point, is the law at the point. -/
lemma map_equiv_apply {A B : Type*} (P : PMF A) (e : A ≃ B) (x : A) : (P.map e) (e x) = P x := by
  rw [PMF.map_apply, tsum_eq_single x]
  · simp
  · intro x' hx'
    rw [if_neg (fun h => hx' (e.injective h).symm)]

/-- Restriction commutes with the transport. -/
lemma map_restrict_castE {S T : Finset (Fin 5)} (hTS : T ⊆ S) (h : ∀ v ∈ S, α v = α' v)
    (P : PMF (Assignment (α := α) S)) (a : Assignment (α := α) S) :
    ((P.map (castE h)).map (Assignment.restrict hTS)) ((castE h a).restrict hTS) =
      (P.map (Assignment.restrict hTS)) (a.restrict hTS) := by
  rw [PMF.map_comp]
  have hc : Assignment.restrict hTS ∘ castE h =
      castE (fun v hv => h v (hTS hv)) ∘ Assignment.restrict hTS := rfl
  rw [hc, ← PMF.map_comp]
  exact map_equiv_apply _ (castE (fun v hv => h v (hTS hv))) (a.restrict hTS)

/-- **The Verma functional commutes with the transport.** -/
lemma vermaL_castE (h : ∀ v ∈ ({0} : Finset (Fin 5))ᶜ, α v = α' v)
    (P : PMF (Assignment (α := α) ({0} : Finset (Fin 5))ᶜ))
    (a : Assignment (α := α) ({0} : Finset (Fin 5))ᶜ) :
    vermaL (P.map (castE h)) (castE h a) = vermaL P a := by
  unfold vermaL
  rw [map_restrict_castE, map_restrict_castE, map_restrict_castE, map_restrict_castE]

/-- Overwriting commutes with the transport. -/
lemma castE_updX (h : ∀ v ∈ ({0} : Finset (Fin 5))ᶜ, α v = α' v) {X : Finset (Fin 5)}
    (hX : ∀ v ∈ X, α v = α' v) (a : Assignment (α := α) ({0} : Finset (Fin 5))ᶜ)
    (x' : Assignment (α := α) X) :
    castE h (updX {0} X a x') = updX {0} X (castE h a) (castE hX x') := by
  funext v
  show cast (h v.1 v.2) (updX {0} X a x' v) = updX {0} X (castE h a) (castE hX x') v
  unfold updX
  split_ifs <;> rfl

/-- **The Verma sum commutes with the transport.** -/
lemma vermaSum_castE (h : ∀ v ∈ ({0} : Finset (Fin 5))ᶜ, α v = α' v)
    (hb : ∀ v ∈ bSet, α v = α' v)
    (P : PMF (Assignment (α := α) ({0} : Finset (Fin 5))ᶜ))
    (a : Assignment (α := α) ({0} : Finset (Fin 5))ᶜ) :
    ∑' x' : Assignment (α := α) bSet, vermaL P (updX {0} bSet a x') =
      ∑' y' : Assignment (α := α') bSet,
        vermaL (P.map (castE h)) (updX {0} bSet (castE h a) y') := by
  rw [← (castE hb).tsum_eq]
  refine tsum_congr fun x' => ?_
  rw [← castE_updX h hb, vermaL_castE]

end transport

/-- **The value types for a latent of type `β`**: `β` at `u`, `Bool` at the observed
vertices. -/
def vα (β : Type) : Fin 5 → Type := fun v => if v = 0 then β else Bool

/-- The observed vertices take Boolean values. -/
lemma vα_obs (β : Type) : ∀ v ∈ ({0} : Finset (Fin 5))ᶜ, vα β v = Bool := fun v hv =>
  if_neg (by simpa using hv)

/-- **The observed law of a model with a latent of type `β`**, as a law on Boolean
assignments of the observed vertices. -/
noncomputable def obsLaw {β : Type} (M : Verma.vG.CausalModel (vα β)) :
    PMF (Assignment (α := fun _ : Fin 5 => Bool) ({0} : Finset (Fin 5))ᶜ) :=
  (M.marginal ({0} : Finset (Fin 5))ᶜ).map (castE (vα_obs β))

-- In a module, Lean lifts the `by decide` proofs of a statement into auxiliary lemmas and
-- shares them between declarations, so `#check` would print this statement with the names
-- of proofs lifted from earlier declarations (`M'_not_vG._proof_1`, `qd._proof_1`), even
-- with `pp.proofs false`. This option keeps them inline, as in `Verma.lean`.
set_option backward.proofsInPublic true in
/-- **The Verma converse.** A positive law on the four observed Boolean variables, the
observed law of a model on `vG'`, satisfies every conditional independence the Verma ADMG
implies (`Implied`, exactly the independences of all models on `vG`), and violates the Verma
constraint: its Verma sum differs for two assignments that agree on `c` and `d`. So it is
the observed law of no model on the Verma graph, whatever the type `β` of the latent `u`
(finite, since a model has finite value types): the constraint is not a consequence of
the independences. -/
theorem verma_converse :
    ∃ M' : vG'.CausalModel (fun _ => Bool),
      (∀ b, M'.marginal ({0} : Finset (Fin 5))ᶜ b ≠ 0) ∧
      (∀ X Y Z, Implied X Y Z → M'.CondIndep X Y Z) ∧
      (∃ a a' : Assignment (α := fun _ : Fin 5 => Bool) ({0} : Finset (Fin 5))ᶜ,
        a ⟨3, by decide⟩ = a' ⟨3, by decide⟩ ∧ a ⟨4, by decide⟩ = a' ⟨4, by decide⟩ ∧
        ∑' x' : Assignment (α := fun _ : Fin 5 => Bool)
            (({0, 2, 4} ∩ ({0, 4} : Finset (Fin 5))ᶜ) \ {0}),
            vermaL (M'.marginal {0}ᶜ) (updX {0} _ a x') ≠
          ∑' x' : Assignment (α := fun _ : Fin 5 => Bool)
            (({0, 2, 4} ∩ ({0, 4} : Finset (Fin 5))ᶜ) \ {0}),
            vermaL (M'.marginal {0}ᶜ) (updX {0} _ a' x')) ∧
      ∀ (β : Type) (M : Verma.vG.CausalModel (vα β)),
        obsLaw M ≠ M'.marginal ({0} : Finset (Fin 5))ᶜ := by
  refine ⟨M', M'_pos, M'_condIndep, ⟨aF, aT, rfl, rfl, vermaSum_M'_ne⟩, fun β M hM => ?_⟩
  have h0 : (0 : Fin 5) ∉ bSet := by decide
  have hb : ∀ v ∈ bSet, vα β v = Bool := fun v hv => vα_obs β v (by
    simp only [Finset.mem_compl, Finset.mem_singleton]
    rintro rfl
    exact h0 hv)
  have hM' : (M.marginal ({0} : Finset (Fin 5))ᶜ).map (castE (vα_obs β)) =
      M'.marginal ({0} : Finset (Fin 5))ᶜ := hM
  refine M'_not_vG M (castE (vα_obs β)) (fun b => ?_) (fun a => ?_)
    (by rw [castE_symm_apply, castE_symm_apply]; rfl)
    (by rw [castE_symm_apply, castE_symm_apply]; rfl)
  · have h1 := M'_pos (castE (vα_obs β) b)
    rwa [← hM', map_equiv_apply] at h1
  · rw [vermaSum_castE (vα_obs β) hb, Equiv.apply_symm_apply, hM']

end VermaConverse
