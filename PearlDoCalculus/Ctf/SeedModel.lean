/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.Ctf.Factor

/-!
# Models from seeds, noise bounds, and one world as response events (phase 4, unit M7b)

Tools for the countermodels of completeness (`docs/design-phase4.md`, "Completeness by
success bits"), independent of the query.

* **Seed models** (`seedSCM`): each vertex draws a seed from its own law, independently,
  and its response function is a fixed function of the seed. The probability of an event
  is a sum over the seeds (`pr_seedSCM`), so two such models can be compared by a
  bijection of the seeds.
* **Noise bounds**: if every response law of `M'` is at least `κ` times that of `M`, then
  `κⁿ P(E) ≤ P'(E) ≤ κⁿ P(E) + (1 - κⁿ)` (`pr_ge_of_resp_ge`, `pr_le_of_resp_ge`).
* **One world, vertex by vertex**: with root latents, the events `Y_x = y` on all observed
  vertices hold exactly when every observed vertex outside `X` answers `y` at the
  arguments read from `y` and from the latents (`holds_world_iff_resp`).

**Main results.** `seedSCM`, `unitOf`, `pr_seedSCM`, `pr_ge_of_resp_ge`,
`pr_le_of_resp_ge`, `argY`, `holds_world_iff_resp`, `marginal_eq_prob_world`.
-/

@[expose] public section

open PearlDoCalculus DAG DAG.CausalModel DoCalculus
open scoped ENNReal

namespace PearlDoCalculus.Ctf

variable {V : Type} [DecidableEq V] [Fintype V] {G : DAG V} {α : V → Type}
  [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)]

/-! ## Models from seeds -/

section Seed

variable {Ω : V → Type} [∀ v, Fintype (Ω v)]

/-- **A model from seeds**: the response function of `v` is `R v` of a seed drawn from
`μ v`. -/
noncomputable def seedSCM (μ : ∀ v, PMF (Ω v)) (R : ∀ v, Ω v → Resp G α v) : SCM G α :=
  ⟨fun v => (μ v).map (R v)⟩

/-- The unit of a family of seeds. -/
def unitOf (R : ∀ v, Ω v → Resp G α v) (s : ∀ v, Ω v) : Profile G α := fun v => R v (s v)

open Classical in
/-- **The probability of an event is a sum over the seeds.** -/
theorem pr_seedSCM (μ : ∀ v, PMF (Ω v)) (R : ∀ v, Ω v → Resp G α v) (E : Profile G α → Prop) :
    pr (seedSCM μ R) E = ∑ s : (∀ v, Ω v), if E (unitOf R s) then ∏ v, μ v (s v) else 0 := by
  rw [pr_eq_sum]
  have hw : ∀ r, weight (seedSCM μ R) r =
      ∑ s : (∀ v, Ω v), if r = unitOf R s then ∏ v, μ v (s v) else 0 := by
    intro r
    simp only [weight, seedSCM, PMF.map_apply, tsum_fintype]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases h : r = unitOf R s
    · rw [if_pos h]
      exact Finset.prod_congr rfl fun v _ => if_pos (congrFun h v)
    · rw [if_neg h]
      obtain ⟨v, hv⟩ : ∃ v, r v ≠ R v (s v) := by
        by_contra hc
        push Not at hc
        exact h (funext hc)
      exact Finset.prod_eq_zero (Finset.mem_univ v) (if_neg hv)
  simp only [hw]
  have : ∀ r : Profile G α, (if E r then ∑ s : (∀ v, Ω v),
      (if r = unitOf R s then ∏ v, μ v (s v) else 0) else 0) =
      ∑ s : (∀ v, Ω v), if r = unitOf R s then (if E (unitOf R s) then ∏ v, μ v (s v) else 0)
        else 0 := by
    intro r
    by_cases hE : E r
    · rw [if_pos hE]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases h : r = unitOf R s
      · rw [if_pos h, if_pos h, if_pos (h ▸ hE)]
      · rw [if_neg h, if_neg h]
    · rw [if_neg hE]
      refine (Finset.sum_eq_zero fun s _ => ?_).symm
      by_cases h : r = unitOf R s
      · rw [if_pos h, if_neg (h ▸ hE)]
      · rw [if_neg h]
  rw [Finset.sum_congr rfl fun r _ => this r, Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ => by rw [Finset.sum_ite_eq']; simp

open Classical in
/-- One family of seeds bounds the probability from below. -/
theorem le_pr_seedSCM (μ : ∀ v, PMF (Ω v)) (R : ∀ v, Ω v → Resp G α v) {E : Profile G α → Prop}
    (s : ∀ v, Ω v) (h : E (unitOf R s)) : ∏ v, μ v (s v) ≤ pr (seedSCM μ R) E := by
  rw [pr_seedSCM]
  refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun s : (∀ v, Ω v) =>
    if E (unitOf R s) then ∏ v, μ v (s v) else 0) (fun _ _ => bot_le) (Finset.mem_univ s))
  rw [if_pos h]

end Seed

/-! ## Noise bounds -/

section Bounds

variable {M M' : SCM G α} {κ : ℝ≥0∞}

omit [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)] in
theorem weight_ge_of_resp_ge (h : ∀ v f, κ * M.resp v f ≤ M'.resp v f) (r : Profile G α) :
    κ ^ Fintype.card V * weight M r ≤ weight M' r := by
  unfold weight
  rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod' fun v _ => h v (r v)

/-- **A lower bound** from response laws that are at least `κ` times another's. -/
theorem pr_ge_of_resp_ge (h : ∀ v f, κ * M.resp v f ≤ M'.resp v f) (E : Profile G α → Prop) :
    κ ^ Fintype.card V * pr M E ≤ pr M' E := by
  classical
  rw [pr_eq_sum, pr_eq_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ => ?_
  split_ifs
  · exact weight_ge_of_resp_ge h r
  · simp

/-- **An upper bound** from response laws that are at least `κ` times another's: the rest
of the mass is at most `1 - κⁿ`. -/
theorem pr_le_of_resp_ge (h : ∀ v f, κ * M.resp v f ≤ M'.resp v f) (E : Profile G α → Prop) :
    pr M' E ≤ κ ^ Fintype.card V * pr M E + (1 - κ ^ Fintype.card V) := by
  classical
  set c := κ ^ Fintype.card V
  set d : Profile G α → ℝ≥0∞ := fun r => weight M' r - c * weight M r
  have hw : ∀ r, weight M' r = c * weight M r + d r := fun r =>
    (add_tsub_cancel_of_le (weight_ge_of_resp_ge h r)).symm
  have hc : c ≤ 1 := by
    have h1 : c * ∑ r, weight M r ≤ ∑ r, weight M' r := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun r _ => weight_ge_of_resp_ge h r
    rwa [sum_weight, sum_weight, mul_one] at h1
  have hd : ∑ r, d r = 1 - c := by
    have h1 : c + ∑ r, d r = 1 := by
      rw [← sum_weight M', Finset.sum_congr rfl fun r _ => hw r, Finset.sum_add_distrib,
        ← Finset.mul_sum, sum_weight, mul_one]
    exact ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top ENNReal.one_ne_top hc)
      (by rw [add_comm]; exact h1)
  rw [pr_eq_sum, pr_eq_sum, Finset.mul_sum, ← hd]
  calc ∑ r, (if E r then weight M' r else 0)
      = ∑ r, ((if E r then c * weight M r else 0) + (if E r then d r else 0)) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        split_ifs
        · exact hw r
        · simp
    _ ≤ ∑ r, (c * (if E r then weight M r else 0)) + ∑ r, d r := by
        rw [Finset.sum_add_distrib]
        refine add_le_add (le_of_eq (Finset.sum_congr rfl fun r _ => ?_))
          (Finset.sum_le_sum fun r _ => ?_)
        · split_ifs <;> simp
        · split_ifs <;> simp

end Bounds

/-! ## One world, vertex by vertex -/

section World

variable {U : Finset V}

/-- The arguments of `W` read from `y` on the observed parents and from the unit on the
latent ones. -/
def argY (U : Finset V) (r : Profile G α) (y : Assignment (α := α) Uᶜ) (W : V) : PaVal G α W :=
  fun P => if h : P.1 ∈ U then eval r (fun _ => none) P.1 else y ⟨P.1, Finset.mem_compl.mpr h⟩

omit [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)] in
/-- **One world, vertex by vertex**: the events `Y_x = y` on the observed vertices hold
exactly when `y` agrees with `x` on `X` and every other observed vertex answers `y` at the
arguments read from `y` and the latents. -/
theorem holds_world_iff_resp (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u) {X : Finset V} (hX : X ⊆ Uᶜ)
    (x : Assignment (α := α) X) (y : Assignment (α := α) Uᶜ) (r : Profile G α) :
    Holds r (world x y) ↔ ∀ W (hW : W ∉ U),
      (∀ hWX : W ∈ X, x ⟨W, hWX⟩ = y ⟨W, Finset.mem_compl.mpr hW⟩) ∧
      (W ∉ X → r W (argY U r y W) = y ⟨W, Finset.mem_compl.mpr hW⟩) := by
  have hlat : ∀ P, P ∈ U → eval r (ofAssign x) P = eval r (fun _ => none) P := fun P hP =>
    eval_root r (hroot P hP)
      (by simp [ofAssign, show P ∉ X from fun h => Finset.mem_compl.mp (hX h) hP]) rfl
  rw [holds_world_iff]
  constructor
  · intro h W hW
    have hy : ∀ P (hP : P ∉ U), eval r (ofAssign x) P = y ⟨P, Finset.mem_compl.mpr hP⟩ :=
      fun P hP => congrFun h ⟨P, Finset.mem_compl.mpr hP⟩
    refine ⟨fun hWX => ?_, fun hWX => ?_⟩
    · rw [← hy W hW]
      exact (eval_of_some r (by simp [ofAssign, hWX])).symm
    · rw [← hy W hW, eval_of_none r (by simp [ofAssign, hWX])]
      congr 1
      funext P
      unfold argY
      split_ifs with hP
      · exact (hlat P.1 hP).symm
      · exact (hy P.1 hP).symm
  · intro h
    have key : ∀ n, ∀ W (hW : W ∉ U), G.rank W = n →
        eval r (ofAssign x) W = y ⟨W, Finset.mem_compl.mpr hW⟩ := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro W hW hn
        by_cases hWX : W ∈ X
        · rw [eval_of_some r (show ofAssign x W = some (x ⟨W, hWX⟩) by simp [ofAssign, hWX])]
          exact (h W hW).1 hWX
        · rw [eval_of_none r (by simp [ofAssign, hWX]), ← (h W hW).2 hWX]
          congr 1
          funext P
          unfold argY
          split_ifs with hP
          · exact hlat P.1 hP
          · exact ih _ (hn ▸ G.rank_strict_mono _ _ (mem_parents.mp P.2)) P.1 hP rfl
    funext v
    exact key _ v.1 (Finset.mem_compl.mp v.2) rfl

/-- The observed law under `do(X = x)`, at `y`, is the probability of the world. -/
theorem marginal_eq_prob_world (M : SCM G α) {X : Finset V} (x : Assignment (α := α) X)
    (y : Assignment (α := α) Uᶜ) :
    (doModel M.toCM X x).marginal Uᶜ y = prob M (world x y) :=
  (prob_world M x y).symm

/-- The observed law without intervention is the law under `do(∅)`. -/
theorem marginal_eq_doModel_empty (M : SCM G α) (S : Finset V)
    (x : Assignment (α := α) (∅ : Finset V)) :
    M.toCM.marginal S = (doModel M.toCM ∅ x).marginal S := by
  unfold CausalModel.marginal
  rw [show (doModel M.toCM ∅ x).fullJoint = M.toCM.fullJoint from
    PMF.ext (doModel_empty M.toCM _)]

end World

end PearlDoCalculus.Ctf
