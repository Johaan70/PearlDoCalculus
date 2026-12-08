/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.Ctf.Idc
public import PearlDoCalculus.Ctf.Transfer

/-!
# Noise and larger value sets (phase 4b, unit B2)

Two tools for the countermodels of conditional queries (`docs/design-phase4b.md`, section
3.3): lemma N, noise, and lemma E, larger value sets.

**Cells.** Under an intervention `x`, the units whose potential responses are the full
vector `t` have total weight `∏ v, fac M x t v` (`cell_eq_prod`). The factor of `v` is `1`
or `0` if `x` sets `v`, and otherwise the probability that `v`'s response function answers
`t v` at the arguments read from `t`. The observed law under `x` (`pobs`) is the sum of the
cells over the latent coordinates. Two models agree on P\* exactly when they have the same
`pobs` under every intervention on observed vertices (`agree_iff_pobs`).

**Lemma N, noise** (`noisy`). Every observed vertex, independently, with probability `ε`
uses a uniformly random response function instead of its own; latents are unchanged.
* At an observed vertex that is not intervened on, the factor becomes
  `(1 - ε) · fac + ε / |α v|`. Expanding the product over the set `T` of noisy vertices, a
  cell of the noisy model is a combination of cells of `M` in which `T` is intervened on
  as well (`cell_noisy`). The weights do not depend on the model. So the noisy observed law
  is the same combination of observed laws of `M` (`pobs_noisy`), and agreement on P\*
  passes to the noisy models (`agree_noisy`).
* For `ε ≠ 0` the observed law is positive (`marginal_noisy_ne_zero`): the term in which
  every observed vertex is noisy reaches every observed vector.
* With root latents, an observed event that holds on some unit has positive probability
  (`prob_noisy_ne_zero`): the unit's observed response functions can be rewritten to read
  the latents of a unit in the support, and the noise draws them.
* Continuity: `(1 - ε)ⁿ P(E) ≤ P^ε(E) ≤ (1 - ε)ⁿ P(E) + (1 - (1 - ε)ⁿ)`, from M7b's noise
  bounds. Along `ε = 1/(n + 1)` every probability converges to its value in `M`
  (`tendsto_prob_noisyN`), so two different conditionals stay different for small noise
  (`eventually_div_ne`).

**Lemma E, larger value sets** (`not_idcCond_enlarge`). Embed every value set `β v` into
`β' v`. A response function on `β` becomes one on `β'` (`liftResp`): it reads its
arguments back through a left inverse of the embedding and maps its answer forward. The
lifted unit gives every vertex not intervened on the image of its value under the
intervention read back (`eval_lift_none`), so the query keeps its probability
(`prob_lift_instF`) and agreement on P\* passes to the lifted models (`agree_lift`). The
lifted models never produce a new value, so their observed law is not positive; noise
restores positivity, and continuity keeps the conditionals apart.

**Main results.** `cell_eq_prod`, `pobs`, `agree_iff_pobs`, `noisy`, `pobs_noisy`,
`agree_noisy`, `marginal_noisy_ne_zero`, `prob_noisy_ne_zero`, `tendsto_prob_noisyN`,
`eventually_div_ne`, `liftResp`, `agree_lift`, `prob_lift_instF`, `not_idcCond_enlarge`.
-/

@[expose] public section

open PearlDoCalculus DAG DAG.CausalModel DoCalculus Filter Topology Classical
open scoped ENNReal

namespace PearlDoCalculus.Ctf

variable {V : Type} [DecidableEq V] [Fintype V] {G : DAG V} {U : Finset V}

theorem sum_pmf_eq_one {β : Type} [Fintype β] (p : PMF β) : ∑ b, p b = 1 :=
  (tsum_fintype _).symm.trans (PMF.tsum_coe _)

/-! ## Cells -/

section Cells

variable {α : V → Type} [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)]

/-- The response function `f` of `v` is consistent with the full vector `t` under `x`: if
`x` sets `v`, `t` has that value there; otherwise `f` answers `t v` at the arguments read
from `t`. -/
def Fits (x : Interv α) (t : ∀ v, α v) (v : V) (f : Resp G α v) : Prop :=
  match x v with
  | some a => t v = a
  | none => f (fun u => t u.1) = t v

/-- The weight of the units whose potential responses under `x` are `t`. -/
noncomputable def cell (M : SCM G α) (x : Interv α) (t : ∀ v, α v) : ℝ≥0∞ :=
  pr M (fun r => ∀ v, eval r x v = t v)

/-- The factor of `v` in a cell. -/
noncomputable def fac (M : SCM G α) (x : Interv α) (t : ∀ v, α v) (v : V) : ℝ≥0∞ :=
  ∑ f : Resp G α v, if Fits x t v f then M.resp v f else 0

omit [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)] in
/-- The potential responses are `t` exactly when every response function fits `t`. -/
theorem eval_eq_iff_fits (r : Profile G α) (x : Interv α) (t : ∀ v, α v) :
    (∀ v, eval r x v = t v) ↔ ∀ v, Fits x t v (r v) := by
  constructor
  · intro h v
    unfold Fits
    split
    · rename_i a ha
      rw [← h v, eval_of_some r ha]
    · rename_i ha
      rw [← h v, eval_of_none r ha]
      congr 1
      funext u
      exact (h u.1).symm
  · intro h v
    obtain ⟨n, hn⟩ : ∃ n, G.rank v = n := ⟨_, rfl⟩
    induction n using Nat.strong_induction_on generalizing v with
    | _ n ih =>
      have hv := h v
      unfold Fits at hv
      split at hv
      · rename_i a ha
        rw [eval_of_some r ha, hv]
      · rename_i ha
        rw [eval_of_none r ha, ← hv]
        congr 1
        funext u
        exact ih _ (hn ▸ G.rank_strict_mono _ _ (mem_parents.mp u.2)) u.1 rfl

/-- **A cell is a product over the vertices.** -/
theorem cell_eq_prod (M : SCM G α) (x : Interv α) (t : ∀ v, α v) :
    cell M x t = ∏ v, fac M x t v := by
  rw [cell, pr_eq_sum]
  calc _ = ∑ r : Profile G α, ∏ v, (if Fits x t v (r v) then M.resp v (r v) else 0) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [weight]
        by_cases h : ∀ v, Fits x t v (r v)
        · rw [if_pos ((eval_eq_iff_fits r x t).mpr h)]
          exact Finset.prod_congr rfl fun v _ => by rw [if_pos (h v)]
        · rw [if_neg (fun h' => h ((eval_eq_iff_fits r x t).mp h'))]
          obtain ⟨v, hv⟩ := not_forall.mp h
          exact (Finset.prod_eq_zero (Finset.mem_univ v) (by rw [if_neg hv])).symm
    _ = _ := by
        unfold fac
        rw [Fintype.prod_sum]

/-- The factor of a vertex that `x` sets. -/
theorem fac_of_some (M : SCM G α) {x : Interv α} (t : ∀ v, α v) {v : V} {a : α v}
    (h : x v = some a) : fac M x t v = if t v = a then 1 else 0 := by
  unfold fac Fits
  simp only [h]
  split_ifs with ht
  · exact sum_pmf_eq_one _
  · simp

/-- The intervention `x`, with the vertices of `T` set to their values in `t`. -/
def updI (x : Interv α) (T : Finset V) (t : ∀ v, α v) : Interv α :=
  fun v => if v ∈ T then some (t v) else x v

theorem fac_updI (M : SCM G α) (x : Interv α) (T : Finset V) (t : ∀ v, α v) (v : V) :
    fac M (updI x T t) t v = if v ∈ T then 1 else fac M x t v := by
  by_cases hv : v ∈ T
  · rw [if_pos hv, fac_of_some M t (show updI x T t v = some (t v) by simp [updI, hv]),
      if_pos rfl]
  · rw [if_neg hv]
    unfold fac Fits
    simp only [updI, if_neg hv]

/-- **A cell with `T` intervened on** is the product of the factors outside `T`. -/
theorem cell_updI (M : SCM G α) (x : Interv α) (T : Finset V) (t : ∀ v, α v) :
    cell M (updI x T t) t = ∏ v ∈ Finset.univ \ T, fac M x t v := by
  rw [cell_eq_prod, ← Finset.prod_sdiff (Finset.subset_univ T)]
  rw [Finset.prod_congr rfl fun v hv => fac_updI M x T t v,
    Finset.prod_congr rfl fun v hv => (fac_updI M x T t v).trans (if_pos hv)]
  rw [Finset.prod_const_one, mul_one]
  refine Finset.prod_congr rfl fun v hv => ?_
  rw [if_neg (Finset.mem_sdiff.mp hv).2]

/-- **The observed law under `x`**, at `y`: the weight of the units whose potential
responses under `x` are `y` on the observed vertices. -/
noncomputable def pobs (U : Finset V) (M : SCM G α) (x : Interv α)
    (y : Assignment (α := α) Uᶜ) : ℝ≥0∞ :=
  pr M (fun r => ∀ v (h : v ∈ Uᶜ), eval r x v = y ⟨v, h⟩)

/-- The observed law is the sum of the cells over the latent coordinates. -/
theorem pobs_eq_sum (M : SCM G α) (x : Interv α) (y : Assignment (α := α) Uᶜ) :
    pobs U M x y = ∑ t : (∀ v, α v),
      if ∀ v (h : v ∈ Uᶜ), t v = y ⟨v, h⟩ then cell M x t else 0 := by
  rw [pobs, pr_eq_sum_fun M _ (fun v : V => v) (fun v r => eval r x v)]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [cell, ← pr_const_and]
  refine pr_congr M fun r => ?_
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun v h => (h2 v).symm.trans (h1 v h), h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun v h => (h2 v).trans (h1 v h), h2⟩

omit [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)] in
/-- A one-world event on all observed vertices is `pobs`. -/
theorem prob_world_eq_pobs (M : SCM G α) {X : Finset V} (x : Assignment (α := α) X)
    (y : Assignment (α := α) Uᶜ) : prob M (world x y) = pobs U M (ofAssign x) y := by
  rw [prob_eq_pr, pobs]
  refine pr_congr M fun r => ?_
  rw [holds_world_iff, funext_iff, Subtype.forall]
  rfl

/-- An intervention, as an assignment of the vertices it sets. -/
def asgI (x : Interv α) : Assignment (α := α) x.dom :=
  fun v => (x v.1).get (by simpa [Interv.dom] using v.2)

omit [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)] in
theorem ofAssign_asgI (x : Interv α) : ofAssign (asgI x) = x := by
  funext v
  unfold ofAssign asgI
  split_ifs with h
  · simp
  · cases hx : x v with
    | none => rfl
    | some a => exact absurd (by simp [Interv.dom, hx]) h

/-- **Agreement on P\* is agreement of `pobs`** under every intervention on observed
vertices. -/
theorem agree_iff_pobs {M₁ M₂ : SCM G α} :
    AgreeStar U M₁ M₂ ↔ ∀ x : Interv α, (∀ u ∈ U, x u = none) →
      ∀ y, pobs U M₁ x y = pobs U M₂ x y := by
  constructor
  · intro h x hx y
    have hX : x.dom ⊆ Uᶜ := fun v hv => Finset.mem_compl.mpr fun hU => by
      simp [Interv.dom, hx v hU] at hv
    rw [← ofAssign_asgI x, ← prob_world_eq_pobs, ← prob_world_eq_pobs, prob_world, prob_world,
      h _ hX]
  · intro h X hX x
    ext y
    rw [← prob_world, ← prob_world, prob_world_eq_pobs, prob_world_eq_pobs]
    refine h _ (fun u hu => ?_) y
    simp [ofAssign, show u ∉ X from fun h' => Finset.mem_compl.mp (hX h') hu]

end Cells

/-! ## Lemma N: noise -/

section Noise

variable {α : V → Type} [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)]

/-- The uniform kernels. -/
noncomputable def unifCM (M : SCM G α) : G.CausalModel α where
  fin := inferInstance
  deq := inferInstance
  kernel v _ := @PMF.uniformOfFintype (α v) _ (M.nonempty v)

/-- **The noise law** of `v`: a uniformly random response function. -/
noncomputable def noiseLaw (M : SCM G α) (v : V) : PMF (Resp G α v) := indepLaw (unifCM M) v

theorem sum_noiseLaw (M : SCM G α) (v : V) (π : PaVal G α v) (b : α v) :
    ∑ f : Resp G α v, (if f π = b then noiseLaw M v f else 0) =
      (Fintype.card (α v) : ℝ≥0∞)⁻¹ := by
  rw [noiseLaw, sum_indepLaw]
  have := M.nonempty v
  exact PMF.uniformOfFintype_apply b

theorem noiseLaw_ne_zero (M : SCM G α) (v : V) (f : Resp G α v) : noiseLaw M v f ≠ 0 := by
  rw [noiseLaw, indepLaw_apply]
  refine Finset.prod_ne_zero_iff.mpr fun π _ => ?_
  have := M.nonempty v
  change PMF.uniformOfFintype (α v) (f π) ≠ 0
  rw [PMF.uniformOfFintype_apply]
  exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)

/-- The law of an observed vertex in the noisy model: `M`'s with probability `1 - ε`, the
noise law with probability `ε`. -/
noncomputable def noisyResp (ε : ℝ≥0∞) (hε : ε ≤ 1) (M : SCM G α) (v : V) :
    PMF (Resp G α v) :=
  PMF.ofFintype (fun f => (1 - ε) * M.resp v f + ε * noiseLaw M v f) (by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_pmf_eq_one,
      sum_pmf_eq_one, mul_one, mul_one, tsub_add_cancel_of_le hε])

/-- **The noisy model** (lemma N): every observed vertex, independently, with probability
`ε` uses a uniformly random response function instead of its own; latents are unchanged. -/
noncomputable def noisy (U : Finset V) (ε : ℝ≥0∞) (hε : ε ≤ 1) (M : SCM G α) : SCM G α :=
  ⟨fun v => if v ∈ U then M.resp v else noisyResp ε hε M v⟩

variable {ε : ℝ≥0∞} {hε : ε ≤ 1}

theorem noisy_resp_lat (M : SCM G α) {v : V} (hv : v ∈ U) (f : Resp G α v) :
    (noisy U ε hε M).resp v f = M.resp v f := by
  simp [noisy, hv]

theorem noisy_resp_obs (M : SCM G α) {v : V} (hv : v ∉ U) (f : Resp G α v) :
    (noisy U ε hε M).resp v f = (1 - ε) * M.resp v f + ε * noiseLaw M v f := by
  simp [noisy, hv, noisyResp, PMF.ofFintype_apply]

theorem noisy_resp_ge (M : SCM G α) (v : V) (f : Resp G α v) :
    (1 - ε) * M.resp v f ≤ (noisy U ε hε M).resp v f := by
  by_cases hv : v ∈ U
  · rw [noisy_resp_lat M hv]
    exact mul_le_of_le_one_left zero_le tsub_le_self
  · rw [noisy_resp_obs M hv]
    exact le_self_add

theorem fac_noisy (M : SCM G α) (x : Interv α) (t : ∀ v, α v) (v : V) :
    fac (noisy U ε hε M) x t v =
      (if v ∉ U ∧ x v = none then ε * (Fintype.card (α v) : ℝ≥0∞)⁻¹ else 0) +
        (if v ∉ U ∧ x v = none then 1 - ε else 1) * fac M x t v := by
  by_cases hO : v ∉ U ∧ x v = none
  · rw [if_pos hO, if_pos hO]
    unfold fac Fits
    simp only [hO.2]
    rw [← sum_noiseLaw M v (fun u => t u.1) (t v), Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [noisy_resp_obs M hO.1]
    split_ifs <;> simp [add_comm]
  · rw [if_neg hO, if_neg hO, zero_add, one_mul]
    rcases not_and_or.mp hO with hU | hx
    · unfold fac
      simp only [noisy_resp_lat M (not_not.mp hU)]
    · obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp hx
      rw [fac_of_some _ t ha, fac_of_some _ t ha]

/-- The weight of the set `T` of noisy vertices: `ε / |α v|` for each vertex of `T`, and
`1 - ε` for each other observed vertex that `x` does not set. It is `0` unless `T` holds
only observed vertices that `x` does not set. -/
noncomputable def noiseCoef (U : Finset V) (ε : ℝ≥0∞) (x : Interv α) (T : Finset V) :
    ℝ≥0∞ :=
  (∏ v ∈ T, if v ∉ U ∧ x v = none then ε * (Fintype.card (α v) : ℝ≥0∞)⁻¹ else 0) *
    ∏ v ∈ Finset.univ \ T, if v ∉ U ∧ x v = none then 1 - ε else 1

/-- **A cell of the noisy model** is a combination of cells of `M`, with more vertices
intervened on. -/
theorem cell_noisy (M : SCM G α) (x : Interv α) (t : ∀ v, α v) :
    cell (noisy U ε hε M) x t =
      ∑ T ∈ Finset.univ.powerset, noiseCoef U ε x T * cell M (updI x T t) t := by
  rw [cell_eq_prod, Finset.prod_congr rfl fun v _ => fac_noisy M x t v, Finset.prod_add]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [noiseCoef, cell_updI, Finset.prod_mul_distrib, mul_assoc]

/-- The intervention `x`, with the observed vertices of `T` set to their values in `y`. -/
def updY (U : Finset V) (x : Interv α) (T : Finset V) (y : Assignment (α := α) Uᶜ) :
    Interv α :=
  fun v => if h : v ∈ T ∧ v ∉ U then some (y ⟨v, Finset.mem_compl.mpr h.2⟩) else x v

omit [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)] in
theorem updY_lat {x : Interv α} (hx : ∀ u ∈ U, x u = none) (T : Finset V)
    (y : Assignment (α := α) Uᶜ) : ∀ u ∈ U, updY U x T y u = none := fun u hu => by
  simp [updY, hu, hx u hu]

omit [∀ v, DecidableEq (α v)] in
theorem noiseCoef_ne_zero {x : Interv α} {T : Finset V} (h : noiseCoef U ε x T ≠ 0) :
    ∀ v ∈ T, v ∉ U := by
  intro v hv
  have h1 := left_ne_zero_of_mul h
  rw [Finset.prod_ne_zero_iff] at h1
  have := h1 v hv
  by_contra hU
  simp [hU] at this

/-- **The noisy observed law** is a combination of observed laws of `M`, with weights that
do not depend on the model. -/
theorem pobs_noisy (M : SCM G α) (x : Interv α) (y : Assignment (α := α) Uᶜ) :
    pobs U (noisy U ε hε M) x y =
      ∑ T ∈ Finset.univ.powerset, noiseCoef U ε x T * pobs U M (updY U x T y) y := by
  rw [pobs_eq_sum]
  simp only [cell_noisy]
  have hsplit : ∀ t : (∀ v, α v),
      (if ∀ v (h : v ∈ Uᶜ), t v = y ⟨v, h⟩ then
        ∑ T ∈ Finset.univ.powerset, noiseCoef U ε x T * cell M (updI x T t) t else 0) =
      ∑ T ∈ Finset.univ.powerset, noiseCoef U ε x T *
        (if ∀ v (h : v ∈ Uᶜ), t v = y ⟨v, h⟩ then cell M (updY U x T y) t else 0) := by
    intro t
    split_ifs with ht
    · refine Finset.sum_congr rfl fun T _ => ?_
      by_cases hc : noiseCoef U ε x T = 0
      · rw [hc, zero_mul, zero_mul]
      · congr 2
        funext v
        unfold updI updY
        by_cases hv : v ∈ T
        · have hvU := noiseCoef_ne_zero hc v hv
          rw [if_pos hv, dif_pos ⟨hv, hvU⟩, ht v (Finset.mem_compl.mpr hvU)]
        · rw [if_neg hv, dif_neg (fun h => hv h.1)]
    · simp
  rw [Finset.sum_congr rfl fun t _ => hsplit t, Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [← Finset.mul_sum, pobs_eq_sum]

/-- **Agreement on P\* passes to the noisy models.** -/
theorem agree_noisy {M₁ M₂ : SCM G α} (h : AgreeStar U M₁ M₂) :
    AgreeStar U (noisy U ε hε M₁) (noisy U ε hε M₂) := by
  rw [agree_iff_pobs] at h ⊢
  intro x hx y
  rw [pobs_noisy, pobs_noisy]
  exact Finset.sum_congr rfl fun T _ => by rw [h _ (updY_lat hx T y) y]

/-- **The noisy observed law is positive** when `ε ≠ 0`. -/
theorem marginal_noisy_ne_zero (hε0 : ε ≠ 0) (M : SCM G α) (a : Assignment (α := α) Uᶜ) :
    (noisy U ε hε M).toCM.marginal Uᶜ a ≠ 0 := by
  let x₀ : Assignment (α := α) (∅ : Finset V) := fun v => absurd v.2 (Finset.notMem_empty _)
  have hx₀ : ofAssign x₀ = fun _ => none := funext fun v => by simp [ofAssign]
  rw [marginal_eq_doModel_empty _ _ x₀, ← prob_world, prob_world_eq_pobs, hx₀, pobs_noisy]
  refine ne_of_gt (lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun T =>
    noiseCoef U ε (fun _ => none) T * pobs U M (updY U (fun _ => none) T a) a)
    (fun _ _ => zero_le) (Finset.mem_powerset.mpr (Finset.subset_univ Uᶜ))))
  have h1 : pobs U M (updY U (fun _ => none) Uᶜ a) a = 1 := by
    rw [pobs]
    calc pr M _ = pr M (fun _ => True) := pr_congr M fun r => ⟨fun _ => trivial, fun _ v h =>
          eval_of_some r (by simp [updY, h, Finset.mem_compl.mp h])⟩
      _ = 1 := by rw [pr_eq_sum]; simpa using sum_weight M
  rw [h1, mul_one, pos_iff_ne_zero, noiseCoef]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun v hv => ?_)
    (Finset.prod_ne_zero_iff.mpr fun v hv => ?_)
  · rw [if_pos ⟨Finset.mem_compl.mp hv, rfl⟩]
    exact mul_ne_zero hε0 (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
  · have : v ∈ U := by simpa using hv
    rw [if_neg (fun h => h.1 this)]
    exact one_ne_zero

/-- An observed event, as a list of atoms: on observed vertices, with no latent set. -/
def ObservedA (U : Finset V) (γ : List (Atom α)) : Prop :=
  ∀ e ∈ γ, e.v ∉ U ∧ ∀ u ∈ U, e.x u = none

omit [DecidableEq V] [Fintype V] [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)] in
theorem observedA_instF {q : SQuery V} (hq : q.Observed U) (f : ∀ v, ℕ → α v) :
    ObservedA U (q.instF f) := by
  intro e he
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
  exact ⟨(hq a ha).1, fun u hu => by simp [SAtom.inst, instSub, (hq a ha).2 u hu]⟩

/-- **With root latents, an observed event that holds on some unit has positive
probability in the noisy model.** -/
theorem prob_noisy_ne_zero (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u) (hε0 : ε ≠ 0)
    (M : SCM G α) {γ : List (Atom α)} (hγ : ObservedA U γ) {r : Profile G α}
    (hr : Holds r γ) : prob (noisy U ε hε M) γ ≠ 0 := by
  have hs : ∀ v, ∃ f, M.resp v f ≠ 0 := fun v => by
    obtain ⟨f, hf⟩ := (M.resp v).support_nonempty
    exact ⟨f, (PMF.mem_support_iff _ _).mp hf⟩
  choose s hs using hs
  -- the observed response functions read the latents of `r`, whatever the unit's latents
  let r' : Profile G α := fun v => if v ∈ U then s v else
    fun π => r v (fun p => if p.1 ∈ U then eval r (fun _ => none) p.1 else π p)
  have heval : ∀ (x : Interv α), (∀ u ∈ U, x u = none) → ∀ v, v ∉ U →
      eval r' x v = eval r x v := by
    intro x hx v
    obtain ⟨n, hn⟩ : ∃ n, G.rank v = n := ⟨_, rfl⟩
    induction n using Nat.strong_induction_on generalizing v with
    | _ n ih =>
      intro hv
      cases hxv : x v with
      | some a => rw [eval_of_some r' hxv, eval_of_some r hxv]
      | none =>
        rw [eval_of_none r' hxv, eval_of_none r hxv]
        show (if v ∈ U then s v else _) _ = _
        rw [if_neg hv]
        congr 1
        funext p
        split_ifs with hp
        · exact eval_root r (hroot p.1 hp) rfl (hx p.1 hp)
        · exact ih _ (hn ▸ G.rank_strict_mono _ _ (mem_parents.mp p.2)) p.1 rfl hp
  have hr' : Holds r' γ := fun e he => by
    rw [heval e.x (hγ e he).2 e.v (hγ e he).1]
    exact hr e he
  have hw : weight (noisy U ε hε M) r' ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun v _ => ?_
    by_cases hv : v ∈ U
    · rw [noisy_resp_lat M hv]
      show M.resp v (if v ∈ U then s v else _) ≠ 0
      rw [if_pos hv]
      exact hs v
    · rw [noisy_resp_obs M hv]
      exact fun h => mul_ne_zero hε0 (noiseLaw_ne_zero M v _) (add_eq_zero.mp h).2
  rw [prob_eq_pr, pr_eq_sum]
  refine ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr hw) ?_)
  refine le_trans (le_of_eq (if_pos hr').symm) (Finset.single_le_sum (f := fun r =>
    if Holds r γ then weight (noisy U ε hε M) r else 0) (fun _ _ => zero_le)
    (Finset.mem_univ r'))

/-! ### Continuity -/

/-- The noise levels `1 / (n + 1)`. -/
noncomputable def epsN (n : ℕ) : ℝ≥0∞ := ((n : ℝ≥0∞) + 1)⁻¹

theorem epsN_le_one (n : ℕ) : epsN n ≤ 1 := ENNReal.inv_le_one.mpr le_add_self

theorem epsN_ne_zero (n : ℕ) : epsN n ≠ 0 :=
  ENNReal.inv_ne_zero.mpr (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top _, ENNReal.one_ne_top⟩)

theorem tendsto_epsN : Tendsto epsN atTop (𝓝 0) := by
  have := ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
  refine this.congr fun n => ?_
  simp [epsN, Function.comp]

/-- The noisy model at noise level `1 / (n + 1)`. -/
noncomputable abbrev noisyN (U : Finset V) (n : ℕ) (M : SCM G α) : SCM G α :=
  noisy U (epsN n) (epsN_le_one n) M

/-- **Continuity at no noise**: along `ε = 1 / (n + 1)`, every probability converges to
its value in `M`. -/
theorem tendsto_pr_noisyN (M : SCM G α) (E : Profile G α → Prop) :
    Tendsto (fun n => pr (noisyN U n M) E) atTop (𝓝 (pr M E)) := by
  set N := Fintype.card V
  have hκ : Tendsto (fun n => (1 - epsN n) ^ N) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n => 1 - epsN n) atTop (𝓝 1) := by
      have := ((ENNReal.continuous_sub_left ENNReal.one_ne_top).tendsto 0).comp tendsto_epsN
      rw [tsub_zero] at this
      exact this
    simpa using ENNReal.Tendsto.pow (n := N) h1
  have hp : pr M E ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (pr_le_one M E)
  have hlow : Tendsto (fun n => (1 - epsN n) ^ N * pr M E) atTop (𝓝 (pr M E)) := by
    simpa using ENNReal.Tendsto.mul_const hκ (Or.inr hp)
  have hrest : Tendsto (fun n => 1 - (1 - epsN n) ^ N) atTop (𝓝 0) := by
    have := ((ENNReal.continuous_sub_left ENNReal.one_ne_top).tendsto 1).comp hκ
    rw [tsub_self] at this
    exact this
  have hup : Tendsto (fun n => (1 - epsN n) ^ N * pr M E + (1 - (1 - epsN n) ^ N)) atTop
      (𝓝 (pr M E)) := by
    simpa using hlow.add hrest
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hup
    (fun n => pr_ge_of_resp_ge (fun v f => noisy_resp_ge M v f) E)
    (fun n => pr_le_of_resp_ge (fun v f => noisy_resp_ge M v f) E)

theorem tendsto_prob_noisyN (M : SCM G α) (γ : List (Atom α)) :
    Tendsto (fun n => prob (noisyN U n M) γ) atTop (𝓝 (prob M γ)) :=
  tendsto_pr_noisyN M _

theorem prob_ne_top (M : SCM G α) (γ : List (Atom α)) : prob M γ ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (pr_le_one M _)

/-- **Small noise keeps two conditionals apart**, and keeps their conditions possible. -/
theorem eventually_div_ne {M₁ M₂ : SCM G α} {A B : List (Atom α)} (h1 : prob M₁ B ≠ 0)
    (h2 : prob M₂ B ≠ 0) (hne : prob M₁ A / prob M₁ B ≠ prob M₂ A / prob M₂ B) :
    ∀ᶠ n in atTop, prob (noisyN U n M₁) B ≠ 0 ∧ prob (noisyN U n M₂) B ≠ 0 ∧
      prob (noisyN U n M₁) A / prob (noisyN U n M₁) B ≠
        prob (noisyN U n M₂) A / prob (noisyN U n M₂) B := by
  have tA₁ := tendsto_prob_noisyN (U := U) M₁ A
  have tA₂ := tendsto_prob_noisyN (U := U) M₂ A
  have tB₁ := tendsto_prob_noisyN (U := U) M₁ B
  have tB₂ := tendsto_prob_noisyN (U := U) M₂ B
  have hcross : prob M₂ B * prob M₁ A ≠ prob M₁ B * prob M₂ A := fun h =>
    hne ((ENNReal.div_eq_div_iff h2 (prob_ne_top _ _) h1 (prob_ne_top _ _)).mpr h)
  have t1 := ENNReal.Tendsto.mul tB₂ (Or.inr (prob_ne_top _ _)) tA₁ (Or.inr (prob_ne_top _ _))
  have t2 := ENNReal.Tendsto.mul tB₁ (Or.inr (prob_ne_top _ _)) tA₂ (Or.inr (prob_ne_top _ _))
  obtain ⟨u, v, hu, hv, huv⟩ := t2_separation_nhds hcross
  filter_upwards [tB₁.eventually_ne h1, tB₂.eventually_ne h2, t1 hu, t2 hv] with n n1 n2 n3 n4
  refine ⟨n1, n2, fun h => ?_⟩
  have h' := (ENNReal.div_eq_div_iff n2 (prob_ne_top _ _) n1 (prob_ne_top _ _)).mp h
  have n3' : prob (noisyN U n M₂) B * prob (noisyN U n M₁) A ∈ u := n3
  have n4' : prob (noisyN U n M₁) B * prob (noisyN U n M₂) A ∈ v := n4
  rw [h'] at n3'
  exact Set.disjoint_left.mp huv n3' n4'

end Noise

/-! ## Lemma E: larger value sets -/

section Enlarge

variable {β β' : V → Type} [∀ v, Fintype (β v)] [∀ v, DecidableEq (β v)]
  [∀ v, Fintype (β' v)] [∀ v, DecidableEq (β' v)] [∀ v, Nonempty (β v)]
  (e : ∀ v, β v ↪ β' v)

/-- The values of `β'` read back in `β`: a left inverse of the embedding. -/
noncomputable def back (v : V) : β' v → β v := Function.invFun (e v)

omit [DecidableEq V] [Fintype V] [∀ v, Fintype (β v)] [∀ v, DecidableEq (β v)]
  [∀ v, Fintype (β' v)] [∀ v, DecidableEq (β' v)] in
theorem back_e (v : V) (b : β v) : back e v (e v b) = b :=
  Function.leftInverse_invFun (e v).injective b

/-- An intervention on `β'`, read back in `β`. -/
noncomputable def pullI (x : Interv β') : Interv β := fun u => (x u).map (back e u)

/-- **A response function, lifted**: it reads its arguments back and maps its answer
forward. -/
noncomputable def liftResp (v : V) (f : Resp G β v) : Resp G β' v :=
  fun π => e v (f (fun u => back e u.1 (π u)))

/-- A unit, lifted. -/
noncomputable def liftP (r : Profile G β) : Profile G β' := fun w => liftResp e w (r w)

/-- An event, mapped forward. -/
def mapAtom (a : Atom β) : Atom β' := ⟨a.v, fun u => (a.x u).map (e u), e a.v a.val⟩

omit [∀ v, Fintype (β v)] [∀ v, DecidableEq (β v)] [∀ v, Fintype (β' v)]
  [∀ v, DecidableEq (β' v)] in
/-- The lifted unit, read back, is the unit under the intervention read back. -/
theorem back_eval_lift (r : Profile G β) (x : Interv β') (v : V) :
    back e v (eval (liftP e r) x v) = eval r (pullI e x) v := by
  obtain ⟨n, hn⟩ : ∃ n, G.rank v = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing v with
  | _ n ih =>
    cases hx : x v with
    | some a =>
      rw [eval_of_some _ hx,
        eval_of_some r (show pullI e x v = some (back e v a) by simp [pullI, hx])]
    | none =>
      rw [eval_of_none _ hx, eval_of_none r (show pullI e x v = none by simp [pullI, hx])]
      show back e v (e v (r v (fun u => back e u.1 (eval (liftP e r) x u.1)))) = _
      rw [back_e]
      congr 1
      funext u
      exact ih _ (hn ▸ G.rank_strict_mono _ _ (mem_parents.mp u.2)) u.1 rfl

omit [∀ v, Fintype (β v)] [∀ v, DecidableEq (β v)] [∀ v, Fintype (β' v)]
  [∀ v, DecidableEq (β' v)] in
/-- **A vertex not intervened on answers the image of its value.** -/
theorem eval_lift_none (r : Profile G β) (x : Interv β') {v : V} (hx : x v = none) :
    eval (liftP e r) x v = e v (eval r (pullI e x) v) := by
  rw [eval_of_none _ hx, eval_of_none r (show pullI e x v = none by simp [pullI, hx])]
  show e v (r v (fun u => back e u.1 (eval (liftP e r) x u.1))) = _
  congr 2
  funext u
  exact back_eval_lift e r x u.1

omit [∀ v, Fintype (β v)] [∀ v, DecidableEq (β v)] [∀ v, Fintype (β' v)]
  [∀ v, DecidableEq (β' v)] in
/-- **Events hold in the lifted unit exactly when they hold in the unit.** -/
theorem holds_lift_map (r : Profile G β) (γ : List (Atom β)) :
    Holds (liftP e r) (γ.map (mapAtom e)) ↔ Holds r γ := by
  unfold Holds
  rw [List.forall_mem_map]
  refine forall₂_congr fun a _ => ?_
  have hpull : pullI e (mapAtom e a).x = a.x := by
    funext u
    simp only [pullI, mapAtom, Option.map_map]
    cases a.x u with
    | none => rfl
    | some b => simp [back_e]
  change eval (liftP e r) (mapAtom e a).x a.v = e a.v a.val ↔ _
  cases hx : a.x a.v with
  | some b =>
    have hx' : (mapAtom e a).x a.v = some (e a.v b) := by simp [mapAtom, hx]
    rw [eval_of_some _ hx', eval_of_some r hx]
    exact (e a.v).injective.eq_iff
  | none =>
    have hx' : (mapAtom e a).x a.v = none := by simp [mapAtom, hx]
    rw [eval_lift_none e r _ hx', hpull]
    exact (e a.v).injective.eq_iff

/-- **The lifted model**: the response function of `v` is the lift of one drawn from
`M`. -/
noncomputable abbrev liftE (M : SCM G β) : SCM G β' := liftM (liftResp e) M

omit [DecidableEq V] [Fintype V] [∀ v, Fintype (β v)] [∀ v, DecidableEq (β v)]
  [∀ v, Fintype (β' v)] [∀ v, DecidableEq (β' v)] [∀ v, Nonempty (β v)] in
theorem instF_map (q : SQuery V) (f : ∀ v, ℕ → β v) :
    q.instF (fun v n => e v (f v n)) = (q.instF f).map (mapAtom e) := by
  unfold SQuery.instF
  rw [List.map_map]
  refine List.map_congr_left fun a _ => ?_
  simp only [Function.comp, SAtom.inst, mapAtom, instSub, Option.map_map]
  rfl

/-- **A query keeps its probability in the lifted model.** -/
theorem prob_lift_instF (M : SCM G β) (q : SQuery V) (f : ∀ v, ℕ → β v) :
    prob (liftE e M) (q.instF (fun v n => e v (f v n))) = prob M (q.instF f) := by
  rw [instF_map, prob_eq_pr, pr_liftM, prob_eq_pr]
  exact pr_congr M fun r => holds_lift_map e r _

/-- **The observed law of the lifted model**: `0` unless `y` agrees with `x` where `x` sets
a vertex and is an image elsewhere; then the observed law of `M`, read back. -/
theorem pobs_lift (M : SCM G β) (x : Interv β') (y : Assignment (α := β') Uᶜ) :
    pobs U (liftE e M) x y =
      if ∀ v (h : v ∈ Uᶜ), (∀ a, x v = some a → a = y ⟨v, h⟩) ∧
          (x v = none → ∃ b, e v b = y ⟨v, h⟩)
      then pobs U M (pullI e x) (fun v => back e v.1 (y v)) else 0 := by
  rw [pobs, pr_liftM, pobs, ← pr_const_and]
  refine pr_congr M fun r => ?_
  change (∀ v (h : v ∈ Uᶜ), eval (liftP e r) x v = y ⟨v, h⟩) ↔ _
  constructor
  · intro H
    refine ⟨fun v h => ⟨fun a ha => ?_, fun ha => ?_⟩, fun v h => ?_⟩
    · rw [← H v h, eval_of_some _ ha]
    · exact ⟨_, (eval_lift_none e r x ha).symm.trans (H v h)⟩
    · rw [← back_eval_lift, H v h]
  · rintro ⟨C, H⟩ v h
    cases hx : x v with
    | some a => rw [eval_of_some _ hx]; exact (C v h).1 a hx
    | none =>
      rw [eval_lift_none e r x hx, H v h]
      exact Function.invFun_eq ((C v h).2 hx)

/-- **The lifted models agree on P\*** when the originals do. -/
theorem agree_lift {M₁ M₂ : SCM G β} (h : AgreeStar U M₁ M₂) :
    AgreeStar U (liftE e M₁) (liftE e M₂) := by
  rw [agree_iff_pobs] at h ⊢
  intro x hx y
  rw [pobs_lift, pobs_lift]
  split_ifs
  · exact h _ (fun u hu => by simp [pullI, hx u hu]) _
  · rfl

end Enlarge

/-- **Lemma E: a witness survives larger value sets.** If `P(γ | δ)` is not identifiable
with the value sets `β`, it is not identifiable with any value sets into which `β` embeds. -/
theorem not_idcCond_enlarge {β β' : V → Type} [∀ v, Fintype (β v)] [∀ v, DecidableEq (β v)]
    [∀ v, Fintype (β' v)] [∀ v, DecidableEq (β' v)] (e : ∀ v, β v ↪ β' v) {γ δ : SQuery V}
    (h : ¬ CtfIdentifiableCond G U β γ δ) : ¬ CtfIdentifiableCond G U β' γ δ := by
  intro h'
  apply h
  intro ι M₁ M₂ hA _ h1 h2
  by_contra hne
  have : ∀ v, Nonempty (β v) := M₁.nonempty
  let f' : ∀ v, ℕ → β' v := fun v n => e v (ι.val v n)
  let ι' : Interp (γ ++ δ) β' := ⟨f', fun v a ha b hb hab => ι.inj v ha hb ((e v).injective hab)⟩
  have hp : ∀ (M : SCM G β) (q : SQuery V), prob (liftE e M) (q.instF f') = prob M (q.instF ι.val) :=
    fun M q => prob_lift_instF e M q ι.val
  obtain ⟨n, n1, n2, n3⟩ := (eventually_div_ne (U := U) (M₁ := liftE e M₁) (M₂ := liftE e M₂)
    (A := (γ ++ δ).instF f') (B := δ.instF f') (by rwa [hp]) (by rwa [hp])
    (by rwa [hp, hp, hp, hp])).exists
  exact n3 (h' ι' _ _ (agree_noisy (agree_lift e hA)) (marginal_noisy_ne_zero (epsN_ne_zero n) _)
    n1 n2)

end PearlDoCalculus.Ctf
