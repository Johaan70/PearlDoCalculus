/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.Ctf.Ancestral

/-!
# Counterfactual factors: independence and single worlds (phase 4, unit M5a)

The semantic half of the counterfactual check (`docs/design-phase4.md`, item 4), for
models whose latents are roots.

* **Events as predicates.** `pr M E` is the weight of the units satisfying `E`, so that
  `prob M γ = pr M (Holds · γ)` (`prob_eq_pr`).
* **Marginalization over a finite family** (`pr_eq_sum_fun`): the probability of `E` is
  the sum, over all values `a` of a finite family of random variables, of the probability
  of `E` together with the family taking the values `a`.
* **Independence** (CLB21 Theorem 2). An event that depends only on the response functions
  of the vertices in `D` (`DependsOn`) is independent of one that depends only on those
  outside `D` (`pr_and_of_disjoint`), and so for any finite family with pairwise disjoint
  sets (`pr_forall_eq_prod`). The proof uses the involution on pairs of units that swaps
  their response functions on `D`: it keeps the product of the two weights, and it turns
  `E(r) ∧ F(s)` into `E ∧ F` of one unit of the pair.
* **A consistent factor is a single world** (CLB21 Theorem 3, the "if" half). Let the
  latents be roots, `C` a set of observed vertices and `z` an assignment. The ctf-factor
  events `W_{pa} = z_W`, for `W ∈ C`, where `pa` sets the observed parents of `W` to `z`
  (`doObsPa`), hold exactly when every `W ∈ C` takes the value `z_W` under the single
  intervention `do(Z = z)` on the observed vertices outside `C` (`factor_iff_world`). So
  their probability is the interventional law `P_{z}(C = z)` of the kernels
  (`pr_factor_eq_marginal`). A latent root that is not intervened on has the same
  potential response in every world (`eval_root`). A factor of `C` depends only on the
  response functions of `C` and of the latent parents of `C` (`dependsOn_factor`).

**Main results.** `pr`, `prob_eq_pr`, `sum_weight`, `pr_eq_sum_fun`, `DependsOn`,
`pr_and_of_disjoint`, `pr_forall_eq_prod`, `doObsPa`, `ofSet`, `eval_root`,
`factor_iff_world`, `pr_factor_eq_marginal`, `latPa`, `dependsOn_factor`.
-/

@[expose] public section

open PearlDoCalculus DAG DAG.CausalModel DoCalculus Classical
open scoped ENNReal

namespace PearlDoCalculus.Ctf

variable {V : Type} [DecidableEq V] [Fintype V] {G : DAG V} {α : V → Type}

/-! ## Events as predicates -/

/-- The probability of an event, given as a predicate on units. -/
noncomputable def pr (M : SCM G α) (E : Profile G α → Prop) : ℝ≥0∞ :=
  ∑' r, if E r then weight M r else 0

theorem prob_eq_pr (M : SCM G α) (γ : List (Atom α)) : prob M γ = pr M (Holds · γ) := rfl

theorem pr_congr (M : SCM G α) {E F : Profile G α → Prop} (h : ∀ r, E r ↔ F r) :
    pr M E = pr M F := by
  unfold pr
  exact tsum_congr fun r => by rw [if_congr (h r) rfl rfl]

variable [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)]

theorem pr_eq_sum (M : SCM G α) (E : Profile G α → Prop) :
    pr M E = ∑ r, if E r then weight M r else 0 := tsum_fintype _

/-- The weights of the units sum to one. -/
theorem sum_weight (M : SCM G α) : ∑ r : Profile G α, weight M r = 1 := by
  unfold weight
  rw [← Fintype.prod_sum (fun v f => M.resp v f)]
  exact Finset.prod_eq_one fun v _ => (tsum_fintype _).symm.trans (PMF.tsum_coe _)

/-- **Marginalization over a finite family of random variables.** -/
theorem pr_eq_sum_fun (M : SCM G α) (E : Profile G α → Prop) {K : Type} [Fintype K]
    [DecidableEq K] (f : K → V) (X : ∀ k, Profile G α → α (f k)) :
    pr M E = ∑ a : (∀ k, α (f k)), pr M (fun r => E r ∧ ∀ k, X k r = a k) := by
  simp only [pr_eq_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  calc (if E r then weight M r else 0)
      = ∑ a : (∀ k, α (f k)), if (fun k => X k r) = a then
          (if E r then weight M r else 0) else 0 := by
        rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
    _ = _ := by
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases h1 : (fun k => X k r) = a
        · subst h1
          simp
        · have : ¬ ∀ k, X k r = a k := fun h => h1 (funext h)
          simp [h1, this]

/-! ## Independence (CLB21 Theorem 2) -/

/-- The event `E` depends only on the response functions of the vertices in `D`. -/
def DependsOn (E : Profile G α → Prop) (D : Finset V) : Prop :=
  ∀ r s : Profile G α, (∀ v ∈ D, r v = s v) → (E r ↔ E s)

omit [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)] in
theorem DependsOn.mono {E : Profile G α → Prop} {D D' : Finset V} (h : DependsOn E D)
    (hD : D ⊆ D') : DependsOn E D' :=
  fun r s hrs => h r s fun v hv => hrs v (hD hv)

/-- Response functions on `D` from `r`, elsewhere from `s`. -/
def mixP (D : Finset V) (r s : Profile G α) : Profile G α :=
  fun v => if v ∈ D then r v else s v

omit [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)] in
theorem mixP_mixP (D : Finset V) (r s : Profile G α) :
    mixP D (mixP D r s) (mixP D s r) = r := by
  funext v
  by_cases h : v ∈ D <;> simp [mixP, h]

omit [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)] in
theorem weight_mixP (M : SCM G α) (D : Finset V) (r s : Profile G α) :
    weight M (mixP D r s) * weight M (mixP D s r) = weight M r * weight M s := by
  unfold weight
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  by_cases h : v ∈ D
  · simp [mixP, h]
  · simp [mixP, h, mul_comm]

/-- **Independence of events on disjoint sets of vertices.** -/
theorem pr_and_of_disjoint (M : SCM G α) {E F : Profile G α → Prop} {D D' : Finset V}
    (hE : DependsOn E D) (hF : DependsOn F D') (hD : Disjoint D D') :
    pr M (fun r => E r ∧ F r) = pr M E * pr M F := by
  -- Σ_{r,s} [E r][F s] w r w s, through the swap on `D`, is Σ_{r,s} [E ∧ F](r) w r w s.
  let σ : Profile G α × Profile G α → Profile G α × Profile G α :=
    fun p => (mixP D p.1 p.2, mixP D p.2 p.1)
  have hσ : Function.Involutive σ := fun p => by
    simp only [σ, mixP_mixP]
  have hE' : ∀ r s, E (mixP D r s) ↔ E r :=
    fun r s => hE _ _ fun v hv => by simp [mixP, hv]
  have hF' : ∀ r s, F (mixP D r s) ↔ F s :=
    fun r s => hF _ _ fun v hv => by simp [mixP, Finset.disjoint_right.mp hD hv]
  have lhs : pr M (fun r => E r ∧ F r) = ∑ p : Profile G α × Profile G α,
      (if E p.1 ∧ F p.1 then weight M p.1 * weight M p.2 else 0) := by
    rw [pr_eq_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases h : E r ∧ F r
    · simp only [if_pos h]
      rw [← Finset.mul_sum, sum_weight, mul_one]
    · simp [h]
  have rhs : pr M E * pr M F = ∑ p : Profile G α × Profile G α,
      (if E p.1 ∧ F p.2 then weight M p.1 * weight M p.2 else 0) := by
    rw [pr_eq_sum, pr_eq_sum, Finset.sum_mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    by_cases h1 : E r <;> by_cases h2 : F s <;> simp [h1, h2]
  rw [lhs, rhs]
  refine (Equiv.sum_comp hσ.toPerm _).symm.trans (Fintype.sum_congr _ _ fun p => ?_)
  obtain ⟨r, s⟩ := p
  change (if E (mixP D r s) ∧ F (mixP D r s) then
      weight M (mixP D r s) * weight M (mixP D s r) else 0) = _
  by_cases h1 : E r <;> by_cases h2 : F s <;> simp [hE', hF', h1, h2, weight_mixP]

/-- **Independence of a finite family** of events on pairwise disjoint sets of vertices. -/
theorem pr_forall_eq_prod (M : SCM G α) {ι : Type} [DecidableEq ι] (I : Finset ι)
    (E : ι → Profile G α → Prop) (D : ι → Finset V) (hE : ∀ i ∈ I, DependsOn (E i) (D i))
    (hD : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (D i) (D j)) :
    pr M (fun r => ∀ i ∈ I, E i r) = ∏ i ∈ I, pr M (E i) := by
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, Finset.prod_empty]
    rw [pr_eq_sum]
    simp only [if_true]
    exact sum_weight M
  | insert i I hi ih =>
    have hrest : DependsOn (fun r => ∀ j ∈ I, E j r) (I.biUnion D) := by
      intro r s hrs
      exact forall₂_congr fun j hj =>
        hE j (Finset.mem_insert_of_mem hj) r s fun v hv => hrs v (Finset.mem_biUnion.mpr ⟨j, hj, hv⟩)
    have hdisj : Disjoint (D i) (I.biUnion D) := by
      rw [Finset.disjoint_biUnion_right]
      intro j hj
      exact hD i (Finset.mem_insert_self i I) j (Finset.mem_insert_of_mem hj)
        (fun h => hi (h ▸ hj))
    rw [Finset.prod_insert hi, ← ih (fun j hj => hE j (Finset.mem_insert_of_mem hj))
      (fun j hj k hk => hD j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk)),
      ← pr_and_of_disjoint M (hE i (Finset.mem_insert_self i I)) hrest hdisj]
    exact pr_congr M fun r => by simp [Finset.mem_insert, forall_eq_or_imp]

/-! ## A consistent factor is a single world (CLB21 Theorem 3) -/

omit [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)] in
/-- **A latent root not intervened on** has the same potential response in every world. -/
theorem eval_root (r : Profile G α) {u : V} (hu : ∀ w, ¬ G.edge w u) {x x' : Interv α}
    (hx : x u = none) (hx' : x' u = none) : eval r x u = eval r x' u :=
  eval_local_cut r (fun w => w = u)
    (fun w hw _ p hp => absurd (mem_parents.mp hp) (hw ▸ hu p))
    (fun w hw => by rw [hw, hx, hx']) u rfl

variable (U : Finset V)

variable (G) in
/-- The intervention that sets the observed parents of `W` to their values in `z`. -/
def doObsPa (z : ∀ v, α v) (W : V) : Interv α :=
  fun u => if u ∈ G.parents W ∧ u ∉ U then some (z u) else none

/-- The intervention that sets the vertices of `S` to their values in `z`. -/
def ofSet (S : Finset V) (z : ∀ v, α v) : Interv α :=
  fun u => if u ∈ S then some (z u) else none

omit [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)] in
/-- The two worlds give a vertex of `C` the same parent values, when the vertices of `C`
take their values in `z`. -/
theorem eval_world_eq_factor (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u) {C : Finset V}
    (hC : C ⊆ Uᶜ) (z : ∀ v, α v) (r : Profile G α) {W : V} (hW : W ∈ C)
    (hpa : ∀ P ∈ G.parents W, P ∈ C → eval r (ofSet (Uᶜ \ C) z) P = z P) :
    eval r (ofSet (Uᶜ \ C) z) W = eval r (doObsPa G U z W) W := by
  have hWU : W ∉ U := Finset.mem_compl.mp (hC hW)
  have hWpa : W ∉ G.parents W := fun h => G.not_self_edge W (mem_parents.mp h)
  rw [eval_of_none r (show ofSet (Uᶜ \ C) z W = none by simp [ofSet, hW]),
    eval_of_none r (show doObsPa G U z W W = none by simp [doObsPa, hWpa])]
  congr 1
  funext P
  by_cases hPU : P.1 ∈ U
  · exact eval_root r (hroot _ hPU) (by simp [ofSet, hPU]) (by simp [doObsPa, hPU])
  · rw [eval_of_some r (show doObsPa G U z W P.1 = some (z P.1) by simp [doObsPa, P.2, hPU])]
    by_cases hPC : P.1 ∈ C
    · exact hpa P.1 P.2 hPC
    · exact eval_of_some r (by simp [ofSet, hPU, hPC])

omit [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)] in
/-- **A consistent ctf-factor is a single world** (CLB21 Theorem 3, pointwise): the
events `W_{pa} = z_W`, `W ∈ C`, with the observed parents set to `z`, hold exactly when
every `W ∈ C` takes the value `z_W` under `do(Z = z)` for the observed `Z` outside `C`. -/
theorem factor_iff_world (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u) {C : Finset V}
    (hC : C ⊆ Uᶜ) (z : ∀ v, α v) (r : Profile G α) :
    (∀ W ∈ C, eval r (doObsPa G U z W) W = z W) ↔
      ∀ W ∈ C, eval r (ofSet (Uᶜ \ C) z) W = z W := by
  constructor
  · intro h W hW
    obtain ⟨n, hn⟩ : ∃ n, G.rank W = n := ⟨_, rfl⟩
    induction n using Nat.strong_induction_on generalizing W with
    | _ n ih =>
      rw [eval_world_eq_factor U hroot hC z r hW fun P hP hPC =>
        ih _ (hn ▸ G.rank_strict_mono _ _ (mem_parents.mp hP)) P hPC rfl]
      exact h W hW
  · intro h W hW
    rw [← eval_world_eq_factor U hroot hC z r hW fun P _ hPC => h P hPC]
    exact h W hW

/-- **The probability of a consistent ctf-factor** is the interventional law
`P_z(C = z)` of the kernels, with `do` on the observed vertices outside `C`. -/
theorem pr_factor_eq_marginal (M : SCM G α) (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u)
    {C : Finset V} (hC : C ⊆ Uᶜ) (z : ∀ v, α v) :
    pr M (fun r => ∀ W ∈ C, eval r (doObsPa G U z W) W = z W) =
      (doModel M.toCM (Uᶜ \ C) (fun v => z v.1)).marginal C (fun v => z v.1) := by
  rw [← prob_world, prob_eq_pr]
  refine pr_congr M fun r => ?_
  rw [factor_iff_world U hroot hC z r, holds_world_iff]
  have e : ofAssign (fun v : {v // v ∈ Uᶜ \ C} => z v.1) = ofSet (Uᶜ \ C) z := by
    funext u
    by_cases h : u ∈ Uᶜ \ C <;> simp [ofAssign, ofSet, h]
  rw [e]
  constructor
  · intro h
    funext W
    exact h W.1 W.2
  · intro h W hW
    exact congrFun h ⟨W, hW⟩

variable (G) in
/-- The latent parents of the vertices of `C`. -/
def latPa (C : Finset V) : Finset V :=
  U.filter fun u => ∃ W ∈ C, G.edge u W

omit [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)] in
/-- **A ctf-factor of `C` depends only on the response functions of `C` and of its latent
parents.** -/
theorem dependsOn_factor (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u) (C : Finset V)
    (z : ∀ v, α v) :
    DependsOn (fun r : Profile G α => ∀ W ∈ C, eval r (doObsPa G U z W) W = z W)
      (C ∪ latPa G U C) := by
  intro r s hrs
  have key : ∀ W ∈ C, eval r (doObsPa G U z W) W = eval s (doObsPa G U z W) W := by
    intro W hW
    have hWpa : W ∉ G.parents W := fun h => G.not_self_edge W (mem_parents.mp h)
    rw [eval_of_none r (show doObsPa G U z W W = none by simp [doObsPa, hWpa]),
      eval_of_none s (show doObsPa G U z W W = none by simp [doObsPa, hWpa]),
      hrs W (Finset.mem_union_left _ hW)]
    congr 1
    funext P
    by_cases hPU : P.1 ∈ U
    · have hx : doObsPa G U z W P.1 = none := by simp [doObsPa, hPU]
      have hPl : P.1 ∈ latPa G U C :=
        Finset.mem_filter.mpr ⟨hPU, W, hW, mem_parents.mp P.2⟩
      rw [eval_of_none r hx, eval_of_none s hx, hrs P.1 (Finset.mem_union_right _ hPl)]
      congr 1
      funext p
      exact absurd (mem_parents.mp p.2) (hroot _ hPU _)
    · rw [eval_of_some r (show doObsPa G U z W P.1 = some (z P.1) by simp [doObsPa, P.2, hPU]),
        eval_of_some s (show doObsPa G U z W P.1 = some (z P.1) by simp [doObsPa, P.2, hPU])]
  exact forall₂_congr fun W hW => by rw [key W hW]

end PearlDoCalculus.Ctf
