/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.DoCalculus

/-!
# Structural causal models and counterfactuals (phase 4, unit M1)

A `CausalModel` gives each vertex a kernel `P(v | pa)`: one law for each value of the
parents. That does not determine counterfactuals (`docs/design-phase4.md`, item 1): a
counterfactual can read the mechanism of one vertex at two parent values in one unit, and
the kernels say nothing about how the two readings are coupled. This file defines the
models that do determine them.

**The model.** A structural causal model in response-function form (`SCM`) gives each
vertex `v`, latents included, a law `resp v` on its *response functions*, the functions
from the values of its parents to a value of `v` (`Resp`). The laws are independent across
vertices. A *unit* is a choice of one response function per vertex (`Profile`), with
weight `∏ v, resp v (r v)` (`weight`). Every finite SCM in which each vertex has its own
noise, independent of the others, has this form: replace the noise of `v` by the response
function it induces.

**Potential responses.** An intervention (`Interv`) gives a value to some vertices. The
potential response `eval r x v` of `v` in unit `r` under `x` is the value of `x` at `v` if
`x` sets `v`, and otherwise the response function of `v` at the potential responses of its
parents, by recursion on the rank. A counterfactual event (`Atom`) says that `v` takes the
value `val` under `x`; a list of events, possibly under different interventions, is read on
the same unit. `prob M γ` is the total weight of the units on which every event of `γ`
holds: `P(γ) = Σ_{r ⊨ γ} P(r)`.

**The link with `CausalModel`.** The kernel of `v` is the law of its response function at
one argument (`toCM`). Conversely every `CausalModel` is the kernel of the model in which
the values at different arguments are independent (`ofCM`, the construction of A8's
`respLaw` at every vertex, `toCM_ofCM`). Events under one intervention are interventional
laws (`prob_world`): the potential responses under `do(X = x)` have the joint law of
`doModel (toCM M) X x`. So the results of phases 0 to 3, about kernels, are statements
about every SCM with those kernels; counterfactual statements in several worlds are new.

**Main results.** `SCM`, `Profile`, `Interv`, `eval`, `Atom`, `prob`, `toCM`, `ofCM`,
`toCM_ofCM`, `evalAll_eq_iff`, `sum_evalAll`, `prob_world`.
-/

@[expose] public section

open PearlDoCalculus DAG DAG.CausalModel DoCalculus Classical
open scoped ENNReal

namespace PearlDoCalculus.Ctf

variable {V : Type} [DecidableEq V] [Fintype V]

/-! ## Models, units and interventions -/

section defs

variable (G : DAG V) (α : V → Type)

/-- The values of the parents of `v`: the argument of its response function. -/
abbrev PaVal (v : V) : Type := ∀ u : {u // u ∈ G.parents v}, α u.1

/-- The response functions of `v`. -/
abbrev Resp (v : V) : Type := PaVal G α v → α v

/-- A unit: one response function for each vertex. -/
abbrev Profile : Type := ∀ v, Resp G α v

/-- **A structural causal model in response-function form**: a law on the response
functions of each vertex, latents included, independent across vertices. -/
structure SCM where
  /-- The law of the response functions of `v`. -/
  resp : ∀ v, PMF (Resp G α v)

/-- An intervention: a value for some of the vertices, `none` for the others. -/
abbrev Interv : Type := ∀ v, Option (α v)

/-- A counterfactual event `v_x = val`: `v` takes the value `val` under the intervention
`x`. -/
structure Atom where
  /-- The vertex. -/
  v : V
  /-- The intervention (the world). -/
  x : Interv α
  /-- The value. -/
  val : α v

end defs

variable {G : DAG V} {α : V → Type}

/-- **The potential response** `v_x(r)` of every vertex `v` in the unit `r` under the
intervention `x`: the value `x` gives `v`, or the response function of `v` at the potential
responses of its parents. -/
def eval (r : Profile G α) (x : Interv α) (v : V) : α v :=
  match x v with
  | some a => a
  | none => r v (fun u => eval r x u.1)
termination_by G.rank v
decreasing_by exact G.rank_strict_mono _ _ (mem_parents.mp u.2)

/-- An intervened vertex takes the value it is given. -/
theorem eval_of_some (r : Profile G α) {x : Interv α} {v : V} {a : α v} (h : x v = some a) :
    eval r x v = a := by
  rw [eval]
  split
  · rename_i b hb
    exact Option.some.inj (hb.symm.trans h)
  · rename_i hb
    exact absurd (hb.symm.trans h) (by simp)

/-- A vertex that is not intervened on applies its response function. -/
theorem eval_of_none (r : Profile G α) {x : Interv α} {v : V} (h : x v = none) :
    eval r x v = r v (fun u => eval r x u.1) := by
  rw [eval]
  split
  · rename_i b hb
    exact absurd (hb.symm.trans h) (by simp)
  · rfl

/-- The weight of a unit: the product of the laws of its response functions. -/
noncomputable def weight (M : SCM G α) (r : Profile G α) : ℝ≥0∞ :=
  ∏ v, M.resp v (r v)

/-- Every event of `γ` holds in the unit `r`. -/
def Holds (r : Profile G α) (γ : List (Atom α)) : Prop :=
  ∀ e ∈ γ, eval r e.x e.v = e.val

/-- **The probability of a conjunction of counterfactual events**, possibly in several
worlds: the total weight of the units on which every event holds. -/
noncomputable def prob (M : SCM G α) (γ : List (Atom α)) : ℝ≥0∞ :=
  ∑' r, if Holds r γ then weight M r else 0

/-! ## Kernels -/

variable [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)]

/-- **The kernels of a structural model**: the law of the response function of `v` at one
argument. -/
noncomputable def SCM.toCM (M : SCM G α) : G.CausalModel α where
  fin := inferInstance
  deq := inferInstance
  kernel v pa := (M.resp v).map (fun f => f pa)

theorem toCM_kernel (M : SCM G α) (v : V) (pa : PaVal G α v) (b : α v) :
    M.toCM.kernel v pa b = ∑ f : Resp G α v, if f pa = b then M.resp v f else 0 := by
  change ((M.resp v).map (fun f => f pa)) b = _
  rw [PMF.map_apply, tsum_fintype]
  exact Finset.sum_congr rfl fun f _ => by
    by_cases h : f pa = b
    · rw [if_pos h.symm, if_pos h]
    · rw [if_neg (Ne.symm h), if_neg h]

/-- **The independent coupling** of the kernels of `v`: the values of the response
function at different arguments are independent, each with the law of the kernel there.
This is A8's `respLaw`, at a vertex of any kind. -/
noncomputable def indepLaw (M : G.CausalModel α) (v : V) : PMF (Resp G α v) :=
  PMF.ofFintype (fun f => ∏ π, M.kernel v π (f π)) <|
    (Fintype.prod_sum fun π (a : α v) => M.kernel v π a).symm.trans
      (Finset.prod_eq_one fun _ _ => (tsum_fintype _).symm.trans (PMF.tsum_coe _))

theorem indepLaw_apply (M : G.CausalModel α) (v : V) (f : Resp G α v) :
    indepLaw M v f = ∏ π, M.kernel v π (f π) := rfl

/-- One coordinate of the independent coupling has the law of the kernel there. -/
theorem sum_indepLaw (M : G.CausalModel α) (v : V) (π₀ : PaVal G α v) (b : α v) :
    ∑ f : Resp G α v, (if f π₀ = b then indepLaw M v f else 0) = M.kernel v π₀ b := by
  set F : ∀ _ : PaVal G α v, α v → ℝ≥0∞ := fun π a =>
    if π = π₀ then (if a = b then M.kernel v π a else 0) else M.kernel v π a
  have hterm : ∀ f : Resp G α v,
      (if f π₀ = b then indepLaw M v f else 0) = ∏ π, F π (f π) := by
    intro f
    rw [indepLaw_apply]
    split_ifs with h
    · refine Finset.prod_congr rfl fun π _ => ?_
      simp only [F]
      split_ifs with h1 h2
      · rfl
      · exact absurd (h1 ▸ h) h2
      · rfl
    · refine (Finset.prod_eq_zero (Finset.mem_univ π₀) ?_).symm
      simp only [F, if_pos, if_neg h]
  refine (Finset.sum_congr rfl fun f _ => hterm f).trans
    ((Fintype.prod_sum F).symm.trans ?_)
  rw [Finset.prod_eq_single π₀]
  · simp only [F, if_pos]
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
  · intro π _ hπ
    simp only [F, if_neg hπ]
    exact (tsum_fintype _).symm.trans (PMF.tsum_coe _)
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **The structural model with independent coupling** of the kernels of `M`. -/
noncomputable def ofCM (M : G.CausalModel α) : SCM G α :=
  ⟨indepLaw M⟩

omit [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)] in
/-- Two causal models with the same kernels are equal (the instances are subsingletons). -/
theorem cm_ext {A B : G.CausalModel α} (h : A.kernel = B.kernel) : A = B := by
  cases A with
  | mk f₁ d₁ k₁ =>
    cases B with
    | mk f₂ d₂ k₂ =>
      change k₁ = k₂ at h
      subst h
      have e₁ : f₁ = f₂ := funext fun v => Subsingleton.elim _ _
      have e₂ : d₁ = d₂ := funext fun v => Subsingleton.elim _ _
      subst e₁
      subst e₂
      rfl

/-- **Every `CausalModel` is the kernel of a structural model.** -/
theorem toCM_ofCM (M : G.CausalModel α) : (ofCM M).toCM = M := by
  refine cm_ext ?_
  funext v pa
  ext b
  rw [toCM_kernel]
  exact sum_indepLaw M v pa b

/-! ## One world: interventional laws -/

/-- The intervention `do(X = x)`. -/
def ofAssign {X : Finset V} (x : Assignment (α := α) X) : Interv α :=
  fun v => if h : v ∈ X then some (x ⟨v, h⟩) else none

/-- The events `Y_x = y`: every vertex of `Y` under the intervention `do(X = x)`. -/
noncomputable def world {X Y : Finset V} (x : Assignment (α := α) X)
    (y : Assignment (α := α) Y) : List (Atom α) :=
  Y.attach.toList.map fun v => ⟨v.1, ofAssign x, y v⟩

/-- The potential responses of all vertices, as an assignment. -/
def evalAll (r : Profile G α) (x : Interv α) : Assignment (α := α) (Finset.univ : Finset V) :=
  fun v => eval r x v.1

/-- The arguments of the response function of `v`, read from an assignment. -/
def argOf (t : Assignment (α := α) (Finset.univ : Finset V)) (v : V) : PaVal G α v :=
  t.restrict (Finset.subset_univ _)

omit [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)] in
/-- **The fibre of the evaluation under `do(X = x)`**: the potential responses are `t`
exactly when `t` agrees with `x` on `X`, and every other vertex's response function gives
`t v` at the arguments read from `t`. -/
theorem evalAll_eq_iff (r : Profile G α) {X : Finset V} (x : Assignment (α := α) X)
    (t : Assignment (α := α) (Finset.univ : Finset V)) :
    evalAll r (ofAssign x) = t ↔
      (∀ v (hv : v ∈ X), t ⟨v, Finset.mem_univ v⟩ = x ⟨v, hv⟩) ∧
        ∀ v, v ∉ X → r v (argOf t v) = t ⟨v, Finset.mem_univ v⟩ := by
  constructor
  · rintro rfl
    refine ⟨fun v hv => ?_, fun v hv => ?_⟩
    · exact eval_of_some r (by simp [ofAssign, hv])
    · exact (eval_of_none r (by simp [ofAssign, hv])).symm
  · rintro ⟨hX, hr⟩
    funext ⟨v, hv⟩
    obtain ⟨n, hn⟩ : ∃ n, G.rank v = n := ⟨_, rfl⟩
    induction n using Nat.strong_induction_on generalizing v with
    | _ n ih =>
      change eval r (ofAssign x) v = t ⟨v, hv⟩
      by_cases hvX : v ∈ X
      · rw [eval_of_some r (show ofAssign x v = some (x ⟨v, hvX⟩) by simp [ofAssign, hvX])]
        exact (hX v hvX).symm
      · rw [eval_of_none r (show ofAssign x v = none by simp [ofAssign, hvX])]
        have e : (fun u : {u // u ∈ G.parents v} => eval r (ofAssign x) u.1) = argOf t v :=
          funext fun u => ih _ (hn ▸ G.rank_strict_mono _ _ (mem_parents.mp u.2)) u.1
            (Finset.mem_univ _) rfl
        rw [e]
        exact hr v hvX

/-- The units are finite. -/
instance fintypeProfile : Fintype (Profile G α) :=
  inferInstanceAs (Fintype (∀ v, Resp G α v))

/-- The full assignments are finite. -/
instance fintypeAssignUniv : Fintype (Assignment (α := α) (Finset.univ : Finset V)) :=
  inferInstanceAs (Fintype (∀ v : {v // v ∈ (Finset.univ : Finset V)}, α v.1))

/-- **The joint law of the potential responses under `do(X = x)`** is the joint of
`doModel (toCM M) X x`. -/
theorem sum_evalAll (M : SCM G α) {X : Finset V} (x : Assignment (α := α) X)
    (t : Assignment (α := α) (Finset.univ : Finset V)) :
    ∑ r : Profile G α, (if evalAll r (ofAssign x) = t then weight M r else 0) =
      (doModel M.toCM X x).fullJoint t := by
  set F : ∀ v, Resp G α v → ℝ≥0∞ := fun v f =>
    if hv : v ∈ X then (if t ⟨v, Finset.mem_univ v⟩ = x ⟨v, hv⟩ then M.resp v f else 0)
    else (if f (argOf t v) = t ⟨v, Finset.mem_univ v⟩ then M.resp v f else 0)
  have hterm : ∀ r : Profile G α,
      (if evalAll r (ofAssign x) = t then weight M r else 0) = ∏ v, F v (r v) := by
    intro r
    by_cases h : evalAll r (ofAssign x) = t
    · obtain ⟨hX, hr⟩ := (evalAll_eq_iff r x t).mp h
      rw [if_pos h, weight]
      refine Finset.prod_congr rfl fun v _ => ?_
      simp only [F]
      by_cases hv : v ∈ X
      · rw [dif_pos hv, if_pos (hX v hv)]
      · rw [dif_neg hv, if_pos (hr v hv)]
    · rw [if_neg h]
      have : ¬ ((∀ v (hv : v ∈ X), t ⟨v, Finset.mem_univ v⟩ = x ⟨v, hv⟩) ∧
          ∀ v, v ∉ X → r v (argOf t v) = t ⟨v, Finset.mem_univ v⟩) :=
        fun h' => h ((evalAll_eq_iff r x t).mpr h')
      rw [not_and_or] at this
      rcases this with h1 | h1
      · push Not at h1
        obtain ⟨v, hv, hne⟩ := h1
        refine (Finset.prod_eq_zero (Finset.mem_univ v) ?_).symm
        simp only [F, dif_pos hv, if_neg hne]
      · push Not at h1
        obtain ⟨v, hv, hne⟩ := h1
        refine (Finset.prod_eq_zero (Finset.mem_univ v) ?_).symm
        simp only [F, dif_neg hv, if_neg hne]
  rw [Finset.sum_congr rfl fun r _ => hterm r, ← Fintype.prod_sum, fullJoint_apply_prod]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [kfac_doModel]
  by_cases hv : v ∈ X
  · rw [dif_pos hv]
    simp only [F, dif_pos hv]
    by_cases hx : t ⟨v, Finset.mem_univ v⟩ = x ⟨v, hv⟩
    · simp only [if_pos hx]
      exact (tsum_fintype _).symm.trans (PMF.tsum_coe _)
    · simp only [if_neg hx, Finset.sum_const_zero]
  · rw [dif_neg hv, kfac_univ, toCM_kernel]
    simp only [F, dif_neg hv]
    rfl

omit [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)] in
/-- The events `Y_x = y` hold exactly when the potential responses restrict to `y`. -/
theorem holds_world_iff (r : Profile G α) {X Y : Finset V} (x : Assignment (α := α) X)
    (y : Assignment (α := α) Y) :
    Holds r (world x y) ↔ (evalAll r (ofAssign x)).restrict (Finset.subset_univ Y) = y := by
  constructor
  · intro h
    funext v
    exact h ⟨v.1, ofAssign x, y v⟩ (List.mem_map.mpr ⟨v, Finset.mem_toList.mpr
      (Finset.mem_attach _ _), rfl⟩)
  · rintro h e he
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp he
    exact congrFun h v

/-- **Events in one world are interventional laws**: `P(Y_x = y)` is the marginal on `Y`
of `doModel (toCM M) X x`. -/
theorem prob_world (M : SCM G α) {X Y : Finset V} (x : Assignment (α := α) X)
    (y : Assignment (α := α) Y) :
    prob M (world x y) = (doModel M.toCM X x).marginal Y y := by
  rw [prob, tsum_fintype, marginal, PMF.map_apply, tsum_fintype]
  simp only [holds_world_iff]
  have hsplit : ∀ r : Profile G α,
      (if (evalAll r (ofAssign x)).restrict (Finset.subset_univ Y) = y then weight M r else 0) =
        ∑ t : Assignment (α := α) (Finset.univ : Finset V),
          if evalAll r (ofAssign x) = t then
            (if y = t.restrict (Finset.subset_univ Y) then weight M r else 0) else 0 := by
    intro r
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
    by_cases h : (evalAll r (ofAssign x)).restrict (Finset.subset_univ Y) = y
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (Ne.symm h)]
  rw [Finset.sum_congr rfl fun r _ => hsplit r, Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases h : y = t.restrict (Finset.subset_univ Y)
  · simp only [if_pos h]
    exact sum_evalAll M x t
  · simp only [if_neg h, ite_self, Finset.sum_const_zero]

end PearlDoCalculus.Ctf
