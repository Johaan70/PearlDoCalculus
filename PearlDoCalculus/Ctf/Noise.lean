/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.Ctf.Model

/-!
# Structural models with noise (phase V, unit V3b)

The library's structural model, `SCM`, is in response-function form: each vertex draws a
function from the values of its parents to its own value, independently of the other
vertices. The textbook form (SP08 Def. 1, p. 1943; Pearl (2009) Def. 4, p. 120) has noise
and equations instead: each vertex `v` has a noise variable `n_v` with a law of its own,
and a deterministic function `f_v(n_v, pa_v)`. This file defines that form, with any
finite noise types and any functions (`NoiseSCM`), solves its equations under an
intervention by recursion on the rank (`NoiseSCM.solve`), and gives a conjunction of
counterfactual events the total weight of the noise values on which every event holds
(`NoiseSCM.prob`, SP08 p. 1944: `P(γ) = Σ_{u ⊨ γ} P(u)`).

**The result.** A noise model and its response-function form, in which `v` draws the
function `f_v(n_v, ·)` (`NoiseSCM.toSCM`), give every query the same probability
(`NoiseSCM.prob_eq`). Conversely every `SCM` is a noise model whose noise is the response
function (`NoiseSCM.ofSCM`, `NoiseSCM.prob_ofSCM`). So the two classes of models define the
same counterfactual laws.

The noises of different vertices are independent, as in the semi-Markovian models of
SP08 once each shared background variable is a latent vertex of the graph.

**Main results.** `Ctf.NoiseSCM`, `Ctf.NoiseSCM.solve`, `Ctf.NoiseSCM.prob`,
`Ctf.NoiseSCM.toSCM`, `Ctf.NoiseSCM.solve_eq_eval`, `Ctf.NoiseSCM.prob_eq`,
`Ctf.NoiseSCM.ofSCM`, `Ctf.NoiseSCM.prob_ofSCM`.
-/

@[expose] public section

open PearlDoCalculus DAG Classical
open scoped ENNReal

namespace PearlDoCalculus.Ctf

variable {V : Type} [DecidableEq V] [Fintype V]

/-- **A structural causal model with noise**: each vertex `v` has a finite noise type
`N v` with a law `noise v`, and a deterministic function `f v` of its noise and of the
values of its parents. The noises are independent across vertices. -/
structure NoiseSCM (G : DAG V) (α : V → Type) where
  /-- The noise type of `v`. -/
  N : V → Type
  /-- The noise types are finite. -/
  fin : ∀ v, Fintype (N v)
  /-- The law of the noise of `v`. -/
  noise : ∀ v, PMF (N v)
  /-- The equation of `v`: its value from its noise and the values of its parents. -/
  f : ∀ v, N v → PaVal G α v → α v

attribute [instance] NoiseSCM.fin

namespace NoiseSCM

variable {G : DAG V} {α : V → Type} (M : NoiseSCM G α)

/-- **The solution of the equations** for the noise values `n` under the intervention `x`:
the value `x` gives `v`, or the equation of `v` at the solution for its parents. -/
def solve (n : ∀ v, M.N v) (x : Interv α) (v : V) : α v :=
  match x v with
  | some a => a
  | none => M.f v (n v) (fun u => solve n x u.1)
termination_by G.rank v
decreasing_by exact G.rank_strict_mono _ _ (mem_parents.mp u.2)

/-- **The probability of a conjunction of counterfactual events**: the total weight of
the noise values on which every event holds. -/
noncomputable def prob (γ : List (Atom α)) : ℝ≥0∞ :=
  ∑' n : (∀ v, M.N v), if (∀ e ∈ γ, M.solve n e.x e.v = e.val) then ∏ v, M.noise v (n v) else 0

/-- The response functions the noise values `n` give. -/
def profileOf (n : ∀ v, M.N v) : Profile G α := fun v => M.f v (n v)

/-- **The response-function form**: `v` draws the function `f_v(n_v, ·)`. -/
noncomputable def toSCM : SCM G α := ⟨fun v => (M.noise v).map (M.f v)⟩

/-- **Solving the equations is evaluating the response functions** of the same unit. -/
theorem solve_eq_eval (n : ∀ v, M.N v) (x : Interv α) (v : V) :
    M.solve n x v = eval (M.profileOf n) x v := by
  obtain ⟨k, hk⟩ : ∃ k, G.rank v = k := ⟨_, rfl⟩
  induction k using Nat.strong_induction_on generalizing v with
  | _ k ih =>
    cases hx : x v with
    | some a =>
      rw [eval_of_some _ hx, solve, hx]
    | none =>
      rw [eval_of_none _ hx, solve, hx]
      simp only [profileOf]
      congr 1
      funext u
      exact ih _ (hk ▸ G.rank_strict_mono _ _ (mem_parents.mp u.2)) u.1 rfl

variable [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)]

/-- The noise values that give the unit `r` carry the weight of `r` in the response
form. -/
theorem sum_profileOf (r : Profile G α) :
    ∑ n : (∀ v, M.N v), (if M.profileOf n = r then ∏ v, M.noise v (n v) else 0) =
      weight M.toSCM r := by
  set F : ∀ v, M.N v → ℝ≥0∞ := fun v ν => if M.f v ν = r v then M.noise v ν else 0
  have hterm : ∀ n : (∀ v, M.N v),
      (if M.profileOf n = r then ∏ v, M.noise v (n v) else 0) = ∏ v, F v (n v) := by
    intro n
    by_cases h : M.profileOf n = r
    · rw [if_pos h]
      refine Finset.prod_congr rfl fun v _ => ?_
      have hv : M.f v (n v) = r v := congrFun h v
      simp only [F]
      rw [if_pos hv]
    · rw [if_neg h]
      obtain ⟨v, hv⟩ : ∃ v, M.f v (n v) ≠ r v := not_forall.mp fun hc => h (funext hc)
      exact (Finset.prod_eq_zero (Finset.mem_univ v) (by simp only [F, if_neg hv])).symm
  rw [Finset.sum_congr rfl fun n _ => hterm n, ← Fintype.prod_sum F, weight]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [toSCM, PMF.map_apply, tsum_fintype]
  exact Finset.sum_congr rfl fun ν _ => by
    simp only [F]
    by_cases h : M.f v ν = r v
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (Ne.symm h)]

/-- **A noise model and its response-function form give every counterfactual query the
same probability.** -/
theorem prob_eq (γ : List (Atom α)) : M.prob γ = Ctf.prob M.toSCM γ := by
  have h1 : ∀ n : (∀ v, M.N v),
      (∀ e ∈ γ, M.solve n e.x e.v = e.val) ↔ Holds (M.profileOf n) γ := fun n => by
    simp only [Holds, solve_eq_eval]
  rw [prob, Ctf.prob, tsum_fintype, tsum_fintype]
  simp only [h1]
  have hsplit : ∀ n : (∀ v, M.N v),
      (if Holds (M.profileOf n) γ then ∏ v, M.noise v (n v) else 0) =
        ∑ r : Profile G α, if M.profileOf n = r then
          (if Holds r γ then ∏ v, M.noise v (n v) else 0) else 0 := by
    intro n
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
  rw [Finset.sum_congr rfl fun n _ => hsplit n, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hr : Holds r γ
  · rw [if_pos hr, ← sum_profileOf]
    exact Finset.sum_congr rfl fun n _ => by rw [if_pos hr]
  · rw [if_neg hr]
    exact Finset.sum_eq_zero fun n _ => by rw [if_neg hr, ite_self]

/-- **Every response-function model is a noise model**: the noise of `v` is its response
function, and the equation applies it. -/
noncomputable def ofSCM (M : SCM G α) :
    NoiseSCM G α where
  N v := Resp G α v
  fin _ := inferInstance
  noise := M.resp
  f _ g pa := g pa

/-- The response form of `ofSCM M` is `M` itself, so the two give every query the same
probability. -/
theorem prob_ofSCM (M : SCM G α) (γ : List (Atom α)) :
    (ofSCM M).prob γ = Ctf.prob M γ := by
  rw [prob_eq]
  congr 1
  change SCM.mk (fun v => (M.resp v).map (fun g => g)) = M
  cases M
  congr 1
  funext v
  exact PMF.map_id _

end NoiseSCM

end PearlDoCalculus.Ctf
