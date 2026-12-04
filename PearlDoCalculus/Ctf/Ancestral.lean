/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.Ctf.Axioms
public import PearlDoCalculus.IdAlgo

/-!
# Minimization and the ancestral factorization, pointwise (phase 4, unit M4)

The first steps of the counterfactual check of Correa, Lee and Bareinboim (2021),
`docs/design-phase4.md` item 4, as statements about the potential responses of one unit.

* **Interventional minimization** (CLB21 Lemma 2): `Y_x = Y_z` where `z` keeps the part of
  `x` on the ancestors of `Y` in `G_{X̄}`, the graph with the edges into `X` removed. The
  set is `ancCut G X v`, computed by the library's `IdAlgo.ancIn` on `cutIn G X`, and the
  minimized intervention is `minimize G x v` (`eval_minimize`). The proof is locality with
  closure required only at vertices that are not intervened (`eval_local_cut`).
* **The ancestral set factorization** (CLB21 Theorem 1), one event at a time: a vertex
  that `t` does not set applies its response function to its parents' potential
  responses, and each parent's potential response is the one under the intervention
  minimized for that parent (`eval_eq_parVal`). So an event `W_t = w` equals the event
  `W_{pa} = w` in which exactly the parents of `W` are set (`doPa`, `eval_doPa`), as soon
  as the parents take the values `pa`. The check of unit M5 applies this to a whole
  ancestral set of events.
* **Marginalization**: `P(γ) = Σ_a P(v_x = a, γ)` (`prob_eq_sum`), the sums over the
  values of the ancestors that the query does not mention.

**Main results.** `eval_local_cut`, `Interv.dom`, `ancCut`, `ancCut_closed`, `minimize`,
`eval_minimize`, `parVal`, `eval_eq_parVal`, `doPa`, `eval_doPa`, `prob_eq_sum`.
-/

@[expose] public section

open PearlDoCalculus DAG DAG.CausalModel DoCalculus Classical
open scoped ENNReal

namespace PearlDoCalculus.Ctf

variable {V : Type} [DecidableEq V] [Fintype V] {G : DAG V} {α : V → Type}

/-! ## Locality with intervened vertices -/

/-- **Locality, with closure only where nothing is intervened.** On a set `S` that
contains the parents of each of its vertices that `x` does not set, the potential
responses depend only on the interventions on `S`. -/
theorem eval_local_cut (r : Profile G α) {x x' : Interv α} (S : V → Prop)
    (hS : ∀ u, S u → x u = none → ∀ p ∈ G.parents u, S p) (hx : ∀ u, S u → x u = x' u) :
    ∀ u, S u → eval r x u = eval r x' u := by
  intro u hu
  obtain ⟨n, hn⟩ : ∃ n, G.rank u = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing u with
  | _ n ih =>
    cases h : x u with
    | some a =>
      rw [eval_of_some r h, eval_of_some r ((hx u hu).symm.trans h)]
    | none =>
      rw [eval_of_none r h, eval_of_none r ((hx u hu).symm.trans h)]
      congr 1
      funext p
      exact ih _ (hn ▸ G.rank_strict_mono _ _ (mem_parents.mp p.2)) p.1
        (hS u hu h p.1 p.2) rfl

/-! ## Minimization (CLB21 Lemma 2) -/

/-- The vertices an intervention sets. -/
def Interv.dom (x : Interv α) : Finset V := Finset.univ.filter fun v => (x v).isSome = true

omit [DecidableEq V] in
theorem Interv.mem_dom {x : Interv α} {v : V} : v ∈ x.dom ↔ x v ≠ none := by
  simp [Interv.dom, Option.isSome_iff_ne_none]

variable (G) in
/-- **The ancestors of `v` in `G_{X̄}`**: the vertices with a directed path to `v` whose
vertices after the first are outside `X`. Computed by `IdAlgo.ancIn` on `cutIn G X`. -/
def ancCut (X : Finset V) (v : V) : Finset V :=
  IdAlgo.ancIn (cutIn G X) Finset.univ {v}

theorem mem_ancCut_self (X : Finset V) (v : V) : v ∈ ancCut G X v :=
  IdAlgo.anc_sup _ _ _ (Finset.mem_singleton_self v)

/-- The ancestors in `G_{X̄}` contain the parents of their vertices outside `X`. -/
theorem ancCut_closed {X : Finset V} {v u p : V} (hu : u ∈ ancCut G X v) (huX : u ∉ X)
    (hp : p ∈ G.parents u) : p ∈ ancCut G X v :=
  IdAlgo.anc_closed (cutIn G X) Finset.univ {v} (Finset.subset_univ _) p (Finset.mem_univ _)
    ⟨u, hu, show G.edge p u ∧ u ∉ X from ⟨mem_parents.mp hp, huX⟩⟩

variable (G) in
/-- **The minimized intervention for `v`**: `x` restricted to the ancestors of `v` in
`G_{X̄}`, where `X` is the set `x` intervenes on. -/
def minimize (x : Interv α) (v : V) : Interv α :=
  fun u => if u ∈ ancCut G x.dom v then x u else none

/-- **Interventional minimization** (CLB21 Lemma 2): `Y_x = Y_z`. -/
theorem eval_minimize (r : Profile G α) (x : Interv α) (v : V) :
    eval r (minimize G x v) v = eval r x v := by
  refine (eval_local_cut r (fun u => u ∈ ancCut G x.dom v) (fun u hu hxu p hp => ?_)
    (fun u hu => ?_) v (mem_ancCut_self _ v)).symm
  · exact ancCut_closed hu (fun h => Interv.mem_dom.mp h hxu) hp
  · simp [minimize, hu]

theorem minimize_self (x : Interv α) (v : V) : minimize G x v v = x v := by
  simp [minimize, mem_ancCut_self]

/-! ## One event of an ancestral set (CLB21 Theorem 1) -/

/-- The potential responses of the parents of `W` under `t`, each under the intervention
minimized for it. -/
def parVal (r : Profile G α) (t : Interv α) (W : V) : PaVal G α W :=
  fun P => eval r (minimize G t P.1) P.1

/-- **A vertex that `t` does not set** applies its response function to the minimized
potential responses of its parents. -/
theorem eval_eq_parVal (r : Profile G α) (t : Interv α) {W : V} (h : t W = none) :
    eval r t W = r W (parVal r t W) := by
  rw [eval_of_none r h]
  congr 1
  funext P
  exact (eval_minimize r t P.1).symm

/-- **The intervention on exactly the parents of `W`**, at the values `pa`. -/
def doPa {W : V} (pa : PaVal G α W) : Interv α :=
  fun u => if h : u ∈ G.parents W then some (pa ⟨u, h⟩) else none

/-- **A ctf-factor event is a response event**: `W_{pa}` is the response function of `W`
at `pa`. -/
theorem eval_doPa (r : Profile G α) {W : V} (pa : PaVal G α W) :
    eval r (doPa pa) W = r W pa := by
  have hW : W ∉ G.parents W := fun h => G.not_self_edge W (mem_parents.mp h)
  rw [eval_of_none r (by simp [doPa, hW])]
  congr 1
  funext P
  exact eval_of_some r (by simp [doPa, P.2])

/-- **The ancestral factorization, one event**: if the parents of `W` take the values
`pa` under `t`, then `W_t = w` holds exactly when `W_{pa} = w` does. -/
theorem eval_eq_doPa (r : Profile G α) (t : Interv α) {W : V} (h : t W = none)
    {pa : PaVal G α W} (hpa : parVal r t W = pa) : eval r t W = eval r (doPa pa) W := by
  rw [eval_eq_parVal r t h, hpa, eval_doPa]

/-! ## Marginalization -/

/-- **Marginalization**: `P(γ) = Σ_a P(v_x = a, γ)`. -/
theorem prob_eq_sum [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)] (M : SCM G α)
    (γ : List (Atom α)) (v : V) (x : Interv α) :
    prob M γ = ∑ a : α v, prob M (⟨v, x, a⟩ :: γ) := by
  simp only [prob, tsum_fintype]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hcons : ∀ a : α v, Holds r (⟨v, x, a⟩ :: γ) ↔ eval r x v = a ∧ Holds r γ := by
    intro a
    simp only [Holds, List.mem_cons, forall_eq_or_imp]
  simp only [hcons]
  have : ∀ a : α v, (if eval r x v = a ∧ Holds r γ then weight M r else 0) =
      if eval r x v = a then (if Holds r γ then weight M r else 0) else 0 := by
    intro a
    by_cases h1 : eval r x v = a <;> by_cases h2 : Holds r γ <;> simp [h1, h2]
  simp only [this]
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]

end PearlDoCalculus.Ctf
