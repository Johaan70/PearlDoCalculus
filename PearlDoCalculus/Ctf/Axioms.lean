/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.Ctf.Model

/-!
# The Galles–Pearl axioms (phase 4, unit M3)

Galles and Pearl (1998) state three properties of counterfactuals in causal models, and
prove that composition and effectiveness are complete for recursive models
(`docs/design-phase4.md`, item 2). Here they are theorems about the potential responses
`eval` of a structural model, pointwise in the unit, and then about `prob`.

* **Effectiveness** (Property 2, `X_{xw}(u) = x`): an intervened vertex takes the value it
  is given (`effectiveness`).
* **Composition** (Property 1, `W_x(u) = w ⟹ Y_{xw}(u) = Y_x(u)`): adding to an
  intervention the values the vertices take anyway changes nothing. The general form is
  `eval_eq_of_agrees`: two interventions give the same potential responses if, at every
  vertex, the second either agrees with the first or sets the value the first produces.
  Property 1 is `composition_single`, and the form for sets is `composition`, with the
  union of interventions `Interv.union`.
* **Consistency** (Corollary 1, `X(u) = x ⟹ Y(u) = Y_x(u)`): composition with nothing
  intervened (`consistency`).
* **Exclusion**: the potential responses on a set closed under parents depend only on the
  intervention on that set (`eval_local`, `exclusion`).
* **Reversibility** (Property 3, `Y_{xw}(u) = y ∧ W_{xy}(u) = w ⟹ Y_x(u) = y`). In a
  recursive model it follows from composition, as Galles and Pearl remark (p. 11). If `w`
  has no smaller rank than `y`, then `w` is not an ancestor of `y`, so `Y_{xw} = Y_x` by
  exclusion. Otherwise `y` is not an ancestor of `w`, so `W_{xy} = W_x = w`, and
  composition gives `Y_{xw} = Y_x` (`reversibility`).

**In probability.** Effectiveness removes or falsifies an event under an intervention that
fixes its vertex (`prob_cons_of_eq`, `prob_cons_of_ne`). Consistency replaces events under
`do(X = x)` by observed events in the presence of the observations `X = x`
(`prob_consistency`). Adding events can only lower the probability (`prob_append_le`), so
a counterfactual in two worlds is bounded by each of its worlds' interventional laws
(`prob_two_worlds_le`).

**Main results.** `effectiveness`, `eval_eq_of_agrees`, `composition_single`,
`composition`, `consistency`, `eval_local`, `exclusion`, `reversibility`,
`prob_cons_of_eq`, `prob_cons_of_ne`, `prob_consistency`, `prob_append_le`,
`prob_two_worlds_le`.
-/

@[expose] public section

open PearlDoCalculus DAG DAG.CausalModel DoCalculus Classical
open scoped ENNReal

namespace PearlDoCalculus.Ctf

variable {V : Type} [DecidableEq V] [Fintype V] {G : DAG V} {α : V → Type}

/-! ## Interventions -/

/-- No intervention: the factual world. -/
def noInt : Interv α := fun _ => none

/-- The union of two interventions; the first wins where both set a vertex. -/
def Interv.union (x z : Interv α) : Interv α := fun v => (x v).or (z v)

/-! ## The axioms, pointwise -/

/-- **Effectiveness** (Galles–Pearl, Property 2). -/
theorem effectiveness (r : Profile G α) {x : Interv α} {v : V} {a : α v}
    (h : x v = some a) : eval r x v = a :=
  eval_of_some r h

/-- **Composition, general form.** If at every vertex the intervention `x'` agrees with
`x`, or sets the value `x` produces there, the potential responses agree. -/
theorem eval_eq_of_agrees (r : Profile G α) {x x' : Interv α}
    (h : ∀ v, x' v = x v ∨ x' v = some (eval r x v)) : eval r x' = eval r x := by
  funext v
  obtain ⟨n, hn⟩ : ∃ n, G.rank v = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing v with
  | _ n ih =>
    rcases h v with h1 | h1
    · cases hx : x v with
      | some a =>
        rw [eval_of_some r hx, eval_of_some r (h1.trans hx)]
      | none =>
        rw [eval_of_none r hx, eval_of_none r (h1.trans hx)]
        congr 1
        funext u
        exact ih _ (hn ▸ G.rank_strict_mono _ _ (mem_parents.mp u.2)) u.1 rfl
    · exact eval_of_some r h1

/-- **Composition** (Galles–Pearl, Property 1): `W_x(u) = w ⟹ Y_{xw}(u) = Y_x(u)`, for
every `Y` at once. -/
theorem composition_single (r : Profile G α) (x : Interv α) {w : V} {a : α w}
    (h : eval r x w = a) : eval r (Function.update x w (some a)) = eval r x := by
  refine eval_eq_of_agrees r fun v => ?_
  by_cases hv : v = w
  · subst hv
    right
    rw [Function.update_self, h]
  · left
    exact Function.update_of_ne hv _ _

/-- **Composition for sets**: adding to `x` an intervention `z` that sets values the
vertices take under `x` anyway changes no potential response. -/
theorem composition (r : Profile G α) (x z : Interv α)
    (hz : ∀ v a, z v = some a → eval r x v = a) : eval r (x.union z) = eval r x := by
  refine eval_eq_of_agrees r fun v => ?_
  cases hx : x v with
  | some a =>
    left
    simp [Interv.union, hx]
  | none =>
    cases hzv : z v with
    | none =>
      left
      simp [Interv.union, hx, hzv]
    | some b =>
      right
      simp [Interv.union, hx, hzv, hz v b hzv]

/-- **Consistency** (Galles–Pearl, Corollary 1): if the vertices set by `x` take these
values in the factual world, every potential response under `x` is the factual value. -/
theorem consistency (r : Profile G α) (x : Interv α)
    (h : ∀ v a, x v = some a → eval r noInt v = a) : eval r x = eval r noInt := by
  have e : (noInt : Interv α).union x = x := funext fun v => rfl
  rw [← composition r noInt x h, e]

/-- **Locality.** On a set `S` closed under parents, the potential responses depend only
on the interventions on `S`. -/
theorem eval_local (r : Profile G α) {x x' : Interv α} (S : V → Prop)
    (hS : ∀ u, S u → ∀ p ∈ G.parents u, S p) (hx : ∀ u, S u → x u = x' u) :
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
        (hS u hu p.1 p.2) rfl

/-- **Exclusion**: an intervention on `w` outside a parent-closed set `S` does not change
the potential responses on `S`. -/
theorem exclusion (r : Profile G α) (x : Interv α) {w : V} (b : Option (α w))
    (S : V → Prop) (hS : ∀ u, S u → ∀ p ∈ G.parents u, S p) (hw : ¬ S w) {v : V}
    (hv : S v) : eval r (Function.update x w b) v = eval r x v := by
  refine eval_local r S hS (fun u hu => ?_) v hv
  have hne : u ≠ w := by
    rintro rfl
    exact hw hu
  exact Function.update_of_ne hne _ _

/-- The vertices of smaller rank than `y`, and `y`: a set closed under parents. -/
theorem below_closed (y : V) :
    ∀ u, (G.rank u < G.rank y ∨ u = y) → ∀ p ∈ G.parents u, G.rank p < G.rank y ∨ p = y := by
  rintro u (hu | rfl) p hp
  · exact Or.inl ((G.rank_strict_mono _ _ (mem_parents.mp hp)).trans hu)
  · exact Or.inl (G.rank_strict_mono _ _ (mem_parents.mp hp))

/-- **Reversibility** (Galles–Pearl, Property 3): `Y_{xw}(u) = y` and `W_{xy}(u) = w`
imply `Y_x(u) = y`. -/
theorem reversibility (r : Profile G α) (x : Interv α) {y w : V} (hyw : y ≠ w)
    {c : α y} {b : α w}
    (h₁ : eval r (Function.update x w (some b)) y = c)
    (h₂ : eval r (Function.update x y (some c)) w = b) : eval r x y = c := by
  by_cases hr : G.rank w < G.rank y
  · -- `y` is not an ancestor of `w`, so `W_{xy} = W_x`
    have hW : eval r x w = b := by
      rw [← h₂]
      refine (exclusion r x (some c) (fun u => G.rank u < G.rank w ∨ u = w)
        (below_closed w) ?_ (Or.inr rfl)).symm
      rintro (h | h)
      · exact absurd (hr.trans h) (lt_irrefl _)
      · exact hyw h
    rw [← h₁, composition_single r x hW]
  · -- `w` is not an ancestor of `y`, so `Y_{xw} = Y_x`
    rw [← h₁]
    refine (exclusion r x (some b) (fun u => G.rank u < G.rank y ∨ u = y)
      (below_closed y) ?_ (Or.inr rfl)).symm
    rintro (h | h)
    · exact hr h
    · exact hyw h.symm

/-! ## In probability -/

/-- The probability of a conjunction, rewritten when the events hold in the same units. -/
theorem prob_congr (M : SCM G α) {γ δ : List (Atom α)}
    (h : ∀ r, weight M r ≠ 0 → (Holds r γ ↔ Holds r δ)) : prob M γ = prob M δ := by
  refine tsum_congr fun r => ?_
  by_cases hw : weight M r = 0
  · simp [hw]
  · by_cases hg : Holds r γ
    · rw [if_pos hg, if_pos ((h r hw).mp hg)]
    · rw [if_neg hg, if_neg (fun hd => hg ((h r hw).mpr hd))]

/-- **Effectiveness, in probability**: an event `v_x = a` with `x v = some a` is always
true and can be dropped. -/
theorem prob_cons_of_eq (M : SCM G α) {x : Interv α} {v : V} {a : α v} (h : x v = some a)
    (γ : List (Atom α)) : prob M (⟨v, x, a⟩ :: γ) = prob M γ := by
  refine prob_congr M fun r _ => ?_
  simp only [Holds, List.mem_cons, forall_eq_or_imp]
  exact ⟨fun h' => h'.2, fun h' => ⟨eval_of_some r h, h'⟩⟩

/-- **Effectiveness, in probability**: an event `v_x = b` with `x v = some a` and `a ≠ b`
is impossible. -/
theorem prob_cons_of_ne (M : SCM G α) {x : Interv α} {v : V} {a b : α v}
    (h : x v = some a) (hab : a ≠ b) (γ : List (Atom α)) : prob M (⟨v, x, b⟩ :: γ) = 0 := by
  refine ENNReal.tsum_eq_zero.mpr fun r => ?_
  rw [if_neg]
  intro hh
  exact hab ((eval_of_some r h).symm.trans (hh _ List.mem_cons_self))

/-- The observed events `Y = y`. -/
noncomputable def obs {Y : Finset V} (y : Assignment (α := α) Y) : List (Atom α) :=
  Y.attach.toList.map fun v => ⟨v.1, noInt, y v⟩

theorem holds_obs_iff (r : Profile G α) {Y : Finset V} (y : Assignment (α := α) Y) :
    Holds r (obs y) ↔ ∀ v (hv : v ∈ Y), eval r noInt v = y ⟨v, hv⟩ := by
  constructor
  · intro h v hv
    exact h ⟨v, noInt, y ⟨v, hv⟩⟩ (List.mem_map.mpr ⟨⟨v, hv⟩, Finset.mem_toList.mpr
      (Finset.mem_attach _ _), rfl⟩)
  · rintro h e he
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp he
    exact h v.1 v.2

/-- **Consistency, in probability**: `P(Y_x = y, X = x) = P(Y = y, X = x)`. -/
theorem prob_consistency (M : SCM G α) {X Y : Finset V} (x : Assignment (α := α) X)
    (y : Assignment (α := α) Y) : prob M (world x y ++ obs x) = prob M (obs y ++ obs x) := by
  refine prob_congr M fun r _ => ?_
  have hw : ∀ r : Profile G α, Holds r (world x y) ↔ ∀ v (hv : v ∈ Y), eval r (ofAssign x) v = y ⟨v, hv⟩ :=
    fun r => by
      rw [holds_world_iff]
      exact ⟨fun h v hv => congrFun h ⟨v, hv⟩, fun h => funext fun v => h v.1 v.2⟩
  have happ : ∀ γ δ : List (Atom α), Holds r (γ ++ δ) ↔ Holds r γ ∧ Holds r δ := by
    intro γ δ
    simp only [Holds, List.mem_append]
    exact ⟨fun h => ⟨fun e he => h e (Or.inl he), fun e he => h e (Or.inr he)⟩,
      fun h e he => he.elim (h.1 e) (h.2 e)⟩
  rw [happ, happ, hw, holds_obs_iff, holds_obs_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun v hv => ?_, h2⟩
    rw [← h1 v hv, consistency r (ofAssign x)]
    intro u a hu
    by_cases huX : u ∈ X
    · simp only [ofAssign, dif_pos huX, Option.some.injEq] at hu
      rw [h2 u huX, hu]
    · simp [ofAssign, huX] at hu
  · rintro ⟨h1, h2⟩
    refine ⟨fun v hv => ?_, h2⟩
    rw [consistency r (ofAssign x)]
    · exact h1 v hv
    intro u a hu
    by_cases huX : u ∈ X
    · simp only [ofAssign, dif_pos huX, Option.some.injEq] at hu
      rw [h2 u huX, hu]
    · simp [ofAssign, huX] at hu

/-- **Adding events lowers the probability.** -/
theorem prob_append_le (M : SCM G α) (γ δ : List (Atom α)) :
    prob M (γ ++ δ) ≤ prob M γ := by
  refine ENNReal.tsum_le_tsum fun r => ?_
  by_cases h : Holds r (γ ++ δ)
  · have hg : Holds r γ := fun e he => h e (List.mem_append_left _ he)
    rw [if_pos h, if_pos hg]
  · rw [if_neg h]
    exact zero_le

theorem prob_append_comm (M : SCM G α) (γ δ : List (Atom α)) :
    prob M (γ ++ δ) = prob M (δ ++ γ) := by
  refine prob_congr M fun r _ => ?_
  simp only [Holds, List.mem_append]
  exact ⟨fun h e he => h e he.symm, fun h e he => h e he.symm⟩

/-- **A counterfactual in two worlds is bounded by each world's interventional law**, for
example `P(y_x, y'_{x'}) ≤ min(P_x(y), P_{x'}(y'))`. -/
theorem prob_two_worlds_le [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)] (M : SCM G α)
    {X X' Y Y' : Finset V} (x : Assignment (α := α) X) (x' : Assignment (α := α) X')
    (y : Assignment (α := α) Y) (y' : Assignment (α := α) Y') :
    prob M (world x y ++ world x' y') ≤ (doModel M.toCM X x).marginal Y y ∧
      prob M (world x y ++ world x' y') ≤ (doModel M.toCM X' x').marginal Y' y' := by
  refine ⟨?_, ?_⟩
  · rw [← prob_world]
    exact prob_append_le M _ _
  · rw [← prob_world, prob_append_comm]
    exact prob_append_le M _ _

end PearlDoCalculus.Ctf
