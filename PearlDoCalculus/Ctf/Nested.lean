/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.Ctf.Factor

/-!
# Nested counterfactuals (phase 4, unit M13)

CLB21's natural interventions and its counterfactual unnesting theorem (CUT, Thm 4), over
the structural models of `Ctf/Model` (`docs/design-phase4.md`, section 5).

**Natural interventions** (`NInterv`). A natural intervention sets a vertex `w` to its own
potential response under another, possibly natural, intervention: `Y_{x', Z_x}` sets `Z`
to `Z_x`. Here an intervention is a tree:
* `base x`: the plain intervention `x`;
* `cst w b n`: `n`, with `w` set to the constant `b`;
* `nat w m n`: `n`, with `w` set to `w_m`, its potential response under `m`.

In a unit `r` the tree is a plain intervention (`NInterv.world`), and `evalN r n v` is the
potential response of `v` there. Nesting has any depth, by structural recursion on the
tree.

**CUT, the equation** (`cut`). Splitting the units by the value `b` of `w_m`:

`P(γ_{nat w m n} ∧ F) = Σ_b P(γ_{cst w b n} ∧ w_m = b ∧ F)`,

for every event `F` on the unit. Applied once per natural node, it writes every nested
query as a finite sum of queries whose worlds are plain (`world_of_plain`). If every term
is identifiable, so is the sum (`cut_agree`); CUT's converse (CLB21's "iff", through
Lemma 4 along a path) is not formalized.

**The mediation formula** (`mediation`). Take `X → Z → Y` and `X → Y`, with no other
parents of `Z` and `Y`. Then

`P(Y_{x', Z_x} = y) = Σ_z P(Y_{x' z} = y) · P(Z_x = z)`.

Each factor is a law of one world, so an element of P\* (`prob_world`): the natural direct
effect's nested term, identified.

**Main results.** `NInterv`, `NInterv.world`, `evalN`, `NInterv.Plain`, `world_of_plain`,
`pr_split`, `cut`, `cut_agree`, `eval_dependsOn_self`, `mediation`.
-/

@[expose] public section

open PearlDoCalculus DAG DAG.CausalModel Classical
open scoped ENNReal

namespace PearlDoCalculus.Ctf

variable {V : Type} [DecidableEq V] [Fintype V]

/-- **A natural intervention**, nested to any depth: a plain intervention, a constant at
`w` on top of another, or `w` set to its own potential response under a third. -/
inductive NInterv (α : V → Type) : Type
  | base (x : Interv α)
  | cst (w : V) (b : α w) (rest : NInterv α)
  | nat (w : V) (inner rest : NInterv α)

variable {G : DAG V} {α : V → Type}

/-- **The world of a natural intervention** in the unit `r`: a plain intervention. -/
def NInterv.world (r : Profile G α) : NInterv α → Interv α
  | .base x => x
  | .cst w b rest => Function.update (rest.world r) w (some b)
  | .nat w inner rest => Function.update (rest.world r) w (some (eval r (inner.world r) w))

/-- **The potential response of `v` under a natural intervention.** -/
def evalN (r : Profile G α) (n : NInterv α) (v : V) : α v := eval r (n.world r) v

/-- A natural intervention with no natural node. -/
def NInterv.Plain : NInterv α → Prop
  | .base _ => True
  | .cst _ _ rest => rest.Plain
  | .nat _ _ _ => False

/-- **A plain tree is a plain intervention**, the same in every unit. -/
theorem world_of_plain : ∀ n : NInterv α, n.Plain → ∃ x : Interv α, ∀ r : Profile G α,
    n.world r = x
  | .base x, _ => ⟨x, fun _ => rfl⟩
  | .cst w b rest, h => by
    obtain ⟨x, hx⟩ := world_of_plain rest h
    exact ⟨Function.update x w (some b), fun r => by simp only [NInterv.world, hx]⟩
  | .nat _ _ _, h => absurd h id

theorem world_nat (r : Profile G α) {w : V} {inner rest : NInterv α} {b : α w}
    (h : evalN r inner w = b) :
    (NInterv.nat w inner rest).world r = (NInterv.cst w b rest).world r := by
  unfold evalN at h
  simp only [NInterv.world, h]

variable [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)]

/-- **Splitting the units by the value of a function of the unit.** -/
theorem pr_split {β : Type} [Fintype β] (M : SCM G α) (E : Profile G α → Prop)
    (X : Profile G α → β) : pr M E = ∑ b, pr M (fun r => E r ∧ X r = b) := by
  simp only [pr_eq_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hE : E r <;> simp [hE]

/-- **CUT** (CLB21 Thm 4, the equation): a natural node `w := w_m` is a sum over the
values `b` of `w_m`, with `w := b` in the world, and the event `w_m = b` added. -/
theorem cut (M : SCM G α) (w : V) (inner rest : NInterv α) (γ : List (Σ v, α v))
    (F : Profile G α → Prop) :
    pr M (fun r => (∀ e ∈ γ, evalN r (.nat w inner rest) e.1 = e.2) ∧ F r) =
      ∑ b : α w, pr M (fun r => (∀ e ∈ γ, evalN r (.cst w b rest) e.1 = e.2) ∧
        evalN r inner w = b ∧ F r) := by
  rw [pr_split M _ (fun r => evalN r inner w)]
  refine Finset.sum_congr rfl fun b _ => pr_congr M fun r => ?_
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨fun e he => ?_, h3, h2⟩
    rw [← h1 e he]
    unfold evalN
    rw [world_nat r h3]
  · rintro ⟨h1, h3, h2⟩
    refine ⟨⟨fun e he => ?_, h2⟩, h3⟩
    rw [← h1 e he]
    unfold evalN
    rw [world_nat r h3]

/-- **CUT's easy direction**: if two models agree on every term of CUT's sum, they agree
on the nested query. -/
theorem cut_agree (M₁ M₂ : SCM G α) (w : V) (inner rest : NInterv α) (γ : List (Σ v, α v))
    (F : Profile G α → Prop)
    (h : ∀ b : α w, pr M₁ (fun r => (∀ e ∈ γ, evalN r (.cst w b rest) e.1 = e.2) ∧
        evalN r inner w = b ∧ F r) =
      pr M₂ (fun r => (∀ e ∈ γ, evalN r (.cst w b rest) e.1 = e.2) ∧
        evalN r inner w = b ∧ F r)) :
    pr M₁ (fun r => (∀ e ∈ γ, evalN r (.nat w inner rest) e.1 = e.2) ∧ F r) =
      pr M₂ (fun r => (∀ e ∈ γ, evalN r (.nat w inner rest) e.1 = e.2) ∧ F r) := by
  rw [cut, cut]
  exact Finset.sum_congr rfl fun b _ => h b

omit [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)] in
/-- **A vertex whose parents are all set depends only on its own response function.** -/
theorem eval_dependsOn_self {x : Interv α} {v : V} (hv : x v = none)
    (hpa : ∀ p ∈ G.parents v, x p ≠ none) (a : α v) :
    DependsOn (fun r : Profile G α => eval r x v = a) {v} := by
  intro r s hrs
  have hvv := hrs v (Finset.mem_singleton_self v)
  have : eval r x v = eval s x v := by
    rw [eval_of_none r hv, eval_of_none s hv, hvv]
    congr 1
    funext u
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp (hpa u.1 u.2)
    rw [eval_of_some r hb, eval_of_some s hb]
  show eval r x v = a ↔ eval s x v = a
  rw [this]

/-- The intervention setting one vertex. -/
def oneI (X : V) (x : α X) : Interv α := Function.update (fun _ => none) X (some x)

/-- **The mediation formula.** With `X → Z → Y`, `X → Y`, and no other parents of `Z` and
`Y`, the nested counterfactual `Y_{x', Z_x}` has the law
`Σ_z P(Y_{x' z} = y) · P(Z_x = z)`, a sum of products of laws of single worlds. -/
theorem mediation (M : SCM G α) {X Z Y : V} (hXZ : X ≠ Z) (hXY : X ≠ Y) (hZY : Z ≠ Y)
    (hZ : ∀ p ∈ G.parents Z, p = X) (hY : ∀ p ∈ G.parents Y, p = X ∨ p = Z)
    (x x' : α X) (y : α Y) :
    pr M (fun r => evalN r (.nat Z (.base (oneI X x)) (.base (oneI X x'))) Y = y) =
      ∑ z : α Z, pr M (fun r => eval r (Function.update (oneI X x') Z (some z)) Y = y) *
        pr M (fun r => eval r (oneI X x) Z = z) := by
  rw [pr_split M _ (fun r => eval r (oneI X x) Z)]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← pr_and_of_disjoint M (D := {Y}) (D' := {Z}) ?_ ?_
    (Finset.disjoint_singleton.mpr hZY.symm)]
  · refine pr_congr M fun r => and_congr_left fun h => ?_
    unfold evalN
    rw [world_nat r (inner := .base (oneI X x)) (b := z) h]
    rfl
  · refine eval_dependsOn_self ?_ (fun p hp => ?_) y
    · rw [Function.update_of_ne hZY.symm, oneI, Function.update_of_ne hXY.symm]
    · rcases hY p hp with rfl | rfl
      · rw [Function.update_of_ne hXZ, oneI, Function.update_self]
        simp
      · rw [Function.update_self]
        simp
  · refine eval_dependsOn_self ?_ (fun p hp => ?_) z
    · rw [oneI, Function.update_of_ne hXZ.symm]
    · rw [hZ p hp, oneI, Function.update_self]
      simp

end PearlDoCalculus.Ctf
