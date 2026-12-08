/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.ADMG.DiagramUnion

/-!
# Two latent DAGs with one diagram

A sanity check for `ADMG.effect_eq_of_proj` (`ADMG/Diagram`): its hypotheses hold for two
latent DAGs that differ, so the theorem is not vacuous. Both have the front-door diagram
`x → m → y`, `x ↔ y`:

* `fd₁` is the usual front-door graph: `u₁ → x`, `u₁ → y`, `x → m`, `m → y`;
* `fd₂` has its own confounder `u₂ → x`, `u₂ → y`, and the edge `x → m` passes through a
  latent `u₃` that has an observed parent: `x → u₃ → m`, `m → y`.

The vertices are `u₁ = 0`, `u₂ = 1`, `x = 2`, `u₃ = 3`, `m = 4`, `y = 5`, with the latents
`{u₁, u₂, u₃}`; the rank is the number. Each latent is used by one graph only
(`fd_isolated`), the projections have the same edges and arcs (`fd_proj_dir`, `fd_proj_bi`),
the ID check says yes for `P(y | do x)` on `fd₁` (`fd₁_idCheck`) and, computed or by
`ADMG.idCheck_eq_of_proj`, on `fd₂` (`fd₂_idCheck`, `fd₂_idCheck'`), and the graphs differ
(`fd_differ`). So any model on `fd₁` and any model on `fd₂` with the same positive observed
law give the same `P(y | do x)` (`fd_effect_eq`).

The second part does the same for `ADMG.effect_eq_of_proj_sum` (`ADMG/DiagramUnion`), with
separate latent types: `fdu₁` on `Fin 3 ⊕ Unit` and `fdu₂` on `Fin 3 ⊕ Fin 2`, over the
observed `x = 0`, `m = 1`, `y = 2`.
-/

@[expose] public section

open PearlDoCalculus DAG DAG.CausalModel ADMG DoCalculus IdAlgo

namespace Examples.DiagramExamples

/-- The front-door graph `u₁ → x`, `u₁ → y`, `x → m`, `m → y`. -/
def fd₁ : DAG (Fin 6) where
  edge u v := (u = 0 ∧ v = 2) ∨ (u = 0 ∧ v = 5) ∨ (u = 2 ∧ v = 4) ∨ (u = 4 ∧ v = 5)
  decEdge := fun u v => inferInstanceAs
    (Decidable ((u = 0 ∧ v = 2) ∨ (u = 0 ∧ v = 5) ∨ (u = 2 ∧ v = 4) ∨ (u = 4 ∧ v = 5)))
  rank v := v.val
  rank_strict_mono := by decide

/-- A second latent DAG: `u₂ → x`, `u₂ → y`, `x → u₃ → m`, `m → y`. -/
def fd₂ : DAG (Fin 6) where
  edge u v := (u = 1 ∧ v = 2) ∨ (u = 1 ∧ v = 5) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 4) ∨
    (u = 4 ∧ v = 5)
  decEdge := fun u v => inferInstanceAs (Decidable ((u = 1 ∧ v = 2) ∨ (u = 1 ∧ v = 5) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 5)))
  rank v := v.val
  rank_strict_mono := by decide

/-- The latents `u₁`, `u₂`, `u₃`. -/
def fdU : Finset (Fin 6) := {0, 1, 3}

/-- Each latent is used by one of the two graphs only. -/
theorem fd_isolated : ∀ u ∈ fdU, Isolated fd₁ u ∨ Isolated fd₂ u := by decide

/-- The two projections have the same edges, `x → m` and `m → y`. -/
theorem fd_proj_dir : ∀ a b, (proj fd₁ fdU).dir a b ↔ (proj fd₂ fdU).dir a b := by decide

/-- The two projections have the same arcs, `x ↔ y`. -/
theorem fd_proj_bi : ∀ a b, (proj fd₁ fdU).bi a b ↔ (proj fd₂ fdU).bi a b := by decide

/-- The projection is the front-door diagram. -/
theorem fd_proj : (∀ a b : {v : Fin 6 // v ∉ fdU},
      (proj fd₁ fdU).dir a b ↔ (a.1.val, b.1.val) ∈ [(2, 4), (4, 5)]) ∧
    ∀ a b : {v : Fin 6 // v ∉ fdU},
      (proj fd₁ fdU).bi a b ↔ (a.1.val, b.1.val) ∈ [(2, 5), (5, 2)] := by decide

/-- The graphs differ: `x → m` is an edge of `fd₁` only, and in `fd₂` the latent `u₃` has
the observed parent `x`. -/
theorem fd_differ : fd₁.edge 2 4 ∧ ¬ fd₂.edge 2 4 ∧ fd₂.edge 2 3 := by decide

/-- The ID check says yes for `P(y | do x)` on `fd₁`. -/
theorem fd₁_idCheck : idCheck fd₁ fdU {2} {5} = true := by decide

/-- It says yes on `fd₂` too, computed on `fd₂` itself, as `ADMG.idCheck_eq_of_proj`
predicts. -/
theorem fd₂_idCheck : idCheck fd₂ fdU {2} {5} = true := by decide

/-- The same, from `fd₁_idCheck` through the theorem. -/
theorem fd₂_idCheck' : idCheck fd₂ fdU {2} {5} = true := by
  rw [← idCheck_eq_of_proj fd_proj_dir fd_proj_bi (by decide) (by decide) (by decide)]
  exact fd₁_idCheck

/-- **Any model on `fd₁` and any model on `fd₂` with the same positive observed law give the
same `P(y | do x)`.** -/
theorem fd_effect_eq {α : Fin 6 → Type*} (M₁ : fd₁.CausalModel α) (M₂ : fd₂.CausalModel α)
    (hM : M₁.marginal fdUᶜ = M₂.marginal fdUᶜ) (hpos : ∀ a, M₁.marginal fdUᶜ a ≠ 0)
    (t : Assignment (α := α) ({5} ∪ {2})) :
    (doModel M₁ {2} (t.restrict Finset.subset_union_right)).marginal {5}
        (t.restrict Finset.subset_union_left) =
      (doModel M₂ {2} (t.restrict Finset.subset_union_right)).marginal {5}
        (t.restrict Finset.subset_union_left) :=
  effect_eq_of_proj fd_isolated fd_proj_dir fd_proj_bi (by decide) (by decide) (by decide)
    fd₁_idCheck M₁ M₂ hM hpos t

/-! ## Separate latent types -/

/-- The edges of `fdu₁`. -/
def fdu₁Edges : List ((Fin 3 ⊕ Unit) × (Fin 3 ⊕ Unit)) :=
  [(.inr (), .inl 0), (.inr (), .inl 2), (.inl 0, .inl 1), (.inl 1, .inl 2)]

/-- The front-door graph with one latent: `u → x`, `u → y`, `x → m`, `m → y`. -/
def fdu₁ : DAG (Fin 3 ⊕ Unit) where
  edge a b := fdu₁Edges.any (fun p => decide (p = (a, b))) = true
  decEdge := fun a b => inferInstanceAs (Decidable (_ = true))
  rank := Sum.elim (fun o => o.val + 1) (fun _ => 0)
  rank_strict_mono := by decide

/-- The edges of `fdu₂`. -/
def fdu₂Edges : List ((Fin 3 ⊕ Fin 2) × (Fin 3 ⊕ Fin 2)) :=
  [(.inr 0, .inl 0), (.inr 0, .inl 2), (.inl 0, .inr 1), (.inr 1, .inl 1), (.inl 1, .inl 2)]

/-- Two latents: `u₀ → x`, `u₀ → y`, and `x → u₁ → m`, `m → y`. -/
def fdu₂ : DAG (Fin 3 ⊕ Fin 2) where
  edge a b := fdu₂Edges.any (fun p => decide (p = (a, b))) = true
  decEdge := fun a b => inferInstanceAs (Decidable (_ = true))
  rank := Sum.elim (fun o => if o.val = 0 then 1 else o.val + 2) (fun l => 2 * l.val)
  rank_strict_mono := by decide

/-- The projections have the same edges on the observed variables. -/
theorem fdu_dir : ∀ a b : Fin 3,
    (proj fdu₁ (latents (Fin 3) Unit)).dir (obsEquiv _ _ a) (obsEquiv _ _ b) ↔
      (proj fdu₂ (latents (Fin 3) (Fin 2))).dir (obsEquiv _ _ a) (obsEquiv _ _ b) := by
  decide

/-- The projections have the same arcs on the observed variables. -/
theorem fdu_bi : ∀ a b : Fin 3,
    (proj fdu₁ (latents (Fin 3) Unit)).bi (obsEquiv _ _ a) (obsEquiv _ _ b) ↔
      (proj fdu₂ (latents (Fin 3) (Fin 2))).bi (obsEquiv _ _ a) (obsEquiv _ _ b) := by
  decide

/-- The projection is the front-door diagram `x → m → y`, `x ↔ y`. -/
theorem fdu_proj : (∀ a b : Fin 3, (proj fdu₁ (latents (Fin 3) Unit)).dir
      (obsEquiv _ _ a) (obsEquiv _ _ b) ↔ (a.val, b.val) ∈ [(0, 1), (1, 2)]) ∧
    ∀ a b : Fin 3, (proj fdu₁ (latents (Fin 3) Unit)).bi (obsEquiv _ _ a) (obsEquiv _ _ b) ↔
      (a.val, b.val) ∈ [(0, 2), (2, 0)] := by
  decide

/-- The latent types differ in size, and the second graph has a latent with an observed
parent. -/
theorem fdu_differ : Fintype.card Unit ≠ Fintype.card (Fin 2) ∧ fdu₂.edge (.inl 0) (.inr 1) := by
  decide

/-- The ID check says yes for `P(y | do x)` on `fdu₁`. -/
theorem fdu₁_idCheck :
    idCheck fdu₁ (latents (Fin 3) Unit) (({0} : Finset (Fin 3)).map .inl)
      (({2} : Finset (Fin 3)).map .inl) = true := by
  decide

/-- **Any model on `fdu₁` and any model on `fdu₂` with the same positive law of `x, m, y`
give the same `P(y | do x)`**, though their latents have different types. -/
theorem fdu_effect_eq {α : Fin 3 → Type} {β₁ : Unit → Type} {β₂ : Fin 2 → Type}
    (M₁ : fdu₁.CausalModel (Sum.elim α β₁)) (M₂ : fdu₂.CausalModel (Sum.elim α β₂))
    (hM : ∀ a : Assignment (α := α) (Finset.univ : Finset (Fin 3)),
      M₁.marginal (Finset.univ.map .inl) (asg Finset.univ a) =
        M₂.marginal (Finset.univ.map .inl) (asg Finset.univ a))
    (hpos : ∀ a, M₁.marginal (Finset.univ.map .inl) (asg Finset.univ a) ≠ 0)
    (x : Assignment (α := α) ({0} : Finset (Fin 3)))
    (y : Assignment (α := α) ({2} : Finset (Fin 3))) :
    (doModel M₁ (({0} : Finset (Fin 3)).map .inl) (asg _ x)).marginal
        (({2} : Finset (Fin 3)).map .inl) (asg _ y) =
      (doModel M₂ (({0} : Finset (Fin 3)).map .inl) (asg _ x)).marginal
        (({2} : Finset (Fin 3)).map .inl) (asg _ y) :=
  effect_eq_of_proj_sum fdu_dir fdu_bi (by decide) fdu₁_idCheck M₁ M₂ hM hpos x y

end Examples.DiagramExamples
