/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.ADMG.Diagram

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

end Examples.DiagramExamples
