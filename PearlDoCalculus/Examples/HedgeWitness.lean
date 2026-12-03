/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.Hedge.Witness
public import PearlDoCalculus.Examples.Computable

/-!
# Hedges checked by `decide`

Sanity checks for `Hedge/Witness` (`docs/design-hedge-witness.md`), on graphs whose
hedges are known. The latent variables come first, as roots, and `rank v = v`.

1. **The bow** `Identification.Bow.bowG` (`u = 0`, `x = 1`, `y = 2`): `F = {u, y}` and
   `F' = {u, x, y}` form a hedge for `P(y | do x)` (H-T1, `bow_isHedge`). In set form
   the bow has one more hedge, the textbook one with `F = {y}`, and no other
   (`bow_hedges`); the proof of step H2 builds the first, whose `F` is the c-closure of `y`
   in `G_{X̄}` and so contains `u`. `F'` needs the latent: without it, `{x, y}` is not
   c-connected (`bow_not_isHedge_observed`).
2. **A chain with two latents** `chainG` (`x → z → y`, `x ↔ z`, `z ↔ y`; `u₁ = 0` for
   `x ↔ z`, `u₂ = 1` for `z ↔ y`, `x = 2`, `z = 3`, `y = 4`): `F = {u₁, u₂, z, y}` and
   `F'` all five vertices form a hedge for `P(y | do x)`, with root `y` (H-T2,
   `chain_isHedge`, `chain_roots`). The ID check says no (`chain_idCheck`).
3. **The front door** `Examples.Computable.fdG`: there is no hedge for `P(y | do x)`
   (`fd_no_hedge`), as `Hedge.idCheck_iff` requires, since the ID check says yes.
-/

@[expose] public section

open PearlDoCalculus DAG Identification IdAlgo Hedge

namespace Examples.HedgeWitness

/-! ## The bow -/

/-- **H-T1: the bow's hedge**, by `decide`. -/
theorem bow_isHedge : IsHedge Bow.bowG {0} {1} {2} {0, 2} {0, 1, 2} := by decide

/-- The bow has exactly two hedges for `P(y | do x)`: `F = {y}` or `F = {u, y}`, with
`F' = {u, x, y}`. -/
theorem bow_hedges : ∀ F F' : Finset (Fin 3),
    IsHedge Bow.bowG {0} {1} {2} F F' ↔ (F = {2} ∨ F = {0, 2}) ∧ F' = {0, 1, 2} := by
  decide

/-- Without the latent the sets are not a hedge: `{x, y}` alone is not c-connected. -/
theorem bow_not_isHedge_observed : ¬ IsHedge Bow.bowG {0} {1} {2} {2} {1, 2} := by decide

/-! ## A chain with two latents -/

/-- `x → z → y` with `x ↔ z` and `z ↔ y`: `u₁ = 0` (`x ↔ z`), `u₂ = 1` (`z ↔ y`), `x = 2`,
`z = 3`, `y = 4`. -/
def chainG : DAG (Fin 5) where
  edge u v := (u = 0 ∧ v = 2) ∨ (u = 0 ∧ v = 3) ∨ (u = 1 ∧ v = 3) ∨ (u = 1 ∧ v = 4) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 4)
  decEdge := fun u v => inferInstanceAs (Decidable ((u = 0 ∧ v = 2) ∨ (u = 0 ∧ v = 3) ∨
    (u = 1 ∧ v = 3) ∨ (u = 1 ∧ v = 4) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 4)))
  rank v := v.val
  rank_strict_mono := by decide

/-- The ID check says no for `P(y | do x)` on the chain. -/
theorem chain_idCheck : idCheck chainG {0, 1} {2} {4} = false := by decide

/-- **H-T2: the chain's hedge**, by `decide`: `F = {u₁, u₂, z, y}`, `F'` everything. -/
theorem chain_isHedge : IsHedge chainG {0, 1} {2} {4} {0, 1, 3, 4} {0, 1, 2, 3, 4} := by
  decide

/-- Its root is `y`. -/
theorem chain_roots : rootsIn chainG {0, 1, 3, 4} = {4} := by decide

/-! ## The front door -/

/-- The front-door graph has no hedge for `P(y | do x)`. -/
theorem fd_no_hedge :
    ∀ F F' : Finset (Fin 4), ¬ IsHedge Examples.Computable.fdG {0} {1} {3} F F' := by
  decide

end Examples.HedgeWitness
