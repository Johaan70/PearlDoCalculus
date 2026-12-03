/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.ADMG.Embed
public import PearlDoCalculus.Examples.Computable

/-!
# The latent projection on examples

Sanity checks for `ADMG/Projection` (`docs/design-admg.md`, S-1 and S-2), by `decide`.

1. **S-1, a latent chain** `chainLatG`: `a → u₁ → u₂ → y`, `u₁ → x`, `x → y`, with `u₁`,
   `u₂` latent (`a = 0`, `u₁ = 1`, `u₂ = 2`, `x = 3`, `y = 4`). The latent `u₁` has a
   parent and a latent child. Its exogenous form has the edges `a → x`, `a → y`,
   `u₁ → x`, `u₁ → y`, `u₂ → y`, `x → y` (`chainLat_exo`); its projection has `a → x`,
   `a → y`, `x → y` and `x ↔ y` (`chainLat_proj_dir`, `chainLat_proj_bi`), and so does the
   projection of the exogenous form (`chainLat_proj_exo`, by A1).
2. **S-2, latents that are already roots**: on the bow, the front-door graph and Example
   C, `exo G U` has the edges of `G`, by `decide` (`bow_exo`, `fd_exo`, `exC_exo`) and by
   `ADMG.exo_edge_of_root` in general.
3. **The embedding A4 on the latent chain**: what each vertex carries in the model
   `ADMG.embed` (`chainLat_carry`). The latent `u₂` carries `a`, `u₁` and itself, since
   `y` needs `a` and `u₁` and reads them from `u₂`; the observed `y` needs its four
   parents in `exo` (`chainLat_needs_y`).
-/

@[expose] public section

open PearlDoCalculus DAG ADMG

namespace Examples.ADMGExamples

/-! ## S-1: a latent chain -/

/-- `a → u₁ → u₂ → y`, `u₁ → x`, `x → y`: `a = 0`, `u₁ = 1`, `u₂ = 2`, `x = 3`, `y = 4`. -/
def chainLatG : DAG (Fin 5) where
  edge u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 4) ∨ (u = 1 ∧ v = 3) ∨
    (u = 3 ∧ v = 4)
  decEdge := fun u v => inferInstanceAs (Decidable ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨
    (u = 2 ∧ v = 4) ∨ (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 4)))
  rank v := v.val
  rank_strict_mono := by decide

/-- The latents `u₁`, `u₂`. -/
def chainLatU : Finset (Fin 5) := {1, 2}

/-- The exogenous form of the latent chain. -/
theorem chainLat_exo : ∀ a c : Fin 5, (exo chainLatG chainLatU).edge a c ↔
    (a.val, c.val) ∈ [(0, 3), (0, 4), (1, 3), (1, 4), (2, 4), (3, 4)] := by decide

/-- The directed edges of its projection: `a → x`, `a → y`, `x → y`. -/
theorem chainLat_proj_dir : ∀ a b : {v : Fin 5 // v ∉ chainLatU},
    (proj chainLatG chainLatU).dir a b ↔ (a.1.val, b.1.val) ∈ [(0, 3), (0, 4), (3, 4)] := by
  decide

/-- The bidirected arcs of its projection: `x ↔ y`, through `u₁`. -/
theorem chainLat_proj_bi : ∀ a b : {v : Fin 5 // v ∉ chainLatU},
    (proj chainLatG chainLatU).bi a b ↔ (a.1.val, b.1.val) ∈ [(3, 4), (4, 3)] := by
  decide

/-- The exogenous form has the same projection (A1). -/
theorem chainLat_proj_exo :
    proj (exo chainLatG chainLatU) chainLatU = proj chainLatG chainLatU :=
  proj_exo _ _

/-- What each vertex of the latent chain carries in the embedded model. -/
theorem chainLat_carry :
    carry chainLatG chainLatU 0 = {0} ∧ carry chainLatG chainLatU 1 = {0, 1} ∧
      carry chainLatG chainLatU 2 = {0, 1, 2} ∧ carry chainLatG chainLatU 3 = {3} ∧
      carry chainLatG chainLatU 4 = {4} := by
  decide

/-- The observed `y` needs `a`, `u₁`, `u₂` and `x`: its parents in `exo`. -/
theorem chainLat_needs_y : needs chainLatG chainLatU 4 = {0, 1, 2, 3} := by
  decide

/-! ## S-2: latents that are already roots -/

/-- On the bow, `exo` changes nothing. -/
theorem bow_exo : ∀ a c : Fin 3,
    (exo Identification.Bow.bowG {0}).edge a c ↔ Identification.Bow.bowG.edge a c := by
  decide

/-- On the front-door graph, `exo` changes nothing. -/
theorem fd_exo : ∀ a c : Fin 4,
    (exo Examples.Computable.fdG {0}).edge a c ↔ Examples.Computable.fdG.edge a c := by
  decide

/-- On Example C, `exo` changes nothing. -/
theorem exC_exo : ∀ a c : Fin 9,
    (exo Examples.Computable.exC {0, 1, 2}).edge a c ↔ Examples.Computable.exC.edge a c := by
  decide

end Examples.ADMGExamples
