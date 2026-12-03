/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.ADMG.Embed
public import PearlDoCalculus.ADMG.MSep
public import PearlDoCalculus.ADMG.Complete
public import PearlDoCalculus.Examples.Computable

/-!
# The latent projection on examples

Sanity checks for `ADMG/Projection`, `ADMG/Embed` and `ADMG/MSep` (`docs/design-admg.md`,
S-1 to S-4), by `decide`.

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
4. **S-3, separation**: d-separation in `G` (computed by the Bayes ball of `G`) and
   m-separation in the projection (computed through the canonical DAG, A2) give the same
   answers, separated and open, on three graphs: the latent chain (`chainLat_sep`); a
   front-door graph whose confounder `u` has an observed parent `a` (`fdPar_sep`); and a
   latent collider `a → l ← b`, `l → w`, where `a` and `b` are separated by `∅` and not by
   `{w}` (`colLat_sep`). Each instance takes a few seconds of `decide`, so the instances
   are chosen rather than all pairs and sets.
5. **S-4, the ID check on `G` and on `exo G U`** (A5): the same answer on the front-door
   graph with a parent of the confounder (yes, `fdPar_idCheck`), on the latent chain (no,
   `chainLat_idCheck`), on a bow whose latent has a latent child with no observed
   descendant (no, `deadLat_idCheck`; there `G`'s run of IDENTIFY takes one more round),
   and on a graph where two latents share a latent child (yes, `splitLat_idCheck`; there
   `G` closes a larger c-component than `exo G U`, and its run removes the difference). By
   A6, the effect of `x` on `y` in the latent chain is not identifiable for some value
   types (`chainLat_not_identifiable`), a conclusion `Hedge.idCheck_iff` could not give,
   since the latent `u₁` has the parent `a`. By A7, the same holds for the conditional
   effect `P(y | do x, a)` (`chainLat_not_identifiableCond`), and the conditional effect
   `P(y | do x, a)` on the front-door graph with a parent of the confounder is
   identifiable (`fdPar_idcCheck`).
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

/-! ## S-3: d-separation in `G` is m-separation in the projection -/

/-- S-3 on the latent chain: every pair of observed vertices is adjacent in the
projection, so no observed set separates them, by the ball of `G` and through the
canonical DAG of the projection alike. -/
theorem chainLat_sep :
    (¬ chainLatG.DSeparated ∅ 3 4 ∧
      ¬ (proj chainLatG chainLatU).MSep (obsSet chainLatU ∅) ⟨3, by decide⟩ ⟨4, by decide⟩) ∧
    (¬ chainLatG.DSeparated {3} 0 4 ∧
      ¬ (proj chainLatG chainLatU).MSep (obsSet chainLatU {3}) ⟨0, by decide⟩ ⟨4, by decide⟩) ∧
    (¬ chainLatG.DSeparated {4} 0 3 ∧
      ¬ (proj chainLatG chainLatU).MSep (obsSet chainLatU {4}) ⟨0, by decide⟩
        ⟨3, by decide⟩) := by
  decide

/-- A front-door graph whose confounder has an observed parent: `a → u`, `u → x`,
`u → y`, `x → z → y`, with `u` latent (`a = 0`, `u = 1`, `x = 2`, `z = 3`, `y = 4`). -/
def fdParG : DAG (Fin 5) where
  edge u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 1 ∧ v = 4) ∨ (u = 2 ∧ v = 3) ∨
    (u = 3 ∧ v = 4)
  decEdge := fun u v => inferInstanceAs (Decidable ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨
    (u = 1 ∧ v = 4) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 4)))
  rank v := v.val
  rank_strict_mono := by decide

/-- The latent of `fdParG`. -/
def fdParU : Finset (Fin 5) := {1}

/-- S-3 on the front-door graph with a parent of the confounder: `a` and `z` are
separated by `{x}` and not by `∅`, and `x` and `y` are not separated by `{z}` (the arc
`x ↔ y`). -/
theorem fdPar_sep :
    (fdParG.DSeparated {2} 0 3 ∧
      (proj fdParG fdParU).MSep (obsSet fdParU {2}) ⟨0, by decide⟩ ⟨3, by decide⟩) ∧
    (¬ fdParG.DSeparated ∅ 0 3 ∧
      ¬ (proj fdParG fdParU).MSep (obsSet fdParU ∅) ⟨0, by decide⟩ ⟨3, by decide⟩) ∧
    (¬ fdParG.DSeparated {3} 2 4 ∧
      ¬ (proj fdParG fdParU).MSep (obsSet fdParU {3}) ⟨2, by decide⟩ ⟨4, by decide⟩) := by
  decide

/-- A latent collider: `a → l ← b`, `l → w`, with `l` latent (`a = 0`, `b = 1`, `l = 2`,
`w = 3`). The projection is `a → w ← b`. -/
def colLatG : DAG (Fin 4) where
  edge u v := (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3)
  decEdge := fun u v => inferInstanceAs (Decidable ((u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) ∨
    (u = 2 ∧ v = 3)))
  rank v := v.val
  rank_strict_mono := by decide

/-- The latent of `colLatG`. -/
def colLatU : Finset (Fin 4) := {2}

/-- S-3 on the latent collider: `a` and `b` are separated by `∅` and not by `{w}`, since
the latent collider `l` has the descendant `w`; in the projection `w` is the collider. -/
theorem colLat_sep :
    (colLatG.DSeparated ∅ 0 1 ∧
      (proj colLatG colLatU).MSep (obsSet colLatU ∅) ⟨0, by decide⟩ ⟨1, by decide⟩) ∧
    (¬ colLatG.DSeparated {3} 0 1 ∧
      ¬ (proj colLatG colLatU).MSep (obsSet colLatU {3}) ⟨0, by decide⟩ ⟨1, by decide⟩) := by
  decide

/-! ## S-4: the ID check on `G` and on `exo G U` -/

/-- S-4 on the front-door graph whose confounder has a parent: `P(y | do x)` is
identifiable on both graphs. -/
theorem fdPar_idCheck :
    IdAlgo.idCheck fdParG fdParU {2} {4} = true ∧
      IdAlgo.idCheck (exo fdParG fdParU) fdParU {2} {4} = true := by
  decide

/-- S-4 on the latent chain: `P(y | do x)` is not identifiable (`x ↔ y`). -/
theorem chainLat_idCheck :
    IdAlgo.idCheck chainLatG chainLatU {3} {4} = false ∧
      IdAlgo.idCheck (exo chainLatG chainLatU) chainLatU {3} {4} = false := by
  decide

/-- A bow whose latent `u` has a latent child `d` with no observed descendant: `u → x`,
`u → y`, `u → d`, `x → y` (`u = 0`, `x = 1`, `y = 2`, `d = 3`). -/
def deadLatG : DAG (Fin 4) where
  edge u v := (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 0 ∧ v = 3) ∨ (u = 1 ∧ v = 2)
  decEdge := fun u v => inferInstanceAs (Decidable ((u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨
    (u = 0 ∧ v = 3) ∨ (u = 1 ∧ v = 2)))
  rank v := v.val
  rank_strict_mono := by decide

/-- The latents of `deadLatG`. -/
def deadLatU : Finset (Fin 4) := {0, 3}

/-- S-4 on the bow with a dead latent: no on both graphs. -/
theorem deadLat_idCheck :
    IdAlgo.idCheck deadLatG deadLatU {1} {2} = false ∧
      IdAlgo.idCheck (exo deadLatG deadLatU) deadLatU {1} {2} = false := by
  decide

/-- Two latents with a shared latent child: `u → b ← w`, `u → x`, `w → y`, `x → y`
(`u = 0`, `w = 1`, `b = 2`, `x = 3`, `y = 4`). In `G` the c-closure joins `x` and `y`
through `b`; in `exo G U` it does not. -/
def splitLatG : DAG (Fin 5) where
  edge u v := (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) ∨ (u = 0 ∧ v = 3) ∨ (u = 1 ∧ v = 4) ∨
    (u = 3 ∧ v = 4)
  decEdge := fun u v => inferInstanceAs (Decidable ((u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) ∨
    (u = 0 ∧ v = 3) ∨ (u = 1 ∧ v = 4) ∨ (u = 3 ∧ v = 4)))
  rank v := v.val
  rank_strict_mono := by decide

/-- The latents of `splitLatG`. -/
def splitLatU : Finset (Fin 5) := {0, 1, 2}

/-- S-4 on the shared latent child: yes on both graphs. -/
theorem splitLat_idCheck :
    IdAlgo.idCheck splitLatG splitLatU {3} {4} = true ∧
      IdAlgo.idCheck (exo splitLatG splitLatU) splitLatU {3} {4} = true := by
  decide

/-- **A6 on the latent chain**: `P(y | do x)` is not identifiable for some value types,
although the latent `u₁` has a parent. -/
theorem chainLat_not_identifiable :
    ¬ ∀ (α : Fin 5 → Type) [∀ v, Nonempty (α v)],
      Identification.Identifiable chainLatG α chainLatUᶜ {3} {4} := by
  rw [← idCheck_iff_general chainLatG chainLatU {3} {4} (by decide) (by decide) (by decide),
    chainLat_idCheck.1]
  decide

/-- **A7 on the latent chain**: `P(y | do x, a)` is not identifiable for some value types.
The IDC check moves `a` into the intervention, and then meets the bow `x ↔ y`. -/
theorem chainLat_not_identifiableCond :
    ¬ ∀ (α : Fin 5 → Type) [∀ v, Nonempty (α v)],
      Idc.IdentifiableCond chainLatG α chainLatUᶜ {3} {4} ∅ {0} := by
  rw [← idcCheck_iff_general chainLatG chainLatU {3} {4} {0} (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide), ← Computable.idcCheckC_eq]
  decide

/-- **A7 on the front-door graph with a parent `a` of the confounder**: `P(y | do x, a)`
is identifiable. -/
theorem fdPar_idcCheck :
    Computable.idcCheckC fdParG fdParU {2} {4} {0} = true := by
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
