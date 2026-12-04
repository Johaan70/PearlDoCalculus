/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.Ctf.Graph
public import PearlDoCalculus.Examples.Ctf

/-!
# Sanity theorems for the counterfactual graph (phase 4, unit M6)

`Ctf/Graph`, by `decide` on the computable make-cg.

* **The running example of SP08, in T22's form** (T22 Fig. 1(a), `dag("Y <-> X -> W -> Y
  <- Z <- D")`), with a latent `U` for `X ↔ Y`: `X = 0`, `W = 1`, `Y = 2`, `Z = 3`, `D = 4`,
  `U = 5`. The query is `P(y_x, x', z_d, d)`.
  * The copies are `Y_x`, `W_x`, `Z`, `D`, `X` and `Z_d` (`fig_vars`): `Z`, `D` and `X`
    carry no subscript once it is minimized.
  * `Z` and `Z_d` are merged (`fig_class_Z`), since `D` is observed to be `d`, and the merged
    node has the known value `z` (`fig_known_Z`). This is T22's merge of `Z`, `Z_x` and `Z_d`;
    `Z_x` is `Z` after minimization. `W_x` has no known value (`fig_known_W`).
  * The graph has five nodes, `X`, `D`, `Z`, `W_x` and `Y_x` (`fig_nodes`), as in T22
    Fig. 5, where the fixed `x` is not a node. `Y_x`'s parents are `W_x` and `Z`
    (`fig_par_Y`).
  * The query passes the check (`fig_check`); T22 identifies it as
    `Σ_w P_{w,z}(y, x') P_x(w) P_d(z) P(d)`. With the edge `X → Y` added (T22's `g2`) it
    fails (`fig2_check`), as in T22.
* **The w-graph** `P(y_x, y'_{x'})` on `X → Y`: two `Y` nodes, no merge (`pns_nodes`).
* **INCONSISTENT**: `P(y_x, y'_x)`, two values for one copy, gives `none` (`incons_makeCg`).
-/

@[expose] public section

namespace Examples.CtfGraph

open PearlDoCalculus PearlDoCalculus.Ctf Examples.Ctf

/-- T22 Fig. 1(a): `X → W → Y ← Z ← D`, and `X ↔ Y` through the latent `U = 5`. -/
def figG : DAG (Fin 6) where
  edge a b := (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 3 ∧ b = 2) ∨ (a = 4 ∧ b = 3) ∨
    (a = 5 ∧ b = 0) ∨ (a = 5 ∧ b = 2)
  decEdge := fun a b => inferInstanceAs (Decidable ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨
    (a = 3 ∧ b = 2) ∨ (a = 4 ∧ b = 3) ∨ (a = 5 ∧ b = 0) ∨ (a = 5 ∧ b = 2)))
  rank := ![1, 2, 3, 1, 0, 0]
  rank_strict_mono := by decide

/-- T22's `g2`: the same with `X → Y`. -/
def figG2 : DAG (Fin 6) where
  edge a b := (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 3 ∧ b = 2) ∨ (a = 4 ∧ b = 3) ∨
    (a = 5 ∧ b = 0) ∨ (a = 5 ∧ b = 2) ∨ (a = 0 ∧ b = 2)
  decEdge := fun a b => inferInstanceAs (Decidable ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨
    (a = 3 ∧ b = 2) ∨ (a = 4 ∧ b = 3) ∨ (a = 5 ∧ b = 0) ∨ (a = 5 ∧ b = 2) ∨ (a = 0 ∧ b = 2)))
  rank := ![1, 2, 3, 1, 0, 0]
  rank_strict_mono := by decide

/-- The subscript `P = c`. -/
def s1 (P : Fin 6) (c : ℕ) : SInterv (Fin 6) := fun v => if v = P then some c else none

/-- No subscript. -/
def s0 : SInterv (Fin 6) := fun _ => none

/-- `P(y_x, x', z_d, d)`: label `1` for `x`, `0` for every other value. -/
def figQ : SQuery (Fin 6) := [⟨2, s1 0 1, 0⟩, ⟨0, s0, 0⟩, ⟨3, s1 4 0, 0⟩, ⟨4, s0, 0⟩]

theorem fig_vars :
    vars figG {5} figQ = {(2, s1 0 1), (1, s1 0 1), (3, s0), (4, s0), (0, s0), (3, s1 4 0)} := by
  decide

theorem fig_class_Z : cgClass figG {5} figQ (3, s0) = {(3, s0), (3, s1 4 0)} := by decide

theorem fig_known_Z : cgKnown figG {5} figQ (3, s1 4 0) = some 0 := by decide

theorem fig_known_W : cgKnown figG {5} figQ (1, s1 0 1) = none := by decide

theorem fig_nodes : (cgNodes figG {5} figQ).card = 5 := by decide

theorem fig_par_Y : cgPar figG {5} (2, s1 0 1) = {(1, s1 0 1), (3, s0)} := by decide

theorem fig_check : ctfCheck figG {5} figQ = true := by decide

theorem fig2_check : ctfCheck figG2 {5} figQ = false := by decide

/-- The w-graph: `Y_x` and `Y_{x'}` are two nodes. -/
theorem pns_nodes : cgNodes twoG ∅ pnsQ = {{(1, sx 1)}, {(1, sx 0)}} := by decide

/-- `P(y_x, y'_x)`: one copy with two values is INCONSISTENT. -/
theorem incons_makeCg : makeCg twoG ∅ [⟨1, sx 1, 1⟩, ⟨1, sx 1, 0⟩] = none := by decide

end Examples.CtfGraph
