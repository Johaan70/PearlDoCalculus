/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.Ctf.Exclusion

/-!
# The exclusion restriction on instrumental-variable graphs

Sanity theorems for `Ctf/Exclusion` (`docs/design-exclusion.md`), with the instrument
`Z = 0`, the treatment `D = 1`, the outcome `Y = 2` and the latent `U = 3`.

* **The IV graph** `Z → D → Y`, `U → D`, `U → Y`: exclusion `Y(z, d) = Y(z', d)` holds in
  every unit of every model (`iv_unitExcl`), and `Z` does affect `Y` when `D` is not held
  fixed (`iv_not_empty`).
* **A direct edge** `Z → Y` added: exclusion fails in some model (`direct_not_unitExcl`).
* **A confounded instrument**, `U → Z` added to the IV graph: exclusion still holds
  (`conf_unitExcl`). Exclusion is about directed paths only; that `Z` is unconfounded is a
  separate assumption.
-/

@[expose] public section

open PearlDoCalculus PearlDoCalculus.Ctf DAG

namespace Examples.Exclusion

/-- The IV graph: `Z → D → Y`, `U → D`, `U → Y`. -/
def ivG : DAG (Fin 4) where
  edge a b := (a, b) ∈ [(0, 1), (1, 2), (3, 1), (3, 2)]
  decEdge := fun a b => inferInstanceAs (Decidable ((a, b) ∈ _))
  rank := ![1, 2, 3, 0]
  rank_strict_mono := by decide

/-- The IV graph with a direct edge `Z → Y`. -/
def directG : DAG (Fin 4) where
  edge a b := (a, b) ∈ [(0, 1), (1, 2), (3, 1), (3, 2), (0, 2)]
  decEdge := fun a b => inferInstanceAs (Decidable ((a, b) ∈ _))
  rank := ![1, 2, 3, 0]
  rank_strict_mono := by decide

/-- The IV graph with a confounded instrument, `U → Z`. -/
def confG : DAG (Fin 4) where
  edge a b := (a, b) ∈ [(0, 1), (1, 2), (3, 1), (3, 2), (3, 0)]
  decEdge := fun a b => inferInstanceAs (Decidable ((a, b) ∈ _))
  rank := ![1, 2, 3, 0]
  rank_strict_mono := by decide

theorem iv_path : PathThrough ivG {1} 0 2 :=
  (pathThrough_iff_ancSet (by decide)).mpr (by decide)

/-- **Exclusion holds in the IV graph**, in every unit of every model. -/
theorem iv_unitExcl {α : Fin 4 → Type} (r : Profile ivG α) : UnitExcl {1} 0 2 r :=
  unitExcl_of_pathThrough (by decide) iv_path r

/-- With nothing held fixed, `Z` has a directed path to `Y`. -/
theorem iv_not_empty : ¬ PathThrough ivG ∅ 0 2 := fun h =>
  (pathThrough_iff_ancSet (by decide)).mp h (by decide)

theorem direct_not_path : ¬ PathThrough directG {1} 0 2 := fun h =>
  (pathThrough_iff_ancSet (by decide)).mp h (by decide)

/-- **With a direct edge, exclusion fails** in some unit, with binary values. -/
theorem direct_not_unitExcl :
    ¬ ∀ r : Profile directG (fun _ => Bool), UnitExcl {1} 0 2 r := fun h =>
  direct_not_path (((exclusion_tfae (G := directG) (A := {1}) (Z := 0) (Y := 2)
    (α := fun _ => Bool) {3} (by decide)).out 0 1).mpr h)

/-- **A confounded instrument satisfies exclusion.** -/
theorem conf_unitExcl {α : Fin 4 → Type} (r : Profile confG α) : UnitExcl {1} 0 2 r :=
  unitExcl_of_pathThrough (by decide) ((pathThrough_iff_ancSet (by decide)).mpr (by decide)) r

end Examples.Exclusion
