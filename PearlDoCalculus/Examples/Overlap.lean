/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.Examples.Computable
public import PearlDoCalculus.ADMG.Overlap

/-!
# Examples: queries whose `X`, `Y` and `W` overlap

`docs/design-phase2.md`, item 1. The sanity checks of unit 1, by `decide`, before any
theorem about overlapping queries:

1. **`ovG`**: `u → x`, `u → w`, `x → w`, `x → y`, with `u` latent (`u = 0`, `x = 1`,
   `w = 2`, `y = 3`). The IDC check says yes to `P(y | do x, w)` and to the same query
   with `W = {x, w}`, but no when `Y` also contains `x` or `w`, although the conditional
   effect is the same (`ovG_idcCheck`). The rule-2 test does not separate `w` from
   itself, nor from its parent `x`, so `w` is not moved, and the ID check meets the bow
   `x → w`, `x ↔ w`. Yet `P(x, y | do x, w)` is identifiable for all value types
   (`idcCheck_overlap_incomplete`, from `ADMG.idcCheckN_iff`): the raw check is not
   complete on overlapping queries, and the general IDC theorem uses the normalized check.
2. **The ID check ignores `X ∩ Y`**: on `ovG`, on the front-door graph (yes) and on the bow
   (no), `idCheck` gives the same answer for `Y` and `Y \ X` (`ovG_idCheck`,
   `fd_idCheck_overlap`, `bow_idCheck_overlap`).

`verification/overlap_checks.py` checks the same claims exhaustively on small graphs.
-/

@[expose] public section

open PearlDoCalculus

namespace Examples.Overlap

/-- `u → x`, `u → w`, `x → w`, `x → y`, with `u = 0` latent, `x = 1`, `w = 2`, `y = 3`. -/
def ovG : DAG (Fin 4) where
  edge u v := (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) ∨ (u = 1 ∧ v = 3)
  decEdge := fun u v => inferInstanceAs
    (Decidable ((u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) ∨ (u = 1 ∧ v = 3)))
  rank v := v.val
  rank_strict_mono := by decide

/-- **The raw IDC check on overlapping queries.** `P(y | do x, w)` gets yes, and so does
the query with `W = {x, w}`; with `Y = {x, y}` or `Y = {w, y}` it gets no. -/
theorem ovG_idcCheck :
    Computable.idcCheckC ovG {0} {1} {3} {2} = true ∧
      Computable.idcCheckC ovG {0} {1} {1, 3} {2} = false ∧
      Computable.idcCheckC ovG {0} {1} {2, 3} {2} = false ∧
      Computable.idcCheckC ovG {0} {1} {3} {1, 2} = true := by
  decide

/-- The ID check on `ovG` gives the same answer for `Y` and for `Y \ X`. -/
theorem ovG_idCheck :
    IdAlgo.idCheck ovG {0} {1} {1, 3} = IdAlgo.idCheck ovG {0} {1} {3} ∧
      IdAlgo.idCheck ovG {0} {1} {3} = true ∧
      IdAlgo.idCheck ovG {0} {1} {1, 2} = IdAlgo.idCheck ovG {0} {1} {2} ∧
      IdAlgo.idCheck ovG {0} {1} {2} = false := by
  decide

/-- On the front-door graph, `P(x, y | do x)` gets yes, like `P(y | do x)`. -/
theorem fd_idCheck_overlap :
    IdAlgo.idCheck Examples.Computable.fdG {0} {1} {1, 3} = true ∧
      IdAlgo.idCheck Examples.Computable.fdG {0} {1} {3} = true := by
  decide

/-- On the bow, `P(x, y | do x)` gets no, like `P(y | do x)`. -/
theorem bow_idCheck_overlap :
    IdAlgo.idCheck Identification.Bow.bowG {0} {1} {1, 2} = false ∧
      IdAlgo.idCheck Identification.Bow.bowG {0} {1} {2} = false := by
  decide

/-- **The raw IDC check is not complete on overlapping queries**: it says no to
`P(x, y | do x, w)` on `ovG`, which is identifiable for all value types (by the normalized
check, `ADMG.idcCheckN_iff`). -/
theorem idcCheck_overlap_incomplete :
    Computable.idcCheckC ovG {0} {1} {1, 3} {2} = false ∧
      ∀ (α : Fin 4 → Type) [∀ v, Nonempty (α v)],
        Idc.IdentifiableCond ovG α ({0} : Finset (Fin 4))ᶜ {1} {1, 3} ∅ {2} := by
  refine ⟨by decide, ?_⟩
  rw [← ADMG.idcCheckN_iff ovG {0} {1} {1, 3} {2} (by decide) (by decide) (by decide),
    ADMG.idcCheckN, ← Computable.idcCheckC_eq]
  decide

end Examples.Overlap
