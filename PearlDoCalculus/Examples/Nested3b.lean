/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.Nested.CondIndep
public import PearlDoCalculus.Nested.Verma

/-!
# Sanity theorems of phase 3b

`docs/design-phase3b.md`. On the graphs where the answer is known; they agree with
`verification/nested3b_checks.py`.

* **Item 4** (`Nested/CondIndep`). In every model on the Verma graph `Verma.vG` with a
  positive observed law, `a ⊥ c | b`, read off the empty sequence of the nested Markov
  property (`verma_a_c_b`). Phase 2 derives the same independence from the d-separations
  of `vG` (`VermaConverse.implied_pair_iff`).
-/

@[expose] public section

namespace Examples.Nested3b

open PearlDoCalculus PearlDoCalculus.ADMG PearlDoCalculus.DAG.CausalModel Nested.Verma

/-! ## Item 4: the empty sequence -/

/-- **`a ⊥ c | b` on the Verma graph**, through the nested Markov property of its laws and
the empty sequence. -/
theorem verma_a_c_b {α : Fin 5 → Type*} (M : Verma.vG.CausalModel α)
    (hpos : ∀ b, M.marginal ({0} : Finset (Fin 5))ᶜ b ≠ 0) :
    M.CondIndep {1} {3} {2} := by
  have hroot : ∀ u ∈ ({0} : Finset (Fin 5)), ∀ w, ¬ Verma.vG.edge w u := by decide
  have h := Nested.condIndep_of_msep_lat hroot M hpos (X := {va}) (Y := {vc}) (Z := {vb})
    (by decide) (by decide) (by decide) (by decide)
  have e1 : ({va} : Finset Ob).map (Function.Embedding.subtype _) = {1} := by decide
  have e2 : ({vc} : Finset Ob).map (Function.Embedding.subtype _) = {3} := by decide
  have e3 : ({vb} : Finset Ob).map (Function.Embedding.subtype _) = {2} := by decide
  rwa [e1, e2, e3] at h

end Examples.Nested3b
