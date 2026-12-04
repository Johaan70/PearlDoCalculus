/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.Nested.CondIndep
public import PearlDoCalculus.Nested.Verma
public import PearlDoCalculus.Nested.LocalSep
public import PearlDoCalculus.Nested.Invariance
public import PearlDoCalculus.Examples.Nested
public import PearlDoCalculus.Nested.General
public import PearlDoCalculus.Examples.ADMG

/-!
# Sanity theorems of phase 3b

`docs/design-phase3b.md`. On the graphs where the answer is known; they agree with
`verification/nested3b_checks.py`.

* **Item 4** (`Nested/CondIndep`). In every model on the Verma graph `Verma.vG` with a
  positive observed law, `a ⊥ c | b`, read off the empty sequence of the nested Markov
  property (`verma_a_c_b`). Phase 2 derives the same independence from the d-separations
  of `vG` (`VermaConverse.implied_pair_iff`).
* **The crossed graph** `cross` (`r ↔ d`, `s ↔ e`, `s → d`, `r → e`), the reason for
  canonical district factors in `lem:permute` (item 1). `r` and `s` are fixable and in
  different districts, `mb(r) = {d, s}` and `mb(s) = {e, r}` (`cross_facts`), and no
  topological list puts `mb(r)` before `r` and `mb(s)` before `s` (`cross_no_common_order`):
  the two divisors cannot be read off one order.
* **The source's `two_fix` for every nested Markov law** (`twoFix_invariant_nested`): the
  kernels of ⟨4,3,1⟩ and ⟨3,4,1⟩ agree for every positive law on the ADMG that is nested
  Markov, an instance of `fixSeqK_invariant`. Phase 3 had it for latent-DAG laws only
  (`Examples.Nested.twoFix_invariant`).
* **Item 3 on the latent chain** `chainLatG` (`a → u₁ → u₂ → y`, `u₁ → x`, `x → y`), whose
  latent `u₂` has the latent parent `u₁`, so phase 3's results for root latents do not
  apply (`chainLat_not_root`). The representation of A8 evaluates `y`'s parents in `G` from
  its parents in `exo`, `a`, `u₁`, `u₂` and `x` (`chainLat_exoParents_y`), and every
  positive law of the chain is nested Markov for its projection (`chainLat_nestedMarkov`,
  an instance of `nestedMarkov_general`).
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

/-! ## The crossed graph -/

/-- **The crossed graph**: `r = 0`, `s = 1`, `d = 2`, `e = 3`; `s → d`, `r → e`, `r ↔ d`,
`s ↔ e`. -/
def cross : ADMG (Fin 4) where
  dir a b := (a = 1 ∧ b = 2) ∨ (a = 0 ∧ b = 3)
  decDir := fun a b => inferInstanceAs (Decidable ((a = 1 ∧ b = 2) ∨ (a = 0 ∧ b = 3)))
  bi a b := (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) ∨ (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1)
  decBi := fun a b => inferInstanceAs (Decidable
    ((a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) ∨ (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1)))
  bi_symm := by decide
  bi_irrefl := by decide
  rank v := v.val
  rank_strict_mono := by decide

/-- `r` and `s` are fixable, in different districts, with `mb(r) = {d, s}` and
`mb(s) = {e, r}`. -/
theorem cross_facts : cross.Fixable ∅ 0 ∧ cross.Fixable ∅ 1 ∧ (1 : Fin 4) ∉ (cross.fixG ∅).dis 0 ∧
    cross.mb ∅ 0 = {1, 2} ∧ cross.mb ∅ 1 = {0, 3} := by decide

/-- In a list, "comes before" has no cycle of length two. -/
theorem not_mem_preL_both {o : List (Fin 4)} {a b : Fin 4} (hab : a ∈ preL b o)
    (hba : b ∈ preL a o) : False :=
  notMem_preL a o (preL_subset_preL hba hab)

/-- **No order serves both divisors**: in no topological list of the four vertices do both
`mb(r)` come before `r` and `mb(s)` before `s`. -/
theorem cross_no_common_order {o : List (Fin 4)} (ho : (cross.fixG ∅).IsTopo o)
    (hall : ∀ v, v ∈ o) (hr : ∀ v ∈ cross.mb ∅ 0, v ∈ preL 0 o)
    (hs : ∀ v ∈ cross.mb ∅ 1, v ∈ preL 1 o) : False := by
  have hd : (2 : Fin 4) ∈ preL 0 o := hr 2 (by decide)
  have hrs : (0 : Fin 4) ∈ preL 1 o := hs 0 (by decide)
  have hsd : (1 : Fin 4) ∈ preL 2 o :=
    mem_preL_of_dir ho (hall 2) (hall 1) (by decide)
  exact not_mem_preL_both (preL_subset_preL hrs hd) hsd

/-! ## The source's `two_fix` -/

/-- **The source's remark on `two_fix`, for every nested Markov law**: the kernels of
⟨4,3,1⟩ and ⟨3,4,1⟩ (numbered from `0`: ⟨3,2,0⟩ and ⟨2,3,0⟩) are the same. -/
theorem twoFix_invariant_nested {α : Fin 5 → Type*}
    (P : PMF (Assignment (α := α) (Finset.univ : Finset (Fin 5)))) (hpos : ∀ x, P x ≠ 0)
    (hP : Examples.Nested.twoFix.NestedMarkov ⇑P) :
    Examples.Nested.twoFix.fixSeqK ∅ [3, 2, 0] ⇑P =
      Examples.Nested.twoFix.fixSeqK ∅ [2, 3, 0] ⇑P :=
  fixSeqK_invariant P hpos hP (by decide) (by decide) (by decide)

/-! ## Item 3: the latent chain -/

open Examples.ADMGExamples in
/-- The latent `u₂` of the latent chain has the latent parent `u₁`. -/
theorem chainLat_not_root : ¬ ∀ u ∈ chainLatU, ∀ w, ¬ chainLatG.edge w u := by decide

open Examples.ADMGExamples in
/-- The parents of `y` in the exogenous form, from which the representation evaluates the
parents of `y` in `G`: `a`, `u₁`, `u₂` and `x`. -/
theorem chainLat_exoParents_y : (exo chainLatG chainLatU).parents 4 = {0, 1, 2, 3} := by
  decide

open Examples.ADMGExamples in
/-- **Every positive law of the latent chain is nested Markov** for its projection, though
its latents are not roots. -/
theorem chainLat_nestedMarkov {α : Fin 5 → Type} (M : chainLatG.CausalModel α)
    (hpos : ∀ b, M.marginal chainLatUᶜ b ≠ 0) :
    (proj chainLatG chainLatU).NestedMarkov (Nested.obsK chainLatU M) :=
  Nested.nestedMarkov_general M hpos

end Examples.Nested3b
