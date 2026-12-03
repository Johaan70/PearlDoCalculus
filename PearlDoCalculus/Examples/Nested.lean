/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.Nested.Reach
public import PearlDoCalculus.ADMG.Projection
public import PearlDoCalculus.Verma

/-!
# Fixing on textbook graphs

Sanity theorems for `Nested/Fixing` (`docs/design-phase3.md`, item 1), on the graphs where
the answer is known; they agree with `verification/nested_checks.py`.

* **The Verma ADMG** `vA = proj Verma.vG {0}` (`a → b → c → d`, `b ↔ d`): the fixable
  vertices are `a`, `c`, `d`; of the orders of `{a, b, c}` exactly `⟨a,c,b⟩`, `⟨c,a,b⟩`,
  `⟨c,b,a⟩` are valid (the source: "it is not valid to fix 2 before 3"); `{d}` is
  reachable.
* **The bow** (`x → y`, `x ↔ y`): only `y` is fixable; `{x}` is reachable, and the only
  sequence that could reach `{y}`, `⟨x⟩`, is not valid.
* **The front door** (`x → m → y`, `x ↔ y`): `m` and `y` are fixable, `x` is not; `{m}`
  and `{y}` are reachable, while `{m, y}` would need `⟨x⟩` alone, which is not valid.
* **The source's `two_fix`** (1→2, 2→3, 1→3, 3→4, 4→5, 2→5, 2↔5, 1↔4, here numbered from
  0): the valid orders of `{1, 3, 4}` are `⟨3,1,4⟩`, `⟨3,4,1⟩`, `⟨4,1,3⟩`, `⟨4,3,1⟩`.
* **A chain** with no arcs: every order is valid, and every set is reachable.

With `reachCheck` (`Nested/Reach`) reachability is decidable, and so is the ID check read
through fixing, `idCheckF`:
* bow: `{y}` is not reachable, and `P(y | do(x))` is not identified;
* front door: `{m}` and `{y}` are intrinsic, `{m, y}` is not reachable, and `P(y | do(x))`
  is identified (districts of `Y* = {m, y}`: `{m}`, `{y}`);
* Verma ADMG: `P(d | do(b))` is identified, as the source's example in `subsec:id` says,
  and `IdAlgo.idCheck` on `Verma.vG` agrees.
-/

@[expose] public section

namespace Examples.Nested

open PearlDoCalculus PearlDoCalculus.ADMG

/-! ## The Verma ADMG -/

/-- The Verma ADMG, the latent projection of `Verma.vG`. -/
abbrev vA : ADMG {v : Fin 5 // v ∉ ({0} : Finset (Fin 5))} := ADMG.proj Verma.vG {0}

/-- The observed vertices `a`, `b`, `c`, `d`. -/
def va : {v : Fin 5 // v ∉ ({0} : Finset (Fin 5))} := ⟨1, by decide⟩
def vb : {v : Fin 5 // v ∉ ({0} : Finset (Fin 5))} := ⟨2, by decide⟩
def vc : {v : Fin 5 // v ∉ ({0} : Finset (Fin 5))} := ⟨3, by decide⟩
def vd : {v : Fin 5 // v ∉ ({0} : Finset (Fin 5))} := ⟨4, by decide⟩

theorem vA_fixable : ∀ r, vA.Fixable ∅ r ↔ r = va ∨ r = vc ∨ r = vd := by decide

/-- Of the six orders of `{a, b, c}`, exactly three are valid. -/
theorem vA_valid : ∀ l ∈ [[va, vb, vc], [va, vc, vb], [vb, va, vc], [vb, vc, va],
      [vc, va, vb], [vc, vb, va]],
    vA.ValidSeq ∅ l ↔ l = [va, vc, vb] ∨ l = [vc, va, vb] ∨ l = [vc, vb, va] := by decide

theorem vA_reachable_d : vA.Reachable {vd} := ⟨[va, vc, vb], by decide, by decide⟩

theorem vA_intrinsic_d : vA.Intrinsic {vd} := by decide

theorem vA_idCheckF : vA.idCheckF {vb} {vd} = true := by decide

theorem vG_idCheck : IdAlgo.idCheck Verma.vG {0} {2} {4} = true := by decide

/-! ## The bow -/

/-- The bow: `x → y`, `x ↔ y`. -/
def bowF : ADMG (Fin 2) where
  dir a b := a = 0 ∧ b = 1
  decDir := fun a b => inferInstanceAs (Decidable (a = 0 ∧ b = 1))
  bi a b := a ≠ b
  decBi := fun a b => inferInstanceAs (Decidable (a ≠ b))
  bi_symm := fun _ _ h => Ne.symm h
  bi_irrefl := fun _ h => h rfl
  rank v := v.val
  rank_strict_mono := by decide

theorem bowF_fixable : ∀ r, bowF.Fixable ∅ r ↔ r = 1 := by decide

theorem bowF_reachable_x : bowF.Reachable {0} := ⟨[1], by decide, by decide⟩

theorem bowF_not_valid_x : ¬ bowF.ValidSeq ∅ [0] := by decide

theorem bowF_not_reachable_y : ¬ bowF.Reachable {1} := by decide

theorem bowF_idCheckF : bowF.idCheckF {0} {1} = false := by decide

/-! ## The front door -/

/-- The front door: `x → m → y`, `x ↔ y`, with `x = 0`, `m = 1`, `y = 2`. -/
def frontDoor : ADMG (Fin 3) where
  dir a b := (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2)
  decDir := fun a b => inferInstanceAs (Decidable ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2)))
  bi a b := (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0)
  decBi := fun a b => inferInstanceAs (Decidable ((a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0)))
  bi_symm := fun _ _ h => h.symm.imp (fun h => ⟨h.2, h.1⟩) (fun h => ⟨h.2, h.1⟩)
  bi_irrefl := by decide
  rank v := v.val
  rank_strict_mono := by decide

theorem frontDoor_fixable : ∀ r, frontDoor.Fixable ∅ r ↔ r = 1 ∨ r = 2 := by decide

theorem frontDoor_reachable_m : frontDoor.Reachable {1} := ⟨[2, 0], by decide, by decide⟩

theorem frontDoor_reachable_y : frontDoor.Reachable {2} := ⟨[1, 0], by decide, by decide⟩

theorem frontDoor_not_valid_x : ¬ frontDoor.ValidSeq ∅ [0] := by decide

theorem frontDoor_intrinsic : frontDoor.Intrinsic {1} ∧ frontDoor.Intrinsic {2} := by decide

/-- `P(m, y | do(x))` is identified, but `{m, y}` is not reachable. -/
theorem frontDoor_not_reachable_my : ¬ frontDoor.Reachable {1, 2} := by decide

theorem frontDoor_idCheckF : frontDoor.idCheckF {0} {2} = true ∧
    frontDoor.idCheckF {0} {1, 2} = true := by decide

/-! ## The source's `two_fix` -/

/-- The graph of the source's figure `two_fix`, with its vertices `1 … 5` numbered
`0 … 4`. -/
def twoFix : ADMG (Fin 5) where
  dir a b := (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨
    (a = 3 ∧ b = 4) ∨ (a = 1 ∧ b = 4)
  decDir := fun a b => inferInstanceAs (Decidable ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨
    (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 4) ∨ (a = 1 ∧ b = 4)))
  bi a b := (a = 1 ∧ b = 4) ∨ (a = 4 ∧ b = 1) ∨ (a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0)
  decBi := fun a b => inferInstanceAs (Decidable
    ((a = 1 ∧ b = 4) ∨ (a = 4 ∧ b = 1) ∨ (a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0)))
  bi_symm := by decide
  bi_irrefl := by decide
  rank v := v.val
  rank_strict_mono := by decide

/-- Of the six orders of `{0, 2, 3}`, exactly four are valid. -/
theorem twoFix_valid : ∀ l ∈ ([[0, 2, 3], [0, 3, 2], [2, 0, 3], [2, 3, 0], [3, 0, 2],
      [3, 2, 0]] : List (List (Fin 5))),
    twoFix.ValidSeq ∅ l ↔
      l = [2, 0, 3] ∨ l = [2, 3, 0] ∨ l = [3, 0, 2] ∨ l = [3, 2, 0] := by decide

theorem twoFix_reachable : twoFix.Reachable {1, 4} := by decide

/-! ## A chain without arcs -/

/-- The chain `0 → 1 → 2`. -/
def chain3 : ADMG (Fin 3) where
  dir a b := (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2)
  decDir := fun a b => inferInstanceAs (Decidable ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2)))
  bi _ _ := False
  decBi := fun _ _ => instDecidableFalse
  bi_symm := fun _ _ h => h
  bi_irrefl := fun _ h => h
  rank v := v.val
  rank_strict_mono := by decide

/-- All six orders of the chain are valid. -/
theorem chain3_valid : ∀ l ∈ ([[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1],
    [2, 1, 0]] : List (List (Fin 3))), chain3.ValidSeq ∅ l := by
  decide

theorem chain3_reachable : ∀ R : Finset (Fin 3), chain3.Reachable R := by decide

end Examples.Nested
