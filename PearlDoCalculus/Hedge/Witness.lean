/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.Hedge.FromID

/-!
# Deciding a hedge

This file makes `IsHedge G U X Y F F'` decidable, so that `decide` checks on a concrete
graph that a given pair of sets is a hedge, and computes the hedge that the proof of step
H2 builds when the ID check says no (`docs/design-hedge-witness.md`, units 1 and 2).

**Why.** When `lake exe idcheck` says no, it prints the hedge that blocks identification,
and its certificate proves by `decide` that the printed sets form a hedge for the query.
Seven of the nine fields of `IsHedge` are decidable as they stand. The other two say that
`F` and `F'` are c-connected (`CConn`), and `CConn` is stated with the c-component
`ccomp`, a filter over `ReflTransGen` that does not compute.

**How.** `cconn_iff_ccIn` restates `CConn` with the computable closure `ccIn` that the ID
check uses: `F` is c-connected exactly when the closure of every node of `F` inside `F` is
all of `F`. It follows from `IdAlgo.ccIn_eq`. `isHedge_iff` restates `IsHedge` as a
conjunction in which `CConn` is replaced in this way, and the instance
`instDecidableIsHedge` decides that conjunction. No definition changes.

The witness follows the proof of `idCheck_false_hedge`. `stuckAt` runs IDENTIFY as
`identifyN` does and returns the set `T` where it stops, if it does (`stuckAt_stuck`:
IDENTIFY is stuck there; `stuckAt_isSome`: it stops exactly when `identifyN` says no).
`hedgeAt G U X Y y` is the pair of the block of `y` and that set, a hedge by
`hedge_of_stuck` (`Hedge/FromID`), the lemma the proof of H2 uses. `hedgeFrom` takes the
first candidate of a list that gives one: it is a hedge (`hedgeFrom_spec`), and if the
list has every vertex, it exists exactly when the ID check says no (`hedgeFrom_isSome`).
`lake exe idcheck` evaluates `hedgeFrom` with the list `List.finRange n`.

**Main results.** `cconn_iff_ccIn`, `isHedge_iff`, the instance `instDecidableIsHedge`;
`stuckAt`, `stuckTop`, `stuckAt_stuck`, `stuckAt_isSome`, `stuckTop_stuck`,
`stuckTop_isSome`; `block`, `hedgeAt`, `hedgeFrom`, `hedgeAt_spec`, `hedgeAt_isSome`,
`hedgeFrom_spec`, `hedgeFrom_isSome_iff`, `hedgeFrom_isSome`.
-/

@[expose] public section

open PearlDoCalculus DAG DAG.CausalModel DoCalculus Identification Identification.CFactor
open IdAlgo

namespace Hedge

variable {V : Type*} [DecidableEq V] [Fintype V]

/-! ## Deciding `IsHedge` -/

/-- **C-connectedness through `ccIn`**: `F` is c-connected inside itself exactly when, for
every node `a` of `F`, the closure of `{a}` under latent steps inside `F` is all of `F`. -/
theorem cconn_iff_ccIn (G : DAG V) (U F : Finset V) :
    CConn G U F ↔ ∀ a ∈ F, F ⊆ ccIn G U F {a} := by
  constructor
  · intro h a ha b hb
    rw [ccIn_eq G U F a ha]
    exact Finset.mem_inter.mpr ⟨hb, h a ha b hb⟩
  · intro h a ha b hb
    have hb' := h a ha hb
    rw [ccIn_eq G U F a ha] at hb'
    exact (Finset.mem_inter.mp hb').2

/-- **`IsHedge` as a decidable conjunction**: the nine fields in order, with `CConn`
replaced by its `ccIn` form (`cconn_iff_ccIn`). -/
theorem isHedge_iff (G : DAG V) (U X Y F F' : Finset V) :
    IsHedge G U X Y F F' ↔
      F ⊆ F' ∧ F ≠ F' ∧ ancIn G F (rootsIn G F) = F ∧ ancIn G F' (rootsIn G F) = F' ∧
      (∀ v ∈ F, v ∉ X) ∧ (∃ x ∈ X, x ∈ F') ∧
      rootsIn G F ⊆ ancIn (cutIn G X) Finset.univ Y ∧
      (∀ a ∈ F, F ⊆ ccIn G U F {a}) ∧ (∀ a ∈ F', F' ⊆ ccIn G U F' {a}) := by
  rw [← cconn_iff_ccIn, ← cconn_iff_ccIn]
  constructor
  · intro h
    exact ⟨h.sub, h.ne, h.rootF, h.rootF', h.out, h.meet, h.anc, h.conn, h.conn'⟩
  · intro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-- **`IsHedge` is decidable**, through `isHedge_iff`. So `decide` checks a hedge on a
concrete graph. -/
instance instDecidableIsHedge (G : DAG V) (U X Y F F' : Finset V) :
    Decidable (IsHedge G U X Y F F') :=
  decidable_of_iff _ (isHedge_iff G U X Y F F').symm

/-! ## Where IDENTIFY stops, computed

`stuckAt` follows `identifyN` case by case and returns the set `T` at which `identifyN`
answers no because every node of `T` is an ancestor of the target inside `T`. -/

/-- The set at which IDENTIFY stops, if it does: `identifyN` with the answer `false`
replaced by `some T`. -/
def stuckAt (G : DAG V) (U : Finset V) : ℕ → Finset V → Finset V → Option (Finset V)
  | 0, _, _ => none
  | n + 1, T, C =>
    if ancIn G T C = C then none
    else if ancIn G T C = T then some T
    else stuckAt G U n (ccIn G U (ancIn G T C) C) C

/-- `stuckAt` started as `identifyTop` starts `identifyN`. -/
def stuckTop (G : DAG V) (U D : Finset V) : Option (Finset V) :=
  stuckAt G U (Fintype.card V + 1) (ccIn G U Finset.univ D) D

/-- **`stuckAt` finds a set where IDENTIFY is stuck**, under the hypotheses of
`identifyN_false`. -/
theorem stuckAt_stuck (G : DAG V) (U : Finset V) :
    ∀ n T C T₀, C ⊆ T → IsLatClosed G U T → (∃ T', C ⊆ T' ∧ T ⊆ T' ∧ ccIn G U T' C = T) →
      stuckAt G U n T C = some T₀ → Stuck G U C T₀ := by
  intro n
  induction n with
  | zero =>
    intro T C T₀ _ _ _ h
    exact absurd h (by simp [stuckAt])
  | succ n ih =>
    intro T C T₀ hCT hT hcc h
    have hAT : ancIn G T C ⊆ T := ancIn_subset G T C hCT
    have hCA : C ⊆ ancIn G T C := anc_sup G T C
    simp only [stuckAt] at h
    by_cases h1 : ancIn G T C = C
    · rw [if_pos h1] at h
      exact absurd h (by simp)
    · rw [if_neg h1] at h
      by_cases h2 : ancIn G T C = T
      · rw [if_pos h2] at h
        rw [← Option.some.inj h]
        exact ⟨hCT, fun e => h1 (h2.trans e.symm), h2, hT, hcc⟩
      · rw [if_neg h2] at h
        have hA : IsLatClosed G U (ancIn G T C) := fun v hv u hu e =>
          anc_closed G T C hCT u (hT v (hAT hv) u hu e) ⟨v, hv, e⟩
        have hT'A : ccIn G U (ancIn G T C) C ⊆ ancIn G T C := ccIn_subset G U _ C hCA
        have hT' : IsLatClosed G U (ccIn G U (ancIn G T C) C) := fun v hv u hu e =>
          cc_closed G U _ C hCA u (hA v (hT'A hv) u hu e) ⟨v, hv, Or.inr ⟨hu, e⟩⟩
        exact ih _ C T₀ (cc_sup G U _ C) hT' ⟨ancIn G T C, hCA, hT'A, rfl⟩ h

/-- **`stuckAt` finds a set exactly when IDENTIFY says no**, when the fuel exceeds `|T|`. -/
theorem stuckAt_isSome (G : DAG V) (U : Finset V) :
    ∀ n T C, C ⊆ T → T.card < n →
      ((stuckAt G U n T C).isSome = true ↔ identifyN G U n T C = false) := by
  intro n
  induction n with
  | zero =>
    intro T C _ hn
    exact absurd hn (Nat.not_lt_zero _)
  | succ n ih =>
    intro T C hCT hn
    have hAT : ancIn G T C ⊆ T := ancIn_subset G T C hCT
    have hCA : C ⊆ ancIn G T C := anc_sup G T C
    simp only [stuckAt, identifyN]
    by_cases h1 : ancIn G T C = C
    · rw [if_pos h1, if_pos h1]
      simp
    · rw [if_neg h1, if_neg h1]
      by_cases h2 : ancIn G T C = T
      · rw [if_pos h2, if_pos h2]
        simp
      · rw [if_neg h2, if_neg h2]
        have hT'A : ccIn G U (ancIn G T C) C ⊆ ancIn G T C := ccIn_subset G U _ C hCA
        have hss : ancIn G T C ⊂ T := Finset.ssubset_iff_subset_ne.mpr ⟨hAT, h2⟩
        have hcard : (ccIn G U (ancIn G T C) C).card < n :=
          lt_of_le_of_lt (Finset.card_le_card hT'A)
            (lt_of_lt_of_le (Finset.card_lt_card hss) (Nat.lt_succ_iff.mp hn))
        exact ih _ C (cc_sup G U _ C) hcard

/-- If `stuckTop` finds a set, IDENTIFY is stuck there. -/
theorem stuckTop_stuck (G : DAG V) (U D T : Finset V) (h : stuckTop G U D = some T) :
    Stuck G U D T := by
  have hlat : IsLatClosed G U (ccIn G U Finset.univ D) := fun v hv u hu e =>
    cc_closed G U _ D (Finset.subset_univ D) u (Finset.mem_univ u) ⟨v, hv, Or.inr ⟨hu, e⟩⟩
  exact stuckAt_stuck G U _ _ D T (cc_sup G U _ D) hlat
    ⟨Finset.univ, Finset.subset_univ D, Finset.subset_univ _, rfl⟩ h

/-- `stuckTop` finds a set exactly when `identifyTop` says no. -/
theorem stuckTop_isSome (G : DAG V) (U D : Finset V) :
    (stuckTop G U D).isSome = true ↔ identifyTop G U D = false :=
  stuckAt_isSome G U _ _ D (cc_sup G U _ D) (Nat.lt_succ_of_le (Finset.card_le_univ _))

/-! ## The witness

`hedgeAt` is the hedge that the proof of step H2 builds for one candidate `y`: the block
`D` of `y` and the set where IDENTIFY stops on `D` (`hedge_of_stuck`). `hedgeFrom` takes
the first candidate of a list for which there is one. -/

/-- The block of `y`: its c-component in `G_{X̄}[S]`, with `S` the ancestors of `Y` in
`G_{X̄}`. -/
def block (G : DAG V) (U X Y : Finset V) (y : V) : Finset V :=
  ccIn (cutIn G X) U (ancIn (cutIn G X) Finset.univ Y) {y}

/-- The hedge for one candidate `y`: if `y` is an observed ancestor of `Y` in `G_{X̄}`
outside `X`, its block and the set where IDENTIFY stops on it. -/
def hedgeAt (G : DAG V) (U X Y : Finset V) (y : V) : Option (Finset V × Finset V) :=
  if y ∈ ancIn (cutIn G X) Finset.univ Y ∧ y ∉ U ∧ y ∉ X then
    (stuckTop G U (block G U X Y y)).map fun T => (block G U X Y y, T)
  else none

/-- **The hedge witness**: the hedge of the first candidate in `l` that has one. -/
def hedgeFrom (G : DAG V) (U X Y : Finset V) : List V → Option (Finset V × Finset V)
  | [] => none
  | y :: l =>
    match hedgeAt G U X Y y with
    | some p => some p
    | none => hedgeFrom G U X Y l

/-- `hedgeAt` gives a hedge. -/
theorem hedgeAt_spec (G : DAG V) (U X Y : Finset V) (hXO : X ⊆ Uᶜ) (y : V)
    {F F' : Finset V} (h : hedgeAt G U X Y y = some (F, F')) : IsHedge G U X Y F F' := by
  unfold hedgeAt at h
  split_ifs at h with hc
  obtain ⟨T, hT, he⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  exact hedge_of_stuck G U X Y hXO y hc.1 hc.2.2 (stuckTop_stuck G U _ T hT)

/-- `hedgeAt` gives a hedge exactly for a candidate on which the ID check fails. -/
theorem hedgeAt_isSome (G : DAG V) (U X Y : Finset V) (y : V) :
    (hedgeAt G U X Y y).isSome = true ↔ y ∈ ancIn (cutIn G X) Finset.univ Y ∧ y ∉ U ∧
      y ∉ X ∧ identifyTop G U (block G U X Y y) = false := by
  unfold hedgeAt
  split_ifs with hc
  · rw [Option.isSome_map, stuckTop_isSome]
    exact ⟨fun h => ⟨hc.1, hc.2.1, hc.2.2, h⟩, fun h => h.2.2.2⟩
  · simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    exact fun h => hc ⟨h.1, h.2.1, h.2.2.1⟩

/-- **The witness is a hedge.** -/
theorem hedgeFrom_spec (G : DAG V) (U X Y : Finset V) (hXO : X ⊆ Uᶜ) :
    ∀ (l : List V) {F F' : Finset V}, hedgeFrom G U X Y l = some (F, F') →
      IsHedge G U X Y F F' := by
  intro l
  induction l with
  | nil => intro F F' h; exact absurd h (by simp [hedgeFrom])
  | cons y l ih =>
    intro F F' h
    unfold hedgeFrom at h
    split at h
    · next p hp =>
      rw [Option.some.inj h] at hp
      exact hedgeAt_spec G U X Y hXO y hp
    · exact ih h

/-- `hedgeFrom` finds a hedge exactly when some candidate in `l` has one. -/
theorem hedgeFrom_isSome_iff (G : DAG V) (U X Y : Finset V) :
    ∀ l : List V, (hedgeFrom G U X Y l).isSome = true ↔
      ∃ y ∈ l, (hedgeAt G U X Y y).isSome = true := by
  intro l
  induction l with
  | nil => simp [hedgeFrom]
  | cons y l ih =>
    unfold hedgeFrom
    split
    · next p hp =>
      simp only [Option.isSome_some, true_iff]
      exact ⟨y, List.mem_cons_self, by rw [hp]; rfl⟩
    · next hp =>
      rw [ih]
      constructor
      · rintro ⟨z, hz, h⟩
        exact ⟨z, List.mem_cons_of_mem y hz, h⟩
      · rintro ⟨z, hz, h⟩
        rcases List.mem_cons.mp hz with rfl | hz
        · rw [hp] at h
          exact absurd h (by simp)
        · exact ⟨z, hz, h⟩

/-- **The witness exists exactly when the ID check says no**, when `l` lists every vertex. -/
theorem hedgeFrom_isSome (G : DAG V) (U X Y : Finset V) (l : List V) (hl : ∀ v, v ∈ l) :
    (hedgeFrom G U X Y l).isSome = true ↔ idCheck G U X Y = false := by
  rw [hedgeFrom_isSome_iff]
  unfold idCheck
  rw [decide_eq_false_iff_not]
  simp only [hedgeAt_isSome, not_forall, Bool.not_eq_true, exists_prop]
  constructor
  · rintro ⟨y, _, hy, hU, hX, h⟩
    exact ⟨y, hy, hU, hX, h⟩
  · rintro ⟨y, hy, hU, hX, h⟩
    exact ⟨y, hl y, hy, hU, hX, h⟩

end Hedge
