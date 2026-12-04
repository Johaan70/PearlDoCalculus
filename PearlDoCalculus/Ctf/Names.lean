/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.Ctf.Check

/-!
# The unification of the check, and names for its classes (phase 4, unit M7a)

The completeness of the counterfactual check (`docs/design-phase4.md`, "Completeness by
success bits") builds models in which the value of every variable of the check is a *name*
for its class under the check's unification. This file proves that the unification is an
equivalence and defines the names.

**Key equality is an equivalence.** `keyEqN n` at a vertex reads its argument only at the
parents (`keyW_congr`), so it is constant once the fuel reaches the number of ancestors of
the vertex (`keyEqN_stable`), and `kTop` is its own unfolding (`keyW_kTop`). At every fuel it
is symmetric (`keyEqN_symm`); with enough fuel it is reflexive (`kTop_refl`); and when the
query is not `0` it is transitive (`keyEqN_trans`), because two constants of one variable
would make two key-equal events with different values (`cstW_unique`).

**Names.** The name of a variable `W_s` (`nameOf`) is its constant, if it has one, and
otherwise a representative of its key class among the variables of the check. A parent slot
(`slotName`) is named by its constant or by its variable. Equal names give a true answer of
the check (`slotW_of_slotName`, `slotVarW_of_slotName`), so a failed Definition 6 pair has
different names; variables of one vertex whose parents have equal names have equal names
(`nameOf_eq_of_slots`); an event is named by its value (`nameOf_qvars`).

**Main results.** `keyEqN_stable`, `keyW_kTop`, `kTop_refl`, `keyEqN_symm`, `keyEqN_trans`,
`cstW_unique`, `labs`, `Name`, `nameOf`, `slotName`, `nameOf_congr`, `slotW_of_slotName`,
`slotVarW_of_slotName`, `nameOf_eq_of_slots`, `nameOf_qvars`, `slotName_ne_none`.
-/

@[expose] public section

open PearlDoCalculus DAG DAG.CausalModel DoCalculus
open scoped ENNReal

namespace PearlDoCalculus.Ctf

variable {V : Type} [DecidableEq V] [Fintype V] {G : DAG V} {U : Finset V} {q : SQuery V}

/-- A key equality: a test at each vertex of two symbolic interventions. -/
abbrev KeyFn (V : Type) : Type := V → SInterv V → SInterv V → Bool

/-! ## Key equality reads its argument only at the parents -/

section Congr

variable {k k' : KeyFn V}

theorem cstW_congr {P : V} (h : k P = k' P) : cstW G q k P = cstW G q k' P := by
  funext s c
  simp only [cstW, h]

theorem veqW_congr {P : V} (h : k P = k' P) : veqW G q k P = veqW G q k' P := by
  funext s s'
  simp only [veqW, h, cstW_congr h]

theorem slotW_congr {P : V} (h : k P = k' P) : slotW G q k P = slotW G q k' P := by
  funext t t'
  simp only [slotW, cstW_congr h, veqW_congr h]

theorem keyW_congr {W : V} (h : ∀ P ∈ G.parents W, k P = k' P) :
    keyW G U q k W = keyW G U q k' W := by
  funext t t'
  simp only [keyW]
  exact decide_eq_decide.mpr (forall₂_congr fun P hP => by rw [slotW_congr (h P hP)])

end Congr

/-! ## Monotonicity in the fuel -/

section Mono

/-- One key equality implies another. -/
def KLe (k k' : KeyFn V) : Prop := ∀ P s s', k P s s' = true → k' P s s' = true

variable {k k' : KeyFn V}

theorem cstW_iff {P : V} {s : SInterv V} {c : ℕ} :
    cstW G q k P s c = true ↔
      ∃ x ∈ qvars G q, x.1 = P ∧ x.2.2 = c ∧ (x.2.1 = s ∨ k P s x.2.1 = true) := by
  simp only [cstW, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    and_assoc]

theorem veqW_iff {P : V} {s s' : SInterv V} :
    veqW G q k P s s' = true ↔ k P s s' = true ∨
      ∃ x ∈ qvars G q, cstW G q k P s x.2.2 = true ∧ cstW G q k P s' x.2.2 = true := by
  simp only [veqW, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true]

theorem cstW_mono (h : KLe k k') {P : V} {s : SInterv V} {c : ℕ}
    (hc : cstW G q k P s c = true) : cstW G q k' P s c = true := by
  obtain ⟨x, hx, h1, h2, h3⟩ := cstW_iff.mp hc
  exact cstW_iff.mpr ⟨x, hx, h1, h2, h3.imp id (h _ _ _)⟩

theorem veqW_mono (h : KLe k k') {P : V} {s s' : SInterv V}
    (hv : veqW G q k P s s' = true) : veqW G q k' P s s' = true := by
  rcases veqW_iff.mp hv with h1 | ⟨x, hx, h1, h2⟩
  · exact veqW_iff.mpr (Or.inl (h _ _ _ h1))
  · exact veqW_iff.mpr (Or.inr ⟨x, hx, cstW_mono h h1, cstW_mono h h2⟩)

theorem slotW_mono (h : KLe k k') {P : V} {t t' : SInterv V}
    (hs : slotW G q k P t t' = true) : slotW G q k' P t t' = true := by
  cases h1 : t P <;> cases h2 : t' P <;> simp only [slotW, h1, h2] at hs ⊢
  · exact veqW_mono h hs
  · exact cstW_mono h hs
  · exact cstW_mono h hs
  · exact hs

theorem keyW_mono (h : KLe k k') : KLe (keyW G U q k) (keyW G U q k') := by
  intro W t t' hk
  simp only [keyW, decide_eq_true_eq] at hk ⊢
  exact fun P hP hPU => slotW_mono h (hk P hP hPU)

theorem keyEqN_mono_succ (n : ℕ) : KLe (keyEqN G U q n) (keyEqN G U q (n + 1)) := by
  induction n with
  | zero => intro P s s' h; exact absurd h (by simp [keyEqN])
  | succ n ih => exact keyW_mono ih

theorem keyEqN_mono {n m : ℕ} (h : n ≤ m) : KLe (keyEqN G U q n) (keyEqN G U q m) := by
  induction h with
  | refl => exact fun _ _ _ h => h
  | step _ ih => exact fun P s s' h => keyEqN_mono_succ _ _ _ _ (ih _ _ _ h)

end Mono

/-! ## The number of ancestors, and stabilization -/

section Height

variable (G) in
/-- The number of ancestors of `W`, `W` included. -/
def ht (W : V) : ℕ := (ancCut G ∅ W).card

theorem rank_le_of_mem_ancCut {X : Finset V} {u v : V} (h : u ∈ ancCut G X v) :
    G.rank u ≤ G.rank v := by
  have := ancCut_least (S := Finset.univ.filter fun w => G.rank w ≤ G.rank v)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩) (fun w hw _ p hp => by
      have h1 := (Finset.mem_filter.mp hw).2
      have h2 := G.rank_strict_mono _ _ (mem_parents.mp hp)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩) h
  exact (Finset.mem_filter.mp this).2

theorem ht_lt {P W : V} (hP : P ∈ G.parents W) : ht G P < ht G W := by
  have hPW : P ∈ ancCut G ∅ W := ancCut_closed (mem_ancCut_self _ _) (Finset.notMem_empty _) hP
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset (ancCut_subset_of_mem hPW)).mpr
    ⟨W, mem_ancCut_self _ _, fun hW => ?_⟩)
  have h1 := rank_le_of_mem_ancCut hW
  have h2 := G.rank_strict_mono _ _ (mem_parents.mp hP)
  omega

theorem ht_pos (W : V) : 0 < ht G W := Finset.card_pos.mpr ⟨W, mem_ancCut_self _ _⟩

theorem ht_le (W : V) : ht G W ≤ Fintype.card V := Finset.card_le_univ _

/-- **Key equality is constant** once the fuel reaches the number of ancestors. -/
theorem keyEqN_stable (W : V) (n n' : ℕ) (hn : ht G W ≤ n) (hn' : ht G W ≤ n') :
    keyEqN G U q n W = keyEqN G U q n' W := by
  obtain ⟨h, hh⟩ : ∃ h, ht G W = h := ⟨_, rfl⟩
  induction h using Nat.strong_induction_on generalizing W n n' with
  | _ h ih =>
    have hpos := ht_pos (G := G) W
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := Nat.exists_eq_add_one_of_ne_zero (by omega)
    obtain ⟨n', rfl⟩ : ∃ k, n' = k + 1 := Nat.exists_eq_add_one_of_ne_zero (by omega)
    simp only [keyEqN]
    refine keyW_congr fun P hP => ?_
    have := ht_lt hP
    exact ih _ (hh ▸ this) P n n' (by omega) (by omega) rfl

theorem kTop_eq {W : V} {n : ℕ} (hn : ht G W ≤ n) : kTop G U q W = keyEqN G U q n W :=
  keyEqN_stable W _ _ (ht_le W) hn

/-- `kTop` is its own unfolding. -/
theorem keyW_kTop (W : V) : keyW G U q (kTop G U q) W = kTop G U q W := by
  show keyEqN G U q (Fintype.card V + 1) W = _
  rw [kTop_eq (ht_le W |>.trans (Nat.le_succ _))]

theorem le_kTop (n : ℕ) : KLe (keyEqN G U q n) (kTop G U q) := by
  intro P s s' h
  by_cases hn : n ≤ Fintype.card V
  · exact keyEqN_mono hn _ _ _ h
  · rw [kTop_eq (G := G) (U := U) (q := q) ((ht_le P).trans (le_of_not_ge hn))]
    exact h

end Height

/-! ## Reflexivity and symmetry -/

section Equiv

theorem keyEqN_refl (W : V) (n : ℕ) (hn : ht G W ≤ n) (t : SInterv V) :
    keyEqN G U q n W t t = true := by
  obtain ⟨h, hh⟩ : ∃ h, ht G W = h := ⟨_, rfl⟩
  induction h using Nat.strong_induction_on generalizing W n t with
  | _ h ih =>
    have hpos := ht_pos (G := G) W
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := Nat.exists_eq_add_one_of_ne_zero (by omega)
    simp only [keyEqN, keyW, decide_eq_true_eq]
    intro P hP _
    have := ht_lt hP
    cases h1 : t P with
    | some c => simp [slotW, h1]
    | none =>
      simp only [slotW, h1]
      exact veqW_iff.mpr (Or.inl (ih _ (hh ▸ this) P n (by omega) _ rfl))

theorem kTop_refl (W : V) (t : SInterv V) : kTop G U q W t t = true :=
  keyEqN_refl W _ (ht_le W) t

/-- A key equality is symmetric. -/
def KSymm (k : KeyFn V) : Prop := ∀ P s s', k P s s' = k P s' s

theorem slotW_symm {k : KeyFn V} (hk : KSymm k) (P : V) (t t' : SInterv V) :
    slotW G q k P t t' = slotW G q k P t' t := by
  cases h1 : t P <;> cases h2 : t' P <;> simp only [slotW, h1, h2]
  · simp only [veqW, hk P, Bool.and_comm]
  · simp only [eq_comm]

theorem keyEqN_symm (n : ℕ) : KSymm (keyEqN G U q n) := by
  induction n with
  | zero => intro _ _ _; rfl
  | succ n ih =>
    intro W t t'
    simp only [keyEqN, keyW]
    exact decide_eq_decide.mpr (forall₂_congr fun P _ => by rw [slotW_symm ih])

theorem kTop_symm : KSymm (kTop G U q) := keyEqN_symm _

end Equiv

/-! ## Transitivity, when the query is not `0` -/

section Trans

/-- A key equality is transitive. -/
def KTrans (k : KeyFn V) : Prop :=
  ∀ P s s' s'', k P s s' = true → k P s' s'' = true → k P s s'' = true

variable {k : KeyFn V}

/-- A constant passes along a key equality. -/
theorem cstW_transfer (hs : KSymm k) (ht : KTrans k) {P : V} {s s' : SInterv V} {c : ℕ}
    (h : k P s s' = true) (hc : cstW G q k P s c = true) : cstW G q k P s' c = true := by
  obtain ⟨x, hx, h1, h2, h3⟩ := cstW_iff.mp hc
  refine cstW_iff.mpr ⟨x, hx, h1, h2, Or.inr ?_⟩
  rcases h3 with h3 | h3
  · rw [h3, hs]
    exact h
  · exact ht _ _ _ _ (by rw [hs]; exact h) h3

/-- **A variable has at most one constant** when the query is not `0`. -/
theorem cstW_unique (hz : zeroQ G U q = false) (hs : KSymm k) (ht : KTrans k)
    (hle : KLe k (kTop G U q)) {P : V} {s : SInterv V} {c c' : ℕ}
    (h : cstW G q k P s c = true) (h' : cstW G q k P s c' = true) : c = c' := by
  obtain ⟨x, hx, h1, h2, h3⟩ := cstW_iff.mp h
  obtain ⟨y, hy, h1', h2', h3'⟩ := cstW_iff.mp h'
  by_contra hne
  have hk : x.2.1 = y.2.1 ∨ kTop G U q x.1 x.2.1 y.2.1 = true := by
    rcases h3 with h3 | h3 <;> rcases h3' with h3' | h3'
    · exact Or.inl (h3.trans h3'.symm)
    · exact Or.inr (by rw [h1, h3]; exact hle _ _ _ h3')
    · exact Or.inr (by rw [h1, h3']; exact hle _ _ _ (by rw [hs]; exact h3))
    · exact Or.inr (by rw [h1]; exact hle _ _ _ (ht _ _ _ _ (by rw [hs]; exact h3) h3'))
  have : zeroQ G U q = true := by
    simp only [zeroQ, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    exact Or.inr ⟨x, hx, y, hy, ⟨⟨h1.trans h1'.symm, by rw [h2, h2']; exact hne⟩, hk⟩⟩
  rw [hz] at this
  exact absurd this (by simp)

theorem veqW_trans (hz : zeroQ G U q = false) (hs : KSymm k) (ht : KTrans k)
    (hle : KLe k (kTop G U q)) {P : V} {s s' s'' : SInterv V}
    (h : veqW G q k P s s' = true) (h' : veqW G q k P s' s'' = true) :
    veqW G q k P s s'' = true := by
  rcases veqW_iff.mp h with h | ⟨x, hx, h1, h2⟩ <;> rcases veqW_iff.mp h' with h' | ⟨y, hy, h1', h2'⟩
  · exact veqW_iff.mpr (Or.inl (ht _ _ _ _ h h'))
  · exact veqW_iff.mpr (Or.inr ⟨y, hy, cstW_transfer hs ht (by rw [hs]; exact h) h1', h2'⟩)
  · exact veqW_iff.mpr (Or.inr ⟨x, hx, h1, cstW_transfer hs ht h' h2⟩)
  · rw [cstW_unique hz hs ht hle h2 h1'] at h1
    exact veqW_iff.mpr (Or.inr ⟨y, hy, h1, h2'⟩)

theorem veqW_symm (hs : KSymm k) (P : V) (s s' : SInterv V) :
    veqW G q k P s s' = veqW G q k P s' s := by
  simp only [veqW, hs P, Bool.and_comm]

/-- A constant passes along an equality of variables. -/
theorem cstW_of_veqW (hz : zeroQ G U q = false) (hs : KSymm k) (ht : KTrans k)
    (hle : KLe k (kTop G U q)) {P : V} {s s' : SInterv V} {c : ℕ}
    (h : veqW G q k P s s' = true) (hc : cstW G q k P s' c = true) : cstW G q k P s c = true := by
  rcases veqW_iff.mp h with h | ⟨x, -, h1, h2⟩
  · exact cstW_transfer hs ht (by rw [hs]; exact h) hc
  · rw [cstW_unique hz hs ht hle hc h2]
    exact h1

theorem slotW_trans (hz : zeroQ G U q = false) (hs : KSymm k) (ht : KTrans k)
    (hle : KLe k (kTop G U q)) {P : V} {t t' t'' : SInterv V}
    (h : slotW G q k P t t' = true) (h' : slotW G q k P t' t'' = true) :
    slotW G q k P t t'' = true := by
  cases h1 : t P with
  | none =>
    cases h2 : t' P with
    | none =>
      cases h3 : t'' P with
      | none =>
        simp only [slotW, h1, h2, h3] at h h' ⊢
        exact veqW_trans hz hs ht hle h h'
      | some c'' =>
        simp only [slotW, h1, h2, h3] at h h' ⊢
        exact cstW_of_veqW hz hs ht hle h h'
    | some c' =>
      cases h3 : t'' P with
      | none =>
        simp only [slotW, h1, h2, h3] at h h' ⊢
        obtain ⟨x, hx, -, h2x, -⟩ := cstW_iff.mp h
        exact veqW_iff.mpr (Or.inr ⟨x, hx, h2x ▸ h, h2x ▸ h'⟩)
      | some c'' =>
        simp only [slotW, h1, h2, h3, decide_eq_true_eq] at h h' ⊢
        exact h' ▸ h
  | some c =>
    cases h2 : t' P with
    | none =>
      cases h3 : t'' P with
      | none =>
        simp only [slotW, h1, h2, h3] at h h' ⊢
        rw [veqW_symm hs] at h'
        exact cstW_of_veqW hz hs ht hle h' h
      | some c'' =>
        simp only [slotW, h1, h2, h3, decide_eq_true_eq] at h h' ⊢
        exact cstW_unique hz hs ht hle h h'
    | some c' =>
      cases h3 : t'' P with
      | none =>
        simp only [slotW, h1, h2, h3, decide_eq_true_eq] at h h' ⊢
        exact h ▸ h'
      | some c'' =>
        simp only [slotW, h1, h2, h3, decide_eq_true_eq] at h h' ⊢
        exact h.trans h'

/-- **Key equality is transitive** when the query is not `0`, at every fuel. -/
theorem keyEqN_trans (hz : zeroQ G U q = false) (n : ℕ) : KTrans (keyEqN G U q n) := by
  induction n with
  | zero => intro _ _ _ _ h; exact absurd h (by simp [keyEqN])
  | succ n ih =>
    intro W t t' t'' h h'
    simp only [keyEqN, keyW, decide_eq_true_eq] at h h' ⊢
    exact fun P hP hPU => slotW_trans hz (keyEqN_symm n) ih (le_kTop n) (h P hP hPU) (h' P hP hPU)

theorem kTop_trans (hz : zeroQ G U q = false) : KTrans (kTop G U q) := keyEqN_trans hz _

theorem kTop_le : KLe (kTop G U q) (kTop G U q) := fun _ _ _ h => h

end Trans

/-! ## Names -/

section Names

/-- The labels of the query: the values of its events and of its subscripts. -/
noncomputable def labs (q : SQuery V) : Finset ℕ :=
  (q.flatMap fun a => a.val :: (Finset.univ : Finset V).toList.filterMap a.sub).toFinset

omit [DecidableEq V] in
theorem val_mem_labs {a : SAtom V} (ha : a ∈ q) : a.val ∈ labs q := by
  simp only [labs, List.mem_toFinset, List.mem_flatMap]
  exact ⟨a, ha, List.mem_cons_self⟩

omit [DecidableEq V] in
theorem sub_mem_labs {a : SAtom V} (ha : a ∈ q) {v : V} {c : ℕ} (h : a.sub v = some c) :
    c ∈ labs q := by
  simp only [labs, List.mem_toFinset, List.mem_flatMap]
  exact ⟨a, ha, List.mem_cons_of_mem _ (List.mem_filterMap.mpr ⟨v, by simp, h⟩)⟩

theorem minimize_some {α : V → Type} {x : Interv α} {v u : V} {c : α u}
    (h : minimize G x v u = some c) : x u = some c := by
  rw [minimize_apply] at h
  split_ifs at h
  · exact h

theorem labs_of_qvars {x : V × SInterv V × ℕ} (hx : x ∈ qvars G q) : x.2.2 ∈ labs q := by
  obtain ⟨a, ha, -, rfl⟩ := mem_qvars.mp hx
  exact val_mem_labs ha

theorem labs_of_cstW {k : KeyFn V} {P : V} {s : SInterv V} {c : ℕ}
    (h : cstW G q k P s c = true) : c ∈ labs q := by
  obtain ⟨x, hx, -, rfl, -⟩ := cstW_iff.mp h
  exact labs_of_qvars hx

/-- A subscript of a variable gives a parent a label of the query. -/
theorem labs_of_vars {W P : V} {t : SInterv V} (hk : (W, t) ∈ vars G U q) {c : ℕ}
    (h : t P = some c) : c ∈ labs q := by
  obtain ⟨x, hx, -, -, -, rfl⟩ := mem_vars.mp hk
  obtain ⟨a, ha, -, rfl⟩ := mem_qvars.mp hx
  exact sub_mem_labs ha (minimize_some (minimize_some h))

variable (G U q) in
/-- **The names**: a label of the query, or a variable of the check (a representative of
its key class). -/
abbrev Name : Type := {c // c ∈ labs q} ⊕ {k // k ∈ vars G U q}

open Classical in
variable (G U q) in
/-- The name given by a set of constants and a key class. -/
noncomputable def nameOfP (pc : ℕ → Prop) (pk : V × SInterv V → Prop) : Option (Name G U q) :=
  if h : ∃ c, pc c then
    (if h2 : Classical.choose h ∈ labs q then some (.inl ⟨_, h2⟩) else none)
  else if h' : ∃ k, k ∈ vars G U q ∧ pk k then
    some (.inr ⟨Classical.choose h', (Classical.choose_spec h').1⟩)
  else none

variable (G U q) in
/-- **The name of the variable `W_s`**: its constant, if it has one, and otherwise the
representative of its key class. -/
noncomputable def nameOf (W : V) (s : SInterv V) : Option (Name G U q) :=
  nameOfP G U q (fun c => cstW G q (kTop G U q) W s c = true)
    (fun k => k.1 = W ∧ kTop G U q W s k.2 = true)

variable (G U q) in
/-- The name of the parent `P` under `t`: its constant, or the name of the variable
`P_{t_P}`. -/
noncomputable def slotName (t : SInterv V) (P : V) : Option (Name G U q) :=
  match t P with
  | some c => if h : c ∈ labs q then some (.inl ⟨c, h⟩) else none
  | none => nameOf G U q P (minimize G t P)

/-- Key-equal variables have the same name. -/
theorem nameOf_congr (hz : zeroQ G U q = false) {W : V} {s s' : SInterv V}
    (h : kTop G U q W s s' = true) : nameOf G U q W s = nameOf G U q W s' := by
  have hs := kTop_symm (G := G) (U := U) (q := q)
  have ht := kTop_trans hz
  have e1 : (fun c => cstW G q (kTop G U q) W s c = true) =
      (fun c => cstW G q (kTop G U q) W s' c = true) := by
    funext c
    exact propext ⟨cstW_transfer hs ht h, cstW_transfer hs ht (by rw [hs]; exact h)⟩
  have e2 : (fun k : V × SInterv V => k.1 = W ∧ kTop G U q W s k.2 = true) =
      (fun k => k.1 = W ∧ kTop G U q W s' k.2 = true) := by
    funext k
    refine propext (and_congr_right fun _ => ⟨fun h' => ht _ _ _ _ (by rw [hs]; exact h) h',
      fun h' => ht _ _ _ _ h h'⟩)
  unfold nameOf
  rw [e1, e2]

theorem nameOf_inl {W : V} {s : SInterv V} {c : {c // c ∈ labs q}}
    (h : nameOf G U q W s = some (.inl c)) : cstW G q (kTop G U q) W s c.1 = true := by
  unfold nameOf nameOfP at h
  split_ifs at h with h1 h2 h3
  all_goals first | (simp at h; done) | (cases h; exact Classical.choose_spec h1)

theorem nameOf_inr {W : V} {s : SInterv V} {k : {k // k ∈ vars G U q}}
    (h : nameOf G U q W s = some (.inr k)) : k.1.1 = W ∧ kTop G U q W s k.1.2 = true := by
  unfold nameOf nameOfP at h
  split_ifs at h with h1 h2 h3
  all_goals first | (simp at h; done) | (cases h; exact (Classical.choose_spec h3).2)

/-- A variable with the constant `c` is named `c`. -/
theorem nameOf_eq_inl (hz : zeroQ G U q = false) {W : V} {s : SInterv V} {c : ℕ}
    (h : cstW G q (kTop G U q) W s c = true) :
    nameOf G U q W s = some (.inl ⟨c, labs_of_cstW h⟩) := by
  have hex : ∃ c, cstW G q (kTop G U q) W s c = true := ⟨c, h⟩
  have hf : Classical.choose hex = c :=
    cstW_unique hz kTop_symm (kTop_trans hz) kTop_le (Classical.choose_spec hex) h
  unfold nameOf nameOfP
  rw [dif_pos hex, dif_pos (hf ▸ labs_of_cstW h)]
  simp only [hf]

/-- **A variable of the check has a name.** -/
theorem nameOf_ne_none {W : V} {s : SInterv V} (hk : (W, s) ∈ vars G U q) :
    nameOf G U q W s ≠ none := by
  unfold nameOf nameOfP
  split_ifs with h1 h2 h3
  · simp
  · exact absurd (labs_of_cstW (Classical.choose_spec h1)) h2
  · simp
  · exact absurd ⟨(W, s), hk, rfl, kTop_refl W s⟩ h3

/-- Equal names of two variables of `W` make them equal for the check. -/
theorem veqW_of_nameOf (hz : zeroQ G U q = false) {W : V} {s s' : SInterv V}
    (h : nameOf G U q W s = nameOf G U q W s') (hn : nameOf G U q W s ≠ none) :
    veqW G q (kTop G U q) W s s' = true := by
  obtain ⟨n, hn⟩ := Option.ne_none_iff_exists'.mp hn
  cases n with
  | inl c =>
    have h1 := nameOf_inl hn
    have h2 := nameOf_inl (h ▸ hn)
    obtain ⟨x, hx, -, hc, -⟩ := cstW_iff.mp h1
    exact veqW_iff.mpr (Or.inr ⟨x, hx, hc ▸ h1, hc ▸ h2⟩)
  | inr k =>
    obtain ⟨-, h1⟩ := nameOf_inr hn
    obtain ⟨-, h2⟩ := nameOf_inr (h ▸ hn)
    exact veqW_iff.mpr (Or.inl (kTop_trans hz _ _ _ _ h1 (by rw [kTop_symm]; exact h2)))

/-- **Equal parent names give a true slot test**: a failed slot test of Definition 6 has
different names. -/
theorem slotW_of_slotName (hz : zeroQ G U q = false) {P : V} {t t' : SInterv V}
    (h : slotName G U q t P = slotName G U q t' P) (hn : slotName G U q t P ≠ none) :
    slotW G q (kTop G U q) P t t' = true := by
  cases h1 : t P with
  | some c =>
    cases h2 : t' P with
    | some c' =>
      simp only [slotName, h1, h2] at h hn
      simp only [slotW, h1, h2, decide_eq_true_eq]
      split_ifs at h hn with hc hc'
      all_goals first | (simp at hn; done) | (simp at h; done) | simpa using h
    | none =>
      simp only [slotName, h1, h2] at h hn
      simp only [slotW, h1, h2]
      split_ifs at h hn with hc
      · exact nameOf_inl h.symm
      · simp at hn
  | none =>
    cases h2 : t' P with
    | some c' =>
      simp only [slotName, h1, h2] at h hn
      simp only [slotW, h1, h2]
      split_ifs at h with hc'
      · exact nameOf_inl h
      · exact absurd h hn
    | none =>
      simp only [slotName, h1, h2] at h hn
      simp only [slotW, h1, h2]
      exact veqW_of_nameOf hz h hn

/-- **A parent name equal to the name of a variable gives a true slot test.** -/
theorem slotVarW_of_slotName (hz : zeroQ G U q = false) {P : V} {t s : SInterv V}
    (h : slotName G U q t P = nameOf G U q P s) (hn : nameOf G U q P s ≠ none) :
    slotVarW G q (kTop G U q) P t s = true := by
  cases h1 : t P with
  | some c =>
    simp only [slotName, h1] at h
    simp only [slotVarW, h1]
    split_ifs at h with hc
    · exact nameOf_inl h.symm
    · exact absurd h.symm hn
  | none =>
    simp only [slotName, h1] at h
    simp only [slotVarW, h1]
    exact veqW_of_nameOf hz h (h ▸ hn)

/-- **Equal parent names give equal names.** -/
theorem nameOf_eq_of_slots (hz : zeroQ G U q = false) {W : V} {t t' : SInterv V}
    (h : ∀ P ∈ G.parents W, P ∉ U →
      slotName G U q t P = slotName G U q t' P ∧ slotName G U q t P ≠ none) :
    nameOf G U q W t = nameOf G U q W t' := by
  refine nameOf_congr hz ?_
  rw [← keyW_kTop]
  simp only [keyW, decide_eq_true_eq]
  exact fun P hP hPU => slotW_of_slotName hz (h P hP hPU).1 (h P hP hPU).2

/-- **An event is named by its value.** -/
theorem nameOf_qvars (hz : zeroQ G U q = false) {x : V × SInterv V × ℕ} (hx : x ∈ qvars G q) :
    nameOf G U q x.1 x.2.1 = some (.inl ⟨x.2.2, labs_of_qvars hx⟩) :=
  nameOf_eq_inl hz (cstW_iff.mpr ⟨x, hx, rfl, rfl, Or.inl rfl⟩)

/-- **The parents of a variable have names.** -/
theorem slotName_ne_none {W P : V} {t : SInterv V} (hk : (W, t) ∈ vars G U q)
    (hP : P ∈ G.parents W) (hPU : P ∉ U) : slotName G U q t P ≠ none := by
  cases h : t P with
  | some c =>
    simp only [slotName, h, dif_pos (labs_of_vars hk h)]
    simp
  | none =>
    simp only [slotName, h]
    exact nameOf_ne_none (vars_closed hk hP hPU h)

end Names

end PearlDoCalculus.Ctf
