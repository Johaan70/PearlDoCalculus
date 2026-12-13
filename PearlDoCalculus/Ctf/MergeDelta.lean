/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.Ctf.Merge

/-!
# The merges in δ, and a part of δ that drops out (phase 4b, unit B15)

`docs/design-phase4b.md`, unit B15: the mechanism behind the query of B10's second run that
B11's tests do not explain (`Examples/DeltaSplit`). B13 (`Ctf/Merge`) rewrites the events of
γ with make-cg's merges. Here the merges rewrite the events of **δ**, and the rewritten δ
splits into a part `δa` that stays and a part `δb` that reads no response function that γ or
`δa` reads. Then `P(γ | δ) = P(γ | δa)`: the factor `P(δb)`, which need not be identifiable,
cancels between the numerator and the denominator.

* **(e) The rewrite of δ** (`Rewrite.holds_iff_of_kept`): a rewrite of δ whose evidence is
  made of events that δ and its rewrite both contain gives the same event.
* **(f) The split** (`cond_eq_of_split`): if δ is the event `δa ∧ δb` and `γ ∧ δa` and `δb`
  read disjoint response functions, then `P(γ | δ) = P(γ | δa)` wherever δ is possible.
* **(g) Identifiability** (`idcCond_of_split`, `idcAll_of_split`, `idcAll_of_split_check`):
  if `P(γ | δa)` is identifiable, so is `P(γ | δ)`; for instance when the check says YES on
  `γ ∧ δa` and on `δa` (line 5 of IDC\*, `cond_of_check`).

**Main results.** `Rewrite.holds_iff_of_kept`, `holds_instF_perm`, `SQuery.reads_append`,
`cond_eq_of_split`, `idcCond_of_split`, `idcAll_of_split`, `idcAll_of_split_check`.
-/

@[expose] public section

open PearlDoCalculus DAG DAG.CausalModel DoCalculus
open scoped ENNReal

namespace PearlDoCalculus.Ctf

variable {V : Type} [DecidableEq V] [Fintype V] {G : DAG V} {α : V → Type}

/-! ## (e) The rewrite of δ -/

/-- **A rewrite of δ keeps the event δ**, when its evidence is made of events that δ and its
rewrite both contain. -/
theorem Rewrite.holds_iff_of_kept {E δ δ' : SQuery V} (hR : Rewrite G E δ δ')
    (hE : ∀ e ∈ E, e ∈ δ ∧ e ∈ δ') (f : ∀ v, ℕ → α v) (r : Profile G α) :
    Holds r (δ.instF f) ↔ Holds r (δ'.instF f) := by
  have key : ∀ q : SQuery V, (∀ e ∈ E, e ∈ q) → Holds r (q.instF f) → Holds r (E.instF f) := by
    intro q hq h
    rw [holds_instF_iff] at h ⊢
    exact fun e he => h e (hq e he)
  constructor
  · intro h
    exact (hR.holds_iff (key δ (fun e he => (hE e he).1) h)).mp h
  · intro h
    exact (hR.holds_iff (key δ' (fun e he => (hE e he).2) h)).mpr h

/-- The event of a query does not depend on the order of its events. -/
theorem holds_instF_perm {q q' : SQuery V} (h : q.Perm q') (f : ∀ v, ℕ → α v)
    (r : Profile G α) : Holds r (q.instF f) ↔ Holds r (q'.instF f) := by
  rw [holds_instF_iff, holds_instF_iff]
  exact ⟨fun H a ha => H a (h.mem_iff.mpr ha), fun H a ha => H a (h.mem_iff.mp ha)⟩

/-! ## (f) The split -/

variable (G) in
/-- The response functions of `q ++ q'` are those of `q` and those of `q'`. -/
theorem SQuery.reads_append (q q' : SQuery V) :
    SQuery.reads G (q ++ q') = q.reads G ∪ q'.reads G := by
  induction q with
  | nil => simp [SQuery.reads]
  | cons a q ih =>
    change readsAt G a.sub a.v ∪ SQuery.reads G (q ++ q') =
      (readsAt G a.sub a.v ∪ SQuery.reads G q) ∪ SQuery.reads G q'
    rw [ih, Finset.union_assoc]

variable [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)]

/-- **`P(γ | δ) = P(γ | δa)`** in every model where δ is possible, when δ is the event
`δa ∧ δb` and `γ ∧ δa` and `δb` read disjoint response functions. -/
theorem cond_eq_of_split {γ δ δa δb : SQuery V}
    (hS : ∀ (f : ∀ v, ℕ → α v) (r : Profile G α),
      Holds r (δ.instF f) ↔ Holds r ((δa ++ δb).instF f))
    (hD : Disjoint (SQuery.reads G (γ ++ δa)) (δb.reads G)) (M : SCM G α) (f : ∀ v, ℕ → α v)
    (h : prob M (δ.instF f) ≠ 0) :
    prob M ((γ ++ δ).instF f) / prob M (δ.instF f) =
      prob M ((γ ++ δa).instF f) / prob M (δa.instF f) := by
  have hDa : Disjoint (δa.reads G) (δb.reads G) :=
    hD.mono_left (by rw [SQuery.reads_append]; exact Finset.subset_union_right)
  have e1 : prob M ((γ ++ δ).instF f) = prob M ((γ ++ δa).instF f) * prob M (δb.instF f) := by
    rw [← prob_append_of_disjoint M _ _ f hD, prob_eq_pr, prob_eq_pr]
    refine pr_congr M fun r => ?_
    simp only [instF_append, holds_append_iff, hS f r, and_assoc]
  have e2 : prob M (δ.instF f) = prob M (δa.instF f) * prob M (δb.instF f) := by
    rw [← prob_append_of_disjoint M _ _ f hDa, prob_eq_pr, prob_eq_pr]
    exact pr_congr M (hS f)
  rw [e2] at h
  rw [e1, e2, ENNReal.mul_div_mul_right _ _ (right_ne_zero_of_mul h) (prob_ne_top _ _)]

/-! ## (g) Identifiability -/

variable {U : Finset V}

omit [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)] in
/-- **The split keeps conditional identifiability**: if `P(γ | δa)` is identifiable, so is
`P(γ | δ)`. -/
theorem idcCond_of_split {γ δ δa δb : SQuery V}
    {β : V → Type} [∀ v, Fintype (β v)] [∀ v, DecidableEq (β v)]
    (hS : ∀ (f : ∀ v, ℕ → β v) (r : Profile G β),
      Holds r (δ.instF f) ↔ Holds r ((δa ++ δb).instF f))
    (hD : Disjoint (SQuery.reads G (γ ++ δa)) (δb.reads G))
    (hL : ∀ v, (γ ++ δa).labelsAt v ⊆ (γ ++ δ).labelsAt v)
    (h : CtfIdentifiableCond G U β γ δa) : CtfIdentifiableCond G U β γ δ := by
  intro ι M₁ M₂ hA hpos h1 h2
  have ne : ∀ M : SCM G β, prob M (δ.instF ι.val) ≠ 0 → prob M (δa.instF ι.val) ≠ 0 := by
    intro M hM h0
    refine hM (le_antisymm (le_trans ?_ h0.le) zero_le)
    rw [prob_eq_pr, prob_eq_pr, pr_congr M (hS ι.val), instF_append]
    exact pr_mono M fun r h e he => h e (List.mem_append_left _ he)
  rw [cond_eq_of_split hS hD M₁ _ h1, cond_eq_of_split hS hD M₂ _ h2]
  exact h (ι.restrict hL) M₁ M₂ hA hpos (ne M₁ h1) (ne M₂ h2)

/-- **(g), for every set of values.** -/
theorem idcAll_of_split {γ δ δa δb : SQuery V}
    (hS : ∀ (β : V → Type) (f : ∀ v, ℕ → β v) (r : Profile G β),
      Holds r (δ.instF f) ↔ Holds r ((δa ++ δb).instF f))
    (hD : Disjoint (SQuery.reads G (γ ++ δa)) (δb.reads G))
    (hL : ∀ v, (γ ++ δa).labelsAt v ⊆ (γ ++ δ).labelsAt v) (h : IdcAll G U γ δa) :
    IdcAll G U γ δ :=
  fun β _ _ => idcCond_of_split (hS β) hD hL (h β)

/-- **(g), with line 5**: if the check says YES on `γ ∧ δa` and on `δa`, then `P(γ | δ)` is
identifiable, for every set of values. -/
theorem idcAll_of_split_check (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u) {γ δ δa δb : SQuery V}
    (hS : ∀ (β : V → Type) (f : ∀ v, ℕ → β v) (r : Profile G β),
      Holds r (δ.instF f) ↔ Holds r ((δa ++ δb).instF f))
    (hD : Disjoint (SQuery.reads G (γ ++ δa)) (δb.reads G))
    (hL : ∀ v, (γ ++ δa).labelsAt v ⊆ (γ ++ δ).labelsAt v) (hq : (γ ++ δa).Observed U)
    (h1 : ctfCheck G U (γ ++ δa) = true) (h2 : ctfCheck G U δa = true) : IdcAll G U γ δ :=
  idcAll_of_split hS hD hL fun _ _ _ => cond_of_check hroot hq h1 h2

end PearlDoCalculus.Ctf
