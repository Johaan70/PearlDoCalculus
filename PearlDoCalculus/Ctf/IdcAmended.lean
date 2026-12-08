/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.Ctf.CondExact
public import PearlDoCalculus.Ctf.Exo

/-!
# The amended IDC\*, sound, and exact outside the residual (phase 4b, unit B4)

`docs/design-phase4b.md`, sections 3.5 and 5. The amended IDC\* (`idcStarA`) is the frozen
`idcStar` with S2 (`dropImplied`, `Ctf/CondExact`) added to line 4's loop, and with the
two answers of line 3 that the frozen version leaves to line 5:

```
idcStarA(γ, δ):
  1  if zeroQ(δ):        YES        -- vacuous: δ is impossible in every model
  2  γ′ := the events of γ that the rest does not imply (S2)
  3  if zeroQ(γ′ ∧ δ):   YES        -- the value is 0
     if γ′ = ∅:          YES        -- the value is 1
  4  if an event e of δ passes test4 on (γ′, δ): move it (step4) and go to 1
  5  return ctfCheck(γ′ ∧ δ) && ctfCheck(δ)
```

Every round with a move removes an event of δ, so `δ.length` rounds of fuel suffice, as
for `idcStar`; the fuel-free round goes straight to line 5. Neither theorem below uses the
fuel being enough.

* **Soundness** (`idcStarA_sound`): a YES means `P(γ | δ)` is identifiable for every set
  of values. Each step keeps the conditional (`RatioStep`), so identifiability goes back
  along it (`RatioStep.idcCond_back`).
* **Exactness outside the residual** (`idcStarA_exact`): a NO means `P(γ | δ)` is not
  identifiable for some sets of values, unless the pair that line 5 receives
  (`line5Pair`) is **residual**: the check fails on both its parts. Lemma T carries
  non-identifiability back along every step; at line 5, L1 decides when the check passes
  on δ′, and L2 when it passes on `γ′ ∧ δ′`.
* **Every latent DAG** (`idcStarA_sound_exo`, `idcStarA_exact_exo`): run on `exo G U`.

That every residual query is not identifiable is conjecture R (section 3.4). With it,
`idcStarA` would decide identifiability exactly.

A small tool for witnesses: two models that agree on P\* and give the conditional two
values need no positive observed law (`not_idcCond_of_models`, by lemma N).

**Main results.** `idcStarAN`, `idcStarA`, `line5Pair`, `Residual`, `idcStarA_sound`,
`idcStarA_exact`, `idcStarA_sound_exo`, `idcStarA_exact_exo`, `not_idcCond_of_models`.
-/

@[expose] public section

open PearlDoCalculus DAG DAG.CausalModel DoCalculus ADMG
open scoped ENNReal

namespace PearlDoCalculus.Ctf

variable {V : Type} [DecidableEq V] [Fintype V] {G : DAG V} {U : Finset V}

/-! ## The algorithm -/

section Defs

variable (G U)

/-- **Line 5, as in Lean**: the check passes for `γ ∧ δ` and for `δ`. -/
def line5A (γ δ : SQuery V) : Bool := ctfCheck G U (γ ++ δ) && ctfCheck G U δ

/-- **The amended IDC\***, with fuel: lines 1–3 with S2, then line 4 while an event
moves, then line 5. -/
def idcStarAN : ℕ → SQuery V → SQuery V → Bool
  | 0, γ, δ =>
    zeroQ G U δ || zeroQ G U (dropImplied G U γ δ ++ δ) || (dropImplied G U γ δ).isEmpty ||
      line5A G U (dropImplied G U γ δ) δ
  | n + 1, γ, δ =>
    zeroQ G U δ || zeroQ G U (dropImplied G U γ δ ++ δ) || (dropImplied G U γ δ).isEmpty ||
      match δ.find? (test4 G U (dropImplied G U γ δ) δ) with
      | some e => idcStarAN n (step4 G (dropImplied G U γ δ) δ e).1
          (step4 G (dropImplied G U γ δ) δ e).2
      | none => line5A G U (dropImplied G U γ δ) δ

/-- **The amended IDC\*.** -/
def idcStarA (γ δ : SQuery V) : Bool := idcStarAN G U δ.length γ δ

/-- The pair that line 5 receives, with fuel. -/
def line5PairN : ℕ → SQuery V → SQuery V → SQuery V × SQuery V
  | 0, γ, δ => (dropImplied G U γ δ, δ)
  | n + 1, γ, δ =>
    match δ.find? (test4 G U (dropImplied G U γ δ) δ) with
    | some e => line5PairN n (step4 G (dropImplied G U γ δ) δ e).1
        (step4 G (dropImplied G U γ δ) δ e).2
    | none => (dropImplied G U γ δ, δ)

/-- **The pair that line 5 receives.** -/
def line5Pair (γ δ : SQuery V) : SQuery V × SQuery V := line5PairN G U δ.length γ δ

/-- **The residual**: the check fails on both parts of the pair. Applied to `line5Pair`. -/
def Residual (γ δ : SQuery V) : Prop := ctfCheck G U δ = false ∧ ctfCheck G U (γ ++ δ) = false

instance (γ δ : SQuery V) : Decidable (Residual G U γ δ) :=
  inferInstanceAs (Decidable (_ ∧ _))

end Defs

/-! ## The answers of lines 1 and 3, and identifiability along a step -/

section Answers

variable {β : V → Type} [∀ v, Fintype (β v)] [∀ v, DecidableEq (β v)] {γ δ : SQuery V}

/-- **Identifiability goes back along a step that keeps the conditional.** -/
theorem RatioStep.idcCond_back {γ₁ δ₁ : SQuery V} (h : RatioStep G U γ δ γ₁ δ₁)
    (h₁ : CtfIdentifiableCond G U β γ₁ δ₁) : CtfIdentifiableCond G U β γ δ := by
  intro ι M₁ M₂ hA hpos d1 d2
  obtain ⟨n1, r1⟩ := h.ratio β ι M₁ d1
  obtain ⟨n2, r2⟩ := h.ratio β ι M₂ d2
  rw [r1, r2]
  exact h₁ (ι.restrict h.labels) M₁ M₂ hA hpos n1 n2

variable (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u)

include hroot in
/-- Line 1: if δ is `zeroQ`, it is impossible in every model. -/
theorem idcCond_of_zeroQ_delta (hq : (γ ++ δ).Observed U) (hz : zeroQ G U δ = true) :
    CtfIdentifiableCond G U β γ δ := by
  intro ι M₁ _ _ _ h1 _
  exact (h1 (prob_zero_of_zeroQ hroot (observed_right hq)
    (ι.restrict (labelsAt_mono fun a ha => List.mem_append_right _ ha)) hz M₁)).elim

include hroot in
/-- Line 3: if `γ ∧ δ` is `zeroQ`, the value is `0`. -/
theorem idcCond_of_zeroQ_joint (hq : (γ ++ δ).Observed U) (hz : zeroQ G U (γ ++ δ) = true) :
    CtfIdentifiableCond G U β γ δ := by
  intro ι M₁ M₂ _ _ _ _
  have z1 := prob_zero_of_zeroQ hroot hq ι hz M₁
  have z2 := prob_zero_of_zeroQ hroot hq ι hz M₂
  change prob M₁ ((γ ++ δ).inst ι) / _ = prob M₂ ((γ ++ δ).inst ι) / _
  rw [z1, z2, ENNReal.zero_div, ENNReal.zero_div]

/-- Line 3: if γ is empty, the value is `1`. -/
theorem idcCond_nil (δ : SQuery V) : CtfIdentifiableCond G U β [] δ := by
  intro ι M₁ M₂ _ _ h1 h2
  change prob M₁ (δ.instF ι.val) / _ = prob M₂ (δ.instF ι.val) / _
  rw [ENNReal.div_self h1 (prob_ne_top _ _), ENNReal.div_self h2 (prob_ne_top _ _)]

end Answers

/-- **Two models make a witness**: two models that agree on P\*, give δ a positive
probability and the conditional two values witness non-identifiability. No positive
observed law is needed: noise gives one, and keeps the two values apart (lemma N). -/
theorem not_idcCond_of_models {β : V → Type} [∀ v, Fintype (β v)] [∀ v, DecidableEq (β v)]
    {γ δ : SQuery V} (ι : Interp (γ ++ δ) β) {M₁ M₂ : SCM G β} (hA : AgreeStar U M₁ M₂)
    (h1 : prob M₁ (δ.instF ι.val) ≠ 0) (h2 : prob M₂ (δ.instF ι.val) ≠ 0)
    (hne : prob M₁ ((γ ++ δ).instF ι.val) / prob M₁ (δ.instF ι.val) ≠
      prob M₂ ((γ ++ δ).instF ι.val) / prob M₂ (δ.instF ι.val)) :
    ¬ CtfIdentifiableCond G U β γ δ := by
  intro h
  obtain ⟨n, n1, n2, n3⟩ := (eventually_div_ne (U := U) h1 h2 hne).exists
  exact n3 (h ι _ _ (agree_noisy hA) (marginal_noisy_ne_zero (epsN_ne_zero n) _) n1 n2)

/-! ## Soundness -/

section Sound

variable (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u)

include hroot in
/-- Lines 1–3 and a last answer `b`, sound when `b` is sound for `(γ′, δ)`. -/
theorem sound_prefix {γ δ : SQuery V} (hq : (γ ++ δ).Observed U) {b : Bool}
    (h : (zeroQ G U δ || zeroQ G U (dropImplied G U γ δ ++ δ) ||
      (dropImplied G U γ δ).isEmpty || b) = true)
    (hb : b = true → ∀ (β : V → Type) [∀ v, Fintype (β v)] [∀ v, DecidableEq (β v)],
      CtfIdentifiableCond G U β (dropImplied G U γ δ) δ)
    (β : V → Type) [∀ v, Fintype (β v)] [∀ v, DecidableEq (β v)] :
    CtfIdentifiableCond G U β γ δ := by
  have hs := ratioStep_dropImplied hroot hq
  simp only [Bool.or_eq_true] at h
  rcases h with ((h | h) | h) | h
  · exact idcCond_of_zeroQ_delta hroot hq h
  · exact hs.idcCond_back (idcCond_of_zeroQ_joint hroot hs.observed h)
  · rw [List.isEmpty_iff] at h
    exact hs.idcCond_back (h ▸ idcCond_nil δ)
  · exact hs.idcCond_back (hb h β)

include hroot in
theorem idcStarAN_sound : ∀ (n : ℕ) {γ δ : SQuery V}, (γ ++ δ).Observed U →
    idcStarAN G U n γ δ = true → ∀ (β : V → Type) [∀ v, Fintype (β v)]
      [∀ v, DecidableEq (β v)], CtfIdentifiableCond G U β γ δ
  | 0, γ, δ, hq, h => by
    refine sound_prefix hroot hq h fun hb β _ _ => ?_
    simp only [line5A, Bool.and_eq_true] at hb
    exact cond_of_check hroot (ratioStep_dropImplied hroot hq).observed hb.1 hb.2
  | n + 1, γ, δ, hq, h => by
    have hq' := (ratioStep_dropImplied hroot hq).observed
    unfold idcStarAN at h
    split at h
    · rename_i e hf
      refine sound_prefix hroot hq h fun hb β _ _ => ?_
      have h4 := ratioStep_step4 hroot hq' (List.mem_of_find?_eq_some hf) (List.find?_some hf)
      exact h4.idcCond_back (idcStarAN_sound n h4.observed hb β)
    · refine sound_prefix hroot hq h fun hb β _ _ => ?_
      simp only [line5A, Bool.and_eq_true] at hb
      exact cond_of_check hroot hq' hb.1 hb.2

include hroot in
/-- **Soundness of the amended IDC\***: if it succeeds, `P(γ | δ)` is identifiable from
P\*, for every set of values. -/
theorem idcStarA_sound {γ δ : SQuery V} (hq : (γ ++ δ).Observed U)
    (h : idcStarA G U γ δ = true) (β : V → Type) [∀ v, Fintype (β v)]
    [∀ v, DecidableEq (β v)] : CtfIdentifiableCond G U β γ δ :=
  idcStarAN_sound hroot _ hq h β

end Sound

/-! ## Exactness outside the residual -/

section Exact

variable (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u)

/-- Identifiability for every set of values. -/
abbrev IdcAll (G : DAG V) (U : Finset V) (γ δ : SQuery V) : Prop :=
  ∀ (β : V → Type) [∀ v, Fintype (β v)] [∀ v, DecidableEq (β v)], CtfIdentifiableCond G U β γ δ

include hroot in
/-- **Line 5 is exact outside the residual** (L1 and L2). -/
theorem not_idcAll_line5 {γ δ : SQuery V} (hq : (γ ++ δ).Observed U)
    (hz : zeroQ G U (γ ++ δ) = false) (h : line5A G U γ δ = false) (hr : ¬ Residual G U γ δ) :
    ¬ IdcAll G U γ δ := by
  cases hd : ctfCheck G U δ
  · have hj : ctfCheck G U (γ ++ δ) = true := by
      cases hj : ctfCheck G U (γ ++ δ)
      · exact absurd ⟨hd, hj⟩ hr
      · rfl
    obtain ⟨β, i1, i2, hn⟩ := not_idcCond_of_check_joint hroot hq hj hz hd
    exact fun H => hn (@H β i1 i2)
  · have hj : ctfCheck G U (γ ++ δ) = false := by simpa [line5A, hd] using h
    intro H
    have := (idcCond_iff_of_check_delta hroot hq hd).mp H
    rw [hj] at this
    exact Bool.false_ne_true this

/-- What a NO of lines 1–3 leaves. -/
theorem false_prefix {γ δ : SQuery V} {b : Bool}
    (h : (zeroQ G U δ || zeroQ G U (dropImplied G U γ δ ++ δ) ||
      (dropImplied G U γ δ).isEmpty || b) = false) :
    zeroQ G U δ = false ∧ zeroQ G U (dropImplied G U γ δ ++ δ) = false ∧ b = false := by
  simp only [Bool.or_eq_false_iff] at h
  exact ⟨h.1.1.1, h.1.1.2, h.2⟩

include hroot in
theorem idcStarAN_exact : ∀ (n : ℕ) {γ δ : SQuery V}, (γ ++ δ).Observed U →
    idcStarAN G U n γ δ = false →
    ¬ Residual G U (line5PairN G U n γ δ).1 (line5PairN G U n γ δ).2 → ¬ IdcAll G U γ δ
  | 0, γ, δ, hq, h, hr => by
    obtain ⟨hzδ, hz, hb⟩ := false_prefix h
    have hs := ratioStep_dropImplied hroot hq
    exact fun H => (not_idcAll_line5 hroot hs.observed hz hb hr)
      ((idcCond_iff_of_step hroot hs hq hzδ).mp H)
  | n + 1, γ, δ, hq, h, hr => by
    have hs := ratioStep_dropImplied hroot hq
    unfold idcStarAN at h
    unfold line5PairN at hr
    split at h
    · rename_i e hf
      rw [hf] at hr
      obtain ⟨hzδ, -, hb⟩ := false_prefix h
      have h4 := ratioStep_step4 hroot hs.observed (List.mem_of_find?_eq_some hf)
        (List.find?_some hf)
      exact fun H => (idcStarAN_exact n h4.observed hb hr)
        ((idcCond_iff_of_step hroot (hs.trans h4) hq hzδ).mp H)
    · rename_i hf
      rw [hf] at hr
      obtain ⟨hzδ, hz, hb⟩ := false_prefix h
      exact fun H => (not_idcAll_line5 hroot hs.observed hz hb hr)
        ((idcCond_iff_of_step hroot hs hq hzδ).mp H)

include hroot in
/-- **The amended IDC\* is exact outside the residual**: if it fails and the pair that
line 5 receives is not residual, `P(γ | δ)` is not identifiable for some sets of values. -/
theorem idcStarA_exact {γ δ : SQuery V} (hq : (γ ++ δ).Observed U)
    (h : idcStarA G U γ δ = false)
    (hr : ¬ Residual G U (line5Pair G U γ δ).1 (line5Pair G U γ δ).2) :
    ∃ (β : V → Type) (_ : ∀ v, Fintype (β v)) (_ : ∀ v, DecidableEq (β v)),
      ¬ CtfIdentifiableCond G U β γ δ := by
  by_contra hne
  refine idcStarAN_exact hroot _ hq h hr fun β i1 i2 => ?_
  by_contra hn
  exact hne ⟨β, i1, i2, hn⟩

end Exact

/-! ## Every latent DAG -/

section Exo

variable {γ δ : SQuery V}

/-- **Soundness on every latent DAG**: the amended IDC\*, run on `exo G U`. -/
theorem idcStarA_sound_exo (hq : (γ ++ δ).Observed U) (h : idcStarA (exo G U) U γ δ = true)
    (β : V → Type) [∀ v, Fintype (β v)] [∀ v, DecidableEq (β v)] :
    CtfIdentifiableCond G U β γ δ :=
  ctfIdentifiableCond_of_sim simA8 hq (idcStarA_sound (exo_root G U) hq h _)

/-- **Exactness outside the residual on every latent DAG.** -/
theorem idcStarA_exact_exo (hq : (γ ++ δ).Observed U) (h : idcStarA (exo G U) U γ δ = false)
    (hr : ¬ Residual (exo G U) U (line5Pair (exo G U) U γ δ).1 (line5Pair (exo G U) U γ δ).2) :
    ∃ (β : V → Type) (_ : ∀ v, Fintype (β v)) (_ : ∀ v, DecidableEq (β v)),
      ¬ CtfIdentifiableCond G U β γ δ := by
  obtain ⟨β, i1, i2, hn⟩ := idcStarA_exact (exo_root G U) hq h hr
  exact ⟨embedTypes G U β, inferInstance, inferInstance,
    fun h' => hn (ctfIdentifiableCond_of_sim simA4 hq h')⟩

end Exo

end PearlDoCalculus.Ctf
