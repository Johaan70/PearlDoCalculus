/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.Ctf.NoiseTransfer
public import PearlDoCalculus.Ctf.Complete

/-!
# Steps that keep the conditional, and line 5 made exact (phase 4b, unit B3)

The lemmas of `docs/design-phase4b.md`, section 3.3, for conditional queries `P(γ | δ)`
read as in `CtfIdentifiableCond` (reading (V)), for every set of values.

**The named unit** (`nUnit`, `holds_nUnit`). A query that is not `zeroQ` holds on one unit:
values are the names of the check (`Ctf/Names`), every observed vertex answers the name
of the variable that the names of its parents determine (`ChainOf`'s table), and every
variable of the check then takes its name. This is M8's named unit without the chain.

**Larger value sets that keep a witness** (`EnlT`, `enlI`, `enlE`). A witness lives on
the value sets `β`, with an interpretation `f` of the labels of a query `Q₁`. The value
sets `β ⊕ Fresh` carry an interpretation of the larger query `q` that agrees with `f` on
`Q₁`'s labels and gives the other labels fresh values, and the named unit of a part `S`
of `q` embeds into them so that `S` holds (`holds_enl`). The witness's models, lifted
along `inl`, keep their probabilities (`prob_enl`); noise (`Ctf/NoiseTransfer`) then makes
`S` possible in both.

**Lemma T** (`RatioStep`, `idcCond_iff_of_step`). A step from `(γ, δ)` to `(γ₁, δ₁)` that,
in every model where δ is possible, keeps δ₁ possible and the conditional the same, keeps
identifiability for every set of values in both directions, when δ is not `zeroQ`. Line
4's step is one (`ratioStep_step4`, from `ratio_step`), and so is S2, dropping the events
of γ that the rest of the query implies (`dropImplied`, `ratioStep_dropImplied`).

**Lemmas L1 and L2.** If the check passes on δ, `P(γ | δ)` is identifiable exactly when
the check passes on `γ ∧ δ` (`idcCond_iff_of_check_delta`). If it passes on `γ ∧ δ`, the
query is not `zeroQ` and it fails on δ, `P(γ | δ)` is not identifiable
(`not_idcCond_of_check_joint`).

**Transfer** along a pointwise simulation (`ctfIdentifiableCond_of_sim`), for the forms on
every latent DAG.

**Main results.** `nUnit`, `holds_nUnit`, `instF_congr`, `holds_enl`, `prob_enl`,
`RatioStep`, `idcCond_iff_of_step`, `ratioStep_step4`, `impliedB`, `dropImplied`,
`ratioStep_dropImplied`, `idcCond_iff_of_check_delta`, `not_idcCond_of_check_joint`,
`ctfIdentifiableCond_of_sim`.
-/

@[expose] public section

open PearlDoCalculus DAG DAG.CausalModel DoCalculus Filter Topology
open scoped ENNReal

namespace PearlDoCalculus.Ctf

variable {V : Type} [DecidableEq V] [Fintype V] {G : DAG V} {U : Finset V}

/-! ## Interpretations matter only on the labels -/

section Labels

variable {α : V → Type}

omit [DecidableEq V] [Fintype V] in
/-- **A query, interpreted, depends only on the values of its labels.** -/
theorem instF_congr {q : SQuery V} {f f' : ∀ v, ℕ → α v}
    (h : ∀ v, ∀ n ∈ q.labelsAt v, f v n = f' v n) : q.instF f = q.instF f' := by
  unfold SQuery.instF
  refine List.map_congr_left fun a ha => ?_
  have hv : f a.v a.val = f' a.v a.val := h _ _ ⟨a, ha, Or.inl ⟨rfl, rfl⟩⟩
  have hs : instSub f a.sub = instSub f' a.sub := by
    funext u
    unfold instSub
    cases hu : a.sub u with
    | none => rfl
    | some n => simp [h u n ⟨a, ha, Or.inr hu⟩]
  simp only [SAtom.inst, hv, hs]

omit [DecidableEq V] [Fintype V] in
theorem instF_append (γ δ : SQuery V) (f : ∀ v, ℕ → α v) :
    (γ ++ δ).instF f = γ.instF f ++ δ.instF f :=
  List.map_append

theorem prob_instF_append_le [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)] (M : SCM G α)
    (γ δ : SQuery V) (f : ∀ v, ℕ → α v) : prob M ((γ ++ δ).instF f) ≤ prob M (δ.instF f) := by
  rw [prob_eq_pr, prob_eq_pr, instF_append]
  exact pr_mono M fun r h e he => h e (List.mem_append_right _ he)

omit [DecidableEq V] [Fintype V] in
theorem observed_right {γ δ : SQuery V} (hq : (γ ++ δ).Observed U) : δ.Observed U :=
  fun a ha => hq a (List.mem_append_right _ ha)

end Labels

/-! ## The named unit -/

section Named

variable {q : SQuery V}

variable (G U q) in
/-- **The labels as names**, an interpretation into the names of the check. -/
noncomputable def nIota : Interp q (fun _ : V => Option (Name G U q)) where
  val _ n := nameVal G U q n
  inj v a ha b hb h := by
    simp only [nameVal_of_mem (labs_of_labelsAt ha), nameVal_of_mem (labs_of_labelsAt hb),
      Option.some.injEq, Sum.inl.injEq, Subtype.mk.injEq] at h
    exact h

variable (G U q) in
/-- **The named unit**: every observed vertex answers the name of the variable that the
names of its observed parents determine; latents are `none`. -/
noncomputable def nUnit : Profile G (fun _ : V => Option (Name G U q)) := fun W pa =>
  if W ∈ U then none else
    tab G U q W (fun P => if h : P ∈ G.parents W ∧ P ∉ U then pa ⟨P, h.1⟩ else none)

/-- **Every variable of the check takes its name** in the named unit. -/
theorem nUnit_named (hq : q.Observed U) (hz : zeroQ G U q = false) {W : V} {t : SInterv V}
    (hk : (W, t) ∈ vars G U q) :
    eval (nUnit G U q) (instSub (nIota G U q).val t) W = nameOf G U q W t := by
  suffices h : ∀ n, ∀ W t, G.rank W = n → (W, t) ∈ vars G U q →
      eval (nUnit G U q) (instSub (nIota G U q).val t) W = nameOf G U q W t from
    h _ W t rfl hk
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro W t hn hk
    obtain ⟨hWU, -, htW⟩ := vars_props hq hk
    rw [eval_of_none _ (by simp [instSub, htW])]
    show (if W ∈ U then none else tab G U q W (fun P => if h : P ∈ G.parents W ∧ P ∉ U then
      eval (nUnit G U q) (instSub (nIota G U q).val t) P else none)) = _
    rw [if_neg hWU]
    have ha : (fun P => if h : P ∈ G.parents W ∧ P ∉ U then
        eval (nUnit G U q) (instSub (nIota G U q).val t) P else none) = sN G U q t W := by
      funext P
      unfold sN
      by_cases hP : P ∈ G.parents W ∧ P ∉ U
      · rw [dif_pos hP, if_pos hP]
        cases htP : t P with
        | none =>
          rw [← eval_instSub_minimize, ih _ (hn ▸ G.rank_strict_mono _ _ (mem_parents.mp hP.1))
            P _ rfl (vars_closed hk hP.1 hP.2 htP), slotName_none htP]
        | some c =>
          rw [eval_instSub_some (nIota G U q) _ htP, slotName_some htP]
          rfl
      · rw [dif_neg hP, if_neg hP]
    rw [ha, tab_eq hz hk]

/-- **A query that is not `zeroQ` holds on the named unit.** -/
theorem holds_nUnit (hq : q.Observed U) (hz : zeroQ G U q = false) :
    Holds (nUnit G U q) (q.inst (nIota G U q)) := by
  refine (holds_inst_iff q (nIota G U q) _).mpr fun a ha => ?_
  cases h : a.sub a.v with
  | none =>
    have hx : (a.v, minimize G a.sub a.v, a.val) ∈ qvars G q := mem_qvars.mpr ⟨a, ha, h, rfl⟩
    rw [← eval_instSub_minimize, nUnit_named hq hz (qvars_mem_vars hq hx), nameOf_qvars hz hx]
    exact (nameVal_of_mem (val_mem_labs ha)).symm
  | some n =>
    rw [eval_instSub_some (nIota G U q) _ h]
    have : n = a.val := by
      by_contra hne
      have h1 : zeroQ G U q = true := by
        simp only [zeroQ, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
          decide_eq_true_eq]
        exact Or.inl ⟨a, ha, by simp [h], by simp [h, hne]⟩
      rw [hz] at h1
      exact Bool.false_ne_true h1
    rw [this]

end Named

/-! ## Larger value sets that keep a witness -/

section Enlarge

variable (G U) in
/-- Fresh values: the names of the check of `S`, and the labels of `q`. -/
abbrev Fresh (S q : SQuery V) : Type := Option (Name G U S) ⊕ {n // n ∈ labs q}

variable (G U) in
/-- **The enlarged value sets.** -/
abbrev EnlT (β : V → Type) (S q : SQuery V) : V → Type := fun v => β v ⊕ Fresh G U S q

open Classical in
variable (G U) in
/-- The fresh value of a label: its name if `S` uses it, otherwise itself. -/
noncomputable def freshVal (S q : SQuery V) (n : ℕ) : Fresh G U S q :=
  if n ∈ labs S then .inl (nameVal G U S n) else
    if h : n ∈ labs q then .inr ⟨n, h⟩ else .inl none

theorem freshVal_inj {S q : SQuery V} {a b : ℕ} (ha : a ∈ labs q) (hb : b ∈ labs q)
    (h : freshVal G U S q a = freshVal G U S q b) : a = b := by
  unfold freshVal at h
  by_cases haS : a ∈ labs S <;> by_cases hbS : b ∈ labs S
  · rw [if_pos haS, if_pos hbS, nameVal_of_mem haS, nameVal_of_mem hbS] at h
    simpa using h
  · rw [if_pos haS, if_neg hbS, dif_pos hb] at h
    exact absurd h (by simp)
  · rw [if_neg haS, if_pos hbS, dif_pos ha] at h
    exact absurd h (by simp)
  · rw [if_neg haS, if_neg hbS, dif_pos ha, dif_pos hb] at h
    simpa using h

variable {β : V → Type}

open Classical in
variable (G U) in
/-- **The enlarged interpretation**: `f` on the labels of `Q₁`, fresh values elsewhere. -/
noncomputable def enlI (Q₁ S q : SQuery V) (f : ∀ v, ℕ → β v) (v : V) (n : ℕ) :
    EnlT G U β S q v :=
  if n ∈ Q₁.labelsAt v then .inl (f v n) else .inr (freshVal G U S q n)

theorem enlI_inj {Q₁ S q : SQuery V} {f : ∀ v, ℕ → β v}
    (hf : ∀ v, Set.InjOn (f v) (Q₁.labelsAt v)) (v : V) :
    Set.InjOn (enlI G U Q₁ S q f v) (q.labelsAt v) := by
  intro a ha b hb h
  unfold enlI at h
  by_cases h1 : a ∈ Q₁.labelsAt v <;> by_cases h2 : b ∈ Q₁.labelsAt v
  · rw [if_pos h1, if_pos h2] at h
    exact hf v h1 h2 (Sum.inl.inj h)
  · rw [if_pos h1, if_neg h2] at h
    exact absurd h (by simp)
  · rw [if_neg h1, if_pos h2] at h
    exact absurd h (by simp)
  · rw [if_neg h1, if_neg h2] at h
    exact freshVal_inj (labs_of_labelsAt ha) (labs_of_labelsAt hb) (Sum.inr.inj h)

/-- The enlarged interpretation, as an interpretation of `q`. -/
noncomputable def enlInterp {Q₁ : SQuery V} (S q : SQuery V) (ι₁ : Interp Q₁ β) :
    Interp q (EnlT G U β S q) :=
  ⟨enlI G U Q₁ S q ι₁.val, enlI_inj ι₁.inj⟩

open Classical in
variable (G U) in
/-- The names of `S`, embedded: a label of `Q₁` goes to `f`'s value, every other name to
itself. -/
noncomputable def enlEf (Q₁ S q : SQuery V) (f : ∀ v, ℕ → β v) (v : V)
    (w : Option (Name G U S)) : EnlT G U β S q v :=
  if h : ∃ c : {n // n ∈ labs S}, w = some (.inl c) ∧ c.1 ∈ Q₁.labelsAt v then
    .inl (f v h.choose.1) else .inr (.inl w)

theorem enlEf_inj {Q₁ S q : SQuery V} {f : ∀ v, ℕ → β v}
    (hf : ∀ v, Set.InjOn (f v) (Q₁.labelsAt v)) (v : V) :
    Function.Injective (enlEf G U Q₁ S q f v) := by
  intro w w' h
  unfold enlEf at h
  by_cases hw : ∃ c : {n // n ∈ labs S}, w = some (.inl c) ∧ c.1 ∈ Q₁.labelsAt v <;>
    by_cases hw' : ∃ c : {n // n ∈ labs S}, w' = some (.inl c) ∧ c.1 ∈ Q₁.labelsAt v
  · rw [dif_pos hw, dif_pos hw'] at h
    have e := hf v hw.choose_spec.2 hw'.choose_spec.2 (Sum.inl.inj h)
    rw [hw.choose_spec.1, hw'.choose_spec.1, Subtype.ext e]
  · rw [dif_pos hw, dif_neg hw'] at h
    exact absurd h (by simp)
  · rw [dif_neg hw, dif_pos hw'] at h
    exact absurd h (by simp)
  · rw [dif_neg hw, dif_neg hw'] at h
    simpa using h

theorem enlEf_nameVal {Q₁ S q : SQuery V} {f : ∀ v, ℕ → β v} {v : V} {n : ℕ}
    (hn : n ∈ labs S) :
    enlEf G U Q₁ S q f v (nameVal G U S n) = enlI G U Q₁ S q f v n := by
  rw [nameVal_of_mem hn]
  unfold enlEf enlI
  by_cases hQ : n ∈ Q₁.labelsAt v
  · have hex : ∃ c : {n // n ∈ labs S}, (some (.inl ⟨n, hn⟩) : Option (Name G U S)) =
        some (Sum.inl c) ∧ c.1 ∈ Q₁.labelsAt v := ⟨⟨n, hn⟩, rfl, hQ⟩
    rw [dif_pos hex, if_pos hQ]
    have e := congrArg Subtype.val (Sum.inl.inj (Option.some.inj hex.choose_spec.1))
    rw [← e]
  · have hex : ¬ ∃ c : {n // n ∈ labs S}, (some (.inl ⟨n, hn⟩) : Option (Name G U S)) =
        some (Sum.inl c) ∧ c.1 ∈ Q₁.labelsAt v := by
      rintro ⟨c, hc, hcQ⟩
      simp only [Option.some.injEq, Sum.inl.injEq] at hc
      subst hc
      exact hQ hcQ
    rw [dif_neg hex, if_neg hQ]
    unfold freshVal
    rw [if_pos hn, nameVal_of_mem hn]

/-- The embedding of the names of `S`. -/
noncomputable def enlE {Q₁ : SQuery V} (S q : SQuery V) (ι₁ : Interp Q₁ β) (v : V) :
    Option (Name G U S) ↪ EnlT G U β S q v :=
  ⟨enlEf G U Q₁ S q ι₁.val v, enlEf_inj ι₁.inj v⟩

variable [∀ v, Fintype (β v)] [∀ v, DecidableEq (β v)]

omit [∀ v, Fintype (β v)] [∀ v, DecidableEq (β v)] in
/-- **The part `S` holds in the enlarged named unit**, under the enlarged interpretation. -/
theorem holds_enl {Q₁ S q : SQuery V} (ι₁ : Interp Q₁ β) (hS : S.Observed U)
    (hz : zeroQ G U S = false) :
    Holds (liftP (enlE (G := G) (U := U) S q ι₁) (nUnit G U S))
      (S.instF (enlInterp (G := G) (U := U) S q ι₁).val) := by
  have hc : S.instF (enlInterp (G := G) (U := U) S q ι₁).val =
      S.instF (fun v n => enlE (G := G) (U := U) S q ι₁ v ((nIota G U S).val v n)) := by
    refine instF_congr fun v n hn => ?_
    exact (enlEf_nameVal (labs_of_labelsAt hn)).symm
  rw [hc, instF_map, holds_lift_map]
  exact holds_nUnit hS hz

/-- The embedding of the witness's values. -/
def inlE (S q : SQuery V) (v : V) : β v ↪ EnlT G U β S q v := Function.Embedding.inl

/-- **The witness's probabilities**, in its models lifted along `inl`, under the enlarged
interpretation, for every query whose labels are among `Q₁`'s. -/
theorem prob_enl [∀ v, Nonempty (β v)] {Q₁ S q Q : SQuery V} (ι₁ : Interp Q₁ β)
    (hQ : ∀ v, Q.labelsAt v ⊆ Q₁.labelsAt v) (M : SCM G β) :
    prob (liftE (inlE (G := G) (U := U) S q) M)
      (Q.instF (enlInterp (G := G) (U := U) S q ι₁).val) = prob M (Q.instF ι₁.val) := by
  have hc : Q.instF (enlInterp (G := G) (U := U) S q ι₁).val =
      Q.instF (fun v n => inlE (G := G) (U := U) S q v (ι₁.val v n)) := by
    refine instF_congr fun v n hn => ?_
    show enlI G U Q₁ S q ι₁.val v n = _
    unfold enlI
    rw [if_pos (hQ v hn)]
    rfl
  rw [hc]
  exact prob_lift_instF _ M Q ι₁.val

end Enlarge

/-! ## Lemma T: steps that keep the conditional -/

/-- **A step that keeps the conditional**: from `(γ, δ)` to `(γ₁, δ₁)`, with no new labels,
observed, and, in every model and under every interpretation where δ is possible, δ₁ is
possible and the conditional is the same. -/
structure RatioStep (G : DAG V) (U : Finset V) (γ δ γ₁ δ₁ : SQuery V) : Prop where
  observed : (γ₁ ++ δ₁).Observed U
  labels : ∀ v, (γ₁ ++ δ₁).labelsAt v ⊆ (γ ++ δ).labelsAt v
  ratio : ∀ (β : V → Type) [∀ v, Fintype (β v)] [∀ v, DecidableEq (β v)]
    (ι : Interp (γ ++ δ) β) (M : SCM G β), prob M (δ.instF ι.val) ≠ 0 →
      prob M (δ₁.instF ι.val) ≠ 0 ∧
        prob M ((γ ++ δ).instF ι.val) / prob M (δ.instF ι.val) =
          prob M ((γ₁ ++ δ₁).instF ι.val) / prob M (δ₁.instF ι.val)

theorem RatioStep.refl {γ δ : SQuery V} (hq : (γ ++ δ).Observed U) : RatioStep G U γ δ γ δ :=
  ⟨hq, fun _ => subset_rfl, fun _ _ _ _ _ h => ⟨h, rfl⟩⟩

theorem RatioStep.trans {γ δ γ₁ δ₁ γ₂ δ₂ : SQuery V} (h₁ : RatioStep G U γ δ γ₁ δ₁)
    (h₂ : RatioStep G U γ₁ δ₁ γ₂ δ₂) : RatioStep G U γ δ γ₂ δ₂ where
  observed := h₂.observed
  labels v := (h₂.labels v).trans (h₁.labels v)
  ratio β _ _ ι M h := by
    obtain ⟨n1, r1⟩ := h₁.ratio β ι M h
    obtain ⟨n2, r2⟩ := h₂.ratio β (ι.restrict h₁.labels) M n1
    exact ⟨n2, r1.trans r2⟩

/-- **Lemma T**: a step that keeps the conditional keeps identifiability for every set of
values, in both directions, when δ is not `zeroQ`. -/
theorem idcCond_iff_of_step (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u) {γ δ γ₁ δ₁ : SQuery V}
    (hstep : RatioStep G U γ δ γ₁ δ₁) (hq : (γ ++ δ).Observed U) (hz : zeroQ G U δ = false) :
    (∀ (β : V → Type) [∀ v, Fintype (β v)] [∀ v, DecidableEq (β v)],
      CtfIdentifiableCond G U β γ δ) ↔
    (∀ (β : V → Type) [∀ v, Fintype (β v)] [∀ v, DecidableEq (β v)],
      CtfIdentifiableCond G U β γ₁ δ₁) := by
  constructor
  · intro h β _ _ ι₁ M₁ M₂ hA _ h1 h2
    by_contra hne
    have : ∀ v, Nonempty (β v) := M₁.nonempty
    let ι' := enlInterp (G := G) (U := U) δ (γ ++ δ) ι₁
    have hp : ∀ (M : SCM G β) (Q : SQuery V), (∀ v, Q.labelsAt v ⊆ (γ₁ ++ δ₁).labelsAt v) →
        prob (liftE (inlE (G := G) (U := U) δ (γ ++ δ)) M) (Q.instF ι'.val) =
          prob M (Q.instF ι₁.val) := fun M Q hQ => prob_enl ι₁ hQ M
    have hδ₁ : ∀ v, δ₁.labelsAt v ⊆ (γ₁ ++ δ₁).labelsAt v :=
      labelsAt_mono fun a ha => List.mem_append_right _ ha
    obtain ⟨n, n1, n2, n3⟩ := (eventually_div_ne (U := U)
      (M₁ := liftE (inlE (G := G) (U := U) δ (γ ++ δ)) M₁)
      (M₂ := liftE (inlE (G := G) (U := U) δ (γ ++ δ)) M₂)
      (A := (γ₁ ++ δ₁).instF ι'.val) (B := δ₁.instF ι'.val)
      (by rwa [hp _ _ hδ₁]) (by rwa [hp _ _ hδ₁])
      (by rwa [hp _ _ hδ₁, hp _ _ hδ₁, hp _ _ fun _ => subset_rfl,
        hp _ _ fun _ => subset_rfl])).exists
    have hδobs := observed_right hq
    have d : ∀ M : SCM G (EnlT G U β δ (γ ++ δ)), prob (noisyN U n M) (δ.instF ι'.val) ≠ 0 :=
      fun M => prob_noisy_ne_zero hroot (epsN_ne_zero n) M (observedA_instF hδobs _)
        (holds_enl ι₁ hδobs hz)
    obtain ⟨-, r1⟩ := hstep.ratio _ ι' _ (d (liftE (inlE (G := G) (U := U) δ (γ ++ δ)) M₁))
    obtain ⟨-, r2⟩ := hstep.ratio _ ι' _ (d (liftE (inlE (G := G) (U := U) δ (γ ++ δ)) M₂))
    refine n3 ?_
    rw [← r1, ← r2]
    exact h _ ι' _ _ (agree_noisy (agree_lift _ hA)) (marginal_noisy_ne_zero (epsN_ne_zero n) _)
      (d _) (d _)
  · intro h β _ _ ι M₁ M₂ hA hpos h1 h2
    obtain ⟨n1, r1⟩ := hstep.ratio β ι M₁ h1
    obtain ⟨n2, r2⟩ := hstep.ratio β ι M₂ h2
    rw [r1, r2]
    exact h β (ι.restrict hstep.labels) M₁ M₂ hA hpos n1 n2

/-! ## The steps: line 4, and S2 -/

/-- **Line 4's step keeps the conditional** (`ratio_step`). -/
theorem ratioStep_step4 (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u) {γ δ : SQuery V}
    (hq : (γ ++ δ).Observed U) {e : SAtom V} (he : e ∈ δ) (h : test4 G U γ δ e = true) :
    RatioStep G U γ δ (step4 G γ δ e).1 (step4 G γ δ e).2 where
  observed := step4_observed hq he
  labels := step4_labels he
  ratio _ _ _ ι M hδ := ratio_step hroot hq he h M ι.val hδ

variable (G U) in
/-- **The event `e` follows from the query `R`**: its subscript sets its vertex to its
value, or the check of `R` gives its variable the constant `e.val`. -/
def impliedB (R : SQuery V) (e : SAtom V) : Bool :=
  decide (e.sub e.v = some e.val) ||
    (decide (e.sub e.v = none) && cstW G R (kTop G U R) e.v (minimize G e.sub e.v) e.val)

/-- An implied event holds on every unit where `R` holds. -/
theorem eval_of_impliedB (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u) {α : V → Type} {R : SQuery V}
    (hR : R.Observed U) {e : SAtom V} (he : ∀ u ∈ U, e.sub u = none)
    (h : impliedB G U R e = true) (ι : Interp R α) (r : Profile G α) (hH : Holds r (R.inst ι)) :
    eval r (instSub ι.val e.sub) e.v = ι.val e.v e.val := by
  simp only [impliedB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | ⟨h1, h2⟩
  · exact eval_instSub_some ι r h
  · rw [← eval_instSub_minimize]
    exact cstW_sound hR ι r hH (keyEqN_sound hroot hR ι r hH _) (obsSub_minimize he e.v)
      (minimize_of_none h1) h2

/-- **Dropping one implied event keeps the conditional.** -/
theorem ratioStep_drop (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u) {kept rest δ : SQuery V}
    {e : SAtom V} (hq : ((kept ++ e :: rest) ++ δ).Observed U)
    (h : impliedB G U (kept ++ rest ++ δ) e = true) :
    RatioStep G U (kept ++ e :: rest) δ (kept ++ rest) δ := by
  have hsub : ∀ a ∈ kept ++ rest ++ δ, a ∈ (kept ++ e :: rest) ++ δ := by
    intro a ha
    simp only [List.mem_append, List.mem_cons] at ha ⊢
    tauto
  have he : e ∈ (kept ++ e :: rest) ++ δ := by simp
  refine ⟨fun a ha => hq a (hsub a ha), labelsAt_mono hsub, fun β _ _ ι M hδ => ⟨hδ, ?_⟩⟩
  congr 1
  rw [prob_eq_pr, prob_eq_pr]
  refine pr_congr M fun r => ?_
  have hR : (kept ++ rest ++ δ).Observed U := fun a ha => hq a (hsub a ha)
  constructor
  · intro H a ha
    exact H a (List.mem_map.mpr (by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
      exact ⟨b, hsub b hb, rfl⟩))
  · intro H a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    by_cases hbe : b ∈ kept ++ rest ++ δ
    · exact H _ (List.mem_map.mpr ⟨b, hbe, rfl⟩)
    · have hbe' : b = e := by
        simp only [List.mem_append, List.mem_cons] at hb hbe
        tauto
      subst hbe'
      have := eval_of_impliedB hroot hR (hq b he).2 h (ι.restrict (labelsAt_mono hsub)) r H
      exact this

variable (G U) in
/-- S2 on a list: test each event of γ in turn against the rest of the current query. -/
def dropImpliedAux (δ : SQuery V) : SQuery V → SQuery V → SQuery V
  | kept, [] => kept
  | kept, e :: rest =>
    if impliedB G U (kept ++ rest ++ δ) e then dropImpliedAux δ kept rest
    else dropImpliedAux δ (kept ++ [e]) rest

variable (G U) in
/-- **S2**: drop the events of γ that the rest of the query implies. -/
def dropImplied (γ δ : SQuery V) : SQuery V := dropImpliedAux G U δ [] γ

theorem ratioStep_dropImpliedAux (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u) (δ : SQuery V) :
    ∀ (rest kept : SQuery V), ((kept ++ rest) ++ δ).Observed U →
      RatioStep G U (kept ++ rest) δ (dropImpliedAux G U δ kept rest) δ
  | [], kept, hq => by
    rw [List.append_nil] at hq ⊢
    exact RatioStep.refl hq
  | e :: rest, kept, hq => by
    unfold dropImpliedAux
    split_ifs with h
    · have h1 := ratioStep_drop hroot hq h
      exact h1.trans (ratioStep_dropImpliedAux hroot δ rest kept h1.observed)
    · have e1 : kept ++ e :: rest = (kept ++ [e]) ++ rest := by simp
      rw [e1] at hq ⊢
      exact ratioStep_dropImpliedAux hroot δ rest (kept ++ [e]) hq

/-- **S2 keeps the conditional.** -/
theorem ratioStep_dropImplied (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u) {γ δ : SQuery V}
    (hq : (γ ++ δ).Observed U) : RatioStep G U γ δ (dropImplied G U γ δ) δ :=
  ratioStep_dropImpliedAux hroot δ γ [] hq

/-! ## Lemmas L1 and L2 -/

/-- **Lemma L1**: if the check passes on δ, `P(γ | δ)` is identifiable for every set of
values exactly when the check passes on `γ ∧ δ`. -/
theorem idcCond_iff_of_check_delta (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u) {γ δ : SQuery V}
    (hq : (γ ++ δ).Observed U) (hd : ctfCheck G U δ = true) :
    (∀ (β : V → Type) [∀ v, Fintype (β v)] [∀ v, DecidableEq (β v)],
      CtfIdentifiableCond G U β γ δ) ↔ ctfCheck G U (γ ++ δ) = true := by
  have hδq := observed_right hq
  constructor
  · intro h
    by_contra hj
    obtain ⟨β, i1, i2, hn⟩ := ctfCheck_complete hroot hq (by simpa using hj)
    apply hn
    intro ι M₁ M₂ hA hpos
    have hl : ∀ v, δ.labelsAt v ⊆ (γ ++ δ).labelsAt v :=
      labelsAt_mono fun a ha => List.mem_append_right _ ha
    have eδ := ctfCheck_sound hroot hδq hd β (ι.restrict hl) M₁ M₂ hA hpos
    change prob M₁ (δ.instF ι.val) = prob M₂ (δ.instF ι.val) at eδ
    change prob M₁ ((γ ++ δ).instF ι.val) = prob M₂ ((γ ++ δ).instF ι.val)
    by_cases h0 : prob M₁ (δ.instF ι.val) = 0
    · have z1 : prob M₁ ((γ ++ δ).instF ι.val) = 0 :=
        le_antisymm ((prob_instF_append_le M₁ γ δ ι.val).trans h0.le) zero_le
      have z2 : prob M₂ ((γ ++ δ).instF ι.val) = 0 :=
        le_antisymm ((prob_instF_append_le M₂ γ δ ι.val).trans (eδ ▸ h0).le) zero_le
      rw [z1, z2]
    · have h0' : prob M₂ (δ.instF ι.val) ≠ 0 := eδ ▸ h0
      have hr := @h β i1 i2 ι M₁ M₂ hA hpos h0 h0'
      rw [eδ, ENNReal.div_eq_div_iff h0' (prob_ne_top _ _) h0' (prob_ne_top _ _)] at hr
      exact (ENNReal.mul_right_inj h0' (prob_ne_top _ _)).mp hr
  · intro h β _ _
    exact cond_of_check hroot hq h hd

/-- Two sequences with different limits are eventually different. -/
theorem eventually_ne_of_tendsto {a b : ℝ≥0∞} {f g : ℕ → ℝ≥0∞} (hf : Tendsto f atTop (𝓝 a))
    (hg : Tendsto g atTop (𝓝 b)) (hab : a ≠ b) : ∀ᶠ n in atTop, f n ≠ g n := by
  obtain ⟨u, v, hu, hv, huv⟩ := t2_separation_nhds hab
  filter_upwards [hf hu, hg hv] with n h1 h2 h
  exact Set.disjoint_left.mp huv h1 (h ▸ h2)

/-- **Lemma L2**: if the check passes on `γ ∧ δ`, the query is not `zeroQ` and the check
fails on δ, then `P(γ | δ)` is not identifiable, for some sets of values. -/
theorem not_idcCond_of_check_joint (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u) {γ δ : SQuery V}
    (hq : (γ ++ δ).Observed U) (hj : ctfCheck G U (γ ++ δ) = true)
    (hz : zeroQ G U (γ ++ δ) = false) (hd : ctfCheck G U δ = false) :
    ∃ (β : V → Type) (_ : ∀ v, Fintype (β v)) (_ : ∀ v, DecidableEq (β v)),
      ¬ CtfIdentifiableCond G U β γ δ := by
  obtain ⟨β, i1, i2, hn⟩ := ctfCheck_complete hroot (observed_right hq) hd
  simp only [CtfIdentifiable, not_forall] at hn
  obtain ⟨ι, M₁, M₂, hA, hpos, hne⟩ := hn
  have : ∀ v, Nonempty (β v) := M₁.nonempty
  let ι' := enlInterp (G := G) (U := U) (γ ++ δ) (γ ++ δ) ι
  let L : SCM G β → SCM G (EnlT G U β (γ ++ δ) (γ ++ δ)) :=
    liftE (inlE (G := G) (U := U) (β := β) (γ ++ δ) (γ ++ δ))
  have hp : ∀ M : SCM G β, prob (L M) (δ.instF ι'.val) = prob M (δ.instF ι.val) :=
    fun M => prob_enl ι (fun _ => subset_rfl) M
  have t1 := tendsto_prob_noisyN (U := U) (L M₁) (δ.instF ι'.val)
  have t2 := tendsto_prob_noisyN (U := U) (L M₂) (δ.instF ι'.val)
  rw [hp] at t1 t2
  obtain ⟨n, hn⟩ := (eventually_ne_of_tendsto t1 t2 hne).exists
  refine ⟨EnlT G U β (γ ++ δ) (γ ++ δ), inferInstance, inferInstance, fun hc => hn ?_⟩
  set N₁ := noisyN U n (L M₁)
  set N₂ := noisyN U n (L M₂)
  have hA' : AgreeStar U N₁ N₂ := agree_noisy (agree_lift _ hA)
  have hpos' := marginal_noisy_ne_zero (U := U) (hε := epsN_le_one n) (epsN_ne_zero n) (L M₁)
  have eJ : prob N₁ ((γ ++ δ).instF ι'.val) = prob N₂ ((γ ++ δ).instF ι'.val) :=
    ctfCheck_sound hroot hq hj _ ι' N₁ N₂ hA' hpos'
  have hJ : prob N₁ ((γ ++ δ).instF ι'.val) ≠ 0 :=
    prob_noisy_ne_zero hroot (epsN_ne_zero n) _ (observedA_instF hq _) (holds_enl ι hq hz)
  have d1 : prob N₁ (δ.instF ι'.val) ≠ 0 := fun h0 =>
    hJ (le_antisymm ((prob_instF_append_le N₁ γ δ ι'.val).trans h0.le) zero_le)
  have d2 : prob N₂ (δ.instF ι'.val) ≠ 0 := fun h0 =>
    hJ (le_antisymm (eJ ▸ (prob_instF_append_le N₂ γ δ ι'.val).trans h0.le) zero_le)
  have hr := hc ι' N₁ N₂ hA' hpos' d1 d2
  rw [← eJ, ENNReal.div_eq_div_iff d2 (prob_ne_top _ _) d1 (prob_ne_top _ _)] at hr
  exact ((ENNReal.mul_left_inj hJ (prob_ne_top _ _)).mp hr).symm

/-! ## Transfer along a pointwise simulation -/

section Sim

variable {G G' : DAG V} {α α' : V → Type} [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)]
  [∀ v, Fintype (α' v)] [∀ v, DecidableEq (α' v)] {e : ∀ v, v ∉ U → (α v ≃ α' v)}
  {liftR : ∀ v, Resp G α v → Resp G' α' v}

/-- **Conditional identifiability transfers back along a pointwise simulation.** -/
theorem ctfIdentifiableCond_of_sim (hS : Sim G G' U e liftR) {γ δ : SQuery V}
    (hq : (γ ++ δ).Observed U) (h : CtfIdentifiableCond G' U α' γ δ) :
    CtfIdentifiableCond G U α γ δ := by
  classical
  intro ι M₁ M₂ hA hpos h1 h2
  have hne : ∀ v, Nonempty (α' v) := (liftM liftR M₁).nonempty
  let ι' : Interp (γ ++ δ) α' :=
    { val := fun v n => if h : v ∈ U then Classical.arbitrary _ else e v h (ι.val v n)
      inj := fun v a ha b hb hab => by
        by_cases hv : v ∈ U
        · obtain ⟨c, hc, hc'⟩ := ha
          rcases hc' with ⟨rfl, -⟩ | hs
          · exact absurd hv (hq c hc).1
          · rw [(hq c hc).2 v hv] at hs
            exact absurd hs (by simp)
        · simp only [dif_neg hv] at hab
          exact ι.inj v ha hb ((e v hv).injective hab) }
  have hι : ∀ v (h : v ∉ U) n, ι'.val v n = e v h (ι.val v n) := fun v h n => dif_neg h
  have hl : ∀ (Q : SQuery V), (∀ a ∈ Q, a ∈ γ ++ δ) → ∀ M : SCM G α,
      prob (liftM liftR M) (Q.instF ι'.val) = prob M (Q.instF ι.val) := by
    intro Q hQ M
    have hlab := labelsAt_mono hQ
    rw [prob_eq_pr, prob_eq_pr, pr_liftM]
    exact pr_congr M fun r =>
      holds_lift_inst hS (fun a ha => hq a (hQ a ha)) (ι.restrict hlab) (ι'.restrict hlab) hι r
  have hδ : ∀ a ∈ δ, a ∈ γ ++ δ := fun a ha => List.mem_append_right _ ha
  have := h ι' (liftM liftR M₁) (liftM liftR M₂) (agree_liftM hS hA)
    (marginal_liftM_ne_zero hS hpos) (by rwa [hl δ hδ]) (by rwa [hl δ hδ])
  rwa [hl _ (fun _ h => h), hl _ (fun _ h => h), hl δ hδ, hl δ hδ] at this

end Sim

end PearlDoCalculus.Ctf
