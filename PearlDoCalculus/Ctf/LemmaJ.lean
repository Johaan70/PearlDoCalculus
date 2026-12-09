/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.Ctf.Complete
public import PearlDoCalculus.Ctf.IdcAmended

/-!
# Lemma J: residual queries whose chain keeps δ possible (phase 4b, unit B6)

`docs/design-phase4b.md`, section "B5", lemma J, and its reduction 1, in Lean.

* **The reduction to line 5** (`line5PairN_spec`, `not_idcCond_of_line5`): if the amended
  IDC\* says NO, the pair `(γ′, δ′)` that line 5 receives mentions only observed vertices,
  `γ′ ∧ δ′` is not `zeroQ`, and identifiability of `P(γ | δ)` for every set of values gives
  that of `P(γ′ | δ′)`. So a witness for the pair is a witness for the query. The
  induction is that of `idcStarAN_exact`.
* **Lemma J** (`lemmaJ`): take a chain of the countermodels of `ctfCheck_complete`, built
  on `γ′ ∧ δ′`. If its model with `c = false` and no noise gives δ′ a positive probability,
  `P(γ′ | δ′)` is not identifiable: the joint has probability `0` there and a positive one
  with `c = true` (`prob_model0_false`, `prob_model0_true_ge`), the two models agree on
  P\* (`Chain.agree`), and noise does the rest (`not_idcCond_of_models`).
* **When the hypothesis holds** (`prob_delta_ne_zero`): if some chain element `(W i, τ i)`
  is read by no variable of δ′, the seeds that cut the chain at `i` (`cutSeed`) make every
  success bit but `sᵢ` equal to `1`, and every variable of δ′ takes its name
  (`named_of_unread`), so δ′ holds (`holds_of_unread`).
* **A chain through a given path** (`chain_of_path`), as in `exists_chain`, but with the
  path and the variables chosen by the caller.
* **The case test** (`caseJ`, computable): a failed Definition 6 pair of `γ′ ∧ δ′` with an
  end that δ′ does not read, or, when the ends differ, a middle vertex next to both through
  latents with a variable that δ′ does not read. It gives a chain as lemma J needs
  (`exists_chain_unread`).

**Main results.** `line5PairN_spec`, `not_idcCond_of_line5`, `lemmaJ`, `cutSeed`,
`named_of_unread`, `holds_of_unread`, `prob_delta_ne_zero`, `chain_of_path`, `unreadB`,
`badB`, `latAdjB`, `caseJ`, `exists_chain_unread`, `not_idcCond_of_chain`,
`not_idcCond_of_caseJ`, `not_idcCond_of_caseJ_exo`.
-/

@[expose] public section

open PearlDoCalculus DAG DAG.CausalModel DoCalculus ADMG
open scoped ENNReal

namespace PearlDoCalculus.Ctf

variable {V : Type} [DecidableEq V] [Fintype V] {G : DAG V} {U : Finset V}

/-! ## The reduction to the pair of line 5 -/

section Reduction

variable (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u)

include hroot in
/-- **What a NO leaves at line 5**: the pair is observed, its joint is not `zeroQ`, and
identifiability for every set of values passes from the query to the pair. -/
theorem line5PairN_spec : ∀ (n : ℕ) {γ δ : SQuery V}, (γ ++ δ).Observed U →
    idcStarAN G U n γ δ = false →
    ((line5PairN G U n γ δ).1 ++ (line5PairN G U n γ δ).2).Observed U ∧
      zeroQ G U ((line5PairN G U n γ δ).1 ++ (line5PairN G U n γ δ).2) = false ∧
      (IdcAll G U γ δ → IdcAll G U (line5PairN G U n γ δ).1 (line5PairN G U n γ δ).2)
  | 0, γ, δ, hq, h => by
    obtain ⟨hzδ, hz, -⟩ := false_prefix h
    have hs := ratioStep_dropImplied hroot hq
    exact ⟨hs.observed, hz, (idcCond_iff_of_step hroot hs hq hzδ).mp⟩
  | n + 1, γ, δ, hq, h => by
    have hs := ratioStep_dropImplied hroot hq
    unfold idcStarAN at h
    unfold line5PairN
    split at h
    · rename_i e hf
      obtain ⟨hzδ, -, hb⟩ := false_prefix h
      have h4 := ratioStep_step4 hroot hs.observed (List.mem_of_find?_eq_some hf)
        (List.find?_some hf)
      obtain ⟨o, z, t⟩ := line5PairN_spec n h4.observed hb
      exact ⟨o, z, fun H => t ((idcCond_iff_of_step hroot (hs.trans h4) hq hzδ).mp H)⟩
    · obtain ⟨hzδ, hz, -⟩ := false_prefix h
      exact ⟨hs.observed, hz, (idcCond_iff_of_step hroot hs hq hzδ).mp⟩

include hroot in
/-- **The reduction**: if the amended IDC\* says NO and the pair of line 5 is not
identifiable for some set of values, neither is the query. -/
theorem not_idcCond_of_line5 {γ δ : SQuery V} (hq : (γ ++ δ).Observed U)
    (h : idcStarA G U γ δ = false)
    (hn : ¬ IdcAll G U (line5Pair G U γ δ).1 (line5Pair G U γ δ).2) :
    ∃ (β : V → Type) (_ : ∀ v, Fintype (β v)) (_ : ∀ v, DecidableEq (β v)),
      ¬ CtfIdentifiableCond G U β γ δ := by
  by_contra hne
  refine hn ((line5PairN_spec hroot _ hq h).2.2 fun β i1 i2 => ?_)
  by_contra hc
  exact hne ⟨β, i1, i2, hc⟩

end Reduction

/-! ## Lemma J -/

section LemmaJ

variable (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u) {γ δ : SQuery V}

include hroot in
/-- **Lemma J**: a chain of `γ ∧ δ` whose model with `c = false` keeps δ possible makes
`P(γ | δ)` not identifiable. -/
theorem lemmaJ (hq : (γ ++ δ).Observed U) (hz : zeroQ G U (γ ++ δ) = false)
    (ch : Chain G U (Name G U (γ ++ δ))) (hT : ch.T = tab G U (γ ++ δ))
    (hel : ∀ i ≤ ch.m, ∃ t, (ch.W i, t) ∈ vars G U (γ ++ δ) ∧
      ch.τ i = sN G U (γ ++ δ) t (ch.W i))
    (hδ : prob (ch.model 0 false) (δ.instF (iota G U (γ ++ δ) ch.m).val) ≠ 0) :
    ¬ CtfIdentifiableCond G U ch.Vals γ δ := by
  have hj0 : prob (ch.model 0 false) ((γ ++ δ).instF (iota G U (γ ++ δ) ch.m).val) = 0 :=
    prob_model0_false hroot hq hz ch hT hel
  have hj1 : prob (ch.model 0 true) ((γ ++ δ).instF (iota G U (γ ++ δ) ch.m).val) ≠ 0 := by
    have hge := prob_model0_true_ge hq hz ch hT
    intro h0
    exact prod_onesSeed_ne_zero ch (le_zero_iff.mp (hge.trans_eq h0))
  refine not_idcCond_of_models (iota G U (γ ++ δ) ch.m) (ch.agree hroot 0)
    (fun h0 => hj1 (le_zero_iff.mp ((prob_instF_append_le _ γ δ _).trans_eq h0))) hδ ?_
  rw [hj0, ENNReal.zero_div]
  exact (ENNReal.div_pos_iff.mpr ⟨hj1, prob_ne_top _ _⟩).ne'

end LemmaJ

/-! ## An unread chain element keeps δ possible -/

section Unread

variable {γ δ : SQuery V}

theorem qvars_append_right {x : V × SInterv V × ℕ} (h : x ∈ qvars G δ) :
    x ∈ qvars G (γ ++ δ) := by
  unfold qvars
  rw [List.filterMap_append]
  exact List.mem_append_right _ h

theorem vars_append_right {W : V} {t : SInterv V} (h : (W, t) ∈ vars G U δ) :
    (W, t) ∈ vars G U (γ ++ δ) := by
  obtain ⟨x, hx, h1, h2, h3, h4⟩ := mem_vars.mp h
  exact mem_vars.mpr ⟨x, qvars_append_right hx, h1, h2, h3, h4⟩

/-- **The seeds that cut the chain at `i`**: edge bits `1` below `i`, `0` from `i` on, and
no noise. With `c = false`, every success bit but `sᵢ` is `1` (`sg_cutSeed`). -/
def cutSeed {N : Type} (ch : Chain G U N) (i : ℕ) : V → ch.Seed :=
  fun _ => (fun j => decide (j.1 < i), false, (none, fun _ => false))

theorem sg_cutSeed {N : Type} [DecidableEq N] (ch : Chain G U N) {i j : ℕ} (hi : i ≤ ch.m)
    (hj : j ≤ ch.m) (hji : j ≠ i) : ch.sg false (cutSeed ch i) j = true := by
  unfold Chain.sg Chain.yg cutSeed
  split_ifs <;> (try simp) <;> omega

theorem prod_cutSeed_ne_zero {N : Type} [Fintype N] [DecidableEq N] (ch : Chain G U N)
    (i : ℕ) : ∏ v, ch.mu 0 (cutSeed ch i v) ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun v _ => ?_
  rw [Chain.mu_apply, Chain.muW]
  simp only [cutSeed, Chain.bern, Bool.false_eq_true, if_false, tsub_zero, mul_one]
  exact mul_ne_zero (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
    (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))

variable (hq : (γ ++ δ).Observed U) (hz : zeroQ G U (γ ++ δ) = false)
  (ch : Chain G U (Name G U (γ ++ δ))) (hT : ch.T = tab G U (γ ++ δ)) (c : Bool)
  (s : V → ch.Seed) (hs : ∀ v, (s v).2.1 = false) {i : ℕ}
  (hsg : ∀ j ≤ ch.m, j ≠ i → ch.sg c s j = true)
  (hun : ∀ t, (ch.W i, t) ∈ vars G U δ → sN G U (γ ++ δ) t (ch.W i) ≠ ch.τ i)

include hq hz hs hT hsg hun in
/-- **Every variable of δ takes its name** when the only success bit `0` is at an element
that δ does not read. -/
theorem named_of_unread {W : V} {t : SInterv V} (hk : (W, t) ∈ vars G U δ) :
    Named ch c s W t := by
  suffices h : ∀ n, ∀ W t, G.rank W = n → (W, t) ∈ vars G U δ → Named ch c s W t from
    h _ W t rfl hk
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro W t hn hk
    have hk' : (W, t) ∈ vars G U (γ ++ δ) := vars_append_right hk
    have hpar : ∀ P ∈ G.parents W, P ∉ U → t P = none → Named ch c s P (minimize G t P) :=
      fun P hP hPU htP => ih _ (hn ▸ G.rank_strict_mono _ _ (mem_parents.mp hP)) P _ rfl
        (vars_closed hk hP hPU htP)
    have ha := argN_eq ch c s hpar
    show _ = _
    rw [eval_var hq ch c s hs hk']
    have hb : ch.base c W (s W).1
        (fun P => eval (unitOf (fun v => ch.resp c v) s)
          (instSub (iota G U (γ ++ δ) ch.m).val t) P.1) = nameOf G U (γ ++ δ) W t := by
      unfold Chain.base
      rw [if_neg, ha, hT, tab_eq hz hk']
      rintro ⟨j, hj, hWj, hτ, hsb⟩
      have hj' : j ≤ ch.m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      subst hWj
      by_cases hji : j = i
      · subst hji
        exact hun t hk (ha.symm.trans hτ)
      rw [ch.sbit_eq_sg c s hj' (fun P hP hPU => by
        show (eval _ (instSub (iota G U (γ ++ δ) ch.m).val t) P).2 = _
        rw [eval_lat ch c s (vars_props hq hk').2.1 hPU]), hsg j hj' hji] at hsb
      cases hsb
    rw [hb]

include hq hz hs hT hsg hun in
/-- **δ holds** when the only success bit `0` is at an element that δ does not read. -/
theorem holds_of_unread :
    Holds (unitOf (fun v => ch.resp c v) s) (δ.instF (iota G U (γ ++ δ) ch.m).val) := by
  refine (holds_instF_iff δ _ _).mpr fun a ha => ?_
  have ha' : a ∈ γ ++ δ := List.mem_append_right _ ha
  cases h : a.sub a.v with
  | none =>
    have hx : (a.v, minimize G a.sub a.v, a.val) ∈ qvars G δ := mem_qvars.mpr ⟨a, ha, h, rfl⟩
    rw [← eval_instSub_minimize]
    have hn : Named ch c s a.v (minimize G a.sub a.v) :=
      named_of_unread hq hz ch hT c s hs hsg hun (qvars_mem_vars (observed_right hq) hx)
    rw [hn, nameOf_qvars hz (qvars_append_right hx)]
    simp only [iota, nameVal_of_mem (val_mem_labs ha')]
  | some n =>
    rw [eval_instSub_some (iota G U (γ ++ δ) ch.m) _ h]
    have : n = a.val := by
      by_contra hne
      have h1 : zeroQ G U (γ ++ δ) = true := by
        simp only [zeroQ, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
          decide_eq_true_eq]
        exact Or.inl ⟨a, ha', by simp [h], by simp [h, hne]⟩
      rw [hz] at h1
      exact Bool.false_ne_true h1
    rw [this]

omit hz in
include hq in
/-- **An element that δ does not read keeps δ possible** in the model with `c = false`
and no noise. -/
theorem prob_delta_ne_zero (hz : zeroQ G U (γ ++ δ) = false) (hT : ch.T = tab G U (γ ++ δ))
    (hi : i ≤ ch.m) (hun : ∀ t, (ch.W i, t) ∈ vars G U δ → sN G U (γ ++ δ) t (ch.W i) ≠ ch.τ i) :
    prob (ch.model 0 false) (δ.instF (iota G U (γ ++ δ) ch.m).val) ≠ 0 := by
  intro h0
  refine prod_cutSeed_ne_zero ch i (le_zero_iff.mp (le_trans ?_ (le_of_eq h0)))
  rw [prob_eq_pr, Chain.model]
  exact le_pr_seedSCM _ _ (cutSeed ch i) (holds_of_unread hq hz ch hT false (cutSeed ch i)
    (fun _ => rfl) (fun j hj hji => sg_cutSeed ch hi hj hji) hun)

end Unread

/-! ## A chain through a given path -/

section Path

variable {q : SQuery V}

/-- **A chain through a given path**: vertices `f 0, …, f n`, linked by a latent parent or
equal, with variables `tsel i` whose names tell equal vertices apart, and a failed
Definition 6 pair at the ends. -/
theorem chain_of_path (hq : q.Observed U) (hz : zeroQ G U q = false) {n : ℕ} (f : ℕ → V)
    (tsel : ℕ → SInterv V)
    (hs : ∀ j < n, (∃ u ∈ U, u ∈ G.parents (f j) ∧ u ∈ G.parents (f (j + 1))) ∨
      f j = f (j + 1))
    (hdist : ∀ i ≤ n, ∀ j ≤ n, f i = f j →
      sN G U q (tsel i) (f i) = sN G U q (tsel j) (f j) → i = j)
    (hk : ∀ i ≤ n, (f i, tsel i) ∈ vars G U q)
    (hbad : (∃ P ∈ G.parents (f 0), P ∈ G.parents (f n) ∧ P ∉ U ∧
          slotName G U q (tsel 0) P ≠ slotName G U q (tsel n) P) ∨
        (f n ∈ G.parents (f 0) ∧ slotName G U q (tsel 0) (f n) ≠ nameOf G U q (f n) (tsel n))) :
    ∃ ch : Chain G U (Name G U q), ch.T = tab G U q ∧ ch.m = n ∧ (∀ i, ch.W i = f i) ∧
      ∀ i, ch.τ i = sN G U q (tsel i) (f i) := by
  classical
  let zsel : ℕ → V := fun j =>
    if h : ∃ u ∈ U, u ∈ G.parents (f j) ∧ u ∈ G.parents (f (j + 1)) then h.choose else f j
  have hnU : f n ∉ U := (vars_props hq (hk n le_rfl)).1
  refine ⟨{ m := n, W := f, τ := fun i => sN G U q (tsel i) (f i), z := zsel,
            T := tab G U q,
            W_obs := fun i hi => (vars_props hq (hk i hi)).1,
            z_src := fun j hj => ?_,
            dist := fun i hi j hj hW hτ => hdist i hi j hj hW hτ,
            ends := ?_ }, rfl, rfl, fun _ => rfl, fun _ => rfl⟩
  · by_cases hex : ∃ u ∈ U, u ∈ G.parents (f j) ∧ u ∈ G.parents (f (j + 1))
    · left
      simp only [zsel, dif_pos hex]
      exact hex.choose_spec
    · right
      simp only [zsel, dif_neg hex, true_and]
      exact (hs j hj).resolve_left hex
  · rcases hbad with ⟨P, hP, hP', hPU, hne⟩ | ⟨hpar, hne⟩
    · refine Or.inl ⟨P, hP, hP', hPU, ?_⟩
      rwa [sN_apply hP hPU, sN_apply hP' hPU]
    · refine Or.inr ⟨hpar, ?_, ?_⟩
      · rw [sN_apply hpar hnU]
        exact slotName_ne_none (hk 0 (Nat.zero_le _)) hpar hnU
      · rw [sN_apply hpar hnU, tab_eq hz (hk n le_rfl)]
        exact hne

end Path

/-! ## The case test -/

section Test

variable (G U) in
/-- **`W_t` is not read by δ**: every variable of δ at `W` has, at some observed parent, a
slot that the check of `γ ∧ δ` tells apart from `W_t`'s. -/
def unreadB (γ δ : SQuery V) (W : V) (t : SInterv V) : Bool :=
  decide (∀ k ∈ vars G U δ, k.1 = W → ∃ P ∈ G.parents W, P ∉ U ∧
    slotW G (γ ++ δ) (kTop G U (γ ++ δ)) P t k.2 = false)

variable (G U) in
/-- **A failed Definition 6 pair** (D1 or D2), as the check sees it. -/
def badB (q : SQuery V) (k k' : V × SInterv V) : Bool :=
  decide ((∃ P ∈ G.parents k.1, P ∈ G.parents k'.1 ∧ P ∉ U ∧
      slotW G q (kTop G U q) P k.2 k'.2 = false) ∨
    (k'.1 ∈ G.parents k.1 ∧ slotVarW G q (kTop G U q) k'.1 k.2 k'.2 = false))

variable (G U) in
/-- Two vertices share a latent parent. -/
def latAdjB (a b : V) : Bool := decide (∃ u ∈ U, u ∈ G.parents a ∧ u ∈ G.parents b)

variable (G U) in
/-- **The case test of lemma J**: a failed Definition 6 pair of `γ ∧ δ` with an end that δ
does not read, or, when the ends differ, a middle vertex that shares latents with both
ends and has a variable that δ does not read. -/
def caseJ (γ δ : SQuery V) : Bool :=
  decide (∃ k ∈ vars G U (γ ++ δ), ∃ k' ∈ vars G U (γ ++ δ),
    k'.1 ∈ comp G U (γ ++ δ) k.1 ∧ badB G U (γ ++ δ) k k' = true ∧
    (unreadB G U γ δ k.1 k.2 = true ∨ unreadB G U γ δ k'.1 k'.2 = true ∨
      ∃ k'' ∈ vars G U (γ ++ δ), k.1 ≠ k'.1 ∧ k''.1 ≠ k.1 ∧ k''.1 ≠ k'.1 ∧
        latAdjB G U k.1 k''.1 = true ∧ latAdjB G U k''.1 k'.1 = true ∧
        unreadB G U γ δ k''.1 k''.2 = true))

variable {γ δ : SQuery V}

theorem unread_of_unreadB (hz : zeroQ G U (γ ++ δ) = false) {W : V} {t : SInterv V}
    (hk : (W, t) ∈ vars G U (γ ++ δ)) (h : unreadB G U γ δ W t = true) :
    ∀ t', (W, t') ∈ vars G U δ → sN G U (γ ++ δ) t' W ≠ sN G U (γ ++ δ) t W := by
  intro t' hk' he
  obtain ⟨P, hP, hPU, hs⟩ := of_decide_eq_true h (W, t') hk' rfl
  have he' := congrFun he P
  rw [sN_apply hP hPU, sN_apply hP hPU] at he'
  rw [slotW_of_slotName hz he'.symm (slotName_ne_none hk hP hPU)] at hs
  cases hs

theorem bad_of_badB {q : SQuery V} (hz : zeroQ G U q = false) {W W' : V} {t t' : SInterv V}
    (hk : (W, t) ∈ vars G U q) (hk' : (W', t') ∈ vars G U q)
    (h : badB G U q (W, t) (W', t') = true) :
    (∃ P ∈ G.parents W, P ∈ G.parents W' ∧ P ∉ U ∧
        slotName G U q t P ≠ slotName G U q t' P) ∨
      (W' ∈ G.parents W ∧ slotName G U q t W' ≠ nameOf G U q W' t') := by
  rcases of_decide_eq_true h with ⟨P, hP, hP', hPU, hs⟩ | ⟨hpar, hs⟩
  · refine Or.inl ⟨P, hP, hP', hPU, fun he => ?_⟩
    rw [slotW_of_slotName hz he (slotName_ne_none hk hP hPU)] at hs
    cases hs
  · refine Or.inr ⟨hpar, fun he => ?_⟩
    rw [slotVarW_of_slotName hz he (nameOf_ne_none hk')] at hs
    cases hs

/-- What lemma J needs: a chain of `γ ∧ δ`, as in `exists_chain`, with an element that δ
does not read. -/
abbrev UnreadChain (G : DAG V) (U : Finset V) (γ δ : SQuery V) : Prop :=
  ∃ ch : Chain G U (Name G U (γ ++ δ)), ch.T = tab G U (γ ++ δ) ∧
    (∀ i ≤ ch.m, ∃ t, (ch.W i, t) ∈ vars G U (γ ++ δ) ∧
      ch.τ i = sN G U (γ ++ δ) t (ch.W i)) ∧
    ∃ i ≤ ch.m, ∀ t, (ch.W i, t) ∈ vars G U δ → sN G U (γ ++ δ) t (ch.W i) ≠ ch.τ i

theorem unreadChain_of_path (hq : (γ ++ δ).Observed U) (hz : zeroQ G U (γ ++ δ) = false)
    {n : ℕ} (f : ℕ → V) (tsel : ℕ → SInterv V)
    (hs : ∀ j < n, (∃ u ∈ U, u ∈ G.parents (f j) ∧ u ∈ G.parents (f (j + 1))) ∨
      f j = f (j + 1))
    (hdist : ∀ i ≤ n, ∀ j ≤ n, f i = f j →
      sN G U (γ ++ δ) (tsel i) (f i) = sN G U (γ ++ δ) (tsel j) (f j) → i = j)
    (hk : ∀ i ≤ n, (f i, tsel i) ∈ vars G U (γ ++ δ))
    (hbad : (∃ P ∈ G.parents (f 0), P ∈ G.parents (f n) ∧ P ∉ U ∧
          slotName G U (γ ++ δ) (tsel 0) P ≠ slotName G U (γ ++ δ) (tsel n) P) ∨
        (f n ∈ G.parents (f 0) ∧
          slotName G U (γ ++ δ) (tsel 0) (f n) ≠ nameOf G U (γ ++ δ) (f n) (tsel n)))
    {i : ℕ} (hi : i ≤ n) (hu : unreadB G U γ δ (f i) (tsel i) = true) :
    UnreadChain G U γ δ := by
  obtain ⟨ch, hT, hm, hW, hτ⟩ := chain_of_path hq hz f tsel hs hdist hk hbad
  refine ⟨ch, hT, fun j hj => ⟨tsel j, ?_, by rw [hτ, hW]⟩, i, hm ▸ hi, fun t' ht' => ?_⟩
  · rw [hW]
    exact hk j (hm ▸ hj)
  · rw [hW] at ht' ⊢
    rw [hτ]
    exact unread_of_unreadB hz (hk i hi) hu t' ht'

/-- **The case test gives a chain for lemma J.** -/
theorem exists_chain_unread (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u)
    (hq : (γ ++ δ).Observed U) (hz : zeroQ G U (γ ++ δ) = false)
    (h : caseJ G U γ δ = true) : UnreadChain G U γ δ := by
  classical
  obtain ⟨⟨W, t⟩, hk, ⟨W', t'⟩, hk', hc, hb, hor⟩ := of_decide_eq_true h
  have hbad := bad_of_badB hz hk hk' hb
  dsimp only at hc hor
  by_cases hWW : W = W'
  · subst hWW
    obtain ⟨P, hP, -, hPU, hne⟩ : ∃ P ∈ G.parents W, P ∈ G.parents W ∧ P ∉ U ∧
        slotName G U (γ ++ δ) t P ≠ slotName G U (γ ++ δ) t' P := by
      rcases hbad with h | ⟨hpar, -⟩
      · exact h
      · exact absurd (G.rank_strict_mono _ _ (mem_parents.mp hpar)) (lt_irrefl _)
    have hne' : sN G U (γ ++ δ) t W ≠ sN G U (γ ++ δ) t' W := fun he => hne (by
      have := congrFun he P
      rwa [sN_apply hP hPU, sN_apply hP hPU] at this)
    let tsel : ℕ → SInterv V := fun i => if i = 0 then t else t'
    have go : ∀ i ≤ 1, unreadB G U γ δ W (tsel i) = true → UnreadChain G U γ δ :=
      fun i hi hu => unreadChain_of_path hq hz (n := 1) (fun _ => W) tsel
        (fun _ _ => Or.inr rfl)
        (fun i hi j hj _ hτ => by
          by_contra hij
          apply hne'
          interval_cases i <;> interval_cases j <;> simp_all [tsel])
        (fun i hi => by interval_cases i <;> simpa [tsel])
        (Or.inl ⟨P, hP, hP, hPU, by simpa [tsel] using hne⟩) hi hu
    rcases hor with hu | hu | ⟨_, _, hne2, -⟩
    · exact go 0 (Nat.zero_le _) hu
    · exact go 1 le_rfl hu
    · exact absurd rfl hne2
  · have hWv : W ∈ verts G U (γ ++ δ) := mem_verts.mpr ⟨t, hk⟩
    have hW'v : W' ∈ verts G U (γ ++ δ) := mem_verts.mpr ⟨t', hk'⟩
    rcases hor with hu | hu | ⟨⟨W'', t''⟩, hk'', -, h1, h2, ha1, ha2, hu⟩
    rotate_right
    · -- a middle vertex
      dsimp only at h1 h2 ha1 ha2 hu
      let f : ℕ → V := fun i => if i = 0 then W else if i = 1 then W'' else W'
      let tsel : ℕ → SInterv V := fun i => if i = 0 then t else if i = 1 then t'' else t'
      refine unreadChain_of_path hq hz (n := 2) f tsel (fun j hj => Or.inl ?_)
        (fun i hi j hj hf _ => ?_) (fun i hi => ?_) ?_ (i := 1) (by omega) (by simpa [f, tsel])
      · interval_cases j
        · simpa [f] using of_decide_eq_true ha1
        · simpa [f] using of_decide_eq_true ha2
      · by_contra hij
        interval_cases i <;> interval_cases j <;> simp_all [f]
      · interval_cases i <;> simpa [f, tsel]
      · simpa [f, tsel] using hbad
    all_goals
      obtain ⟨n, hpn⟩ := reach_of_comp hroot hq hWv hc
      obtain ⟨n, f, h0, hn, hs, hinj⟩ := exists_inj_path ⟨n, hpn⟩
      have hn0 : n ≠ 0 := fun h => hWW (by rw [← h0, ← hn, h])
      have hfv : ∀ i ≤ n, f i ∈ verts G U (γ ++ δ) := fun i hi => by
        rcases Nat.lt_or_eq_of_le hi with h | rfl
        · exact (hs i h).1
        · exact hn ▸ hW'v
      let tsel : ℕ → SInterv V := fun i =>
        if i = 0 then t else if i = n then t' else
          if h : ∃ s, (f i, s) ∈ vars G U (γ ++ δ) then h.choose else t
      have ht0 : tsel 0 = t := if_pos rfl
      have htn : tsel n = t' := by simp only [tsel, if_neg hn0, if_true]
      have htsel : ∀ i ≤ n, (f i, tsel i) ∈ vars G U (γ ++ δ) := by
        intro i hi
        by_cases hi0 : i = 0
        · rw [hi0, ht0, h0]; exact hk
        · by_cases hin : i = n
          · rw [hin, htn, hn]; exact hk'
          · have hex : ∃ s, (f i, s) ∈ vars G U (γ ++ δ) := mem_verts.mp (hfv i hi)
            simp only [tsel, if_neg hi0, if_neg hin, dif_pos hex]
            exact hex.choose_spec
      have hb' : (∃ P ∈ G.parents (f 0), P ∈ G.parents (f n) ∧ P ∉ U ∧
            slotName G U (γ ++ δ) (tsel 0) P ≠ slotName G U (γ ++ δ) (tsel n) P) ∨
          (f n ∈ G.parents (f 0) ∧
            slotName G U (γ ++ δ) (tsel 0) (f n) ≠ nameOf G U (γ ++ δ) (f n) (tsel n)) := by
        rw [h0, hn, ht0, htn]; exact hbad
      have go := fun {i : ℕ} (hi : i ≤ n) (hu : unreadB G U γ δ (f i) (tsel i) = true) =>
        unreadChain_of_path hq hz f tsel (fun j hj => Or.inl (hs j hj).2.2)
          (fun i hi j hj hf _ => hinj i hi j hj hf) htsel hb' hi hu
    · exact go (Nat.zero_le n) (by rw [h0, ht0]; exact hu)
    · exact go le_rfl (by rw [hn, htn]; exact hu)

end Test

/-! ## Non-identifiability -/

section Main

variable (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u) {γ δ : SQuery V}

include hroot in
/-- **Lemma J for the query**: if the amended IDC\* says NO and the pair of line 5 has a
chain, as in `exists_chain`, whose model with `c = false` keeps δ′ possible, `P(γ | δ)` is
not identifiable for some sets of values. -/
theorem not_idcCond_of_chain (hq : (γ ++ δ).Observed U) (h : idcStarA G U γ δ = false)
    (ch : Chain G U (Name G U ((line5Pair G U γ δ).1 ++ (line5Pair G U γ δ).2)))
    (hT : ch.T = tab G U ((line5Pair G U γ δ).1 ++ (line5Pair G U γ δ).2))
    (hel : ∀ i ≤ ch.m, ∃ t, (ch.W i, t) ∈ vars G U ((line5Pair G U γ δ).1 ++
      (line5Pair G U γ δ).2) ∧
        ch.τ i = sN G U ((line5Pair G U γ δ).1 ++ (line5Pair G U γ δ).2) t (ch.W i))
    (hδ : prob (ch.model 0 false) ((line5Pair G U γ δ).2.instF
      (iota G U ((line5Pair G U γ δ).1 ++ (line5Pair G U γ δ).2) ch.m).val) ≠ 0) :
    ∃ (β : V → Type) (_ : ∀ v, Fintype (β v)) (_ : ∀ v, DecidableEq (β v)),
      ¬ CtfIdentifiableCond G U β γ δ := by
  obtain ⟨hq', hz', -⟩ := line5PairN_spec hroot _ hq h
  exact not_idcCond_of_line5 hroot hq h fun H => lemmaJ hroot hq' hz' ch hT hel hδ (H ch.Vals)

include hroot in
/-- **The case test decides lemma J's case soundly**: if the amended IDC\* says NO and
`caseJ` holds for the pair of line 5, `P(γ | δ)` is not identifiable for some sets of
values. -/
theorem not_idcCond_of_caseJ (hq : (γ ++ δ).Observed U) (h : idcStarA G U γ δ = false)
    (hJ : caseJ G U (line5Pair G U γ δ).1 (line5Pair G U γ δ).2 = true) :
    ∃ (β : V → Type) (_ : ∀ v, Fintype (β v)) (_ : ∀ v, DecidableEq (β v)),
      ¬ CtfIdentifiableCond G U β γ δ := by
  obtain ⟨hq', hz', -⟩ := line5PairN_spec hroot _ hq h
  obtain ⟨ch, hT, hel, i, hi, hun⟩ := exists_chain_unread hroot hq' hz' hJ
  exact not_idcCond_of_chain hroot hq h ch hT hel (prob_delta_ne_zero hq' ch hz' hT hi hun)

end Main

/-- **The case test on every latent DAG**: run on `exo G U`. -/
theorem not_idcCond_of_caseJ_exo {γ δ : SQuery V} (hq : (γ ++ δ).Observed U)
    (h : idcStarA (exo G U) U γ δ = false)
    (hJ : caseJ (exo G U) U (line5Pair (exo G U) U γ δ).1 (line5Pair (exo G U) U γ δ).2 = true) :
    ∃ (β : V → Type) (_ : ∀ v, Fintype (β v)) (_ : ∀ v, DecidableEq (β v)),
      ¬ CtfIdentifiableCond G U β γ δ := by
  obtain ⟨β, i1, i2, hn⟩ := not_idcCond_of_caseJ (exo_root G U) hq h hJ
  exact ⟨embedTypes G U β, inferInstance, inferInstance,
    fun h' => hn (ctfIdentifiableCond_of_sim simA4 hq h')⟩

end PearlDoCalculus.Ctf
