/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.Ctf.ChainOf

/-!
# Completeness of the counterfactual check (phase 4, unit M8)

If the check of `Ctf/Check` fails, the query is not identifiable from P\*
(`ctfCheck_complete`), so the check decides identifiability (`ctfCheck_iff`), for root
latents and every set of values.

The countermodels are those of `Ctf/Inconsistent`, on the chain of `Ctf/ChainOf`, with
the labels of the query interpreted as their own names (`iota`). Without noise, in a unit
whose noise flags are off:

* every variable takes its name or junk (`named_or_junk`): junk in a parent spreads;
* **collapse**: if the query holds, every variable takes its name
  (`named_of_holds`, through the ancestors of the events), so every chain element is read
  with its success bit `1` (`sg_of_holds`);
* **all-success evaluation**: if every success bit is `1`, every variable takes its name
  and the query holds (`named_of_sg`, `holds_of_sg`).

So the query has probability `0` in the model with `c = false` (`prob_model0_false`) and
a positive probability with `c = true` (`prob_model0_true_ge`). Noise keeps the two
apart for `δ` small (`exists_delta`), and gives the first model a positive observed law.

**Main results.** `iota`, `named_or_junk`, `named_of_holds`, `sg_of_holds`, `named_of_sg`,
`holds_of_sg`, `prob_model0_false`, `prob_model0_true_ge`, `exists_delta`,
`ctfCheck_complete`, `ctfCheck_iff`.
-/

@[expose] public section

open PearlDoCalculus DAG DAG.CausalModel DoCalculus Filter
open scoped ENNReal Topology

namespace PearlDoCalculus.Ctf

variable {V : Type} [DecidableEq V] [Fintype V] {G : DAG V} {U : Finset V} {q : SQuery V}

/-- Names have decidable equality (named, so that `Option` of names finds it). -/
instance instDecidableEqName : DecidableEq (Name G U q) := inferInstance

/-! ## The labels as names -/

section Iota

variable (G U q) in
/-- A label as a name: its own name if the query uses it. -/
noncomputable def nameVal (n : ℕ) : Option (Name G U q) :=
  if h : n ∈ labs q then some (.inl ⟨n, h⟩) else none

theorem nameVal_of_mem {n : ℕ} (h : n ∈ labs q) : nameVal G U q n = some (.inl ⟨n, h⟩) :=
  dif_pos h

omit [DecidableEq V] in
theorem labs_of_labelsAt {v : V} {n : ℕ} (h : n ∈ q.labelsAt v) : n ∈ labs q := by
  obtain ⟨a, ha, h | h⟩ := h
  · exact h.2 ▸ val_mem_labs ha
  · exact sub_mem_labs ha h

variable (G U q) in
/-- **The interpretation of the labels by their names.** -/
noncomputable def iota (m : ℕ) : Interp q (fun _ : V => Val (Name G U q) m) where
  val _ n := (nameVal G U q n, fun _ => false)
  inj v a ha b hb h := by
    have h1 := congrArg Prod.fst h
    simp only [nameVal_of_mem (labs_of_labelsAt ha), nameVal_of_mem (labs_of_labelsAt hb),
      Option.some.injEq, Sum.inl.injEq, Subtype.mk.injEq] at h1
    exact h1

theorem slotName_some {t : SInterv V} {P : V} {n : ℕ} (h : t P = some n) :
    slotName G U q t P = nameVal G U q n := by
  unfold slotName
  rw [h]
  rfl

theorem slotName_none {t : SInterv V} {P : V} (h : t P = none) :
    slotName G U q t P = nameOf G U q P (minimize G t P) := by
  unfold slotName
  rw [h]

end Iota

/-! ## One unit without noise -/

section Unit

variable (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u) (hq : q.Observed U) (hz : zeroQ G U q = false)
  (ch : Chain G U (Name G U q)) (hT : ch.T = tab G U q) (c : Bool) (s : V → ch.Seed)
  (hs : ∀ v, (s v).2.1 = false)

/-- The variable `W_t` takes its name in the unit of the seeds `s`. -/
abbrev Named (ch : Chain G U (Name G U q)) (c : Bool) (s : V → ch.Seed) (W : V)
    (t : SInterv V) : Prop :=
  eval (unitOf (fun v => ch.resp c v) s) (instSub (iota G U q ch.m).val t) W =
    (nameOf G U q W t, fun _ => false)

theorem eval_lat {t : SInterv V} (ht : ObsSub U t) {P : V} (hP : P ∈ U) :
    eval (unitOf (fun v => ch.resp c v) s) (instSub (iota G U q ch.m).val t) P =
      (none, (s P).1) := by
  rw [eval_of_none _ (by simp [instSub, ht P hP])]
  simp only [unitOf, Chain.resp, if_pos hP]

include hq hs in
theorem eval_var {W : V} {t : SInterv V} (hk : (W, t) ∈ vars G U q) :
    eval (unitOf (fun v => ch.resp c v) s) (instSub (iota G U q ch.m).val t) W =
      (ch.base c W (s W).1
        (fun P => eval (unitOf (fun v => ch.resp c v) s) (instSub (iota G U q ch.m).val t) P.1),
        fun _ => false) := by
  obtain ⟨hWU, -, htW⟩ := vars_props hq hk
  rw [eval_of_none _ (by simp [instSub, htW])]
  simp only [unitOf, Chain.resp, if_neg hWU, hs W, Bool.false_eq_true, if_false]

theorem argN_eq {W : V} {t : SInterv V}
    (hpar : ∀ P ∈ G.parents W, P ∉ U → t P = none → Named ch c s P (minimize G t P)) :
    ch.argN W
        (fun P => eval (unitOf (fun v => ch.resp c v) s) (instSub (iota G U q ch.m).val t) P.1) =
      sN G U q t W := by
  funext P
  unfold Chain.argN sN
  by_cases hP : P ∈ G.parents W ∧ P ∉ U
  · rw [dif_pos hP, if_pos hP]
    show (eval _ (instSub (iota G U q ch.m).val t) P).1 = _
    cases htP : t P with
    | none =>
      rw [← eval_instSub_minimize, hpar P hP.1 hP.2 htP, slotName_none htP]
    | some n =>
      rw [eval_instSub_some (iota G U q ch.m) _ htP, slotName_some htP]
      rfl
  · rw [dif_neg hP, if_neg hP]

include hq hs hT in
theorem eval_var_junk {W : V} {t : SInterv V} (hk : (W, t) ∈ vars G U q) {P : V}
    (hP : P ∈ G.parents W) (hPU : P ∉ U)
    (hj : (eval (unitOf (fun v => ch.resp c v) s)
      (instSub (iota G U q ch.m).val (minimize G t P)) P).1 = none) :
    eval (unitOf (fun v => ch.resp c v) s) (instSub (iota G U q ch.m).val t) W =
      (none, fun _ => false) := by
  rw [eval_var hq ch c s hs hk]
  have hn : ch.argN W
      (fun P => eval (unitOf (fun v => ch.resp c v) s) (instSub (iota G U q ch.m).val t) P.1) P =
        none := by
    unfold Chain.argN
    rw [dif_pos ⟨hP, hPU⟩]
    show (eval _ (instSub (iota G U q ch.m).val t) P).1 = none
    rw [← eval_instSub_minimize]
    exact hj
  rcases ch.base_cases c W (s W).1 _ with hb | hb
  · rw [hb]
  · rw [hb, hT, tab_none hP hPU hn]

include hq hz hs hT in
/-- **A variable takes its name or junk.** -/
theorem named_or_junk {W : V} {t : SInterv V} (hk : (W, t) ∈ vars G U q) :
    Named ch c s W t ∨
      eval (unitOf (fun v => ch.resp c v) s) (instSub (iota G U q ch.m).val t) W =
        (none, fun _ => false) := by
  suffices h : ∀ n, ∀ W t, G.rank W = n → (W, t) ∈ vars G U q → Named ch c s W t ∨
      eval (unitOf (fun v => ch.resp c v) s) (instSub (iota G U q ch.m).val t) W =
        (none, fun _ => false) from h _ W t rfl hk
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro W t hn hk
    by_cases hall : ∀ P ∈ G.parents W, P ∉ U → t P = none → Named ch c s P (minimize G t P)
    · have ha := argN_eq ch c s hall
      rcases ch.base_cases c W (s W).1 _ with hb | hb
      · right
        rw [eval_var hq ch c s hs hk, hb]
      · left
        show _ = _
        rw [eval_var hq ch c s hs hk, hb, ha, hT, tab_eq hz hk]
    · push Not at hall
      obtain ⟨P, hP, hPU, htP, hnn⟩ := hall
      right
      have hkP := vars_closed hk hP hPU htP
      rcases ih _ (hn ▸ G.rank_strict_mono _ _ (mem_parents.mp hP)) P _ rfl hkP with h | h
      · exact absurd h hnn
      · exact eval_var_junk hq ch hT c s hs hk hP hPU (by rw [h])

include hq hz hs hT in
/-- The parents of a variable that takes its name take their names. -/
theorem parents_named {W : V} {t : SInterv V} (hk : (W, t) ∈ vars G U q) (h : Named ch c s W t) :
    ∀ P ∈ G.parents W, P ∉ U → t P = none → Named ch c s P (minimize G t P) := by
  intro P hP hPU htP
  rcases named_or_junk hq hz ch hT c s hs (vars_closed hk hP hPU htP) with h' | h'
  · exact h'
  · have := eval_var_junk hq ch hT c s hs hk hP hPU (by rw [h'])
    rw [Named, this] at h
    exact absurd (congrArg Prod.fst h).symm (nameOf_ne_none hk)

include hq hz hs hT in
/-- **A chain element read with its name has success bit `1`.** -/
theorem sg_of_named {i : ℕ} (hi : i ≤ ch.m) {t : SInterv V} (hk : (ch.W i, t) ∈ vars G U q)
    (hτ : ch.τ i = sN G U q t (ch.W i)) (h : Named ch c s (ch.W i) t) : ch.sg c s i = true := by
  have ha := argN_eq ch c s (parents_named hq hz ch hT c s hs hk h)
  by_contra hsg
  have hsb : ch.sbit c (ch.W i) (s (ch.W i)).1
      (fun P => eval (unitOf (fun v => ch.resp c v) s) (instSub (iota G U q ch.m).val t) P.1) i =
        false := by
    rw [ch.sbit_eq_sg c s hi (fun P hP hPU => by
      show (eval _ (instSub (iota G U q ch.m).val t) P).2 = _
      rw [eval_lat ch c s (vars_props hq hk).2.1 hPU])]
    simpa using hsg
  have hb : ch.base c (ch.W i) (s (ch.W i)).1
      (fun P => eval (unitOf (fun v => ch.resp c v) s) (instSub (iota G U q ch.m).val t) P.1) =
        none := by
    unfold Chain.base
    rw [if_pos ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hi), rfl, ha.trans hτ.symm, hsb⟩]
  rw [Named, eval_var hq ch c s hs hk, hb] at h
  exact nameOf_ne_none hk (congrArg Prod.fst h).symm

include hroot hq hz hs hT in
/-- **Collapse**: if the query holds, every variable takes its name. -/
theorem named_of_holds
    (hH : Holds (unitOf (fun v => ch.resp c v) s) (q.inst (iota G U q ch.m)))
    {W : V} {t : SInterv V} (hk : (W, t) ∈ vars G U q) : Named ch c s W t := by
  classical
  obtain ⟨x, hx, hWa, hWU, hxW, rfl⟩ := mem_vars.mp hk
  obtain ⟨-, -, -, hxmin, -⟩ := qvars_props hq hx
  let S : Finset V := (ancCut G x.2.1.dom x.1).filter fun w =>
    w ∈ U ∨ x.2.1 w ≠ none ∨ Named ch c s w (minimize G x.2.1 w)
  have hsub : ancCut G x.2.1.dom x.1 ⊆ S := by
    refine ancCut_least ?_ ?_
    · refine Finset.mem_filter.mpr ⟨mem_ancCut_self _ _, Or.inr (Or.inr ?_)⟩
      show _ = _
      rw [hxmin, qvars_eval (iota G U q ch.m) _ hH hx, nameOf_qvars hz hx]
      simp only [iota, nameVal_of_mem (labs_of_qvars hx)]
    · intro u hu huX p hp
      obtain ⟨hua, hu'⟩ := Finset.mem_filter.mp hu
      refine Finset.mem_filter.mpr ⟨ancCut_closed hua huX hp, ?_⟩
      have hxu : x.2.1 u = none := by
        by_contra h
        exact huX (Interv.mem_dom.mpr h)
      by_cases huU : u ∈ U
      · exact absurd (mem_parents.mp hp) (hroot u huU p)
      rcases hu' with h | hne | hn
      · exact absurd h huU
      · exact absurd hxu hne
      · by_cases hpU : p ∈ U
        · exact Or.inl hpU
        by_cases hxp : x.2.1 p = none
        · right; right
          have hku : (u, minimize G x.2.1 u) ∈ vars G U q :=
            mem_vars.mpr ⟨x, hx, hua, huU, hxu, rfl⟩
          have hpu : p ∈ ancCut G x.2.1.dom u := ancCut_closed (mem_ancCut_self _ _) huX hp
          have := parents_named hq hz ch hT c s hs hku hn p hp hpU
            (by rw [minimize_of_mem hpu]; exact hxp)
          rwa [minimize_minimize hpu] at this
        · exact Or.inr (Or.inl hxp)
  rcases (Finset.mem_filter.mp (hsub hWa)).2 with h | h | h
  · exact absurd h hWU
  · exact absurd hxW h
  · exact h

include hroot hq hz hs hT in
/-- **Collapse**: if the query holds, every success bit is `1`. -/
theorem sg_of_holds (hel : ∀ i ≤ ch.m, ∃ t, (ch.W i, t) ∈ vars G U q ∧ ch.τ i = sN G U q t (ch.W i))
    (hH : Holds (unitOf (fun v => ch.resp c v) s) (q.inst (iota G U q ch.m))) :
    ∀ i ≤ ch.m, ch.sg c s i = true := fun i hi => by
  obtain ⟨t, hk, hτ⟩ := hel i hi
  exact sg_of_named hq hz ch hT c s hs hi hk hτ (named_of_holds hroot hq hz ch hT c s hs hH hk)

include hq hz hs hT in
/-- **All-success evaluation**: if every success bit is `1`, every variable takes its
name. -/
theorem named_of_sg (hsg : ∀ i ≤ ch.m, ch.sg c s i = true) {W : V} {t : SInterv V}
    (hk : (W, t) ∈ vars G U q) : Named ch c s W t := by
  suffices h : ∀ n, ∀ W t, G.rank W = n → (W, t) ∈ vars G U q → Named ch c s W t from
    h _ W t rfl hk
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro W t hn hk
    have hpar : ∀ P ∈ G.parents W, P ∉ U → t P = none → Named ch c s P (minimize G t P) :=
      fun P hP hPU htP => ih _ (hn ▸ G.rank_strict_mono _ _ (mem_parents.mp hP)) P _ rfl
        (vars_closed hk hP hPU htP)
    have ha := argN_eq ch c s hpar
    show _ = _
    rw [eval_var hq ch c s hs hk]
    have hb : ch.base c W (s W).1
        (fun P => eval (unitOf (fun v => ch.resp c v) s) (instSub (iota G U q ch.m).val t) P.1) =
          nameOf G U q W t := by
      unfold Chain.base
      rw [if_neg, ha, hT, tab_eq hz hk]
      rintro ⟨j, hj, hWj, -, hsb⟩
      have hj' : j ≤ ch.m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      subst hWj
      rw [ch.sbit_eq_sg c s hj' (fun P hP hPU => by
        show (eval _ (instSub (iota G U q ch.m).val t) P).2 = _
        rw [eval_lat ch c s (vars_props hq hk).2.1 hPU]), hsg j hj'] at hsb
      cases hsb
    rw [hb]

include hq hz hs hT in
/-- **All-success evaluation**: if every success bit is `1`, the query holds. -/
theorem holds_of_sg (hsg : ∀ i ≤ ch.m, ch.sg c s i = true) :
    Holds (unitOf (fun v => ch.resp c v) s) (q.inst (iota G U q ch.m)) := by
  refine (holds_inst_iff q (iota G U q ch.m) _).mpr fun a ha => ?_
  cases h : a.sub a.v with
  | none =>
    have hx : (a.v, minimize G a.sub a.v, a.val) ∈ qvars G q := mem_qvars.mpr ⟨a, ha, h, rfl⟩
    rw [← eval_instSub_minimize]
    have hn : Named ch c s a.v (minimize G a.sub a.v) :=
      named_of_sg hq hz ch hT c s hs hsg (qvars_mem_vars hq hx)
    rw [hn, nameOf_qvars hz hx]
    simp only [iota, nameVal_of_mem (val_mem_labs ha)]
  | some n =>
    rw [eval_instSub_some (iota G U q ch.m) _ h]
    have : n = a.val := by
      by_contra hne
      have h1 : zeroQ G U q = true := by
        simp only [zeroQ, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
          decide_eq_true_eq]
        exact Or.inl ⟨a, ha, by simp [h], by simp [h, hne]⟩
      rw [hz] at h1
      exact Bool.false_ne_true h1
    rw [this]

end Unit

/-! ## The probabilities of the query -/

section Prob

variable (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u) (hq : q.Observed U) (hz : zeroQ G U q = false)
  (ch : Chain G U (Name G U q)) (hT : ch.T = tab G U q)

/-- Seeds of ones, without noise. -/
def onesSeed (ch : Chain G U (Name G U q)) : V → ch.Seed :=
  fun _ => (fun _ => true, false, (none, fun _ => false))

include hroot hq hz hT in
/-- **Without noise, the query has probability `0` when `c = false`.** -/
theorem prob_model0_false
    (hel : ∀ i ≤ ch.m, ∃ t, (ch.W i, t) ∈ vars G U q ∧ ch.τ i = sN G U q t (ch.W i)) :
    prob (ch.model 0 false) (q.inst (iota G U q ch.m)) = 0 := by
  classical
  rw [prob_eq_pr, Chain.model, pr_seedSCM]
  refine Finset.sum_eq_zero fun s _ => ?_
  by_cases hs : ∀ v, (s v).2.1 = false
  · rw [if_neg]
    intro hH
    exact Bool.false_ne_true (ch.c_eq_true_of_sg false s
      (sg_of_holds hroot hq hz ch hT false s hs hel hH))
  · push Not at hs
    obtain ⟨v, hv⟩ := hs
    have hv' : (s v).2.1 = true := by simpa using hv
    split_ifs
    · refine Finset.prod_eq_zero (Finset.mem_univ v) ?_
      rw [Chain.mu_apply, Chain.muW]
      simp [Chain.bern, hv']
    · rfl

include hq hz hT in
/-- **Without noise, the query has positive probability when `c = true`.** -/
theorem prob_model0_true_ge :
    ∏ v, ch.mu 0 (onesSeed ch v) ≤ prob (ch.model 0 true) (q.inst (iota G U q ch.m)) := by
  rw [prob_eq_pr, Chain.model]
  exact le_pr_seedSCM _ _ (onesSeed ch) (holds_of_sg hq hz ch hT true (onesSeed ch)
    (fun _ => rfl) (fun i _ => ch.sg_ones _ (fun _ _ => rfl) i))

theorem prod_onesSeed_ne_zero : ∏ v, ch.mu 0 (onesSeed ch v) ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun v _ => ?_
  rw [Chain.mu_apply, Chain.muW]
  simp only [onesSeed, Chain.bern, Bool.false_eq_true, if_false, tsub_zero, mul_one]
  exact mul_ne_zero (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
    (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))

end Prob

/-! ## Completeness -/

/-- **A noise level that keeps a positive probability apart from `0`.** -/
theorem exists_delta (n : ℕ) {p : ℝ≥0∞} (hp : p ≠ 0) :
    ∃ δ : ℝ≥0∞, δ ≠ 0 ∧ 1 - (1 - δ) ^ n < (1 - δ) ^ n * p := by
  have hc : Continuous fun δ : ℝ≥0∞ => (1 - δ) ^ n :=
    (ENNReal.continuous_pow n).comp (ENNReal.continuous_sub_left ENNReal.one_ne_top)
  have h1 : Tendsto (fun δ : ℝ≥0∞ => (1 - δ) ^ n) (𝓝 0) (𝓝 1) := by
    simpa using hc.tendsto 0
  have h2 : Tendsto (fun δ : ℝ≥0∞ => 1 - (1 - δ) ^ n) (𝓝 0) (𝓝 0) := by
    simpa [Function.comp_def] using
      ((ENNReal.continuous_sub_left ENNReal.one_ne_top).tendsto 1).comp h1
  have h3 : Tendsto (fun δ : ℝ≥0∞ => (1 - δ) ^ n * p) (𝓝 0) (𝓝 p) := by
    simpa using ENNReal.Tendsto.mul_const h1 (Or.inl one_ne_zero) (b := p)
  have hev := h2.eventually_lt h3 (pos_iff_ne_zero.mpr hp)
  obtain ⟨a, ha, hsub⟩ := ENNReal.nhds_zero_basis.mem_iff.mp hev
  obtain ⟨δ, hδ0, hδa⟩ := exists_between ha
  exact ⟨δ, hδ0.ne', hsub hδa⟩

/-- **Completeness of the counterfactual check**: if it fails, the query is not
identifiable from P\*, for some finite set of values. -/
theorem ctfCheck_complete (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u) (hq : q.Observed U)
    (h : ctfCheck G U q = false) :
    ∃ (β : V → Type) (_ : ∀ v, Fintype (β v)) (_ : ∀ v, DecidableEq (β v)),
      ¬ CtfIdentifiable G U β q := by
  have hz : zeroQ G U q = false := by
    simp only [ctfCheck, Bool.or_eq_false_iff] at h
    exact h.1
  have h6 : def6 G U q = false := by
    simp only [ctfCheck, Bool.or_eq_false_iff] at h
    exact h.2
  obtain ⟨ch, hT, hel⟩ := exists_chain hroot hq hz h6
  refine ⟨ch.Vals, fun _ => inferInstance, fun _ => inferInstance, fun hid => ?_⟩
  obtain ⟨δ, hδ, hlt⟩ := exists_delta (Fintype.card V) (prod_onesSeed_ne_zero ch)
  have heq := hid (iota G U q ch.m) (ch.model δ true) (ch.model δ false) (ch.agree hroot δ)
    (ch.marginal_ne_zero hroot hδ true)
  rw [prob_eq_pr, prob_eq_pr] at heq
  have h0 := prob_model0_true_ge hq hz ch hT
  have hf := prob_model0_false hroot hq hz ch hT hel
  rw [prob_eq_pr] at h0 hf
  have hle : (1 - δ) ^ Fintype.card V * ∏ v, ch.mu 0 (onesSeed ch v) ≤
      1 - (1 - δ) ^ Fintype.card V :=
    calc (1 - δ) ^ Fintype.card V * ∏ v, ch.mu 0 (onesSeed ch v)
        ≤ (1 - δ) ^ Fintype.card V *
            pr (ch.model 0 true) (Holds · (q.inst (iota G U q ch.m))) := by gcongr
      _ ≤ pr (ch.model δ true) (Holds · (q.inst (iota G U q ch.m))) := ch.pr_ge δ true _
      _ = pr (ch.model δ false) (Holds · (q.inst (iota G U q ch.m))) := heq
      _ ≤ (1 - δ) ^ Fintype.card V *
            pr (ch.model 0 false) (Holds · (q.inst (iota G U q ch.m))) +
            (1 - (1 - δ) ^ Fintype.card V) := ch.pr_le δ false _
      _ = 1 - (1 - δ) ^ Fintype.card V := by rw [hf, mul_zero, zero_add]
  exact absurd hlt (not_lt.mpr hle)

/-- **The counterfactual check decides identifiability from P\***, for root latents: it
passes exactly when the query is identifiable for every finite set of values. -/
theorem ctfCheck_iff (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u) (hq : q.Observed U) :
    ctfCheck G U q = true ↔
      ∀ (β : V → Type) [∀ v, Fintype (β v)] [∀ v, DecidableEq (β v)],
        CtfIdentifiable G U β q := by
  constructor
  · intro h β _ _
    exact ctfCheck_sound hroot hq h β
  · intro h
    by_contra hc
    obtain ⟨β, i1, i2, hn⟩ := ctfCheck_complete hroot hq (by simpa using hc)
    exact hn (@h β i1 i2)

end PearlDoCalculus.Ctf
