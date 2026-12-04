/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.Ctf.Query

/-!
# The counterfactual check and its soundness (phase 4, unit M5b)

The algorithm of Correa, Lee and Bareinboim (2021), restricted to the interventional laws
P\* (`docs/design-phase4.md`, item 4), on a DAG whose latents `U` are roots, for symbolic
queries. Prototyped in `verification/phase4_symbolic.py`.

**The check** (`ctfCheck`, computable):
1. Each event `v_s = c` is minimized (`qvars`): `s` becomes `minimize G s v`. An event
   whose vertex is set by its own subscript is true or contradictory.
2. Its ancestors in `G_{X̄}`, each under the intervention minimized for it, are the
   *variables* of the query (`vars`); the variables that are not events are summed over.
3. The value of a variable `W_t` is the response of `W` to the values of its parents in
   `t`: a constant where `t` sets the parent, the value of the variable `P_{t_P}` where it
   does not. Two variables of `W` are *key-equal* when their parents' values are equal for
   every value of the summed variables (`keyW`, `keyEqN`). A variable has the constant `c`
   when an event with value `c` is key-equal to it (`cstW`); two variables are equal when
   they are key-equal or have a common constant (`veqW`). This is the unification of
   labels, done once per rank.
4. The query has probability `0` when an event is contradictory, or two key-equal events
   have different values (`zeroQ`).
5. Otherwise the variables are grouped by the c-components of the induced graph on their
   vertices (`comp`), and each group must be consistent (CLB21 Definition 6, `def6`): the
   parent values of its variables agree, and agree with the variables of the parents in
   the group.

**Soundness** (`ctfCheck_sound`): if the check passes, the query is identifiable from P\*,
for every set of values. Every step is a statement about one unit, proved from the
semantics:
* a true answer of `keyEqN`, `cstW`, `veqW`, `slotW` gives equal values in every unit where
  the query holds (`keyEqN_sound` and the lemmas before it), at every fuel;
* the query is the sum over assignments `a` of the variables (`pr_eq_sum_fun`), and the
  event "the query holds and the variables take the values `a`" holds exactly when `a` is
  consistent (`Good`, independent of the model) and each group's ctf-factor holds at the
  assignment `zOf a C` (`event_iff`);
* the groups' factors are independent and each is an interventional law
  (`pr_forall_eq_prod`, `pr_factor_eq_marginal`), so the probability is the sum `ctfVal`
  of products of P\* terms (`prob_eq_ctfVal`).

Positivity is not needed for soundness. Completeness is unit M8.

**Main results.** `qvars`, `keyEqN`, `vars`, `comp`, `def6`, `zeroQ`, `ctfCheck`,
`keyEqN_sound`, `Good`, `zOf`, `ctfVal`, `prob_zero_of_zeroQ`, `prob_eq_ctfVal`,
`ctfCheck_sound`.
-/

@[expose] public section

open PearlDoCalculus DAG DAG.CausalModel DoCalculus
open scoped ENNReal

namespace PearlDoCalculus.Ctf

variable {V : Type} [DecidableEq V] [Fintype V]

/-! ## The check -/

section Check

variable (G : DAG V) (U : Finset V) (q : SQuery V)

/-- **The events, minimized**: vertex, minimized subscript, value; for the events whose
vertex is not set by their own subscript. -/
def qvars : List (V × SInterv V × ℕ) :=
  q.filterMap fun a => if a.sub a.v = none then some (a.v, minimize G a.sub a.v, a.val) else none

/-- The variable `P_s` has the constant `c`, given a key equality `k`: an event `P_{s'} = c`
with `s' = s` or `s'` key-equal to `s`. -/
def cstW (k : V → SInterv V → SInterv V → Bool) (P : V) (s : SInterv V) (c : ℕ) : Bool :=
  (qvars G q).any fun x => decide (x.1 = P) && decide (x.2.2 = c) && (decide (x.2.1 = s) || k P s x.2.1)

/-- The variables `P_s` and `P_{s'}` are equal: key-equal, or with a common constant. -/
def veqW (k : V → SInterv V → SInterv V → Bool) (P : V) (s s' : SInterv V) : Bool :=
  k P s s' || (qvars G q).any fun x => cstW G q k P s x.2.2 && cstW G q k P s' x.2.2

/-- The parent `P` takes equal values under `t` and `t'`. -/
def slotW (k : V → SInterv V → SInterv V → Bool) (P : V) (t t' : SInterv V) : Bool :=
  match t P, t' P with
  | some c, some c' => decide (c = c')
  | some c, none => cstW G q k P (minimize G t' P) c
  | none, some c' => cstW G q k P (minimize G t P) c'
  | none, none => veqW G q k P (minimize G t P) (minimize G t' P)

/-- `W_t` and `W_{t'}` are key-equal: every observed parent takes equal values. -/
def keyW (k : V → SInterv V → SInterv V → Bool) (W : V) (t t' : SInterv V) : Bool :=
  decide (∀ P ∈ G.parents W, P ∉ U → slotW G q k P t t' = true)

/-- **Key equality**, with fuel. -/
def keyEqN : ℕ → V → SInterv V → SInterv V → Bool
  | 0 => fun _ _ _ => false
  | n + 1 => keyW G U q (keyEqN n)

/-- Key equality, with as much fuel as there are vertices. -/
def kTop : V → SInterv V → SInterv V → Bool := keyEqN G U q (Fintype.card V)

/-- **The variables**: the ancestors in `G_{X̄}` of each event, observed and not set, each
under the intervention minimized for it. -/
def vars : Finset (V × SInterv V) :=
  ((qvars G q).map fun x => (x.1, x.2.1)).toFinset.biUnion fun k : V × SInterv V =>
    ((ancCut G k.2.dom k.1).filter fun w => w ∉ U ∧ k.2 w = none).image
      fun w => (w, minimize G k.2 w)

/-- The vertices of the variables. -/
def verts : Finset V := (vars G U q).image Prod.fst

/-- The c-component of `W` in the graph induced on the vertices of the variables and the
latents. -/
def comp (W : V) : Finset V :=
  (IdAlgo.ccIn G U (verts G U q ∪ U) {W}).filter (· ∉ U)

/-- The c-components. -/
def comps : Finset (Finset V) := (verts G U q).image (comp G U q)

/-- The parent `P`, under `t`, takes the value of the variable `P_s`. -/
def slotVarW (k : V → SInterv V → SInterv V → Bool) (P : V) (t s : SInterv V) : Bool :=
  match t P with
  | some c => cstW G q k P s c
  | none => veqW G q k P (minimize G t P) s

/-- **Consistency of every c-component** (CLB21 Definition 6). -/
def def6 : Bool :=
  decide (∀ k ∈ vars G U q, ∀ k' ∈ vars G U q, k'.1 ∈ comp G U q k.1 →
    (∀ P ∈ G.parents k.1, P ∈ G.parents k'.1 → P ∉ U →
      slotW G q (kTop G U q) P k.2 k'.2 = true) ∧
    (k'.1 ∈ G.parents k.1 → slotVarW G q (kTop G U q) k'.1 k.2 k'.2 = true))

/-- **The query has probability `0`**: an event contradicts its own subscript, or two
key-equal events have different values. -/
def zeroQ : Bool :=
  q.any (fun a => decide (a.sub a.v ≠ none) && decide (a.sub a.v ≠ some a.val)) ||
    (qvars G q).any fun x => (qvars G q).any fun y =>
      decide (x.1 = y.1) && decide (x.2.2 ≠ y.2.2) &&
        (decide (x.2.1 = y.2.1) || kTop G U q x.1 x.2.1 y.2.1)

/-- **The counterfactual check**: the query has probability `0`, or every c-component is
consistent. -/
def ctfCheck : Bool := zeroQ G U q || def6 G U q

end Check

/-! ## Facts about the events and the variables -/

section Facts

variable {G : DAG V} {U : Finset V} {q : SQuery V}

theorem mem_qvars {x : V × SInterv V × ℕ} :
    x ∈ qvars G q ↔ ∃ a ∈ q, a.sub a.v = none ∧ (a.v, minimize G a.sub a.v, a.val) = x := by
  simp only [qvars, List.mem_filterMap]
  constructor
  · rintro ⟨a, ha, h⟩
    by_cases h0 : a.sub a.v = none
    · rw [if_pos h0] at h
      exact ⟨a, ha, h0, Option.some.inj h⟩
    · rw [if_neg h0] at h
      exact absurd h (by simp)
  · rintro ⟨a, ha, h0, rfl⟩
    exact ⟨a, ha, by rw [if_pos h0]⟩

theorem qvars_props (hq : q.Observed U) {x : V × SInterv V × ℕ} (hx : x ∈ qvars G q) :
    x.1 ∉ U ∧ ObsSub U x.2.1 ∧ x.2.1 x.1 = none ∧ minimize G x.2.1 x.1 = x.2.1 ∧
      x.2.2 ∈ q.labelsAt x.1 := by
  obtain ⟨a, ha, h0, rfl⟩ := mem_qvars.mp hx
  refine ⟨(hq a ha).1, obsSub_minimize (hq a ha).2 _, ?_, minimize_idem _ _,
    ⟨a, ha, Or.inl ⟨rfl, rfl⟩⟩⟩
  show minimize G a.sub a.v a.v = none
  rw [minimize_of_mem (mem_ancCut_self _ _)]
  exact h0

theorem mem_vars {W : V} {t : SInterv V} :
    (W, t) ∈ vars G U q ↔ ∃ x ∈ qvars G q, W ∈ ancCut G x.2.1.dom x.1 ∧ W ∉ U ∧
      x.2.1 W = none ∧ minimize G x.2.1 W = t := by
  constructor
  · intro h
    obtain ⟨k, hk, hW⟩ := Finset.mem_biUnion.mp h
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hk)
    obtain ⟨w, hw, he⟩ := Finset.mem_image.mp hW
    obtain ⟨hw1, hw2⟩ := Finset.mem_filter.mp hw
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact ⟨x, hx, hw1, hw2.1, hw2.2, rfl⟩
  · rintro ⟨x, hx, h1, h2, h3, rfl⟩
    exact Finset.mem_biUnion.mpr ⟨(x.1, x.2.1),
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩),
      Finset.mem_image.mpr ⟨W, Finset.mem_filter.mpr ⟨h1, h2, h3⟩, rfl⟩⟩

theorem vars_props (hq : q.Observed U) {W : V} {t : SInterv V} (h : (W, t) ∈ vars G U q) :
    W ∉ U ∧ ObsSub U t ∧ t W = none := by
  obtain ⟨x, hx, h1, h2, h3, rfl⟩ := mem_vars.mp h
  refine ⟨h2, obsSub_minimize (qvars_props hq hx).2.1 _, ?_⟩
  rw [minimize_of_mem (mem_ancCut_self _ _)]
  exact h3

/-- **The variables are closed under parents**: an observed parent that `t` does not set
gives the variable `P_{t_P}`. -/
theorem vars_closed {W P : V} {t : SInterv V} (h : (W, t) ∈ vars G U q) (hP : P ∈ G.parents W)
    (hPU : P ∉ U) (htP : t P = none) : (P, minimize G t P) ∈ vars G U q := by
  obtain ⟨x, hx, h1, h2, h3, rfl⟩ := mem_vars.mp h
  have hWX : W ∉ x.2.1.dom := fun hd => Interv.mem_dom.mp hd h3
  have hPW : P ∈ ancCut G x.2.1.dom W := ancCut_closed (mem_ancCut_self _ _) hWX hP
  rw [minimize_of_mem hPW] at htP
  rw [minimize_minimize hPW]
  exact mem_vars.mpr ⟨x, hx, ancCut_closed h1 hWX hP, hPU, htP, rfl⟩

theorem qvars_mem_vars (hq : q.Observed U) {x : V × SInterv V × ℕ} (hx : x ∈ qvars G q) :
    (x.1, x.2.1) ∈ vars G U q := by
  obtain ⟨h1, -, h3, h4, -⟩ := qvars_props hq hx
  exact mem_vars.mpr ⟨x, hx, mem_ancCut_self _ _, h1, h3, h4⟩

theorem mem_verts {W : V} : W ∈ verts G U q ↔ ∃ t, (W, t) ∈ vars G U q := by
  simp [verts]

theorem comp_subset {W : V} (hW : W ∈ verts G U q) : comp G U q W ⊆ verts G U q := by
  intro v hv
  obtain ⟨hv1, hvU⟩ := Finset.mem_filter.mp hv
  have := IdAlgo.ccIn_subset G U _ {W}
    (Finset.singleton_subset_iff.mpr (Finset.mem_union_left _ hW)) hv1
  rcases Finset.mem_union.mp this with h | h
  · exact h
  · exact absurd h hvU

theorem self_mem_comp {W : V} (hWU : W ∉ U) : W ∈ comp G U q W :=
  Finset.mem_filter.mpr ⟨IdAlgo.cc_sup _ _ _ _ (Finset.mem_singleton_self W), hWU⟩

/-- Two vertices in one c-component have the same c-component. -/
theorem comp_eq {W₀ W : V} (hW₀ : W₀ ∈ verts G U q) (h : W ∈ comp G U q W₀) :
    comp G U q W = comp G U q W₀ := by
  have hW : W ∈ verts G U q := comp_subset hW₀ h
  have hT₀ : W₀ ∈ verts G U q ∪ U := Finset.mem_union_left _ hW₀
  have hT : W ∈ verts G U q ∪ U := Finset.mem_union_left _ hW
  have h1 := (Finset.mem_filter.mp h).1
  rw [IdAlgo.ccIn_eq _ _ _ _ hT₀] at h1
  unfold comp
  rw [IdAlgo.ccIn_eq _ _ _ _ hT₀, IdAlgo.ccIn_eq _ _ _ _ hT,
    Identification.CFactor.ccomp_eq_of_mem (Finset.mem_inter.mp h1).2]

theorem comps_subset {C : Finset V} (hC : C ∈ comps G U q) : C ⊆ Uᶜ := by
  obtain ⟨W, -, rfl⟩ := Finset.mem_image.mp hC
  exact fun v hv => Finset.mem_compl.mpr (Finset.mem_filter.mp hv).2

theorem comp_of_mem {C : Finset V} (hC : C ∈ comps G U q) {W : V} (hW : W ∈ C) :
    comp G U q W = C := by
  obtain ⟨W₀, hW₀, rfl⟩ := Finset.mem_image.mp hC
  exact comp_eq hW₀ hW

/-- **Distinct c-components share no vertex and no latent parent.** -/
theorem comps_disjoint {C₁ C₂ : Finset V} (h₁ : C₁ ∈ comps G U q) (h₂ : C₂ ∈ comps G U q)
    (hne : C₁ ≠ C₂) : Disjoint (C₁ ∪ latPa G U C₁) (C₂ ∪ latPa G U C₂) := by
  have common : ∀ v, v ∈ C₁ → v ∈ C₂ → False := fun v hv1 hv2 =>
    hne ((comp_of_mem h₁ hv1).symm.trans (comp_of_mem h₂ hv2))
  have hlat : ∀ {C : Finset V} {u : V}, u ∈ latPa G U C → u ∈ U := fun h =>
    (Finset.mem_filter.mp h).1
  have hobs : ∀ {C : Finset V} {v : V}, C ∈ comps G U q → v ∈ C → v ∉ U := fun hC hv =>
    Finset.mem_compl.mp (comps_subset hC hv)
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  rcases Finset.mem_union.mp hv1 with hv1 | hv1 <;>
    rcases Finset.mem_union.mp hv2 with hv2 | hv2
  · exact common v hv1 hv2
  · exact hobs h₁ hv1 (hlat hv2)
  · exact hobs h₂ hv2 (hlat hv1)
  · obtain ⟨hvU, w₁, hw₁, e₁⟩ := Finset.mem_filter.mp hv1
    obtain ⟨-, w₂, hw₂, e₂⟩ := Finset.mem_filter.mp hv2
    obtain ⟨W₁, hW₁, rfl⟩ := Finset.mem_image.mp h₁
    have hsub : ({W₁} : Finset V) ⊆ verts G U q ∪ U :=
      Finset.singleton_subset_iff.mpr (Finset.mem_union_left _ hW₁)
    have hv : v ∈ IdAlgo.ccIn G U (verts G U q ∪ U) {W₁} :=
      IdAlgo.cc_closed G U _ {W₁} hsub v (Finset.mem_union_right _ hvU)
        ⟨w₁, (Finset.mem_filter.mp hw₁).1, Or.inr ⟨hvU, e₁⟩⟩
    have hw₂U : w₂ ∉ U := hobs h₂ hw₂
    have hw₂V : w₂ ∈ verts G U q := by
      obtain ⟨W₂, hW₂, rfl⟩ := Finset.mem_image.mp h₂
      exact comp_subset hW₂ hw₂
    have hw : w₂ ∈ comp G U q W₁ := Finset.mem_filter.mpr
      ⟨IdAlgo.cc_closed G U _ {W₁} hsub w₂ (Finset.mem_union_left _ hw₂V)
        ⟨v, hv, Or.inl ⟨hvU, e₂⟩⟩, hw₂U⟩
    exact common w₂ hw hw₂

end Facts

/-! ## Soundness, one unit at a time -/

section Pointwise

variable {G : DAG V} {U : Finset V} {q : SQuery V} {α : V → Type}
  (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u) (hq : q.Observed U) (ι : Interp q α)
  (r : Profile G α)

theorem qvars_eval (hH : Holds r (q.inst ι)) {x : V × SInterv V × ℕ} (hx : x ∈ qvars G q) :
    eval r (instSub ι.val x.2.1) x.1 = ι.val x.1 x.2.2 := by
  obtain ⟨a, ha, -, rfl⟩ := mem_qvars.mp hx
  rw [eval_instSub_minimize]
  exact (holds_inst_iff q ι r).mp hH a ha

/-- A key equality `k` is sound: a true answer gives equal values. -/
def KSound (k : V → SInterv V → SInterv V → Bool) : Prop :=
  ∀ P s s', ObsSub U s → ObsSub U s' → s P = none → s' P = none → k P s s' = true →
    eval r (instSub ι.val s) P = eval r (instSub ι.val s') P

include hq in
theorem cstW_sound (hH : Holds r (q.inst ι)) {k : V → SInterv V → SInterv V → Bool}
    (hk : KSound (U := U) ι r k) {P : V} {s : SInterv V} {c : ℕ} (hs : ObsSub U s)
    (hsP : s P = none) (h : cstW G q k P s c = true) :
    eval r (instSub ι.val s) P = ι.val P c := by
  simp only [cstW, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨⟨P', s', c'⟩, hx, ⟨rfl, rfl⟩, h3⟩ := h
  obtain ⟨-, hs', hs'P, -, -⟩ := qvars_props hq hx
  have e := qvars_eval ι r hH hx
  rcases h3 with rfl | h3
  · exact e
  · exact (hk _ _ _ hs hs' hsP hs'P h3).trans e

include hq in
theorem veqW_sound (hH : Holds r (q.inst ι)) {k : V → SInterv V → SInterv V → Bool}
    (hk : KSound (U := U) ι r k) {P : V} {s s' : SInterv V} (hs : ObsSub U s) (hs' : ObsSub U s')
    (hsP : s P = none) (hs'P : s' P = none) (h : veqW G q k P s s' = true) :
    eval r (instSub ι.val s) P = eval r (instSub ι.val s') P := by
  simp only [veqW, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
  rcases h with h | ⟨x, -, h1, h2⟩
  · exact hk _ _ _ hs hs' hsP hs'P h
  · rw [cstW_sound hq ι r hH hk hs hsP h1, cstW_sound hq ι r hH hk hs' hs'P h2]

theorem eval_instSub_some {t : SInterv V} {P : V} {c : ℕ} (h : t P = some c) :
    eval r (instSub ι.val t) P = ι.val P c :=
  eval_of_some r (by simp [instSub, h])

include hq in
theorem slotW_sound (hH : Holds r (q.inst ι)) {k : V → SInterv V → SInterv V → Bool}
    (hk : KSound (U := U) ι r k) {P : V} {t t' : SInterv V} (ht : ObsSub U t) (ht' : ObsSub U t')
    (h : slotW G q k P t t' = true) :
    eval r (instSub ι.val t) P = eval r (instSub ι.val t') P := by
  have hm : ∀ s : SInterv V, ObsSub U s → s P = none →
      ObsSub U (minimize G s P) ∧ minimize G s P P = none := fun s hs hsP =>
    ⟨obsSub_minimize hs _, minimize_of_none hsP⟩
  cases h1 : t P with
  | some c =>
    cases h2 : t' P with
    | some c' =>
      simp only [slotW, h1, h2, decide_eq_true_eq] at h
      subst h
      rw [eval_instSub_some ι r h1, eval_instSub_some ι r h2]
    | none =>
      simp only [slotW, h1, h2] at h
      rw [eval_instSub_some ι r h1, ← eval_instSub_minimize,
        cstW_sound hq ι r hH hk (hm t' ht' h2).1 (hm t' ht' h2).2 h]
  | none =>
    cases h2 : t' P with
    | some c' =>
      simp only [slotW, h1, h2] at h
      rw [eval_instSub_some ι r h2, ← eval_instSub_minimize,
        cstW_sound hq ι r hH hk (hm t ht h1).1 (hm t ht h1).2 h]
    | none =>
      simp only [slotW, h1, h2] at h
      rw [← eval_instSub_minimize, ← eval_instSub_minimize (t := t')]
      exact veqW_sound hq ι r hH hk (hm t ht h1).1 (hm t' ht' h2).1 (hm t ht h1).2
        (hm t' ht' h2).2 h

include hroot hq in
theorem keyW_sound (hH : Holds r (q.inst ι)) {k : V → SInterv V → SInterv V → Bool}
    (hk : KSound (U := U) ι r k) {W : V} {t t' : SInterv V} (ht : ObsSub U t) (ht' : ObsSub U t')
    (htW : t W = none) (ht'W : t' W = none) (h : keyW G U q k W t t' = true) :
    eval r (instSub ι.val t) W = eval r (instSub ι.val t') W := by
  simp only [keyW, decide_eq_true_eq] at h
  rw [eval_of_none r (show instSub ι.val t W = none by simp [instSub, htW]),
    eval_of_none r (show instSub ι.val t' W = none by simp [instSub, ht'W])]
  congr 1
  funext P
  by_cases hPU : P.1 ∈ U
  · exact eval_root r (hroot _ hPU) (by simp [instSub, ht _ hPU]) (by simp [instSub, ht' _ hPU])
  · exact slotW_sound hq ι r hH hk ht ht' (h P.1 P.2 hPU)

include hroot hq in
/-- **Key equality is sound at every fuel.** -/
theorem keyEqN_sound (hH : Holds r (q.inst ι)) (n : ℕ) :
    KSound (U := U) ι r (keyEqN G U q n) := by
  induction n with
  | zero =>
    intro P s s' _ _ _ _ h
    exact absurd h (by simp [keyEqN])
  | succ n ih =>
    intro P s s' hs hs' hsP hs'P h
    exact keyW_sound hroot hq ι r hH ih hs hs' hsP hs'P h

end Pointwise

/-! ## The probability of the query -/

section Sum

open Classical

variable {G : DAG V} {U : Finset V} {q : SQuery V} {α : V → Type} [∀ v, Nonempty (α v)]

/-- An assignment of values to the variables. -/
abbrev Asg (G : DAG V) (U : Finset V) (q : SQuery V) (α : V → Type) : Type :=
  ∀ k : {k // k ∈ vars G U q}, α k.1.1

/-- The value `a` gives the variable `W_t`. -/
noncomputable def aval (a : Asg G U q α) (W : V) (t : SInterv V) : α W :=
  if h : (W, t) ∈ vars G U q then a ⟨(W, t), h⟩ else Classical.arbitrary _

/-- The value of the parent `P` under `t`: a constant, or the value of the variable `P_{t_P}`. -/
noncomputable def slotVal (f : ∀ v, ℕ → α v) (a : Asg G U q α) (t : SInterv V) (P : V) : α P :=
  (t P).elim (aval a P (minimize G t P)) (f P)

/-- **A consistent assignment**: the events have their values, and equal variables, and
variables with a constant, have equal values. It does not depend on the model. -/
def Good (ι : Interp q α) (a : Asg G U q α) : Prop :=
  (∀ x ∈ qvars G q, aval a x.1 x.2.1 = ι.val x.1 x.2.2) ∧
  (∀ W t t', (W, t) ∈ vars G U q → (W, t') ∈ vars G U q →
    veqW G q (kTop G U q) W t t' = true → aval a W t = aval a W t') ∧
  (∀ W t t', (W, t) ∈ vars G U q → (W, t') ∈ vars G U q →
    keyW G U q (kTop G U q) W t t' = true → aval a W t = aval a W t') ∧
  (∀ W t c, (W, t) ∈ vars G U q → cstW G q (kTop G U q) W t c = true → aval a W t = ι.val W c)

/-- **The assignment of a c-component**: the values of its variables, and of the parents
of its variables. -/
noncomputable def zOf (f : ∀ v, ℕ → α v) (a : Asg G U q α) (C : Finset V) : ∀ v, α v :=
  fun v =>
    if h : ∃ t, (v, t) ∈ vars G U q ∧ v ∈ C then aval a v h.choose
    else if h' : ∃ k ∈ vars G U q, k.1 ∈ C ∧ v ∈ G.parents k.1 then slotVal f a h'.choose.2 v
    else Classical.arbitrary _

variable (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u) (hq : q.Observed U) (ι : Interp q α)

theorem aval_of_mem {a : Asg G U q α} {W : V} {t : SInterv V} (h : (W, t) ∈ vars G U q) :
    aval a W t = a ⟨(W, t), h⟩ := dif_pos h

theorem forall_eval_iff (a : Asg G U q α) (r : Profile G α) :
    (∀ k : {k // k ∈ vars G U q}, eval r (instSub ι.val k.1.2) k.1.1 = a k) ↔
      ∀ W t, (W, t) ∈ vars G U q → eval r (instSub ι.val t) W = aval a W t := by
  constructor
  · intro h W t hk
    rw [aval_of_mem hk]
    exact h ⟨(W, t), hk⟩
  · intro h k
    have := h k.1.1 k.1.2 k.2
    rw [aval_of_mem k.2] at this
    exact this

include hroot hq in
/-- **Every unit where the query holds gives a consistent assignment.** -/
theorem good_of_event (a : Asg G U q α) (r : Profile G α) (hH : Holds r (q.inst ι))
    (he : ∀ W t, (W, t) ∈ vars G U q → eval r (instSub ι.val t) W = aval a W t) :
    Good ι a := by
  have hk := keyEqN_sound hroot hq ι r hH (Fintype.card V)
  refine ⟨fun x hx => ?_, fun W t t' h h' hv => ?_, fun W t t' h h' hv => ?_,
    fun W t c h hc => ?_⟩
  · rw [← he _ _ (qvars_mem_vars hq hx)]
    exact qvars_eval ι r hH hx
  · obtain ⟨-, hs, hsW⟩ := vars_props hq h
    obtain ⟨-, hs', hs'W⟩ := vars_props hq h'
    rw [← he _ _ h, ← he _ _ h']
    exact veqW_sound hq ι r hH hk hs hs' hsW hs'W hv
  · obtain ⟨-, hs, hsW⟩ := vars_props hq h
    obtain ⟨-, hs', hs'W⟩ := vars_props hq h'
    rw [← he _ _ h, ← he _ _ h']
    exact keyW_sound hroot hq ι r hH hk hs hs' hsW hs'W hv
  · obtain ⟨-, hs, hsW⟩ := vars_props hq h
    rw [← he _ _ h]
    exact cstW_sound hq ι r hH hk hs hsW hc

theorem def6_spec (h6 : def6 G U q = true) :
    ∀ k ∈ vars G U q, ∀ k' ∈ vars G U q, k'.1 ∈ comp G U q k.1 →
      (∀ P ∈ G.parents k.1, P ∈ G.parents k'.1 → P ∉ U →
        slotW G q (kTop G U q) P k.2 k'.2 = true) ∧
      (k'.1 ∈ G.parents k.1 → slotVarW G q (kTop G U q) k'.1 k.2 k'.2 = true) := by
  simpa only [def6, decide_eq_true_eq] using h6

theorem slotVal_eq {a : Asg G U q α} (hg : Good ι a) {W W' P : V} {t t' : SInterv V}
    (hk : (W, t) ∈ vars G U q) (hk' : (W', t') ∈ vars G U q) (hP : P ∈ G.parents W)
    (hP' : P ∈ G.parents W') (hPU : P ∉ U) (h : slotW G q (kTop G U q) P t t' = true) :
    slotVal ι.val a t P = slotVal ι.val a t' P := by
  cases h1 : t P with
  | some c =>
    cases h2 : t' P with
    | some c' =>
      simp only [slotW, h1, h2, decide_eq_true_eq] at h
      simp [slotVal, h1, h2, h]
    | none =>
      simp only [slotW, h1, h2] at h
      simp only [slotVal, h1, h2, Option.elim]
      exact (hg.2.2.2 _ _ _ (vars_closed hk' hP' hPU h2) h).symm
  | none =>
    cases h2 : t' P with
    | some c' =>
      simp only [slotW, h1, h2] at h
      simp only [slotVal, h1, h2, Option.elim]
      exact hg.2.2.2 _ _ _ (vars_closed hk hP hPU h1) h
    | none =>
      simp only [slotW, h1, h2] at h
      simp only [slotVal, h1, h2, Option.elim]
      exact hg.2.1 _ _ _ (vars_closed hk hP hPU h1) (vars_closed hk' hP' hPU h2) h

/-- In its own c-component, a variable's vertex takes the variable's value. -/
theorem zOf_self {a : Asg G U q α} (hg : Good ι a) (h6 : def6 G U q = true) {C : Finset V}
    (hC : C ∈ comps G U q) {W : V} {t : SInterv V} (hk : (W, t) ∈ vars G U q) (hW : W ∈ C) :
    zOf ι.val a C W = aval a W t := by
  have hex : ∃ t, (W, t) ∈ vars G U q ∧ W ∈ C := ⟨t, hk, hW⟩
  simp only [zOf, dif_pos hex]
  obtain ⟨hk₀, -⟩ := hex.choose_spec
  refine hg.2.2.1 _ _ _ hk₀ hk ?_
  have hWc : W ∈ comp G U q W := by rw [comp_of_mem hC hW]; exact hW
  have := (def6_spec h6 _ hk₀ _ hk hWc).1
  simpa only [keyW, decide_eq_true_eq] using fun P hP hPU => this P hP hP hPU

/-- In the c-component of a variable, each observed parent takes the variable's parent
value. -/
theorem zOf_par {a : Asg G U q α} (hg : Good ι a) (h6 : def6 G U q = true) {C : Finset V}
    (hC : C ∈ comps G U q) {W P : V} {t : SInterv V} (hk : (W, t) ∈ vars G U q) (hW : W ∈ C)
    (hP : P ∈ G.parents W) (hPU : P ∉ U) : zOf ι.val a C P = slotVal ι.val a t P := by
  have hcW : comp G U q W = C := comp_of_mem hC hW
  unfold zOf
  split_ifs with h1 h2
  · obtain ⟨hk₀, hPC⟩ := h1.choose_spec
    have h := (def6_spec h6 _ hk _ hk₀ (by rw [hcW]; exact hPC)).2 hP
    cases h3 : t P with
    | some c =>
      simp only [slotVarW, h3] at h
      simp only [slotVal, h3, Option.elim]
      exact hg.2.2.2 _ _ _ hk₀ h
    | none =>
      simp only [slotVarW, h3] at h
      simp only [slotVal, h3, Option.elim]
      exact (hg.2.1 _ _ _ (vars_closed hk hP hPU h3) hk₀ h).symm
  · obtain ⟨hk₀, hk₀C, hPk₀⟩ := h2.choose_spec
    have hWc : W ∈ comp G U q h2.choose.1 := by rw [comp_of_mem hC hk₀C]; exact hW
    exact slotVal_eq ι hg hk₀ hk hPk₀ hP hPU
      ((def6_spec h6 _ hk₀ _ hk hWc).1 P hPk₀ hP hPU)
  · exact absurd ⟨(W, t), hk, hW, hP⟩ h2

include hroot hq in
/-- **A variable is its ctf-factor event**: once the parents' variables take their values,
`W_t` equals `W` under the intervention that sets its observed parents to the c-component's
assignment. -/
theorem eval_eq_factor {a : Asg G U q α} (hg : Good ι a) (h6 : def6 G U q = true)
    (r : Profile G α) {C : Finset V} (hC : C ∈ comps G U q) {W : V} {t : SInterv V}
    (hk : (W, t) ∈ vars G U q) (hW : W ∈ C)
    (hpar : ∀ P ∈ G.parents W, P ∉ U → t P = none →
      eval r (instSub ι.val (minimize G t P)) P = aval a P (minimize G t P)) :
    eval r (instSub ι.val t) W = eval r (doObsPa G U (zOf ι.val a C) W) W := by
  obtain ⟨-, hobs, htW⟩ := vars_props hq hk
  have hWpa : W ∉ G.parents W := fun h => G.not_self_edge W (mem_parents.mp h)
  rw [eval_of_none r (show instSub ι.val t W = none by simp [instSub, htW]),
    eval_of_none r (show doObsPa G U (zOf ι.val a C) W W = none by simp [doObsPa, hWpa])]
  congr 1
  funext P
  by_cases hPU : P.1 ∈ U
  · exact eval_root r (hroot _ hPU) (by simp [instSub, hobs _ hPU]) (by simp [doObsPa, hPU])
  · rw [eval_of_some r (show doObsPa G U (zOf ι.val a C) W P.1 = some (zOf ι.val a C P.1) by
      simp [doObsPa, P.2, hPU]), zOf_par ι hg h6 hC hk hW P.2 hPU]
    cases h : t P.1 with
    | some c =>
      rw [eval_instSub_some ι r h]
      simp [slotVal, h]
    | none =>
      rw [← eval_instSub_minimize, hpar P.1 P.2 hPU h]
      simp [slotVal, h]

/-- An event contradicts its own subscript. -/
def Zero1 (q : SQuery V) : Prop := ∃ a ∈ q, a.sub a.v ≠ none ∧ a.sub a.v ≠ some a.val

include hroot hq in
/-- **The event of an assignment is the conjunction of the c-components' factors**, for a
consistent assignment. -/
theorem event_iff {a : Asg G U q α} (hg : Good ι a) (h6 : def6 G U q = true) (hz : ¬ Zero1 q)
    (r : Profile G α) :
    (Holds r (q.inst ι) ∧ ∀ k : {k // k ∈ vars G U q}, eval r (instSub ι.val k.1.2) k.1.1 = a k) ↔
      ∀ C ∈ comps G U q, ∀ W ∈ C, eval r (doObsPa G U (zOf ι.val a C) W) W =
        zOf ι.val a C W := by
  rw [forall_eval_iff]
  constructor
  · rintro ⟨-, he⟩ C hC W hW
    obtain ⟨W₀, hW₀, rfl⟩ := Finset.mem_image.mp hC
    obtain ⟨t, hk⟩ := mem_verts.mp (comp_subset hW₀ hW)
    rw [← eval_eq_factor hroot hq ι hg h6 r hC hk hW
      (fun P hP hPU htP => he _ _ (vars_closed hk hP hPU htP)), he _ _ hk,
      zOf_self ι hg h6 hC hk hW]
  · intro hf
    have he : ∀ n, ∀ W t, G.rank W = n → (W, t) ∈ vars G U q →
        eval r (instSub ι.val t) W = aval a W t := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro W t hn hk
        have hWU := (vars_props hq hk).1
        have hC : comp G U q W ∈ comps G U q :=
          Finset.mem_image_of_mem _ (mem_verts.mpr ⟨t, hk⟩)
        have hW := self_mem_comp (G := G) (q := q) hWU
        rw [eval_eq_factor hroot hq ι hg h6 r hC hk hW (fun P hP hPU htP =>
            ih _ (hn ▸ G.rank_strict_mono _ _ (mem_parents.mp hP)) P _ rfl
              (vars_closed hk hP hPU htP)),
          hf _ hC W hW, zOf_self ι hg h6 hC hk hW]
    have he' : ∀ W t, (W, t) ∈ vars G U q → eval r (instSub ι.val t) W = aval a W t :=
      fun W t hk => he _ W t rfl hk
    refine ⟨(holds_inst_iff q ι r).mpr fun b hb => ?_, he'⟩
    cases h : b.sub b.v with
    | none =>
      have hx : (b.v, minimize G b.sub b.v, b.val) ∈ qvars G q :=
        mem_qvars.mpr ⟨b, hb, h, rfl⟩
      rw [← eval_instSub_minimize]
      exact (he' _ _ (qvars_mem_vars hq hx)).trans (hg.1 _ hx)
    | some c =>
      have hc : c = b.val := by
        by_contra hne
        exact hz ⟨b, hb, by simp [h], by simp [h, hne]⟩
      rw [eval_instSub_some ι r h, hc]

variable [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)]

/-- The P\* term of a c-component `C` at `z`: `P_{z}(C = z)` under `do(Uᶜ ∖ C = z)`. -/
noncomputable def pstar (U : Finset V) (M : SCM G α) (C : Finset V) (z : ∀ v, α v) : ℝ≥0∞ :=
  (doModel M.toCM (Uᶜ \ C) (fun v => z v.1)).marginal C (fun v => z v.1)

/-- **The value of the check's formula**: the sum, over consistent assignments, of the
product over the c-components of their P\* terms. -/
noncomputable def ctfVal (ι : Interp q α) (Pst : Finset V → (∀ v, α v) → ℝ≥0∞) : ℝ≥0∞ :=
  ∑ a : Asg G U q α, if Good ι a then ∏ C ∈ comps G U q, Pst C (zOf ι.val a C) else 0

omit [∀ v, Nonempty (α v)] [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)] in
theorem pr_false (M : SCM G α) : pr M (fun _ => False) = 0 := by
  simp [pr]

include hroot hq in
/-- **The probability of a query that passes the consistency check** is the check's
formula, with the P\* terms of the model. -/
theorem prob_eq_ctfVal (h6 : def6 G U q = true) (hz : ¬ Zero1 q) (M : SCM G α) :
    prob M (q.inst ι) = ctfVal (G := G) (U := U) ι (pstar U M) := by
  rw [prob_eq_pr, pr_eq_sum_fun M _ (fun k : {k // k ∈ vars G U q} => k.1.1)
    (fun k r => eval r (instSub ι.val k.1.2) k.1.1)]
  unfold ctfVal
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hg : Good ι a
  · rw [if_pos hg]
    rw [pr_congr M (event_iff hroot hq ι hg h6 hz),
      pr_forall_eq_prod M (comps G U q) _ (fun C => C ∪ latPa G U C)
        (fun C _ => dependsOn_factor U hroot C _)
        (fun C₁ h₁ C₂ h₂ hne => comps_disjoint h₁ h₂ hne)]
    refine Finset.prod_congr rfl fun C hC => ?_
    exact pr_factor_eq_marginal U M hroot (comps_subset hC) _
  · rw [if_neg hg]
    refine (pr_congr M fun r => ?_).trans (pr_false M)
    refine iff_false_intro fun ⟨hH, he⟩ => hg ?_
    exact good_of_event hroot hq ι a r hH ((forall_eval_iff ι a r).mp he)

omit [∀ v, Nonempty (α v)] [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)] in
include hroot hq in
/-- **A query the check calls `0` has probability `0`.** -/
theorem prob_zero_of_zeroQ (hz : zeroQ G U q = true) (M : SCM G α) :
    prob M (q.inst ι) = 0 := by
  refine ENNReal.tsum_eq_zero.mpr fun r => if_neg fun hH => ?_
  simp only [zeroQ, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at hz
  rcases hz with ⟨b, hb, hne, hne'⟩ | ⟨x, hx, y, hy, ⟨⟨hxy, hc⟩, hs⟩⟩
  · obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp hne
    have e := (holds_inst_iff q ι r).mp hH b hb
    rw [eval_instSub_some ι r hc] at e
    exact hne' (by rw [hc, ι.inj b.v ⟨b, hb, Or.inr hc⟩ ⟨b, hb, Or.inl ⟨rfl, rfl⟩⟩ e])
  · obtain ⟨P, s, c⟩ := x
    obtain ⟨P', s', c'⟩ := y
    simp only at hxy hc hs
    subst hxy
    obtain ⟨-, hsO, hsP, -, hcl⟩ := qvars_props hq hx
    obtain ⟨-, hs'O, hs'P, -, hc'l⟩ := qvars_props hq hy
    have e1 := qvars_eval ι r hH hx
    have e2 := qvars_eval ι r hH hy
    have heq : eval r (instSub ι.val s) P = eval r (instSub ι.val s') P := by
      rcases hs with rfl | hs
      · rfl
      · exact keyEqN_sound hroot hq ι r hH _ _ _ _ hsO hs'O hsP hs'P hs
    simp only at e1 e2
    exact hc (ι.inj P hcl hc'l (e1.symm.trans (heq.trans e2)))

end Sum

/-! ## Soundness -/

open Classical in
/-- **Soundness of the counterfactual check**: if it passes, the query is identifiable from
P\*, for every set of values. -/
theorem ctfCheck_sound {G : DAG V} {U : Finset V} {q : SQuery V}
    (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u) (hq : q.Observed U) (h : ctfCheck G U q = true)
    (α : V → Type) [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)] :
    CtfIdentifiable G U α q := by
  intro ι M₁ M₂ hA _
  have : ∀ v, Nonempty (α v) := M₁.nonempty
  by_cases hz : zeroQ G U q = true
  · rw [prob_zero_of_zeroQ hroot hq ι hz, prob_zero_of_zeroQ hroot hq ι hz]
  · have h6 : def6 G U q = true := by
      simp only [ctfCheck, Bool.or_eq_true] at h
      exact h.resolve_left hz
    have hz1 : ¬ Zero1 q := by
      rintro ⟨b, hb, h1, h2⟩
      apply hz
      simp only [zeroQ, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
        decide_eq_true_eq]
      exact Or.inl ⟨b, hb, h1, h2⟩
    rw [prob_eq_ctfVal hroot hq ι h6 hz1 M₁, prob_eq_ctfVal hroot hq ι h6 hz1 M₂]
    unfold ctfVal
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs
    · refine Finset.prod_congr rfl fun C hC => ?_
      have hCU := comps_subset hC
      unfold pstar
      rw [← marginal_restrict _ hCU, ← marginal_restrict _ hCU,
        hA (Uᶜ \ C) Finset.sdiff_subset]
    · rfl

end PearlDoCalculus.Ctf
