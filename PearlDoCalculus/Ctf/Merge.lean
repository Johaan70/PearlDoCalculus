/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.Ctf.IdcAmended

/-!
# make-cg's merges, and the rewrite of γ they allow (phase 4b, unit B13)

`docs/design-phase4b.md`, unit B13: the general lemma behind B11's query
(`Examples/RCounter`). make-cg (Shpitser and Pearl 2008, Lemma 24) merges two copies `v_s`
and `v_t` of one vertex when, given the evidence, they must take the same value. An event
of γ may then be moved to another member of its class, and the conditional does not change.

* **(a) The rewrite** (`Merged`, `Rewrite`). `Merged G E v s t` is a derivation that `v_s`
  and `v_t` are merged given the evidence `E`: both subscripts set `v` to one label; `E`
  observes `v_s` at the label `t` sets; neither sets `v` and every parent is merged (one
  response function, the same arguments); and symmetry and transitivity. So a parent may be
  fixed in one copy and observed in the other, through its class, as in Lemma 24.
  `Rewrite G E γ γ'` replaces the subscript of each event of γ by a merged one. The evidence
  is δ and, optionally, events of γ that stay in γ' (`hE` below).
* **(b) Soundness of the merges** (`Merged.eval_eq`): merged copies have the same potential
  response in every unit where `E` holds. The proof is consistency (`eval_of_some`) and
  composition, in the form of the recursion of `eval` (`eval_of_none`). So `γ ∧ δ` and
  `γ' ∧ δ` are the same event (`Rewrite.holds_append_iff`).
* **(c) Independence** (`SQuery.reads`, `dependsOn_holds`, `prob_append_of_disjoint`). An
  event `v_s = n` reads the response functions of the ancestors of `v` in `G_{S̄}` that `s`
  does not set (`readsAt`). If γ' and δ read disjoint sets,
  `P(γ ∧ δ) = P(γ') · P(δ)`, so `P(γ | δ) = P(γ')` (`cond_eq_of_rewrite`).
* **(d) Identifiability** (`idcAll_of_rewrite`, `idcAll_of_rewrite_indep`): if `P(γ' | δ)`
  is identifiable, for instance when `idcStarA` says YES on `(γ', δ)`, then so is
  `P(γ | δ)`; and with (c), so it is if `P(γ')` is identifiable, for instance when the check
  says YES on γ' (`idcAll_of_rewrite_check`).

The corollaries, B11's query and the two suspects of B10's test run, are in
`Examples/MergeRewrite`.

**Main results.** `Merged`, `Merged.refl`, `Merged.eval_eq`, `Rewrite`,
`Rewrite.holds_append_iff`, `readsAt`, `SQuery.reads`, `dependsOn_holds`,
`prob_append_of_disjoint`, `cond_eq_of_rewrite`, `labelsAt_of_rewrite`, `idcAll_of_rewrite`,
`idcAll_of_rewrite_idcStarA`, `idcAll_of_rewrite_indep`, `idcAll_of_rewrite_check`.
-/

@[expose] public section

open PearlDoCalculus DAG DAG.CausalModel DoCalculus
open scoped ENNReal

namespace PearlDoCalculus.Ctf

variable {V : Type} [DecidableEq V] [Fintype V]

/-! ## (a) The merges and the rewrite -/

section Rewrite

variable (G : DAG V) (E : SQuery V)

/-- **make-cg's merges given the evidence `E`** (SP08 Lemma 24): `Merged G E v s t` derives
that the copies `v_s` and `v_t` take the same value wherever `E` holds. -/
inductive Merged : V → SInterv V → SInterv V → Prop
  /-- Both subscripts set `v` to the same label. -/
  | set {v : V} {s t : SInterv V} {n : ℕ} : s v = some n → t v = some n → Merged v s t
  /-- `E` observes `v_s = n`, and `t` sets `v` to `n`. -/
  | obs {v : V} {s t : SInterv V} {n : ℕ} : (⟨v, s, n⟩ : SAtom V) ∈ E → t v = some n →
      Merged v s t
  /-- Neither subscript sets `v`, and every parent is merged. -/
  | parents {v : V} {s t : SInterv V} : s v = none → t v = none →
      (∀ p ∈ G.parents v, Merged p s t) → Merged v s t
  /-- Symmetry. -/
  | symm {v : V} {s t : SInterv V} : Merged v s t → Merged v t s
  /-- Transitivity. -/
  | trans {v : V} {s t u : SInterv V} : Merged v s t → Merged v t u → Merged v s u

variable {G E} in
/-- Every copy is merged with itself. -/
theorem Merged.refl (v : V) (s : SInterv V) : Merged G E v s s := by
  obtain ⟨n, hn⟩ : ∃ n, G.rank v = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing v with
  | _ n ih =>
    cases h : s v with
    | some m => exact .set h h
    | none =>
      exact .parents h h fun p hp =>
        ih _ (hn ▸ G.rank_strict_mono _ _ (mem_parents.mp hp)) p rfl

/-- **The rewrite of γ by the merges**: each event of `γ'` is the event of `γ` at the same
place, on the same vertex and with the same value, with a subscript merged given `E`. -/
def Rewrite (γ γ' : SQuery V) : Prop :=
  List.Forall₂ (fun a b : SAtom V => a.v = b.v ∧ a.val = b.val ∧ Merged G E a.v a.sub b.sub) γ γ'

end Rewrite

/-! ## (b) Soundness of the merges -/

section Sound

variable {G : DAG V} {E : SQuery V} {α : V → Type}

/-- **Merged copies are equal** in every unit where the evidence holds: consistency for the
labels that are set or observed, and the recursion of the potential responses for the
parents. -/
theorem Merged.eval_eq {f : ∀ v, ℕ → α v} {r : Profile G α} (hE : Holds r (E.instF f))
    {v : V} {s t : SInterv V} (h : Merged G E v s t) :
    eval r (instSub f s) v = eval r (instSub f t) v := by
  induction h with
  | @set v s t n hs ht =>
    rw [eval_of_some r (show instSub f s v = some (f v n) by simp [instSub, hs]),
      eval_of_some r (show instSub f t v = some (f v n) by simp [instSub, ht])]
  | @obs v s t n he ht =>
    rw [eval_of_some r (show instSub f t v = some (f v n) by simp [instSub, ht])]
    exact (holds_instF_iff E f r).mp hE _ he
  | parents hs ht _ ih =>
    rw [eval_of_none r (show instSub f _ _ = none by simp [instSub, hs]),
      eval_of_none r (show instSub f _ _ = none by simp [instSub, ht])]
    congr 1
    funext p
    exact ih p.1 p.2
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem holds_append_iff (r : Profile G α) (l l' : List (Atom α)) :
    Holds r (l ++ l') ↔ Holds r l ∧ Holds r l' :=
  List.forall_mem_append

/-- Where the evidence holds, γ holds exactly when its rewrite does. -/
theorem Rewrite.holds_iff {γ γ' : SQuery V} (hR : Rewrite G E γ γ') {f : ∀ v, ℕ → α v}
    {r : Profile G α} (hE : Holds r (E.instF f)) :
    Holds r (γ.instF f) ↔ Holds r (γ'.instF f) := by
  induction hR with
  | nil => exact Iff.rfl
  | @cons a b l l' hab _ ih =>
    obtain ⟨hv, hval, hm⟩ := hab
    obtain ⟨v, s, n⟩ := a
    obtain ⟨w, t, m⟩ := b
    dsimp only at hv hval hm
    subst hv hval
    simp only [holds_instF_iff, List.forall_mem_cons] at ih ⊢
    rw [hm.eval_eq hE, ih]

/-- **The rewrite keeps the event `γ ∧ δ`**, when the evidence is made of events of δ and of
events of γ that the rewrite keeps. -/
theorem Rewrite.holds_append_iff {γ γ' δ : SQuery V} (hR : Rewrite G E γ γ')
    (hE : ∀ e ∈ E, e ∈ δ ∨ (e ∈ γ ∧ e ∈ γ')) (f : ∀ v, ℕ → α v) (r : Profile G α) :
    Holds r ((γ ++ δ).instF f) ↔ Holds r ((γ' ++ δ).instF f) := by
  have key : ∀ q : SQuery V, (∀ e ∈ E, e ∈ δ ∨ e ∈ q) → Holds r ((q ++ δ).instF f) →
      Holds r (E.instF f) := by
    intro q hq h
    rw [holds_instF_iff] at h ⊢
    intro e he
    exact h e (List.mem_append.mpr ((hq e he).symm))
  rw [instF_append, instF_append, Ctf.holds_append_iff, Ctf.holds_append_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have hE' := key γ (fun e he => (hE e he).imp_right And.left)
      (by rw [instF_append, Ctf.holds_append_iff]; exact ⟨h1, h2⟩)
    exact ⟨(hR.holds_iff hE').mp h1, h2⟩
  · rintro ⟨h1, h2⟩
    have hE' := key γ' (fun e he => (hE e he).imp_right And.right)
      (by rw [instF_append, Ctf.holds_append_iff]; exact ⟨h1, h2⟩)
    exact ⟨(hR.holds_iff hE').mpr h1, h2⟩

end Sound

/-! ## (c) Independence -/

section Reads

variable (G : DAG V) {α : V → Type}

/-- **The response functions the event `v_s = n` reads**: the ancestors of `v` in `G_{S̄}`
that `s` does not set. -/
def readsAt (s : SInterv V) (v : V) : Finset V := ancCut G s.dom v \ s.dom

/-- The response functions a query reads. -/
def SQuery.reads (q : SQuery V) : Finset V := q.foldr (fun a D => readsAt G a.sub a.v ∪ D) ∅

variable {G}

/-- **The potential response of `v` under `x`** depends only on the response functions of
the ancestors of `v` in `G_{X̄}` that `x` does not set. -/
theorem eval_eq_of_agree {r r' : Profile G α} {x : Interv α} {v : V}
    (h : ∀ u ∈ ancCut G x.dom v, x u = none → r u = r' u) : eval r x v = eval r' x v := by
  suffices ∀ u ∈ ancCut G x.dom v, eval r x u = eval r' x u from this v (mem_ancCut_self _ v)
  intro u hu
  obtain ⟨n, hn⟩ : ∃ n, G.rank u = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing u with
  | _ n ih =>
    cases hx : x u with
    | some a => rw [eval_of_some r hx, eval_of_some r' hx]
    | none =>
      rw [eval_of_none r hx, eval_of_none r' hx, h u hu hx]
      congr 1
      funext p
      exact ih _ (hn ▸ G.rank_strict_mono _ _ (mem_parents.mp p.2)) p.1
        (ancCut_closed hu (fun hd => Interv.mem_dom.mp hd hx) p.2) rfl

/-- **A query depends only on the response functions it reads.** -/
theorem dependsOn_holds (q : SQuery V) (f : ∀ v, ℕ → α v) :
    DependsOn (fun r : Profile G α => Holds r (q.instF f)) (q.reads G) := by
  induction q with
  | nil => intro r s _; simp [Holds, SQuery.instF]
  | cons a q ih =>
    intro r s hrs
    have hq := ih r s fun v hv => hrs v (Finset.mem_union_right _ hv)
    have ha : eval r (instSub f a.sub) a.v = eval s (instSub f a.sub) a.v := by
      refine eval_eq_of_agree fun u hu hx => hrs u (Finset.mem_union_left _ ?_)
      rw [dom_instSub] at hu
      refine Finset.mem_sdiff.mpr ⟨hu, fun hd => Interv.mem_dom.mp hd ?_⟩
      simpa [instSub] using hx
    simp only [holds_instF_iff, List.forall_mem_cons] at hq ⊢
    rw [ha, hq]

variable [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)]

/-- **Independence**: queries that read disjoint response functions are independent. -/
theorem prob_append_of_disjoint (M : SCM G α) (γ δ : SQuery V) (f : ∀ v, ℕ → α v)
    (h : Disjoint (γ.reads G) (δ.reads G)) :
    prob M ((γ ++ δ).instF f) = prob M (γ.instF f) * prob M (δ.instF f) := by
  rw [prob_eq_pr, prob_eq_pr, prob_eq_pr, instF_append,
    pr_congr M fun r => holds_append_iff r (γ.instF f) (δ.instF f)]
  exact pr_and_of_disjoint M (dependsOn_holds γ f) (dependsOn_holds δ f) h

variable {E : SQuery V}

/-- **`P(γ | δ) = P(γ')`** in every model where δ is possible, when the rewrite keeps
`γ ∧ δ` and γ' and δ read disjoint response functions. -/
theorem cond_eq_of_rewrite {γ γ' δ : SQuery V} (hR : Rewrite G E γ γ')
    (hE : ∀ e ∈ E, e ∈ δ ∨ (e ∈ γ ∧ e ∈ γ')) (hD : Disjoint (γ'.reads G) (δ.reads G))
    (M : SCM G α) (f : ∀ v, ℕ → α v) (h : prob M (δ.instF f) ≠ 0) :
    prob M ((γ ++ δ).instF f) / prob M (δ.instF f) = prob M (γ'.instF f) := by
  rw [prob_eq_pr, pr_congr M (hR.holds_append_iff hE f), ← prob_eq_pr,
    prob_append_of_disjoint M γ' δ f hD, ENNReal.mul_div_cancel_right h (prob_ne_top _ _)]

end Reads

/-! ## (d) Identifiability -/

section Ident

variable {G : DAG V} {U : Finset V} {E : SQuery V}

/-- Each event of the rewrite comes from an event of γ on the same vertex, with the same
value. -/
theorem Rewrite.exists_mem {γ γ' : SQuery V} (hR : Rewrite G E γ γ') :
    ∀ b ∈ γ', ∃ a ∈ γ, a.v = b.v ∧ a.val = b.val := by
  induction hR with
  | nil => simp
  | @cons a b l l' hab _ ih =>
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨a, List.mem_cons_self, hab.1, hab.2.1⟩
    · obtain ⟨a', ha', h⟩ := ih c hc
      exact ⟨a', List.mem_cons_of_mem _ ha', h⟩

/-- The rewrite uses the labels of the query, when its subscripts do. -/
theorem labelsAt_of_rewrite {γ γ' δ : SQuery V} (hR : Rewrite G E γ γ')
    (hs : ∀ b ∈ γ', ∀ v n, b.sub v = some n → n ∈ (γ ++ δ).labelsAt v) (v : V) :
    γ'.labelsAt v ⊆ (γ ++ δ).labelsAt v := by
  rintro n ⟨b, hb, h | h⟩
  · obtain ⟨a, ha, hv, hval⟩ := hR.exists_mem b hb
    exact ⟨a, List.mem_append_left _ ha, Or.inl ⟨hv.trans h.1, hval.trans h.2⟩⟩
  · exact hs b hb v n h

/-- **The rewrite keeps conditional identifiability**: if `P(γ' | δ)` is identifiable, so is
`P(γ | δ)`. -/
theorem idcCond_of_rewrite {γ γ' δ : SQuery V} (hR : Rewrite G E γ γ')
    (hE : ∀ e ∈ E, e ∈ δ ∨ (e ∈ γ ∧ e ∈ γ'))
    (hL : ∀ v, (γ' ++ δ).labelsAt v ⊆ (γ ++ δ).labelsAt v)
    {β : V → Type} [∀ v, Fintype (β v)] [∀ v, DecidableEq (β v)]
    (h : CtfIdentifiableCond G U β γ' δ) : CtfIdentifiableCond G U β γ δ := by
  intro ι M₁ M₂ hA hpos h1 h2
  have e : ∀ M : SCM G β, prob M ((γ ++ δ).instF ι.val) = prob M ((γ' ++ δ).instF ι.val) :=
    fun M => pr_congr M (hR.holds_append_iff hE ι.val)
  rw [e, e]
  exact h (ι.restrict hL) M₁ M₂ hA hpos h1 h2

/-- **(d), the general form**: a rewrite of γ by the merges that leaves an identifiable
query `P(γ' | δ)` makes `P(γ | δ)` identifiable, for every set of values. -/
theorem idcAll_of_rewrite {γ γ' δ : SQuery V} (hR : Rewrite G E γ γ')
    (hE : ∀ e ∈ E, e ∈ δ ∨ (e ∈ γ ∧ e ∈ γ'))
    (hL : ∀ v, (γ' ++ δ).labelsAt v ⊆ (γ ++ δ).labelsAt v) (h : IdcAll G U γ' δ) :
    IdcAll G U γ δ :=
  fun β _ _ => idcCond_of_rewrite hR hE hL (h β)

/-- **(d), with the amended IDC\***: if it says YES on `(γ', δ)`, `P(γ | δ)` is identifiable. -/
theorem idcAll_of_rewrite_idcStarA (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u) {γ γ' δ : SQuery V}
    (hR : Rewrite G E γ γ') (hE : ∀ e ∈ E, e ∈ δ ∨ (e ∈ γ ∧ e ∈ γ'))
    (hL : ∀ v, (γ' ++ δ).labelsAt v ⊆ (γ ++ δ).labelsAt v) (hq : (γ' ++ δ).Observed U)
    (h : idcStarA G U γ' δ = true) : IdcAll G U γ δ :=
  idcAll_of_rewrite hR hE hL fun β _ _ => idcStarA_sound hroot hq h β

/-- **(c) and (d)**: if γ' and δ read disjoint response functions and `P(γ')` is
identifiable, then `P(γ | δ)` is identifiable. -/
theorem idcCond_of_rewrite_indep {γ γ' δ : SQuery V} (hR : Rewrite G E γ γ')
    (hE : ∀ e ∈ E, e ∈ δ ∨ (e ∈ γ ∧ e ∈ γ')) (hD : Disjoint (γ'.reads G) (δ.reads G))
    (hL : ∀ v, γ'.labelsAt v ⊆ (γ ++ δ).labelsAt v)
    {β : V → Type} [∀ v, Fintype (β v)] [∀ v, DecidableEq (β v)]
    (h : CtfIdentifiable G U β γ') : CtfIdentifiableCond G U β γ δ := by
  intro ι M₁ M₂ hA hpos h1 h2
  rw [cond_eq_of_rewrite hR hE hD M₁ _ h1, cond_eq_of_rewrite hR hE hD M₂ _ h2]
  exact h (ι.restrict hL) M₁ M₂ hA hpos

/-- **(c) and (d), for every set of values.** -/
theorem idcAll_of_rewrite_indep {γ γ' δ : SQuery V} (hR : Rewrite G E γ γ')
    (hE : ∀ e ∈ E, e ∈ δ ∨ (e ∈ γ ∧ e ∈ γ')) (hD : Disjoint (γ'.reads G) (δ.reads G))
    (hL : ∀ v, γ'.labelsAt v ⊆ (γ ++ δ).labelsAt v)
    (h : ∀ (β : V → Type) [∀ v, Fintype (β v)] [∀ v, DecidableEq (β v)],
      CtfIdentifiable G U β γ') : IdcAll G U γ δ :=
  fun β _ _ => idcCond_of_rewrite_indep hR hE hD hL (h β)

/-- **(c) and (d), with the check**: if it says YES on γ', and γ' and δ read disjoint
response functions, then `P(γ | δ)` is identifiable. -/
theorem idcAll_of_rewrite_check (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u) {γ γ' δ : SQuery V}
    (hR : Rewrite G E γ γ') (hE : ∀ e ∈ E, e ∈ δ ∨ (e ∈ γ ∧ e ∈ γ'))
    (hD : Disjoint (γ'.reads G) (δ.reads G)) (hL : ∀ v, γ'.labelsAt v ⊆ (γ ++ δ).labelsAt v)
    (hq : γ'.Observed U) (h : ctfCheck G U γ' = true) : IdcAll G U γ δ :=
  idcAll_of_rewrite_indep hR hE hD hL fun β _ _ => ctfCheck_sound hroot hq h β

end Ident

end PearlDoCalculus.Ctf
