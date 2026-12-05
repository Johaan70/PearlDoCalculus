/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.Ctf.Query

/-!
# Symbolic and fixed-value queries (phase V, unit V3b)

SP08 (Theorems 26 and 31) and CLB21 (Def. 5) state counterfactual identifiability for a
query with fixed values. The library states it for a *symbolic* query, whose labels are
interpreted injectively at each vertex, for every interpretation (`CtfIdentifiable`). This
file proves the two equivalent.

* `CtfIdentifiableVal G U β γ`: identifiability from P\* of a query `γ` with fixed values,
  as SP08 and CLB21 state it.
* **Only the pattern of equal values matters** (`ctfIdentifiableVal_relabel_iff`).
  Permuting the values of every vertex, in the models and in the query together, changes
  no counterfactual probability (`prob_relabel`), and preserves agreement on P\*
  (`agreeStar_relabel`) and positivity (`pos_relabel`). So a query is identifiable exactly
  when its relabelled form is.
* **The symbolic form is the fixed-value form** (`ctfIdentifiable_symOf_iff`). For a query
  `γ` with fixed values, `symOf γ` replaces each value by a label, its index in an
  enumeration of the values of its vertex. The symbolic query is identifiable exactly when
  `γ` is. One direction interprets the labels back. For the other, any injective
  interpretation gives a query with the same pattern of equal values as `γ`, which is
  `γ` with the values of each vertex permuted (`inst_eq_relabel`).
* For a symbolic query, `CtfIdentifiable` is by definition `CtfIdentifiableVal` for every
  interpretation (`ctfIdentifiable_iff_forall_val`).

**Main results.** `Ctf.CtfIdentifiableVal`, `Ctf.prob_relabel`, `Ctf.agreeStar_relabel`,
`Ctf.ctfIdentifiableVal_relabel_iff`, `Ctf.symOf`, `Ctf.ctfIdentifiable_symOf_iff`,
`Ctf.ctfIdentifiable_iff_forall_val`.
-/

@[expose] public section

open PearlDoCalculus DAG DAG.CausalModel DoCalculus Classical
open scoped ENNReal

namespace PearlDoCalculus.Ctf

variable {V : Type} [DecidableEq V] [Fintype V] {G : DAG V} {β : V → Type}

/-! ## Relabelling the values -/

section Relabel

variable (σ : ∀ v, β v ≃ β v)

/-- The inverse relabelling. -/
def invR : ∀ v, β v ≃ β v := fun v => (σ v).symm

/-- An intervention with its values relabelled. -/
def relabelI (x : Interv β) : Interv β := fun u => (x u).map (σ u)

/-- An event with its values relabelled. -/
def relabelAtom (a : Atom β) : Atom β := ⟨a.v, relabelI σ a.x, σ a.v a.val⟩

/-- An assignment with its values relabelled. -/
def relabelA {S : Finset V} (y : Assignment (α := β) S) : Assignment (α := β) S :=
  fun v => σ v.1 (y v)

variable (G) in
/-- A response function conjugated by the relabelling: relabel the arguments back, apply,
relabel the value. -/
def conjR (v : V) (g : Resp G β v) : Resp G β v :=
  fun pa => σ v (g (fun u => (σ u.1).symm (pa u)))

/-- A unit with every response function conjugated. -/
def conjP (r : Profile G β) : Profile G β := fun v => conjR G σ v (r v)

theorem conjR_invR (v : V) (g : Resp G β v) : conjR G σ v (conjR G (invR σ) v g) = g := by
  funext pa
  simp [conjR, invR]

theorem invR_conjR (v : V) (g : Resp G β v) : conjR G (invR σ) v (conjR G σ v g) = g := by
  funext pa
  simp [conjR, invR]

/-- Conjugation, as a bijection of the units. -/
def conjPEquiv : Profile G β ≃ Profile G β where
  toFun := conjP σ
  invFun := conjP (invR σ)
  left_inv r := funext fun v => invR_conjR σ v (r v)
  right_inv r := funext fun v => conjR_invR σ v (r v)

omit [DecidableEq V] [Fintype V] in
theorem relabelA_invR {S : Finset V} (y : Assignment (α := β) S) :
    relabelA σ (relabelA (invR σ) y) = y := by
  funext v
  simp [relabelA, invR]

omit [DecidableEq V] [Fintype V] in
theorem relabelAtom_invR (a : Atom β) : relabelAtom (invR σ) (relabelAtom σ a) = a := by
  obtain ⟨v, x, val⟩ := a
  have hx : relabelI (invR σ) (relabelI σ x) = x := by
    funext u
    simp only [relabelI, invR]
    cases x u <;> simp
  show Atom.mk v (relabelI (invR σ) (relabelI σ x)) ((σ v).symm (σ v val)) = ⟨v, x, val⟩
  rw [hx, Equiv.symm_apply_apply]

/-- **The potential responses of the conjugated unit** under the relabelled intervention
are the relabelled potential responses. -/
theorem eval_conjP (r : Profile G β) (x : Interv β) (v : V) :
    eval (conjP σ r) (relabelI σ x) v = σ v (eval r x v) := by
  obtain ⟨k, hk⟩ : ∃ k, G.rank v = k := ⟨_, rfl⟩
  induction k using Nat.strong_induction_on generalizing v with
  | _ k ih =>
    cases hx : x v with
    | some a =>
      have h' : relabelI σ x v = some (σ v a) := by simp [relabelI, hx]
      rw [eval_of_some _ h', eval_of_some _ hx]
    | none =>
      have h' : relabelI σ x v = none := by simp [relabelI, hx]
      rw [eval_of_none _ h', eval_of_none _ hx]
      simp only [conjP, conjR]
      congr 2
      funext u
      rw [ih _ (hk ▸ G.rank_strict_mono _ _ (mem_parents.mp u.2)) u.1 rfl,
        Equiv.symm_apply_apply]

theorem holds_conjP (r : Profile G β) (γ : List (Atom β)) :
    Holds (conjP σ r) (γ.map (relabelAtom σ)) ↔ Holds r γ := by
  simp only [Holds, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    relabelAtom, eval_conjP, Equiv.apply_eq_iff_eq]

omit [Fintype V] in
theorem relabelI_ofAssign {X : Finset V} (x : Assignment (α := β) X) :
    relabelI σ (ofAssign x) = ofAssign (relabelA σ x) := by
  funext u
  by_cases hu : u ∈ X <;> simp [relabelI, ofAssign, relabelA, hu]

omit [Fintype V] in
theorem world_relabel {X Y : Finset V} (x : Assignment (α := β) X)
    (y : Assignment (α := β) Y) :
    (world x y).map (relabelAtom σ) = world (relabelA σ x) (relabelA σ y) := by
  rw [world, world, List.map_map]
  refine List.map_congr_left fun v _ => ?_
  simp only [Function.comp, relabelAtom, relabelI_ofAssign]
  rfl

variable [∀ v, Fintype (β v)] [∀ v, DecidableEq (β v)]

/-- **A model with its values relabelled**: every response function conjugated. -/
noncomputable def SCM.relabel (M : SCM G β) : SCM G β :=
  ⟨fun v => (M.resp v).map (conjR G σ v)⟩

omit [∀ v, Fintype (β v)] [∀ v, DecidableEq (β v)] in
theorem relabel_relabel_invR (M : SCM G β) : (M.relabel (invR σ)).relabel σ = M := by
  obtain ⟨resp⟩ := M
  simp only [SCM.relabel, SCM.mk.injEq]
  funext v
  rw [PMF.map_comp]
  have e : (conjR G σ v ∘ conjR G (invR σ) v) = id := funext (conjR_invR σ v)
  rw [e, PMF.map_id]

omit [∀ v, Fintype (β v)] [∀ v, DecidableEq (β v)] in
theorem weight_relabel (M : SCM G β) (r : Profile G β) :
    weight (M.relabel σ) (conjP σ r) = weight M r := by
  unfold weight
  refine Finset.prod_congr rfl fun v _ => ?_
  change ((M.resp v).map (conjR G σ v)) (conjR G σ v (r v)) = M.resp v (r v)
  rw [PMF.map_apply, tsum_eq_single (r v)]
  · simp
  · intro g hg
    rw [if_neg]
    intro h
    apply hg
    have := congrArg (conjR G (invR σ) v) h
    rw [invR_conjR, invR_conjR] at this
    exact this.symm

/-- **Relabelling the model and the query together changes no counterfactual
probability.** -/
theorem prob_relabel (M : SCM G β) (γ : List (Atom β)) :
    prob (M.relabel σ) (γ.map (relabelAtom σ)) = prob M γ := by
  rw [prob, prob, tsum_fintype, tsum_fintype, ← (conjPEquiv σ).sum_comp]
  refine Finset.sum_congr rfl fun r _ => ?_
  change (if Holds (conjP σ r) (γ.map (relabelAtom σ)) then
      weight (M.relabel σ) (conjP σ r) else 0) = _
  rw [weight_relabel]
  by_cases h : Holds r γ
  · rw [if_pos ((holds_conjP σ r γ).mpr h), if_pos h]
  · rw [if_neg (mt (holds_conjP σ r γ).mp h), if_neg h]

theorem prob_world_relabel (M : SCM G β) {X Y : Finset V} (x : Assignment (α := β) X)
    (y : Assignment (α := β) Y) :
    prob (M.relabel σ) (world x y) =
      prob M (world (relabelA (invR σ) x) (relabelA (invR σ) y)) := by
  have e : world x y = (world (relabelA (invR σ) x) (relabelA (invR σ) y)).map
      (relabelAtom σ) := by
    rw [world_relabel, relabelA_invR, relabelA_invR]
  rw [e, prob_relabel]

/-- The observed law of a structural model is the law of the potential responses with no
intervention. -/
theorem marginal_toCM_eq_prob (M : SCM G β) (x : Assignment (α := β) (∅ : Finset V))
    {S : Finset V} (a : Assignment (α := β) S) :
    M.toCM.marginal S a = prob M (world x a) := by
  rw [prob_world]
  have hJ : (doModel M.toCM ∅ x).fullJoint = M.toCM.fullJoint :=
    PMF.ext (doModel_empty M.toCM x)
  simp only [CausalModel.marginal, hJ]

/-- Relabelling preserves agreement on P\*. -/
theorem agreeStar_relabel {U : Finset V} {M₁ M₂ : SCM G β} (h : AgreeStar U M₁ M₂) :
    AgreeStar U (M₁.relabel σ) (M₂.relabel σ) := by
  intro X hX x
  ext y
  rw [← prob_world, ← prob_world, prob_world_relabel, prob_world_relabel, prob_world,
    prob_world, h X hX]

/-- Relabelling preserves a positive observed law. -/
theorem pos_relabel {U : Finset V} {M : SCM G β} (h : ∀ a, M.toCM.marginal Uᶜ a ≠ 0) :
    ∀ a, (M.relabel σ).toCM.marginal Uᶜ a ≠ 0 := by
  intro a
  let x : Assignment (α := β) (∅ : Finset V) := fun v => absurd v.2 (Finset.notMem_empty _)
  rw [marginal_toCM_eq_prob _ x, prob_world_relabel, ← marginal_toCM_eq_prob]
  exact h _

end Relabel

/-! ## Identifiability of a query with fixed values -/

variable [∀ v, Fintype (β v)] [∀ v, DecidableEq (β v)]

variable (G) in
/-- **Counterfactual identifiability from P\* of a query with fixed values** (SP08
Theorems 26, 31; CLB21 Def. 5): two models that agree on P\*, the first with a positive
observed law, give the query the same probability. -/
def CtfIdentifiableVal (U : Finset V) (β : V → Type) [∀ v, Fintype (β v)]
    [∀ v, DecidableEq (β v)] (γ : List (Atom β)) : Prop :=
  ∀ M₁ M₂ : SCM G β, AgreeStar U M₁ M₂ → (∀ a, M₁.toCM.marginal Uᶜ a ≠ 0) →
    prob M₁ γ = prob M₂ γ

/-- **The symbolic definition, unfolded**: a symbolic query is identifiable exactly when
every interpretation of it is, as a query with fixed values. -/
theorem ctfIdentifiable_iff_forall_val (U : Finset V) (q : SQuery V) :
    CtfIdentifiable G U β q ↔ ∀ ι : Interp q β, CtfIdentifiableVal G U β (q.inst ι) :=
  Iff.rfl

theorem ctfIdentifiableVal_relabel {U : Finset V} (σ : ∀ v, β v ≃ β v) {γ : List (Atom β)}
    (h : CtfIdentifiableVal G U β γ) : CtfIdentifiableVal G U β (γ.map (relabelAtom σ)) := by
  intro M₁ M₂ hA hp
  have e : ∀ M : SCM G β, prob M (γ.map (relabelAtom σ)) = prob (M.relabel (invR σ)) γ := by
    intro M
    conv_lhs => rw [← relabel_relabel_invR σ M]
    exact prob_relabel σ _ γ
  rw [e, e]
  exact h _ _ (agreeStar_relabel (invR σ) hA) (pos_relabel (invR σ) hp)

/-- **Only the pattern of equal values matters**: permuting the values of each vertex in
the query does not change whether it is identifiable. -/
theorem ctfIdentifiableVal_relabel_iff (U : Finset V) (σ : ∀ v, β v ≃ β v)
    (γ : List (Atom β)) :
    CtfIdentifiableVal G U β (γ.map (relabelAtom σ)) ↔ CtfIdentifiableVal G U β γ := by
  refine ⟨fun h => ?_, ctfIdentifiableVal_relabel σ⟩
  have := ctfIdentifiableVal_relabel (invR σ) h
  rwa [List.map_map, show (relabelAtom (invR σ) ∘ relabelAtom σ) = id from
    funext (relabelAtom_invR σ), List.map_id] at this

/-! ## The symbolic pattern of a query with fixed values -/

/-- The label of a value: its index in an enumeration of the values of its vertex. -/
noncomputable def code (v : V) (b : β v) : ℕ := (Fintype.equivFin (β v) b : ℕ)

omit [DecidableEq V] [Fintype V] [∀ v, DecidableEq (β v)] in
theorem code_injective (v : V) : Function.Injective (code (β := β) v) := fun _ _ h =>
  (Fintype.equivFin (β v)).injective (Fin.ext h)

/-- An event, with its values replaced by their labels. -/
noncomputable def symAtom (a : Atom β) : SAtom V :=
  ⟨a.v, fun u => (a.x u).map (code u), code a.v a.val⟩

/-- **The symbolic pattern of a query with fixed values.** -/
noncomputable def symOf (γ : List (Atom β)) : SQuery V := γ.map symAtom

omit [DecidableEq V] [Fintype V] [∀ v, DecidableEq (β v)] in
/-- Every label of `symOf γ` is the label of a value. -/
theorem exists_code_of_mem_labelsAt {γ : List (Atom β)} {v : V} {n : ℕ}
    (hn : n ∈ (symOf γ).labelsAt v) : ∃ b : β v, code v b = n := by
  obtain ⟨s, hs, h⟩ := hn
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hs
  rcases h with ⟨hv, hval⟩ | hsub
  · simp only [symAtom] at hv hval
    subst hv
    exact ⟨a.val, hval⟩
  · simp only [symAtom, Option.map_eq_some_iff] at hsub
    obtain ⟨b, _, hb⟩ := hsub
    exact ⟨b, hb⟩

omit [DecidableEq V] [Fintype V] [∀ v, DecidableEq (β v)] in
/-- The label of a value of an event of `γ` is a label of `symOf γ` at its vertex. -/
theorem code_val_mem {γ : List (Atom β)} {a : Atom β} (ha : a ∈ γ) :
    code a.v a.val ∈ (symOf γ).labelsAt a.v :=
  ⟨symAtom a, List.mem_map_of_mem ha, Or.inl ⟨rfl, rfl⟩⟩

omit [DecidableEq V] [Fintype V] [∀ v, DecidableEq (β v)] in
/-- The label of a value set by a subscript of `γ` is a label of `symOf γ`. -/
theorem code_sub_mem {γ : List (Atom β)} {a : Atom β} (ha : a ∈ γ) {u : V} {b : β u}
    (hb : a.x u = some b) : code u b ∈ (symOf γ).labelsAt u :=
  ⟨symAtom a, List.mem_map_of_mem ha, Or.inr (by simp [symAtom, hb])⟩

variable [∀ v, Nonempty (β v)]

/-- Reading a label back. -/
noncomputable def decode (v : V) (n : ℕ) : β v :=
  if h : n < Fintype.card (β v) then (Fintype.equivFin (β v)).symm ⟨n, h⟩
  else Classical.arbitrary _

omit [DecidableEq V] [Fintype V] [∀ v, DecidableEq (β v)] in
theorem decode_code (v : V) (b : β v) : decode v (code v b) = b := by
  simp [decode, code]

/-- **The interpretation that gives the values back.** -/
noncomputable def interpBack (γ : List (Atom β)) : Interp (symOf γ) β where
  val := decode
  inj v n hn n' hn' h := by
    obtain ⟨b, rfl⟩ := exists_code_of_mem_labelsAt hn
    obtain ⟨b', rfl⟩ := exists_code_of_mem_labelsAt hn'
    rw [decode_code, decode_code] at h
    rw [h]

omit [DecidableEq V] [Fintype V] [∀ v, DecidableEq (β v)] in
theorem inst_interpBack (γ : List (Atom β)) : (symOf γ).inst (interpBack γ) = γ := by
  change (γ.map symAtom).map (SAtom.inst (interpBack γ).val) = γ
  rw [List.map_map]
  conv_rhs => rw [← List.map_id γ]
  refine List.map_congr_left fun a _ => ?_
  obtain ⟨v, x, val⟩ := a
  have hx : instSub decode (fun u => (x u).map (code u)) = x := by
    funext u
    simp only [instSub]
    cases x u <;> simp [decode_code]
  show Atom.mk v (instSub decode (fun u => (x u).map (code u))) (decode v (code v val)) =
    ⟨v, x, val⟩
  rw [hx, decode_code]

/-- The relabelling on the values whose labels `symOf γ` uses. -/
noncomputable def relabelOfAux (γ : List (Atom β)) (ι : Interp (symOf γ) β) (v : V) :
    {b : β v // code v b ∈ (symOf γ).labelsAt v} ≃
      {c : β v // ∃ n ∈ (symOf γ).labelsAt v, ι.val v n = c} :=
    (Equiv.ofBijective (fun b => ⟨ι.val v (code v b.1), _, b.2, rfl⟩)
      ⟨fun b b' h => Subtype.ext (code_injective v
          (ι.inj v b.2 b'.2 (congrArg Subtype.val h))),
        fun ⟨c, n, hn, hc⟩ => by
          obtain ⟨b, rfl⟩ := exists_code_of_mem_labelsAt hn
          exact ⟨⟨b, hn⟩, Subtype.ext hc⟩⟩)

/-- The relabelling that turns the values back into those of an interpretation `ι`: on
the values whose labels `symOf γ` uses, `b ↦ ι (label of b)`, extended to a
permutation. -/
noncomputable def relabelOf (γ : List (Atom β)) (ι : Interp (symOf γ) β) (v : V) :
    β v ≃ β v :=
  Equiv.extendSubtype (p := fun b => code v b ∈ (symOf γ).labelsAt v)
    (q := fun c => ∃ n ∈ (symOf γ).labelsAt v, ι.val v n = c) (relabelOfAux γ ι v)

omit [DecidableEq V] [Fintype V] [∀ v, DecidableEq (β v)] [∀ v, Nonempty (β v)] in
theorem relabelOf_apply {γ : List (Atom β)} (ι : Interp (symOf γ) β) {v : V} {b : β v}
    (hb : code v b ∈ (symOf γ).labelsAt v) : relabelOf γ ι v b = ι.val v (code v b) := by
  exact (Equiv.extendSubtype_apply_of_mem
    (p := fun b : β v => code v b ∈ (symOf γ).labelsAt v)
    (q := fun c => ∃ n ∈ (symOf γ).labelsAt v, ι.val v n = c) (relabelOfAux γ ι v) b hb).trans rfl

omit [DecidableEq V] [Fintype V] [∀ v, DecidableEq (β v)] [∀ v, Nonempty (β v)] in
/-- **Every interpretation of the pattern is the query with its values permuted.** -/
theorem inst_eq_relabel (γ : List (Atom β)) (ι : Interp (symOf γ) β) :
    (symOf γ).inst ι = γ.map (relabelAtom (relabelOf γ ι)) := by
  change (γ.map symAtom).map (SAtom.inst ι.val) = _
  rw [List.map_map]
  refine List.map_congr_left fun a ha => ?_
  simp only [Function.comp, SAtom.inst, symAtom, relabelAtom]
  rw [relabelOf_apply ι (code_val_mem ha)]
  congr 1
  funext u
  simp only [instSub, relabelI]
  cases hx : a.x u with
  | none => rfl
  | some b => simp [relabelOf_apply ι (code_sub_mem ha hx)]

/-- **The symbolic form is the fixed-value form.** For a query with fixed values, its
symbolic pattern is identifiable (for every interpretation) exactly when the query itself
is identifiable. -/
theorem ctfIdentifiable_symOf_iff (U : Finset V) (γ : List (Atom β)) :
    CtfIdentifiable G U β (symOf γ) ↔ CtfIdentifiableVal G U β γ := by
  constructor
  · intro h M₁ M₂ hA hp
    have := h (interpBack γ) M₁ M₂ hA hp
    rwa [inst_interpBack] at this
  · intro h ι M₁ M₂ hA hp
    rw [inst_eq_relabel γ ι]
    exact ctfIdentifiableVal_relabel (relabelOf γ ι) h M₁ M₂ hA hp

end PearlDoCalculus.Ctf
