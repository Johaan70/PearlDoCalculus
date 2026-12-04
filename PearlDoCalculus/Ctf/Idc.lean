/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.Ctf.Twin
public import PearlDoCalculus.Ctf.Check
public import PearlDoCalculus.Computable.DSep

/-!
# IDC\*, repaired, and its soundness (phase 4, unit M11)

SP08's IDC\* (Fig. 12) for conditional queries `P(γ | δ)`, with the repair of the suspected
erratum G4 in line 4 (`docs/design-phase4.md`, item 4).

**Line 4, repaired** (`test4`, `step4`). The event `y_t ∈ δ`, with copy `c = Y_t`, moves
into the subscripts when:
* `c` is not a copy of γ;
* the copies of γ and `c` are d-separated by the other copies of δ, in the twin graph of
  `Ctf/Twin` without the edges out of `c`.

The second condition carries the repair's conditioning set. A moved event leaves δ. Every
event of γ and δ whose copy has `c` as its `Y`-copy gets `Y := y` in its subscript
(`moveAtom`, `Desc`); for δ this is the repair's second part.

**IDC\*** (`idcStarN`, `idcStar`) runs line 3 (the query is `0`) and line 4 as long as an
event moves, and then line 5. Line 5 asks the check (`Ctf/Check`) for both `γ ∧ δ` and
`δ`.

**Soundness** (`idcStar_sound`): if IDC\* succeeds, `P(γ | δ)` is identifiable from P\*.
That is, any two models that agree on P\* (`CtfIdentifiableCond`) give it the same value,
whenever both give `δ` a positive probability. One step of line 4 keeps the conditional
probability (`ratio_step`) and keeps `δ` possible. The proof is the twin model's rule 2
(`twin_rule2`), read on the events through their copies (`holds_iff_copies`,
`holds_move_iff`).

**Main results.** `copyOf`, `SQuery.copies`, `moveAtom`, `step4`, `test4`, `idcStarN`,
`idcStar`, `CtfIdentifiableCond`, `holds_iff_copies`, `holds_move_iff`, `ratio_step`,
`idcStar_sound`.
-/

@[expose] public section

open PearlDoCalculus DAG DAG.CausalModel DoCalculus
open scoped ENNReal

namespace PearlDoCalculus.Ctf

variable {V : Type} [DecidableEq V] [Fintype V]

/-! ## Probabilities of events -/

section Pr

variable {G : DAG V} {α : V → Type} [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)]

theorem pr_mono (M : SCM G α) {E F : Profile G α → Prop} (h : ∀ r, E r → F r) :
    pr M E ≤ pr M F := by
  classical
  rw [pr_eq_sum, pr_eq_sum]
  refine Finset.sum_le_sum fun r _ => ?_
  by_cases hE : E r
  · rw [if_pos hE, if_pos (h r hE)]
  · rw [if_neg hE]
    exact bot_le

theorem pr_le_one (M : SCM G α) (E : Profile G α → Prop) : pr M E ≤ 1 := by
  classical
  calc pr M E ≤ pr M (fun _ => True) := pr_mono M fun _ _ => trivial
    _ = 1 := by rw [pr_eq_sum]; simpa using sum_weight M

end Pr

/-! ## Copies of events, and line 4 -/

section Defs

variable (G : DAG V) (U : Finset V)

/-- **The copy of an event**: its vertex, under its subscript minimized. -/
def copyOf (a : SAtom V) : V × SInterv V := (a.v, minimize G a.sub a.v)

/-- **The copies of a query**: those of its events that do not set their own vertex. -/
def SQuery.copies (q : SQuery V) : Finset (V × SInterv V) :=
  ((q.filter fun a => a.sub a.v = none).map (copyOf G)).toFinset

/-- **An event moved below `Y_t`**: when `Y_t` is its copy's `Y`-copy, its subscript gets
`Y := y`. -/
def moveAtom (Y : V) (t : SInterv V) (y : ℕ) (a : SAtom V) : SAtom V :=
  if a.sub a.v = none ∧ Desc (G := G) Y t (copyOf G a) then
    ⟨a.v, Function.update a.sub Y (some y), a.val⟩
  else a

/-- The events of δ without the copy `c`. -/
def dropC (δ : SQuery V) (c : V × SInterv V) : SQuery V :=
  δ.filter fun a => ¬ (a.sub a.v = none ∧ copyOf G a = c)

/-- **Line 4's step on the event `e` of δ**: drop the events of δ with `e`'s copy, and move
the events of γ and δ below it. -/
def step4 (γ δ : SQuery V) (e : SAtom V) : SQuery V × SQuery V :=
  (γ.map (moveAtom G (copyOf G e).1 (copyOf G e).2 e.val),
    (dropC G δ (copyOf G e)).map (moveAtom G (copyOf G e).1 (copyOf G e).2 e.val))

/-- The copies of a set, as elements of `K`. -/
def subSet (K S : Finset (V × SInterv V)) : Finset {k // k ∈ K} :=
  K.attach.filter fun k => k.1 ∈ S

/-- **Line 4's test, repaired**, for the event `e` of δ. `e` does not set its own vertex,
its copy `c` is not a copy of γ, and the copies of γ are d-separated from `c` by the other
copies of δ, in the twin graph without the edges out of `c`. -/
def test4 (γ δ : SQuery V) (e : SAtom V) : Bool :=
  if hc : copyOf G e ∈ vars G U (γ ++ δ) then
    decide (e.sub e.v = none) && decide (copyOf G e ∉ γ.copies G) &&
      Computable.dsepSetB (cutOut (twinG G U (vars G U (γ ++ δ))) {.inl ⟨_, hc⟩})
        (tSet (subSet (vars G U (γ ++ δ)) ((δ.copies G).erase (copyOf G e))))
        (tSet (subSet (vars G U (γ ++ δ)) (γ.copies G \ (δ.copies G).erase (copyOf G e))))
        {.inl ⟨_, hc⟩}
  else false

/-- **IDC\*, repaired**, with fuel: line 3, then line 4 while an event moves, then line 5
(the check, for `γ ∧ δ` and for `δ`). -/
def idcStarN : ℕ → SQuery V → SQuery V → Bool
  | 0, γ, δ => ctfCheck G U (γ ++ δ) && ctfCheck G U δ
  | n + 1, γ, δ =>
    zeroQ G U (γ ++ δ) ||
      match δ.find? (test4 G U γ δ) with
      | some e => idcStarN n (step4 G γ δ e).1 (step4 G γ δ e).2
      | none => ctfCheck G U (γ ++ δ) && ctfCheck G U δ

/-- **IDC\*, repaired**: every step of line 4 removes an event of δ. -/
def idcStar (γ δ : SQuery V) : Bool := idcStarN G U δ.length γ δ

end Defs

/-- A query, interpreted by a function on labels. -/
def SQuery.instF {α : V → Type} (q : SQuery V) (f : ∀ v, ℕ → α v) : List (Atom α) :=
  q.map (SAtom.inst f)

/-- **Conditional counterfactual identifiability from P\***: any two models that agree on
P\*, the first with a positive observed law, give `P(γ | δ)` the same value, whenever both
give `δ` a positive probability. -/
def CtfIdentifiableCond (G : DAG V) (U : Finset V) (β : V → Type) [∀ v, Fintype (β v)]
    [∀ v, DecidableEq (β v)] (γ δ : SQuery V) : Prop :=
  ∀ ι : Interp (γ ++ δ) β, ∀ M₁ M₂ : SCM G β, AgreeStar U M₁ M₂ →
    (∀ a, M₁.toCM.marginal Uᶜ a ≠ 0) →
    prob M₁ (δ.instF ι.val) ≠ 0 → prob M₂ (δ.instF ι.val) ≠ 0 →
    prob M₁ ((γ ++ δ).instF ι.val) / prob M₁ (δ.instF ι.val) =
      prob M₂ ((γ ++ δ).instF ι.val) / prob M₂ (δ.instF ι.val)

/-! ## Events through their copies -/

section Copies

variable {G : DAG V} {α : V → Type}

variable (G) in
/-- An event has the copy `k` (and does not set its own vertex). -/
def pOf (k : V × SInterv V) (a : SAtom V) : Bool := decide (a.sub a.v = none ∧ copyOf G a = k)

variable (G) in
/-- The label of a copy in a list of events: the value of the first event with that copy. -/
def valOf (L : SQuery V) (k : V × SInterv V) : ℕ := ((L.find? (pOf G k)).map SAtom.val).getD 0

variable (G) in
/-- The value of a copy in a list of events, interpreted. -/
def gOf (L : SQuery V) (f : ∀ v, ℕ → α v) (k : V × SInterv V) : α k.1 := f k.1 (valOf G L k)

variable (G) in
/-- **The part of an event list that does not depend on the unit**: its events that set their
own vertex hold, and its other events have the values of their copies in `L`. -/
def CopyOK (L q : SQuery V) (f : ∀ v, ℕ → α v) : Prop :=
  (∀ a ∈ q, ∀ n, a.sub a.v = some n → f a.v n = f a.v a.val) ∧
    ∀ a ∈ q, a.sub a.v = none → f a.v a.val = gOf G L f (copyOf G a)

variable (G) in
/-- The first event of `L` with the copy of an event of `q` is in `q`. -/
def FirstIn (L q : SQuery V) : Prop :=
  ∀ a ∈ q, a.sub a.v = none → ∀ a', L.find? (pOf G (copyOf G a)) = some a' → a' ∈ q

theorem mem_copies {q : SQuery V} {k : V × SInterv V} :
    k ∈ q.copies G ↔ ∃ a ∈ q, a.sub a.v = none ∧ copyOf G a = k := by
  simp [SQuery.copies, and_assoc]

theorem copies_append (q q' : SQuery V) : (q ++ q').copies G = q.copies G ∪ q'.copies G := by
  ext k
  simp only [mem_copies, Finset.mem_union, List.mem_append]
  constructor
  · rintro ⟨a, ha | ha, h⟩
    exacts [Or.inl ⟨a, ha, h⟩, Or.inr ⟨a, ha, h⟩]
  · rintro (⟨a, ha, h⟩ | ⟨a, ha, h⟩)
    exacts [⟨a, Or.inl ha, h⟩, ⟨a, Or.inr ha, h⟩]

theorem mem_dropC {δ : SQuery V} {c : V × SInterv V} {a : SAtom V} :
    a ∈ dropC G δ c ↔ a ∈ δ ∧ ¬ (a.sub a.v = none ∧ copyOf G a = c) := by
  simp only [dropC, List.mem_filter, decide_eq_true_eq]

theorem copies_dropC (δ : SQuery V) (c : V × SInterv V) :
    (dropC G δ c).copies G = (δ.copies G).erase c := by
  ext k
  rw [mem_copies, Finset.mem_erase, mem_copies]
  constructor
  · rintro ⟨a, ha, hn, rfl⟩
    obtain ⟨ha, hc⟩ := mem_dropC.mp ha
    exact ⟨fun h => hc ⟨hn, h⟩, a, ha, hn, rfl⟩
  · rintro ⟨hk, a, ha, hn, rfl⟩
    exact ⟨a, mem_dropC.mpr ⟨ha, fun h => hk h.2⟩, hn, rfl⟩

omit [DecidableEq V] [Fintype V] in
theorem find_mem_left {β : Type} {l₁ l₂ : List β} {p : β → Bool} {a a' : β} (ha : a ∈ l₁)
    (hp : p a = true) (h : (l₁ ++ l₂).find? p = some a') : a' ∈ l₁ := by
  rw [List.find?_append] at h
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨a, ha, hp⟩)
  rw [hb] at h
  simp only [Option.some_or, Option.some.injEq] at h
  subst h
  exact List.mem_of_find?_eq_some hb

theorem valOf_spec {L : SQuery V} {a : SAtom V} (ha : a ∈ L) (hn : a.sub a.v = none) :
    ∃ a', L.find? (pOf G (copyOf G a)) = some a' ∧ a'.sub a'.v = none ∧
      copyOf G a' = copyOf G a ∧ valOf G L (copyOf G a) = a'.val := by
  have hs : (L.find? (pOf G (copyOf G a))).isSome :=
    List.find?_isSome.mpr ⟨a, ha, by simp [pOf, hn]⟩
  obtain ⟨a', ha'⟩ := Option.isSome_iff_exists.mp hs
  have h1 := List.find?_some ha'
  simp only [pOf, decide_eq_true_eq] at h1
  exact ⟨a', ha', h1.1, h1.2, by simp [valOf, ha']⟩

theorem copy_transport {a a' : SAtom V} (h : copyOf G a' = copyOf G a)
    (E : ∀ k : V × SInterv V, α k.1) (f : ∀ v, ℕ → α v)
    (h' : E (copyOf G a') = f a'.v a'.val) : E (copyOf G a) = f a.v a'.val := by
  obtain ⟨v', s', n'⟩ := a'
  obtain ⟨v, s, n⟩ := a
  simp only [copyOf, Prod.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  simp only [copyOf] at h' ⊢
  rw [← h]
  exact h'

/-- **Events through their copies**, for any values `E` of the copies. -/
theorem copies_iff {L q : SQuery V} (f : ∀ v, ℕ → α v) (hqL : ∀ a ∈ q, a ∈ L)
    (hF : FirstIn G L q) (E : ∀ k : V × SInterv V, α k.1) :
    ((∀ a ∈ q, ∀ n, a.sub a.v = some n → f a.v n = f a.v a.val) ∧
      ∀ a ∈ q, a.sub a.v = none → E (copyOf G a) = f a.v a.val) ↔
    CopyOK G L q f ∧ ∀ k ∈ q.copies G, E k = gOf G L f k := by
  constructor
  · rintro ⟨h1, h2⟩
    have hC : ∀ a ∈ q, a.sub a.v = none → f a.v a.val = gOf G L f (copyOf G a) := by
      intro a ha hn
      obtain ⟨a', hf, hn', hc, hv⟩ := valOf_spec (hqL a ha) hn
      have h3 := copy_transport hc E f (h2 a' (hF a ha hn a' hf) hn')
      rw [← h2 a ha hn, h3]
      show f a.v a'.val = f a.v (valOf G L (copyOf G a))
      rw [hv]
    refine ⟨⟨h1, hC⟩, fun k hk => ?_⟩
    obtain ⟨a, ha, hn, rfl⟩ := mem_copies.mp hk
    rw [h2 a ha hn]
    exact hC a ha hn
  · rintro ⟨⟨h1, hC⟩, h2⟩
    refine ⟨h1, fun a ha hn => ?_⟩
    rw [h2 _ (mem_copies.mpr ⟨a, ha, hn, rfl⟩)]
    exact (hC a ha hn).symm

theorem copyOK_mono {L q q' : SQuery V} {f : ∀ v, ℕ → α v} (h : CopyOK G L q f)
    (hs : ∀ a ∈ q', a ∈ q) : CopyOK G L q' f :=
  ⟨fun a ha => h.1 a (hs a ha), fun a ha => h.2 a (hs a ha)⟩

theorem copyOK_append {L q q' : SQuery V} {f : ∀ v, ℕ → α v} :
    CopyOK G L (q ++ q') f ↔ CopyOK G L q f ∧ CopyOK G L q' f := by
  constructor
  · intro h
    exact ⟨copyOK_mono h fun a ha => List.mem_append_left _ ha,
      copyOK_mono h fun a ha => List.mem_append_right _ ha⟩
  · rintro ⟨h, h'⟩
    refine ⟨fun a ha => ?_, fun a ha => ?_⟩ <;> rcases List.mem_append.mp ha with ha | ha
    exacts [h.1 a ha, h'.1 a ha, h.2 a ha, h'.2 a ha]

theorem holds_instF_iff (q : SQuery V) (f : ∀ v, ℕ → α v) (r : Profile G α) :
    Holds r (q.instF f) ↔ ∀ a ∈ q, eval r (instSub f a.sub) a.v = f a.v a.val := by
  simp [Holds, SQuery.instF, SAtom.inst]

theorem eval_atom_iff (r : Profile G α) (f : ∀ v, ℕ → α v) (a : SAtom V) :
    eval r (instSub f a.sub) a.v = f a.v a.val ↔
      (∀ n, a.sub a.v = some n → f a.v n = f a.v a.val) ∧
        (a.sub a.v = none →
          eval r (instSub f (copyOf G a).2) (copyOf G a).1 = f a.v a.val) := by
  cases hn : a.sub a.v with
  | some n =>
    rw [eval_of_some r (show instSub f a.sub a.v = some (f a.v n) by simp [instSub, hn])]
    simp
  | none =>
    rw [show eval r (instSub f (copyOf G a).2) (copyOf G a).1 = eval r (instSub f a.sub) a.v
      from eval_instSub_minimize r f a.sub a.v]
    simp only [reduceCtorEq, false_implies, implies_true, true_and, forall_const]
    exact Iff.rfl

/-- **An event list holds exactly when its copies take their values**, and the part that does
not depend on the unit holds. -/
theorem holds_iff_copies {L q : SQuery V} (f : ∀ v, ℕ → α v) (hqL : ∀ a ∈ q, a ∈ L)
    (hF : FirstIn G L q) (r : Profile G α) :
    Holds r (q.instF f) ↔
      CopyOK G L q f ∧ ∀ k ∈ q.copies G, eval r (instSub f k.2) k.1 = gOf G L f k := by
  refine (holds_instF_iff q f r).trans (Iff.trans ?_
    (copies_iff f hqL hF (fun k => eval r (instSub f k.2) k.1)))
  constructor
  · intro h
    exact ⟨fun a ha => ((eval_atom_iff r f a).mp (h a ha)).1,
      fun a ha => ((eval_atom_iff r f a).mp (h a ha)).2⟩
  · rintro ⟨h1, h2⟩ a ha
    exact (eval_atom_iff r f a).mpr ⟨h1 a ha, h2 a ha⟩

end Copies

/-! ## Moved events -/

section Move

variable {G : DAG V} {α : V → Type} {Y : V} {t : SInterv V} {y : ℕ}

omit [Fintype V] in
theorem instSub_update (f : ∀ v, ℕ → α v) (s : SInterv V) (Y : V) (y : ℕ) :
    instSub f (Function.update s Y (some y)) = Function.update (instSub f s) Y (some (f Y y)) := by
  funext u
  by_cases hu : u = Y
  · subst hu
    simp [instSub]
  · simp [instSub, Function.update_of_ne hu]

/-- Below an intervention on `Y`, the interventions outside the ancestors of `v` do not
matter. -/
theorem eval_update_minimize (r : Profile G α) (x : Interv α) (Y v : V) (b : α Y) :
    eval r (Function.update x Y (some b)) v =
      eval r (Function.update (minimize G x v) Y (some b)) v := by
  refine eval_local_cut r (fun u => u ∈ ancCut G (Interv.dom (Function.update x Y (some b))) v)
    (fun u hu hxu p hp => ancCut_closed hu (fun h => Interv.mem_dom.mp h hxu) hp)
    (fun u hu => ?_) v (mem_ancCut_self _ _)
  by_cases huY : u = Y
  · subst huY
    rw [Function.update_self, Function.update_self]
  · rw [Function.update_of_ne huY, Function.update_of_ne huY, minimize_apply]
    by_cases hx : x u = none
    · rw [hx]
      split_ifs <;> rfl
    · rw [if_pos]
      refine ancCut_anti (fun w hw => ?_) v hu
      rw [Interv.mem_dom] at hw ⊢
      by_cases hwY : w = Y
      · subst hwY
        rw [Function.update_self]
        simp
      · rw [Function.update_of_ne hwY]
        exact hw

theorem moveAtom_v (a : SAtom V) : (moveAtom G Y t y a).v = a.v := by
  unfold moveAtom
  split_ifs <;> rfl

theorem moveAtom_val (a : SAtom V) : (moveAtom G Y t y a).val = a.val := by
  unfold moveAtom
  split_ifs <;> rfl

theorem moveAtom_of_ne {a : SAtom V} (h : a.sub a.v ≠ none) : moveAtom G Y t y a = a := by
  unfold moveAtom
  rw [if_neg fun h' => h h'.1]

/-- **A moved event is its copy under `do(Y_t = y)`.** -/
theorem eval_moveAtom (r : Profile G α) (f : ∀ v, ℕ → α v) {a : SAtom V}
    (hn : a.sub a.v = none) :
    eval r (instSub f (moveAtom G Y t y a).sub) a.v =
      eval r (xOf G f Y t (some (f Y y)) (copyOf G a)) a.v := by
  unfold moveAtom xOf
  by_cases hD : Desc (G := G) Y t (copyOf G a)
  · rw [if_pos ⟨hn, hD⟩, if_pos hD]
    dsimp only [copyOf]
    rw [instSub_update, eval_update_minimize r _ Y a.v, minimize_instSub]
  · rw [if_neg fun h => hD h.2, if_neg hD]
    exact (eval_instSub_minimize r f a.sub a.v).symm

theorem eval_move_iff (r : Profile G α) (f : ∀ v, ℕ → α v) (a : SAtom V) :
    eval r (instSub f (moveAtom G Y t y a).sub) (moveAtom G Y t y a).v =
        f (moveAtom G Y t y a).v (moveAtom G Y t y a).val ↔
      (∀ n, a.sub a.v = some n → f a.v n = f a.v a.val) ∧
        (a.sub a.v = none →
          eval r (xOf G f Y t (some (f Y y)) (copyOf G a)) (copyOf G a).1 = f a.v a.val) := by
  cases hn : a.sub a.v with
  | some n =>
    rw [moveAtom_of_ne (by simp [hn]),
      eval_of_some r (show instSub f a.sub a.v = some (f a.v n) by simp [instSub, hn])]
    simp
  | none =>
    rw [moveAtom_v, moveAtom_val, eval_moveAtom r f hn]
    simp
    rfl

/-- **A moved event list holds exactly when its copies take their values under
`do(Y_t = y)`.** -/
theorem holds_move_iff {L q : SQuery V} (f : ∀ v, ℕ → α v) (hqL : ∀ a ∈ q, a ∈ L)
    (hF : FirstIn G L q) (Y : V) (t : SInterv V) (y : ℕ) (r : Profile G α) :
    Holds r (SQuery.instF (q.map (moveAtom G Y t y)) f) ↔
      CopyOK G L q f ∧
        ∀ k ∈ q.copies G, eval r (xOf G f Y t (some (f Y y)) k) k.1 = gOf G L f k := by
  refine (holds_instF_iff _ f r).trans ((List.forall_mem_map).trans (Iff.trans ?_
    (copies_iff f hqL hF (fun k => eval r (xOf G f Y t (some (f Y y)) k) k.1))))
  constructor
  · intro h
    exact ⟨fun a ha => ((eval_move_iff r f a).mp (h a ha)).1,
      fun a ha => ((eval_move_iff r f a).mp (h a ha)).2⟩
  · rintro ⟨h1, h2⟩ a ha
    exact (eval_move_iff r f a).mpr ⟨h1 a ha, h2 a ha⟩

/-- **Composition**: where `Y_t = b`, the copies under `do(Y_t = b)` keep their values. -/
theorem eval_xOf_of_eval (f : ∀ v, ℕ → α v) {r : Profile G α} {b : α Y}
    (hb : eval r (instSub f t) Y = b) (k : V × SInterv V) :
    eval r (xOf G f Y t (some b) k) k.1 = eval r (instSub f k.2) k.1 := by
  unfold xOf
  split_ifs with hD
  · have h' : eval r (instSub f k.2) Y = b := by
      rw [← eval_instSub_minimize r f k.2 Y, hD.2.2]
      exact hb
    exact congrFun (composition_single r _ h') k.1
  · rfl

end Move

/-! ## One step of line 4 -/

section Step

variable {G : DAG V} {U : Finset V}

theorem mem_subSet {K S : Finset (V × SInterv V)} {k : {k // k ∈ K}} :
    k ∈ subSet K S ↔ k.1 ∈ S := by
  simp [subSet]

omit [DecidableEq V] [Fintype V] in
theorem forall_copies_iff {K S : Finset (V × SInterv V)} (hS : S ⊆ K) {Q : {k // k ∈ K} → Prop}
    (hQ : ∀ k, Q k ↔ k.1 ∈ S) (P : V × SInterv V → Prop) :
    (∀ k ∈ S, P k) ↔ ∀ k : {k // k ∈ K}, Q k → P k.1 :=
  ⟨fun h k hk => h _ ((hQ k).mp hk), fun h k hk => h ⟨k, hS hk⟩ ((hQ _).mpr hk)⟩

theorem copies_subset_vars {q : SQuery V} (hq : q.Observed U) : q.copies G ⊆ vars G U q := by
  intro k hk
  obtain ⟨a, ha, hn, rfl⟩ := mem_copies.mp hk
  exact qvars_mem_vars hq (x := (a.v, minimize G a.sub a.v, a.val)) (mem_qvars.mpr ⟨a, ha, hn, rfl⟩)

/-- **The check's variables carry a twin model.** -/
theorem twinOK_vars {q : SQuery V} (hq : q.Observed U) : TwinOK G U (vars G U q) where
  obs := by
    rintro ⟨W, s⟩ hk
    exact (vars_props hq hk).1
  obsSub := by
    rintro ⟨W, s⟩ hk
    exact (vars_props hq hk).2.1
  unset := by
    rintro ⟨W, s⟩ hk
    exact (vars_props hq hk).2.2
  min := by
    rintro ⟨W, s⟩ hk
    obtain ⟨x, -, -, -, -, rfl⟩ := mem_vars.mp hk
    exact minimize_idem _ _
  closed := by
    rintro ⟨W, s⟩ hk P hP hPU hsP
    obtain ⟨x, hx, h1, -, h3, rfl⟩ := mem_vars.mp hk
    have hWX : W ∉ x.2.1.dom := fun h => Interv.mem_dom.mp h h3
    have hPW : P ∈ ancCut G x.2.1.dom W := ancCut_closed (mem_ancCut_self _ _) hWX hP
    have hxP : x.2.1 P = none := by
      have h := hsP
      dsimp only at h
      rwa [minimize_apply, if_pos hPW] at h
    show (P, minimize G (minimize G x.2.1 W) P) ∈ vars G U q
    rw [minimize_minimize hPW]
    exact mem_vars.mpr ⟨x, hx, ancCut_subset_of_mem h1 hPW, hPU, hxP, rfl⟩

theorem pr_const_and {α : V → Type} [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)]
    (M : SCM G α) (C : Prop) [Decidable C] (E : Profile G α → Prop) :
    pr M (fun r => C ∧ E r) = if C then pr M E else 0 := by
  by_cases hC : C
  · rw [if_pos hC]
    exact pr_congr M fun r => and_iff_right hC
  · rw [if_neg hC, pr_eq_sum]
    simp [hC]

variable {α : V → Type} [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)]
  (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u)

include hroot in
/-- **One step of line 4 keeps the conditional probability**, and keeps `δ` possible. -/
theorem ratio_step {γ δ : SQuery V} (hq : (γ ++ δ).Observed U) {e : SAtom V} (he : e ∈ δ)
    (h : test4 G U γ δ e = true) (M : SCM G α) (f : ∀ v, ℕ → α v)
    (hδ : prob M (δ.instF f) ≠ 0) :
    prob M ((step4 G γ δ e).2.instF f) ≠ 0 ∧
      prob M ((γ ++ δ).instF f) / prob M (δ.instF f) =
        prob M (((step4 G γ δ e).1 ++ (step4 G γ δ e).2).instF f) /
          prob M ((step4 G γ δ e).2.instF f) := by
  classical
  have : ∀ v, Nonempty (α v) := M.nonempty
  by_cases hc : copyOf G e ∈ vars G U (γ ++ δ)
  swap
  · simp [test4, hc] at h
  rw [test4, dif_pos hc] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hen, hcγ⟩, hd⟩ := h
  rw [Computable.dsepSetB_iff] at hd
  have hstep : (step4 G γ δ e).1 ++ (step4 G γ δ e).2 =
      (γ ++ dropC G δ (copyOf G e)).map (moveAtom G (copyOf G e).1 (copyOf G e).2 e.val) := by
    rw [List.map_append]
    rfl
  rw [hstep, show (step4 G γ δ e).2 =
    (dropC G δ (copyOf G e)).map (moveAtom G (copyOf G e).1 (copyOf G e).2 e.val) from rfl]
  set K := vars G U (γ ++ δ) with hK
  set c := copyOf G e with hcdef
  set Bs := (δ.copies G).erase c with hBs
  set A := subSet K (γ.copies G \ Bs) with hA
  set B := subSet K Bs with hB
  set g : ∀ k : {k // k ∈ K}, α k.1.1 := fun k => gOf G (δ ++ γ) f k.1 with hg
  set c' : {k // k ∈ K} := ⟨c, hc⟩ with hc'
  -- the copies
  have hcδ : c ∈ δ.copies G := mem_copies.mpr ⟨e, he, hen, rfl⟩
  have hsub : (γ ++ δ).copies G ⊆ K := copies_subset_vars hq
  have hsub3 : (γ ++ dropC G δ c).copies G ⊆ K := by
    intro k hk
    apply hsub
    rw [copies_append, Finset.mem_union, copies_dropC] at hk
    rw [copies_append, Finset.mem_union]
    rcases hk with hk | hk
    exacts [Or.inl hk, Or.inr (Finset.mem_of_mem_erase hk)]
  have hsub2 : δ.copies G ⊆ K := fun k hk =>
    hsub (by rw [copies_append]; exact Finset.mem_union_right _ hk)
  have hsub4 : (dropC G δ c).copies G ⊆ K := fun k hk =>
    hsub2 (by rw [copies_dropC] at hk; exact Finset.mem_of_mem_erase hk)
  have hQ1 : ∀ k : {k // k ∈ K}, (k ∈ A ∨ k = c' ∨ k ∈ B) ↔ k.1 ∈ (γ ++ δ).copies G := by
    intro k
    rw [copies_append, Finset.mem_union, hA, hB, mem_subSet, mem_subSet, hc', Subtype.ext_iff,
      hBs]
    simp only [Finset.mem_sdiff, Finset.mem_erase]
    by_cases hk : k.1 = c
    · simp [hk, hcδ]
    · simp only [hk]
      tauto
  have hQ2 : ∀ k : {k // k ∈ K}, (k = c' ∨ k ∈ B) ↔ k.1 ∈ δ.copies G := by
    intro k
    rw [hB, mem_subSet, hc', Subtype.ext_iff, hBs, Finset.mem_erase]
    by_cases hk : k.1 = c
    · simp [hk, hcδ]
    · simp [hk]
  have hQ3 : ∀ k : {k // k ∈ K}, (k ∈ A ∨ k ∈ B) ↔ k.1 ∈ (γ ++ dropC G δ c).copies G := by
    intro k
    rw [copies_append, Finset.mem_union, copies_dropC, hA, hB, mem_subSet, mem_subSet, ← hBs,
      Finset.mem_sdiff]
    tauto
  have hQ4 : ∀ k : {k // k ∈ K}, k ∈ B ↔ k.1 ∈ (dropC G δ c).copies G := by
    intro k
    rw [hB, mem_subSet, copies_dropC]
  -- the first events
  have hqL1 : ∀ a ∈ γ ++ δ, a ∈ δ ++ γ := fun a ha => by
    simp only [List.mem_append] at ha ⊢
    tauto
  have hqL2 : ∀ a ∈ δ, a ∈ δ ++ γ := fun a ha => List.mem_append_left _ ha
  have hqL4 : ∀ a ∈ dropC G δ c, a ∈ δ ++ γ := fun a ha => hqL2 a (mem_dropC.mp ha).1
  have hqL3 : ∀ a ∈ γ ++ dropC G δ c, a ∈ δ ++ γ := fun a ha => by
    rcases List.mem_append.mp ha with ha | ha
    exacts [List.mem_append_right _ ha, hqL4 a ha]
  have hF1 : FirstIn G (δ ++ γ) (γ ++ δ) := fun _ _ _ a' hf => by
    have := List.mem_of_find?_eq_some hf
    simp only [List.mem_append] at this ⊢
    tauto
  have hF2 : FirstIn G (δ ++ γ) δ := fun a ha hn a' hf =>
    find_mem_left ha (by simp [pOf, hn]) hf
  have hF3 : FirstIn G (δ ++ γ) (γ ++ dropC G δ c) := by
    intro a ha hn a' hf
    have hp := List.find?_some hf
    simp only [pOf, decide_eq_true_eq] at hp
    have hac : copyOf G a ≠ c := by
      rcases List.mem_append.mp ha with ha | ha
      · intro h
        exact hcγ (h ▸ mem_copies.mpr ⟨a, ha, hn, rfl⟩)
      · exact fun h => (mem_dropC.mp ha).2 ⟨hn, h⟩
    rcases List.mem_append.mp (List.mem_of_find?_eq_some hf) with h' | h'
    · exact List.mem_append_right _ (mem_dropC.mpr ⟨h', fun h => hac (hp.2.symm.trans h.2)⟩)
    · exact List.mem_append_left _ h'
  have hF4 : FirstIn G (δ ++ γ) (dropC G δ c) := by
    intro a ha hn a' hf
    have ha' := mem_dropC.mp ha
    have hp := List.find?_some hf
    simp only [pOf, decide_eq_true_eq] at hp
    have h' := find_mem_left ha'.1 (by simp [pOf, hn]) hf
    exact mem_dropC.mpr ⟨h', fun h => ha'.2 ⟨hn, hp.2.symm.trans h.2⟩⟩
  -- the part that does not depend on the unit
  have Cδ : CopyOK G (δ ++ γ) δ f := by
    by_contra hC
    apply hδ
    rw [prob_eq_pr, pr_congr M fun r => holds_iff_copies f hqL2 hF2 r, pr_const_and, if_neg hC]
  have Cdf : CopyOK G (δ ++ γ) (dropC G δ c) f := copyOK_mono Cδ fun a ha => (mem_dropC.mp ha).1
  have hiff : CopyOK G (δ ++ γ) (γ ++ δ) f ↔ CopyOK G (δ ++ γ) (γ ++ dropC G δ c) f := by
    rw [copyOK_append, copyOK_append]
    exact ⟨fun h => ⟨h.1, Cdf⟩, fun h => ⟨h.1, Cδ⟩⟩
  have hval : f c.1 e.val = g c' := Cδ.2 e he hen
  -- the four probabilities
  have p1 : prob M ((γ ++ δ).instF f) = if CopyOK G (δ ++ γ) (γ ++ δ) f then
      pr M (fun r => ∀ k : {k // k ∈ K}, (k ∈ A ∨ k = c' ∨ k ∈ B) →
        eval r (instSub f k.1.2) k.1.1 = g k) else 0 := by
    rw [prob_eq_pr, ← pr_const_and]
    exact pr_congr M fun r => (holds_iff_copies f hqL1 hF1 r).trans
      (and_congr_right fun _ => forall_copies_iff hsub hQ1 _)
  have p2 : prob M (δ.instF f) = pr M (fun r => ∀ k : {k // k ∈ K}, (k = c' ∨ k ∈ B) →
      eval r (instSub f k.1.2) k.1.1 = g k) := by
    rw [prob_eq_pr]
    exact pr_congr M fun r => (holds_iff_copies f hqL2 hF2 r).trans
      ((and_iff_right Cδ).trans (forall_copies_iff hsub2 hQ2 _))
  have p3 : prob M (SQuery.instF ((γ ++ dropC G δ c).map (moveAtom G c.1 c.2 e.val)) f) =
      if CopyOK G (δ ++ γ) (γ ++ dropC G δ c) f then
        pr M (fun r => ∀ k : {k // k ∈ K}, (k ∈ A ∨ k ∈ B) →
          eval r (xOf G f c.1 c.2 (some (g c')) k.1) k.1.1 = g k) else 0 := by
    rw [prob_eq_pr, ← pr_const_and]
    refine pr_congr M fun r => (holds_move_iff f hqL3 hF3 c.1 c.2 e.val r).trans
      (and_congr_right fun _ => ?_)
    rw [hval]
    exact forall_copies_iff hsub3 hQ3 _
  have p4 : prob M (SQuery.instF ((dropC G δ c).map (moveAtom G c.1 c.2 e.val)) f) =
      pr M (fun r => ∀ k ∈ B, eval r (xOf G f c.1 c.2 (some (g c')) k.1) k.1.1 = g k) := by
    rw [prob_eq_pr]
    refine pr_congr M fun r => (holds_move_iff f hqL4 hF4 c.1 c.2 e.val r).trans ?_
    rw [and_iff_right Cdf, hval]
    exact forall_copies_iff hsub4 hQ4 _
  -- rule 2 in the twin model
  have hAB : Disjoint A B := Finset.disjoint_left.mpr fun k hkA hkB => by
    rw [hA, mem_subSet, Finset.mem_sdiff] at hkA
    rw [hB, mem_subSet] at hkB
    exact hkA.2 hkB
  have hcA : c' ∉ A := by
    rw [hA, mem_subSet, Finset.mem_sdiff]
    exact fun h => hcγ h.1
  have hcB : c' ∉ B := by
    rw [hB, mem_subSet, hBs]
    exact Finset.notMem_erase _ _
  have h2 : pr M (fun r => ∀ k : {k // k ∈ K}, (k ∈ A ∨ k = c' ∨ k ∈ B) →
        eval r (instSub f k.1.2) k.1.1 = g k) *
      pr M (fun r => ∀ k ∈ B, eval r (xOf G f c.1 c.2 (some (g c')) k.1) k.1.1 = g k) =
      pr M (fun r => ∀ k : {k // k ∈ K}, (k ∈ A ∨ k ∈ B) →
        eval r (xOf G f c.1 c.2 (some (g c')) k.1) k.1.1 = g k) *
      pr M (fun r => ∀ k : {k // k ∈ K}, (k = c' ∨ k ∈ B) →
        eval r (instSub f k.1.2) k.1.1 = g k) :=
    twin_rule2 hroot f (twinOK_vars hq) M (Y := c.1) (t := c.2) hc A B hAB hcA hcB hd g
  have hle : pr M (fun r => ∀ k : {k // k ∈ K}, (k = c' ∨ k ∈ B) →
        eval r (instSub f k.1.2) k.1.1 = g k) ≤
      pr M (fun r => ∀ k ∈ B, eval r (xOf G f c.1 c.2 (some (g c')) k.1) k.1.1 = g k) :=
    pr_mono M fun r hr k hk =>
      (eval_xOf_of_eval f (Y := c.1) (t := c.2) (hr c' (Or.inl rfl)) k.1).trans
        (hr k (Or.inr hk))
  rw [p1, p2, p3, p4]
  have hE2 := hδ
  rw [p2] at hE2
  have hE4 : pr M (fun r => ∀ k ∈ B,
      eval r (xOf G f c.1 c.2 (some (g c')) k.1) k.1.1 = g k) ≠ 0 :=
    fun h0 => hE2 (le_antisymm (hle.trans h0.le) bot_le)
  refine ⟨hE4, ?_⟩
  by_cases hC : CopyOK G (δ ++ γ) (γ ++ δ) f
  · rw [if_pos hC, if_pos (hiff.mp hC),
      ENNReal.div_eq_div_iff hE4 (ne_top_of_le_ne_top ENNReal.one_ne_top (pr_le_one M _)) hE2
        (ne_top_of_le_ne_top ENNReal.one_ne_top (pr_le_one M _)),
      mul_comm, h2, mul_comm]
  · rw [if_neg hC, if_neg fun h => hC (hiff.mpr h), ENNReal.zero_div, ENNReal.zero_div]

end Step

/-! ## Soundness -/

section Sound

variable {G : DAG V} {U : Finset V}

omit [DecidableEq V] [Fintype V] in
theorem labelsAt_mono {q q' : SQuery V} (h : ∀ a ∈ q', a ∈ q) (v : V) :
    q'.labelsAt v ⊆ q.labelsAt v :=
  fun _ ⟨a, ha, h'⟩ => ⟨a, h a ha, h'⟩

/-- An interpretation of a query, restricted to a query with fewer labels. -/
def Interp.restrict {α : V → Type} {q q' : SQuery V} (ι : Interp q α)
    (h : ∀ v, q'.labelsAt v ⊆ q.labelsAt v) : Interp q' α :=
  ⟨ι.val, fun v => (ι.inj v).mono (h v)⟩

theorem step4_append (γ δ : SQuery V) (e : SAtom V) :
    (step4 G γ δ e).1 ++ (step4 G γ δ e).2 =
      (γ ++ dropC G δ (copyOf G e)).map (moveAtom G (copyOf G e).1 (copyOf G e).2 e.val) := by
  rw [List.map_append]
  rfl

theorem step4_labels {γ δ : SQuery V} {e : SAtom V} (he : e ∈ δ) (v : V) :
    ((step4 G γ δ e).1 ++ (step4 G γ δ e).2).labelsAt v ⊆ (γ ++ δ).labelsAt v := by
  rintro n ⟨a', ha', h⟩
  rw [step4_append, List.mem_map] at ha'
  obtain ⟨a, ha, rfl⟩ := ha'
  have ha0 : a ∈ γ ++ δ := by
    rcases List.mem_append.mp ha with ha | ha
    exacts [List.mem_append_left _ ha, List.mem_append_right _ (mem_dropC.mp ha).1]
  unfold moveAtom at h
  split_ifs at h with hm
  · dsimp only at h
    rcases h with h | h
    · exact ⟨a, ha0, Or.inl h⟩
    · by_cases hv : v = (copyOf G e).1
      · subst hv
        simp only [Function.update_self, Option.some.injEq] at h
        exact ⟨e, List.mem_append_right _ he, Or.inl ⟨rfl, h⟩⟩
      · rw [Function.update_of_ne hv] at h
        exact ⟨a, ha0, Or.inr h⟩
  · exact ⟨a, ha0, h⟩

theorem step4_observed {γ δ : SQuery V} (hq : (γ ++ δ).Observed U) {e : SAtom V} (he : e ∈ δ) :
    ((step4 G γ δ e).1 ++ (step4 G γ δ e).2).Observed U := by
  intro a' ha'
  rw [step4_append, List.mem_map] at ha'
  obtain ⟨a, ha, rfl⟩ := ha'
  have ha0 : a ∈ γ ++ δ := by
    rcases List.mem_append.mp ha with ha | ha
    exacts [List.mem_append_left _ ha, List.mem_append_right _ (mem_dropC.mp ha).1]
  have hqa := hq a ha0
  have hqe := hq e (List.mem_append_right _ he)
  unfold moveAtom
  split_ifs
  · refine ⟨hqa.1, fun u hu => ?_⟩
    dsimp only
    rw [Function.update_of_ne]
    · exact hqa.2 u hu
    · rintro rfl
      exact hqe.1 hu
  · exact hqa

variable {β : V → Type} [∀ v, Fintype (β v)] [∀ v, DecidableEq (β v)]
  (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u)

include hroot in
/-- **Line 5**: if the check passes for `γ ∧ δ` and for `δ`, then `P(γ | δ)` is
identifiable. -/
theorem cond_of_check {γ δ : SQuery V} (hq : (γ ++ δ).Observed U)
    (h1 : ctfCheck G U (γ ++ δ) = true) (h2 : ctfCheck G U δ = true) :
    CtfIdentifiableCond G U β γ δ := by
  intro ι M₁ M₂ hA hpos _ _
  have hδ : ∀ a ∈ δ, a ∈ γ ++ δ := fun a ha => List.mem_append_right _ ha
  have e1 := ctfCheck_sound hroot hq h1 β ι M₁ M₂ hA hpos
  have e2 := ctfCheck_sound hroot (fun a ha => hq a (hδ a ha)) h2 β
    (ι.restrict (labelsAt_mono hδ)) M₁ M₂ hA hpos
  exact congrArg₂ (· / ·) e1 e2

include hroot in
theorem idcStarN_sound : ∀ (n : ℕ) {γ δ : SQuery V}, (γ ++ δ).Observed U →
    idcStarN G U n γ δ = true → CtfIdentifiableCond G U β γ δ
  | 0, γ, δ, hq, h => by
    simp only [idcStarN, Bool.and_eq_true] at h
    exact cond_of_check hroot hq h.1 h.2
  | n + 1, γ, δ, hq, h => by
    simp only [idcStarN, Bool.or_eq_true] at h
    rcases h with hz | h
    · intro ι M₁ M₂ _ _ _ _
      have z1 := prob_zero_of_zeroQ hroot hq ι hz M₁
      have z2 := prob_zero_of_zeroQ hroot hq ι hz M₂
      change prob M₁ ((γ ++ δ).inst ι) / _ = prob M₂ ((γ ++ δ).inst ι) / _
      rw [z1, z2, ENNReal.zero_div, ENNReal.zero_div]
    · split at h
      · rename_i e hf
        have he := List.mem_of_find?_eq_some hf
        have ht := List.find?_some hf
        have ih := idcStarN_sound n (step4_observed hq he) h
        intro ι M₁ M₂ hA hpos h1 h2
        obtain ⟨n1, r1⟩ := ratio_step hroot hq he ht M₁ ι.val h1
        obtain ⟨n2, r2⟩ := ratio_step hroot hq he ht M₂ ι.val h2
        rw [r1, r2]
        exact ih (ι.restrict (step4_labels he)) M₁ M₂ hA hpos n1 n2
      · simp only [Bool.and_eq_true] at h
        exact cond_of_check hroot hq h.1 h.2

include hroot in
/-- **Soundness of IDC\*, repaired**: if it succeeds, `P(γ | δ)` is identifiable from P\*,
for every set of values. -/
theorem idcStar_sound {γ δ : SQuery V} (hq : (γ ++ δ).Observed U)
    (h : idcStar G U γ δ = true) (β : V → Type) [∀ v, Fintype (β v)] [∀ v, DecidableEq (β v)] :
    CtfIdentifiableCond G U β γ δ :=
  idcStarN_sound hroot _ hq h

end Sound

end PearlDoCalculus.Ctf
