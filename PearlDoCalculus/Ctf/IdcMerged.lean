/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.Ctf.MergeDelta

/-!
# The amended IDC\* with make-cg's merges, and its soundness (phase 4b, unit B14)

`docs/design-phase4b.md`, section "B14". `idcStarA` (`Ctf/IdcAmended`) reads the twin graph
without make-cg's merges, and so misses two mechanisms: B11 (the merges given δ rewrite γ,
and δ drops out; `Ctf/Merge`) and B15 (the merges rewrite δ, and a part of δ drops out;
`Ctf/MergeDelta`). `idcStarM` adds one step, **M**, before line 4 in every round:

```
idcStarM(γ, δ):
  1  if zeroQ(δ):        YES
  2  γ′ := S2(γ, δ)
  3  if zeroQ(γ′ ∧ δ):   YES;   if γ′ = ∅: YES
  M  (γ″, δ″) := mergeStep(γ′, δ)
  4  if an event e of δ″ passes test4 on (γ″, δ″): move it (step4) and go to 1
  5  return ctfCheck(γ″ ∧ δ″) && ctfCheck(δ″)
```

**The step M** (`mergeStep`):
* **The merges** (`mergedN`, `forcedW`, `nodeW`): `mergedN G E n w s t` computes make-cg's
  merges given the evidence `E`, by recursion on the parents (fuel `n`): `w_s` and `w_t` are
  merged when both are forced to one label, or neither sets `w` and every parent is merged.
  A copy `w_s` is forced to `c` when `s` sets `w` to `c`, or the first event `w_{s'} = c` of
  `E` that does not set `w` has every parent merged with `w_s`'s. A true answer is a
  derivation of B13's `Merged` (`mergedN_sound`), so the merged copies are equal wherever
  `E` holds.
* **The rewrite of an event** (`rwSub`, `rwAtom`): its subscript gets, at every observed
  strict ancestor of its vertex in `G` with the subscript's incoming edges cut, the label
  the merges force there, and is then minimized. The event is rewritten only when
  `mergedN` says the two copies are merged, so `rwAtom` always gives a merged copy
  (`rwAtom_spec`).
* **In turn** (`rwSeq`): each event of a list is rewritten with the evidence made of a fixed
  list, the events already rewritten and those still to do. δ is rewritten with no fixed
  list, then γ with the rewritten δ fixed. The events are the same: δ and its rewrite hold
  on the same units (`holds_rwSeq`, by B13's `Merged.eval_eq`), and so do `γ ∧ δ` and the
  rewrite of both.
* **The split** (`readsClos`, `linkedA`): δ keeps the events linked to γ by a chain of shared
  response functions (`readsAt`, B13); the others, δb, are dropped when `γ ∧ δa` and δb read
  disjoint response functions (checked), since `P(δb)` then cancels (B15's
  `cond_eq_of_split`).

Each part keeps the conditional, so M is a `RatioStep` (`ratioStep_mergeStep`), and
soundness goes as for `idcStarA` (`idcStarM_sound`): lines 1–3 by `sound_prefix`, M and line
4 by `RatioStep.idcCond_back`, line 5 by `cond_of_check`. Every round with a move removes an
event of δ, and M never adds one, so `δ.length` rounds of fuel suffice; soundness does not
use it.

**Exactness outside the residual** (`idcStarM_exact`, v4.434): as `idcStarA_exact`, Lemma T
along S2, M and line 4, and line 5 exact on a pair that is not residual. One more hypothesis:
the joint of the line-5 pair (`line5PairM`) is not `zeroQ`, since line 3 is not run after M.

**Main results.** `nodeW`, `forcedW`, `mergedN`, `rwSub`, `rwAtom`, `rwSeq`, `readsClos`,
`linkedA`, `mergeStep`, `idcStarMN`, `idcStarM`, `mergedN_sound`, `rwAtom_spec`,
`holds_rwSeq`, `ratioStep_mergeStep`, `idcStarM_sound`, `idcStarM_sound_exo`, `line5PairM`,
`idcStarM_exact`, `idcStarM_exact_exo`.
-/

@[expose] public section

open PearlDoCalculus DAG DAG.CausalModel DoCalculus ADMG
open scoped ENNReal

namespace PearlDoCalculus.Ctf

variable {V : Type} [DecidableEq V] [Fintype V]

/-! ## The algorithm -/

section Defs

variable (G : DAG V) (U : Finset V)

/-- `w_s` and `w_t` have equal nodes, given a merge test `k` for the parents: neither
subscript sets `w`, and every parent is merged. -/
def nodeW (k : V → SInterv V → SInterv V → Bool) (w : V) (s t : SInterv V) : Bool :=
  decide (s w = none) && decide (t w = none) && decide (∀ p ∈ G.parents w, k p s t = true)

/-- **The label forced on `w_s`** given the evidence `E`: the label `s` sets at `w`, or the
value of the first event of `E` on `w`, not setting `w`, whose node is equal to `w_s`'s. -/
def forcedW (k : V → SInterv V → SInterv V → Bool) (E : SQuery V) (w : V) (s : SInterv V) :
    Option ℕ :=
  match s w with
  | some c => some c
  | none => (E.find? fun e => decide (e.v = w) && decide (e.sub w = none) &&
      nodeW G k w s e.sub).map SAtom.val

/-- **make-cg's merges** given the evidence `E`, with fuel: `w_s` and `w_t` are merged when
both are forced to one label, or their nodes are equal. -/
def mergedN (E : SQuery V) : ℕ → V → SInterv V → SInterv V → Bool
  | 0 => fun _ _ _ => false
  | n + 1 => fun w s t =>
    (match forcedW G (mergedN E n) E w s, forcedW G (mergedN E n) E w t with
      | some c, some c' => decide (c = c')
      | _, _ => false) || nodeW G (mergedN E n) w s t

/-- **The rewritten subscript** of the event `a`: at every observed strict ancestor of `a.v`
in `G` with `a.sub`'s incoming edges cut, that `a.sub` does not set, the label the merges
force; then minimized. -/
def rwSub (E : SQuery V) (a : SAtom V) : SInterv V :=
  minimize G (fun w => if a.sub w = none ∧ w ≠ a.v ∧ w ∈ ancCut G a.sub.dom a.v ∧ w ∉ U then
    forcedW G (mergedN G E (Fintype.card V)) E w a.sub else a.sub w : SInterv V) a.v

/-- **The rewritten event**, kept only when the merges say that the copies are merged. -/
def rwAtom (E : SQuery V) (a : SAtom V) : SAtom V :=
  if a.sub a.v = none ∧ mergedN G E (Fintype.card V) a.v a.sub (rwSub G U E a) = true then
    ⟨a.v, rwSub G U E a, a.val⟩
  else a

/-- **The rewrite in turn**: each event of `todo` with the evidence `fixed`, the events done
(rewritten) and those still to do. -/
def rwSeq (fixed : SQuery V) : SQuery V → SQuery V → SQuery V
  | done, [] => done
  | done, e :: rest => rwSeq fixed (done ++ [rwAtom G U (fixed ++ done ++ rest) e]) rest

/-- The response functions of `R` and of the events of δ linked to them, in `n` rounds. -/
def readsClos (δ : SQuery V) : ℕ → Finset V → Finset V
  | 0, R => R
  | n + 1, R =>
    readsClos δ n (R ∪ SQuery.reads G (δ.filter fun e => !decide (Disjoint (readsAt G e.sub e.v) R)))

/-- **The events of δ linked to γ** by a chain of shared response functions. -/
def linkedA (γ δ : SQuery V) (e : SAtom V) : Bool :=
  !decide (Disjoint (readsAt G e.sub e.v) (readsClos G δ δ.length (γ.reads G)))

/-- **The step M**: δ rewritten by the merges given δ, γ by the merges given the rewritten δ
and γ, and the events of δ not linked to γ dropped, when they read no response function of
γ and the rest of δ. -/
def mergeStep (γ δ : SQuery V) : SQuery V × SQuery V :=
  let δ₁ := rwSeq G U [] [] δ
  let γ₁ := rwSeq G U δ₁ [] γ
  if Disjoint (SQuery.reads G (γ₁ ++ δ₁.filter (linkedA G γ₁ δ₁)))
      (SQuery.reads G (δ₁.filter fun e => !linkedA G γ₁ δ₁ e)) then
    (γ₁, δ₁.filter (linkedA G γ₁ δ₁))
  else (γ₁, δ₁)

/-- **The amended IDC\* with the merges**, with fuel: lines 1–3 with S2, the step M, then line
4 while an event moves, then line 5. -/
def idcStarMN : ℕ → SQuery V → SQuery V → Bool
  | 0, γ, δ =>
    zeroQ G U δ || zeroQ G U (dropImplied G U γ δ ++ δ) || (dropImplied G U γ δ).isEmpty ||
      line5A G U (mergeStep G U (dropImplied G U γ δ) δ).1 (mergeStep G U (dropImplied G U γ δ) δ).2
  | n + 1, γ, δ =>
    zeroQ G U δ || zeroQ G U (dropImplied G U γ δ ++ δ) || (dropImplied G U γ δ).isEmpty ||
      match (mergeStep G U (dropImplied G U γ δ) δ).2.find?
          (test4 G U (mergeStep G U (dropImplied G U γ δ) δ).1
            (mergeStep G U (dropImplied G U γ δ) δ).2) with
      | some e => idcStarMN n
          (step4 G (mergeStep G U (dropImplied G U γ δ) δ).1
            (mergeStep G U (dropImplied G U γ δ) δ).2 e).1
          (step4 G (mergeStep G U (dropImplied G U γ δ) δ).1
            (mergeStep G U (dropImplied G U γ δ) δ).2 e).2
      | none => line5A G U (mergeStep G U (dropImplied G U γ δ) δ).1
          (mergeStep G U (dropImplied G U γ δ) δ).2

/-- **The amended IDC\* with the merges.** -/
def idcStarM (γ δ : SQuery V) : Bool := idcStarMN G U δ.length γ δ

/-- The pair that line 5 of `idcStarMN` receives, after M, with fuel. -/
def line5PairMN : ℕ → SQuery V → SQuery V → SQuery V × SQuery V
  | 0, γ, δ => mergeStep G U (dropImplied G U γ δ) δ
  | n + 1, γ, δ =>
    match (mergeStep G U (dropImplied G U γ δ) δ).2.find?
        (test4 G U (mergeStep G U (dropImplied G U γ δ) δ).1
          (mergeStep G U (dropImplied G U γ δ) δ).2) with
    | some e => line5PairMN n
        (step4 G (mergeStep G U (dropImplied G U γ δ) δ).1
          (mergeStep G U (dropImplied G U γ δ) δ).2 e).1
        (step4 G (mergeStep G U (dropImplied G U γ δ) δ).1
          (mergeStep G U (dropImplied G U γ δ) δ).2 e).2
    | none => mergeStep G U (dropImplied G U γ δ) δ

/-- **The pair that line 5 of `idcStarM` receives.** -/
def line5PairM (γ δ : SQuery V) : SQuery V × SQuery V := line5PairMN G U δ.length γ δ

end Defs

/-! ## The merges are derivations of `Merged` -/

section Merges

variable {G : DAG V} {E : SQuery V}

theorem nodeW_sound {k : V → SInterv V → SInterv V → Bool}
    (hk : ∀ p s t, k p s t = true → Merged G E p s t) {w : V} {s t : SInterv V}
    (h : nodeW G k w s t = true) : Merged G E w s t := by
  simp only [nodeW, Bool.and_eq_true, decide_eq_true_eq] at h
  exact .parents h.1.1 h.1.2 fun p hp => hk _ _ _ (h.2 p hp)

theorem forcedW_sound {k : V → SInterv V → SInterv V → Bool}
    (hk : ∀ p s t, k p s t = true → Merged G E p s t) {w : V} {s t : SInterv V} {c : ℕ}
    (h : forcedW G k E w s = some c) (ht : t w = some c) : Merged G E w s t := by
  unfold forcedW at h
  split at h
  · rename_i c' hs
    cases h
    exact .set hs ht
  · rename_i hs
    obtain ⟨⟨v', s', c'⟩, hf, rfl⟩ := Option.map_eq_some_iff.mp h
    have hp := List.find?_some hf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    obtain ⟨⟨rfl, -⟩, hn⟩ := hp
    exact (nodeW_sound hk hn).trans (.obs (List.mem_of_find?_eq_some hf) ht)

/-- **The merges are sound**: a true answer of `mergedN` is a derivation of `Merged`. -/
theorem mergedN_sound : ∀ (n : ℕ) {w : V} {s t : SInterv V},
    mergedN G E n w s t = true → Merged G E w s t
  | 0, _, _, _, h => absurd h (by simp [mergedN])
  | n + 1, w, s, t, h => by
    have hk : ∀ p s t, mergedN G E n p s t = true → Merged G E p s t :=
      fun _ _ _ => mergedN_sound n
    simp only [mergedN, Bool.or_eq_true] at h
    rcases h with h | h
    · split at h
      · rename_i c c' h1 h2
        have hc : c = c' := of_decide_eq_true h
        subst hc
        let x : SInterv V := fun u => if u = w then some c else none
        have hx : x w = some c := by simp [x]
        exact (forcedW_sound hk h1 hx).trans (forcedW_sound hk h2 hx).symm
      · exact absurd h (by simp)
    · exact nodeW_sound hk h

theorem forcedW_label {k : V → SInterv V → SInterv V → Bool} {w : V} {s : SInterv V} {c : ℕ}
    (h : forcedW G k E w s = some c) : s w = some c ∨ ∃ e ∈ E, e.v = w ∧ e.val = c := by
  unfold forcedW at h
  split at h
  · rename_i c' hs
    cases h
    exact .inl hs
  · obtain ⟨e, hf, rfl⟩ := Option.map_eq_some_iff.mp h
    have hp := List.find?_some hf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    exact .inr ⟨e, List.mem_of_find?_eq_some hf, hp.1.1, rfl⟩

variable {U : Finset V}

/-- **The rewritten event** is on the same vertex, with the same value, at a merged copy. -/
theorem rwAtom_spec (a : SAtom V) :
    (rwAtom G U E a).v = a.v ∧ (rwAtom G U E a).val = a.val ∧
      Merged G E a.v a.sub (rwAtom G U E a).sub := by
  unfold rwAtom
  split_ifs with h
  · exact ⟨rfl, rfl, mergedN_sound _ h.2⟩
  · exact ⟨rfl, rfl, Merged.refl _ _⟩

/-- The labels of the rewritten subscript: those of the subscript, or values of the
evidence. -/
theorem rwAtom_sub {a : SAtom V} {u : V} {n : ℕ} (h : (rwAtom G U E a).sub u = some n) :
    a.sub u = some n ∨ ∃ e ∈ E, e.v = u ∧ e.val = n := by
  unfold rwAtom at h
  split_ifs at h
  · simp only [rwSub, minimize_apply] at h
    split_ifs at h with h1 h2
    · exact forcedW_label h
    · exact .inl h
  · exact .inl h

/-- The rewritten subscript sets no latent. -/
theorem rwAtom_obs {a : SAtom V} (ha : ∀ u ∈ U, a.sub u = none) :
    ∀ u ∈ U, (rwAtom G U E a).sub u = none := by
  intro u hu
  unfold rwAtom
  split_ifs
  · simp only [rwSub, minimize_apply]
    split_ifs with h1 h2
    · exact absurd hu h2.2.2.2
    · exact ha u hu
    · rfl
  · exact ha u hu

end Merges

/-! ## The rewrite keeps the events -/

section Rewrite

variable {G : DAG V} {U : Finset V} {α : V → Type}

/-- **One event rewritten**, with the other events of the list as evidence. -/
theorem holds_rwAtom (A B : SQuery V) (e : SAtom V) (f : ∀ v, ℕ → α v) (r : Profile G α) :
    Holds r ((A ++ rwAtom G U (A ++ B) e :: B).instF f) ↔ Holds r ((A ++ e :: B).instF f) := by
  obtain ⟨hv, hval, hm⟩ := rwAtom_spec (G := G) (U := U) (E := A ++ B) e
  have hr : ∀ l : SQuery V, List.Forall₂ (fun a b : SAtom V =>
      a.v = b.v ∧ a.val = b.val ∧ Merged G (A ++ B) a.v a.sub b.sub) l l :=
    fun l => List.forall₂_same.mpr fun x _ => ⟨rfl, rfl, Merged.refl _ _⟩
  have hR : Rewrite G (A ++ B) (A ++ e :: B) (A ++ rwAtom G U (A ++ B) e :: B) :=
    List.rel_append (hr A) (List.Forall₂.cons ⟨hv.symm, hval.symm, hm⟩ (hr B))
  refine (hR.holds_iff_of_kept (fun x hx => ?_) f r).symm
  rcases List.mem_append.mp hx with hx | hx <;> simp [hx]

/-- **The rewrite in turn keeps the event.** -/
theorem holds_rwSeq (fixed : SQuery V) : ∀ (done todo : SQuery V) (f : ∀ v, ℕ → α v)
    (r : Profile G α), Holds r ((fixed ++ rwSeq G U fixed done todo).instF f) ↔
      Holds r ((fixed ++ done ++ todo).instF f)
  | done, [], f, r => by simp [rwSeq]
  | done, e :: rest, f, r => by
    rw [rwSeq, holds_rwSeq fixed _ rest f r, ← List.append_assoc fixed done,
      show fixed ++ done ++ [rwAtom G U (fixed ++ done ++ rest) e] ++ rest =
        fixed ++ done ++ rwAtom G U (fixed ++ done ++ rest) e :: rest by simp]
    exact holds_rwAtom (fixed ++ done) rest e f r

/-- The rewrite in turn keeps the vertices and values, and its subscripts take their labels
from the list. -/
theorem rwSeq_atoms (fixed : SQuery V) : ∀ (done todo : SQuery V), ∀ b ∈ fixed ++
    rwSeq G U fixed done todo, ∃ a ∈ fixed ++ done ++ todo, a.v = b.v ∧ a.val = b.val ∧
      ∀ u n, b.sub u = some n → a.sub u = some n ∨
        ∃ e ∈ fixed ++ done ++ todo, e.v = u ∧ e.val = n
  | done, [], b, hb => ⟨b, by simpa [rwSeq] using hb, rfl, rfl, fun _ _ h => .inl h⟩
  | done, e :: rest, b, hb => by
    rw [rwSeq] at hb
    obtain ⟨a, ha, hv, hval, hs⟩ := rwSeq_atoms fixed _ rest b hb
    have hsub : ∀ x ∈ fixed ++ (done ++ [rwAtom G U (fixed ++ done ++ rest) e]) ++ rest,
        x ∈ fixed ++ done ++ e :: rest ∨ x = rwAtom G U (fixed ++ done ++ rest) e := by
      intro x hx
      simp only [List.mem_append, List.mem_cons] at hx ⊢
      tauto
    have hE : ∀ x ∈ fixed ++ done ++ rest, x ∈ fixed ++ done ++ e :: rest := by
      intro x hx
      simp only [List.mem_append, List.mem_cons] at hx ⊢
      tauto
    have lift : ∀ u n, (∃ x ∈ fixed ++ (done ++ [rwAtom G U (fixed ++ done ++ rest) e]) ++ rest,
        x.v = u ∧ x.val = n) → ∃ x ∈ fixed ++ done ++ e :: rest, x.v = u ∧ x.val = n := by
      rintro u n ⟨x, hx, rfl, rfl⟩
      rcases hsub x hx with hx | rfl
      · exact ⟨x, hx, rfl, rfl⟩
      · obtain ⟨h1, h2, -⟩ := rwAtom_spec (G := G) (U := U) (E := fixed ++ done ++ rest) e
        exact ⟨e, by simp, h1.symm, h2.symm⟩
    rcases hsub a ha with ha | rfl
    · exact ⟨a, ha, hv, hval, fun u n h => (hs u n h).imp_right (lift u n)⟩
    · obtain ⟨h1, h2, -⟩ := rwAtom_spec (G := G) (U := U) (E := fixed ++ done ++ rest) e
      refine ⟨e, by simp, h1.symm.trans hv, h2.symm.trans hval, fun u n h => ?_⟩
      rcases hs u n h with h | h
      · rcases rwAtom_sub h with h | ⟨x, hx, h'⟩
        · exact .inl h
        · exact .inr ⟨x, hE x hx, h'⟩
      · exact .inr (lift u n h)

omit [DecidableEq V] [Fintype V] in
/-- The labels of a list whose atoms come from `q`, as `rwSeq_atoms` gives them. -/
theorem labelsAt_of_atoms {q q' : SQuery V}
    (h : ∀ b ∈ q', ∃ a ∈ q, a.v = b.v ∧ a.val = b.val ∧
      ∀ u n, b.sub u = some n → a.sub u = some n ∨ ∃ e ∈ q, e.v = u ∧ e.val = n)
    (v : V) : q'.labelsAt v ⊆ q.labelsAt v := by
  rintro n ⟨b, hb, hn | hn⟩
  · obtain ⟨a, ha, hv, hval, -⟩ := h b hb
    exact ⟨a, ha, .inl ⟨hv.trans hn.1, hval.trans hn.2⟩⟩
  · obtain ⟨a, ha, -, -, hs⟩ := h b hb
    rcases hs v n hn with h' | ⟨e, he, h'⟩
    · exact ⟨a, ha, .inr h'⟩
    · exact ⟨e, he, .inl h'⟩

theorem rwSeq_observed (fixed : SQuery V) (done todo : SQuery V)
    (hq : (fixed ++ done ++ todo).Observed U) : (fixed ++ rwSeq G U fixed done todo).Observed U := by
  induction todo generalizing done with
  | nil => simpa [rwSeq] using hq
  | cons e rest ih =>
    rw [rwSeq]
    refine ih _ fun x hx => ?_
    have hx' : x ∈ fixed ++ done ++ rest ∨ x = rwAtom G U (fixed ++ done ++ rest) e := by
      simp only [List.mem_append, List.mem_singleton] at hx ⊢
      tauto
    rcases hx' with hx' | rfl
    · refine hq x ?_
      simp only [List.mem_append, List.mem_cons] at hx' ⊢
      tauto
    · have he := hq e (by simp)
      obtain ⟨hv, -, -⟩ := rwAtom_spec (G := G) (U := U) (E := fixed ++ done ++ rest) e
      exact ⟨hv ▸ he.1, rwAtom_obs he.2⟩

end Rewrite

/-! ## The step M keeps the conditional -/

section Step

variable {G : DAG V} {U : Finset V}

/-- **The rewrite of δ and γ is a step that keeps the conditional.** -/
theorem ratioStep_rw {γ δ : SQuery V} (hq : (γ ++ δ).Observed U) :
    RatioStep G U γ δ (rwSeq G U (rwSeq G U [] [] δ) [] γ) (rwSeq G U [] [] δ) := by
  set δ₁ := rwSeq G U [] [] δ
  set γ₁ := rwSeq G U δ₁ [] γ
  have hδ : ∀ {α : V → Type} (f : ∀ v, ℕ → α v) (r : Profile G α),
      Holds r (δ₁.instF f) ↔ Holds r (δ.instF f) := fun f r => by
    simpa using holds_rwSeq (G := G) (U := U) [] [] δ f r
  have hj : ∀ {α : V → Type} (f : ∀ v, ℕ → α v) (r : Profile G α),
      Holds r ((γ₁ ++ δ₁).instF f) ↔ Holds r ((γ ++ δ).instF f) := fun f r => by
    rw [holds_instF_perm List.perm_append_comm, holds_instF_perm (List.perm_append_comm (l₁ := γ)),
      instF_append, instF_append, holds_append_iff, holds_append_iff, ← hδ f r]
    have := holds_rwSeq (G := G) (U := U) δ₁ [] γ f r
    rw [List.append_nil, instF_append, instF_append, holds_append_iff, holds_append_iff] at this
    exact this
  have hq' : (δ ++ γ).Observed U := fun a ha => hq a (List.perm_append_comm.mem_iff.mp ha)
  have ho1 : δ₁.Observed U := by
    simpa using rwSeq_observed (G := G) (U := U) [] [] δ (by simpa using observed_right hq)
  have ho : (δ₁ ++ γ₁).Observed U := by
    refine rwSeq_observed δ₁ [] γ fun a ha => ?_
    simp only [List.append_nil, List.mem_append] at ha
    rcases ha with ha | ha
    · exact ho1 a ha
    · exact hq a (List.mem_append_left _ ha)
  have hl1 := rwSeq_atoms (G := G) (U := U) [] [] δ
  have hl2 := rwSeq_atoms (G := G) (U := U) δ₁ [] γ
  refine ⟨fun a ha => ho a (List.perm_append_comm.mem_iff.mp ha), fun v => ?_, ?_⟩
  · refine labelsAt_of_atoms (fun b hb => ?_) v
    have toq : ∀ x ∈ δ₁ ++ [] ++ γ, ∃ y ∈ γ ++ δ, y.v = x.v ∧ y.val = x.val ∧
        ∀ u n, x.sub u = some n → y.sub u = some n ∨ ∃ e ∈ γ ++ δ, e.v = u ∧ e.val = n := by
      intro x hx
      simp only [List.append_nil, List.mem_append] at hx
      rcases hx with hx | hx
      · obtain ⟨y, hy, h1, h2, h3⟩ := hl1 x (by simpa using hx)
        refine ⟨y, List.mem_append_right _ (by simpa using hy), h1, h2, fun u n h => ?_⟩
        rcases h3 u n h with h | ⟨e, he, h'⟩
        · exact .inl h
        · exact .inr ⟨e, List.mem_append_right _ (by simpa using he), h'⟩
      · exact ⟨x, List.mem_append_left _ hx, rfl, rfl, fun _ _ h => .inl h⟩
    obtain ⟨a, ha, h1, h2, h3⟩ := hl2 b (List.perm_append_comm.mem_iff.mp hb)
    obtain ⟨y, hy, k1, k2, k3⟩ := toq a ha
    refine ⟨y, hy, k1.trans h1, k2.trans h2, fun u n h => ?_⟩
    rcases h3 u n h with h | ⟨e, he, h'⟩
    · exact k3 u n h
    · obtain ⟨z, hz, z1, z2, -⟩ := toq e he
      exact .inr ⟨z, hz, z1.trans h'.1, z2.trans h'.2⟩
  · intro β _ _ ι M h
    have e1 : prob M (δ₁.instF ι.val) = prob M (δ.instF ι.val) := by
      rw [prob_eq_pr, prob_eq_pr]; exact pr_congr M (hδ ι.val)
    have e2 : prob M ((γ₁ ++ δ₁).instF ι.val) = prob M ((γ ++ δ).instF ι.val) := by
      rw [prob_eq_pr, prob_eq_pr]; exact pr_congr M (hj ι.val)
    exact ⟨e1 ▸ h, by rw [e1, e2]⟩

/-- **The split is a step that keeps the conditional**, when it is disjoint. -/
theorem ratioStep_split {γ δ : SQuery V} (hq : (γ ++ δ).Observed U) (p : SAtom V → Bool)
    (hD : Disjoint (SQuery.reads G (γ ++ δ.filter p))
      (SQuery.reads G (δ.filter fun e => !p e))) :
    RatioStep G U γ δ γ (δ.filter p) := by
  have hsub : ∀ a ∈ γ ++ δ.filter p, a ∈ γ ++ δ := by
    intro a ha
    simp only [List.mem_append, List.mem_filter] at ha ⊢
    tauto
  have hS : ∀ {α : V → Type} (f : ∀ v, ℕ → α v) (r : Profile G α),
      Holds r (δ.instF f) ↔ Holds r (SQuery.instF (δ.filter p ++ δ.filter fun e => !p e) f) :=
    fun f r => (holds_instF_perm (List.filter_append_perm p δ) f r).symm
  refine ⟨fun a ha => hq a (hsub a ha), labelsAt_mono hsub, ?_⟩
  intro β _ _ ι M h
  refine ⟨fun h0 => h (le_antisymm (le_trans ?_ h0.le) zero_le), cond_eq_of_split hS hD M _ h⟩
  rw [prob_eq_pr, prob_eq_pr, pr_congr M (hS ι.val), instF_append]
  exact pr_mono M fun r h e he => h e (List.mem_append_left _ he)

/-- **The step M keeps the conditional.** -/
theorem ratioStep_mergeStep {γ δ : SQuery V} (hq : (γ ++ δ).Observed U) :
    RatioStep G U γ δ (mergeStep G U γ δ).1 (mergeStep G U γ δ).2 := by
  have h1 := ratioStep_rw (G := G) hq
  dsimp only [mergeStep]
  split_ifs with hD
  · exact h1.trans (ratioStep_split h1.observed _ hD)
  · exact h1

end Step

/-! ## Soundness -/

section Sound

variable {G : DAG V} {U : Finset V} (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u)

include hroot in
theorem idcStarMN_sound : ∀ (n : ℕ) {γ δ : SQuery V}, (γ ++ δ).Observed U →
    idcStarMN G U n γ δ = true → ∀ (β : V → Type) [∀ v, Fintype (β v)]
      [∀ v, DecidableEq (β v)], CtfIdentifiableCond G U β γ δ
  | 0, γ, δ, hq, h => by
    refine sound_prefix hroot hq h fun hb β _ _ => ?_
    have hm := ratioStep_mergeStep (G := G) (ratioStep_dropImplied hroot hq).observed
    simp only [line5A, Bool.and_eq_true] at hb
    exact hm.idcCond_back (cond_of_check hroot hm.observed hb.1 hb.2)
  | n + 1, γ, δ, hq, h => by
    have hm := ratioStep_mergeStep (G := G) (ratioStep_dropImplied hroot hq).observed
    unfold idcStarMN at h
    split at h
    · rename_i e hf
      refine sound_prefix hroot hq h fun hb β _ _ => ?_
      have h4 := ratioStep_step4 hroot hm.observed (List.mem_of_find?_eq_some hf)
        (List.find?_some hf)
      exact hm.idcCond_back (h4.idcCond_back (idcStarMN_sound n h4.observed hb β))
    · refine sound_prefix hroot hq h fun hb β _ _ => ?_
      simp only [line5A, Bool.and_eq_true] at hb
      exact hm.idcCond_back (cond_of_check hroot hm.observed hb.1 hb.2)

include hroot in
/-- **Soundness of the amended IDC\* with the merges**: if it succeeds, `P(γ | δ)` is
identifiable from P\*, for every set of values. -/
theorem idcStarM_sound {γ δ : SQuery V} (hq : (γ ++ δ).Observed U)
    (h : idcStarM G U γ δ = true) (β : V → Type) [∀ v, Fintype (β v)]
    [∀ v, DecidableEq (β v)] : CtfIdentifiableCond G U β γ δ :=
  idcStarMN_sound hroot _ hq h β

end Sound

/-! ## Exactness outside the residual -/

section Exact

variable {G : DAG V} {U : Finset V} (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u)

include hroot in
theorem idcStarMN_exact : ∀ (n : ℕ) {γ δ : SQuery V}, (γ ++ δ).Observed U →
    idcStarMN G U n γ δ = false →
    ¬ Residual G U (line5PairMN G U n γ δ).1 (line5PairMN G U n γ δ).2 →
    zeroQ G U ((line5PairMN G U n γ δ).1 ++ (line5PairMN G U n γ δ).2) = false →
    ¬ IdcAll G U γ δ := by
  intro n
  induction n with
  | zero =>
    intro γ δ hq h hr hz
    unfold line5PairMN at hr hz
    obtain ⟨hzδ, -, hb⟩ := false_prefix h
    have hs := ratioStep_dropImplied hroot hq
    have hm := ratioStep_mergeStep (G := G) hs.observed
    exact fun H => (not_idcAll_line5 hroot hm.observed hz hb hr)
      ((idcCond_iff_of_step hroot (hs.trans hm) hq hzδ).mp H)
  | succ n ih =>
    intro γ δ hq h hr hz
    have hs := ratioStep_dropImplied hroot hq
    have hm := ratioStep_mergeStep (G := G) hs.observed
    unfold idcStarMN at h
    unfold line5PairMN at hr hz
    split at h
    · rename_i e hf
      rw [hf] at hr hz
      obtain ⟨hzδ, -, hb⟩ := false_prefix h
      have h4 := ratioStep_step4 hroot hm.observed (List.mem_of_find?_eq_some hf)
        (List.find?_some hf)
      exact fun H => (ih h4.observed hb hr hz)
        ((idcCond_iff_of_step hroot ((hs.trans hm).trans h4) hq hzδ).mp H)
    · rename_i hf
      rw [hf] at hr hz
      obtain ⟨hzδ, -, hb⟩ := false_prefix h
      exact fun H => (not_idcAll_line5 hroot hm.observed hz hb hr)
        ((idcCond_iff_of_step hroot (hs.trans hm) hq hzδ).mp H)

include hroot in
/-- **The amended IDC\* with the merges is exact outside its residual**: if it fails, and the
pair that line 5 receives is not residual and its joint is not `zeroQ`, `P(γ | δ)` is not
identifiable for some sets of values. Line 3 is not run again after M, so the second
condition is not implied by the NO (unlike for `idcStarA_exact`); a residual pair satisfies it,
since `ctfCheck` contains `zeroQ`. -/
theorem idcStarM_exact {γ δ : SQuery V} (hq : (γ ++ δ).Observed U)
    (h : idcStarM G U γ δ = false)
    (hr : ¬ Residual G U (line5PairM G U γ δ).1 (line5PairM G U γ δ).2)
    (hz : zeroQ G U ((line5PairM G U γ δ).1 ++ (line5PairM G U γ δ).2) = false) :
    ∃ (β : V → Type) (_ : ∀ v, Fintype (β v)) (_ : ∀ v, DecidableEq (β v)),
      ¬ CtfIdentifiableCond G U β γ δ := by
  by_contra hne
  refine idcStarMN_exact hroot _ hq h hr hz fun β i1 i2 => ?_
  by_contra hn
  exact hne ⟨β, i1, i2, hn⟩

end Exact

/-- **Exactness outside the residual on every latent DAG**: `idcStarM`, run on `exo G U`. -/
theorem idcStarM_exact_exo {G : DAG V} {U : Finset V} {γ δ : SQuery V}
    (hq : (γ ++ δ).Observed U) (h : idcStarM (exo G U) U γ δ = false)
    (hr : ¬ Residual (exo G U) U (line5PairM (exo G U) U γ δ).1 (line5PairM (exo G U) U γ δ).2)
    (hz : zeroQ (exo G U) U
      ((line5PairM (exo G U) U γ δ).1 ++ (line5PairM (exo G U) U γ δ).2) = false) :
    ∃ (β : V → Type) (_ : ∀ v, Fintype (β v)) (_ : ∀ v, DecidableEq (β v)),
      ¬ CtfIdentifiableCond G U β γ δ := by
  obtain ⟨β, i1, i2, hn⟩ := idcStarM_exact (exo_root G U) hq h hr hz
  exact ⟨embedTypes G U β, inferInstance, inferInstance,
    fun h' => hn (ctfIdentifiableCond_of_sim simA4 hq h')⟩

/-- **Soundness on every latent DAG**: the amended IDC\* with the merges, run on `exo G U`. -/
theorem idcStarM_sound_exo {G : DAG V} {U : Finset V} {γ δ : SQuery V}
    (hq : (γ ++ δ).Observed U) (h : idcStarM (exo G U) U γ δ = true)
    (β : V → Type) [∀ v, Fintype (β v)] [∀ v, DecidableEq (β v)] :
    CtfIdentifiableCond G U β γ δ :=
  ctfIdentifiableCond_of_sim simA8 hq (idcStarM_sound (exo_root G U) hq h _)

end PearlDoCalculus.Ctf
