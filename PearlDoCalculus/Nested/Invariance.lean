/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.Nested.Permute

/-!
# The kernel of a reachable set does not depend on the sequence

`docs/design-phase3b.md`, item 1, step F: the source's Theorem `thm:invariant`, for every
positive nested Markov law, and its consequence `thm:global-reachable-factorization`.

* `NestedMarkovFrom W q`: every kernel reached from `q` after `W` by a valid sequence is
  globally Markov for its graph. A nested Markov law has it with `W = ∅`
  (`nestedMarkovFrom_empty`), and it passes to the kernels reached
  (`NestedMarkovFrom.fixK`, `NestedMarkovFrom.fixSeqK`).
* **Invariance** (`fixSeqK_invariant_from`): two valid sequences for the same set give the
  same kernel. The first vertex of one sequence is fixable at every step of the other
  (`fixable_mono`), so it can be moved to the front by `fixK_comm` (`bubble_fix`); then
  induct on the rest.
* So `fixSet R p` is the kernel of **every** valid sequence for `Rᶜ` (`fixSet_eq`).
* **The factorization** (`fixSet_factor`): fixing the vertices outside one district, in
  decreasing rank, keeps the factor of that district (`distK_fixK`, `fixRest`), so the
  kernel of the district is its factor, and the kernel of `R` is their product.

**Main definitions.** `ADMG.NestedMarkovFrom`.

**Main results.** `ADMG.swap_fix`, `ADMG.bubble_fix`, `ADMG.fixSeqK_invariant_from`,
`ADMG.fixSeqK_invariant`, `ADMG.fixSet_eq`, `ADMG.distK_fixK`, `ADMG.fixRest`,
`ADMG.fixSet_factor`.
-/

@[expose] public section

open PearlDoCalculus.DAG.CausalModel
open scoped ENNReal

namespace PearlDoCalculus.ADMG

variable {O : Type*} [DecidableEq O] [Fintype O] {α : O → Type*}

/-- **The nested Markov property after `W`**: every kernel reached from `q` by a valid
sequence is globally Markov for the graph it reaches. -/
def NestedMarkovFrom (A : ADMG O) (W : Finset O) (q : Kern α) : Prop :=
  ∀ l, A.ValidSeq W l → A.KGlobalMarkov (W ∪ l.toFinset) (A.fixSeqK W l q)

variable {A : ADMG O} {W : Finset O} {q : Kern α}

theorem nestedMarkovFrom_empty {p : Kern α} : A.NestedMarkov p ↔ A.NestedMarkovFrom ∅ p :=
  ⟨fun h l hl => by rw [Finset.empty_union]; exact h l hl,
    fun h l hl => by have := h l hl; rwa [Finset.empty_union] at this⟩

theorem NestedMarkovFrom.markov (h : A.NestedMarkovFrom W q) : A.KGlobalMarkov W q := by
  have := h [] trivial
  rwa [List.toFinset_nil, Finset.union_empty, fixSeqK_nil] at this

theorem NestedMarkovFrom.fixK (h : A.NestedMarkovFrom W q) {c : O} (hc : A.Fixable W c) :
    A.NestedMarkovFrom (insert c W) (A.fixK W c q) := by
  intro l hl
  have := h (c :: l) ⟨hc, hl⟩
  have e : W ∪ (c :: l).toFinset = insert c W ∪ l.toFinset := by
    ext v
    simp only [Finset.mem_union, Finset.mem_insert, List.toFinset_cons]
    tauto
  rwa [e, fixSeqK_cons] at this

theorem NestedMarkovFrom.fixSeqK (h : A.NestedMarkovFrom W q) {l : List O}
    (hl : A.ValidSeq W l) : A.NestedMarkovFrom (W ∪ l.toFinset) (A.fixSeqK W l q) := by
  intro l' hl'
  have := h (l ++ l') (validSeq_append.mpr ⟨hl, hl'⟩)
  rwa [fixSeqK_append, List.toFinset_append, ← Finset.union_assoc] at this

/-! ## Invariance -/

/-- **Two fixable vertices in a row can be swapped.** -/
theorem swap_fix (hq : PosKern W q) (hN : A.NestedMarkovFrom W q) {c r : O}
    (hc : A.Fixable W c) (hr : A.Fixable W r) (hcr : c ≠ r) (rest : List O) :
    A.fixSeqK W (c :: r :: rest) q = A.fixSeqK W (r :: c :: rest) q := by
  have h := fixK_comm hq hN.markov hc hr hcr (hN.fixK hc).markov (hN.fixK hr).markov
  simp only [fixSeqK_cons, fixSeqK_nil] at h ⊢
  rw [h, Finset.insert_comm]

/-- **Bubbling a fixable vertex to the front of a valid sequence.** -/
theorem bubble_fix (a : List O) : ∀ {W : Finset O} {q : Kern α}, PosKern W q →
    A.NestedMarkovFrom W q → ∀ {r : O} {b : List O}, A.ValidSeq W (a ++ r :: b) →
      A.Fixable W r → A.ValidSeq W (r :: (a ++ b)) ∧
        A.fixSeqK W (a ++ r :: b) q = A.fixSeqK W (r :: (a ++ b)) q := by
  induction a with
  | nil => intro W q _ _ r b hl _; exact ⟨hl, rfl⟩
  | cons c a ih =>
    intro W q hq hN r b hl hr
    obtain ⟨hc, hl'⟩ := hl
    have hout := (validSeq_nodup hl').2 r (by simp)
    have hrc : r ≠ c := fun e => hout (e ▸ Finset.mem_insert_self c W)
    have hr' : A.Fixable (insert c W) r := fixable_mono (Finset.subset_insert c W) hout hr
    obtain ⟨hv, heq⟩ := ih (A.posKern_fixK hq hc) (hN.fixK hc) hl' hr'
    have hcW : c ∉ insert r W := by
      simp only [Finset.mem_insert, not_or]
      exact ⟨fun e => hrc e.symm, hc.1⟩
    refine ⟨⟨hr, fixable_mono (Finset.subset_insert r W) hcW hc, ?_⟩, ?_⟩
    · rw [Finset.insert_comm]
      exact hv.2
    · show A.fixSeqK (insert c W) (a ++ r :: b) (A.fixK W c q) = _
      rw [heq, ← fixSeqK_cons]
      exact swap_fix hq hN hc hr (fun e => hrc e.symm) (a ++ b)

/-- **Invariance after `W`**: two valid sequences for the same set give the same kernel. -/
theorem fixSeqK_invariant_from (l : List O) : ∀ {W : Finset O} {q : Kern α}, PosKern W q →
    A.NestedMarkovFrom W q → ∀ {l' : List O}, A.ValidSeq W l → A.ValidSeq W l' →
      l.toFinset = l'.toFinset → A.fixSeqK W l q = A.fixSeqK W l' q := by
  induction l with
  | nil =>
    intro W q _ _ l' _ _ h
    rw [List.toFinset_nil, eq_comm, List.toFinset_eq_empty_iff] at h
    rw [h]
  | cons r t ih =>
    intro W q hq hN l' hl hl' h
    have hrl' : r ∈ l' := List.mem_toFinset.mp (h ▸ by simp)
    obtain ⟨a, b, rfl⟩ := List.append_of_mem hrl'
    obtain ⟨hv, heq⟩ := bubble_fix a hq hN hl' hl.1
    rw [heq, fixSeqK_cons, fixSeqK_cons]
    refine ih (A.posKern_fixK hq hl.1) (hN.fixK hl.1) hl.2 hv.2 ?_
    have hrt : r ∉ t := fun hm => (validSeq_nodup hl.2).2 r hm (Finset.mem_insert_self r W)
    have hrab : r ∉ a ++ b := fun hm =>
      (validSeq_nodup hv.2).2 r hm (Finset.mem_insert_self r W)
    ext v
    have hv' : v ∈ (r :: t).toFinset ↔ v ∈ (a ++ r :: b).toFinset := by rw [h]
    simp only [List.toFinset_cons, List.toFinset_append, Finset.mem_insert, Finset.mem_union,
      List.mem_toFinset] at hv' ⊢
    by_cases hvr : v = r
    · subst hvr
      exact ⟨fun h => absurd h hrt, fun h => absurd (List.mem_append.mpr h) hrab⟩
    · constructor
      · intro hvt
        rcases hv'.mp (Or.inr hvt) with h | h | h
        · exact Or.inl h
        · exact absurd h hvr
        · exact Or.inr h
      · intro h'
        rcases hv'.mpr (h'.elim Or.inl fun h => Or.inr (Or.inr h)) with h | h
        · exact absurd h hvr
        · exact h

/-- **`thm:invariant`**: for a positive nested Markov law, two valid sequences for the same
set give the same kernel. -/
theorem fixSeqK_invariant (P : PMF (Assignment (α := α) (Finset.univ : Finset O)))
    (hpos : ∀ x, P x ≠ 0) (hP : A.NestedMarkov ⇑P) {l l' : List O}
    (hl : A.ValidSeq ∅ l) (hl' : A.ValidSeq ∅ l') (h : l.toFinset = l'.toFinset) :
    A.fixSeqK ∅ l ⇑P = A.fixSeqK ∅ l' ⇑P :=
  fixSeqK_invariant_from l (posKern_pmf P hpos) (nestedMarkovFrom_empty.mp hP) hl hl' h

/-- **`fixSet` is the kernel of every valid sequence** for the complement. -/
theorem fixSet_eq (P : PMF (Assignment (α := α) (Finset.univ : Finset O)))
    (hpos : ∀ x, P x ≠ 0) (hP : A.NestedMarkov ⇑P) {R : Finset O} {l : List O}
    (hl : A.ValidSeq ∅ l) (h : l.toFinset = Rᶜ) : A.fixSet R ⇑P = A.fixSeqK ∅ l ⇑P := by
  have hR : A.Reachable R := ⟨l, hl, h⟩
  obtain ⟨hl₀, h₀⟩ := Classical.choose_spec hR
  rw [fixSet_of_reachable A hR]
  exact fixSeqK_invariant P hpos hP hl₀ hl (h₀.trans h.symm)

/-! ## The factorization of a reachable kernel -/

/-- **Fixing a vertex outside a district keeps the factor of the district**, along a list
friendly to the vertex. -/
theorem distK_fixK (hq : PosKern W q) (hM : A.KGlobalMarkov W q) {r : O}
    (hr : A.Fixable W r) {o₁ o₂ : List O} (hnd : (o₁ ++ r :: o₂).Nodup)
    (hset : (o₁ ++ r :: o₂).toFinset = Wᶜ) (htopo : (A.fixG W).IsTopo (o₁ ++ r :: o₂))
    (hset₁ : o₁.toFinset = Wᶜ \ (A.fixG W).desc r) {d : O} (hd : d ∉ W)
    (hrD : r ∉ (A.fixG W).dis d) :
    distK (insert r W) (A.fixK W r q) (o₁ ++ o₂) ((A.fixG W).dis d) =
      distK W q (o₁ ++ r :: o₂) ((A.fixG W).dis d) := by
  obtain ⟨-, hset', -, -, -⟩ := friendly_erase hnd hset htopo
  funext z
  refine Finset.prod_congr rfl fun v hv => chainK_fixK hq hM hr hnd hset htopo hset₁ ?_ z
  refine List.mem_toFinset.mp (hset' ▸ Finset.mem_compl.mpr ?_)
  simp only [Finset.mem_insert, not_or]
  exact ⟨fun e => hrD (e ▸ hv), notMem_of_mem_dis_fixG hd hv⟩

/-- **Fixing everything outside a district leaves its factor**: there is a valid sequence
for the rest whose kernel is the district factor, along any topological list. -/
theorem fixRest (n : ℕ) : ∀ {W : Finset O} {q : Kern α}, PosKern W q →
    A.NestedMarkovFrom W q → ∀ {d : O}, d ∉ W → (Wᶜ \ (A.fixG W).dis d).card = n →
      ∃ l, A.ValidSeq W l ∧ l.toFinset = Wᶜ \ (A.fixG W).dis d ∧
        ∀ o : List O, o.Nodup → o.toFinset = Wᶜ → (A.fixG W).IsTopo o →
          A.fixSeqK W l q = distK W q o ((A.fixG W).dis d) := by
  induction n with
  | zero =>
    intro W q hq hN d hd hn
    have hsub : Wᶜ ⊆ (A.fixG W).dis d := Finset.sdiff_eq_empty_iff_subset.mp
      (Finset.card_eq_zero.mp hn)
    refine ⟨[], trivial, by rw [List.toFinset_nil, Finset.card_eq_zero.mp hn], ?_⟩
    intro o ho hset htopo
    funext x
    rw [fixSeqK_nil, prod_distK A hq ho hset x]
    have hdist : A.districtsIn Wᶜ = {(A.fixG W).dis d} := by
      unfold districtsIn
      rw [compl_compl]
      ext D
      simp only [Finset.mem_image, Finset.mem_singleton]
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact dis_eq_of_mem (hsub hv)
      · rintro rfl
        exact ⟨d, Finset.mem_compl.mpr hd, rfl⟩
    rw [hdist, Finset.prod_singleton]
  | succ n ih =>
    intro W q hq hN d hd hn
    set D := (A.fixG W).dis d
    have hne : (Wᶜ \ D).Nonempty := by
      rw [← Finset.card_pos, hn]
      omega
    obtain ⟨r, hrE, hmax⟩ := Finset.exists_max_image (Wᶜ \ D) A.rank hne
    obtain ⟨hrW', hrD⟩ := Finset.mem_sdiff.mp hrE
    have hrW : r ∉ W := Finset.mem_compl.mp hrW'
    have hr : A.Fixable W r := by
      refine fixable_iff.mpr ⟨hrW, fun t ht ht' => ?_⟩
      have htW : t ∉ W := notMem_of_mem_desc_fixG hrW ht
      have htD : t ∉ D := fun htD => hrD (by
        have e : (A.fixG W).dis t = D := dis_eq_of_mem htD
        rw [← e]
        exact dis_symm ht')
      exact eq_of_mem_desc_rank ht
        (hmax t (Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr htW, htD⟩))
    have hD' : (A.fixG (insert r W)).dis d = D := dis_fixG_insert hd hrD
    have hdW' : d ∉ insert r W := by
      simp only [Finset.mem_insert, not_or]
      exact ⟨fun e => hrD (e ▸ self_mem_dis d), hd⟩
    have hrest : (insert r W)ᶜ \ (A.fixG (insert r W)).dis d = (Wᶜ \ D).erase r := by
      rw [hD']
      ext v
      simp only [Finset.mem_sdiff, Finset.mem_compl, Finset.mem_insert, Finset.mem_erase,
        not_or]
      tauto
    have hcard : ((insert r W)ᶜ \ (A.fixG (insert r W)).dis d).card = n := by
      rw [hrest, Finset.card_erase_of_mem hrE, hn]
      rfl
    obtain ⟨l, hl, hlset, hlval⟩ := ih (A.posKern_fixK hq hr) (hN.fixK hr) hdW' hcard
    refine ⟨r :: l, ⟨hr, hl⟩, ?_, fun o ho hset htopo => ?_⟩
    · rw [List.toFinset_cons, hlset, hrest, Finset.insert_erase hrE]
    · obtain ⟨o₁, o₂, hnd, hset', htopo', hset₁⟩ := exists_friendly (A.fixG W) Wᶜ hrW'
      obtain ⟨hnd'', hset'', htopo'', -, -⟩ := friendly_erase hnd hset' htopo'
      rw [fixSeqK_cons, hlval (o₁ ++ o₂) hnd'' hset'' htopo'', hD',
        distK_fixK hq hN.markov hr hnd hset' htopo' hset₁ hd hrD]
      exact distK_order hq hN.markov hnd ho hset' hset htopo' htopo hd

/-- **`thm:global-reachable-factorization`, for every positive nested Markov law**: the
kernel of a reachable set is the product of the kernels of its districts. -/
theorem fixSet_factor (P : PMF (Assignment (α := α) (Finset.univ : Finset O)))
    (hpos : ∀ x, P x ≠ 0) (hP : A.NestedMarkov ⇑P) {R : Finset O} (hR : A.Reachable R) :
    A.fixSet R ⇑P = fun x => ∏ D ∈ A.districtsIn R, A.fixSet D ⇑P x := by
  obtain ⟨l, hl, hlR⟩ := hR
  have hq : PosKern Rᶜ (A.fixSeqK ∅ l ⇑P) := by
    have := A.posKern_fixSeqK l (posKern_pmf P hpos) hl
    rwa [Finset.empty_union, hlR] at this
  have hN : A.NestedMarkovFrom Rᶜ (A.fixSeqK ∅ l ⇑P) := by
    have := (nestedMarkovFrom_empty.mp hP).fixSeqK hl
    rwa [Finset.empty_union, hlR] at this
  obtain ⟨o, ho, hset, htopo⟩ := exists_topo (A.fixG Rᶜ) Rᶜᶜ
  funext x
  rw [fixSet_eq P hpos hP hl hlR, prod_distK A hq ho hset x, compl_compl]
  refine Finset.prod_congr rfl fun D hD => ?_
  obtain ⟨d, hdR, rfl⟩ := Finset.mem_image.mp hD
  have hd : d ∉ Rᶜ := fun h => Finset.mem_compl.mp h hdR
  obtain ⟨l', hl', hl'set, hval⟩ := fixRest _ hq hN hd rfl
  have hvalid : A.ValidSeq ∅ (l ++ l') :=
    validSeq_append.mpr ⟨hl, by rwa [Finset.empty_union, hlR]⟩
  have hset2 : (l ++ l').toFinset = ((A.fixG Rᶜ).dis d)ᶜ := by
    rw [List.toFinset_append, hlR, hl'set]
    ext v
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_compl]
    constructor
    · rintro (h | ⟨-, h⟩)
      · exact fun hv => notMem_of_mem_dis_fixG hd hv (Finset.mem_compl.mpr h)
      · exact h
    · intro h
      by_cases hv : v ∈ R
      · exact Or.inr ⟨not_not.mpr hv, h⟩
      · exact Or.inl hv
  rw [fixSet_eq P hpos hP hvalid hset2, fixSeqK_append, Finset.empty_union, hlR,
    hval o ho hset htopo]

end PearlDoCalculus.ADMG
