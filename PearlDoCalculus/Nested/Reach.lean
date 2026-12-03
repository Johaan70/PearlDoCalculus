/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.Nested.Fixing
public import PearlDoCalculus.IdAlgo

/-!
# Deciding reachability, and the ID check read through fixing

`docs/design-phase3.md`, items 1 and 4.

**Greedy fixing.** `fixRound A R W` fixes, at once, every vertex outside `R` that is
fixable after `W`. Since fixability is antitone in the fixed set (`fixable_mono`), the
vertices fixed in one round can be fixed one after another in any order
(`validSeq_of_fixable`). `reachCheck A R` iterates rounds from `∅` until they stand still
(`IdAlgo.iter_fix`) and asks whether everything outside `R` is fixed.

**Why greedy is complete** (`reachCheck_iff`). Let `G*` be where the rounds stand still.
Along any valid sequence for `Rᶜ`, the first vertex outside `G*` would be fixable after a
subset of `G*`, so by `fixable_mono` fixable after `G*`, and the next round would fix it.
So every valid sequence for `Rᶜ` stays inside `G*`. `verification/nested_checks.py`
(G1) checked this on 71 201 cases before the proof.

**Districts of a reachable graph are intrinsic** (`intrinsic_of_district`). From a
reachable `R`, the vertices of `R` outside a district `D` can always be fixed: a vertex
outside `D` has a fixable vertex in its own district (`exists_fixable`), and that district
does not meet `D`.

**The ID check through fixing.** `ystar A X Y` is the set of ancestors of `Y` in `A`
restricted to `Xᶜ`, `districtsIn A S` the districts of the induced graph on `S`, and
`idCheckF A X Y` asks that each district of `ystar A X Y` be reachable. This is the
condition of the source's `thm:1-line-id`; `Nested/IdCheck` proves it equal to
`IdAlgo.idCheck`.

**Main definitions.** `ADMG.fixRound`, `ADMG.reachCheck`, `ADMG.ystar`,
`ADMG.districtsIn`, `ADMG.idCheckF`.

**Main results.** `ADMG.reachCheck_iff`, `ADMG.intrinsic_of_district`.
-/

@[expose] public section

namespace PearlDoCalculus.ADMG

variable {O : Type*} [DecidableEq O] [Fintype O]

/-! ## Valid sequences from rounds of fixable vertices -/

/-- A list of distinct vertices, each fixable after `W`, is valid after `W` in its own
order. -/
theorem validSeq_of_fixable {A : ADMG O} {W : Finset O} {l : List O} (hnd : l.Nodup)
    (h : ∀ r ∈ l, A.Fixable W r) : A.ValidSeq W l := by
  induction l generalizing W with
  | nil => trivial
  | cons r l ih =>
    obtain ⟨hrl, hnd'⟩ := List.nodup_cons.mp hnd
    refine ⟨h r List.mem_cons_self, ih hnd' fun s hs => ?_⟩
    refine fixable_mono (Finset.subset_insert r W) ?_ (h s (List.mem_cons_of_mem r hs))
    rw [Finset.mem_insert, not_or]
    exact ⟨fun e => hrl (e ▸ hs), (h s (List.mem_cons_of_mem r hs)).1⟩

/-- **Progress gives a valid sequence**: if, between `W0` and `T`, some vertex of `T` can
always be fixed, then a valid sequence after `W0` fixes exactly `T ∖ W0`. -/
theorem exists_validSeq_of_progress {A : ADMG O} {W0 T : Finset O} (hW0 : W0 ⊆ T)
    (h : ∀ W, W0 ⊆ W → W ⊆ T → W ≠ T → ∃ r ∈ T, r ∉ W ∧ A.Fixable W r) :
    ∃ l : List O, A.ValidSeq W0 l ∧ W0 ∪ l.toFinset = T := by
  induction hn : (T \ W0).card generalizing W0 with
  | zero =>
    refine ⟨[], trivial, ?_⟩
    have : T \ W0 = ∅ := Finset.card_eq_zero.mp hn
    simp only [List.toFinset_nil, Finset.union_empty]
    exact Finset.Subset.antisymm hW0 (Finset.sdiff_eq_empty_iff_subset.mp this)
  | succ n ih =>
    have hne : W0 ≠ T := by
      rintro rfl
      simp at hn
    obtain ⟨r, hrT, hrW, hfix⟩ := h W0 (Finset.Subset.refl _) hW0 hne
    have hsub : insert r W0 ⊆ T := Finset.insert_subset hrT hW0
    have hcard : (T \ insert r W0).card = n := by
      have : T \ W0 = insert r (T \ insert r W0) := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_insert]
        constructor
        · rintro ⟨hx, hxW⟩
          by_cases hxr : x = r
          · exact Or.inl hxr
          · exact Or.inr ⟨hx, fun h => h.elim hxr hxW⟩
        · rintro (rfl | ⟨hx, hxW⟩)
          · exact ⟨hrT, hrW⟩
          · exact ⟨hx, fun h => hxW (Or.inr h)⟩
      rw [this, Finset.card_insert_of_notMem (by simp)] at hn
      omega
    obtain ⟨l, hl, hlT⟩ := ih hsub
      (fun W hW hWT hWne => h W ((Finset.subset_insert r W0).trans hW) hWT hWne) hcard
    refine ⟨r :: l, ⟨hfix, hl⟩, ?_⟩
    rw [← hlT, List.toFinset_cons]
    ext x
    simp only [Finset.mem_union, Finset.mem_insert]
    tauto

/-! ## Greedy rounds -/

variable (A : ADMG O)

/-- **One greedy round**: fix every vertex outside `R` that is fixable after `W`. -/
def fixRound (R W : Finset O) : Finset O :=
  W ∪ Finset.univ.filter (fun r => r ∉ R ∧ A.Fixable W r)

/-- **Greedy reachability**: rounds from `∅`, `|Rᶜ|` times, then compare with `Rᶜ`. -/
def reachCheck (R : Finset O) : Bool :=
  decide ((A.fixRound R)^[Rᶜ.card] ∅ = Rᶜ)

variable {A}

theorem fixRound_inf (R W : Finset O) : W ⊆ A.fixRound R W := Finset.subset_union_left

theorem fixRound_bound (R W : Finset O) (h : W ⊆ Rᶜ) : A.fixRound R W ⊆ Rᶜ := by
  intro x hx
  rcases Finset.mem_union.mp hx with hx | hx
  · exact h hx
  · exact Finset.mem_compl.mpr (Finset.mem_filter.mp hx).2.1

/-- The rounds stand still at `(A.fixRound R)^[Rᶜ.card] ∅`. -/
theorem fixRound_fix (R : Finset O) :
    A.fixRound R ((A.fixRound R)^[Rᶜ.card] ∅) = (A.fixRound R)^[Rᶜ.card] ∅ :=
  IdAlgo.iter_fix Rᶜ (A.fixRound R) (fixRound_inf R) (fixRound_bound R) ∅
    (Finset.empty_subset _)

/-- The iterated rounds stay outside `R`. -/
theorem fixRound_iter_subset (R : Finset O) (k : ℕ) :
    (A.fixRound R)^[k] ∅ ⊆ Rᶜ :=
  Finset.iterate_subset Rᶜ (A.fixRound R) (fixRound_bound R) ∅ (Finset.empty_subset _) k

/-- Every iterate of the rounds is fixed by some valid sequence. -/
theorem exists_validSeq_fixRound (R : Finset O) (k : ℕ) :
    ∃ l : List O, A.ValidSeq ∅ l ∧ l.toFinset = (A.fixRound R)^[k] ∅ := by
  induction k with
  | zero => exact ⟨[], trivial, rfl⟩
  | succ k ih =>
    obtain ⟨l, hl, hlk⟩ := ih
    set W := (A.fixRound R)^[k] ∅
    set F := Finset.univ.filter (fun r => r ∉ R ∧ A.Fixable W r)
    refine ⟨l ++ F.toList, ?_, ?_⟩
    · refine validSeq_append.mpr ⟨hl, ?_⟩
      rw [Finset.empty_union, hlk]
      exact validSeq_of_fixable (Finset.nodup_toList F)
        (fun r hr => (Finset.mem_filter.mp (Finset.mem_toList.mp hr)).2.2)
    · rw [Function.iterate_succ_apply', List.toFinset_append, hlk, Finset.toList_toFinset]
      rfl

/-- A valid sequence that fixes only vertices outside `R`, after a part of where the
rounds stand still, stays where the rounds stand still. -/
theorem validSeq_subset_fixRound (R : Finset O) :
    ∀ (l : List O) (W : Finset O), A.ValidSeq W l → W ⊆ (A.fixRound R)^[Rᶜ.card] ∅ →
      (∀ r ∈ l, r ∉ R) → l.toFinset ⊆ (A.fixRound R)^[Rᶜ.card] ∅ := by
  intro l
  induction l with
  | nil => intros; simp
  | cons r l ih =>
    intro W hv hW hR
    obtain ⟨hfix, hl⟩ := hv
    have hr : r ∈ (A.fixRound R)^[Rᶜ.card] ∅ := by
      by_contra hr
      have hf := fixable_mono hW hr hfix
      apply hr
      rw [← fixRound_fix R]
      exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hR r List.mem_cons_self, hf⟩)
    have hrest := ih (insert r W) hl (Finset.insert_subset hr hW)
      (fun s hs => hR s (List.mem_cons_of_mem r hs))
    rw [List.toFinset_cons]
    exact Finset.insert_subset hr hrest

/-- **Greedy fixing decides reachability.** -/
theorem reachCheck_iff (R : Finset O) : A.reachCheck R = true ↔ A.Reachable R := by
  unfold reachCheck
  rw [decide_eq_true_iff]
  constructor
  · intro h
    obtain ⟨l, hl, hlk⟩ := exists_validSeq_fixRound (A := A) R Rᶜ.card
    exact ⟨l, hl, hlk.trans h⟩
  · rintro ⟨l, hl, hlR⟩
    refine Finset.Subset.antisymm (fixRound_iter_subset R _) (fun x hx => ?_)
    have hsub := validSeq_subset_fixRound R l ∅ hl (Finset.empty_subset _) (fun r hr => by
      have : r ∈ Rᶜ := hlR ▸ List.mem_toFinset.mpr hr
      exact Finset.mem_compl.mp this)
    exact hsub (by rw [hlR]; exact hx)

instance (R : Finset O) : Decidable (A.Reachable R) :=
  decidable_of_iff _ (reachCheck_iff R)

instance (D : Finset O) : Decidable (A.Intrinsic D) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-! ## Districts of reachable graphs are intrinsic -/

/-- The vertices joined to `d` by arcs inside a district `D` of `A.fixG W` keep their arcs
when everything outside `D` is fixed. -/
theorem dis_fixG_compl {W : Finset O} {d : O} (hd : d ∉ W) :
    (A.fixG ((A.fixG W).dis d)ᶜ).dis d = (A.fixG W).dis d := by
  set D := (A.fixG W).dis d
  apply Finset.Subset.antisymm
  · have hWD : W ⊆ Dᶜ := fun w hw => Finset.mem_compl.mpr fun hwD =>
      notMem_of_mem_dis_fixG hd hwD hw
    exact dis_fixG_mono hWD d
  · intro y hy
    have key : ∀ y, Relation.ReflTransGen (A.fixG W).bi d y →
        Relation.ReflTransGen (A.fixG Dᶜ).bi d y := by
      intro y hdy
      induction hdy with
      | refl => exact .refl
      | @tail b c hdb hbc ih =>
        have hbD : b ∈ D := mem_dis.mpr hdb
        have hcD : c ∈ D := mem_dis.mpr (hdb.tail hbc)
        exact ih.tail ⟨hbc.1, fun h => Finset.mem_compl.mp h hbD,
          fun h => Finset.mem_compl.mp h hcD⟩
    exact mem_dis.mpr (key y (mem_dis.mp hy))

/-- **Every district of a reachable graph is intrinsic.** -/
theorem intrinsic_of_district {R : Finset O} (hR : A.Reachable R) {d : O} (hd : d ∈ R) :
    A.Intrinsic ((A.fixG Rᶜ).dis d) := by
  set D := (A.fixG Rᶜ).dis d
  have hdW : d ∉ Rᶜ := fun h => Finset.mem_compl.mp h hd
  have hDR : D ⊆ R := fun x hx => by
    have := notMem_of_mem_dis_fixG hdW hx
    simpa using this
  have hRD : Rᶜ ⊆ Dᶜ := Finset.compl_subset_compl.mpr hDR
  refine ⟨?_, ⟨d, self_mem_dis d⟩, fun x hx => ?_⟩
  · obtain ⟨l, hl, hlR⟩ := hR
    obtain ⟨l', hl', hl'D⟩ := exists_validSeq_of_progress (A := A) hRD (fun W hW hWD hne => by
      obtain ⟨v, hvD, hvW⟩ : ∃ v ∈ Dᶜ, v ∉ W := by
        by_contra hc
        push Not at hc
        exact hne (Finset.Subset.antisymm hWD hc)
      obtain ⟨r, hr, hfix⟩ := exists_fixable (A := A) W hvW
      refine ⟨r, Finset.mem_compl.mpr fun hrD => ?_, hfix.1, hfix⟩
      have h1 : r ∈ (A.fixG Rᶜ).dis v := dis_fixG_mono hW v (Finset.mem_inter.mp hr).2
      have h2 : v ∈ D := by
        have h3 : (A.fixG Rᶜ).dis r = D := dis_eq_of_mem hrD
        rw [← h3]
        exact dis_symm h1
      exact Finset.mem_compl.mp hvD h2)
    refine ⟨l ++ l', validSeq_append.mpr ⟨hl, ?_⟩, ?_⟩
    · rw [Finset.empty_union, hlR]
      exact hl'
    · rw [List.toFinset_append, hlR]
      exact hl'D
  · rw [dis_eq_of_mem (A := A.fixG Dᶜ) (by rw [dis_fixG_compl hdW]; exact hx),
      dis_fixG_compl hdW]

/-! ## The ID check through fixing -/

variable (A)

/-- One step up from `b` to a parent `a` outside `X`. -/
def upOut (X : Finset O) (b a : O) : Prop := A.dir a b ∧ a ∉ X

instance (X : Finset O) : DecidableRel (A.upOut X) :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

/-- **`Y*`**: the ancestors of `Y` in `A` restricted to `Xᶜ` (`Y` included). -/
def ystar (X Y : Finset O) : Finset O := Computable.reachSet (A.upOut X) Y

/-- The districts of the induced graph on `S`: the arcs inside `S` are those of
`A.fixG Sᶜ`. -/
def districtsIn (S : Finset O) : Finset (Finset O) :=
  S.image (fun v => (A.fixG Sᶜ).dis v)

/-- **The ID check read through fixing** (the condition of the source's
`thm:1-line-id`): every district of the induced graph on `Y*` is reachable. -/
def idCheckF (X Y : Finset O) : Bool :=
  decide (∀ D ∈ A.districtsIn (A.ystar X Y), A.reachCheck D = true)

variable {A}

theorem mem_ystar {X Y : Finset O} {v : O} :
    v ∈ A.ystar X Y ↔ ∃ y ∈ Y, Relation.ReflTransGen (A.upOut X) y v :=
  Computable.mem_reachSet _ _ _

/-- `idCheckF` says yes exactly when every district of `Y*` is reachable. -/
theorem idCheckF_iff_reachable (X Y : Finset O) :
    A.idCheckF X Y = true ↔ ∀ D ∈ A.districtsIn (A.ystar X Y), A.Reachable D := by
  unfold idCheckF
  rw [decide_eq_true_iff]
  exact forall₂_congr fun D _ => reachCheck_iff D

end PearlDoCalculus.ADMG
