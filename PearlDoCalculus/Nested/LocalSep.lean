/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.Nested.KernelCalc

/-!
# Local m-separations in a fixed graph

`docs/design-phase3b.md`, item 1, step B: the m-separations in `G^{|W}` that the general
invariance theorem and the nested factorization use, and topological lists. No augmented
graph is needed: each separation is proved with the ball of `ADMG.msep_iff_ball`.

**The ball stays in a district** (`msep_of_district`). Let `S` be ancestral in `G = A.fixG W`
and `x ∈ S` a random vertex with no child in `S`. Let `D ∋ x` be a set of random vertices
of `S` closed under the arcs inside `S`, and `Z ⊆ S` contain `D ∖ {x}` and every parent of
`D`. Then the ball from `x` given `Z` reaches only `D`, members of `Z` entered by a tail,
and vertices outside `S` entered by an arrowhead: from a vertex outside an ancestral set
that contains `Z` the ball can only go down, and never comes back. So `x` is m-separated
from every vertex of `S` outside `D ∪ Z`.

Three instances, the checks C1, C1' and C2 of the design note:
* **the ordered local separation** (`local_msep`): with `D` the district of `t` in the
  graph induced on `S`, `t` is separated from the rest of `S` by its Markov blanket there,
  `A.mb (W ∪ Sᶜ) t`;
* **the local separation of a fixable vertex** (`nd_msep`): with `S` the non-descendants
  of `t` and `t`, the Markov blanket is `A.mb W t` (`mb_compl_desc`);
* **the adjacent swap** (`swap_msep`): two childless vertices of `S` in different districts
  are separated by the rest of `S`.

**Topological lists** (`IsTopo`: no edge from a later to an earlier vertex) exist for every
set (`exists_topo`), also with the non-descendants of a vertex `t` first, then `t`, then
its descendants (`exists_friendly`). In a topological list, a vertex and the ones before it,
with `W`, form an ancestral set in which the vertex has no child (`isAncestral_preL`).

**The sets of `lem:permute`** (the check C4). For fixable `r ≠ s` in the same district,
`{s} ∪ (mb(s) ∖ {r}) = mb(r)` (`insert_mb_erase`) and the blanket of `s` after fixing `r` is
inside `mb(s) ∖ {r}` (`mb_insert_subset`); a Markov blanket of a fixable vertex has no
descendant of it (`disjoint_mb_desc`); a district that misses `r` is unchanged by fixing `r`
(`dis_fixG_insert`).

**Main definitions.** `ADMG.IsAncestral`, `ADMG.IsTopo`.

**Main results.** `ADMG.msep_of_district`, `ADMG.local_msep`, `ADMG.nd_msep`,
`ADMG.swap_msep`, `ADMG.exists_topo`, `ADMG.exists_friendly`, `ADMG.isAncestral_preL`,
`ADMG.insert_mb_erase`, `ADMG.mb_insert_subset`, `ADMG.disjoint_mb_desc`,
`ADMG.dis_fixG_insert`.
-/

@[expose] public section

namespace PearlDoCalculus.ADMG

variable {O : Type*} [DecidableEq O] [Fintype O]

/-- **An ancestral set**: it contains every parent of its members. -/
def IsAncestral (G : ADMG O) (S : Finset O) : Prop := ∀ a b, G.dir a b → b ∈ S → a ∈ S

/-- **A topological list**: no edge from a later vertex to an earlier one. -/
def IsTopo (G : ADMG O) (o : List O) : Prop := o.Pairwise fun a b => ¬ G.dir b a

/-! ## Graph facts -/

section graph

variable {G : ADMG O}

/-- An ancestor of a member of an ancestral set is in it. -/
theorem mem_of_reaches {S : Finset O} (hS : G.IsAncestral S) {a b : O}
    (h : Relation.ReflTransGen G.dir a b) (hb : b ∈ S) : a ∈ S := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact hb
  | head hac _ ih => exact hS _ _ hac ih

theorem dir_irrefl' (G : ADMG O) (a : O) : ¬ G.dir a a :=
  fun h => lt_irrefl _ (G.rank_strict_mono _ _ h)

/-- No edge back from a descendant. -/
theorem not_dir_of_mem_desc {a b : O} (h : a ∈ G.desc b) : ¬ G.dir a b := fun hab =>
  lt_irrefl _ (lt_of_le_of_lt (rank_le_of_mem_desc h) (G.rank_strict_mono _ _ hab))

end graph

/-! ## The ball in a district -/

section ball

variable (A : ADMG O) {W : Finset O}

/-- **A separation from an invariant**: a set of ball states that contains the first moves
from `x`, is closed under moves, and has no state at `Y`. -/
theorem msepSet_of_inv {B : ADMG O} {Z Y : Finset O} {x : O} (Inv : O × Bool → Prop)
    (hstart : ∀ s, B.mStart x s → Inv s) (hstep : ∀ s t, Inv s → B.mNext Z s t → Inv t)
    (hY : ∀ y ∈ Y, ∀ j, ¬ Inv (y, j)) (hxY : x ∉ Y) : B.MSepSet Z {x} Y := by
  intro x' hx' y hy
  rw [Finset.mem_singleton.mp hx', msep_iff_ball]
  refine ⟨fun h => hxY (h ▸ hy), fun s hs j hr => hY y hy j ?_⟩
  have key : ∀ t, Relation.ReflTransGen (B.mNext Z) s t → Inv t := by
    intro t ht
    induction ht with
    | refl => exact hstart s hs
    | tail _ hn ih => exact hstep _ _ ih hn
  exact key _ hr

/-- **The ball stays in a district.** See the module docstring. -/
theorem msep_of_district {S D Z Y : Finset O} {x : O}
    (hS : (A.fixG W).IsAncestral S) (hxW : x ∉ W) (hch : ∀ c ∈ S, ¬ (A.fixG W).dir x c)
    (hxD : x ∈ D) (hDW : ∀ d ∈ D, d ∉ W)
    (hbi : ∀ d ∈ D, ∀ w ∈ S, (A.fixG W).bi d w → w ∈ D)
    (hZS : Z ⊆ S) (hxZ : x ∉ Z) (hDZ : ∀ d ∈ D, d ≠ x → d ∈ Z)
    (hpa : ∀ p d, d ∈ D → (A.fixG W).dir p d → p ∈ Z)
    (hY : ∀ y ∈ Y, y ∈ S ∧ y ∉ D ∧ y ∉ Z) :
    ((A.fixG W).augW W).MSepSet Z {x} Y := by
  set G := A.fixG W
  set B := G.augW W
  let Inv : O × Bool → Prop := fun s =>
    (s.1 ∉ S ∧ s.2 = true) ∨ s.1 ∈ D ∨ (s.1 ∈ Z ∧ s.2 = false)
  have hreach : ∀ a z, Relation.ReflTransGen B.dir a z → z ∈ Z → a ∈ S :=
    fun a z h hz => mem_of_reaches hS h (hZS hz)
  -- moves out of a vertex of `D`, by an arrowhead at it or from `x`
  have fromD : ∀ a w o j, a ∈ D → B.Step a w o j → (o = false → a = x) → Inv (w, j) := by
    intro a w o j ha hst ho
    rcases hst with ⟨e, rfl, rfl⟩ | ⟨e, -, rfl⟩ | ⟨e, -, rfl⟩
    · obtain rfl := ho rfl
      exact Or.inl ⟨fun hw => hch w hw e, rfl⟩
    · exact Or.inr (Or.inr ⟨hpa w a ha e, rfl⟩)
    · rcases e with e | ⟨haW, -, -⟩
      · by_cases hw : w ∈ S
        · exact Or.inr (Or.inl (hbi a ha w hw e))
        · exact Or.inl ⟨hw, rfl⟩
      · exact absurd haW (hDW a ha)
  refine msepSet_of_inv Inv (fun s ⟨o, hs⟩ => fromD x s.1 o s.2 hxD hs fun _ => rfl) ?_ ?_ ?_
  · rintro ⟨a, b⟩ ⟨w, j⟩ hinv ⟨o, hst, hpass⟩
    rcases hinv with ⟨haS, hb⟩ | ha | ⟨haZ, hb⟩
    · simp only at haS hb
      subst hb
      cases o with
      | true => exact absurd (hreach a _ hpass.choose_spec.2 hpass.choose_spec.1) haS
      | false =>
        rcases hst with ⟨e, -, rfl⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩
        · exact Or.inl ⟨fun hw => haS (hS _ _ e hw), rfl⟩
        · cases h
        · cases h
    · simp only at ha
      by_cases hax : a = x
      · exact fromD a w o j ha hst fun _ => hax
      · have haZ := hDZ a ha hax
        refine fromD a w o j ha hst fun ho => ?_
        subst ho
        cases b <;> exact absurd haZ hpass
    · simp only at haZ hb
      subst hb
      cases o <;> exact absurd haZ hpass
  · intro y hy j hinv
    obtain ⟨hyS, hyD, hyZ⟩ := hY y hy
    rcases hinv with ⟨h, -⟩ | h | ⟨h, -⟩
    exacts [h hyS, hyD h, hyZ h]
  · exact fun h => (hY x h).2.1 hxD

/-- The district of a random vertex `t` of `S` in the graph induced on `S`. -/
private theorem dis_facts {S : Finset O} {t : O} (ht : t ∈ S) (htW : t ∉ W) :
    let D := (A.fixG (W ∪ Sᶜ)).dis t
    (∀ d ∈ D, d ∈ S ∧ d ∉ W) ∧ ∀ d ∈ D, ∀ w ∈ S, (A.fixG W).bi d w → w ∈ D := by
  intro D
  have htW' : t ∉ W ∪ Sᶜ := by simp [htW, ht]
  have hmem : ∀ d ∈ D, d ∈ S ∧ d ∉ W := fun d hd => by
    have := notMem_of_mem_dis_fixG htW' hd
    simp only [Finset.mem_union, Finset.mem_compl, not_or, not_not] at this
    exact ⟨this.2, this.1⟩
  refine ⟨hmem, fun d hd w hw e => ?_⟩
  obtain ⟨hdS, hdW⟩ := hmem d hd
  exact mem_dis.mpr ((mem_dis.mp hd).tail ⟨e.1, by simp [hdW, hdS], by simp [e.2.2, hw]⟩)

/-- **The ordered local m-separation** (the check C1): in an ancestral set `S`, a random
vertex `t` with no child in `S` is separated from the rest of `S` by its Markov blanket in
the graph induced on `S`. -/
theorem local_msep {S : Finset O} {t : O} (hS : (A.fixG W).IsAncestral S) (ht : t ∈ S)
    (htW : t ∉ W) (hch : ∀ c ∈ S, ¬ (A.fixG W).dir t c) :
    ((A.fixG W).augW W).MSepSet (A.mb (W ∪ Sᶜ) t) {t}
      (S \ insert t (A.mb (W ∪ Sᶜ) t)) := by
  obtain ⟨hmem, hbi⟩ := dis_facts A ht htW
  set D := (A.fixG (W ∪ Sᶜ)).dis t
  have hpa : ∀ p d, d ∈ D → (A.fixG W).dir p d → p ∈ A.mb (W ∪ Sᶜ) t := fun p d hd e =>
    Finset.mem_union_left _ (mem_paSet.mpr ⟨d, hd, e.1, by simp [(hmem d hd).2, (hmem d hd).1]⟩)
  refine msep_of_district A hS htW hch (self_mem_dis t)
    (fun d hd => (hmem d hd).2) hbi ?_ ?_ ?_ hpa ?_
  · intro v hv
    rcases Finset.mem_union.mp hv with h | h
    · obtain ⟨d, hd, e⟩ := mem_paSet.mp h
      exact hS _ _ ⟨e.1, (hmem d hd).2⟩ (hmem d hd).1
    · exact (hmem v (Finset.mem_erase.mp h).2).1
  · intro h
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨d, hd, e⟩ := mem_paSet.mp h
      exact hch d (hmem d hd).1 ⟨e.1, (hmem d hd).2⟩
    · exact (Finset.mem_erase.mp h).1 rfl
  · exact fun d hd hdt => Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hdt, hd⟩)
  · intro y hy
    obtain ⟨hyS, hy'⟩ := Finset.mem_sdiff.mp hy
    simp only [Finset.mem_insert, not_or] at hy'
    refine ⟨hyS, fun hyD => hy'.2 (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hy'.1, hyD⟩)),
      hy'.2⟩

/-- **The adjacent swap** (the check C2): two childless vertices of an ancestral set, in
different districts, are separated by the rest of the set. -/
theorem swap_msep {S : Finset O} {u v : O} (hS : (A.fixG W).IsAncestral S) (hu : u ∈ S)
    (huW : u ∉ W) (hv : v ∈ S) (huv : u ≠ v) (hchu : ∀ c ∈ S, ¬ (A.fixG W).dir u c)
    (hchv : ∀ c ∈ S, ¬ (A.fixG W).dir v c) (hdis : v ∉ (A.fixG W).dis u) :
    ((A.fixG W).augW W).MSepSet (S \ {u, v}) {u} {v} := by
  obtain ⟨hmem, hbi⟩ := dis_facts A hu huW
  set D := (A.fixG (W ∪ Sᶜ)).dis u
  have hvD : v ∉ D := fun h => hdis (dis_fixG_mono Finset.subset_union_left u h)
  refine msep_of_district A hS huW hchu (self_mem_dis u)
    (fun d hd => (hmem d hd).2) hbi Finset.sdiff_subset (by simp) ?_ ?_ ?_
  · intro d hd hdu
    refine Finset.mem_sdiff.mpr ⟨(hmem d hd).1, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hdu, fun h => hvD (h ▸ hd)⟩
  · intro p d hd e
    have hpS := hS _ _ e (hmem d hd).1
    refine Finset.mem_sdiff.mpr ⟨hpS, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => hchu d (hmem d hd).1 (h ▸ e), fun h => hchv d (hmem d hd).1 (h ▸ e)⟩
  · intro y hy
    obtain rfl := Finset.mem_singleton.mp hy
    exact ⟨hv, hvD, by simp⟩

end ball

/-! ## Districts and blankets of fixable vertices -/

section blanket

variable {A : ADMG O} {W : Finset O}

/-- **A district is unchanged by fixing more vertices outside it.** -/
theorem dis_fixG_eq {W' : Finset O} {t : O} (ht : t ∉ W) (hWW' : W ⊆ W')
    (hW' : ∀ w ∈ W', w ∉ (A.fixG W).dis t) : (A.fixG W').dis t = (A.fixG W).dis t := by
  refine Finset.Subset.antisymm (dis_fixG_mono hWW' t) ?_
  have h1 : W' ⊆ ((A.fixG W).dis t)ᶜ := fun w hw => Finset.mem_compl.mpr (hW' w hw)
  calc (A.fixG W).dis t = (A.fixG ((A.fixG W).dis t)ᶜ).dis t := (dis_fixG_compl ht).symm
    _ ⊆ (A.fixG W').dis t := dis_fixG_mono h1 t

/-- **A district that misses `r` is unchanged by fixing `r`.** -/
theorem dis_fixG_insert {r t : O} (ht : t ∉ W) (hr : r ∉ (A.fixG W).dis t) :
    (A.fixG (insert r W)).dis t = (A.fixG W).dis t :=
  dis_fixG_eq ht (Finset.subset_insert r W) fun w hw => by
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact hr
    · exact fun h => notMem_of_mem_dis_fixG ht h hw

/-- In the district of a fixable vertex, only the vertex is its descendant. -/
theorem eq_of_mem_dis_desc {t d : O} (ht : A.Fixable W t) (hd : d ∈ (A.fixG W).dis t)
    (hd' : d ∈ (A.fixG W).desc t) : d = t := (fixable_iff.mp ht).2 d hd' hd

/-- A fixable vertex is not a parent of its district. -/
theorem notMem_paSet_dis {t : O} (ht : A.Fixable W t) :
    t ∉ (A.fixG W).paSet ((A.fixG W).dis t) := fun h => by
  obtain ⟨d, hd, e⟩ := mem_paSet.mp h
  obtain rfl := eq_of_mem_dis_desc ht hd (mem_desc.mpr (.single e))
  exact dir_irrefl' _ _ e

/-- **The Markov blanket of a fixable vertex has no descendant of it.** -/
theorem disjoint_mb_desc {t : O} (ht : A.Fixable W t) :
    Disjoint (A.mb W t) ((A.fixG W).desc t) := by
  rw [Finset.disjoint_left]
  intro v hv hvd
  rcases Finset.mem_union.mp hv with h | h
  · obtain ⟨d, hd, e⟩ := mem_paSet.mp h
    obtain rfl := eq_of_mem_dis_desc ht hd (desc_trans hvd (mem_desc.mpr (.single e)))
    exact not_dir_of_mem_desc hvd e
  · obtain ⟨hvt, hvD⟩ := Finset.mem_erase.mp h
    exact hvt (eq_of_mem_dis_desc ht hvD hvd)

/-- The non-descendants of `t`, and `t`. -/
def ndSet (A : ADMG O) (W : Finset O) (t : O) : Finset O := insert t ((A.fixG W).desc t)ᶜ

theorem isAncestral_ndSet (t : O) : (A.fixG W).IsAncestral (A.ndSet W t) := by
  intro a b e hb
  simp only [ndSet, Finset.mem_insert, Finset.mem_compl] at hb ⊢
  right
  intro ha
  rcases hb with rfl | hb
  · exact not_dir_of_mem_desc ha e
  · exact hb (desc_trans ha (mem_desc.mpr (.single e)))

theorem not_dir_ndSet (t : O) : ∀ c ∈ A.ndSet W t, ¬ (A.fixG W).dir t c := by
  intro c hc e
  simp only [ndSet, Finset.mem_insert, Finset.mem_compl] at hc
  rcases hc with rfl | hc
  · exact dir_irrefl' _ _ e
  · exact hc (mem_desc.mpr (.single e))

/-- **The blanket in the graph induced on the non-descendants is the Markov blanket.** -/
theorem mb_compl_desc {t : O} (ht : A.Fixable W t) : A.mb (W ∪ (A.ndSet W t)ᶜ) t = A.mb W t := by
  have htW := ht.1
  have hdis : (A.fixG (W ∪ (A.ndSet W t)ᶜ)).dis t = (A.fixG W).dis t := by
    refine dis_fixG_eq htW Finset.subset_union_left fun w hw hwD => ?_
    rcases Finset.mem_union.mp hw with hw | hw
    · exact notMem_of_mem_dis_fixG htW hwD hw
    · simp only [ndSet, Finset.mem_compl, Finset.mem_insert, not_or, not_not] at hw
      exact hw.1 (eq_of_mem_dis_desc ht hwD hw.2)
  unfold mb
  rw [hdis]
  congr 1
  ext p
  simp only [mem_paSet]
  refine exists_congr fun d => and_congr_right fun hd => ⟨fun e => ⟨e.1, (Finset.notMem_union.mp
    e.2).1⟩, fun e => ⟨e.1, Finset.notMem_union.mpr ⟨e.2, ?_⟩⟩⟩
  simp only [ndSet, Finset.mem_compl, Finset.mem_insert, not_or, not_not]
  intro h
  exact h.1 (eq_of_mem_dis_desc ht hd h.2)

/-- **The local separation of a fixable vertex** (the check C1'): it is separated from its
other non-descendants by its Markov blanket. -/
theorem nd_msep {t : O} (ht : A.Fixable W t) :
    ((A.fixG W).augW W).MSepSet (A.mb W t) {t} (A.ndSet W t \ insert t (A.mb W t)) := by
  have := local_msep A (isAncestral_ndSet t) (Finset.mem_insert_self t _) ht.1
    (not_dir_ndSet t)
  rwa [mb_compl_desc ht] at this

/-- **The sets of `lem:permute`, same district**: `{s} ∪ (mb(s) ∖ {r}) = mb(r)`. -/
theorem insert_mb_erase {r s : O} (hr : A.Fixable W r) (hs : A.Fixable W s) (hrs : r ≠ s)
    (hsd : s ∈ (A.fixG W).dis r) : insert s ((A.mb W s).erase r) = A.mb W r := by
  have hD : (A.fixG W).dis s = (A.fixG W).dis r := dis_eq_of_mem hsd
  have hrD : r ∈ (A.fixG W).dis s := hD ▸ self_mem_dis r
  have hrpa := notMem_paSet_dis hr
  unfold mb
  rw [hD]
  ext v
  simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_union]
  constructor
  · rintro (rfl | ⟨hvr, h | ⟨hvs, hvD⟩⟩)
    · exact Or.inr ⟨fun h => hrs h.symm, hsd⟩
    · exact Or.inl h
    · exact Or.inr ⟨hvr, hvD⟩
  · rintro (h | ⟨hvr, hvD⟩)
    · by_cases hvs : v = s
      · exact Or.inl hvs
      · exact Or.inr ⟨fun h' => hrpa (h' ▸ h), Or.inl h⟩
    · by_cases hvs : v = s
      · exact Or.inl hvs
      · exact Or.inr ⟨hvr, Or.inr ⟨hvs, hvD⟩⟩

/-- **The blanket of `s` after fixing `r`, same district**, lies in `mb(s) ∖ {r}`. -/
theorem mb_insert_subset {r s : O} (hr : A.Fixable W r) (hrs : r ≠ s) (hsW : s ∉ W)
    (hsd : s ∈ (A.fixG W).dis r) :
    A.mb (insert r W) s ⊆ (A.mb W s).erase r := by
  have hD : (A.fixG W).dis s = (A.fixG W).dis r := dis_eq_of_mem hsd
  have hsub : (A.fixG (insert r W)).dis s ⊆ (A.fixG W).dis s :=
    dis_fixG_mono (Finset.subset_insert r W) s
  intro v hv
  rcases Finset.mem_union.mp hv with h | h
  · obtain ⟨d, hd, e⟩ := mem_paSet.mp h
    have hdD : d ∈ (A.fixG W).dis s := hsub hd
    refine Finset.mem_erase.mpr ⟨fun hvr => ?_, Finset.mem_union_left _ (mem_paSet.mpr
      ⟨d, hdD, e.1, fun hw => e.2 (Finset.mem_insert_of_mem hw)⟩)⟩
    subst hvr
    exact notMem_paSet_dis hr (mem_paSet.mpr ⟨d, hD ▸ hdD, e.1,
      fun hw => e.2 (Finset.mem_insert_of_mem hw)⟩)
  · obtain ⟨hvs, hvD⟩ := Finset.mem_erase.mp h
    have hsW' : s ∉ insert r W := by
      simp only [Finset.mem_insert, not_or]
      exact ⟨fun h => hrs h.symm, hsW⟩
    have hvr : v ≠ r := fun h' =>
      notMem_of_mem_dis_fixG hsW' hvD (h' ▸ Finset.mem_insert_self r W)
    exact Finset.mem_erase.mpr ⟨hvr, Finset.mem_union_right _
      (Finset.mem_erase.mpr ⟨hvs, hsub hvD⟩)⟩

end blanket

/-! ## Topological lists -/

section topo

variable {G : ADMG O}

/-- **Every set has a topological list**: put a vertex of largest rank last. -/
theorem exists_topo (G : ADMG O) (S : Finset O) :
    ∃ o : List O, o.Nodup ∧ o.toFinset = S ∧ G.IsTopo o := by
  induction S using Finset.strongInduction with
  | H S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact ⟨[], List.nodup_nil, rfl, List.Pairwise.nil⟩
    · obtain ⟨v, hv, hmax⟩ := Finset.exists_max_image S G.rank hne
      obtain ⟨o, hnd, hset, htopo⟩ := ih (S.erase v) (Finset.erase_ssubset hv)
      refine ⟨o ++ [v], ?_, ?_, ?_⟩
      · refine List.nodup_append.mpr ⟨hnd, List.nodup_singleton v, ?_⟩
        intro a ha b hb hab
        rw [List.mem_singleton.mp hb] at hab
        have : a ∈ S.erase v := hset ▸ List.mem_toFinset.mpr ha
        exact (Finset.mem_erase.mp this).1 hab
      · rw [List.toFinset_append, hset]
        ext w
        simp only [Finset.mem_union, Finset.mem_erase, List.toFinset_cons, List.toFinset_nil,
          Finset.mem_insert, Finset.notMem_empty, or_false]
        constructor
        · rintro (⟨-, h⟩ | rfl)
          exacts [h, hv]
        · intro hw
          by_cases hwv : w = v
          · exact Or.inr hwv
          · exact Or.inl ⟨hwv, hw⟩
      · refine List.pairwise_append.mpr ⟨htopo, List.pairwise_singleton _ v, ?_⟩
        intro a ha b hb e
        rw [List.mem_singleton.mp hb] at e
        have haS : a ∈ S := (Finset.mem_erase.mp (hset ▸ List.mem_toFinset.mpr ha)).2
        exact absurd (G.rank_strict_mono _ _ e) (not_lt.mpr (hmax a haS))

/-- **A friendly list for `t`**: the non-descendants of `t` in `S` first, then `t`, then its
other descendants in `S`, topological. -/
theorem exists_friendly (G : ADMG O) (S : Finset O) {t : O} (ht : t ∈ S) :
    ∃ o₁ o₂ : List O, (o₁ ++ t :: o₂).Nodup ∧ (o₁ ++ t :: o₂).toFinset = S ∧
      G.IsTopo (o₁ ++ t :: o₂) ∧ o₁.toFinset = S \ G.desc t := by
  obtain ⟨o₁, hnd₁, hs₁, ht₁⟩ := exists_topo G (S \ G.desc t)
  obtain ⟨o₂, hnd₂, hs₂, ht₂⟩ := exists_topo G ((S ∩ G.desc t).erase t)
  have hmem₁ : ∀ a ∈ o₁, a ∈ S ∧ a ∉ G.desc t := fun a ha => by
    have := hs₁ ▸ List.mem_toFinset.mpr ha
    exact Finset.mem_sdiff.mp this
  have hmem₂ : ∀ a ∈ o₂, a ≠ t ∧ a ∈ S ∧ a ∈ G.desc t := fun a ha => by
    have := hs₂ ▸ List.mem_toFinset.mpr ha
    simp only [Finset.mem_erase, Finset.mem_inter] at this
    exact ⟨this.1, this.2.1, this.2.2⟩
  refine ⟨o₁, o₂, ?_, ?_, ?_, hs₁⟩
  · refine List.nodup_append.mpr ⟨hnd₁, List.nodup_cons.mpr ⟨fun h => (hmem₂ t h).1 rfl, hnd₂⟩,
      ?_⟩
    intro a ha b hb hab
    subst hab
    rcases List.mem_cons.mp hb with rfl | hb
    · exact (hmem₁ a ha).2 (self_mem_desc a)
    · exact (hmem₁ a ha).2 (hmem₂ a hb).2.2
  · rw [List.toFinset_append, List.toFinset_cons, hs₁, hs₂]
    ext w
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase,
      Finset.mem_inter]
    constructor
    · rintro (⟨h, -⟩ | rfl | ⟨-, h, -⟩)
      exacts [h, ht, h]
    · intro hw
      by_cases hwd : w ∈ G.desc t
      · by_cases hwt : w = t
        · exact Or.inr (Or.inl hwt)
        · exact Or.inr (Or.inr ⟨hwt, hw, hwd⟩)
      · exact Or.inl ⟨hw, hwd⟩
  · refine List.pairwise_append.mpr ⟨ht₁, List.pairwise_cons.mpr ⟨fun b hb e => ?_, ht₂⟩, ?_⟩
    · exact not_dir_of_mem_desc (hmem₂ b hb).2.2 e
    · intro a ha b hb e
      have hbd : b ∈ G.desc t := by
        rcases List.mem_cons.mp hb with rfl | hb
        · exact self_mem_desc b
        · exact (hmem₂ b hb).2.2
      exact (hmem₁ a ha).2 (desc_trans hbd (mem_desc.mpr (.single e)))

omit [Fintype O] in
/-- What comes before a vertex that comes before `v` comes before `v`. -/
theorem preL_subset_preL {o : List O} {v b : O} (hb : b ∈ preL v o) : preL b o ⊆ preL v o := by
  induction o with
  | nil => simp [preL] at hb
  | cons a l ih =>
    by_cases hav : a = v
    · simp [preL, hav] at hb
    · have hb' : b = a ∨ b ∈ preL v l := by simpa [preL, hav] using hb
      by_cases hab : a = b
      · simp [preL, hab]
      · rw [show preL b (a :: l) = insert a (preL b l) by simp [preL, hab],
          show preL v (a :: l) = insert a (preL v l) by simp [preL, hav]]
        exact Finset.insert_subset_insert a (ih (hb'.resolve_left fun h => hab h.symm))

/-- In a topological list, a parent in the list comes before. -/
theorem mem_preL_of_dir {o : List O} (ho : G.IsTopo o) {v p : O} (hv : v ∈ o) (hp : p ∈ o)
    (e : G.dir p v) : p ∈ preL v o := by
  induction o with
  | nil => simp at hv
  | cons a l ih =>
    have hcons := List.pairwise_cons.mp ho
    unfold preL
    split_ifs with hav
    · subst hav
      rcases List.mem_cons.mp hp with rfl | hp
      · exact absurd e (dir_irrefl' G _)
      · exact absurd e (hcons.1 p hp)
    · rcases List.mem_cons.mp hp with rfl | hp
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (ih hcons.2
          ((List.mem_cons.mp hv).resolve_left fun h => hav h.symm) hp)

/-- In a topological list, no edge goes from a vertex to one before it. -/
theorem not_dir_preL {o : List O} (ho : G.IsTopo o) {v c : O} (hv : v ∈ o)
    (hc : c ∈ preL v o) : ¬ G.dir v c := by
  induction o with
  | nil => simp at hv
  | cons a l ih =>
    have hcons := List.pairwise_cons.mp ho
    unfold preL at hc
    split_ifs at hc with hav
    · simp at hc
    · have hvl : v ∈ l := (List.mem_cons.mp hv).resolve_left fun h => hav h.symm
      rcases Finset.mem_insert.mp hc with rfl | hc
      · exact hcons.1 v hvl
      · exact ih hcons.2 hvl hc

/-- **A vertex, the ones before it and `W` form an ancestral set** of `A.fixG W`, if the
list is topological and has every random parent; the vertex has no child in it. -/
theorem isAncestral_preL (A : ADMG O) {W : Finset O} {o : List O} (ho : (A.fixG W).IsTopo o)
    (hall : Wᶜ ⊆ o.toFinset) {v : O} (hv : v ∈ o) :
    (A.fixG W).IsAncestral (insert v (preL v o ∪ W)) ∧
      ∀ c ∈ insert v (preL v o ∪ W), ¬ (A.fixG W).dir v c := by
  have hpar : ∀ p b, (A.fixG W).dir p b → p ∈ W ∨ p ∈ o := fun p b _ => by
    by_cases hpW : p ∈ W
    · exact Or.inl hpW
    · exact Or.inr (List.mem_toFinset.mp (hall (Finset.mem_compl.mpr hpW)))
  constructor
  · intro p b e hb
    rcases hpar p b e with hpW | hpo
    · simp [hpW]
    · simp only [Finset.mem_insert, Finset.mem_union] at hb ⊢
      rcases hb with rfl | hb | hb
      · exact Or.inr (Or.inl (mem_preL_of_dir ho hv hpo e))
      · -- `b` comes before `v`, so `p` comes before `b`, hence before `v`
        refine Or.inr (Or.inl ?_)
        have hbo : b ∈ o := List.mem_toFinset.mp (preL_subset v o hb)
        have hpb := mem_preL_of_dir ho hbo hpo e
        exact preL_subset_preL hb hpb
      · exact absurd hb e.2
  · intro c hc e
    simp only [Finset.mem_insert, Finset.mem_union] at hc
    rcases hc with rfl | hc | hc
    · exact dir_irrefl' _ _ e
    · exact not_dir_preL ho hv hc e
    · exact e.2 hc

end topo

end PearlDoCalculus.ADMG
