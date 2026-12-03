/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.Nested.LocalSep
public import PearlDoCalculus.Nested.TianSeq

/-!
# Canonical district factors

`docs/design-phase3b.md`, item 1, step C, and item 2, first direction. For a kernel `q`
after fixing `W` and a topological list `o` of its random vertices, the **district factor**
of a set `D` is the product of the chain-rule factors `q(x_v | x_pre(v))` of its members
(`distK`). Then:

* the kernel is the product of the factors of the districts (`prod_distK`, the chain rule);
* under the global Markov property each chain-rule factor of `v` is the conditional of `v`
  given its Markov blanket in the set before it (`chainK_eq_mb`, by `local_msep`), so the
  factor of a district `D` depends only on `D` and its parents (`dependsOn_distK`);
* each district factor sums to one over the district (`sumOut_distK`);
* **the district factors do not depend on the list** (`distK_order`, the content of the
  source's Lemma 15). The last vertex `x` of one list has no child, so it can be moved to
  the end of the other list by swaps with its successors (`bubble`); a swap of two vertices
  in different districts changes neither factor, by the adjacent-swap separation
  (`swap_msep`), and a swap inside a district changes the two factors but not their
  product, by the chain rule (`prod_swap`).

So **a globally nested Markov law nested-factorizes** (`nestedFactorizes_of_nestedMarkov`),
even with factors that are kernels, as the source's definition asks
(`NestedFactorizesK`, `nestedFactorizesK_of_nestedMarkov`).

**Main definitions.** `ADMG.distK`, `ADMG.GoodL`, `ADMG.NestedFactorizesK`.

**Main results.** `ADMG.posKern_fixSeqK`, `ADMG.prod_distK`, `ADMG.chainK_eq_mb`,
`ADMG.dependsOn_distK`, `ADMG.sumOut_distK`, `ADMG.prod_swap`, `ADMG.bubble`,
`ADMG.distK_order`, `ADMG.nestedFactorizes_of_nestedMarkov`,
`ADMG.nestedFactorizesK_of_nestedMarkov`.
-/

@[expose] public section

open PearlDoCalculus.DAG.CausalModel
open scoped ENNReal

namespace PearlDoCalculus.ADMG

variable {O : Type*} [DecidableEq O] [Fintype O] {α : O → Type*}

/-- **The district factor** of `D` along `o`: the product of the chain-rule factors of its
members. -/
noncomputable def distK (W : Finset O) (q : Kern α) (o : List O) (D : Finset O) : Kern α :=
  fun x => ∏ v ∈ D, chainK W q o v x

/-- **The nested factorization with kernels** (the source's `dfn:factorization-definition`
literally): the factors also sum to one over their district. -/
def NestedFactorizesK (A : ADMG O) (p : Kern α) : Prop :=
  ∀ l, A.ValidSeq ∅ l → ∃ f : Finset O → Kern α,
    (∀ D ∈ A.districtsIn l.toFinsetᶜ, DependsOn (f D) (D ∪ (A.fixG l.toFinset).paSet D) ∧
      ∀ x, sumOut D (f D) x = 1) ∧
    ∀ x, A.fixSeqK ∅ l p x = ∏ D ∈ A.districtsIn l.toFinsetᶜ, f D x

/-- **A good list** for the kernels after `W`: distinct random vertices, topological in
`A.fixG W`, whose set with `W` is ancestral. -/
def GoodL (A : ADMG O) (W : Finset O) (o : List O) : Prop :=
  o.Nodup ∧ (A.fixG W).IsTopo o ∧ (∀ v ∈ o, v ∉ W) ∧ (A.fixG W).IsAncestral (o.toFinset ∪ W)

variable (A : ADMG O) {W : Finset O} {q : Kern α}

/-! ## Fixing along a sequence keeps a positive kernel -/

/-- **Fixing along a valid sequence keeps a positive kernel.** -/
theorem posKern_fixSeqK : ∀ (l : List O) {W : Finset O} {q : Kern α}, PosKern W q →
    A.ValidSeq W l → PosKern (W ∪ l.toFinset) (A.fixSeqK W l q)
  | [], W, q, hq, _ => by simpa using hq
  | r :: l, W, q, hq, hl => by
    have h := posKern_fixSeqK l (A.posKern_fixK hq hl.1) hl.2
    rw [show insert r W ∪ l.toFinset = W ∪ (r :: l).toFinset by
      ext v; simp only [Finset.mem_union, Finset.mem_insert, List.toFinset_cons]; tauto] at h
    exact h

/-- A positive law is a positive kernel with nothing fixed. -/
theorem posKern_pmf (P : PMF (Assignment (α := α) (Finset.univ : Finset O)))
    (hpos : ∀ x, P x ≠ 0) : PosKern ∅ (⇑P) := by
  refine ⟨hpos, fun x => ?_⟩
  rw [margK_eq, show (∅ : Finset O)ᶜ \ ∅ = Finset.univ by simp]
  exact sumOut_pmf_univ P x

/-! ## The product over districts -/

/-- **A product over the random vertices is a product over the districts.** -/
theorem prod_districtsIn (f : O → ℝ≥0∞) :
    ∏ v ∈ Wᶜ, f v = ∏ D ∈ A.districtsIn Wᶜ, ∏ v ∈ D, f v := by
  unfold districtsIn
  rw [compl_compl]
  rw [← Finset.prod_fiberwise_of_maps_to (s := Wᶜ) (t := Wᶜ.image fun v => (A.fixG W).dis v)
    (g := fun v => (A.fixG W).dis v) (fun v hv => Finset.mem_image_of_mem _ hv)]
  refine Finset.prod_congr rfl fun D hD => ?_
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hD
  have hdW : d ∉ W := Finset.mem_compl.mp hd
  congr 1
  ext v
  simp only [Finset.mem_filter, Finset.mem_compl]
  constructor
  · rintro ⟨-, h⟩
    rw [← h]
    exact self_mem_dis v
  · intro hv
    exact ⟨notMem_of_mem_dis_fixG hdW hv, dis_eq_of_mem hv⟩

/-- **The kernel is the product of its district factors** (the chain rule). -/
theorem prod_distK (hq : PosKern W q) {o : List O} (ho : o.Nodup) (hset : o.toFinset = Wᶜ)
    (x) : q x = ∏ D ∈ A.districtsIn Wᶜ, distK W q o D x := by
  rw [← prod_chainK_eq hq ho (hset ▸ le_rfl) x, hset, prod_districtsIn A]
  rfl

/-! ## Good lists -/

section good

variable {A}

theorem GoodL.mem_preL_or_W {o : List O} (hg : A.GoodL W o) {v p : O} (hv : v ∈ o)
    (e : (A.fixG W).dir p v) : p ∈ preL v o ∨ p ∈ W := by
  rcases Finset.mem_union.mp (hg.2.2.2 p v e (Finset.mem_union_left _ (List.mem_toFinset.mpr
    hv))) with hp | hp
  · exact Or.inl (mem_preL_of_dir hg.2.1 hv (List.mem_toFinset.mp hp) e)
  · exact Or.inr hp

/-- **A vertex, the ones before it and `W` form an ancestral set** in which the vertex has
no child. -/
theorem GoodL.isAncestral_preL {o : List O} (hg : A.GoodL W o) {v : O} (hv : v ∈ o) :
    (A.fixG W).IsAncestral (insert v (preL v o ∪ W)) ∧
      ∀ c ∈ insert v (preL v o ∪ W), ¬ (A.fixG W).dir v c := by
  constructor
  · intro p b e hb
    simp only [Finset.mem_insert, Finset.mem_union] at hb ⊢
    rcases hb with rfl | hb | hb
    · exact (hg.mem_preL_or_W hv e).imp_left Or.inl |>.elim (fun h => Or.inr h)
        (fun h => Or.inr (Or.inr h))
    · have hbo : b ∈ o := List.mem_toFinset.mp (preL_subset v o hb)
      rcases hg.mem_preL_or_W hbo e with h | h
      · exact Or.inr (Or.inl (preL_subset_preL hb h))
      · exact Or.inr (Or.inr h)
    · exact absurd hb e.2
  · intro c hc e
    simp only [Finset.mem_insert, Finset.mem_union] at hc
    rcases hc with rfl | hc | hc
    · exact dir_irrefl' _ _ e
    · exact not_dir_preL hg.2.1 hv hc e
    · exact e.2 hc

/-- A list of all random vertices is good if it is topological. -/
theorem goodL_of_full {o : List O} (ho : o.Nodup) (hset : o.toFinset = Wᶜ)
    (htopo : (A.fixG W).IsTopo o) : A.GoodL W o := by
  refine ⟨ho, htopo, fun v hv => ?_, fun a b _ _ => ?_⟩
  · have : v ∈ Wᶜ := hset ▸ List.mem_toFinset.mpr hv
    exact Finset.mem_compl.mp this
  · rw [hset]
    by_cases ha : a ∈ W
    · exact Finset.mem_union_right _ ha
    · exact Finset.mem_union_left _ (Finset.mem_compl.mpr ha)

/-- Removing a last vertex with no child in the list keeps a good list. -/
theorem GoodL.of_concat {l : List O} {x : O} (hg : A.GoodL W (l ++ [x]))
    (hx : ∀ c ∈ l, ¬ (A.fixG W).dir x c) : A.GoodL W l := by
  obtain ⟨hnd, htopo, hW, hanc⟩ := hg
  refine ⟨(List.nodup_append.mp hnd).1, (List.pairwise_append.mp htopo).1,
    fun v hv => hW v (List.mem_append_left _ hv), fun a b e hb => ?_⟩
  have := hanc a b e (by
    rcases Finset.mem_union.mp hb with h | h
    · exact Finset.mem_union_left _ (by simp [List.mem_toFinset.mp h])
    · exact Finset.mem_union_right _ h)
  simp only [List.toFinset_append, Finset.mem_union, List.mem_toFinset, List.mem_singleton]
    at this ⊢
  rcases this with (h | rfl) | h
  · exact Or.inl h
  · rcases Finset.mem_union.mp hb with h | h
    · exact absurd e (hx b (List.mem_toFinset.mp h))
    · exact absurd h e.2
  · exact Or.inr h

end good

/-! ## District factors depend on the district and its parents -/

/-- **A chain-rule factor is the conditional given the Markov blanket in the set before
it**, under the global Markov property; and it depends only on the vertex and that
blanket. -/
theorem chainK_eq_mb (hq : PosKern W q) (hM : A.KGlobalMarkov W q) {o : List O}
    (hg : A.GoodL W o) {v : O} (hv : v ∈ o) :
    chainK W q o v = condK W {v} (A.mb (W ∪ (insert v (preL v o ∪ W))ᶜ) v) q ∧
      DependsOn (chainK W q o v) ({v} ∪ A.mb (W ∪ (insert v (preL v o ∪ W))ᶜ) v) := by
  set S := insert v (preL v o ∪ W)
  set M := A.mb (W ∪ Sᶜ) v
  obtain ⟨hanc, hch⟩ := hg.isAncestral_preL hv
  have hvW : v ∉ W := hg.2.2.1 v hv
  have hvS : v ∈ S := Finset.mem_insert_self v _
  have hsep := local_msep A hanc hvS hvW hch
  have hMS : M ⊆ S := by
    intro w hw
    rcases Finset.mem_union.mp hw with h | h
    · obtain ⟨d, hd, e⟩ := mem_paSet.mp h
      have hdS : d ∈ S ∧ d ∉ W := by
        have := notMem_of_mem_dis_fixG (by simp [hvW, hvS] : v ∉ W ∪ Sᶜ) hd
        simp only [Finset.mem_union, Finset.mem_compl, not_or, not_not] at this
        exact ⟨this.2, this.1⟩
      exact hanc _ _ ⟨e.1, hdS.2⟩ hdS.1
    · have := notMem_of_mem_dis_fixG (by simp [hvW, hvS] : v ∉ W ∪ Sᶜ)
        (Finset.mem_erase.mp h).2
      simp only [Finset.mem_union, Finset.mem_compl, not_or, not_not] at this
      exact this.2
  have hvM : v ∉ M := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨d, hd, e⟩ := mem_paSet.mp h
      have := notMem_of_mem_dis_fixG (by simp [hvW, hvS] : v ∉ W ∪ Sᶜ) hd
      simp only [Finset.mem_union, Finset.mem_compl, not_or, not_not] at this
      exact hch d this.2 ⟨e.1, this.1⟩
    · exact (Finset.mem_erase.mp h).1 rfl
  set B := S \ insert v M
  have hvB : Disjoint {v} B := by simp [B]
  have hvM' : Disjoint {v} M := by simp [hvM]
  have hBM : Disjoint B M := by
    rw [Finset.disjoint_left]
    intro w hw hwM
    exact (Finset.mem_sdiff.mp hw).2 (Finset.mem_insert_of_mem hwM)
  have hind := hM {v} B M hvB hvM' hBM hsep
  have hcross := cross_of_kIndep hq hvB hvM' hBM hind
  have hpre : preL v o ∪ W ⊆ M ∪ B := by
    intro w hw
    by_cases hwM : w ∈ M
    · exact Finset.mem_union_left _ hwM
    · refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem hw, ?_⟩)
      simp only [Finset.mem_insert, not_or]
      refine ⟨fun h => ?_, hwM⟩
      subst h
      rcases Finset.mem_union.mp hw with h | h
      · exact notMem_preL w o h
      · exact hvW h
  have hMpre : M ⊆ preL v o ∪ W := fun w hw => by
    have := hMS hw
    rcases Finset.mem_insert.mp this with rfl | h
    · exact absurd hw hvM
    · exact h
  have hcc := cross_of_cross hq (Finset.disjoint_left.mp hvB |> fun _ => hvB) hMpre
    (by intro w hw; have := hpre hw; simp only [Finset.mem_union] at this ⊢; tauto) hcross
  have heq : chainK W q o v = condK W {v} M q := by
    funext x
    unfold chainK condK
    rw [margK_congr (S := {v} ∪ preL v o) (S' := {v} ∪ (preL v o ∪ W)) (by
      intro w hw; simp [hw]) q, margK_congr (S := preL v o) (S' := preL v o ∪ W) (by
      intro w hw; simp [hw]) q]
    exact (ENNReal.div_eq_div_iff (margK_ne_zero hq _ x) (margK_ne_top hq _ x)
      (margK_ne_zero hq _ x) (margK_ne_top hq _ x)).mpr (by rw [mul_comm, hcc x, mul_comm])
  refine ⟨heq, heq ▸ dependsOn_condK_of_kIndep hq hvB hBM ?_ hind⟩
  intro w hw
  have hwS : w ∈ S := Finset.mem_insert_of_mem (Finset.mem_union_right _ hw)
  have hwv : w ≠ v := fun h => hvW (h ▸ hw)
  by_cases hwM : w ∈ M
  · exact Finset.mem_union_right _ hwM
  · refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hwS, ?_⟩))
    simp [hwv, hwM]

/-- **The factor of a district depends only on the district and its parents.** -/
theorem dependsOn_distK (hq : PosKern W q) (hM : A.KGlobalMarkov W q) {o : List O}
    (ho : o.Nodup) (hset : o.toFinset = Wᶜ) (htopo : (A.fixG W).IsTopo o) {d : O} (hd : d ∉ W) :
    DependsOn (distK W q o ((A.fixG W).dis d))
      ((A.fixG W).dis d ∪ (A.fixG W).paSet ((A.fixG W).dis d)) := by
  have hg := goodL_of_full ho hset htopo
  refine dependsOn_prod _ fun v hv => ?_
  have hvW : v ∉ W := notMem_of_mem_dis_fixG hd hv
  have hvo : v ∈ o := List.mem_toFinset.mp (hset ▸ Finset.mem_compl.mpr hvW)
  refine (A.chainK_eq_mb hq hM hg hvo).2.mono fun w hw => ?_
  set S := insert v (preL v o ∪ W)
  have hDv : (A.fixG W).dis v = (A.fixG W).dis d := dis_eq_of_mem hv
  rcases Finset.mem_union.mp hw with h | h
  · rw [Finset.mem_singleton.mp h]
    exact Finset.mem_union_left _ hv
  · rcases Finset.mem_union.mp h with h | h
    · obtain ⟨d', hd', e⟩ := mem_paSet.mp h
      have hd'D : d' ∈ (A.fixG W).dis v := dis_fixG_mono Finset.subset_union_left v hd'
      exact Finset.mem_union_right _ (mem_paSet.mpr ⟨d', hDv ▸ hd'D, e.1,
        fun hw' => e.2 (Finset.mem_union_left _ hw')⟩)
    · have := dis_fixG_mono (A := A) (Finset.subset_union_left (s₂ := Sᶜ)) v
        (Finset.mem_erase.mp h).2
      exact Finset.mem_union_left _ (hDv ▸ this)

/-! ## District factors sum to one -/

omit [Fintype O] in
/-- In a list, some member of a set has none of the set after it. -/
theorem exists_last {o : List O} {D : Finset O} (hD : D.Nonempty) :
    ∃ u ∈ D, ∀ v ∈ D, u ∉ preL v o := by
  obtain ⟨u, hu, hmax⟩ := Finset.exists_max_image D (fun v => (preL v o).card) hD
  refine ⟨u, hu, fun v hv hup => ?_⟩
  have hsub := preL_subset_preL hup
  have hlt : (preL u o).card < (preL v o).card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h =>
      notMem_preL u o (h ▸ hup)⟩)
  exact absurd (hmax v hv) (not_le.mpr hlt)

/-- **The chain-rule factors of any set of random vertices sum to one over it.** -/
theorem sumOut_prod_chainK (hq : PosKern W q) (o : List O) :
    ∀ D : Finset O, (∀ v ∈ D, v ∉ W) → ∀ x, sumOut D (fun z => ∏ v ∈ D, chainK W q o v z) x = 1
  := by
  intro D
  induction D using Finset.strongInduction with
  | H D ih =>
    intro hDW x
    rcases D.eq_empty_or_nonempty with rfl | hne
    · simp [sumOut_empty]
    · obtain ⟨u, hu, hlast⟩ := exists_last (o := o) hne
      have hsplit : D = insert u (D.erase u) := (Finset.insert_erase hu).symm
      have hfun : (fun z => ∏ v ∈ D, chainK W q o v z) =
          fun z => chainK W q o u z * ∏ v ∈ D.erase u, chainK W q o v z := funext fun z => by
        rw [← Finset.mul_prod_erase D _ hu]
      rw [show D = D.erase u ∪ {u} by rw [Finset.union_comm, ← Finset.insert_eq,
        Finset.insert_erase hu], sumOut_union (by simp)]
      rw [show (∏ v ∈ D.erase u ∪ {u}, chainK W q o v ·) = fun z =>
          chainK W q o u z * ∏ v ∈ D.erase u, chainK W q o v z by
        rw [show D.erase u ∪ {u} = D by rw [Finset.union_comm, ← Finset.insert_eq,
          Finset.insert_erase hu]]
        exact hfun]
      have hin : sumOut {u} (fun z => chainK W q o u z * ∏ v ∈ D.erase u, chainK W q o v z) =
          fun z => ∏ v ∈ D.erase u, chainK W q o v z := by
        funext z
        rw [sumOut_mul_const, sumOut_chainK hq (hDW u hu), one_mul]
        intro z' y
        refine Finset.prod_congr rfl fun v hv => ?_
        refine (dependsOn_chainK o v).setOn ?_ z' y
        rw [Finset.disjoint_singleton_left]
        simp only [Finset.mem_union, Finset.mem_insert, not_or]
        exact ⟨⟨fun h => (Finset.mem_erase.mp hv).1 h.symm, hlast v (Finset.mem_erase.mp hv).2⟩,
          hDW u hu⟩
      rw [hin]
      exact ih (D.erase u) (Finset.erase_ssubset hu) (fun v hv => hDW v (Finset.mem_of_mem_erase hv)) x

/-- **A district factor sums to one over the district.** -/
theorem sumOut_distK (hq : PosKern W q) (o : List O) {D : Finset O} (hDW : ∀ v ∈ D, v ∉ W)
    (x) : sumOut D (distK W q o D) x = 1 :=
  sumOut_prod_chainK hq o D hDW x

/-! ## The district factors do not depend on the list -/

section order

variable {A}

omit [Fintype O] in
/-- **A product that changes at two places only**: equal if the two changed factors are
equal one by one where only one of them is in the set, and their products where both are. -/
theorem prod_eq_of_pair {E : Finset O} {f g : O → ℝ≥0∞} {x y : O} (hxy : x ≠ y)
    (hfg : ∀ v ∈ E, v ≠ x → v ≠ y → f v = g v)
    (hboth : x ∈ E → y ∈ E → f x * f y = g x * g y)
    (hx : x ∈ E → y ∉ E → f x = g x) (hy : y ∈ E → x ∉ E → f y = g y) :
    ∏ v ∈ E, f v = ∏ v ∈ E, g v := by
  set E' := (E.erase x).erase y
  have hrest : ∏ v ∈ E', f v = ∏ v ∈ E', g v := Finset.prod_congr rfl fun v hv => by
    simp only [E', Finset.mem_erase] at hv
    exact hfg v hv.2.2 hv.2.1 hv.1
  by_cases hxE : x ∈ E <;> by_cases hyE : y ∈ E
  · have e : E = insert x (insert y E') := by
      simp only [E']
      rw [Finset.insert_erase (Finset.mem_erase.mpr ⟨Ne.symm hxy, hyE⟩), Finset.insert_erase hxE]
    have hx' : x ∉ insert y E' := by simp [E', hxy]
    have hy' : y ∉ E' := by simp [E']
    rw [e, Finset.prod_insert hx', Finset.prod_insert hy', Finset.prod_insert hx',
      Finset.prod_insert hy', ← mul_assoc, ← mul_assoc, hboth hxE hyE, hrest]
  · have e : E = insert x E' := by
      simp only [E']
      rw [Finset.erase_eq_of_notMem (by simp [hyE]), Finset.insert_erase hxE]
    have hx' : x ∉ E' := by simp [E']
    rw [e, Finset.prod_insert hx', Finset.prod_insert hx', hx hxE hyE, hrest]
  · have e : E = insert y E' := by
      simp only [E']
      rw [Finset.erase_eq_of_notMem hxE, Finset.insert_erase hyE]
    have hy' : y ∉ E' := by simp [E']
    rw [e, Finset.prod_insert hy', Finset.prod_insert hy', hy hyE hxE, hrest]
  · have e : E = E' := by
      simp only [E']
      rw [Finset.erase_eq_of_notMem hxE, Finset.erase_eq_of_notMem hyE]
    rw [e, hrest]

omit [Fintype O] in
theorem preL_swap_other {p s : List O} {x y v : O} (hvx : v ≠ x) (hvy : v ≠ y) :
    preL v (p ++ x :: y :: s) = preL v (p ++ y :: x :: s) := by
  by_cases hvp : v ∈ p
  · rw [preL_append_of_mem hvp, preL_append_of_mem hvp]
  · rw [preL_append_of_notMem hvp, preL_append_of_notMem hvp]
    simp only [preL, if_neg (Ne.symm hvx), if_neg (Ne.symm hvy), Finset.insert_comm]

/-- **One swap of adjacent vertices** with no edge from the first to the second: the
product of the chain-rule factors over a set that holds either both or neither of them,
when they share a district, does not change. -/
theorem prod_swap (hq : PosKern W q) (hM : A.KGlobalMarkov W q) {p s : List O} {x y : O}
    (hg : A.GoodL W (p ++ x :: y :: s)) (hxy : ¬ (A.fixG W).dir x y)
    (hxch : ∀ c ∈ p, ¬ (A.fixG W).dir x c) {D : Finset O}
    (hD : y ∈ (A.fixG W).dis x → (x ∈ D ↔ y ∈ D)) (E : Finset O)
    (hE : ∀ v, v ∈ E ↔ v ∈ D ∧ v ∈ (p ++ x :: y :: s)) (z) :
    ∏ v ∈ E, chainK W q (p ++ x :: y :: s) v z = ∏ v ∈ E, chainK W q (p ++ y :: x :: s) v z := by
  set L := p ++ x :: y :: s
  set L' := p ++ y :: x :: s
  have hg0 := hg
  obtain ⟨hnd, htopo, hW, hanc⟩ := hg
  have hxL : x ∈ L := by simp [L]
  have hyL : y ∈ L := by simp [L]
  have hndp := List.nodup_append.mp hnd
  have hxp : x ∉ p := fun h => hndp.2.2 x h x (by simp) rfl
  have hyp : y ∉ p := fun h => hndp.2.2 y h y (by simp) rfl
  have hxy' : x ≠ y := by
    have := (List.nodup_cons.mp hndp.2.1).1
    exact fun h => this (h ▸ List.mem_cons_self)
  set P := p.toFinset
  have hpx : preL x L = P := by
    rw [preL_append_of_notMem hxp]
    simp only [preL, ↓reduceIte, Finset.union_empty]
    rfl
  have hpy : preL y L = insert x P := by
    rw [preL_append_of_notMem hyp]
    simp only [preL, if_neg hxy', ↓reduceIte]
    ext w
    simp only [Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false, P]
    tauto
  have hpy' : preL y L' = P := by
    rw [preL_append_of_notMem hyp]
    simp only [preL, ↓reduceIte, Finset.union_empty]
    rfl
  have hpx' : preL x L' = insert y P := by
    rw [preL_append_of_notMem hxp]
    simp only [preL, if_neg (Ne.symm hxy'), ↓reduceIte]
    ext w
    simp only [Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false, P]
    tauto
  have m0 := fun S z => margK_ne_zero hq S z
  have mt := fun S z => margK_ne_top hq S z
  -- one of them only: then they are in different districts, and the swap separation
  -- leaves both factors unchanged
  have hsep : y ∉ (A.fixG W).dis x → chainK W q L x z = chainK W q L' x z ∧
      chainK W q L y z = chainK W q L' y z := by
    intro hdis
    have hxW : x ∉ W := hW x hxL
    have hyW : y ∉ W := hW y hyL
    set S := insert x (insert y (P ∪ W))
    have hpreP : ∀ b ∈ p, preL b L ⊆ P := fun b hb => by
      rw [preL_append_of_mem hb]
      exact preL_subset b p
    have hS : (A.fixG W).IsAncestral S := by
      intro a b e hb
      simp only [S, Finset.mem_insert, Finset.mem_union] at hb ⊢
      have hbL : b ∈ L ∨ b ∈ W := by
        rcases hb with rfl | rfl | hb | hb
        · exact Or.inl hxL
        · exact Or.inl hyL
        · exact Or.inl (by simp [L, List.mem_toFinset.mp hb])
        · exact Or.inr hb
      rcases hbL with hbL | hbW
      · rcases hg0.mem_preL_or_W hbL e with ha | ha
        · rcases hb with rfl | rfl | hb | hb
          · rw [hpx] at ha; exact Or.inr (Or.inr (Or.inl ha))
          · rw [hpy] at ha
            rcases Finset.mem_insert.mp ha with h | h
            · exact Or.inl h
            · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inl (hpreP b (List.mem_toFinset.mp hb) ha)))
          · exact absurd hb e.2
        · exact Or.inr (Or.inr (Or.inr ha))
      · exact absurd hbW e.2
    have hchx : ∀ c ∈ S, ¬ (A.fixG W).dir x c := by
      intro c hc e
      simp only [S, Finset.mem_insert, Finset.mem_union] at hc
      rcases hc with rfl | rfl | hc | hc
      · exact dir_irrefl' _ _ e
      · exact hxy e
      · exact hxch c (List.mem_toFinset.mp hc) e
      · exact e.2 hc
    have hchy : ∀ c ∈ S, ¬ (A.fixG W).dir y c := by
      intro c hc e
      simp only [S, Finset.mem_insert, Finset.mem_union] at hc
      rcases hc with rfl | rfl | hc | hc
      · exact not_dir_preL htopo hyL (hpy ▸ Finset.mem_insert_self c P) e
      · exact dir_irrefl' _ _ e
      · exact not_dir_preL htopo hyL (hpy ▸ Finset.mem_insert_of_mem hc) e
      · exact e.2 hc
    have hmsep := swap_msep A hS (Finset.mem_insert_self x _) hxW
      (Finset.mem_insert_of_mem (Finset.mem_insert_self y _)) hxy' hchx hchy hdis
    set Z := S \ {x, y}
    have hxZ : Disjoint {x} Z := by simp [Z]
    have hyZ : Disjoint {y} Z := by simp [Z]
    have hxy1 : Disjoint ({x} : Finset O) {y} := by simp [hxy']
    have hc := cross_of_kIndep hq hxy1 hxZ hyZ (hM {x} {y} Z hxy1 hxZ hyZ hmsep) z
    have hZ : ∀ v, v ∉ W → (v ∈ Z ↔ v ∈ P) := fun v hv => by
      simp only [Z, S, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_union,
        Finset.mem_singleton, not_or]
      constructor
      · rintro ⟨h, hvx, hvy⟩
        rcases h with h | h | h | h
        exacts [absurd h hvx, absurd h hvy, h, absurd h hv]
      · intro h
        exact ⟨Or.inr (Or.inr (Or.inl h)), fun e => hxp (e ▸ List.mem_toFinset.mp h),
          fun e => hyp (e ▸ List.mem_toFinset.mp h)⟩
    rw [margK_congr (S := {x} ∪ {y} ∪ Z) (S' := {x} ∪ insert y P) (fun v hv => by
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, hZ v hv,
          or_assoc]) q,
      margK_congr (S := Z) (S' := P) hZ q,
      margK_congr (S := {x} ∪ Z) (S' := {x} ∪ P) (fun v hv => by
        simp only [Finset.mem_union, hZ v hv]) q,
      margK_congr (S := {y} ∪ Z) (S' := {y} ∪ P) (fun v hv => by
        simp only [Finset.mem_union, hZ v hv]) q]
      at hc
    have e4 : {y} ∪ insert x P = {x} ∪ insert y P := by
      rw [← Finset.insert_eq, ← Finset.insert_eq, Finset.insert_comm]
    have e5 : insert y P = {y} ∪ P := Finset.insert_eq y P
    have e6 : insert x P = {x} ∪ P := Finset.insert_eq x P
    constructor
    · simp only [chainK, condK, hpx, hpx']
      refine (ENNReal.div_eq_div_iff (m0 _ z) (mt _ z) (m0 _ z) (mt _ z)).mpr ?_
      rw [e5, mul_comm, hc.symm, ← e5, mul_comm]
    · simp only [chainK, condK, hpy, hpy']
      refine (ENNReal.div_eq_div_iff (m0 _ z) (mt _ z) (m0 _ z) (mt _ z)).mpr ?_
      rw [e4, mul_comm, hc, e6, mul_comm]
  have hEL : ∀ v, v ∈ L → (v ∈ E ↔ v ∈ D) := fun v hv => by
    rw [hE]; exact ⟨And.left, fun h => ⟨h, hv⟩⟩
  refine prod_eq_of_pair hxy' (fun v _ hvx hvy => by
    simp only [chainK, L, L', preL_swap_other hvx hvy]) ?_ ?_ ?_
  · -- both in `E`: the chain rule on the pair
    intro _ _
    simp only [chainK, condK]
    rw [hpx, hpy, hpy', hpx']
    have e1 : {x} ∪ P = insert x P := (Finset.insert_eq x P).symm
    have e2 : {y} ∪ P = insert y P := (Finset.insert_eq y P).symm
    have e3 : {y} ∪ insert x P = {x} ∪ insert y P := by
      rw [← Finset.insert_eq, ← Finset.insert_eq, Finset.insert_comm]
    rw [e1, e2, e3]
    simp only [div_eq_mul_inv]
    calc margK W (insert x P) q z * (margK W P q z)⁻¹ *
          (margK W ({x} ∪ insert y P) q z * (margK W (insert x P) q z)⁻¹)
        = margK W ({x} ∪ insert y P) q z * (margK W P q z)⁻¹ *
          (margK W (insert x P) q z * (margK W (insert x P) q z)⁻¹) := by ring
      _ = margK W ({x} ∪ insert y P) q z * (margK W P q z)⁻¹ *
          (margK W (insert y P) q z * (margK W (insert y P) q z)⁻¹) := by
          rw [ENNReal.mul_inv_cancel (m0 _ z) (mt _ z), ENNReal.mul_inv_cancel (m0 _ z) (mt _ z)]
      _ = margK W ({x} ∪ insert y P) q z * (margK W (insert y P) q z)⁻¹ *
          (margK W (insert y P) q z * (margK W P q z)⁻¹) := by ring
  · intro hxE hyE
    exact (hsep fun h => hyE ((hEL y hyL).mpr ((hD h).mp ((hEL x hxL).mp hxE)))).1
  · intro hyE hxE
    exact (hsep fun h => hxE ((hEL x hxL).mpr ((hD h).mpr ((hEL y hyL).mp hyE)))).2

/-- Swapping two adjacent vertices with no edge from the first to the second keeps a good
list. -/
theorem GoodL.swap {p s : List O} {x y : O} (hg : A.GoodL W (p ++ x :: y :: s))
    (hxy : ¬ (A.fixG W).dir x y) : A.GoodL W (p ++ y :: x :: s) := by
  have hperm : (p ++ x :: y :: s).Perm (p ++ y :: x :: s) :=
    List.Perm.append_left p (List.Perm.swap y x s)
  obtain ⟨hnd, htopo, hW, hanc⟩ := hg
  refine ⟨hperm.nodup_iff.mp hnd, ?_, fun v hv => hW v (hperm.mem_iff.mpr hv), ?_⟩
  · unfold IsTopo at htopo ⊢
    rw [List.pairwise_append] at htopo ⊢
    obtain ⟨h1, h2, h3⟩ := htopo
    rw [List.pairwise_cons, List.pairwise_cons] at h2
    obtain ⟨hx, hy, hs⟩ := h2
    refine ⟨h1, List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_, hs⟩⟩, ?_⟩
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact hxy
      · exact hy b hb
    · exact fun b hb => hx b (List.mem_cons_of_mem _ hb)
    · intro a ha b hb
      exact h3 a ha b ((List.Perm.swap y x s).mem_iff.mpr hb)
  · rwa [← List.toFinset_eq_of_perm _ _ hperm]

/-- **Bubbling a vertex to the end**: a vertex with no child among the others can be moved
to the end of a good list without changing the product of the chain-rule factors over a
district. -/
theorem bubble (hq : PosKern W q) (hM : A.KGlobalMarkov W q) {x : O} (d : O) (z) :
    ∀ (s p : List O), A.GoodL W (p ++ x :: s) → (∀ c ∈ p ++ s, ¬ (A.fixG W).dir x c) →
      ∏ v ∈ (A.fixG W).dis d ∩ (p ++ x :: s).toFinset, chainK W q (p ++ x :: s) v z =
        ∏ v ∈ (A.fixG W).dis d ∩ (p ++ x :: s).toFinset, chainK W q (p ++ s ++ [x]) v z
  | [], p, _, _ => by simp
  | y :: s, p, hg, hch => by
    have hxy : ¬ (A.fixG W).dir x y := hch y (by simp)
    have hxp : ∀ c ∈ p, ¬ (A.fixG W).dir x c := fun c hc => hch c (List.mem_append_left _ hc)
    have hD : y ∈ (A.fixG W).dis x → (x ∈ (A.fixG W).dis d ↔ y ∈ (A.fixG W).dis d) := by
      intro hyx
      constructor
      · intro hx
        rw [← dis_eq_of_mem hx]
        exact hyx
      · intro hy
        rw [← dis_eq_of_mem hy]
        exact dis_symm hyx
    have h1 := prod_swap hq hM hg hxy hxp hD
      ((A.fixG W).dis d ∩ (p ++ x :: y :: s).toFinset) (fun v => by
      simp only [Finset.mem_inter, List.mem_toFinset]) z
    have hg' := hg.swap hxy
    have hset : (p ++ y :: x :: s).toFinset = (p ++ x :: y :: s).toFinset :=
      List.toFinset_eq_of_perm _ _ (List.Perm.append_left p (List.Perm.swap x y s))
    have e1 : p ++ y :: x :: s = (p ++ [y]) ++ x :: s := by simp
    have e2 : p ++ y :: s ++ [x] = (p ++ [y]) ++ s ++ [x] := by simp
    rw [h1, ← hset, e1, e2]
    refine bubble hq hM d z s (p ++ [y]) (e1 ▸ hg') fun c hc => hch c ?_
    simp only [List.mem_append, List.mem_cons] at hc ⊢
    tauto

/-- **The order of a good list does not change the product of the chain-rule factors over
a district**, among good lists with the same members. -/
theorem prod_chainK_order (hq : PosKern W q) (hM : A.KGlobalMarkov W q) (d : O) (z) :
    ∀ (o o' : List O), A.GoodL W o → A.GoodL W o' → o.toFinset = o'.toFinset →
      ∏ v ∈ (A.fixG W).dis d ∩ o.toFinset, chainK W q o v z =
        ∏ v ∈ (A.fixG W).dis d ∩ o.toFinset, chainK W q o' v z := by
  intro o
  induction o using List.reverseRecOn with
  | nil => intro o' _ _ _; simp
  | append_singleton l x ih =>
    intro o' hg hg' hset
    have hxo' : x ∈ o' := List.mem_toFinset.mp (hset ▸ by simp)
    obtain ⟨p, s, rfl⟩ := List.append_of_mem hxo'
    have hndl := List.nodup_append.mp hg.1
    have hxl : x ∉ l := fun h => hndl.2.2 x h x (by simp) rfl
    -- `x` has no child in `l`
    have hxch : ∀ c ∈ l, ¬ (A.fixG W).dir x c := fun c hc e => by
      have := (List.pairwise_append.mp hg.2.1).2.2 c hc x (by simp)
      exact this e
    have hnd' := List.nodup_append.mp hg'.1
    have hxps : x ∉ p ++ s := by
      intro h
      rcases List.mem_append.mp h with h | h
      · exact hnd'.2.2 x h x (by simp) rfl
      · exact (List.nodup_cons.mp hnd'.2.1).1 h
    have hsetl : (p ++ s).toFinset = l.toFinset := by
      ext v
      have h1 : v ∈ (l ++ [x]).toFinset ↔ v ∈ (p ++ x :: s).toFinset := by rw [hset]
      simp only [List.toFinset_append, List.toFinset_cons, Finset.mem_union,
        Finset.mem_insert, List.mem_toFinset, List.toFinset_nil, Finset.notMem_empty,
        or_false] at h1
      simp only [List.toFinset_append, Finset.mem_union, List.mem_toFinset]
      constructor
      · intro h
        have hvx : v ≠ x := fun e => hxps (e ▸ List.mem_append.mpr h)
        rcases h1.mpr (h.elim Or.inl fun h => Or.inr (Or.inr h)) with h | h
        · exact h
        · exact absurd h hvx
      · intro h
        have hvx : v ≠ x := fun e => hxl (e ▸ h)
        rcases h1.mp (Or.inl h) with h | h | h
        · exact Or.inl h
        · exact absurd h hvx
        · exact Or.inr h
    have hch' : ∀ c ∈ p ++ s, ¬ (A.fixG W).dir x c := fun c hc =>
      hxch c (List.mem_toFinset.mp (hsetl ▸ List.mem_toFinset.mpr hc))
    have hb := bubble hq hM d z s p hg' hch'
    rw [← hset] at hb
    rw [hb]
    have hg'' : A.GoodL W (p ++ s ++ [x]) := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨hnd'.1,
          (List.nodup_cons.mp hnd'.2.1).2, fun a ha b hb => hnd'.2.2 a ha b
            (List.mem_cons_of_mem _ hb)⟩, List.nodup_singleton x, fun a ha b hb => ?_⟩
        rw [List.mem_singleton.mp hb]
        exact fun e => hxps (e ▸ ha)
      · unfold IsTopo
        rw [List.pairwise_append]
        refine ⟨?_, List.pairwise_singleton _ _, fun a _ b hb => ?_⟩
        · have h := hg'.2.1
          unfold IsTopo at h
          rw [List.pairwise_append, List.pairwise_cons] at h
          exact List.pairwise_append.mpr ⟨h.1, h.2.1.2, fun a ha b hb =>
            h.2.2 a ha b (List.mem_cons_of_mem _ hb)⟩
        · rw [List.mem_singleton.mp hb]
          exact hch' a (by assumption)
      · intro v hv
        refine hg'.2.2.1 v ?_
        simp only [List.mem_append, List.mem_cons] at hv ⊢
        tauto
      · have e : (p ++ s ++ [x]).toFinset = (p ++ x :: s).toFinset := by
          ext v; simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
            Finset.mem_union, Finset.mem_insert, List.mem_toFinset, Finset.notMem_empty]
          tauto
        rw [e]
        exact hg'.2.2.2
    -- both lists end with `x`
    have hsplit : ∀ (m : List O), m.toFinset = l.toFinset → A.GoodL W (m ++ [x]) →
        ∏ v ∈ (A.fixG W).dis d ∩ (l ++ [x]).toFinset, chainK W q (m ++ [x]) v z =
          (if x ∈ (A.fixG W).dis d then chainK W q (m ++ [x]) x z else 1) *
            ∏ v ∈ (A.fixG W).dis d ∩ l.toFinset, chainK W q m v z := by
      intro m hm _
      have e : (A.fixG W).dis d ∩ (l ++ [x]).toFinset =
          if x ∈ (A.fixG W).dis d then insert x ((A.fixG W).dis d ∩ l.toFinset)
          else (A.fixG W).dis d ∩ l.toFinset := by
        split_ifs with h
        · ext v
          simp only [Finset.mem_inter, Finset.mem_insert, List.toFinset_append,
            Finset.mem_union, List.mem_toFinset, List.mem_singleton]
          constructor
          · rintro ⟨h1, h2 | rfl⟩
            · exact Or.inr ⟨h1, h2⟩
            · exact Or.inl rfl
          · rintro (rfl | ⟨h1, h2⟩)
            · exact ⟨h, Or.inr rfl⟩
            · exact ⟨h1, Or.inl h2⟩
        · ext v
          simp only [Finset.mem_inter, List.toFinset_append, Finset.mem_union,
            List.mem_toFinset, List.mem_singleton]
          constructor
          · rintro ⟨h1, h2 | rfl⟩
            · exact ⟨h1, h2⟩
            · exact absurd h1 h
          · exact fun h' => ⟨h'.1, Or.inl h'.2⟩
      have hrest : ∏ v ∈ (A.fixG W).dis d ∩ l.toFinset, chainK W q (m ++ [x]) v z =
          ∏ v ∈ (A.fixG W).dis d ∩ l.toFinset, chainK W q m v z :=
        Finset.prod_congr rfl fun v hv => by
          have hvm : v ∈ m := List.mem_toFinset.mp (hm ▸ (Finset.mem_inter.mp hv).2)
          rw [chainK_append_of_mem hvm]
      have hxl' : x ∉ (A.fixG W).dis d ∩ l.toFinset := fun h =>
        hxl (List.mem_toFinset.mp (Finset.mem_inter.mp h).2)
      rw [e]
      split_ifs
      · rw [Finset.prod_insert hxl', hrest]
      · rw [one_mul, hrest]
    rw [hsplit l rfl hg, hsplit (p ++ s) hsetl hg'', ih (p ++ s) (hg.of_concat hxch)
      (hg''.of_concat hch') hsetl.symm]
    congr 1
    split_ifs
    · unfold chainK
      rw [preL_concat_self hxl, preL_concat_self hxps, hsetl]
    · rfl

/-- **Lemma 15's content: the district factors do not depend on the list.** -/
theorem distK_order (hq : PosKern W q) (hM : A.KGlobalMarkov W q) {o o' : List O}
    (ho : o.Nodup) (ho' : o'.Nodup) (hset : o.toFinset = Wᶜ) (hset' : o'.toFinset = Wᶜ)
    (htopo : (A.fixG W).IsTopo o) (htopo' : (A.fixG W).IsTopo o') {d : O} (hd : d ∉ W) :
    distK W q o ((A.fixG W).dis d) = distK W q o' ((A.fixG W).dis d) := by
  funext z
  have hDo : (A.fixG W).dis d ∩ o.toFinset = (A.fixG W).dis d := by
    rw [hset, Finset.inter_eq_left]
    exact fun v hv => Finset.mem_compl.mpr (notMem_of_mem_dis_fixG hd hv)
  have h := prod_chainK_order hq hM d z o o' (goodL_of_full ho hset htopo)
    (goodL_of_full ho' hset' htopo') (hset.trans hset'.symm)
  rw [hDo] at h
  exact h

end order

/-! ## A nested Markov law nested-factorizes -/

/-- **Under the global Markov property, a kernel is the product of its district factors**,
each a kernel over its district that depends only on the district and its parents. -/
theorem exists_distFactors (hq : PosKern W q) (hM : A.KGlobalMarkov W q) :
    ∃ f : Finset O → Kern α,
      (∀ D ∈ A.districtsIn Wᶜ, DependsOn (f D) (D ∪ (A.fixG W).paSet D) ∧
        ∀ x, sumOut D (f D) x = 1) ∧
      ∀ x, q x = ∏ D ∈ A.districtsIn Wᶜ, f D x := by
  obtain ⟨o, ho, hset, htopo⟩ := exists_topo (A.fixG W) Wᶜ
  refine ⟨distK W q o, fun D hD => ?_, prod_distK A hq ho hset⟩
  unfold districtsIn at hD
  rw [compl_compl] at hD
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hD
  have hdW : d ∉ W := Finset.mem_compl.mp hd
  exact ⟨dependsOn_distK A hq hM ho hset htopo hdW,
    sumOut_distK hq o fun v hv => notMem_of_mem_dis_fixG hdW hv⟩

/-- **A positive globally nested Markov law nested-factorizes, with kernel factors.** -/
theorem nestedFactorizesK_of_nestedMarkov (P : PMF (Assignment (α := α) (Finset.univ : Finset O)))
    (hpos : ∀ x, P x ≠ 0) (h : A.NestedMarkov ⇑P) : A.NestedFactorizesK ⇑P := by
  intro l hl
  have hq := A.posKern_fixSeqK l (posKern_pmf P hpos) hl
  rw [Finset.empty_union] at hq
  exact A.exists_distFactors hq (h l hl)

/-- The nested factorization with kernel factors is a nested factorization. -/
theorem NestedFactorizesK.nestedFactorizes {p : Kern α} (h : A.NestedFactorizesK p) :
    A.NestedFactorizes p := fun l hl => by
  obtain ⟨f, hf, hprod⟩ := h l hl
  exact ⟨f, fun D hD => (hf D hD).1, hprod⟩

/-- **A positive globally nested Markov law nested-factorizes** (the first direction of the
source's `prop:nested_global_factorization`). -/
theorem nestedFactorizes_of_nestedMarkov (P : PMF (Assignment (α := α) (Finset.univ : Finset O)))
    (hpos : ∀ x, P x ≠ 0) (h : A.NestedMarkov ⇑P) : A.NestedFactorizes ⇑P :=
  (A.nestedFactorizesK_of_nestedMarkov P hpos h).nestedFactorizes

end PearlDoCalculus.ADMG
