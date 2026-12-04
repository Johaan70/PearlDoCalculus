/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.Nested.DistFactor

/-!
# Fixing two vertices in either order

`docs/design-phase3b.md`, item 1, steps D and E: the source's Lemma `lem:permute`, for a
kernel that is globally Markov, and whose two kernels after fixing one vertex are globally
Markov too (as `NestedMarkov` gives).

Fixing `r` divides by the **divisor** `δ_r(q) = q(x_r | x_{mb(r)})`
(`fixK_eq_div`). So fixing `r` and then `s` divides by `δ_r(q) · δ_s(φ_r q)`, and the
lemma says that this product is symmetric.

* **The divisor of a fixable vertex is its chain-rule factor** along a list that puts its
  non-descendants first (`chainK_friendly`, the source's `prop:fix-with-mb`), by the
  separation `nd_msep`.
* **The same district** (`divisor_same`). After fixing `r`, the divisor of `s` is
  `q(x_s | x_{mb(s) ∖ {r}})`, by `nd_msep` in the new graph and the margins of `fixK`; the
  product of the two divisors is `q(x_r, x_s | x_M)` (`condK_pair`).
* **Different districts** (`divisor_other`). The divisor of `s` is the district factor of
  `s` divided by its sum over `x_s` (`divisor_eq_distK`), for any topological list. Fixing
  `r` keeps the chain-rule factors of the other vertices along a list friendly to `r`
  (`chainK_fixK`), so the factor of the district of `s` is kept, and so is its divisor.
  The crossed graph (`Examples.Nested3b.cross`) shows why order-free factors are needed.

**Main results.** `ADMG.condK_eq_of_kIndep`, `ADMG.chainK_friendly`,
`ADMG.divisor_eq_distK`, `ADMG.sumOut_prod_chainK_sub`, `ADMG.chainK_fixK`,
`ADMG.divisor_same`, `ADMG.divisor_other`, `ADMG.condK_pair`, `ADMG.fixK_comm`.
-/

@[expose] public section

open PearlDoCalculus.DAG.CausalModel
open scoped ENNReal

namespace PearlDoCalculus.ADMG

variable {O : Type*} [DecidableEq O] [Fintype O] {α : O → Type*}

variable {A : ADMG O} {W : Finset O} {q : Kern α}

/-! ## From an independence to equal conditionals -/

/-- **An independence gives equal conditionals**: if `t ⊥ B | M` and `M ⊆ S ⊆ M ∪ B`, then
`q(x_t | x_S) = q(x_t | x_M)`. -/
theorem condK_eq_of_kIndep (hq : PosKern W q) {t : O} {B M S : Finset O} (htB : t ∉ B)
    (htM : t ∉ M) (hBM : Disjoint B M) (hMS : M ⊆ S) (hSB : S ⊆ M ∪ B)
    (h : KIndep W q {t} B M) : condK W {t} S q = condK W {t} M q := by
  have htB' : Disjoint {t} B := Finset.disjoint_singleton_left.mpr htB
  have htM' : Disjoint {t} M := Finset.disjoint_singleton_left.mpr htM
  have hcc := cross_of_cross hq htB' hMS hSB (cross_of_kIndep hq htB' htM' hBM h)
  funext x
  unfold condK
  exact (ENNReal.div_eq_div_iff (margK_ne_zero hq _ x) (margK_ne_top hq _ x)
    (margK_ne_zero hq _ x) (margK_ne_top hq _ x)).mpr (by rw [mul_comm, hcc x, mul_comm])

/-- A descendant in `A.fixG W` of a random vertex is random. -/
theorem notMem_of_mem_desc_fixG {v w : O} (hv : v ∉ W) (h : w ∈ (A.fixG W).desc v) :
    w ∉ W := by
  induction mem_desc.mp h with
  | refl => exact hv
  | tail _ hst _ => exact hst.2

/-! ## The divisor is a chain-rule factor -/

/-- **The divisor of a fixable vertex is its chain-rule factor along a list that puts its
non-descendants first** (the source's `prop:fix-with-mb`). -/
theorem chainK_friendly (hq : PosKern W q) (hM : A.KGlobalMarkov W q) {t : O}
    (ht : A.Fixable W t) {o₁ o₂ : List O} (hset₁ : o₁.toFinset = Wᶜ \ (A.fixG W).desc t) :
    chainK W q (o₁ ++ t :: o₂) t = condK W {t} (A.mb W t) q := by
  have htW := ht.1
  have hto₁ : t ∉ o₁ := fun h => by
    have := hset₁ ▸ List.mem_toFinset.mpr h
    exact (Finset.mem_sdiff.mp this).2 (self_mem_desc t)
  set M := A.mb W t
  set B := A.ndSet W t \ insert t M
  have hdesc : ∀ v, v ∈ (A.fixG W).desc t → v ∉ W := fun v hv =>
    notMem_of_mem_desc_fixG htW hv
  have hpre : preL t (o₁ ++ t :: o₂) = o₁.toFinset := by
    rw [preL_append_of_notMem hto₁]
    simp [preL]
  have hcong : condK W {t} o₁.toFinset q = condK W {t} (o₁.toFinset ∪ W) q := by
    unfold condK
    rw [margK_congr (S := {t} ∪ o₁.toFinset) (S' := {t} ∪ (o₁.toFinset ∪ W)) (fun v hv => by
      simp [hv]) q, margK_congr (S := o₁.toFinset) (S' := o₁.toFinset ∪ W) (fun v hv => by
      simp [hv]) q]
  have hMS : M ⊆ o₁.toFinset ∪ W := fun v hv => by
    by_cases hvW : v ∈ W
    · exact Finset.mem_union_right _ hvW
    · refine Finset.mem_union_left _ (hset₁ ▸ Finset.mem_sdiff.mpr
        ⟨Finset.mem_compl.mpr hvW, fun hd => ?_⟩)
      exact Finset.disjoint_left.mp (disjoint_mb_desc ht) hv hd
  have hSB : o₁.toFinset ∪ W ⊆ M ∪ B := fun v hv => by
    by_cases hvM : v ∈ M
    · exact Finset.mem_union_left _ hvM
    · refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨?_, ?_⟩)
      · simp only [ndSet, Finset.mem_insert, Finset.mem_compl]
        right
        intro hd
        rcases Finset.mem_union.mp hv with h | h
        · exact (Finset.mem_sdiff.mp (hset₁ ▸ h)).2 hd
        · exact hdesc v hd h
      · simp only [Finset.mem_insert, not_or]
        refine ⟨fun e => ?_, hvM⟩
        subst e
        rcases Finset.mem_union.mp hv with h | h
        · exact hto₁ (List.mem_toFinset.mp h)
        · exact htW h
  have htB : t ∉ B := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_self t M)
  have htM : t ∉ M := A.notMem_mb_of_fixable ht
  have hBM : Disjoint B M := by
    rw [Finset.disjoint_left]
    exact fun v hv hvM => (Finset.mem_sdiff.mp hv).2 (Finset.mem_insert_of_mem hvM)
  have hind := hM {t} B M (Finset.disjoint_singleton_left.mpr htB)
    (Finset.disjoint_singleton_left.mpr htM) hBM (nd_msep ht)
  unfold chainK
  rw [hpre, hcong]
  exact condK_eq_of_kIndep hq htB htM hBM hMS hSB hind

/-! ## The divisor through the district factor -/

/-- **The divisor of a fixable vertex is its district factor divided by its sum over the
vertex**, along any topological list of the random vertices. -/
theorem divisor_eq_distK (hq : PosKern W q) (hM : A.KGlobalMarkov W q) {s : O}
    (hs : A.Fixable W s) {o : List O} (ho : o.Nodup) (hset : o.toFinset = Wᶜ)
    (htopo : (A.fixG W).IsTopo o) (x) :
    condK W {s} (A.mb W s) q x = distK W q o ((A.fixG W).dis s) x /
      sumOut {s} (distK W q o ((A.fixG W).dis s)) x := by
  have hsW := hs.1
  obtain ⟨o₁, o₂, hnd, hset', htopo', hset₁⟩ :=
    exists_friendly (A.fixG W) Wᶜ (Finset.mem_compl.mpr hsW)
  set D := (A.fixG W).dis s
  rw [A.distK_order hq hM ho hnd hset hset' htopo htopo' hsW]
  set o' := o₁ ++ s :: o₂
  have hso₁ : s ∉ o₁ := fun h => by
    have := hset₁ ▸ List.mem_toFinset.mpr h
    exact (Finset.mem_sdiff.mp this).2 (self_mem_desc s)
  -- the other factors of the district do not read `x_s`
  have hrest : ∀ v ∈ D.erase s, ∀ (z : Assignment (α := α) (Finset.univ : Finset O))
      (y : Assignment (α := α) ({s} : Finset O)),
      chainK W q o' v (setOn z y) = chainK W q o' v z := by
    intro v hv z y
    obtain ⟨hvs, hvD⟩ := Finset.mem_erase.mp hv
    have hvW : v ∉ W := notMem_of_mem_dis_fixG hsW hvD
    have hvo₁ : v ∈ o₁ := by
      refine List.mem_toFinset.mp (hset₁ ▸ Finset.mem_sdiff.mpr
        ⟨Finset.mem_compl.mpr hvW, fun hd => hvs (eq_of_mem_dis_desc hs hvD hd)⟩)
    refine (dependsOn_chainK o' v).setOn ?_ z y
    rw [Finset.disjoint_singleton_left]
    simp only [Finset.mem_union, Finset.mem_insert, not_or]
    refine ⟨⟨fun e => hvs e.symm, fun h => ?_⟩, hsW⟩
    rw [preL_append_of_mem hvo₁] at h
    exact hso₁ (List.mem_toFinset.mp (preL_subset v o₁ h))
  have hsD : s ∈ D := self_mem_dis s
  have hF : distK W q o' D = fun z => chainK W q o' s z * ∏ v ∈ D.erase s, chainK W q o' v z :=
    funext fun z => (Finset.mul_prod_erase D (fun v => chainK W q o' v z) hsD).symm
  have hsum : sumOut {s} (distK W q o' D) x = ∏ v ∈ D.erase s, chainK W q o' v x := by
    rw [hF, sumOut_mul_const _ _ (fun z y => Finset.prod_congr rfl fun v hv =>
      hrest v hv z y) x, sumOut_chainK hq hsW x, one_mul]
  have hR0 : ∏ v ∈ D.erase s, chainK W q o' v x ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun v _ => condK_ne_zero hq _ _ x
  have hRt : ∏ v ∈ D.erase s, chainK W q o' v x ≠ ⊤ :=
    ENNReal.prod_ne_top fun v _ => condK_ne_top hq _ _ x
  rw [hsum, hF, ENNReal.mul_div_cancel_right hR0 hRt, chainK_friendly hq hM hs hset₁]

/-! ## Telescoping a product of chain-rule factors -/

/-- **Summing out a set read by no factor outside it**: the factors of its members go. -/
theorem sumOut_prod_chainK_sub (hq : PosKern W q) (o : List O) :
    ∀ (T E : Finset O), T ⊆ E → (∀ v ∈ T, v ∉ W) → (∀ v ∈ E \ T, Disjoint (preL v o) T) →
      ∀ x, sumOut T (fun z => ∏ v ∈ E, chainK W q o v z) x = ∏ v ∈ E \ T, chainK W q o v x
  := by
  intro T
  induction T using Finset.strongInduction with
  | H T ih =>
    intro E hTE hTW hdis x
    rcases T.eq_empty_or_nonempty with rfl | hne
    · simp [sumOut_empty]
    · obtain ⟨u, hu, hlast⟩ := exists_last (o := o) hne
      have huE : u ∈ E := hTE hu
      have hT : T = T.erase u ∪ {u} := by
        rw [Finset.union_comm, ← Finset.insert_eq, Finset.insert_erase hu]
      have hfun : (fun z => ∏ v ∈ E, chainK W q o v z) =
          fun z => chainK W q o u z * ∏ v ∈ E.erase u, chainK W q o v z :=
        funext fun z => (Finset.mul_prod_erase E (fun v => chainK W q o v z) huE).symm
      have hin : sumOut {u} (fun z => ∏ v ∈ E, chainK W q o v z) =
          fun z => ∏ v ∈ E.erase u, chainK W q o v z := by
        funext z
        rw [hfun, sumOut_mul_const, sumOut_chainK hq (hTW u hu), one_mul]
        intro z' y
        refine Finset.prod_congr rfl fun v hv => ?_
        obtain ⟨hvu, hvE⟩ := Finset.mem_erase.mp hv
        refine (dependsOn_chainK o v).setOn ?_ z' y
        rw [Finset.disjoint_singleton_left]
        simp only [Finset.mem_union, Finset.mem_insert, not_or]
        refine ⟨⟨fun h => hvu h.symm, fun h => ?_⟩, hTW u hu⟩
        by_cases hvT : v ∈ T
        · exact hlast v hvT h
        · exact Finset.disjoint_right.mp (hdis v (Finset.mem_sdiff.mpr ⟨hvE, hvT⟩)) hu h
      have hsplit : sumOut T (fun z => ∏ v ∈ E, chainK W q o v z) =
          sumOut (T.erase u) (sumOut {u} (fun z => ∏ v ∈ E, chainK W q o v z)) := by
        conv_lhs => rw [hT]
        exact sumOut_union (by simp) _
      rw [hsplit, hin]
      have e : E.erase u \ T.erase u = E \ T := by
        ext v
        simp only [Finset.mem_sdiff, Finset.mem_erase]
        constructor
        · rintro ⟨⟨hvu, hvE⟩, h⟩
          exact ⟨hvE, fun hvT => h ⟨hvu, hvT⟩⟩
        · rintro ⟨hvE, hvT⟩
          exact ⟨⟨fun e => hvT (e ▸ hu), hvE⟩, fun h => hvT h.2⟩
      rw [← e]
      refine ih (T.erase u) (Finset.erase_ssubset hu) (E.erase u)
        (Finset.erase_subset_erase u hTE) (fun v hv => hTW v (Finset.mem_of_mem_erase hv))
        (fun v hv => ?_) x
      rw [e] at hv
      exact Finset.disjoint_of_subset_right (Finset.erase_subset u T) (hdis v hv)

/-! ## Fixing keeps the other chain-rule factors -/

omit [Fintype O] in
/-- Removing `r` from the middle of a list removes it from what comes before. -/
theorem preL_mid {o₁ o₂ : List O} {r v : O} (hr₁ : r ∉ o₁) (hr₂ : r ∉ o₂) (hvr : v ≠ r) :
    preL v (o₁ ++ o₂) = (preL v (o₁ ++ r :: o₂)).erase r := by
  by_cases hv : v ∈ o₁
  · rw [preL_append_of_mem hv, preL_append_of_mem hv]
    exact (Finset.erase_eq_of_notMem fun h =>
      hr₁ (List.mem_toFinset.mp (preL_subset v o₁ h))).symm
  · rw [preL_append_of_notMem hv, preL_append_of_notMem hv]
    have e : preL v (r :: o₂) = insert r (preL v o₂) := by simp [preL, Ne.symm hvr]
    rw [e]
    ext w
    simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert, List.mem_toFinset]
    constructor
    · intro h
      refine ⟨fun e => ?_, h.elim Or.inl fun h => Or.inr (Or.inr h)⟩
      subst e
      rcases h with h | h
      · exact hr₁ h
      · exact hr₂ (List.mem_toFinset.mp (preL_subset _ o₂ h))
    · rintro ⟨hwr, h | h | h⟩
      · exact Or.inl h
      · exact absurd h hwr
      · exact Or.inr h

/-- **A list friendly to `r` without `r`** is a topological list of the random vertices
after fixing `r`. -/
theorem friendly_erase {r : O} {o₁ o₂ : List O} (hnd : (o₁ ++ r :: o₂).Nodup)
    (hset : (o₁ ++ r :: o₂).toFinset = Wᶜ) (htopo : (A.fixG W).IsTopo (o₁ ++ r :: o₂)) :
    (o₁ ++ o₂).Nodup ∧ (o₁ ++ o₂).toFinset = (insert r W)ᶜ ∧
      (A.fixG (insert r W)).IsTopo (o₁ ++ o₂) ∧ r ∉ o₁ ∧ r ∉ o₂ := by
  have hsub : (o₁ ++ o₂).Sublist (o₁ ++ r :: o₂) :=
    List.Sublist.append_left (List.sublist_cons_self r o₂) o₁
  have hndp := List.nodup_append.mp hnd
  have hr₁ : r ∉ o₁ := fun h => hndp.2.2 r h r (by simp) rfl
  have hr₂ : r ∉ o₂ := (List.nodup_cons.mp hndp.2.1).1
  refine ⟨hnd.sublist hsub, ?_, (htopo.sublist hsub).imp fun hab e =>
    hab ⟨e.1, fun hw => e.2 (Finset.mem_insert_of_mem hw)⟩, hr₁, hr₂⟩
  ext w
  have hw : w ∈ (o₁ ++ r :: o₂).toFinset ↔ w ∈ Wᶜ := by rw [hset]
  simp only [List.toFinset_append, List.toFinset_cons, Finset.mem_union, Finset.mem_insert,
    List.mem_toFinset, Finset.mem_compl] at hw ⊢
  constructor
  · intro h
    have hwr : w ≠ r := fun e => by
      subst e
      rcases h with h | h
      · exact hr₁ h
      · exact hr₂ h
    exact not_or.mpr ⟨hwr, hw.mp (h.elim Or.inl fun h => Or.inr (Or.inr h))⟩
  · intro h
    rcases hw.mpr (fun hW => h (Or.inr hW)) with h' | h' | h'
    · exact Or.inl h'
    · exact absurd (Or.inl h') h
    · exact Or.inr h'

/-- **Fixing a vertex keeps the chain-rule factors of the others** (the source's
`prop:fix-dist-marg`, in chain form): along a list friendly to `r`, the factors of the
kernel after fixing `r`, along the list without `r`, are those of the kernel before. -/
theorem chainK_fixK (hq : PosKern W q) (hM : A.KGlobalMarkov W q) {r : O}
    (hr : A.Fixable W r) {o₁ o₂ : List O} (hnd : (o₁ ++ r :: o₂).Nodup)
    (hset : (o₁ ++ r :: o₂).toFinset = Wᶜ) (htopo : (A.fixG W).IsTopo (o₁ ++ r :: o₂))
    (hset₁ : o₁.toFinset = Wᶜ \ (A.fixG W).desc r) {v : O} (hv : v ∈ o₁ ++ o₂) (x) :
    chainK (insert r W) (A.fixK W r q) (o₁ ++ o₂) v x = chainK W q (o₁ ++ r :: o₂) v x := by
  set o := o₁ ++ r :: o₂
  set o' := o₁ ++ o₂
  obtain ⟨-, hset', -, hr₁, hr₂⟩ := friendly_erase hnd hset htopo
  have hro' : r ∉ o'.toFinset := fun h => by
    rcases List.mem_append.mp (List.mem_toFinset.mp h) with h | h
    exacts [hr₁ h, hr₂ h]
  have ho : o.toFinset = insert r o'.toFinset := by
    ext w
    simp only [o, o', List.toFinset_append, List.toFinset_cons, Finset.mem_union,
      Finset.mem_insert, List.mem_toFinset]
    constructor
    · rintro (h | h | h)
      exacts [Or.inr (Or.inl h), Or.inl h, Or.inr (Or.inr h)]
    · rintro (h | h | h)
      exacts [Or.inr (Or.inl h), Or.inl h, Or.inr (Or.inr h)]
  -- the kernel after fixing `r` is the product of the other factors
  have hφ : A.fixK W r q = fun z => ∏ u ∈ o'.toFinset, chainK W q o u z := by
    funext z
    have hc0 := condK_ne_zero hq {r} (preL r o) z
    have hct := condK_ne_top hq {r} (preL r o) z
    rw [A.fixK_eq_div (r := r) hq z, ← chainK_friendly hq hM hr hset₁ (o₂ := o₂),
      ← prod_chainK_eq hq hnd (hset ▸ le_rfl) z, ho, Finset.prod_insert hro', mul_comm]
    exact ENNReal.mul_div_cancel_right hc0 hct
  have hmarg : ∀ S, S ⊆ o'.toFinset → (∀ w ∈ S, ∀ u ∈ preL w o, u ≠ r → u ∈ S) → ∀ z,
      margK (insert r W) S (A.fixK W r q) z = ∏ u ∈ S, chainK W q o u z := by
    intro S hS hcl z
    rw [margK_eq, ← hset', hφ]
    have hT : o'.toFinset \ S ⊆ o'.toFinset := Finset.sdiff_subset
    have h := sumOut_prod_chainK_sub hq o (o'.toFinset \ S) o'.toFinset hT
      (fun u hu => by
        have := hset' ▸ (Finset.mem_sdiff.mp hu).1
        simp only [Finset.mem_compl, Finset.mem_insert, not_or] at this
        exact this.2)
      (fun w hw => by
        rw [Finset.sdiff_sdiff_eq_self hS] at hw
        rw [Finset.disjoint_left]
        intro u hu hu'
        obtain ⟨hu1, hu2⟩ := Finset.mem_sdiff.mp hu'
        exact hu2 (hcl w hw u hu fun e => hro' (e ▸ hu1))) z
    rw [h, Finset.sdiff_sdiff_eq_self hS]
  have hvr : v ≠ r := fun e => hro' (e ▸ List.mem_toFinset.mpr hv)
  have hpre : preL v o' = (preL v o).erase r := preL_mid hr₁ hr₂ hvr
  have hcl : ∀ w ∈ insert v (preL v o'), ∀ u ∈ preL w o, u ≠ r → u ∈ preL v o' := by
    intro w hw u hu hur
    rw [hpre]
    refine Finset.mem_erase.mpr ⟨hur, ?_⟩
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact hu
    · rw [hpre] at hw
      exact preL_subset_preL (Finset.mem_of_mem_erase hw) hu
  have hP : preL v o' ⊆ o'.toFinset := preL_subset v o'
  have hvP : v ∉ preL v o' := notMem_preL v o'
  have h1 := hmarg (insert v (preL v o')) (Finset.insert_subset (List.mem_toFinset.mpr hv) hP)
    (fun w hw u hu hur => Finset.mem_insert_of_mem (hcl w hw u hu hur)) x
  have h2 := hmarg (preL v o') hP
    (fun w hw u hu hur => hcl w (Finset.mem_insert_of_mem hw) u hu hur) x
  have hR0 : ∏ u ∈ preL v o', chainK W q o u x ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun u _ => condK_ne_zero hq _ _ x
  have hRt : ∏ u ∈ preL v o', chainK W q o u x ≠ ⊤ :=
    ENNReal.prod_ne_top fun u _ => condK_ne_top hq _ _ x
  show condK (insert r W) {v} (preL v o') (A.fixK W r q) x = chainK W q o v x
  unfold condK
  rw [← Finset.insert_eq, h1, h2, Finset.prod_insert hvP]
  exact ENNReal.mul_div_cancel_right hR0 hRt

/-! ## The two divisors -/

/-- **Different districts**: fixing `r` does not change the divisor of `s`. -/
theorem divisor_other (hq : PosKern W q) (hM : A.KGlobalMarkov W q) {r s : O}
    (hr : A.Fixable W r) (hs : A.Fixable W s) (hrs : r ≠ s) (hsd : s ∉ (A.fixG W).dis r)
    (hMr : A.KGlobalMarkov (insert r W) (A.fixK W r q)) :
    condK (insert r W) {s} (A.mb (insert r W) s) (A.fixK W r q) = condK W {s} (A.mb W s) q := by
  funext x
  obtain ⟨o₁, o₂, hnd, hset, htopo, hset₁⟩ :=
    exists_friendly (A.fixG W) Wᶜ (Finset.mem_compl.mpr hr.1)
  obtain ⟨hnd', hset', htopo', -, -⟩ := friendly_erase hnd hset htopo
  have hsW' : s ∉ insert r W := by
    simp only [Finset.mem_insert, not_or]
    exact ⟨fun h => hrs h.symm, hs.1⟩
  have hs' : A.Fixable (insert r W) s := fixable_mono (Finset.subset_insert r W) hsW' hs
  have hrD : r ∉ (A.fixG W).dis s := fun h => hsd (dis_symm h)
  have hD : (A.fixG (insert r W)).dis s = (A.fixG W).dis s := dis_fixG_insert hs.1 hrD
  have hdist : distK (insert r W) (A.fixK W r q) (o₁ ++ o₂) ((A.fixG W).dis s) =
      distK W q (o₁ ++ r :: o₂) ((A.fixG W).dis s) := by
    funext z
    refine Finset.prod_congr rfl fun v hv => chainK_fixK hq hM hr hnd hset htopo hset₁ ?_ z
    refine List.mem_toFinset.mp (hset' ▸ Finset.mem_compl.mpr ?_)
    simp only [Finset.mem_insert, not_or]
    exact ⟨fun e => hrD (e ▸ hv), notMem_of_mem_dis_fixG hs.1 hv⟩
  rw [divisor_eq_distK (A.posKern_fixK hq hr) hMr hs' hnd' hset' htopo' x, hD, hdist,
    divisor_eq_distK hq hM hs hnd hset htopo x]

/-- **The same district**: after fixing `r`, the divisor of `s` is
`q(x_s | x_{mb(s) ∖ {r}})`. -/
theorem divisor_same (hq : PosKern W q) {r s : O} (hr : A.Fixable W r) (hs : A.Fixable W s)
    (hrs : r ≠ s) (hsd : s ∈ (A.fixG W).dis r)
    (hMr : A.KGlobalMarkov (insert r W) (A.fixK W r q)) :
    condK (insert r W) {s} (A.mb (insert r W) s) (A.fixK W r q) =
      condK W {s} ((A.mb W s).erase r) q := by
  have hsW' : s ∉ insert r W := by
    simp only [Finset.mem_insert, not_or]
    exact ⟨fun h => hrs h.symm, hs.1⟩
  have hs' : A.Fixable (insert r W) s := fixable_mono (Finset.subset_insert r W) hsW' hs
  have hφ := A.posKern_fixK hq hr
  set M := A.mb (insert r W) s
  set B := A.ndSet (insert r W) s \ insert s M
  set S := (A.mb W s).erase r
  have hMS : M ⊆ S := mb_insert_subset hr hrs hs.1 hsd
  have hSB : S ⊆ M ∪ B := by
    intro v hv
    by_cases hvM : v ∈ M
    · exact Finset.mem_union_left _ hvM
    · have hvmb := Finset.mem_of_mem_erase hv
      refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨?_, ?_⟩)
      · simp only [ndSet, Finset.mem_insert, Finset.mem_compl]
        exact Or.inr fun hd => Finset.disjoint_left.mp (disjoint_mb_desc hs) hvmb
          (desc_fixG_mono (Finset.subset_insert r W) s hd)
      · simp only [Finset.mem_insert, not_or]
        exact ⟨fun e => A.notMem_mb_of_fixable hs (e ▸ hvmb), hvM⟩
  have htB : s ∉ B := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_self s M)
  have htM : s ∉ M := A.notMem_mb_of_fixable hs'
  have hBM : Disjoint B M := by
    rw [Finset.disjoint_left]
    exact fun v hv hvM => (Finset.mem_sdiff.mp hv).2 (Finset.mem_insert_of_mem hvM)
  have hind := hMr {s} B M (Finset.disjoint_singleton_left.mpr htB)
    (Finset.disjoint_singleton_left.mpr htM) hBM (nd_msep hs')
  rw [← condK_eq_of_kIndep hφ htB htM hBM hMS hSB hind]
  have hmb : insert s S = A.mb W r := insert_mb_erase hr hs hrs hsd
  have hT1 : {s} ∪ S ⊆ A.mb W r ∪ W := by
    rw [← Finset.insert_eq, hmb]
    exact Finset.subset_union_left
  have hT2 : S ⊆ A.mb W r ∪ W := fun v hv => hT1 (Finset.mem_union_right _ hv)
  funext x
  unfold condK
  rw [A.margK_fixK hq hr hT1, A.margK_fixK hq hr hT2]

/-- **Two divisors in a row are a joint conditional**: `q(x_r | x_s, x_E) q(x_s | x_E) =
q(x_r, x_s | x_E)`. -/
theorem condK_pair (hq : PosKern W q) (r s : O) (E : Finset O) (x) :
    condK W {r} (insert s E) q x * condK W {s} E q x =
      margK W (insert r (insert s E)) q x / margK W E q x := by
  unfold condK
  rw [← Finset.insert_eq, ← Finset.insert_eq]
  have h0 := margK_ne_zero hq (insert s E) x
  have ht := margK_ne_top hq (insert s E) x
  simp only [div_eq_mul_inv]
  calc margK W (insert r (insert s E)) q x * (margK W (insert s E) q x)⁻¹ *
        (margK W (insert s E) q x * (margK W E q x)⁻¹)
      = margK W (insert r (insert s E)) q x * (margK W E q x)⁻¹ *
        (margK W (insert s E) q x * (margK W (insert s E) q x)⁻¹) := by ring
    _ = margK W (insert r (insert s E)) q x * (margK W E q x)⁻¹ := by
        rw [ENNReal.mul_inv_cancel h0 ht, mul_one]

omit [DecidableEq O] [Fintype O] in
theorem div_div_of_ne {a b c : ℝ≥0∞} (hb0 : b ≠ 0) (hbt : b ≠ ⊤) : a / b / c = a / (b * c) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, ENNReal.mul_inv (Or.inl hb0) (Or.inl hbt),
    mul_assoc]

/-! ## Fixing two vertices in either order -/

/-- **`lem:permute`**: two fixable vertices can be fixed in either order, for a kernel that
is globally Markov and stays so after fixing either of them. -/
theorem fixK_comm (hq : PosKern W q) (hM : A.KGlobalMarkov W q) {r s : O}
    (hr : A.Fixable W r) (hs : A.Fixable W s) (hrs : r ≠ s)
    (hMr : A.KGlobalMarkov (insert r W) (A.fixK W r q))
    (hMs : A.KGlobalMarkov (insert s W) (A.fixK W s q)) :
    A.fixSeqK W [r, s] q = A.fixSeqK W [s, r] q := by
  funext x
  simp only [fixSeqK_cons, fixSeqK_nil]
  have hφr := A.posKern_fixK hq hr
  have hφs := A.posKern_fixK hq hs
  rw [A.fixK_eq_div (r := s) hφr x, A.fixK_eq_div (r := r) hq x, A.fixK_eq_div (r := r) hφs x,
    A.fixK_eq_div (r := s) hq x,
    div_div_of_ne (condK_ne_zero hq _ _ x) (condK_ne_top hq _ _ x),
    div_div_of_ne (condK_ne_zero hq _ _ x) (condK_ne_top hq _ _ x)]
  congr 1
  by_cases hsd : s ∈ (A.fixG W).dis r
  · rw [divisor_same hq hr hs hrs hsd hMr, divisor_same hq hs hr hrs.symm (dis_symm hsd) hMs]
    have hsE : s ∉ (A.mb W s).erase r := fun h =>
      A.notMem_mb_of_fixable hs (Finset.mem_of_mem_erase h)
    have h1 : insert s ((A.mb W s).erase r) = A.mb W r := insert_mb_erase hr hs hrs hsd
    have h2 : insert r ((A.mb W r).erase s) = A.mb W s :=
      insert_mb_erase hs hr hrs.symm (dis_symm hsd)
    have h3 : (A.mb W r).erase s = (A.mb W s).erase r := by
      rw [← h1, Finset.erase_insert hsE]
    rw [h3] at h2 ⊢
    set E := (A.mb W s).erase r
    rw [← h1]
    conv_rhs => rw [← h2]
    rw [condK_pair hq r s E x, condK_pair hq s r E x, Finset.insert_comm]
  · rw [divisor_other hq hM hr hs hrs hsd hMr,
      divisor_other hq hM hs hr hrs.symm (fun h => hsd (dis_symm h)) hMs, mul_comm]

end PearlDoCalculus.ADMG
