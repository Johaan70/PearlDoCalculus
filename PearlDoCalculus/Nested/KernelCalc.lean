/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.Nested.Markov

/-!
# A calculus of kernels

`docs/design-phase3b.md`, item 1, step A: the facts about kernels that the general
invariance theorem and the nested factorization use.

**Kernels.** `PosKern W q` says that `q` is a positive kernel after fixing `W` that sums
to one over its random vertices. Every marginal of such a kernel is then positive and at
most one (`margK_ne_zero`, `margK_le_one`). Fixing a fixable vertex keeps it
(`posKern_fixK`, the source's `lem:fixing-yields-kernel`).

**Marginals modulo `W`.** `margK W S q` sums over the random vertices outside `S`, so it
depends on `S` only up to the fixed vertices (`margK_congr`), it depends only on the
coordinates in `S ∪ W` (`dependsOn_margK`), and summing it over random vertices of `S`
gives the smaller marginal (`sumOut_margK`).

**Conditionals.** `condK W X Z q` is `q(x_X | x_Z)`, both marginals after `W`. A kernel
independence gives the cross-multiplied form `q(x_X, x_Y, x_Z) q(x_Z) = q(x_X, x_Z)
q(x_Y, x_Z)`, from either case of `KIndep` (`cross_of_kIndep`). From the cross-multiplied
form, conditioning on more of `Y` changes nothing (`cross_of_cross`); in case (a) the
conditional depends only on `X ∪ Z` (`dependsOn_condK_of_kIndep`).

**The chain rule.** Along a list `o` of distinct vertices, `chainK W q o v` is
`q(x_v | x_pre(v))`, with `pre(v)` the vertices before `v` (`preL`). The factors multiply
to the marginal on the list (`prod_chainK`), so to `q` when the list has every random
vertex. Factors that each sum to one over their own vertex and do not read the vertices
after it telescope: summing the product over a final segment leaves the product over the
rest (`sumOut_prod_suffix`).

**Fixing** (the source's eqs. `invariance-two` and `invariance-marg`). `φ_r(q)` times
`q(x_r | x_mb(r))` is `q` (`fixK_mul_condK`); summing `φ_r(q)` over the random vertices
outside `{r} ∪ mb(r)` gives `q(x_mb(r))` (`sumOut_fixK`); so the marginals of `φ_r(q)` on
sets inside `mb(r) ∪ W` are those of `q` (`margK_fixK`).

**Main definitions.** `ADMG.PosKern`, `ADMG.condK`, `ADMG.preL`, `ADMG.chainK`.

**Main results.** `ADMG.margK_congr`, `ADMG.sumOut_margK`, `ADMG.dependsOn_margK`,
`ADMG.cross_of_kIndep`, `ADMG.cross_of_cross`, `ADMG.dependsOn_condK_of_kIndep`,
`ADMG.sumOut_condK`, `ADMG.fixK_mul_condK`, `ADMG.posKern_fixK`, `ADMG.margK_fixK`,
`ADMG.prod_chainK` (the chain rule), `ADMG.sumOut_prod_suffix` (telescoping sums).
-/

@[expose] public section

open PearlDoCalculus.DAG.CausalModel
open scoped ENNReal

namespace PearlDoCalculus.ADMG

variable {O : Type*} [DecidableEq O] [Fintype O] {α : O → Type*}

/-- **A positive kernel after fixing `W`**: every value is positive, and it sums to one over
the random vertices. -/
def PosKern (W : Finset O) (q : Kern α) : Prop :=
  (∀ x, q x ≠ 0) ∧ ∀ x, margK W ∅ q x = 1

/-- **The conditional** `q(x_X | x_Z)` of a kernel after fixing `W`. -/
noncomputable def condK (W X Z : Finset O) (q : Kern α) : Kern α :=
  fun x => margK W (X ∪ Z) q x / margK W Z q x

/-! ## Dependence on coordinates -/

/-- A function that depends only on `S` does not see an overwrite off `S`. -/
theorem DependsOn.setOn {f : Kern α} {S T : Finset O} (hf : DependsOn f S)
    (hTS : Disjoint T S) (x : Assignment (α := α) (Finset.univ : Finset O))
    (y : Assignment (α := α) T) : f (setOn x y) = f x :=
  hf _ _ fun v hv => setOn_eq_on_compl x y v (Finset.disjoint_right.mp hTS hv)

omit [DecidableEq O] in
theorem DependsOn.mono {f : Kern α} {S S' : Finset O} (hf : DependsOn f S) (h : S ⊆ S') :
    DependsOn f S' := fun x x' hx => hf x x' fun v hv => hx v (h hv)

omit [DecidableEq O] in
theorem DependsOn.mul {f g : Kern α} {S : Finset O} (hf : DependsOn f S)
    (hg : DependsOn g S) : DependsOn (fun x => f x * g x) S := fun x x' hx => by
  show f x * g x = f x' * g x'
  rw [hf x x' hx, hg x x' hx]

omit [DecidableEq O] in
theorem DependsOn.div {f g : Kern α} {S : Finset O} (hf : DependsOn f S)
    (hg : DependsOn g S) : DependsOn (fun x => f x / g x) S := fun x x' hx => by
  show f x / g x = f x' / g x'
  rw [hf x x' hx, hg x x' hx]

omit [DecidableEq O] in
theorem dependsOn_prod {ι : Type*} (s : Finset ι) {f : ι → Kern α} {S : Finset O}
    (hf : ∀ i ∈ s, DependsOn (f i) S) : DependsOn (fun x => ∏ i ∈ s, f i x) S :=
  fun x x' hx => Finset.prod_congr rfl fun i hi => hf i hi x x' hx

/-! ## Marginals modulo the fixed vertices -/

/-- **A marginal depends on its set only up to the fixed vertices.** -/
theorem margK_congr {W S S' : Finset O} (h : ∀ v, v ∉ W → (v ∈ S ↔ v ∈ S')) (q : Kern α) :
    margK W S q = margK W S' q := by
  rw [margK_eq, margK_eq]
  congr 1
  ext v
  simp only [Finset.mem_sdiff, Finset.mem_compl]
  constructor
  · rintro ⟨hv, hS⟩
    exact ⟨hv, fun h' => hS ((h v hv).mpr h')⟩
  · rintro ⟨hv, hS⟩
    exact ⟨hv, fun h' => hS ((h v hv).mp h')⟩

/-- **A marginal depends only on the coordinates of its set and the fixed vertices.** -/
theorem dependsOn_margK (W S : Finset O) (q : Kern α) : DependsOn (margK W S q) (S ∪ W) :=
  fun _ _ hx => sumOut_congr q fun v hv => hx v (by
    simp only [Finset.mem_sdiff, Finset.mem_compl, not_and, not_not] at hv
    by_cases hvW : v ∈ W
    · exact Finset.mem_union_right _ hvW
    · exact Finset.mem_union_left _ (hv hvW))

/-- **Summing a marginal over random vertices of its set** gives the smaller marginal. -/
theorem sumOut_margK {W S E : Finset O} (hES : E ⊆ S) (hEW : Disjoint E W) (q : Kern α) :
    sumOut E (margK W S q) = margK W (S \ E) q := by
  rw [margK_eq, margK_eq, ← sumOut_union]
  · congr 1
    ext v
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_compl]
    constructor
    · rintro (hv | ⟨hv, hS⟩)
      · exact ⟨Finset.disjoint_left.mp hEW hv, fun h => h.2 hv⟩
      · exact ⟨hv, fun h => hS h.1⟩
    · rintro ⟨hv, hS⟩
      by_cases hE : v ∈ E
      · exact Or.inl hE
      · exact Or.inr ⟨hv, fun h => hS ⟨h, hE⟩⟩
  · rw [Finset.disjoint_left]
    intro v hv hv'
    exact (Finset.mem_sdiff.mp hv').2 (hES hv)

/-! ## Positive kernels -/

section pos

variable {W : Finset O} {q : Kern α}

theorem margK_le_one (hq : PosKern W q) (S : Finset O) (x) : margK W S q x ≤ 1 := by
  rw [← hq.2 x]
  exact sumOut_le_of_subset (Finset.sdiff_subset_sdiff le_rfl (Finset.empty_subset S)) q x

theorem margK_ne_top (hq : PosKern W q) (S : Finset O) (x) : margK W S q x ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (margK_le_one hq S x)

theorem margK_ne_zero (hq : PosKern W q) (S : Finset O) (x) : margK W S q x ≠ 0 :=
  sumOut_ne_zero _ (hq.1 x)

theorem PosKern.ne_top (hq : PosKern W q) (x) : q x ≠ ⊤ :=
  ne_top_of_le_ne_top (margK_ne_top hq ∅ x) (le_sumOut _ q x)

theorem condK_ne_zero (hq : PosKern W q) (X Z : Finset O) (x) : condK W X Z q x ≠ 0 :=
  ENNReal.div_ne_zero.mpr ⟨margK_ne_zero hq _ x, margK_ne_top hq _ x⟩

theorem condK_ne_top (hq : PosKern W q) (X Z : Finset O) (x) : condK W X Z q x ≠ ⊤ :=
  ENNReal.div_ne_top (margK_ne_top hq _ x) (margK_ne_zero hq _ x)

theorem dependsOn_condK (X Z : Finset O) : DependsOn (condK W X Z q) (X ∪ Z ∪ W) :=
  DependsOn.div ((dependsOn_margK W _ q).mono (by intro v; simp only [Finset.mem_union]; tauto))
    ((dependsOn_margK W _ q).mono (by intro v; simp only [Finset.mem_union]; tauto))

/-- **A conditional of one random vertex sums to one** over its values. -/
theorem sumOut_condK (hq : PosKern W q) {v : O} {Z : Finset O} (hvZ : v ∉ Z) (hvW : v ∉ W)
    (x) : sumOut {v} (condK W {v} Z q) x = 1 := by
  have hc : ∀ (z : Assignment (α := α) (Finset.univ : Finset O))
      (y : Assignment (α := α) ({v} : Finset O)), margK W Z q (setOn z y) = margK W Z q z :=
    fun z y => (dependsOn_margK W Z q).setOn (by simp [hvZ, hvW]) z y
  unfold condK
  rw [sumOut_div_const _ _ hc, sumOut_margK (by simp) (by simpa using hvW)]
  rw [show ({v} ∪ Z) \ {v} = Z by
    ext w
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton]
    constructor
    · rintro ⟨h | h, hw⟩
      exacts [absurd h hw, h]
    · intro hw
      exact ⟨Or.inr hw, fun h => hvZ (h ▸ hw)⟩]
  exact ENNReal.div_self (margK_ne_zero hq Z x) (margK_ne_top hq Z x)

/-! ## From a kernel independence to the cross-multiplied form -/

/-- **Case (a) gives the cross-multiplied form**: if `q(x_X | x_Y, x_Z)` depends only on
`X ∪ Z`, it is `q(x_X | x_Z)`. -/
theorem cross_of_funOf (hq : PosKern W q) {X Y Z : Finset O} (hXY : Disjoint X Y)
    (hYZ : Disjoint Y Z) (h : FunOf W q X Y Z) (x) :
    margK W (X ∪ Y ∪ Z) q x * margK W Z q x = margK W (X ∪ Z) q x * margK W (Y ∪ Z) q x := by
  set r : Kern α := fun z => margK W (X ∪ Y ∪ Z) q z / margK W (Y ∪ Z) q z
  set E := Y \ W
  have hE : Disjoint E (X ∪ Z) := by
    rw [Finset.disjoint_left]
    intro v hv hv'
    have hvY := (Finset.mem_sdiff.mp hv).1
    rcases Finset.mem_union.mp hv' with h' | h'
    · exact Finset.disjoint_left.mp hXY h' hvY
    · exact Finset.disjoint_left.mp hYZ hvY h'
  have hr : ∀ z (y : Assignment (α := α) E), r (setOn z y) = r z := fun z y =>
    h _ _ fun v hv => setOn_eq_on_compl z y v (Finset.disjoint_right.mp hE hv)
  have h3 : ∀ z, margK W (X ∪ Y ∪ Z) q z = margK W (Y ∪ Z) q z * r z := fun z => by
    rw [mul_comm]
    exact (ENNReal.div_mul_cancel (margK_ne_zero hq _ z) (margK_ne_top hq _ z)).symm
  have hEW : Disjoint E W := Finset.sdiff_disjoint
  have hXZ : margK W (X ∪ Z) q x = margK W Z q x * r x := by
    have e1 := sumOut_margK (S := X ∪ Y ∪ Z) (E := E)
      (fun v hv => by simp [Finset.mem_sdiff.mp hv |>.1]) hEW q
    have e2 := sumOut_margK (S := Y ∪ Z) (E := E)
      (fun v hv => by simp [Finset.mem_sdiff.mp hv |>.1]) hEW q
    rw [margK_congr (S' := (X ∪ Y ∪ Z) \ E) (fun v hv => by
      simp only [Finset.mem_union, Finset.mem_sdiff, E, not_and, not_not]
      constructor
      · rintro (h | h)
        · exact ⟨Or.inl (Or.inl h), fun hY => absurd hY (Finset.disjoint_left.mp hXY h)⟩
        · exact ⟨Or.inr h, fun hY => absurd h (Finset.disjoint_left.mp hYZ hY)⟩
      · rintro ⟨(h | h) | h, hn⟩
        · exact Or.inl h
        · exact absurd (hn h) hv
        · exact Or.inr h), ← e1, funext h3, sumOut_mul_const _ r hr, e2]
    rw [margK_congr (fun v hv => by
      simp only [Finset.mem_union, Finset.mem_sdiff, E, not_and, not_not]
      constructor
      · rintro ⟨h | h, hn⟩
        · exact absurd (hn h) hv
        · exact h
      · intro h
        exact ⟨Or.inr h, fun hY => absurd h (Finset.disjoint_left.mp hYZ hY)⟩)]
  rw [hXZ, h3 x]
  ring

/-- **A kernel independence gives the cross-multiplied form**, from either case. -/
theorem cross_of_kIndep (hq : PosKern W q) {X Y Z : Finset O} (hXY : Disjoint X Y)
    (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z) (h : KIndep W q X Y Z) (x) :
    margK W (X ∪ Y ∪ Z) q x * margK W Z q x = margK W (X ∪ Z) q x * margK W (Y ∪ Z) q x := by
  rcases h with ⟨-, h⟩ | ⟨-, h⟩
  · exact cross_of_funOf hq hXY hYZ h x
  · have := cross_of_funOf hq hXY.symm hXZ h x
    rw [Finset.union_comm Y X] at this
    rw [this, mul_comm]

/-- **Conditioning on more of `Y` changes nothing**: from the cross-multiplied form for
`X`, `Y`, `M`, the same form for `X` and any `S` between `M` and `M ∪ Y`. -/
theorem cross_of_cross (hq : PosKern W q) {X Y M S : Finset O} (hXY : Disjoint X Y)
    (hMS : M ⊆ S) (hSY : S ⊆ M ∪ Y)
    (h : ∀ x, margK W (X ∪ Y ∪ M) q x * margK W M q x =
      margK W (X ∪ M) q x * margK W (Y ∪ M) q x) (x) :
    margK W (X ∪ S) q x * margK W M q x = margK W (X ∪ M) q x * margK W S q x := by
  set k : Kern α := fun z => margK W (X ∪ M) q z / margK W M q z
  set E := (Y \ S) \ W
  have hEW : Disjoint E W := Finset.sdiff_disjoint
  have hEXM : Disjoint E (X ∪ M ∪ W) := by
    rw [Finset.disjoint_left]
    intro v hv hv'
    obtain ⟨⟨hvY, hvS⟩, hvW⟩ := Finset.mem_sdiff.mp hv |>.imp_left Finset.mem_sdiff.mp
    rcases Finset.mem_union.mp hv' with h' | h'
    · rcases Finset.mem_union.mp h' with h' | h'
      · exact Finset.disjoint_left.mp hXY h' hvY
      · exact hvS (hMS h')
    · exact hvW h'
  have hk : ∀ z (y : Assignment (α := α) E), k (setOn z y) = k z := fun z y =>
    DependsOn.setOn (S := X ∪ M ∪ W) (DependsOn.div
      ((dependsOn_margK W _ q).mono (by intro v; simp only [Finset.mem_union]; tauto))
      ((dependsOn_margK W _ q).mono (by intro v; simp only [Finset.mem_union]; tauto))) hEXM z y
  have h3 : ∀ z, margK W (X ∪ Y ∪ M) q z = margK W (Y ∪ M) q z * k z := fun z => by
    simp only [k]
    rw [← mul_div_assoc, ENNReal.eq_div_iff (margK_ne_zero hq M z) (margK_ne_top hq M z),
      mul_comm, h z, mul_comm]
  have hfacts : ∀ v, (v ∈ X → v ∉ Y) ∧ (v ∈ M → v ∈ S) ∧ (v ∈ S → v ∈ M ∨ v ∈ Y) :=
    fun v => ⟨fun h => Finset.disjoint_left.mp hXY h, fun h => hMS h,
      fun h => Finset.mem_union.mp (hSY h)⟩
  have hEsub : ∀ T : Finset O, Y ⊆ T → E ⊆ T := fun T hT v hv =>
    hT (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hv).1).1
  have hXS : margK W (X ∪ S) q x = sumOut E (margK W (X ∪ Y ∪ M) q) x := by
    rw [sumOut_margK (hEsub _ (by intro v; simp only [Finset.mem_union]; tauto)) hEW q]
    refine congrFun (margK_congr (fun v hv => ?_) q) x
    have := hfacts v
    simp only [Finset.mem_union, Finset.mem_sdiff, E]
    tauto
  have hS : margK W S q x = sumOut E (margK W (Y ∪ M) q) x := by
    rw [sumOut_margK (hEsub _ (by intro v; simp only [Finset.mem_union]; tauto)) hEW q]
    refine congrFun (margK_congr (fun v hv => ?_) q) x
    have := hfacts v
    simp only [Finset.mem_union, Finset.mem_sdiff, E]
    tauto
  rw [hXS, hS, funext h3, sumOut_mul_const _ k hk]
  have hM0 := margK_ne_zero hq M x
  have hMt := margK_ne_top hq M x
  simp only [k]
  rw [mul_assoc, ENNReal.div_mul_cancel hM0 hMt, mul_comm]

/-- In case (a), with every fixed vertex in `X ∪ Y ∪ Z`, **the conditional of `X` given
`Z` depends only on `X ∪ Z`**; in case (b) the fixed vertices lie in `X ∪ Z`. -/
theorem dependsOn_condK_of_kIndep (hq : PosKern W q) {X Y Z : Finset O} (hXY : Disjoint X Y)
    (hYZ : Disjoint Y Z) (hW : W ⊆ X ∪ Y ∪ Z) (h : KIndep W q X Y Z) :
    DependsOn (condK W X Z q) (X ∪ Z) := by
  rcases h with ⟨-, hf⟩ | ⟨hYW, -⟩
  · intro x x' hx
    have key : ∀ z, condK W X Z q z = margK W (X ∪ Y ∪ Z) q z / margK W (Y ∪ Z) q z :=
      fun z => by
        have hc := cross_of_funOf hq hXY hYZ hf z
        unfold condK
        exact (ENNReal.div_eq_div_iff (margK_ne_zero hq _ z) (margK_ne_top hq _ z)
          (margK_ne_zero hq _ z) (margK_ne_top hq _ z)).mpr
          (by rw [mul_comm (margK W (Y ∪ Z) q z), ← hc, mul_comm])
    rw [key x, key x']
    exact hf x x' hx
  · refine (dependsOn_condK X Z).mono fun v hv => ?_
    rcases Finset.mem_union.mp hv with h' | h'
    · exact h'
    · rcases Finset.mem_union.mp (hW h') with h'' | h''
      · rcases Finset.mem_union.mp h'' with h3 | h3
        · exact Finset.mem_union_left _ h3
        · exact absurd h' (Finset.disjoint_left.mp hYW h3)
      · exact Finset.mem_union_right _ h''

end pos

/-! ## Fixing -/

section fix

variable (A : ADMG O) {W : Finset O} {q : Kern α} {r : O}

/-- A fixable vertex is not in its own Markov blanket. -/
theorem notMem_mb_of_fixable (hr : A.Fixable W r) : r ∉ A.mb W r := by
  intro h
  rcases Finset.mem_union.mp h with h | h
  · obtain ⟨d, hd, hrd⟩ := mem_paSet.mp h
    have := (fixable_iff.mp hr).2 d (mem_desc.mpr (.single hrd)) hd
    subst this
    exact absurd ((A.fixG W).rank_strict_mono _ _ hrd) (lt_irrefl _)
  · exact (Finset.mem_erase.mp h).1 rfl

/-- **Fixing undone**: `φ_r(q) · q(x_r | x_mb(r)) = q`. -/
theorem fixK_mul_condK (hq : PosKern W q) (x) :
    A.fixK W r q x * condK W {r} (A.mb W r) q x = q x := by
  unfold fixK condK
  rw [← Finset.insert_eq]
  have h0 := margK_ne_zero hq (insert r (A.mb W r)) x
  have ht := margK_ne_top hq (insert r (A.mb W r)) x
  have h0' := margK_ne_zero hq (A.mb W r) x
  have ht' := margK_ne_top hq (A.mb W r) x
  simp only [div_eq_mul_inv]
  calc q x * margK W (A.mb W r) q x * (margK W (insert r (A.mb W r)) q x)⁻¹ *
        (margK W (insert r (A.mb W r)) q x * (margK W (A.mb W r) q x)⁻¹)
      = q x * (margK W (A.mb W r) q x * (margK W (A.mb W r) q x)⁻¹) *
        (margK W (insert r (A.mb W r)) q x * (margK W (insert r (A.mb W r)) q x)⁻¹) := by
        ring
    _ = q x := by rw [ENNReal.mul_inv_cancel h0' ht', ENNReal.mul_inv_cancel h0 ht, mul_one,
        mul_one]

/-- `φ_r(q) = q / q(x_r | x_mb(r))`. -/
theorem fixK_eq_div (hq : PosKern W q) (x) :
    A.fixK W r q x = q x / condK W {r} (A.mb W r) q x := by
  rw [← A.fixK_mul_condK hq x, ENNReal.mul_div_cancel_right (condK_ne_zero hq _ _ x)
    (condK_ne_top hq _ _ x)]

/-- **Summing `φ_r(q)` over the random vertices outside `{r} ∪ mb(r)`** gives the marginal
of `q` on `mb(r)`. -/
theorem sumOut_fixK (hq : PosKern W q) :
    sumOut (Wᶜ \ insert r (A.mb W r)) (A.fixK W r q) = margK W (A.mb W r) q := by
  funext x
  set g : Kern α := fun z => margK W (A.mb W r) q z / margK W (insert r (A.mb W r)) q z
  have hg : ∀ z (y : Assignment (α := α) (Wᶜ \ insert r (A.mb W r))), g (setOn z y) = g z :=
    fun z y => DependsOn.setOn (S := insert r (A.mb W r) ∪ W) (DependsOn.div
      ((dependsOn_margK W _ q).mono (by intro v; simp only [Finset.mem_union, Finset.mem_insert]; tauto))
      ((dependsOn_margK W _ q).mono (by intro v; simp only [Finset.mem_union, Finset.mem_insert]; tauto)))
      (by rw [Finset.disjoint_left]; intro v hv hv'; simp at hv hv'; tauto) z y
  have hfix : A.fixK W r q = fun z => q z * g z := funext fun z => by
    unfold fixK
    simp only [g, mul_div_assoc]
  rw [hfix, sumOut_mul_const _ g hg]
  show margK W (insert r (A.mb W r)) q x * g x = _
  simp only [g]
  rw [← mul_div_assoc, mul_comm, mul_div_assoc,
    ENNReal.div_self (margK_ne_zero hq _ x) (margK_ne_top hq _ x), mul_one]

/-- **The marginals of `φ_r(q)` on sets inside `mb(r) ∪ W` are those of `q`** (the
source's eq. `invariance-marg`). -/
theorem margK_fixK (hq : PosKern W q) (hr : A.Fixable W r) {T : Finset O}
    (hT : T ⊆ A.mb W r ∪ W) : margK (insert r W) T (A.fixK W r q) = margK W T q := by
  have hrmb := A.notMem_mb_of_fixable hr
  set E1 := Wᶜ \ insert r (A.mb W r)
  set E2 := (A.mb W r \ W) \ T
  have hsplit : (insert r W)ᶜ \ T = E2 ∪ E1 := by
    ext v
    simp only [Finset.mem_sdiff, Finset.mem_compl, Finset.mem_insert, Finset.mem_union, E1, E2,
      not_or]
    constructor
    · rintro ⟨⟨hvr, hvW⟩, hvT⟩
      by_cases hmb : v ∈ A.mb W r
      · exact Or.inl ⟨⟨hmb, hvW⟩, hvT⟩
      · exact Or.inr ⟨hvW, hvr, hmb⟩
    · rintro (⟨⟨hmb, hvW⟩, hvT⟩ | ⟨hvW, hvr, hmb⟩)
      · exact ⟨⟨fun h => hrmb (h ▸ hmb), hvW⟩, hvT⟩
      · exact ⟨⟨hvr, hvW⟩, fun h => (Finset.mem_union.mp (hT h)).elim hmb hvW⟩
  have hdisj : Disjoint E2 E1 := by
    rw [Finset.disjoint_left]
    intro v hv hv'
    simp only [Finset.mem_sdiff, Finset.mem_insert, not_or, E1, E2] at hv hv'
    exact hv'.2.2 hv.1.1
  rw [margK_eq, hsplit, sumOut_union hdisj, A.sumOut_fixK hq,
    sumOut_margK (fun v hv => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hv).1).1)
      (Finset.disjoint_left.mpr fun v hv => (Finset.mem_sdiff.mp
        (Finset.mem_sdiff.mp hv).1).2)]
  refine margK_congr (fun v hv => ?_) q
  have := @hT v
  simp only [Finset.mem_sdiff, Finset.mem_union] at this ⊢
  tauto

/-- **Fixing keeps a positive kernel** (the source's `lem:fixing-yields-kernel`). -/
theorem posKern_fixK (hq : PosKern W q) (hr : A.Fixable W r) :
    PosKern (insert r W) (A.fixK W r q) := by
  refine ⟨fun x => fixK_ne_zero A W r (hq.1 x) (margK_ne_top hq _ x), fun x => ?_⟩
  rw [A.margK_fixK hq hr (Finset.empty_subset _)]
  exact hq.2 x

end fix

/-! ## The chain rule along a list -/

section chain

omit [Fintype O] in
theorem toFinset_single (w : O) : [w].toFinset = {w} := by simp

/-- **The vertices before `v` in `o`** (all of `o` if `v` is not in it). -/
def preL (v : O) : List O → Finset O
  | [] => ∅
  | a :: l => if a = v then ∅ else insert a (preL v l)

/-- **The chain-rule factor** of `v` along `o`: `q(x_v | x_pre(v))`. -/
noncomputable def chainK (W : Finset O) (q : Kern α) (o : List O) (v : O) : Kern α :=
  condK W {v} (preL v o) q

omit [Fintype O] in
theorem preL_subset (v : O) (o : List O) : preL v o ⊆ o.toFinset := by
  induction o with
  | nil => simp [preL]
  | cons a l ih =>
    unfold preL
    split_ifs
    · exact Finset.empty_subset _
    · intro w hw
      simp only [List.toFinset_cons, Finset.mem_insert] at hw ⊢
      exact hw.imp_right fun h => ih h

omit [Fintype O] in
theorem notMem_preL (v : O) (o : List O) : v ∉ preL v o := by
  induction o with
  | nil => simp [preL]
  | cons a l ih =>
    unfold preL
    split_ifs with h
    · simp
    · simp only [Finset.mem_insert, not_or]
      exact ⟨fun h' => h h'.symm, ih⟩

omit [Fintype O] in
/-- Appending after `v` does not change what comes before `v`. -/
theorem preL_append_of_mem {v : O} {l : List O} (hv : v ∈ l) (m : List O) :
    preL v (l ++ m) = preL v l := by
  induction l with
  | nil => simp at hv
  | cons a l ih =>
    simp only [List.cons_append, preL]
    split_ifs with h
    · rfl
    · rw [ih ((List.mem_cons.mp hv).resolve_left fun h' => h h'.symm)]

omit [Fintype O] in
/-- Before a vertex appended after `l` comes all of `l`. -/
theorem preL_append_of_notMem {v : O} {l : List O} (hv : v ∉ l) (m : List O) :
    preL v (l ++ m) = l.toFinset ∪ preL v m := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.cons_append, preL, List.mem_cons, not_or] at hv ⊢
    rw [if_neg fun h => hv.1 h.symm, ih hv.2, List.toFinset_cons, Finset.insert_union]

omit [Fintype O] in
theorem preL_concat_self {w : O} {l : List O} (hw : w ∉ l) : preL w (l ++ [w]) = l.toFinset := by
  rw [preL_append_of_notMem hw]
  simp [preL]

variable {W : Finset O} {q : Kern α}

theorem chainK_append_of_mem {v : O} {l : List O} (hv : v ∈ l) (m : List O) :
    chainK W q (l ++ m) v = chainK W q l v := by
  unfold chainK
  rw [preL_append_of_mem hv]

/-- **The chain rule**: along a list of distinct vertices, the chain-rule factors multiply
to the marginal on them. -/
theorem prod_chainK (hq : PosKern W q) {o : List O} (ho : o.Nodup) (x) :
    ∏ v ∈ o.toFinset, chainK W q o v x = margK W o.toFinset q x := by
  induction o using List.reverseRecOn with
  | nil =>
    simp only [List.toFinset_nil, Finset.prod_empty]
    exact (hq.2 x).symm
  | append_singleton l w ih =>
    have hw : w ∉ l := by
      have := List.nodup_append.mp ho
      exact fun h => this.2.2 w h w (List.mem_singleton_self w) rfl
    have hl : l.Nodup := (List.nodup_append.mp ho).1
    rw [List.toFinset_append, toFinset_single, Finset.union_comm, ← Finset.insert_eq,
      Finset.prod_insert (by simpa using hw)]
    rw [Finset.prod_congr rfl fun v hv => by
      rw [chainK_append_of_mem (List.mem_toFinset.mp hv)], ih hl]
    unfold chainK
    rw [preL_concat_self hw]
    unfold condK
    rw [ENNReal.div_mul_cancel (margK_ne_zero hq _ x) (margK_ne_top hq _ x), Finset.insert_eq]

/-- With all random vertices in the list, the chain-rule factors multiply to the kernel. -/
theorem prod_chainK_eq (hq : PosKern W q) {o : List O} (ho : o.Nodup) (hall : Wᶜ ⊆ o.toFinset)
    (x) : ∏ v ∈ o.toFinset, chainK W q o v x = q x := by
  rw [prod_chainK hq ho, margK_of_compl_subset hall]

theorem dependsOn_chainK (o : List O) (v : O) :
    DependsOn (chainK W q o v) (insert v (preL v o) ∪ W) :=
  (dependsOn_condK {v} (preL v o)).mono (by
    intro w
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto)

/-- A chain-rule factor of a random vertex sums to one over its values. -/
theorem sumOut_chainK (hq : PosKern W q) {o : List O} {v : O} (hvW : v ∉ W) (x) :
    sumOut {v} (chainK W q o v) x = 1 :=
  sumOut_condK hq (notMem_preL v o) hvW x

/-- **Telescoping sums.** Factors along a list, each summing to one over its own vertex and
not reading the vertices after it: summing their product over a final segment leaves the
product over the rest. -/
theorem sumOut_prod_suffix (f : O → Kern α) :
    ∀ (l₂ l₁ : List O), (l₁ ++ l₂).Nodup →
      (∀ a b u, l₁ ++ l₂ = a ++ u :: b → DependsOn (f u) (b.toFinset)ᶜ) →
      (∀ u ∈ l₂, ∀ x, sumOut {u} (f u) x = 1) →
      sumOut l₂.toFinset (fun x => ∏ u ∈ (l₁ ++ l₂).toFinset, f u x) =
        fun x => ∏ u ∈ l₁.toFinset, f u x := by
  intro l₂
  induction l₂ using List.reverseRecOn with
  | nil =>
    intro l₁ _ _ _
    simp [sumOut_empty]
  | append_singleton l₂ w ih =>
    intro l₁ hnd hdep hsum
    have hw : w ∉ l₁ ++ l₂ := by
      rw [← List.append_assoc] at hnd
      have := List.nodup_append.mp hnd
      exact fun h => this.2.2 w h w (List.mem_singleton_self w) rfl
    have hnd' : (l₁ ++ l₂).Nodup := by
      rw [← List.append_assoc] at hnd
      exact (List.nodup_append.mp hnd).1
    rw [List.toFinset_append, toFinset_single, sumOut_union (by
      rw [Finset.disjoint_singleton_right]
      exact fun h => hw (List.mem_append_right _ (List.mem_toFinset.mp h)))]
    have hstep : sumOut {w} (fun x => ∏ u ∈ (l₁ ++ (l₂ ++ [w])).toFinset, f u x) =
        fun x => ∏ u ∈ (l₁ ++ l₂).toFinset, f u x := by
      funext x
      have hw' : w ∉ (l₁ ++ l₂).toFinset := fun h => hw (List.mem_toFinset.mp h)
      have hfun : (fun x => ∏ u ∈ (l₁ ++ (l₂ ++ [w])).toFinset, f u x) =
          fun x => f w x * ∏ u ∈ (l₁ ++ l₂).toFinset, f u x := funext fun x => by
        rw [← List.append_assoc, List.toFinset_append, toFinset_single, Finset.union_comm,
          ← Finset.insert_eq, Finset.prod_insert hw']
      rw [hfun, sumOut_mul_const]
      · rw [hsum w (List.mem_append_right _ (List.mem_singleton_self w)) x, one_mul]
      · intro z y
        refine Finset.prod_congr rfl fun u hu => ?_
        obtain ⟨a, b, hab⟩ := List.append_of_mem (List.mem_toFinset.mp hu)
        have := hdep a (b ++ [w]) u (by
          rw [← List.append_assoc, hab]; simp only [List.append_assoc, List.cons_append])
        exact this.setOn (by simp) z y
    rw [hstep]
    exact ih l₁ hnd' (fun a b u h => by
      have := hdep a (b ++ [w]) u (by
        rw [← List.append_assoc, h]; simp only [List.append_assoc, List.cons_append])
      exact this.mono fun v hv => by
        simp only [Finset.mem_compl, List.mem_toFinset, List.mem_append, not_or] at hv ⊢
        exact hv.1) (fun u hu => hsum u (List.mem_append_left _ hu))

end chain

end PearlDoCalculus.ADMG
