/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.Nested.Fixing
public import PearlDoCalculus.Util.Assignment
public import PearlDoCalculus.Util.ENNReal

/-!
# Kernels and fixing on kernels

The kernel side of the nested Markov model (Richardson, Evans, Robins and Shpitser 2023;
`docs/design-phase3.md`, items 1 and 3).

**Kernels.** A kernel after fixing `W` is a function `q` on full assignments of the
vertices to `ℝ≥0∞`: the coordinates in `W` are its inputs and the others its random part,
`q(x_V | x_W)` with `V = Wᶜ`. `Identification.CFactor.Q` has this shape. Normalization is
not part of the type.

**Marginals.** `sumOut T q x` sums `q` over all values on `T`, the other coordinates taken
from `x` (`setOn x y` overwrites `x` on `T` by `y`). The marginal of `q` on the random
vertices in `S`, as a function of the full assignment, is `margK W S q = sumOut (Wᶜ ∖ S) q`:
the source's `q_V(x_S | x_W)`. It does not depend on the coordinates that are summed
(`sumOut_setOn`), sums split along disjoint sets (`sumOut_union`), and factors constant in
the summed coordinates come out (`sumOut_mul_const`, `sumOut_div_const`).

**Fixing a vertex** (the source's eq. `fix-kernel`, the owner's decision 1):
`φ_r(q) = q / q(x_r | x_mb(r))`, with the Markov blanket `mb` of `r` after `W`. Written
without nested division, `fixK A W r q x = q x · q(x_mb) / q(x_r, x_mb)`. `fixSeqK` fixes
along a list.

**Independence in a kernel** (the source's Def. `def:ind`, read literally, as (a) ∨ (b)):
`FunOf W q X Y Z` says that `q(x_X | x_Y, x_Z, x_W)` depends only on `x_X` and `x_Z`; then
`KIndep W q X Y Z` is `(X ∩ W = ∅ ∧ FunOf W q X Y Z) ∨ (Y ∩ W = ∅ ∧ FunOf W q Y X Z)`.

**Main definitions.** `ADMG.Kern`, `ADMG.setOn`, `ADMG.sumOut`, `ADMG.margK`,
`ADMG.fixK`, `ADMG.fixSeqK`, `ADMG.FunOf`, `ADMG.KIndep`.

**Main results.** `ADMG.sumOut_union`, `ADMG.sumOut_setOn`, `ADMG.sumOut_pmf_univ`,
`ADMG.sumOut_pmf_le_one`, `ADMG.fixK_ne_zero`, `ADMG.fixK_ne_top`, and
`ADMG.funOf_empty_iff`: with nothing fixed, case (a) of `KIndep` is ordinary conditional
independence, in the cross-multiplied form of `CausalModel.CondIndep`, for positive laws.
-/

@[expose] public section

open PearlDoCalculus.DAG.CausalModel
open scoped ENNReal

namespace PearlDoCalculus.ADMG

variable {O : Type*} [DecidableEq O] [Fintype O] {α : O → Type*}

/-- **A kernel**: a function on full assignments. After fixing `W`, the coordinates in `W`
are its inputs. -/
abbrev Kern (α : O → Type*) : Type _ := Assignment (α := α) (Finset.univ : Finset O) → ℝ≥0∞

/-- `x` with its values on `T` replaced by `y`. -/
def setOn {T : Finset O} (x : Assignment (α := α) (Finset.univ : Finset O))
    (y : Assignment (α := α) T) : Assignment (α := α) (Finset.univ : Finset O) :=
  fun v => if h : v.1 ∈ T then y ⟨v.1, h⟩ else x v

/-- **Summing out `T`**: the sum of `q` over all values on `T`, the rest taken from `x`. -/
noncomputable def sumOut (T : Finset O) (q : Kern α) : Kern α :=
  fun x => ∑' y : Assignment (α := α) T, q (setOn x y)

/-- **The marginal** `q(x_S | x_W)` of a kernel after fixing `W`: sum over the random
vertices outside `S`. -/
noncomputable def margK (W S : Finset O) (q : Kern α) : Kern α := sumOut (Wᶜ \ S) q

/-- **Fixing a vertex** (the source's eq. `fix-kernel`): `φ_r(q) = q / q(x_r | x_mb(r))`,
written as `q · q(x_mb) / q(x_r, x_mb)`, with `mb` the Markov blanket of `r` after `W`. -/
noncomputable def fixK (A : ADMG O) (W : Finset O) (r : O) (q : Kern α) : Kern α :=
  fun x => q x * margK W (A.mb W r) q x / margK W (insert r (A.mb W r)) q x

/-- **Fixing along a sequence**, after `W`. -/
noncomputable def fixSeqK (A : ADMG O) : Finset O → List O → Kern α → Kern α
  | _, [], q => q
  | W, r :: l, q => fixSeqK A (insert r W) l (A.fixK W r q)

/-- `q(x_X | x_Y, x_Z, x_W)` depends only on `x_X` and `x_Z`. -/
def FunOf (W : Finset O) (q : Kern α) (X Y Z : Finset O) : Prop :=
  ∀ x x' : Assignment (α := α) (Finset.univ : Finset O),
    (∀ v ∈ X ∪ Z, x ⟨v, Finset.mem_univ v⟩ = x' ⟨v, Finset.mem_univ v⟩) →
      margK W (X ∪ Y ∪ Z) q x / margK W (Y ∪ Z) q x =
        margK W (X ∪ Y ∪ Z) q x' / margK W (Y ∪ Z) q x'

/-- **Independence in a kernel** (the source's Def. `def:ind`): `X ⊥⊥ Y | Z` in `q` after
fixing `W`, by case (a) or case (b). -/
def KIndep (W : Finset O) (q : Kern α) (X Y Z : Finset O) : Prop :=
  (Disjoint X W ∧ FunOf W q X Y Z) ∨ (Disjoint Y W ∧ FunOf W q Y X Z)

@[simp] theorem fixSeqK_nil (A : ADMG O) (W : Finset O) (q : Kern α) :
    A.fixSeqK W [] q = q := rfl

@[simp] theorem fixSeqK_cons (A : ADMG O) (W : Finset O) (r : O) (l : List O) (q : Kern α) :
    A.fixSeqK W (r :: l) q = A.fixSeqK (insert r W) l (A.fixK W r q) := rfl

theorem fixSeqK_append (A : ADMG O) (W : Finset O) (l l' : List O) (q : Kern α) :
    A.fixSeqK W (l ++ l') q = A.fixSeqK (W ∪ l.toFinset) l' (A.fixSeqK W l q) := by
  induction l generalizing W q with
  | nil => simp
  | cons r l ih =>
    simp only [List.cons_append, fixSeqK_cons, ih, List.toFinset_cons]
    congr 1
    ext x
    simp only [Finset.mem_union, Finset.mem_insert]
    tauto

/-! ## Overwriting -/

theorem setOn_apply_mem {T : Finset O} (x : Assignment (α := α) (Finset.univ : Finset O))
    (y : Assignment (α := α) T) (v : {v // v ∈ (Finset.univ : Finset O)}) (h : v.1 ∈ T) :
    setOn x y v = y ⟨v.1, h⟩ := dif_pos h

theorem setOn_apply_notMem {T : Finset O} (x : Assignment (α := α) (Finset.univ : Finset O))
    (y : Assignment (α := α) T) (v : {v // v ∈ (Finset.univ : Finset O)}) (h : v.1 ∉ T) :
    setOn x y v = x v := dif_neg h

/-- Overwriting on `T` twice: the second wins, if it covers the first. -/
theorem setOn_setOn_of_subset {T T' : Finset O} (h : T' ⊆ T)
    (x : Assignment (α := α) (Finset.univ : Finset O)) (y' : Assignment (α := α) T')
    (y : Assignment (α := α) T) : setOn (setOn x y') y = setOn x y := by
  funext v
  by_cases hv : v.1 ∈ T
  · rw [setOn_apply_mem _ _ v hv, setOn_apply_mem _ _ v hv]
  · rw [setOn_apply_notMem _ _ v hv, setOn_apply_notMem _ _ v hv,
      setOn_apply_notMem _ _ v (fun h' => hv (h h'))]

/-- Overwriting by the values already there changes nothing. -/
theorem setOn_restrict {T : Finset O} (x : Assignment (α := α) (Finset.univ : Finset O)) :
    setOn x (x.restrict (Finset.subset_univ T)) = x := by
  funext v
  by_cases hv : v.1 ∈ T
  · rw [setOn_apply_mem _ _ v hv]
    rfl
  · rw [setOn_apply_notMem _ _ v hv]

/-- Overwriting everything gives the new values. -/
theorem setOn_univ (x : Assignment (α := α) (Finset.univ : Finset O))
    (y : Assignment (α := α) (Finset.univ : Finset O)) : setOn x y = y := by
  funext v
  rw [setOn_apply_mem _ _ v (Finset.mem_univ _)]

/-- Overwriting on disjoint sets, in either order. -/
theorem setOn_comm {T T' : Finset O} (h : Disjoint T T')
    (x : Assignment (α := α) (Finset.univ : Finset O)) (y : Assignment (α := α) T)
    (y' : Assignment (α := α) T') : setOn (setOn x y) y' = setOn (setOn x y') y := by
  funext v
  by_cases hv : v.1 ∈ T
  · have hv' : v.1 ∉ T' := Finset.disjoint_left.mp h hv
    rw [setOn_apply_notMem _ _ v hv', setOn_apply_mem _ _ v hv, setOn_apply_mem _ _ v hv]
  · by_cases hv' : v.1 ∈ T'
    · rw [setOn_apply_mem _ _ v hv', setOn_apply_notMem _ _ v hv, setOn_apply_mem _ _ v hv']
    · rw [setOn_apply_notMem _ _ v hv', setOn_apply_notMem _ _ v hv,
        setOn_apply_notMem _ _ v hv, setOn_apply_notMem _ _ v hv']

/-- Values off `T` survive overwriting on `T`. -/
theorem setOn_eq_on_compl {T : Finset O} (x : Assignment (α := α) (Finset.univ : Finset O))
    (y : Assignment (α := α) T) (v : O) (hv : v ∉ T) :
    setOn x y ⟨v, Finset.mem_univ v⟩ = x ⟨v, Finset.mem_univ v⟩ := dif_neg hv

/-! ## Sums -/

/-- The summed coordinates do not matter. -/
theorem sumOut_setOn {T T' : Finset O} (h : T' ⊆ T) (q : Kern α)
    (x : Assignment (α := α) (Finset.univ : Finset O)) (y' : Assignment (α := α) T') :
    sumOut T q (setOn x y') = sumOut T q x := by
  unfold sumOut
  exact tsum_congr fun y => by rw [setOn_setOn_of_subset h]

/-- If two assignments agree off `T`, the sums over `T` agree. -/
theorem sumOut_congr {T : Finset O} (q : Kern α)
    {x x' : Assignment (α := α) (Finset.univ : Finset O)}
    (h : ∀ v, v ∉ T → x ⟨v, Finset.mem_univ v⟩ = x' ⟨v, Finset.mem_univ v⟩) :
    sumOut T q x = sumOut T q x' := by
  unfold sumOut
  refine tsum_congr fun y => congrArg q ?_
  funext v
  by_cases hv : v.1 ∈ T
  · rw [setOn_apply_mem _ _ v hv, setOn_apply_mem _ _ v hv]
  · rw [setOn_apply_notMem _ _ v hv, setOn_apply_notMem _ _ v hv]
    exact h v.1 hv

/-- Summing over nothing. -/
theorem sumOut_empty (q : Kern α) : sumOut ∅ q = q := by
  funext x
  unfold sumOut
  have hu : ∀ y y' : Assignment (α := α) (∅ : Finset O), y = y' := fun y y' =>
    funext fun v => absurd v.2 (Finset.notMem_empty _)
  rw [tsum_eq_single (x.restrict (Finset.empty_subset _))
    (fun y hy => absurd (hu y _) hy), setOn_restrict]

/-- **Sums split along disjoint sets.** -/
theorem sumOut_union {T T' : Finset O} (h : Disjoint T T') (q : Kern α) :
    sumOut (T ∪ T') q = sumOut T (sumOut T' q) := by
  funext x
  unfold sumOut
  refine ENNReal.tsum_eq_tsum_tsum_of_iff (fun a b => Assignment.join a b)
    (fun c => c.restrict Finset.subset_union_left)
    (fun c => c.restrict Finset.subset_union_right) (fun c a b => ?_) _ |>.trans ?_
  · constructor
    · rintro rfl
      exact ⟨(Assignment.restrict_join_left a b).symm,
        (Assignment.restrict_join_right a b (fun v ha hb =>
          absurd hb (Finset.disjoint_left.mp h ha))).symm⟩
    · rintro ⟨rfl, rfl⟩
      funext v
      obtain ⟨v, hv⟩ := v
      simp only [Assignment.join, Assignment.restrict]
      split_ifs <;> rfl
  · refine tsum_congr fun a => tsum_congr fun b => congrArg q ?_
    funext v
    by_cases hv : v.1 ∈ T
    · have hv' : v.1 ∉ T' := Finset.disjoint_left.mp h hv
      rw [setOn_apply_mem _ _ v (Finset.mem_union_left _ hv), setOn_apply_notMem _ _ v hv',
        setOn_apply_mem _ _ v hv]
      simp only [Assignment.join, dif_pos hv]
    · by_cases hv' : v.1 ∈ T'
      · rw [setOn_apply_mem _ _ v (Finset.mem_union_right _ hv'), setOn_apply_mem _ _ v hv']
        simp only [Assignment.join, dif_neg hv]
      · rw [setOn_apply_notMem _ _ v (by simp [hv, hv']), setOn_apply_notMem _ _ v hv',
          setOn_apply_notMem _ _ v hv]

/-- Sums over equal sets are equal. -/
theorem sumOut_eq_of_eq {T T' : Finset O} (h : T = T') (q : Kern α) :
    sumOut T q = sumOut T' q := by rw [h]

/-- **A factor that does not depend on the summed coordinates comes out.** -/
theorem sumOut_mul_const {T : Finset O} (f c : Kern α)
    (hc : ∀ (z : Assignment (α := α) (Finset.univ : Finset O)) (y : Assignment (α := α) T),
      c (setOn z y) = c z) (x : Assignment (α := α) (Finset.univ : Finset O)) :
    sumOut T (fun z => f z * c z) x = sumOut T f x * c x := by
  unfold sumOut
  simp_rw [hc x]
  exact ENNReal.tsum_mul_right

theorem sumOut_div_const {T : Finset O} (f c : Kern α)
    (hc : ∀ (z : Assignment (α := α) (Finset.univ : Finset O)) (y : Assignment (α := α) T),
      c (setOn z y) = c z) (x : Assignment (α := α) (Finset.univ : Finset O)) :
    sumOut T (fun z => f z / c z) x = sumOut T f x / c x := by
  simp_rw [div_eq_mul_inv]
  exact sumOut_mul_const f (fun z => (c z)⁻¹) (fun z y => by rw [hc z y]) x

/-- A sum is at least its term at the current values. -/
theorem le_sumOut (T : Finset O) (q : Kern α) (x : Assignment (α := α) (Finset.univ : Finset O)) :
    q x ≤ sumOut T q x := by
  unfold sumOut
  calc q x = q (setOn x (x.restrict (Finset.subset_univ T))) := by rw [setOn_restrict]
    _ ≤ ∑' y, q (setOn x y) :=
      ENNReal.le_tsum (f := fun y => q (setOn x y)) (x.restrict (Finset.subset_univ T))

theorem sumOut_ne_zero (T : Finset O) {q : Kern α}
    {x : Assignment (α := α) (Finset.univ : Finset O)} (h : q x ≠ 0) : sumOut T q x ≠ 0 :=
  fun h0 => h (le_zero_iff.mp (h0 ▸ le_sumOut T q x))

/-- **A sum over more coordinates is larger.** -/
theorem sumOut_le_of_subset {T T' : Finset O} (h : T ⊆ T') (q : Kern α)
    (x : Assignment (α := α) (Finset.univ : Finset O)) : sumOut T q x ≤ sumOut T' q x := by
  have e : T' = T ∪ (T' \ T) := (Finset.union_sdiff_of_subset h).symm
  rw [sumOut_eq_of_eq e q, sumOut_union Finset.disjoint_sdiff]
  show ∑' y, q (setOn x y) ≤ ∑' y, sumOut (T' \ T) q (setOn x y)
  exact ENNReal.tsum_le_tsum fun y => le_sumOut _ _ _

/-- **A sum keeps the invariance of its terms** under overwriting coordinates it does not
sum. -/
theorem sumOut_setOn_of_invariant {T S : Finset O} (hTS : Disjoint T S) {f : Kern α}
    (hf : ∀ (z : Assignment (α := α) (Finset.univ : Finset O)) (y : Assignment (α := α) S),
      f (setOn z y) = f z)
    (x : Assignment (α := α) (Finset.univ : Finset O)) (y : Assignment (α := α) S) :
    sumOut T f (setOn x y) = sumOut T f x := by
  unfold sumOut
  refine tsum_congr fun y' => ?_
  rw [setOn_comm hTS.symm, hf]

/-- A sum of a law over all values is 1. -/
theorem sumOut_pmf_univ (P : PMF (Assignment (α := α) (Finset.univ : Finset O)))
    (x : Assignment (α := α) (Finset.univ : Finset O)) : sumOut Finset.univ (⇑P) x = 1 := by
  unfold sumOut
  simp_rw [setOn_univ]
  exact P.tsum_coe

/-- A partial sum of a law is at most 1. -/
theorem sumOut_pmf_le_one (T : Finset O) (P : PMF (Assignment (α := α) (Finset.univ : Finset O)))
    (x : Assignment (α := α) (Finset.univ : Finset O)) : sumOut T (⇑P) x ≤ 1 := by
  unfold sumOut
  have hinj : Function.Injective (fun y : Assignment (α := α) T => setOn x y) := by
    intro y y' hyy
    funext v
    have := congrFun hyy ⟨v.1, Finset.mem_univ _⟩
    simp only at this
    rwa [setOn_apply_mem _ _ _ v.2, setOn_apply_mem _ _ _ v.2] at this
  calc ∑' y, P (setOn x y) ≤ ∑' z, P z := ENNReal.tsum_comp_le_tsum_of_injective hinj _
    _ = 1 := P.tsum_coe

theorem sumOut_pmf_ne_top (T : Finset O) (P : PMF (Assignment (α := α) (Finset.univ : Finset O)))
    (x : Assignment (α := α) (Finset.univ : Finset O)) : sumOut T (⇑P) x ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (sumOut_pmf_le_one T P x)

/-! ## Marginals -/

theorem margK_eq (W S : Finset O) (q : Kern α) : margK W S q = sumOut (Wᶜ \ S) q := rfl

/-- The marginal on all random vertices is the kernel. -/
theorem margK_of_compl_subset {W S : Finset O} (h : Wᶜ ⊆ S) (q : Kern α) :
    margK W S q = q := by
  rw [margK_eq, Finset.sdiff_eq_empty_iff_subset.mpr h, sumOut_empty]

/-- The marginal does not depend on the coordinates it sums. -/
theorem margK_setOn {W S T : Finset O} (h : T ⊆ Wᶜ \ S) (q : Kern α)
    (x : Assignment (α := α) (Finset.univ : Finset O)) (y : Assignment (α := α) T) :
    margK W S q (setOn x y) = margK W S q x :=
  sumOut_setOn h q x y

/-! ## Positivity of a fixed kernel -/

/-- **Fixing keeps a kernel positive**, where the joint marginal of `r` and its blanket is
finite. -/
theorem fixK_ne_zero (A : ADMG O) (W : Finset O) (r : O) {q : Kern α}
    {x : Assignment (α := α) (Finset.univ : Finset O)} (hq : q x ≠ 0)
    (hm : margK W (insert r (A.mb W r)) q x ≠ ⊤) : A.fixK W r q x ≠ 0 := by
  unfold fixK
  rw [Ne, ENNReal.div_eq_zero_iff, not_or]
  exact ⟨mul_ne_zero hq (sumOut_ne_zero _ hq), hm⟩

/-- **Fixing keeps a kernel finite**, where the marginal of the blanket is finite. -/
theorem fixK_ne_top (A : ADMG O) (W : Finset O) (r : O) {q : Kern α}
    {x : Assignment (α := α) (Finset.univ : Finset O)} (hq0 : q x ≠ 0) (hq : q x ≠ ⊤)
    (hm : margK W (A.mb W r) q x ≠ ⊤) : A.fixK W r q x ≠ ⊤ :=
  ENNReal.div_ne_top (ENNReal.mul_ne_top hq hm) (sumOut_ne_zero _ hq0)

/-! ## With nothing fixed, independence in a kernel is ordinary independence -/

section empty

variable (P : PMF (Assignment (α := α) (Finset.univ : Finset O)))

private theorem margK_split {S S' : Finset O} (h : S ⊆ S') (q : Kern α) :
    margK ∅ S q = sumOut (S' \ S) (margK ∅ S' q) := by
  rw [margK_eq, margK_eq, ← sumOut_union]
  · congr 1
    ext v
    simp only [Finset.mem_sdiff, Finset.mem_compl, Finset.notMem_empty, not_false_eq_true,
      true_and, Finset.mem_union]
    constructor
    · intro hv
      by_cases hv' : v ∈ S'
      · exact Or.inl ⟨hv', hv⟩
      · exact Or.inr hv'
    · rintro (⟨_, hv⟩ | hv)
      · exact hv
      · exact fun h' => hv (h h')
  · rw [Finset.disjoint_left]
    intro v hv hv'
    exact (Finset.mem_sdiff.mp hv').2 (Finset.mem_sdiff.mp hv).1

private theorem margK_congr_on {S : Finset O} (q : Kern α)
    {x x' : Assignment (α := α) (Finset.univ : Finset O)}
    (h : ∀ v ∈ S, x ⟨v, Finset.mem_univ v⟩ = x' ⟨v, Finset.mem_univ v⟩) :
    margK ∅ S q x = margK ∅ S q x' :=
  sumOut_congr q fun v hv => h v (by simpa using hv)

variable {P}

/-- **With nothing fixed, case (a) of `KIndep` is ordinary conditional independence**, in
the cross-multiplied form of `CausalModel.CondIndep`, for a positive law and disjoint
sets. -/
theorem funOf_empty_iff (hpos : ∀ x, P x ≠ 0) {X Y Z : Finset O} (hXY : Disjoint X Y)
    (hYZ : Disjoint Y Z) :
    FunOf ∅ (⇑P) X Y Z ↔ ∀ x, margK ∅ (X ∪ Y ∪ Z) (⇑P) x * margK ∅ Z (⇑P) x =
      margK ∅ (X ∪ Z) (⇑P) x * margK ∅ (Y ∪ Z) (⇑P) x := by
  have ne0 : ∀ S x, margK ∅ S (⇑P) x ≠ 0 := fun S x => sumOut_ne_zero _ (hpos x)
  have netop : ∀ S x, margK ∅ S (⇑P) x ≠ ⊤ := fun S x => sumOut_pmf_ne_top _ P x
  have hYsub : Disjoint Y (X ∪ Z) := Finset.disjoint_union_right.mpr ⟨hXY.symm, hYZ⟩
  have e1 : (X ∪ Y ∪ Z) \ (X ∪ Z) = Y := by
    ext v
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨(h | h) | h, hn⟩
      exacts [absurd (Or.inl h) hn, h, absurd (Or.inr h) hn]
    · intro hv
      exact ⟨Or.inl (Or.inr hv), fun h => h.elim (fun h => Finset.disjoint_left.mp hXY h hv)
        (fun h => Finset.disjoint_left.mp hYZ hv h)⟩
  have e2 : (Y ∪ Z) \ Z = Y := by
    ext v
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨h | h, hn⟩
      exacts [h, absurd h hn]
    · intro hv
      exact ⟨Or.inl hv, fun h => Finset.disjoint_left.mp hYZ hv h⟩
  have hXZ_eq : margK ∅ (X ∪ Z) (⇑P) = sumOut Y (margK ∅ (X ∪ Y ∪ Z) (⇑P)) := by
    rw [margK_split (S' := X ∪ Y ∪ Z) (fun v hv => by
      simp only [Finset.mem_union] at hv ⊢; tauto), e1]
  have hZ_eq : margK ∅ Z (⇑P) = sumOut Y (margK ∅ (Y ∪ Z) (⇑P)) := by
    rw [margK_split (S' := Y ∪ Z) Finset.subset_union_right, e2]
  constructor
  · intro hf x
    set r : Kern α := fun z => margK ∅ (X ∪ Y ∪ Z) (⇑P) z / margK ∅ (Y ∪ Z) (⇑P) z
    have hr : ∀ z (y : Assignment (α := α) Y), r (setOn z y) = r z := by
      intro z y
      refine hf _ _ fun v hv => ?_
      exact setOn_eq_on_compl z y v (Finset.disjoint_right.mp hYsub hv)
    have h3 : ∀ z, margK ∅ (X ∪ Y ∪ Z) (⇑P) z = margK ∅ (Y ∪ Z) (⇑P) z * r z := fun z => by
      rw [mul_comm]
      exact (ENNReal.div_mul_cancel (ne0 (Y ∪ Z) z) (netop (Y ∪ Z) z)).symm
    have hxz : margK ∅ (X ∪ Z) (⇑P) x = r x * margK ∅ Z (⇑P) x := by
      rw [hXZ_eq, funext h3, hZ_eq, sumOut_mul_const _ r hr x, mul_comm]
    rw [hxz, h3 x]
    ring
  · intro hc x x' hxx
    have key : ∀ z, margK ∅ (X ∪ Y ∪ Z) (⇑P) z / margK ∅ (Y ∪ Z) (⇑P) z =
        margK ∅ (X ∪ Z) (⇑P) z / margK ∅ Z (⇑P) z := fun z =>
      (ENNReal.div_eq_div_iff (ne0 Z z) (netop Z z) (ne0 (Y ∪ Z) z) (netop (Y ∪ Z) z)).mpr
        (by rw [mul_comm, hc z, mul_comm])
    rw [key x, key x', margK_congr_on (S := X ∪ Z) _ hxx,
      margK_congr_on (S := Z) _ (fun v hv => hxx v (Finset.mem_union_right _ hv))]

end empty

end PearlDoCalculus.ADMG
