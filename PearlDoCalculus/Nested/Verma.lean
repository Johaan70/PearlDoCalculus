/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.Nested.Kernel
public import PearlDoCalculus.ADMG.Projection
public import PearlDoCalculus.Verma

/-!
# The Verma constraint as a nested independence

`docs/design-phase3.md`, item 5. The Verma ADMG `vA` is the latent projection of
`Verma.vG`: `a → b → c → d` and `b ↔ d` (the source's figure `fig:verma1`(i) has also
`a → c`).

**Fixing along `⟨a, c, b⟩` computes the Verma functional** (`fix_acb`), for every positive
law `P` on the four observed vertices:

  `φ_⟨a,c,b⟩(P)(x) = Σ_b P(a,b,c,d) P(a,b) / (P(a) P(a,b,c))`.

The three steps: the Markov blanket of `a` is empty, so fixing `a` divides by `P(a)`; after
that the blanket of `c` is `{b}`, so fixing `c` divides by `P(c | a, b)`; after that `b`
and `d` form one district with parents `a`, `c`, the blanket of `b` is `{a, c, d}`, and
fixing `b` sums `b` out. The blankets are computed by `decide`.

**The order of fixing matters off the model** (`fix_order_matters`, `docs/design-phase3.md`,
decision 2): for the law with `a`, `b`, `d` fair coins and `c = a xor b` with probability
`3/4`, which is not Markov for `vA`, the valid sequences `⟨a, c⟩` and `⟨c, a⟩` give
different kernels. Order invariance (phase 3, unit 6) is proved for laws of latent-DAG
models only.

**Main definitions.** `Nested.Verma.vA`, and its vertices `va`, `vb`, `vc`, `vd`;
`Nested.Verma.xorLaw`.

**Main results.** `Nested.Verma.fix_acb`, `Nested.Verma.fix_order_matters`.
-/

@[expose] public section

open PearlDoCalculus PearlDoCalculus.ADMG PearlDoCalculus.DAG.CausalModel
open scoped ENNReal

namespace Nested.Verma

/-- The observed vertices of `Verma.vG`. -/
abbrev Ob : Type := {v : Fin 5 // v ∉ ({0} : Finset (Fin 5))}

/-- **The Verma ADMG**, the latent projection of `Verma.vG`: `a → b → c → d`, `b ↔ d`. -/
abbrev vA : ADMG Ob := ADMG.proj Verma.vG {0}

/-- The observed vertices `a`, `b`, `c`, `d`. -/
def va : Ob := ⟨1, by decide⟩
def vb : Ob := ⟨2, by decide⟩
def vc : Ob := ⟨3, by decide⟩
def vd : Ob := ⟨4, by decide⟩

theorem mb_a : vA.mb ∅ va = ∅ := by decide
theorem mb_c : vA.mb (insert va ∅) vc = {vb} := by decide
theorem mb_b : vA.mb (insert vc (insert va ∅)) vb = {va, vc, vd} := by decide

/-! ## Fixing along `⟨a, c, b⟩` -/

section fix

variable {β : Ob → Type*} (P : PMF (Assignment (α := β) (Finset.univ : Finset Ob)))

private theorem div_algebra {p a b c : ℝ≥0∞} (ha0 : a ≠ 0) (hat : a ≠ ⊤) (hc0 : c ≠ 0)
    (hct : c ≠ ⊤) : p / a * (b / a) / (c / a) = p * b / (a * c) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
    ENNReal.mul_inv (Or.inl hc0) (Or.inl hct), ENNReal.mul_inv (Or.inl ha0) (Or.inl hat),
    inv_inv]
  calc p * a⁻¹ * (b * a⁻¹) * (c⁻¹ * a) = p * b * (a⁻¹ * c⁻¹) * (a * a⁻¹) := by ring
    _ = p * b * (a⁻¹ * c⁻¹) := by rw [ENNReal.mul_inv_cancel ha0 hat, mul_one]

/-- The kernel after fixing `a` and `c`: `P(a,b,c,d) P(a,b) / (P(a) P(a,b,c))`. -/
noncomputable def kAC : Kern β := fun z =>
  P z * margK ∅ {va, vb} (⇑P) z / (margK ∅ {va} (⇑P) z * margK ∅ {va, vb, vc} (⇑P) z)

variable {P}

theorem fix_a (x) : vA.fixK ∅ va (⇑P) x = P x / margK ∅ {va} (⇑P) x := by
  unfold fixK
  rw [mb_a, margK_eq, Finset.sdiff_empty, Finset.compl_empty, sumOut_pmf_univ, mul_one]
  rfl

theorem fix_ac (hpos : ∀ x, P x ≠ 0) (x) :
    vA.fixK (insert va ∅) vc (vA.fixK ∅ va (⇑P)) x = kAC P x := by
  have h1 : vA.fixK ∅ va (⇑P) = fun z => P z * (margK ∅ {va} (⇑P) z)⁻¹ := by
    funext z
    rw [fix_a, div_eq_mul_inv]
  have hinv : ∀ (T : Finset Ob), T ⊆ (∅ : Finset Ob)ᶜ \ {va} → ∀ z (y : Assignment (α := β) T),
      (fun z => (margK ∅ {va} (⇑P) z)⁻¹) (setOn z y) = (margK ∅ {va} (⇑P) z)⁻¹ :=
    fun T hT z y => by simp only [margK_setOn hT]
  rw [h1]
  unfold fixK
  rw [mb_c]
  have e1 : (insert va ∅ : Finset Ob)ᶜ \ {vb} = (∅ : Finset Ob)ᶜ \ {va, vb} := by decide
  have e2 : (insert va ∅ : Finset Ob)ᶜ \ insert vc {vb} = (∅ : Finset Ob)ᶜ \ {va, vb, vc} := by
    decide
  have s1 : (∅ : Finset Ob)ᶜ \ {va, vb} ⊆ (∅ : Finset Ob)ᶜ \ {va} := by decide
  have s2 : (∅ : Finset Ob)ᶜ \ {va, vb, vc} ⊆ (∅ : Finset Ob)ᶜ \ {va} := by decide
  set f1 : Kern β := fun z => P z * (margK ∅ {va} (⇑P) z)⁻¹
  have m1 : margK (insert va ∅) {vb} f1 x = margK ∅ {va, vb} (⇑P) x * (margK ∅ {va} (⇑P) x)⁻¹ := by
    rw [margK_eq (insert va ∅) {vb}, e1]
    exact sumOut_mul_const (⇑P) (fun z => (margK ∅ {va} (⇑P) z)⁻¹) (hinv _ s1) x
  have m2 : margK (insert va ∅) (insert vc {vb}) f1 x =
      margK ∅ {va, vb, vc} (⇑P) x * (margK ∅ {va} (⇑P) x)⁻¹ := by
    rw [margK_eq (insert va ∅) (insert vc {vb}), e2]
    exact sumOut_mul_const (⇑P) (fun z => (margK ∅ {va} (⇑P) z)⁻¹) (hinv _ s2) x
  rw [m1, m2]
  have ha0 : margK ∅ {va} (⇑P) x ≠ 0 := sumOut_ne_zero _ (hpos x)
  have hat : margK ∅ {va} (⇑P) x ≠ ⊤ := sumOut_pmf_ne_top _ P x
  have hc0 : margK ∅ {va, vb, vc} (⇑P) x ≠ 0 := sumOut_ne_zero _ (hpos x)
  have hct : margK ∅ {va, vb, vc} (⇑P) x ≠ ⊤ := sumOut_pmf_ne_top _ P x
  unfold kAC
  simp only [f1, ← div_eq_mul_inv]
  exact div_algebra ha0 hat hc0 hct

theorem kAC_ne_zero (hpos : ∀ x, P x ≠ 0) (x) : kAC P x ≠ 0 := by
  unfold kAC
  refine (ENNReal.div_pos_iff.mpr ⟨mul_ne_zero (hpos x) (sumOut_ne_zero _ (hpos x)),
    ENNReal.mul_ne_top (sumOut_pmf_ne_top _ P x) (sumOut_pmf_ne_top _ P x)⟩).ne'

theorem kAC_ne_top (hpos : ∀ x, P x ≠ 0) (x) : kAC P x ≠ ⊤ := by
  unfold kAC
  exact (ENNReal.div_lt_top (ENNReal.mul_ne_top (PMF.apply_ne_top P x)
    (sumOut_pmf_ne_top _ P x)) (mul_ne_zero (sumOut_ne_zero _ (hpos x))
      (sumOut_ne_zero _ (hpos x)))).ne

/-- **Fixing along `⟨a, c, b⟩` computes the Verma functional**, for every positive law:
`Σ_b P(a,b,c,d) P(a,b) / (P(a) P(a,b,c))`. -/
theorem fix_acb (hpos : ∀ x, P x ≠ 0) (x : Assignment (α := β) (Finset.univ : Finset Ob)) :
    vA.fixSeqK ∅ [va, vc, vb] (⇑P) x = sumOut {vb} (kAC P) x := by
  simp only [fixSeqK_cons, fixSeqK_nil]
  have h2 : vA.fixK (insert va ∅) vc (vA.fixK ∅ va (⇑P)) = kAC P := funext (fix_ac hpos)
  rw [h2]
  unfold fixK
  rw [mb_b, margK_of_compl_subset (S := insert vb {va, vc, vd}) (by decide), margK_eq]
  have e : (insert vc (insert va ∅) : Finset Ob)ᶜ \ {va, vc, vd} = {vb} := by decide
  rw [e, mul_comm, mul_div_assoc, ENNReal.div_self (kAC_ne_zero hpos x) (kAC_ne_top hpos x),
    mul_one]

end fix

/-! ## The order of fixing matters, off the model

A law that is not Markov for `vA`: `a`, `b`, `d` are fair coins and `c = a xor b` with
probability `3/4`, so `P = w / 32` with the weight `w = 3` if `c = a xor b` and `w = 1`
otherwise. It violates `a ⊥ c | b`. Both `⟨a, c⟩` and `⟨c, a⟩` are valid, but at the point
where all four values are `false` the first kernel is `1/4` and the second `3/8`. Every
marginal needed is a sum of weights, which `decide` computes. -/

section order

/-- The four observed vertices take values in `Bool`. -/
abbrev BAss (T : Finset Ob) : Type := Assignment (α := fun _ : Ob => Bool) T

instance (T : Finset Ob) : Fintype (BAss T) := inferInstanceAs (Fintype (∀ _ : {v // v ∈ T}, Bool))

/-- The weight: `3` if `c = a xor b`, else `1`. -/
def xorW (x : BAss Finset.univ) : ℕ :=
  if x ⟨vc, Finset.mem_univ _⟩ = xor (x ⟨va, Finset.mem_univ _⟩) (x ⟨vb, Finset.mem_univ _⟩)
  then 3 else 1

theorem xorW_sum : ∑ x : BAss Finset.univ, xorW x = 32 := by decide

/-- **The law** `w / 32`. -/
noncomputable def xorLaw : PMF (BAss Finset.univ) :=
  PMF.ofFintype (fun x => (xorW x : ℝ≥0∞) / 32) (by
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, ← Nat.cast_sum, xorW_sum, Nat.cast_ofNat]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num))

theorem xorLaw_apply (x : BAss Finset.univ) : xorLaw x = (xorW x : ℝ≥0∞) / 32 := rfl

theorem xorLaw_pos (x : BAss Finset.univ) : xorLaw x ≠ 0 := by
  rw [xorLaw_apply, Ne, ENNReal.div_eq_zero_iff, not_or]
  refine ⟨?_, by norm_num⟩
  unfold xorW
  split_ifs <;> norm_num

/-- A sum of the law is a sum of weights. -/
theorem sumOut_xorLaw {T : Finset Ob} (x : BAss Finset.univ) {n : ℕ}
    (h : ∑ y : BAss T, xorW (setOn x y) = n) : sumOut T (⇑xorLaw) x = (n : ℝ≥0∞) / 32 := by
  unfold sumOut
  rw [tsum_fintype]
  simp_rw [xorLaw_apply, div_eq_mul_inv]
  rw [← Finset.sum_mul, ← Nat.cast_sum, h]

/-- The point where every value is `false`. -/
def x0 : BAss Finset.univ := fun _ => false

theorem mb_c0 : vA.mb ∅ vc = {vb} := by decide
theorem mb_a_c : vA.mb (insert vc ∅) va = ∅ := by decide

theorem valid_ac_ca : vA.ValidSeq ∅ [va, vc] ∧ vA.ValidSeq ∅ [vc, va] := by decide

theorem fix_ac_x0 : vA.fixSeqK ∅ [va, vc] (⇑xorLaw) x0 =
    (3 : ℝ≥0∞) / 32 * ((8 : ℕ) / 32) / ((16 : ℕ) / 32 * ((6 : ℕ) / 32)) := by
  simp only [fixSeqK_cons, fixSeqK_nil]
  rw [fix_ac xorLaw_pos, kAC, xorLaw_apply,
    margK_eq, sumOut_xorLaw x0 (n := 8) (by decide),
    margK_eq, sumOut_xorLaw x0 (n := 16) (by decide),
    margK_eq, sumOut_xorLaw x0 (n := 6) (by decide)]
  rfl

theorem fix_c_xor : vA.fixK ∅ vc (⇑xorLaw) =
    fun z => xorLaw z * ((16 : ℕ) / 32) / ((8 : ℕ) / 32) := by
  funext z
  unfold fixK
  rw [mb_c0, margK_eq, sumOut_xorLaw z (n := 16) (by revert z; decide),
    margK_eq, sumOut_xorLaw z (n := 8) (by revert z; decide)]

theorem fix_ca_x0 : vA.fixSeqK ∅ [vc, va] (⇑xorLaw) x0 =
    (3 : ℝ≥0∞) / 32 * ((16 : ℕ) / 32) / ((8 : ℕ) / 32) *
      ((16 : ℕ) / 32 * ((16 : ℕ) / 32) / ((8 : ℕ) / 32)) /
        ((8 : ℕ) / 32 * ((16 : ℕ) / 32) / ((8 : ℕ) / 32)) := by
  simp only [fixSeqK_cons, fixSeqK_nil]
  rw [fix_c_xor]
  unfold fixK
  rw [mb_a_c]
  have h1 := sumOut_div_const (T := (insert vc ∅ : Finset Ob)ᶜ \ ∅)
    (fun z => xorLaw z * ((16 : ℕ) / 32 : ℝ≥0∞)) (fun _ => ((8 : ℕ) / 32 : ℝ≥0∞))
    (fun _ _ => rfl) x0
  have h2 := sumOut_mul_const (T := (insert vc ∅ : Finset Ob)ᶜ \ ∅) (⇑xorLaw)
    (fun _ => ((16 : ℕ) / 32 : ℝ≥0∞)) (fun _ _ => rfl) x0
  have h3 := sumOut_div_const (T := (insert vc ∅ : Finset Ob)ᶜ \ insert va ∅)
    (fun z => xorLaw z * ((16 : ℕ) / 32 : ℝ≥0∞)) (fun _ => ((8 : ℕ) / 32 : ℝ≥0∞))
    (fun _ _ => rfl) x0
  have h4 := sumOut_mul_const (T := (insert vc ∅ : Finset Ob)ᶜ \ insert va ∅) (⇑xorLaw)
    (fun _ => ((16 : ℕ) / 32 : ℝ≥0∞)) (fun _ _ => rfl) x0
  beta_reduce at h1 h2 h3 h4 ⊢
  rw [margK_eq, margK_eq, h1, h2, h3, h4, xorLaw_apply,
    sumOut_xorLaw x0 (n := 16) (by decide), sumOut_xorLaw x0 (n := 8) (by decide)]
  rfl

/-- **The order of fixing matters**, off the model: for this positive law, the valid
sequences `⟨a, c⟩` and `⟨c, a⟩` give different kernels (`1/4` and `3/8` where every value
is `false`). -/
theorem fix_order_matters :
    vA.ValidSeq ∅ [va, vc] ∧ vA.ValidSeq ∅ [vc, va] ∧ (∀ x, xorLaw x ≠ 0) ∧
      vA.fixSeqK ∅ [va, vc] (⇑xorLaw) ≠ vA.fixSeqK ∅ [vc, va] (⇑xorLaw) := by
  refine ⟨valid_ac_ca.1, valid_ac_ca.2, xorLaw_pos, fun h => ?_⟩
  have h0 := congrArg ENNReal.toReal (congrFun h x0)
  rw [fix_ac_x0, fix_ca_x0] at h0
  simp only [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofNat] at h0
  norm_num at h0

end order

end Nested.Verma
