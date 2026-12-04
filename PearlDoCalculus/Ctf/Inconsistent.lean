/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.Ctf.SeedModel
public import PearlDoCalculus.Ctf.Query

/-!
# Two models from an inconsistent chain (phase 4, unit M7b)

The countermodels of completeness (`docs/design-phase4.md`, "Completeness by success
bits"), built from an abstract **chain**: elements `(W i, τ i)`, `i = 0, …, m`, each a
vertex and the names its observed parents carry. Consecutive elements share a source of
randomness `z j`: a latent parent of both, or the vertex itself when it is the same
(`Chain.z_src`). The two ends cannot both be read in one world (`Chain.ends`): they have a
common observed parent with two different names (D1), or the last is a parent of the first
under a name it never gives (D2).

Values are a name or junk (`none`), with bits for the latents (`Val`). A vertex answers by a
table `T` of names, except at a chain element, where it answers junk unless its *success
bit* is `1`. The success bits are `s₀ = y₀` and `sᵢ = (yᵢ₋₁ == yᵢ)`, with edge bits
`yⱼ` read from the sources (coordinate `j` of the source's seed) and `yₘ = c`. All of
them are `1` only when `c = true` (`c_eq_true_of_sg`). Each observed vertex, with
probability `δ`, answers instead a uniform value (noise).

* **P\* agreement** (`agree`): the models with `c = true` and `c = false` agree on every
  interventional law, for every `δ`. One world reads at most one end: if it does not read
  the first, flipping every edge bit (`flipE`) maps one model's seeds onto the other's; if
  it does, the identity does.
* **Positivity** (`marginal_ne_zero`) for `δ > 0`.
* **Noise bounds** (`pr_ge`, `pr_le`): the models with noise are close to the models
  without (`δ = 0`).
* **The success bits** read by a chain element are the global ones (`sbit_eq_sg`).

**Main results.** `Chain`, `Chain.model`, `Chain.agree`, `Chain.marginal_ne_zero`,
`Chain.pr_ge`, `Chain.pr_le`, `Chain.sbit_eq_sg`, `Chain.c_eq_true_of_sg`,
`Chain.sg_ones`.
-/

@[expose] public section

open PearlDoCalculus DAG DAG.CausalModel DoCalculus
open scoped ENNReal

namespace PearlDoCalculus.Ctf

variable {V : Type} [DecidableEq V] [Fintype V] {G : DAG V} {U : Finset V} {N : Type}

/-- Values: a name or junk (`none`), and bits (the value of a latent). -/
abbrev Val (N : Type) (m : ℕ) : Type := Option N × (Fin m → Bool)

/-- **A chain** of elements `(W i, τ i)`, `i ≤ m`, linked by sources of randomness, whose
ends cannot both be read in one world. `T` is the table of names. -/
structure Chain (G : DAG V) (U : Finset V) (N : Type) where
  /-- The number of links. -/
  m : ℕ
  /-- The vertices. -/
  W : ℕ → V
  /-- The names of the observed parents (`none` elsewhere). -/
  τ : ℕ → V → Option N
  /-- The sources of randomness of the links. -/
  z : ℕ → V
  /-- The table of names: the answer of a vertex to the names of its observed parents. -/
  T : V → (V → Option N) → Option N
  W_obs : ∀ i ≤ m, W i ∉ U
  z_src : ∀ j < m, (z j ∈ U ∧ z j ∈ G.parents (W j) ∧ z j ∈ G.parents (W (j + 1))) ∨
    (z j = W j ∧ z j = W (j + 1))
  dist : ∀ i ≤ m, ∀ j ≤ m, W i = W j → τ i = τ j → i = j
  ends : (∃ P ∈ G.parents (W 0), P ∈ G.parents (W m) ∧ P ∉ U ∧ τ 0 P ≠ τ m P) ∨
    (W m ∈ G.parents (W 0) ∧ τ 0 (W m) ≠ none ∧ τ 0 (W m) ≠ T (W m) (τ m))

namespace Chain

variable (ch : Chain G U N)

/-- The values of every vertex. -/
abbrev Vals : V → Type := fun _ => Val N ch.m

/-- A seed: bits, a noise flag, and a noise value. -/
abbrev Seed : Type := (Fin ch.m → Bool) × Bool × Val N ch.m

/-! ## The response functions -/

section Resp

variable [DecidableEq N]

/-- The names of the observed parents, read from the arguments. -/
def argN (W : V) (pa : PaVal G ch.Vals W) : V → Option N :=
  fun P => if h : P ∈ G.parents W ∧ P ∉ U then (pa ⟨P, h.1⟩).1 else none

/-- The edge bit `yⱼ`, as `W` reads it: from its own seed `ω` or a parent's value; `yₘ = c`. -/
def ybit (c : Bool) (W : V) (ω : Fin ch.m → Bool) (pa : PaVal G ch.Vals W) (j : ℕ) : Bool :=
  if hj : j < ch.m then
    (if ch.z j = W then ω ⟨j, hj⟩
     else if h : ch.z j ∈ G.parents W then (pa ⟨ch.z j, h⟩).2 ⟨j, hj⟩ else false)
  else c

/-- The success bit `sᵢ`, as `W` reads it. -/
def sbit (c : Bool) (W : V) (ω : Fin ch.m → Bool) (pa : PaVal G ch.Vals W) (i : ℕ) : Bool :=
  if i = 0 then ch.ybit c W ω pa 0 else (ch.ybit c W ω pa (i - 1) == ch.ybit c W ω pa i)

open Classical in
/-- **The answer without noise**: junk at a chain element whose success bit is `0`, the
table's name otherwise. -/
noncomputable def base (c : Bool) (W : V) (ω : Fin ch.m → Bool) (pa : PaVal G ch.Vals W) : Option N :=
  if ∃ i ∈ Finset.range (ch.m + 1), ch.W i = W ∧ ch.argN W pa = ch.τ i ∧
      ch.sbit c W ω pa i = false then none
  else ch.T W (ch.argN W pa)

/-- **The response function from a seed**: a latent gives its bits; an observed vertex gives
its noise value if the flag is set, and its answer otherwise. -/
noncomputable def resp (c : Bool) (v : V) (s : ch.Seed) : Resp G ch.Vals v := fun pa =>
  if v ∈ U then (none, s.1) else if s.2.1 then s.2.2 else (ch.base c v s.1 pa, fun _ => false)

theorem base_cases (c : Bool) (W : V) (ω : Fin ch.m → Bool) (pa : PaVal G ch.Vals W) :
    ch.base c W ω pa = none ∨ ch.base c W ω pa = ch.T W (ch.argN W pa) := by
  unfold base
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

omit [DecidableEq N] in
theorem ybit_of_lt {c c' : Bool} {W : V} {ω : Fin ch.m → Bool} {pa : PaVal G ch.Vals W}
    {j : ℕ} (hj : j < ch.m) : ch.ybit c W ω pa j = ch.ybit c' W ω pa j := by
  simp only [ybit, dif_pos hj]

omit [DecidableEq N] in
theorem sbit_of_lt {c c' : Bool} {W : V} {ω : Fin ch.m → Bool} {pa : PaVal G ch.Vals W}
    {i : ℕ} (hi : i < ch.m) : ch.sbit c W ω pa i = ch.sbit c' W ω pa i := by
  have h1 : ∀ j < ch.m, ch.ybit c W ω pa j = ch.ybit c' W ω pa j := fun j hj =>
    ch.ybit_of_lt hj
  unfold sbit
  split_ifs
  · exact h1 0 (by omega)
  · rw [h1 (i - 1) (by omega), h1 i hi]

end Resp

/-! ## The laws of the seeds, and the models -/

variable [Fintype N] [DecidableEq N]

/-- A noise flag with probability `min δ 1`. -/
noncomputable def bern (δ : ℝ≥0∞) (f : Bool) : ℝ≥0∞ := if f then min δ 1 else 1 - δ

theorem bern_sum (δ : ℝ≥0∞) : bern δ true + bern δ false = 1 := by
  simp only [bern, if_true, Bool.false_eq_true, if_false]
  rcases le_total δ 1 with h | h
  · rw [min_eq_left h, add_tsub_cancel_of_le h]
  · rw [min_eq_right h, tsub_eq_zero_of_le h, add_zero]

/-- The weight of a seed. -/
noncomputable def muW (δ : ℝ≥0∞) (s : ch.Seed) : ℝ≥0∞ :=
  (Fintype.card (Fin ch.m → Bool) : ℝ≥0∞)⁻¹ * bern δ s.2.1 *
    (Fintype.card (Val N ch.m) : ℝ≥0∞)⁻¹

theorem card_inv_sum (β : Type) [Fintype β] [Nonempty β] :
    ∑ _b : β, (Fintype.card β : ℝ≥0∞)⁻¹ = 1 := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (by simp) (by simp)

/-- **The law of a seed**: uniform bits, a flag with probability `δ`, a uniform value. -/
noncomputable def mu (δ : ℝ≥0∞) : PMF ch.Seed :=
  PMF.ofFintype (ch.muW δ) (by
    rw [Fintype.sum_prod_type]
    have hin : ∀ ω : Fin ch.m → Bool, ∑ fa : Bool × Val N ch.m, ch.muW δ (ω, fa) =
        (Fintype.card (Fin ch.m → Bool) : ℝ≥0∞)⁻¹ := by
      intro ω
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      simp only [muW, ← Finset.mul_sum, card_inv_sum, mul_one]
      rw [← mul_add, bern_sum, mul_one]
    rw [Finset.sum_congr rfl fun ω _ => hin ω, card_inv_sum])

omit [DecidableEq N] in
theorem mu_apply (δ : ℝ≥0∞) (s : ch.Seed) : ch.mu δ s = ch.muW δ s := PMF.ofFintype_apply _ s

/-- **The model** with noise `δ` and last edge bit `c`. -/
noncomputable def model (δ : ℝ≥0∞) (c : Bool) : SCM G ch.Vals :=
  seedSCM (fun _ => ch.mu δ) (fun v => ch.resp c v)

/-! ## Flipping the edge bits -/

/-- Flip coordinate `j` of the seed of the source `z j`, for every `j`. -/
def flipS (s : V → ch.Seed) : V → ch.Seed :=
  fun v => (fun j => xor ((s v).1 j) (decide (ch.z j.1 = v)), (s v).2)

omit [Fintype N] [DecidableEq N] in
theorem flipS_flipS (s : V → ch.Seed) : ch.flipS (ch.flipS s) = s := by
  funext v
  simp only [flipS, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

/-- Flipping the edge bits, as a bijection of the seeds. -/
def flipE : (V → ch.Seed) ≃ (V → ch.Seed) :=
  Function.Involutive.toPerm _ ch.flipS_flipS

omit [DecidableEq N] in
theorem mu_flipS (δ : ℝ≥0∞) (s : V → ch.Seed) (v : V) :
    ch.mu δ (ch.flipS s v) = ch.mu δ (s v) := by
  simp only [mu_apply, muW, flipS]

/-! ## One world -/

/-- The arguments of `W` in a world: the values `y` on observed parents, the seeds' bits on
latent ones. -/
def yArg (s : V → ch.Seed) (y : Assignment (α := ch.Vals) Uᶜ) (W : V) : PaVal G ch.Vals W :=
  fun P => if h : P.1 ∈ U then (none, (s P.1).1) else y ⟨P.1, Finset.mem_compl.mpr h⟩

/-- The names of the observed parents of `W` in `y`. -/
def yN (y : Assignment (α := ch.Vals) Uᶜ) (W : V) : V → Option N :=
  fun P => if h : P ∈ G.parents W ∧ P ∉ U then (y ⟨P, Finset.mem_compl.mpr h.2⟩).1 else none

omit [Fintype N] [DecidableEq N] in
theorem argN_yArg (s : V → ch.Seed) (y : Assignment (α := ch.Vals) Uᶜ) (W : V) :
    ch.argN W (ch.yArg s y W) = ch.yN y W := by
  funext P
  unfold argN yN yArg
  split_ifs with h h'
  · exact absurd h' h.2
  · rfl
  · rfl

omit [Fintype N] [DecidableEq N] in
theorem argY_unitOf (c : Bool) (s : V → ch.Seed) (y : Assignment (α := ch.Vals) Uᶜ) (W : V) :
    argY U (unitOf (fun v => ch.resp c v) s) y W = ch.yArg s y W := by
  funext P
  unfold argY yArg
  split_ifs with h
  · rw [eval_of_none _ rfl]
    simp only [unitOf, resp, if_pos h]
  · rfl

omit [Fintype N] [DecidableEq N] in
/-- Flipping the seeds flips every edge bit a vertex of the chain reads. -/
theorem ybit_flipS (c : Bool) (s : V → ch.Seed) (y : Assignment (α := ch.Vals) Uᶜ) {W : V}
    (hWU : W ∉ U) {j : ℕ} (hj : j < ch.m → ch.W j = W ∨ ch.W (j + 1) = W) :
    ch.ybit (!c) W (ch.flipS s W).1 (ch.yArg (ch.flipS s) y W) j =
      !ch.ybit c W (s W).1 (ch.yArg s y W) j := by
  unfold ybit
  by_cases hjm : j < ch.m
  · simp only [dif_pos hjm]
    rcases ch.z_src j hjm with ⟨hzU, hz1, hz2⟩ | ⟨hz1, hz2⟩
    · have hzW : ch.z j ≠ W := fun h => hWU (h ▸ hzU)
      have hzp : ch.z j ∈ G.parents W := by
        rcases hj hjm with h | h
        · exact h ▸ hz1
        · exact h ▸ hz2
      simp only [if_neg hzW, dif_pos hzp, yArg, dif_pos hzU, flipS, decide_true,
        Bool.xor_true]
    · have hzW : ch.z j = W := by
        rcases hj hjm with h | h
        · exact hz1.trans h
        · exact hz2.trans h
      simp only [flipS, hzW, decide_true, Bool.xor_true, ↓reduceIte]
  · simp only [dif_neg hjm]

omit [Fintype N] [DecidableEq N] in
theorem sbit_flipS (c : Bool) (s : V → ch.Seed) (y : Assignment (α := ch.Vals) Uᶜ) {i : ℕ}
    (hi0 : i ≠ 0) (hi : i ≤ ch.m) :
    ch.sbit (!c) (ch.W i) (ch.flipS s (ch.W i)).1 (ch.yArg (ch.flipS s) y (ch.W i)) i =
      ch.sbit c (ch.W i) (s (ch.W i)).1 (ch.yArg s y (ch.W i)) i := by
  have hWU := ch.W_obs i hi
  unfold sbit
  rw [if_neg hi0, if_neg hi0,
    ch.ybit_flipS c s y hWU (j := i - 1) (fun _ => Or.inr (by rw [Nat.sub_add_cancel
      (Nat.pos_of_ne_zero hi0)])),
    ch.ybit_flipS c s y hWU (j := i) (fun _ => Or.inl rfl)]
  cases ch.ybit c (ch.W i) (s (ch.W i)).1 (ch.yArg s y (ch.W i)) (i - 1) <;>
    cases ch.ybit c (ch.W i) (s (ch.W i)).1 (ch.yArg s y (ch.W i)) i <;> rfl

omit [Fintype N] in
/-- If the world does not read the first element at `W`, flipping does not change the answer. -/
theorem base_flipS (c : Bool) (s : V → ch.Seed) (y : Assignment (α := ch.Vals) Uᶜ) {W : V}
    (h0 : ¬ (ch.W 0 = W ∧ ch.yN y W = ch.τ 0)) :
    ch.base (!c) W (ch.flipS s W).1 (ch.yArg (ch.flipS s) y W) =
      ch.base c W (s W).1 (ch.yArg s y W) := by
  unfold base
  rw [argN_yArg, argN_yArg]
  have key : ∀ i ∈ Finset.range (ch.m + 1),
      (ch.W i = W ∧ ch.yN y W = ch.τ i ∧
        ch.sbit (!c) W (ch.flipS s W).1 (ch.yArg (ch.flipS s) y W) i = false) ↔
      (ch.W i = W ∧ ch.yN y W = ch.τ i ∧ ch.sbit c W (s W).1 (ch.yArg s y W) i = false) := by
    intro i hi
    have hi' : i ≤ ch.m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases hi0 : i = 0
    · subst hi0
      exact iff_of_false (fun h => h0 ⟨h.1, h.2.1⟩) (fun h => h0 ⟨h.1, h.2.1⟩)
    · constructor
      · rintro ⟨rfl, h1, h2⟩
        exact ⟨rfl, h1, (ch.sbit_flipS c s y hi0 hi') ▸ h2⟩
      · rintro ⟨rfl, h1, h2⟩
        exact ⟨rfl, h1, (ch.sbit_flipS c s y hi0 hi').symm ▸ h2⟩
  split_ifs with h1 h2 h2
  · rfl
  · obtain ⟨i, hi, h⟩ := h1
    exact absurd ⟨i, hi, (key i hi).mp h⟩ h2
  · obtain ⟨i, hi, h⟩ := h2
    exact absurd ⟨i, hi, (key i hi).mpr h⟩ h1
  · rfl

omit [Fintype N] in
/-- If the world reads neither the last element at `W`, the last edge bit does not change
the answer. -/
theorem base_of_not_last (c : Bool) (ω : Fin ch.m → Bool) (s : V → ch.Seed)
    (y : Assignment (α := ch.Vals) Uᶜ) {W : V} (hm : ¬ (ch.W ch.m = W ∧ ch.yN y W = ch.τ ch.m)) :
    ch.base (!c) W ω (ch.yArg s y W) = ch.base c W ω (ch.yArg s y W) := by
  unfold base
  rw [argN_yArg]
  have key : ∀ i ∈ Finset.range (ch.m + 1),
      (ch.W i = W ∧ ch.yN y W = ch.τ i ∧ ch.sbit (!c) W ω (ch.yArg s y W) i = false) ↔
      (ch.W i = W ∧ ch.yN y W = ch.τ i ∧ ch.sbit c W ω (ch.yArg s y W) i = false) := by
    intro i hi
    have hi' : i ≤ ch.m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rcases Nat.lt_or_eq_of_le hi' with hlt | rfl
    · rw [ch.sbit_of_lt (c' := c) hlt]
    · exact iff_of_false (fun h => hm ⟨h.1, h.2.1⟩) (fun h => hm ⟨h.1, h.2.1⟩)
  split_ifs with h1 h2 h2
  · rfl
  · obtain ⟨i, hi, h⟩ := h1
    exact absurd ⟨i, hi, (key i hi).mp h⟩ h2
  · obtain ⟨i, hi, h⟩ := h2
    exact absurd ⟨i, hi, (key i hi).mpr h⟩ h1
  · rfl

/-- The world's condition at `W`: `W` answers its value in `y`. -/
def cond (c : Bool) (s : V → ch.Seed) (y : Assignment (α := ch.Vals) Uᶜ) (W : V) (hW : W ∉ U) :
    Prop :=
  ch.resp c W (s W) (ch.yArg s y W) = y ⟨W, Finset.mem_compl.mpr hW⟩

omit [Fintype N] in
theorem cond_flipS (c : Bool) (s : V → ch.Seed) (y : Assignment (α := ch.Vals) Uᶜ) {W : V}
    (hW : W ∉ U) (h0 : ¬ (ch.W 0 = W ∧ ch.yN y W = ch.τ 0)) :
    ch.cond (!c) (ch.flipS s) y W hW ↔ ch.cond c s y W hW := by
  unfold cond resp
  rw [if_neg hW, if_neg hW, ch.base_flipS c s y h0]
  rfl

omit [Fintype N] in
/-- If the world reads the first element, the last edge bit does not change whether `W`
answers its value. -/
theorem cond_of_first (c : Bool) (s : V → ch.Seed) (y : Assignment (α := ch.Vals) Uᶜ) {W : V}
    (hW : W ∉ U) (h0 : ch.yN y (ch.W 0) = ch.τ 0) :
    ch.cond (!c) s y W hW ↔ ch.cond c s y W hW := by
  by_cases hm : ch.W ch.m = W ∧ ch.yN y W = ch.τ ch.m
  · obtain ⟨rfl, hm⟩ := hm
    rcases ch.ends with ⟨P, hP0, hPm, hPU, hne⟩ | ⟨hp, hnone, hT⟩
    · refine absurd ?_ hne
      have e0 := congrFun h0 P
      have em := congrFun hm P
      simp only [yN, dif_pos (And.intro hP0 hPU), dif_pos (And.intro hPm hPU)] at e0 em
      exact e0.symm.trans em
    · have hmU := ch.W_obs ch.m le_rfl
      have e0 := congrFun h0 (ch.W ch.m)
      simp only [yN, dif_pos (And.intro hp hmU)] at e0
      have hfalse : ∀ c', ¬ ch.cond c' s y (ch.W ch.m) hW ∨ (s (ch.W ch.m)).2.1 = true := by
        intro c'
        by_cases hf : (s (ch.W ch.m)).2.1 = true
        · exact Or.inr hf
        · refine Or.inl fun h => ?_
          unfold cond resp at h
          rw [if_neg hW, if_neg hf] at h
          have h1 := congrArg Prod.fst h
          simp only at h1
          rcases ch.base_cases c' (ch.W ch.m) (s (ch.W ch.m)).1 (ch.yArg s y (ch.W ch.m))
            with hb | hb
          · rw [hb] at h1
            exact hnone (e0.symm.trans h1.symm)
          · rw [hb, argN_yArg, hm] at h1
            exact hT (e0.symm.trans h1.symm)
      unfold cond resp
      rw [if_neg hW, if_neg hW]
      by_cases hf : (s (ch.W ch.m)).2.1 = true
      · rw [if_pos hf, if_pos hf]
      · have h1 := (hfalse (!c)).resolve_right hf
        have h2 := (hfalse c).resolve_right hf
        unfold cond resp at h1 h2
        rw [if_neg hW, if_neg hf] at h1 h2
        rw [if_neg hf, if_neg hf]
        exact iff_of_false h1 h2
  · unfold cond resp
    rw [if_neg hW, if_neg hW, ch.base_of_not_last c _ s y hm]

/-! ## Agreement on P\* -/

variable (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u)
include hroot

omit [Fintype N] [DecidableEq N] in
theorem holds_iff (c : Bool) {X : Finset V} (hX : X ⊆ Uᶜ) (x : Assignment (α := ch.Vals) X)
    (y : Assignment (α := ch.Vals) Uᶜ) (s : V → ch.Seed) :
    Holds (unitOf (fun v => ch.resp c v) s) (world x y) ↔ ∀ W (hW : W ∉ U),
      (∀ hWX : W ∈ X, x ⟨W, hWX⟩ = y ⟨W, Finset.mem_compl.mpr hW⟩) ∧
      (W ∉ X → ch.cond c s y W hW) := by
  rw [holds_world_iff_resp hroot hX]
  simp only [argY_unitOf]
  rfl

open Classical in
/-- **The two models agree on P\***, for every noise `δ`. -/
theorem agree (δ : ℝ≥0∞) : AgreeStar U (ch.model δ true) (ch.model δ false) := by
  intro X hX x
  ext y
  rw [marginal_eq_prob_world, marginal_eq_prob_world, prob_eq_pr, prob_eq_pr, model, model,
    pr_seedSCM, pr_seedSCM]
  by_cases h0 : ch.W 0 ∉ X ∧ ch.yN y (ch.W 0) = ch.τ 0
  · refine Finset.sum_congr rfl fun s _ => ?_
    have hiff : Holds (unitOf (fun v => ch.resp true v) s) (world x y) ↔
        Holds (unitOf (fun v => ch.resp false v) s) (world x y) := by
      rw [ch.holds_iff hroot true hX, ch.holds_iff hroot false hX]
      refine forall_congr' fun W => forall_congr' fun hW => and_congr Iff.rfl
        (imp_congr Iff.rfl ?_)
      exact ch.cond_of_first false s y hW h0.2
    by_cases h : Holds (unitOf (fun v => ch.resp false v) s) (world x y)
    · rw [if_pos (hiff.mpr h), if_pos h]
    · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]
  · rw [← ch.flipE.sum_comp]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hiff : Holds (unitOf (fun v => ch.resp true v) (ch.flipE s)) (world x y) ↔
        Holds (unitOf (fun v => ch.resp false v) s) (world x y) := by
      rw [ch.holds_iff hroot true hX, ch.holds_iff hroot false hX]
      refine forall_congr' fun W => forall_congr' fun hW => and_congr Iff.rfl
        (forall_congr' fun hWX => ?_)
      refine ch.cond_flipS false s y hW fun ⟨h1, h2⟩ => h0 ⟨h1 ▸ hWX, h1 ▸ h2⟩
    have hmu : ∏ v, ch.mu δ (ch.flipE s v) = ∏ v, ch.mu δ (s v) :=
      Finset.prod_congr rfl fun v _ => ch.mu_flipS δ s v
    by_cases h : Holds (unitOf (fun v => ch.resp false v) s) (world x y)
    · rw [if_pos (hiff.mpr h), if_pos h, hmu]
    · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]

/-! ## Positivity -/

/-- **The observed law is positive** when `δ > 0`. -/
theorem marginal_ne_zero {δ : ℝ≥0∞} (hδ : δ ≠ 0) (c : Bool) (a : Assignment (α := ch.Vals) Uᶜ) :
    (ch.model δ c).toCM.marginal Uᶜ a ≠ 0 := by
  classical
  let x₀ : Assignment (α := ch.Vals) (∅ : Finset V) := fun v => absurd v.2 (Finset.notMem_empty _)
  rw [marginal_eq_doModel_empty _ _ x₀, marginal_eq_prob_world, prob_eq_pr]
  let s : V → ch.Seed := fun v =>
    (fun _ => false, true, if h : v ∈ U then (none, fun _ => false)
      else a ⟨v, Finset.mem_compl.mpr h⟩)
  have hH : Holds (unitOf (fun v => ch.resp c v) s) (world x₀ a) := by
    rw [ch.holds_iff hroot c (Finset.empty_subset _)]
    intro W hW
    refine ⟨fun h => absurd h (Finset.notMem_empty _), fun _ => ?_⟩
    simp only [cond, resp, if_neg hW, s, if_true, dif_neg hW]
  refine ne_of_gt (lt_of_lt_of_le ?_ (le_pr_seedSCM _ _ s hH))
  refine pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun v _ => ?_)
  rw [mu_apply, muW]
  simp only [s, bern, if_true]
  refine mul_ne_zero (mul_ne_zero (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)) ?_)
    (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
  exact (lt_min (pos_iff_ne_zero.mpr hδ) one_pos).ne'

end Chain

/-! ## Noise bounds -/

namespace Chain

variable (ch : Chain G U N) [Fintype N] [DecidableEq N]

omit [DecidableEq N] in
theorem mu_ge (δ : ℝ≥0∞) (s : ch.Seed) : (1 - δ) * ch.mu 0 s ≤ ch.mu δ s := by
  obtain ⟨ω, f, a⟩ := s
  rw [mu_apply, mu_apply, muW, muW]
  cases f
  · simp only [bern, Bool.false_eq_true, if_false, tsub_zero, mul_one]
    exact le_of_eq (by ring)
  · simp only [bern, if_true, min_eq_left (zero_le_one' ℝ≥0∞), mul_zero, zero_mul]
    exact bot_le

theorem resp_ge (δ : ℝ≥0∞) (c : Bool) (v : V) (f : Resp G ch.Vals v) :
    (1 - δ) * (ch.model 0 c).resp v f ≤ (ch.model δ c).resp v f := by
  simp only [model, seedSCM, PMF.map_apply]
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun s => ?_
  split_ifs
  · exact ch.mu_ge δ s
  · simp

/-- **The model with noise is at least `(1 - δ)ⁿ` times the model without.** -/
theorem pr_ge (δ : ℝ≥0∞) (c : Bool) (E : Profile G ch.Vals → Prop) :
    (1 - δ) ^ Fintype.card V * pr (ch.model 0 c) E ≤ pr (ch.model δ c) E :=
  pr_ge_of_resp_ge (ch.resp_ge δ c) E

/-- **The model with noise is at most `(1 - δ)ⁿ` times the model without, plus
`1 - (1 - δ)ⁿ`.** -/
theorem pr_le (δ : ℝ≥0∞) (c : Bool) (E : Profile G ch.Vals → Prop) :
    pr (ch.model δ c) E ≤
      (1 - δ) ^ Fintype.card V * pr (ch.model 0 c) E + (1 - (1 - δ) ^ Fintype.card V) :=
  pr_le_of_resp_ge (ch.resp_ge δ c) E

end Chain

/-! ## The global success bits -/

namespace Chain

variable (ch : Chain G U N) [DecidableEq N]

/-- The edge bit `yⱼ` of a family of seeds: coordinate `j` of the seed of `z j`; `yₘ = c`. -/
def yg (c : Bool) (s : V → ch.Seed) (j : ℕ) : Bool :=
  if hj : j < ch.m then (s (ch.z j)).1 ⟨j, hj⟩ else c

/-- The success bit `sᵢ` of a family of seeds. -/
def sg (c : Bool) (s : V → ch.Seed) (i : ℕ) : Bool :=
  if i = 0 then ch.yg c s 0 else (ch.yg c s (i - 1) == ch.yg c s i)

omit [DecidableEq N] in
theorem ybit_eq_yg (c : Bool) (s : V → ch.Seed) {W : V} (hWU : W ∉ U)
    {pa : PaVal G ch.Vals W} (hpa : ∀ P (h : P ∈ G.parents W), P ∈ U → (pa ⟨P, h⟩).2 = (s P).1)
    {j : ℕ} (hj : j < ch.m → ch.W j = W ∨ ch.W (j + 1) = W) :
    ch.ybit c W (s W).1 pa j = ch.yg c s j := by
  unfold ybit yg
  by_cases hjm : j < ch.m
  · simp only [dif_pos hjm]
    rcases ch.z_src j hjm with ⟨hzU, hz1, hz2⟩ | ⟨hz1, hz2⟩
    · have hzW : ch.z j ≠ W := fun h => hWU (h ▸ hzU)
      have hzp : ch.z j ∈ G.parents W := by
        rcases hj hjm with h | h
        · exact h ▸ hz1
        · exact h ▸ hz2
      rw [if_neg hzW, dif_pos hzp, hpa _ hzp hzU]
    · have hzW : ch.z j = W := by
        rcases hj hjm with h | h
        · exact hz1.trans h
        · exact hz2.trans h
      rw [if_pos hzW, hzW]
  · simp only [dif_neg hjm]

omit [DecidableEq N] in
/-- **A chain element reads the global success bit**, when its latent parents carry their
seeds' bits. -/
theorem sbit_eq_sg (c : Bool) (s : V → ch.Seed) {i : ℕ} (hi : i ≤ ch.m)
    {pa : PaVal G ch.Vals (ch.W i)}
    (hpa : ∀ P (h : P ∈ G.parents (ch.W i)), P ∈ U → (pa ⟨P, h⟩).2 = (s P).1) :
    ch.sbit c (ch.W i) (s (ch.W i)).1 pa i = ch.sg c s i := by
  have hWU := ch.W_obs i hi
  unfold sbit sg
  by_cases hi0 : i = 0
  · subst hi0
    rw [if_pos rfl, if_pos rfl, ch.ybit_eq_yg c s hWU hpa (fun _ => Or.inl rfl)]
  · rw [if_neg hi0, if_neg hi0,
      ch.ybit_eq_yg c s hWU hpa (j := i - 1) (fun _ => Or.inr (by rw [Nat.sub_add_cancel
        (Nat.pos_of_ne_zero hi0)])),
      ch.ybit_eq_yg c s hWU hpa (j := i) (fun _ => Or.inl rfl)]

omit [DecidableEq N] in
/-- **All success bits are `1` only when `c = true`.** -/
theorem c_eq_true_of_sg (c : Bool) (s : V → ch.Seed) (h : ∀ i ≤ ch.m, ch.sg c s i = true) :
    c = true := by
  have hy : ∀ i ≤ ch.m, ch.yg c s i = true := by
    intro i
    induction i with
    | zero =>
      intro _
      have := h 0 (Nat.zero_le _)
      simpa [sg] using this
    | succ n ih =>
      intro hn
      have h1 := ih (by omega)
      have h2 := h (n + 1) hn
      simp only [sg, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel, h1] at h2
      simpa using h2
  have := hy ch.m le_rfl
  simpa [yg] using this

omit [DecidableEq N] in
/-- **With seeds of ones and `c = true`, every success bit is `1`.** -/
theorem sg_ones (s : V → ch.Seed) (hs : ∀ v j, (s v).1 j = true) (i : ℕ) :
    ch.sg true s i = true := by
  have hy : ∀ j, ch.yg true s j = true := fun j => by
    unfold yg
    split_ifs
    · exact hs _ _
    · rfl
  unfold sg
  split_ifs
  · exact hy 0
  · rw [hy, hy]
    rfl

end Chain

end PearlDoCalculus.Ctf
