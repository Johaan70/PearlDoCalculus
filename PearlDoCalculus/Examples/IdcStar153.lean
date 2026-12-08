/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.Ctf.IdcAmended

/-!
# A residual query that is not identifiable: D11's (15, 3)

`docs/design-phase4b.md`, check D11 (b) and section 5.3. The graph `g153` is `V1 → V2`
with an isolated `V0`, and has no latents. The query is

`P(V2_{v0=0} = 0 | V2_{v0=0, v1=0} = 0, V2_{v0=0, v1=1} = 0)`.

The amended IDC\* reaches line 5 with this query minimized, `P(V2 = 0 | V2_{v1=0} = 0,
V2_{v1=1} = 0)`, and the check fails on both parts: the query is residual (`#eval`, in
`verification/SanityPhase4b.lean`). Conjecture R says that it is not identifiable for some
sets of values; this file proves that it is not, with every value set `Fin 3`
(`not_idc153`).

* **With binary `V1`** the query is `1` in every model: `V2 = V2_{v1=V1}` is one of the
  two conditioned copies (D11 (b), by hand).
* **With `V1` ternary**, two models with the same kernels give it different values. In
  both, `V0 = 0` and `V1 = 2`, and a fair coin picks `V2`'s response function:
  * in model A (`fA`), `V2` is the constant `0` or the constant `1`;
  * in model B (`fB`), `V2` answers as in A when `V1` is `0` or `1`, and the other value
    when `V1` is `2`.

  At each value of `V1`, `V2` is a fair bit `0` or `1` in both, so the kernels agree
  (`toCM_eq`), and with them P\* (`agree153`). δ says that the coin chose the constant `0`
  in A, or the function that is `0` at `V1 ∈ {0, 1}` in B; it has probability `1/2` in
  both. Then `V2 = 0` in A and `V2 = 1` in B, so the conditional is `1` in A and `0` in B.
  Neither model has a positive observed law; `not_idcCond_of_models` adds noise.

D11 (b)'s models keep `V0` and `V2` binary and make `V1` uniform; they give `1` against
`5/6`. These are simpler: they are deterministic except for one coin, so every
probability is a count over the eight values of three coins (`prob_coins`).

**Main results.** `g153`, `γ153`, `δ153`, `MA`, `MB`, `agree153`, `prob_coins`,
`not_idc153`.
-/

@[expose] public section

open PearlDoCalculus DAG DAG.CausalModel PearlDoCalculus.Ctf Classical
open scoped ENNReal

namespace Examples.IdcStar153

/-! ## Probabilities of models driven by coins -/

section Coins

variable {V : Type} [DecidableEq V] [Fintype V] {G : DAG V} {α : V → Type}
  [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)]

/-- A model in which a fair coin at each vertex picks its response function. -/
noncomputable def coins (f : ∀ v, Bool → Resp G α v) : SCM G α :=
  ⟨fun v => (PMF.uniformOfFintype Bool).map (f v)⟩

/-- **The probability of an event in a model driven by coins** is a count over the coins. -/
theorem prob_coins (f : ∀ v, Bool → Resp G α v) (γ : List (Atom α)) :
    prob (coins f) γ =
      ∑ t : V → Bool, if Holds (fun v => f v (t v)) γ then ∏ _v : V, (2⁻¹ : ℝ≥0∞) else 0 := by
  have hw : ∀ r : Profile G α, weight (coins f) r =
      ∑ t : V → Bool, ∏ v, (if r v = f v (t v) then (2⁻¹ : ℝ≥0∞) else 0) := by
    intro r
    have hv : ∀ v, (coins f).resp v (r v) =
        ∑ c : Bool, (if r v = f v c then (2⁻¹ : ℝ≥0∞) else 0) := by
      intro v
      simp only [coins, PMF.map_apply, PMF.uniformOfFintype_apply, Fintype.card_bool,
        tsum_fintype]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases h : r v = f v c
      · rw [if_pos h, if_pos h]
        norm_num
      · rw [if_neg h, if_neg h]
    rw [weight, Finset.prod_congr rfl fun v _ => hv v, Fintype.prod_sum]
  rw [prob, tsum_fintype]
  simp only [hw]
  calc ∑ r : Profile G α, (if Holds r γ then
        ∑ t : V → Bool, ∏ v, (if r v = f v (t v) then (2⁻¹ : ℝ≥0∞) else 0) else 0)
      = ∑ r : Profile G α, ∑ t : V → Bool, (if Holds r γ then
          ∏ v, (if r v = f v (t v) then (2⁻¹ : ℝ≥0∞) else 0) else 0) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        split_ifs <;> simp
    _ = ∑ t : V → Bool, ∑ r : Profile G α, (if Holds r γ then
          ∏ v, (if r v = f v (t v) then (2⁻¹ : ℝ≥0∞) else 0) else 0) := Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.sum_eq_single (fun v => f v (t v))]
        · split_ifs <;> simp
        · intro r _ hr
          obtain ⟨v, hv⟩ := Function.ne_iff.mp hr
          split_ifs
          · exact Finset.prod_eq_zero (Finset.mem_univ v) (if_neg hv)
          · rfl
        · intro h
          exact absurd (Finset.mem_univ _) h

end Coins

/-! ## The graph, the query and the models -/

/-- `V1 → V2`, with an isolated `V0`. -/
def g153 : DAG (Fin 3) where
  edge u v := u = 1 ∧ v = 2
  decEdge := fun u v => inferInstanceAs (Decidable (u = 1 ∧ v = 2))
  rank v := v.val
  rank_strict_mono := by decide

/-- The subscript `v0 = 0`. -/
def sub0 : SInterv (Fin 3) := fun u => if u = 0 then some 0 else none

/-- The subscript `v0 = 0, v1 = c`. -/
def sub01 (c : ℕ) : SInterv (Fin 3) := fun u =>
  if u = 0 then some 0 else if u = 1 then some c else none

/-- `γ = (V2_{v0=0} = 0)`. -/
def γ153 : SQuery (Fin 3) := [⟨2, sub0, 0⟩]

/-- `δ = (V2_{v0=0, v1=0} = 0, V2_{v0=0, v1=1} = 0)`. -/
def δ153 : SQuery (Fin 3) := [⟨2, sub01 0, 0⟩, ⟨2, sub01 1, 0⟩]

/-- Every value set is `Fin 3`. -/
abbrev α3 : Fin 3 → Type := fun _ => Fin 3

theorem labels_lt {v : Fin 3} {n : ℕ} (h : n ∈ (γ153 ++ δ153).labelsAt v) : n < 3 := by
  obtain ⟨a, ha, h⟩ := h
  simp only [γ153, δ153, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at ha
  rcases ha with rfl | rfl | rfl <;> rcases h with ⟨-, h⟩ | h
  all_goals first
    | (subst h; simp)
    | (simp only [sub0, sub01] at h; split_ifs at h <;> simp at h <;> omega)

/-- **The interpretation**: the label `n` is the value `n`. -/
def ι153 : Interp (γ153 ++ δ153) α3 where
  val _ n := ⟨n % 3, Nat.mod_lt _ (by norm_num)⟩
  inj v a ha b hb h := by
    have := congrArg Fin.val h
    simp only [Nat.mod_eq_of_lt (labels_lt ha), Nat.mod_eq_of_lt (labels_lt hb)] at this
    exact this

/-- The value of `V1` among the parents' values (`0` if `V1` is not a parent). -/
def rd {v : Fin 3} (pa : PaVal g153 α3 v) : Fin 3 :=
  if h : (1 : Fin 3) ∈ g153.parents v then pa ⟨1, h⟩ else 0

/-- **Model A**: `V0 = 0`, `V1 = 2`, and `V2` is the constant `0` (coin `true`) or the
constant `1`. -/
def fA (v : Fin 3) (c : Bool) : Resp g153 α3 v := fun _ =>
  if v = 0 then 0 else if v = 1 then 2 else if c then 0 else 1

/-- **Model B**: as A when `V1` is `0` or `1`; the other value when `V1` is `2`. -/
def fB (v : Fin 3) (c : Bool) : Resp g153 α3 v := fun pa =>
  if v = 0 then 0 else if v = 1 then 2 else
    if rd pa = 2 then (if c then 1 else 0) else (if c then 0 else 1)

/-- Model A. -/
noncomputable abbrev MA : SCM g153 α3 := coins fA

/-- Model B. -/
noncomputable abbrev MB : SCM g153 α3 := coins fB

/-! ## The same kernels -/

theorem map_not_uniform : (PMF.uniformOfFintype Bool).map not = PMF.uniformOfFintype Bool := by
  ext b
  simp only [PMF.map_apply, PMF.uniformOfFintype_apply, tsum_fintype, Fintype.sum_bool]
  cases b <;> simp

/-- **The two models have the same kernels.** -/
theorem toCM_eq : MA.toCM = MB.toCM := by
  refine cm_ext (funext fun v => funext fun pa => ?_)
  change ((PMF.uniformOfFintype Bool).map (fA v)).map (fun f => f pa) =
    ((PMF.uniformOfFintype Bool).map (fB v)).map (fun f => f pa)
  rw [PMF.map_comp (fA v) (PMF.uniformOfFintype Bool) (fun f => f pa),
    PMF.map_comp (fB v) (PMF.uniformOfFintype Bool) (fun f => f pa)]
  by_cases h : v = 2 ∧ rd pa = 2
  · obtain ⟨rfl, h2⟩ := h
    have e : ((fun f => f pa) ∘ fB 2) = ((fun f => f pa) ∘ fA 2) ∘ not := by
      funext c
      cases c <;> simp [fA, fB, h2]
    rw [e, ← PMF.map_comp not (PMF.uniformOfFintype Bool) ((fun f => f pa) ∘ fA 2),
      map_not_uniform]
  · have hv : ∀ w : Fin 3, w = 0 ∨ w = 1 ∨ w = 2 := by decide
    have e : ((fun f => f pa) ∘ fB v) = ((fun f => f pa) ∘ fA v) := by
      funext c
      simp only [Function.comp, fA, fB]
      rcases hv v with h0 | h1 | h2
      · simp [h0]
      · simp [h1]
      · have : ¬ rd pa = 2 := fun h' => h ⟨h2, h'⟩
        simp [h2, this]
    rw [e]

/-- **The two models agree on P\***: they have the same kernels. -/
theorem agree153 : AgreeStar (∅ : Finset (Fin 3)) MA MB := by
  intro X _ x
  rw [toCM_eq]

/-! ## The events -/

theorem mem_parents_one_two : (1 : Fin 3) ∈ g153.parents 2 := mem_parents.mpr ⟨rfl, rfl⟩

/-- `V2`, not intervened, reads `V1`. -/
theorem eval_two_A (t : Fin 3 → Bool) (x : Interv α3) (h : x 2 = none) :
    eval (fun v => fA v (t v)) x 2 = if t 2 then 0 else 1 := by
  rw [eval_of_none _ h]
  simp [fA]

theorem eval_one (f : ∀ v, Bool → Resp g153 α3 v) (t : Fin 3 → Bool) (x : Interv α3) :
    eval (fun v => f v (t v)) x 1 = (x 1).getD (f 1 (t 1) fun u => eval (fun v => f v (t v)) x u.1) := by
  cases h : x 1 with
  | none => rw [eval_of_none _ h]; rfl
  | some a => rw [eval_of_some _ h]; rfl

theorem eval_two_B (t : Fin 3 → Bool) (x : Interv α3) (h : x 2 = none) :
    eval (fun v => fB v (t v)) x 2 =
      if eval (fun v => fB v (t v)) x 1 = 2 then (if t 2 then 1 else 0)
      else (if t 2 then 0 else 1) := by
  rw [eval_of_none _ h]
  have : rd (v := 2) (fun u => eval (fun v => fB v (t v)) x u.1) =
      eval (fun v => fB v (t v)) x 1 := by
    simp only [rd, dif_pos mem_parents_one_two]
  simp only [fB, this]
  simp

/-- The worlds of the three events. -/
theorem x_γ : instSub ι153.val sub0 1 = none ∧ instSub ι153.val sub0 2 = none := by
  simp [instSub, sub0]

theorem x_δ (c : ℕ) (hc : c < 3) :
    instSub ι153.val (sub01 c) 1 = some ⟨c, hc⟩ ∧ instSub ι153.val (sub01 c) 2 = none := by
  simp [instSub, sub01, ι153, Nat.mod_eq_of_lt hc]

theorem holds_δ_A (t : Fin 3 → Bool) :
    Holds (fun v => fA v (t v)) (δ153.instF ι153.val) ↔ t 2 = true := by
  simp only [Holds, SQuery.instF, δ153, List.map_cons, List.map_nil, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, SAtom.inst]
  rw [eval_two_A _ _ (x_δ 0 (by norm_num)).2, eval_two_A _ _ (x_δ 1 (by norm_num)).2]
  cases t 2 <;> simp [ι153]

theorem holds_joint_A (t : Fin 3 → Bool) :
    Holds (fun v => fA v (t v)) ((γ153 ++ δ153).instF ι153.val) ↔ t 2 = true := by
  simp only [Holds, SQuery.instF, γ153, δ153, List.cons_append, List.nil_append, List.map_cons,
    List.map_nil, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    SAtom.inst]
  rw [eval_two_A _ _ x_γ.2, eval_two_A _ _ (x_δ 0 (by norm_num)).2,
    eval_two_A _ _ (x_δ 1 (by norm_num)).2]
  cases t 2 <;> simp [ι153]

theorem holds_δ_B (t : Fin 3 → Bool) :
    Holds (fun v => fB v (t v)) (δ153.instF ι153.val) ↔ t 2 = true := by
  simp only [Holds, SQuery.instF, δ153, List.map_cons, List.map_nil, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, SAtom.inst]
  rw [eval_two_B _ _ (x_δ 0 (by norm_num)).2, eval_two_B _ _ (x_δ 1 (by norm_num)).2,
    eval_one, eval_one, (x_δ 0 (by norm_num)).1, (x_δ 1 (by norm_num)).1]
  cases t 2 <;> simp [ι153]

theorem not_holds_joint_B (t : Fin 3 → Bool) :
    ¬ Holds (fun v => fB v (t v)) ((γ153 ++ δ153).instF ι153.val) := by
  simp only [Holds, SQuery.instF, γ153, δ153, List.cons_append, List.nil_append, List.map_cons,
    List.map_nil, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    SAtom.inst]
  rw [eval_two_B _ _ x_γ.2, eval_two_B _ _ (x_δ 0 (by norm_num)).2,
    eval_two_B _ _ (x_δ 1 (by norm_num)).2, eval_one, eval_one, eval_one, x_γ.1,
    (x_δ 0 (by norm_num)).1, (x_δ 1 (by norm_num)).1]
  simp only [Option.getD_none, Option.getD_some, fB]
  cases t 2 <;> simp [ι153]

/-! ## The witness -/

theorem prob_ne_zero_of {f : ∀ v, Bool → Resp g153 α3 v} {γ : List (Atom α3)}
    (h : Holds (fun v => f v true) γ) : prob (coins f) γ ≠ 0 := by
  rw [prob_coins]
  refine ne_of_gt (lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun t : Fin 3 → Bool =>
    if Holds (fun v => f v (t v)) γ then ∏ _v : Fin 3, (2⁻¹ : ℝ≥0∞) else 0)
    (fun _ _ => zero_le) (Finset.mem_univ fun _ => true)))
  simp only [if_pos h]
  exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun _ _ => by simp)

/-- **D11's (15, 3) is not identifiable** with every value set `Fin 3`: the two models
agree on P\*, give δ probability `1/2`, and give the conditional `1` and `0`. -/
theorem not_idc153 : ¬ CtfIdentifiableCond g153 ∅ α3 γ153 δ153 := by
  have dA : prob MA (δ153.instF ι153.val) ≠ 0 :=
    prob_ne_zero_of ((holds_δ_A fun _ => true).mpr rfl)
  have dB : prob MB (δ153.instF ι153.val) ≠ 0 :=
    prob_ne_zero_of ((holds_δ_B fun _ => true).mpr rfl)
  refine not_idcCond_of_models ι153 agree153 dA dB ?_
  have jA : prob MA ((γ153 ++ δ153).instF ι153.val) = prob MA (δ153.instF ι153.val) := by
    rw [prob_coins, prob_coins]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [propext ((holds_joint_A t).trans (holds_δ_A t).symm)]
  have jB : prob MB ((γ153 ++ δ153).instF ι153.val) = 0 := by
    rw [prob_coins]
    exact Finset.sum_eq_zero fun t _ => if_neg (not_holds_joint_B t)
  rw [jA, jB, ENNReal.zero_div, ENNReal.div_self dA (prob_ne_top _ _)]
  exact one_ne_zero

end Examples.IdcStar153
