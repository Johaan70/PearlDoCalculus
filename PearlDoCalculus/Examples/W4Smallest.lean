/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.Ctf.IdcAmended
public import PearlDoCalculus.Ctf.W4

/-!
# The smallest W4 witness of D12

`docs/design-phase4b.md`, check D12 and section "W4-A". The smallest of D12's 18 residual
queries that only W4 witnesses is, on `V0 → V1`, `V0 ↔ V1`, `V0 ↔ V2`,

`P(V2 = 0 | V0 = 0, V1_{v0=1} = 0)`,

with W4 on the edge `V0 ↔ V1`, the child `V1` and the argument `v0 = 1`. This file builds a
W4 pair for it with lemma W4 (`w4_pstar_eq`) and proves that the query is not identifiable
with every value set `Fin 4` (`not_idc_w4`).

**The graph** `gW` on `Fin 5`: the observed `V0, V1, V2` are `0, 1, 2`; the latent `3` is
`V0 ↔ V1`, and the latent `4` is `V0 ↔ V2`.

**The base model** (`base`): a fair coin at every vertex.
* `L01 = 1` or `0` (coin `true` or `false`), and `L02 = 0` or `1`;
* `V0 = 0` if `L02 = 0`, and `2` otherwise;
* `V1 = 0`; its alternative value (`alt`) is `1`;
* `V2 = 0` if `L02 = 0`, and `1` otherwise.

**The W4 data** (`D`): `l = 3`, `v = 1`, `w = 0`; the bit of `L01` is its parity, `τ`
swaps `0 ↔ 1` and `2 ↔ 3`; `σ` swaps `V0`'s values `0 ↔ 2` and fixes `xw = 1`; `A` is
"`V0 = 1`". In model `s`, `V0 = σ^{bit}(base)`, and `V1` at `v0 = 1` is `1` when the bit
differs from `s`, `0` otherwise.

**The computation**, with `c3`, `c4` the coins of `L01`, `L02`:
* `V0 = 0` exactly when `c3 ≠ c4`; `V1_{v0=1} = 0` exactly when `c3 = s`; `V2 = 0`
  exactly when `c4`.
* Model `false` (`MA`): δ is `c3 = false, c4 = true`, and then `V2 = 0`: the conditional
  is `1`.
* Model `true` (`MB`): δ is `c3 = true, c4 = false`, and then `V2 = 1`: the conditional
  is `0`.
* δ has probability `1/4` in both; here it is only shown positive.

The two models agree on P\* by `w4_pstar_eq`; `not_idcCond_of_models` adds noise for a
positive observed law. Every step is `decide`, `simp` or `rfl`: no `native_decide`.

**Main results.** `gW`, `γW`, `δW`, `D`, `hyp`, `agreeW`, `not_idc_w4`.
-/

@[expose] public section

open PearlDoCalculus DAG DAG.CausalModel PearlDoCalculus.Ctf PearlDoCalculus.Ctf.W4
open scoped ENNReal

namespace Examples.W4Smallest

/-! ## The graph and the query -/

/-- `V0 → V1`, the latent `3` into `V0, V1`, the latent `4` into `V0, V2`. -/
def gW : DAG (Fin 5) where
  edge u v := (u = 0 ∧ v = 1) ∨ (u = 3 ∧ (v = 0 ∨ v = 1)) ∨ (u = 4 ∧ (v = 0 ∨ v = 2))
  decEdge := fun u v => inferInstanceAs (Decidable
    ((u = 0 ∧ v = 1) ∨ (u = 3 ∧ (v = 0 ∨ v = 1)) ∨ (u = 4 ∧ (v = 0 ∨ v = 2))))
  rank v := if v = 3 ∨ v = 4 then 0 else if v = 1 then 2 else 1
  rank_strict_mono := by decide

/-- The latents. -/
def UW : Finset (Fin 5) := {3, 4}

/-- The subscript `v0 = 1`. -/
def sub1 : SInterv (Fin 5) := fun u => if u = 0 then some 1 else none

/-- `γ = (V2 = 0)`. -/
def γW : SQuery (Fin 5) := [⟨2, fun _ => none, 0⟩]

/-- `δ = (V0 = 0, V1_{v0=1} = 0)`. -/
def δW : SQuery (Fin 5) := [⟨0, fun _ => none, 0⟩, ⟨1, sub1, 0⟩]

/-- Every value set is `Fin 4`. -/
abbrev α4 : Fin 5 → Type := fun _ => Fin 4

theorem labels_lt {v : Fin 5} {n : ℕ} (h : n ∈ (γW ++ δW).labelsAt v) : n < 4 := by
  obtain ⟨a, ha, h⟩ := h
  simp only [γW, δW, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at ha
  rcases ha with rfl | rfl | rfl <;> rcases h with ⟨-, h⟩ | h
  all_goals first
    | (subst h; simp)
    | (simp only [sub1] at h; split_ifs at h <;> simp at h <;> omega)
    | (simp at h)

/-- **The interpretation**: the label `n` is the value `n`. -/
def ιW : Interp (γW ++ δW) α4 where
  val _ n := ⟨n % 4, Nat.mod_lt _ (by norm_num)⟩
  inj v a ha b hb h := by
    have := congrArg Fin.val h
    simp only [Nat.mod_eq_of_lt (labels_lt ha), Nat.mod_eq_of_lt (labels_lt hb)] at this
    exact this

/-! ## The models -/

/-- The value of `u` among the parents' values of `v` (`0` if `u` is not a parent). -/
def get {v : Fin 5} (u : Fin 5) (pa : PaVal gW α4 v) : Fin 4 :=
  if h : u ∈ gW.parents v then pa ⟨u, h⟩ else 0

/-- The base equations. -/
def bf (v : Fin 5) (c : Bool) (pa : PaVal gW α4 v) : Fin 4 :=
  if v = 3 then (if c then 1 else 0)
  else if v = 4 then (if c then 0 else 1)
  else if v = 0 then (if get 4 pa = 0 then 0 else 2)
  else if v = 1 then 0
  else if get 4 pa = 0 then 0 else 1

theorem bf0 (c : Bool) (p : PaVal gW α4 0) : bf 0 c p = if get 4 p = 0 then 0 else 2 := rfl
theorem bf1 (c : Bool) (p : PaVal gW α4 1) : bf 1 c p = 0 := rfl
theorem bf2 (c : Bool) (p : PaVal gW α4 2) : bf 2 c p = if get 4 p = 0 then 0 else 1 := rfl
theorem bf3 (c : Bool) (p : PaVal gW α4 3) : bf 3 c p = if c then 1 else 0 := rfl
theorem bf4 (c : Bool) (p : PaVal gW α4 4) : bf 4 c p = if c then 0 else 1 := rfl

/-- **The base model**: a fair coin at every vertex. -/
noncomputable def base : NoiseSCM gW α4 where
  N _ := Bool
  fin _ := inferInstance
  noise _ := PMF.uniformOfFintype Bool
  f := bf

theorem mem_pa {u v : Fin 5} (h : gW.edge u v) : u ∈ gW.parents v := mem_parents.mpr h

/-- `τ` swaps `0 ↔ 1` and `2 ↔ 3`. -/
def τW (a : Fin 4) : Fin 4 := ![1, 0, 3, 2] a

/-- `σ` swaps `0 ↔ 2` and fixes `1`, `3`. -/
def σW (a : Fin 4) : Fin 4 := ![2, 1, 0, 3] a

/-- **The W4 data.** -/
noncomputable def D : Data gW α4 where
  base := base
  l := 3
  v := 1
  w := 0
  hlv := mem_pa (by decide)
  hlw := mem_pa (by decide)
  hwv := mem_pa (by decide)
  bit a := decide (a.val % 2 = 1)
  σ := σW
  A p := decide (get 0 p = 1)
  alt _ _ := 1

theorem get_rd (t : ∀ u, α4 u) {u v : Fin 5} (h : u ∈ gW.parents v) :
    get u (rd gW t v) = t u := by
  simp only [get, dif_pos h, rd]

theorem get_rd_update (t : ∀ u, α4 u) (a : Fin 4) {u v : Fin 5} (h : u ∈ gW.parents v)
    (hu : u ≠ 3) : get u (rd gW (Function.update t 3 a) v) = get u (rd gW t v) := by
  rw [get_rd _ h, get_rd _ h, Function.update_of_ne hu]

/-- **The hypotheses of lemma W4 hold.** -/
theorem hyp : Hyp D UW τW 1 where
  latent := by decide
  children z h := by
    have := mem_parents.mp h
    revert this
    revert z
    decide
  invol a := by fin_cases a <;> rfl
  bit_τ := by decide
  law p a := by
    change (∑ n : Bool, if bf 3 n p = τW a then (PMF.uniformOfFintype Bool) n else 0) =
      ∑ n : Bool, if bf 3 n p = a then (PMF.uniformOfFintype Bool) n else 0
    simp only [Fintype.sum_bool, bf, if_true, Bool.false_eq_true, if_false]
    fin_cases a <;> simp [τW]
  σ_iff := by decide
  A_w p h := by
    have h' : get 0 p = 1 := of_decide_eq_true h
    have hm : (0 : Fin 5) ∈ gW.parents D.v := D.hwv
    unfold get at h'
    rw [dif_pos hm] at h'
    exact h'
  blind_A t a := by
    show decide (get (v := 1) 0 (rd gW (Function.update t (3 : Fin 5) a) 1) = 1) =
      decide (get (v := 1) 0 (rd gW t 1) = 1)
    rw [get_rd_update t a (mem_pa (by decide)) (by decide)]
  blind_v n t a := rfl
  blind_alt n t a := rfl
  blind_w n t a := by
    show bf 0 n (rd gW (Function.update t (3 : Fin 5) a) 0) = bf 0 n (rd gW t 0)
    unfold bf
    rw [get_rd_update t a (mem_pa (by decide)) (by decide)]

/-- Model A, `s = false`. -/
noncomputable abbrev MA : SCM gW α4 := (D.model false).toSCM

/-- Model B, `s = true`. -/
noncomputable abbrev MB : SCM gW α4 := (D.model true).toSCM

/-- **The two models agree on P\***, by lemma W4. -/
theorem agreeW : AgreeStar UW MA MB := w4_pstar_eq hyp

/-! ## The potential responses -/

section Solve

variable (s : Bool) (n : ∀ v, (D.model s).N v) (x : Interv α4)

/-- The coin of a vertex. -/
def coin (v : Fin 5) : Bool := n v

theorem solve_of_some {v : Fin 5} {a : Fin 4} (h : x v = some a) :
    (D.model s).solve n x v = a := by
  rw [NoiseSCM.solve, h]

theorem solve3 (h : x 3 = none) : (D.model s).solve n x 3 = if coin s n 3 then 1 else 0 := by
  rw [NoiseSCM.solve, h]
  dsimp only
  rw [model_f_other D s (by decide) (by decide)]
  rfl

theorem solve4 (h : x 4 = none) : (D.model s).solve n x 4 = if coin s n 4 then 0 else 1 := by
  rw [NoiseSCM.solve, h]
  dsimp only
  rw [model_f_other D s (by decide) (by decide)]
  rfl

theorem solve2 (h : x 2 = none) (h4 : x 4 = none) :
    (D.model s).solve n x 2 = if coin s n 4 then 0 else 1 := by
  rw [NoiseSCM.solve, h]
  dsimp only
  rw [model_f_other D s (by decide) (by decide)]
  show bf 2 (coin s n 2) (fun u => (D.model s).solve n x u.1) = _
  rw [bf2]
  simp only [get, dif_pos (mem_pa (u := 4) (v := 2) (by decide))]
  rw [solve4 s n x h4]
  cases coin s n 4 <;> decide

theorem solve0 (h : x 0 = none) (h3 : x 3 = none) (h4 : x 4 = none) :
    (D.model s).solve n x 0 =
      if coin s n 3 then (if coin s n 4 then 2 else 0) else (if coin s n 4 then 0 else 2) := by
  rw [NoiseSCM.solve, h]
  dsimp only
  rw [show (D.model s).f 0 = fw D from model_f_w D s]
  show (if decide (((D.model s).solve n x 3).val % 2 = 1) then
      σW (bf 0 (coin s n 0) (fun u => (D.model s).solve n x u.1))
    else bf 0 (coin s n 0) (fun u => (D.model s).solve n x u.1)) = _
  rw [bf0]
  simp only [get, dif_pos (mem_pa (u := 4) (v := 0) (by decide))]
  rw [solve3 s n x h3, solve4 s n x h4]
  cases coin s n 3 <;> cases coin s n 4 <;> decide

theorem solve1 (h : x 1 = none) (h0 : x 0 = some 1) (h3 : x 3 = none) :
    (D.model s).solve n x 1 = if coin s n 3 = s then 0 else 1 := by
  rw [NoiseSCM.solve, h]
  dsimp only
  rw [show (D.model s).f 1 = fv D s from model_f_v D s]
  show (if decide (get 0 (fun u : {u // u ∈ gW.parents 1} => (D.model s).solve n x u.1) = 1) &&
      (decide (((D.model s).solve n x 3).val % 2 = 1) != s)
    then 1 else bf 1 (coin s n 1) (fun u => (D.model s).solve n x u.1)) = _
  rw [bf1]
  simp only [get, dif_pos (mem_pa (u := 0) (v := 1) (by decide))]
  rw [solve_of_some s n x h0, solve3 s n x h3]
  cases coin s n 3 <;> cases s <;> decide

end Solve

/-! ## The events -/

/-- The worlds of the query. -/
theorem x_none : instSub ιW.val (fun _ => none) = fun _ => none := rfl

theorem x_sub1 (u : Fin 5) :
    instSub ιW.val sub1 u = if u = 0 then some 1 else none := by
  unfold instSub sub1
  split_ifs <;> rfl

theorem holds_δ (s : Bool) (n : ∀ v, (D.model s).N v) :
    (∀ e ∈ δW.instF ιW.val, (D.model s).solve n e.x e.v = e.val) ↔
      (coin s n 3 ≠ coin s n 4 ∧ coin s n 3 = s) := by
  simp only [SQuery.instF, δW, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq, SAtom.inst, x_none]
  rw [solve0 s n _ rfl rfl rfl, solve1 s n _ (by rw [x_sub1]; decide) (by rw [x_sub1]; rfl)
    (by rw [x_sub1]; decide)]
  cases coin s n 3 <;> cases coin s n 4 <;> cases s <;> decide

theorem holds_joint (s : Bool) (n : ∀ v, (D.model s).N v) :
    (∀ e ∈ (γW ++ δW).instF ιW.val, (D.model s).solve n e.x e.v = e.val) ↔
      (coin s n 3 ≠ coin s n 4 ∧ coin s n 3 = s ∧ coin s n 4 = true) := by
  simp only [SQuery.instF, γW, δW, List.cons_append, List.nil_append, List.map_cons,
    List.map_nil, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    SAtom.inst, x_none]
  rw [solve2 s n _ rfl rfl, solve0 s n _ rfl rfl rfl,
    solve1 s n _ (by rw [x_sub1]; decide) (by rw [x_sub1]; rfl) (by rw [x_sub1]; decide)]
  cases coin s n 3 <;> cases coin s n 4 <;> cases s <;> decide

/-! ## The witness -/

theorem weight_ne_zero (s : Bool) (n : ∀ v, (D.model s).N v) :
    ∏ v, (D.model s).noise v (n v) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun v _ => by
    change PMF.uniformOfFintype Bool (coin s n v) ≠ 0
    rw [PMF.uniformOfFintype_apply]
    simp

/-- δ is possible in model `s`. -/
theorem prob_δ_ne_zero (s : Bool) : prob (D.model s).toSCM (δW.instF ιW.val) ≠ 0 := by
  rw [← NoiseSCM.prob_eq, NoiseSCM.prob]
  let n : ∀ v, (D.model s).N v := fun v => if v = 3 then s else !s
  have hn : coin s n 3 ≠ coin s n 4 ∧ coin s n 3 = s := by
    cases s <;> decide
  refine ne_of_gt (lt_of_lt_of_le ?_ (ENNReal.le_tsum n))
  rw [if_pos ((holds_δ s n).mpr hn)]
  exact pos_iff_ne_zero.mpr (weight_ne_zero s n)

/-- **D12's smallest W4 query is not identifiable** with every value set `Fin 4`: the two
models agree on P\* (lemma W4), δ is possible in both, and the conditional is `1` in model
A and `0` in model B. -/
theorem not_idc_w4 : ¬ CtfIdentifiableCond gW UW α4 γW δW := by
  have dA := prob_δ_ne_zero false
  have dB := prob_δ_ne_zero true
  refine not_idcCond_of_models ιW agreeW dA dB ?_
  have jA : prob MA ((γW ++ δW).instF ιW.val) = prob MA (δW.instF ιW.val) := by
    rw [← NoiseSCM.prob_eq, ← NoiseSCM.prob_eq, NoiseSCM.prob, NoiseSCM.prob]
    refine tsum_congr fun n => ?_
    have e : (∀ e ∈ (γW ++ δW).instF ιW.val, (D.model false).solve n e.x e.v = e.val) ↔
        (∀ e ∈ δW.instF ιW.val, (D.model false).solve n e.x e.v = e.val) := by
      rw [holds_joint, holds_δ]
      cases coin false n 3 <;> cases coin false n 4 <;> decide
    by_cases h : ∀ e ∈ δW.instF ιW.val, (D.model false).solve n e.x e.v = e.val
    · rw [if_pos (e.mpr h), if_pos h]
    · rw [if_neg (fun h' => h (e.mp h')), if_neg h]
  have jB : prob MB ((γW ++ δW).instF ιW.val) = 0 := by
    rw [← NoiseSCM.prob_eq, NoiseSCM.prob]
    refine ENNReal.tsum_eq_zero.mpr fun n => if_neg fun h => ?_
    have := (holds_joint true n).mp h
    revert this
    cases coin true n 3 <;> cases coin true n 4 <;> decide
  rw [jA, jB, ENNReal.zero_div, ENNReal.div_self dA (prob_ne_top _ _)]
  exact one_ne_zero

end Examples.W4Smallest
