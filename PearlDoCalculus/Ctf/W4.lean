/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.Ctf.Noise
public import PearlDoCalculus.Ctf.NoiseTransfer

/-!
# Lemma W4: the latent swap keeps P\* (phase 4b, unit W4-B)

`docs/design-phase4b.md`, section "W4-A", in Lean. D12's witness generator W4
(`w4_models` in `verification/phase4b_oracle.py`) builds two noise models that differ only
in the equation of one vertex `v` at some of its arguments, and that agree on P\*.

**The data** (`W4.Data`). A noise model `base`; three vertices `l`, `v`, `w`, with edges
`l → v`, `l → w` and `w → v`; a bit `bit` read off the value of `l`; a map `σ` of the values
of `w`; a test `A` on the parents' values of `v` (in D12: "the observed parents of `v` take
the argument `x`"); and an alternative equation `alt` for `v`.

**The two models** (`W4.Data.model s`, `s = false, true`). As `base`, except:
* `w`'s value is `σ` of its base value when the bit of `l` is set (`W4.fw`);
* where `A` holds, `v` takes its alternative value when the bit of `l` differs from `s`,
  and its base value otherwise (`W4.fv`). So model `true` swaps `v`'s two equations on
  `A`.

**The hypotheses** (`W4.Hyp`, for an involution `τ` of the values of `l` and a value `xw`
of `w`). `l` is latent, and its only children are `v` and `w` (the paper proof's (H2) uses
only this); `τ` flips the bit and keeps the law of `l`; `σ` sends only `xw` to `xw`; `A`
forces `w = xw` ((H1) and (H3)); and `base`'s equations of `v` and `w`, `alt` and `A` do
not read `l`. In D12, `l` is the uniform bit of the bidirected edge `v ↔ w`, `τ` is
negation, and `σ` is a cycle of the values other than `xw`.

**The proof** (`w4_pstar_eq`). Agreement on P\* is agreement of the observed laws under
every intervention on observed vertices (`agree_iff_pobs`), and each is a sum of cells over
the full vectors of values that agree with the observed ones (`pobs_eq_sum`). A cell is a
product of one factor per vertex (`cell_eq_prod`). For each vector `t`, flip the value of
`l` by `τ` when `v` is not intervened on and its parents' values satisfy `A`, and leave
`t` as it is otherwise (`W4.flipIf`). This is an involution that keeps the observed
coordinates, and it maps the cell of model `true` at `t` to the cell of model `false` at
the image, factor by factor:
* at `l`: the law of `l` is invariant under `τ` (`Hyp.law`);
* at `w`: when the flip applies, `w`'s value is `xw`, and the probability that `w`'s
  equation answers `xw` does not read `l`, since `σ` sends only `xw` to `xw`;
* at `v`: the swap and the flip of the bit cancel;
* elsewhere: the equations are the same and do not read `l`.
Re-indexing the sum by the involution gives the equality. With noise the agreement
remains (`w4_pstar_eq_noisy`, from `agree_noisy`), and the observed law is positive
(`marginal_noisy_ne_zero`).

**Main results.** `W4.Data`, `W4.Data.model`, `W4.Hyp`, `fac_toSCM`, `w4_pstar_eq`,
`w4_pstar_eq_noisy`.
-/

@[expose] public section

open PearlDoCalculus DAG Classical
open scoped ENNReal

namespace PearlDoCalculus.Ctf

variable {V : Type} [DecidableEq V] [Fintype V] {G : DAG V} {U : Finset V} {α : V → Type}

/-- A parent is not the vertex itself. -/
theorem ne_of_mem_parents {u v : V} (h : u ∈ G.parents v) : u ≠ v := by
  rintro rfl
  exact lt_irrefl _ (G.rank_strict_mono _ _ (mem_parents.mp h))

section Fac

variable [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)]

/-- **The factor of a vertex in a cell of a noise model** is the weight of its noise values
whose equation fits. -/
theorem fac_toSCM (M : NoiseSCM G α) (x : Interv α) (t : ∀ u, α u) (z : V) :
    fac M.toSCM x t z = ∑ n, if Fits x t z (M.f z n) then M.noise z n else 0 := by
  have hr : ∀ f, M.toSCM.resp z f = ∑ n, if M.f z n = f then M.noise z n else 0 := by
    intro f
    change (M.noise z).map (M.f z) f = _
    rw [PMF.map_apply, tsum_fintype]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases h : M.f z n = f
    · rw [if_pos h.symm, if_pos h]
    · rw [if_neg (Ne.symm h), if_neg h]
  unfold fac
  simp only [hr]
  calc _ = ∑ f : Resp G α z, ∑ n, (if M.f z n = f then
          (if Fits x t z f then M.noise z n else 0) else 0) := by
        refine Finset.sum_congr rfl fun f _ => ?_
        by_cases h : Fits x t z f
        · rw [if_pos h]
          exact Finset.sum_congr rfl fun n _ => by rw [if_pos h]
        · rw [if_neg h]
          exact (Finset.sum_eq_zero fun n _ => by rw [if_neg h, ite_self]).symm
    _ = ∑ n, ∑ f : Resp G α z, (if M.f z n = f then
          (if Fits x t z f then M.noise z n else 0) else 0) := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun n _ => by
        rw [Finset.sum_ite_eq Finset.univ (M.f z n), if_pos (Finset.mem_univ _)]

end Fac

namespace W4

/-- The parents' values of `z`, read from a full vector of values. -/
def rd (G : DAG V) (t : ∀ u, α u) (z : V) : PaVal G α z := fun u => t u.1

theorem fits_none {x : Interv α} {z : V} (hz : x z = none) (t : ∀ u, α u)
    (f : Resp G α z) : Fits x t z f ↔ f (rd G t z) = t z := by
  simp only [Fits, hz]
  exact Iff.rfl

theorem fits_some {x : Interv α} {z : V} {a : α z} (hz : x z = some a) (t : ∀ u, α u)
    (f : Resp G α z) : Fits x t z f ↔ t z = a := by
  simp only [Fits, hz]

/-- `Fits` reads only the value of `z` and the values of its parents. -/
theorem fits_congr {x : Interv α} {z : V} {t t' : ∀ u, α u} (f : Resp G α z)
    (h1 : t' z = t z) (h2 : rd G t' z = rd G t z) : Fits x t' z f ↔ Fits x t z f := by
  cases hz : x z with
  | none => rw [fits_none hz, fits_none hz, h1, h2]
  | some a => rw [fits_some hz, fits_some hz, h1]

theorem rd_update_of_not_mem {l z : V} (h : l ∉ G.parents z) (t : ∀ u, α u) (a : α l) :
    rd G (Function.update t l a) z = rd G t z := by
  funext u
  exact Function.update_of_ne (fun e : u.1 = l => h (e ▸ u.2)) _ _

/-- **The data of a W4 pair**: a base noise model, the latent `l`, the child `v` and its
parent `w` (both children of `l`), the bit of `l`, the map `σ` of `w`'s values, the test
`A` on `v`'s parents' values, and `v`'s alternative equation. -/
structure Data (G : DAG V) (α : V → Type) where
  /-- The base model. -/
  base : NoiseSCM G α
  /-- The latent whose bit is swapped. -/
  l : V
  /-- The child whose equation is swapped. -/
  v : V
  /-- The parent of `v` that shares `l`. -/
  w : V
  hlv : l ∈ G.parents v
  hlw : l ∈ G.parents w
  hwv : w ∈ G.parents v
  /-- The bit of a value of `l`. -/
  bit : α l → Bool
  /-- The map of `w`'s values applied when the bit is set. -/
  σ : α w → α w
  /-- Where `v`'s equation is swapped. -/
  A : PaVal G α v → Bool
  /-- `v`'s alternative equation. -/
  alt : base.N v → PaVal G α v → α v

variable (D : Data G α)

/-- `w`'s equation: the base one, followed by `σ` when the bit of `l` is set. -/
def fw (n : D.base.N D.w) (p : PaVal G α D.w) : α D.w :=
  if D.bit (p ⟨D.l, D.hlw⟩) then D.σ (D.base.f D.w n p) else D.base.f D.w n p

/-- `v`'s equation in model `s`: where `A` holds, the alternative one when the bit of `l`
differs from `s`; the base one otherwise. -/
def fv (s : Bool) (n : D.base.N D.v) (p : PaVal G α D.v) : α D.v :=
  if D.A p && (D.bit (p ⟨D.l, D.hlv⟩) != s) then D.alt n p else D.base.f D.v n p

/-- **The W4 model `s`**: the base model with the equations of `w` and `v` replaced. -/
noncomputable def Data.model (s : Bool) : NoiseSCM G α where
  N := D.base.N
  fin := D.base.fin
  noise := D.base.noise
  f := Function.update (Function.update D.base.f D.w (fw D)) D.v (fv D s)

theorem v_ne_w : D.v ≠ D.w := fun e => ne_of_mem_parents D.hwv e.symm

theorem model_f_v (s : Bool) : (D.model s).f D.v = fv D s :=
  Function.update_self _ _ _

theorem model_f_w (s : Bool) : (D.model s).f D.w = fw D := by
  change Function.update (Function.update D.base.f D.w (fw D)) D.v (fv D s) D.w = _
  rw [Function.update_of_ne (v_ne_w D).symm, Function.update_self]

theorem model_f_other (s : Bool) {z : V} (hv : z ≠ D.v) (hw : z ≠ D.w) :
    (D.model s).f z = D.base.f z := by
  change Function.update (Function.update D.base.f D.w (fw D)) D.v (fv D s) z = _
  rw [Function.update_of_ne hv, Function.update_of_ne hw]

theorem model_f_ne_v (s s' : Bool) {z : V} (hv : z ≠ D.v) :
    (D.model s).f z = (D.model s').f z := by
  change Function.update (Function.update D.base.f D.w (fw D)) D.v (fv D s) z =
    Function.update (Function.update D.base.f D.w (fw D)) D.v (fv D s') z
  rw [Function.update_of_ne hv, Function.update_of_ne hv]

variable [∀ v, DecidableEq (α v)]

/-- **The hypotheses of lemma W4**, for an involution `τ` of the values of `l` and the
value `xw` of `w` that `A` forces. -/
structure Hyp (U : Finset V) (τ : α D.l → α D.l) (xw : α D.w) : Prop where
  /-- `l` is latent. -/
  latent : D.l ∈ U
  /-- `l`'s children are among `v` and `w`. -/
  children : ∀ z, D.l ∈ G.parents z → z = D.v ∨ z = D.w
  invol : Function.Involutive τ
  bit_τ : ∀ a, D.bit (τ a) = !D.bit a
  /-- `τ` keeps the law of `l`. -/
  law : ∀ p a, (∑ n, if D.base.f D.l n p = τ a then D.base.noise D.l n else 0) =
    ∑ n, if D.base.f D.l n p = a then D.base.noise D.l n else 0
  /-- `σ` sends `xw`, and only `xw`, to `xw`. -/
  σ_iff : ∀ a, D.σ a = xw ↔ a = xw
  /-- Where `A` holds, `w` is `xw`. -/
  A_w : ∀ p, D.A p = true → p ⟨D.w, D.hwv⟩ = xw
  /-- `A`, `v`'s two equations and `w`'s base equation do not read `l`. -/
  blind_A : ∀ t a, D.A (rd G (Function.update t D.l a) D.v) = D.A (rd G t D.v)
  blind_v : ∀ n t a,
    D.base.f D.v n (rd G (Function.update t D.l a) D.v) = D.base.f D.v n (rd G t D.v)
  blind_alt : ∀ n t a, D.alt n (rd G (Function.update t D.l a) D.v) = D.alt n (rd G t D.v)
  blind_w : ∀ n t a,
    D.base.f D.w n (rd G (Function.update t D.l a) D.w) = D.base.f D.w n (rd G t D.w)

variable {D} {τ : α D.l → α D.l} {xw : α D.w}

/-- Whether the flip applies to `t` under `x`: `v` is not intervened on and its parents'
values satisfy `A`. -/
def applies (x : Interv α) (t : ∀ u, α u) : Bool := (x D.v).isNone && D.A (rd G t D.v)

/-- **The involution**: flip the value of `l` by `τ` where the flip applies. -/
def flipIf (τ : α D.l → α D.l) (x : Interv α) (t : ∀ u, α u) : ∀ u, α u :=
  if applies (D := D) x t then Function.update t D.l (τ (t D.l)) else t

theorem applies_update (H : Hyp D U τ xw) (x : Interv α) (t : ∀ u, α u) (a : α D.l) :
    applies (D := D) x (Function.update t D.l a) = applies (D := D) x t := by
  simp only [applies, H.blind_A]

theorem flipIf_invol (H : Hyp D U τ xw) (x : Interv α) :
    Function.Involutive (flipIf (D := D) τ x) := by
  intro t
  by_cases h : applies (D := D) x t
  · have h' : applies (D := D) x (Function.update t D.l (τ (t D.l))) = true := by
      rw [applies_update H, h]
    simp only [flipIf, h, h', if_true, Function.update_self, Function.update_idem,
      H.invol (t D.l), Function.update_eq_self]
  · simp only [flipIf, h, if_false, Bool.false_eq_true]

variable [∀ v, Fintype (α v)]

/-- Two factors of W4 models are equal when their equations fit for the same noise
values. -/
theorem fac_eq (s s' : Bool) (x : Interv α) (t t' : ∀ u, α u) (z : V)
    (h : ∀ n, Fits x t z ((D.model s).f z n) ↔ Fits x t' z ((D.model s').f z n)) :
    fac (D.model s).toSCM x t z = fac (D.model s').toSCM x t' z := by
  rw [fac_toSCM, fac_toSCM]
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases h1 : Fits x t z ((D.model s).f z n)
  · rw [if_pos h1, if_pos ((h n).mp h1)]
    rfl
  · rw [if_neg h1, if_neg fun h2 => h1 ((h n).mpr h2)]

/-- **The factor at `l`**: the flip keeps it, since `τ` keeps the law of `l`. -/
theorem fac_l (H : Hyp D U τ xw) (x : Interv α) (hx : x D.l = none) (t : ∀ u, α u) :
    fac (D.model true).toSCM x t D.l =
      fac (D.model false).toSCM x (Function.update t D.l (τ (t D.l))) D.l := by
  have hlv : D.l ≠ D.v := ne_of_mem_parents D.hlv
  have hlw : D.l ≠ D.w := ne_of_mem_parents D.hlw
  have hll : D.l ∉ G.parents D.l := fun h => ne_of_mem_parents h rfl
  rw [fac_toSCM, fac_toSCM]
  simp only [fits_none hx, model_f_other D _ hlv hlw, rd_update_of_not_mem hll,
    Function.update_self]
  exact (H.law _ _).symm

/-- **The factor of every vertex**, model `true` at `t` against model `false` at the
image of `t` under the involution. -/
theorem fac_flip (H : Hyp D U τ xw) (x : Interv α) (hx : ∀ u ∈ U, x u = none)
    (t : ∀ u, α u) (z : V) :
    fac (D.model true).toSCM x t z = fac (D.model false).toSCM x (flipIf τ x t) z := by
  have hlv : D.l ≠ D.v := ne_of_mem_parents D.hlv
  have hlw : D.l ≠ D.w := ne_of_mem_parents D.hlw
  by_cases ha : applies (D := D) x t
  · -- the flip applies: `v` is not intervened on, and `A` holds
    rw [flipIf, if_pos ha]
    set t' := Function.update t D.l (τ (t D.l)) with ht'
    obtain ⟨hxv, hA⟩ : x D.v = none ∧ D.A (rd G t D.v) = true := by
      simpa [applies, Option.isNone_iff_eq_none] using ha
    by_cases hzl : z = D.l
    · subst hzl
      exact fac_l H x (hx _ H.latent) t
    refine fac_eq true false x t t' z fun n => ?_
    have hz1 : t' z = t z := Function.update_of_ne hzl _ _
    by_cases hzv : z = D.v
    · -- the swap and the flip cancel
      subst hzv
      rw [fits_none hxv, fits_none hxv, hz1, model_f_v, model_f_v]
      have hbit : rd G t' D.v ⟨D.l, D.hlv⟩ = τ (t D.l) := Function.update_self _ _ _
      have hb0 : rd G t D.v ⟨D.l, D.hlv⟩ = t D.l := rfl
      have hA' : D.A (rd G t' D.v) = true := by rw [ht', H.blind_A, hA]
      have halt : D.alt n (rd G t' D.v) = D.alt n (rd G t D.v) := H.blind_alt n t _
      have hbase : D.base.f D.v n (rd G t' D.v) = D.base.f D.v n (rd G t D.v) :=
        H.blind_v n t _
      have e : fv D true n (rd G t D.v) = fv D false n (rd G t' D.v) := by
        unfold fv
        rw [hA, hA', hbit, hb0, halt, hbase, H.bit_τ]
        cases D.bit (t D.l) <;> rfl
      rw [e]
    by_cases hzw : z = D.w
    · -- `w` is `xw`, and the probability of `xw` does not read `l`
      subst hzw
      rw [model_f_w, model_f_w]
      cases hxw : x D.w with
      | some a => rw [fits_some hxw, fits_some hxw, hz1]
      | none =>
        rw [fits_none hxw, fits_none hxw, hz1]
        have htw : t D.w = xw := H.A_w _ hA
        have key : ∀ p, fw D n p = xw ↔ D.base.f D.w n p = xw := fun p => by
          unfold fw
          split_ifs
          · exact H.σ_iff _
          · exact Iff.rfl
        rw [htw, key, key, ht', show D.base.f D.w n (rd G (Function.update t D.l (τ (t D.l))) D.w)
          = D.base.f D.w n (rd G t D.w) from H.blind_w n t _]
    · -- elsewhere: the same equation, which does not read `l`
      have hp : D.l ∉ G.parents z := fun h => (H.children z h).elim hzv hzw
      rw [model_f_ne_v D true false hzv]
      exact (fits_congr _ hz1 (rd_update_of_not_mem hp _ _)).symm
  · -- no flip: the models differ only where `A` holds at `v`, not intervened on
    rw [flipIf, if_neg ha]
    refine fac_eq true false x t t z fun n => ?_
    by_cases hzv : z = D.v
    · subst hzv
      rw [model_f_v, model_f_v]
      cases hxv : x D.v with
      | some a => rw [fits_some hxv, fits_some hxv]
      | none =>
        have hA : D.A (rd G t D.v) = false := by
          simpa [applies, hxv] using ha
        rw [fits_none hxv, fits_none hxv]
        simp only [fv, hA, Bool.false_and]
    · rw [model_f_ne_v D true false hzv]

/-- **Lemma W4**: the two W4 models agree on P\*. -/
theorem w4_pstar_eq (H : Hyp D U τ xw) :
    AgreeStar U (D.model false).toSCM (D.model true).toSCM := by
  rw [agree_iff_pobs]
  intro x hx y
  rw [pobs_eq_sum, pobs_eq_sum]
  have hT := flipIf_invol H x
  have hobs : ∀ t, ∀ z ∈ Uᶜ, flipIf τ x t z = t z := fun t z hz => by
    unfold flipIf
    split_ifs
    · exact Function.update_of_ne (fun e : z = D.l => Finset.mem_compl.mp hz (e ▸ H.latent)) _ _
    · rfl
  calc _ = ∑ t, (if ∀ v (h : v ∈ Uᶜ), flipIf τ x t v = y ⟨v, h⟩ then
          cell (D.model false).toSCM x (flipIf τ x t) else 0) :=
        (Equiv.sum_comp hT.toPerm (fun t => if ∀ v (h : v ∈ Uᶜ), t v = y ⟨v, h⟩ then
          cell (D.model false).toSCM x t else 0)).symm
    _ = _ := by
        refine Finset.sum_congr rfl fun t _ => ?_
        have hc : cell (D.model true).toSCM x t =
            cell (D.model false).toSCM x (flipIf τ x t) := by
          rw [cell_eq_prod, cell_eq_prod]
          exact Finset.prod_congr rfl fun z _ => fac_flip H x hx t z
        have hi : (∀ v (h : v ∈ Uᶜ), flipIf τ x t v = y ⟨v, h⟩) ↔
            ∀ v (h : v ∈ Uᶜ), t v = y ⟨v, h⟩ :=
          forall_congr' fun v => forall_congr' fun h => by rw [hobs t v h]
        rw [hc]
        by_cases h : ∀ v (h : v ∈ Uᶜ), t v = y ⟨v, h⟩
        · rw [if_pos (hi.mpr h), if_pos h]
        · rw [if_neg (fun h' => h (hi.mp h')), if_neg h]

/-- **With noise** the two W4 models still agree on P\*. -/
theorem w4_pstar_eq_noisy (H : Hyp D U τ xw) {ε : ℝ≥0∞} (hε : ε ≤ 1) :
    AgreeStar U (noisy U ε hε (D.model false).toSCM) (noisy U ε hε (D.model true).toSCM) :=
  agree_noisy (w4_pstar_eq H)

end W4

end PearlDoCalculus.Ctf
