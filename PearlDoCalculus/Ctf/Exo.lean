/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.Ctf.Transfer
public import PearlDoCalculus.Ctf.Complete
public import PearlDoCalculus.ADMG.Represent

/-!
# Every latent DAG: A8\* and A4\* (phase 4, unit M2)

The counterfactual versions of A8 (`ADMG/Represent`) and A4 (`ADMG/Embed`), pointwise
(`docs/design-phase4.md`, "Latents with parents"), and with them the decision theorem for
every latent DAG (`ctfCheck_iff_exo`): the check, run on the exogenous form `exo G U`,
decides identifiability from P\* on `G`.

* **A8\*** (`simA8`): a unit on `G` is simulated by a unit on `exo G U` whose latents carry
  their response functions (`respTypes`); an observed vertex evaluates the latents that
  reach it through latents (`evalL`) and applies its own response function. Every observed
  vertex takes the same value under every intervention on observed vertices.
* **A4\*** (`simA4`): a unit on `exo G U` is simulated by a unit on `G` whose latents carry
  the values they pass on (`embedTypes`, `outVal`, `readPa`).

Both are pointwise simulations in the sense of `Ctf/Transfer`, so identifiability
transfers along them (`ctfIdentifiable_of_exo`, `ctfIdentifiable_exo_of`).

**Main results.** `eA8`, `liftA8`, `simA8`, `eA4`, `liftA4`, `simA4`,
`ctfIdentifiable_of_exo`, `ctfIdentifiable_exo_of`, `ctfCheck_iff_exo`.
-/

@[expose] public section

open PearlDoCalculus DAG DAG.CausalModel DoCalculus ADMG

namespace PearlDoCalculus.Ctf

variable {V : Type} [DecidableEq V] [Fintype V] {G : DAG V} {U : Finset V} {α : V → Type}

theorem exo_rank_lt {a c : V} (h : a ∈ (exo G U).parents c) : G.rank a < G.rank c :=
  (exo G U).rank_strict_mono _ _ (mem_parents.mp h)

/-! ## A8\*: from `G` to `exo G U` -/

section A8

variable (G U α) in
/-- An observed value as a constant response function. -/
def eA8 (v : V) (h : v ∉ U) : α v ≃ respTypes G U α v where
  toFun := wrapV G U
  invFun r := r (emptyArg h)
  left_inv _ := rfl
  right_inv r := funext fun π => by rw [emptyArg_eq h π]; rfl

variable (G U α) in
/-- **The lifted response function on `exo G U`**: a latent's value is its response
function; an observed vertex evaluates its latent ancestors through latents and applies its
response function. -/
def liftA8 (v : V) (f : Resp G α v) : Resp (exo G U) (respTypes G U α) v := fun pa =>
  if hv : v ∈ U then fun π => f fun p => π ⟨p.1, p.2, hv⟩
  else wrapV G U (f fun p =>
    evalL (paClosed_exoParents (G := G) (U := U) v) pa p.1 (mem_exoParents_of_parent hv p.2))

theorem eval_liftA8_lat (r : Profile G α) (x : Interv α) {u : V} (hu : u ∈ U) :
    eval (fun w => liftA8 G U α w (r w)) (mapI U (eA8 G U α) x) u =
      fun π => r u fun p => π ⟨p.1, p.2, hu⟩ := by
  rw [eval_of_none _ (by simp [mapI, hu])]
  simp only [liftA8, dif_pos hu]

/-- Evaluating the latents through latents gives the potential responses. -/
theorem evalL_eq_eval (r : Profile G α) {x : Interv α} (hx : ∀ u ∈ U, x u = none)
    {T : Finset V} (hT : PaClosed G U T) (s : Assignment (α := respTypes G U α) T)
    (hlat : ∀ p (hp : p ∈ T) (hpU : p ∈ U), s ⟨p, hp⟩ = fun π => r p fun q => π ⟨q.1, q.2, hpU⟩)
    (hobs : ∀ p (hp : p ∈ T), p ∉ U → s ⟨p, hp⟩ = wrapV G U (eval r x p)) :
    ∀ p (hp : p ∈ T), evalL hT s p hp = eval r x p := by
  intro p hp
  obtain ⟨n, hn⟩ : ∃ n, G.rank p = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing p with
  | _ n ih =>
    rw [evalL]
    by_cases hpU : p ∈ U
    · rw [hlat p hp hpU, eval_of_none r (hx p hpU)]
      beta_reduce
      congr 1
      funext q
      exact ih _ (hn ▸ G.rank_strict_mono _ _ (mem_parents.mp q.2)) q.1 _ rfl
    · rw [hobs p hp hpU]
      rfl

/-- **A8\*: the representation on `exo G U` is a pointwise simulation.** -/
theorem simA8 : Sim G (exo G U) U (eA8 G U α) (liftA8 G U α) := by
  intro r x hx v hv
  obtain ⟨n, hn⟩ : ∃ n, G.rank v = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing v with
  | _ n ih =>
    cases hxv : x v with
    | some a =>
      rw [eval_of_some _ (show mapI U (eA8 G U α) x v = some (eA8 G U α v hv a) by
        simp [mapI, hv, hxv]), eval_of_some r hxv]
    | none =>
      rw [eval_of_none _ (show mapI U (eA8 G U α) x v = none by simp [mapI, hv, hxv]),
        eval_of_none r hxv]
      simp only [liftA8, dif_neg hv]
      show wrapV G U _ = wrapV G U _
      congr 2
      funext p
      refine evalL_eq_eval r hx _ _ (fun w hw hwU => eval_liftA8_lat r x hwU)
        (fun w hw hwU => ih _ (hn ▸ exo_rank_lt hw) w hwU rfl) p.1 _

end A8

/-! ## A4\*: from `exo G U` to `G` -/

section A4

variable (G U α) in
/-- An observed value as the one value it carries. -/
def eA4 (v : V) (h : v ∉ U) : α v ≃ embedTypes G U α v where
  toFun a := fun w => castTo (eq_of_mem_carry_of_notMem G U h w.2) a
  invFun t := t ⟨v, self_mem_carry G U v⟩
  left_inv _ := rfl
  right_inv t := by
    funext w
    obtain ⟨w, hw⟩ := w
    obtain rfl := eq_of_mem_carry_of_notMem G U h hw
    rfl

variable (G U α) in
/-- **The lifted response function on `G`**: it reads the values its exo-parents need from
its parents, answers, and passes the values it carries on. -/
noncomputable def liftA4 (v : V) (f : Resp (exo G U) α v) : Resp G (embedTypes G U α) v :=
  fun pa => outVal G U pa (f fun w => readPa G U pa (mem_needs_of_exo_parent G U w.2))

/-- **Every carried value is the potential response.** -/
theorem eval_liftA4 (r : Profile (exo G U) α) {x : Interv α} (hx : ∀ u ∈ U, x u = none) :
    ∀ v, ∀ w (hw : w ∈ carry G U v),
      eval (fun w => liftA4 G U α w (r w)) (mapI U (eA4 G U α) x) v ⟨w, hw⟩ = eval r x w := by
  intro v
  obtain ⟨n, hn⟩ : ∃ n, G.rank v = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing v with
  | _ n ih =>
    intro w hw
    have hnone : ∀ (hv : x v = none), mapI U (eA4 G U α) x v = none := fun hv => by
      unfold mapI
      split_ifs
      · rfl
      · rw [hv]
        rfl
    by_cases hvx : ∃ a, x v = some a
    · obtain ⟨a, ha⟩ := hvx
      have hv : v ∉ U := fun hv => by rw [hx v hv] at ha; exact absurd ha (by simp)
      obtain rfl := eq_of_mem_carry_of_notMem G U hv hw
      rw [eval_of_some _ (show mapI U (eA4 G U α) x w = some (eA4 G U α w hv a) by
        simp [mapI, hv, ha]), eval_of_some r ha]
      rfl
    · have hv : x v = none := by
        cases h : x v with
        | none => rfl
        | some a => exact absurd ⟨a, h⟩ hvx
      rw [eval_of_none _ (hnone hv)]
      have hread : ∀ {z : V} (hz : z ∈ needs G U v),
          readPa G U (fun p => eval (fun w => liftA4 G U α w (r w)) (mapI U (eA4 G U α) x) p.1)
            hz = eval r x z := fun hz =>
        ih _ (hn ▸ rank_src_lt G U hz) _ rfl _ (mem_carry_src G U hz)
      simp only [liftA4, outVal]
      split_ifs with hwv
      · subst hwv
        rw [eval_of_none r hv]
        exact congrArg (r w) (funext fun z => hread _)
      · exact hread _

/-- **A4\*: the embedding into `G` is a pointwise simulation.** -/
theorem simA4 : Sim (exo G U) G U (eA4 G U α) (liftA4 G U α) := by
  intro r x hx v hv
  funext w
  obtain ⟨w, hw⟩ := w
  obtain rfl := eq_of_mem_carry_of_notMem G U hv hw
  exact eval_liftA4 r hx w w hw

end A4

/-! ## Every latent DAG -/

variable {q : SQuery V}

/-- **Identifiability on `exo G U` gives identifiability on `G`** (A8\*). -/
theorem ctfIdentifiable_of_exo (hq : q.Observed U) (β : V → Type) [∀ v, Fintype (β v)]
    [∀ v, DecidableEq (β v)] (h : CtfIdentifiable (exo G U) U (respTypes G U β) q) :
    CtfIdentifiable G U β q :=
  ctfIdentifiable_of_sim simA8 hq h

/-- **Identifiability on `G` gives identifiability on `exo G U`** (A4\*). -/
theorem ctfIdentifiable_exo_of (hq : q.Observed U) (β : V → Type) [∀ v, Fintype (β v)]
    [∀ v, DecidableEq (β v)] (h : CtfIdentifiable G U (embedTypes G U β) q) :
    CtfIdentifiable (exo G U) U β q :=
  ctfIdentifiable_of_sim simA4 hq h

/-- **The check decides identifiability from P\* on every latent DAG**: run on the
exogenous form, it passes exactly when the query is identifiable on `G` for every finite
set of values. -/
theorem ctfCheck_iff_exo (hq : q.Observed U) :
    ctfCheck (exo G U) U q = true ↔
      ∀ (β : V → Type) [∀ v, Fintype (β v)] [∀ v, DecidableEq (β v)],
        CtfIdentifiable G U β q := by
  constructor
  · intro h β _ _
    exact ctfIdentifiable_of_exo hq β (ctfCheck_sound (exo_root G U) hq h _)
  · intro h
    refine (ctfCheck_iff (exo_root G U) hq).mpr fun β _ _ => ?_
    exact ctfIdentifiable_exo_of hq β (h _)

end PearlDoCalculus.Ctf
