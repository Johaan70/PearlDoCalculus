/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.ADMG.Embed

/-!
# The representation on the exogenous form (A8)

Every model on `G`, whose latents may have parents, is represented by a model on the
exogenous form `exo G U`, whose latents are roots, with the same observed law and the same
laws under interventions on observed sets (`docs/design-phase3b.md`, item 3). This is the
forward projection lemma, the mirror of A4 (`ADMG/Embed`): with it, the statements about
laws proved for root latents hold for every model.

**The construction.** A latent `u` becomes the noise of a *response function* from the
values of its parents in `G` to a value of `u`. The value type at `v` is
`respTypes G U α v = RIn G U α v → α v`, where `RIn G U α v` holds the values of the
parents of `v` if `v` is latent, and nothing if `v` is observed: its index type is
`{w // w ∈ G.parents v ∧ v ∈ U}`. So an observed value is a function from a one-point
type (`emptyArg`), in bijection with `α v` through `wrapV`, and one recursion evaluates
latents and observed vertices alike (`evalL`): the value of `v` is its response function at
the values of its parents. The law of a response function is `respLaw`: independent draws
from the kernel of `u`, one for each parent configuration (`PMF.ofFintype` of a product).
The represented model `represent U M` gives a latent this law, and an observed `c` the
kernel of `M` at the values of its parents in `G`, which it evaluates from its parents in
`exo G U` (a set closed under the parents of its latents, `PaClosed`, `paClosed_exoParents`).

**Why the laws agree.** Evaluating every vertex (`evalAll`) maps the joint of
`represent U M` to the joint of `M` (`fullJoint_represent`). The fibre of `t` is the set of
assignments whose response functions give `t v` at the arguments read from `t`
(`evalAll_eq_iff`), a condition on each vertex separately. So the sum over the fibre is a
product over the vertices (`Fintype.prod_sum`): an observed vertex has one admissible value,
and a latent `u` the mass `M.kernel u π (t u)` of the response functions with the value
`t u` at its argument `π` (`sum_respLaw`). The same holds under `do(X = x)` for observed
`X` (`fullJoint_do_represent`), and the observed marginals follow (`marginal_represent`,
`marginal_do_represent`, `exo_represent`).

**Finite types.** `respLaw` is a finite product, which needs the finite value types that
every `CausalModel` has (the field `fin`). For countably infinite types the statement is
false (`docs/results.md`, phase 3b).

**Main results.** `RIn`, `respTypes`, `wrapV`, `wrapR`, `emptyArg`, `evalL`, `evalAll`,
`respLaw`, `represent`, `evalAll_eq_iff`, `sum_respLaw`, `map_evalAll_eq`,
`fullJoint_represent`, `fullJoint_do_represent`, `marginal_represent`,
`marginal_do_represent`, `exo_represent` (A8).
-/

@[expose] public section

open PearlDoCalculus DAG DAG.CausalModel DoCalculus Identification
open scoped ENNReal

namespace PearlDoCalculus.ADMG

variable {V : Type} [DecidableEq V] [Fintype V]

/-! ## Response functions -/

section types

variable (G : DAG V) (U : Finset V) (α : V → Type)

/-- **The arguments of a response function at `v`**: the values of the parents of `v` if
`v` is latent, and nothing if `v` is observed. -/
abbrev RIn (v : V) : Type := ∀ w : {w // w ∈ G.parents v ∧ v ∈ U}, α w.1

/-- **The value types of the representation**: a response function at every vertex. -/
abbrev respTypes (v : V) : Type := RIn G U α v → α v

end types

variable {G : DAG V} {U : Finset V} {α : V → Type}

variable (G U) in
/-- A value as a constant response function. -/
def wrapV {v : V} (a : α v) : respTypes G U α v := fun _ => a

variable (G U) in
/-- An assignment, as constant response functions. -/
def wrapR {S : Finset V} (a : Assignment (α := α) S) : Assignment (α := respTypes G U α) S :=
  fun v => wrapV G U (a v)

/-- The only argument of the response function of an observed vertex. -/
def emptyArg {c : V} (hc : c ∉ U) : RIn G U α c := fun w => absurd w.2.2 hc

theorem emptyArg_eq {c : V} (hc : c ∉ U) (π : RIn G U α c) : π = emptyArg hc :=
  funext fun w => absurd w.2.2 hc

/-- At an observed vertex, a response function is the constant one with its only value. -/
theorem eq_wrapV_iff {c : V} (hc : c ∉ U) (r : respTypes G U α c) (a : α c) :
    r = wrapV G U a ↔ r (emptyArg hc) = a := by
  constructor
  · rintro rfl
    rfl
  · intro e
    funext π
    rw [emptyArg_eq hc π]
    exact e

/-- The pushforward by `wrapV` at an observed vertex. -/
theorem map_wrapV_apply {c : V} (hc : c ∉ U) (p : PMF (α c)) (r : respTypes G U α c) :
    (p.map (wrapV G U)) r = p (r (emptyArg hc)) := by
  rw [PMF.map_apply, tsum_eq_single (r (emptyArg hc))]
  · rw [if_pos ((eq_wrapV_iff hc r _).mpr rfl)]
  · intro a ha
    rw [if_neg]
    intro e
    exact ha ((eq_wrapV_iff hc r a).mp e).symm

/-! ## Evaluating response functions -/

/-- A set closed under the parents of its latents. -/
def PaClosed (G : DAG V) (U T : Finset V) : Prop :=
  ∀ v ∈ T, v ∈ U → ∀ w ∈ G.parents v, w ∈ T

theorem paClosed_univ : PaClosed G U Finset.univ := fun _ _ _ _ _ => Finset.mem_univ _

/-- **The parents of `c` in `exo G U` are closed under the parents of their latents**: a
latent that reaches `c` through latents passes its parents on. -/
theorem paClosed_exoParents (c : V) : PaClosed G U ((exo G U).parents c) := by
  intro a ha haU w hw
  obtain ⟨hcU, hca⟩ := mem_parents.mp ha
  obtain ⟨b, hab, hbc⟩ := mem_latReach.mp hca
  exact mem_parents.mpr ⟨hcU, mem_latReach.mpr ⟨a, mem_parents.mp hw,
    Relation.ReflTransGen.head ⟨haU, hab⟩ hbc⟩⟩

/-- A parent in `G` of an observed vertex is a parent in `exo G U`. -/
theorem mem_exoParents_of_parent {c p : V} (hc : c ∉ U) (hp : p ∈ G.parents c) :
    p ∈ (exo G U).parents c :=
  mem_parents.mpr ⟨hc, mem_latReach.mpr ⟨c, mem_parents.mp hp, .refl⟩⟩

/-- **The evaluation of response functions** on a closed set: the value of `v` is its
response function at the values of its parents (none, if `v` is observed). -/
def evalL {T : Finset V} (hT : PaClosed G U T) (s : Assignment (α := respTypes G U α) T)
    (v : V) (hv : v ∈ T) : α v :=
  s ⟨v, hv⟩ (fun w => evalL hT s w.1 (hT v hv w.2.2 w.1 w.2.1))
termination_by G.rank v
decreasing_by exact G.rank_strict_mono _ _ (mem_parents.mp w.2.1)

/-- **The evaluation does not depend on the vertices outside a smaller closed set.** -/
theorem evalL_restrict {T T' : Finset V} (hT : PaClosed G U T) (hT' : PaClosed G U T')
    (h : T' ⊆ T) (s : Assignment (α := respTypes G U α) T) (v : V) (hv : v ∈ T') :
    evalL hT' (s.restrict h) v hv = evalL hT s v (h hv) := by
  obtain ⟨n, hn⟩ : ∃ n, G.rank v = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing v with
  | _ n ih =>
    rw [evalL, evalL]
    exact congrArg (s ⟨v, h hv⟩) (funext fun w =>
      ih _ (hn ▸ G.rank_strict_mono _ _ (mem_parents.mp w.2.1)) w.1 _ rfl)

/-- **The evaluation of every vertex.** -/
def evalAll (s : Assignment (α := respTypes G U α) Finset.univ) :
    Assignment (α := α) Finset.univ :=
  fun v => evalL paClosed_univ s v.1 v.2

theorem evalAll_apply (s : Assignment (α := respTypes G U α) Finset.univ)
    (v : {v // v ∈ (Finset.univ : Finset V)}) :
    evalAll s v = s v (fun w => evalAll s ⟨w.1, Finset.mem_univ _⟩) := by
  unfold evalAll
  rw [evalL]

/-- At an observed vertex the evaluation is the only value of its response function. -/
theorem evalAll_obs (s : Assignment (α := respTypes G U α) Finset.univ) {c : V} (hc : c ∉ U) :
    evalAll s ⟨c, Finset.mem_univ c⟩ = s ⟨c, Finset.mem_univ c⟩ (emptyArg hc) := by
  rw [evalAll_apply]
  exact congrArg (s ⟨c, Finset.mem_univ c⟩) (emptyArg_eq hc _)

/-- The arguments of the response function of `v`, read from an assignment. -/
def argOf (t : Assignment (α := α) Finset.univ) (v : V) : RIn G U α v :=
  fun w => t ⟨w.1, Finset.mem_univ _⟩

/-- **The fibre of the evaluation**: the response functions evaluate to `t` exactly when
each gives `t v` at the arguments read from `t`. -/
theorem evalAll_eq_iff (s : Assignment (α := respTypes G U α) Finset.univ)
    (t : Assignment (α := α) Finset.univ) :
    evalAll s = t ↔ ∀ v, s v (argOf t v.1) = t v := by
  constructor
  · rintro rfl v
    exact (evalAll_apply s v).symm
  · intro h
    funext v
    obtain ⟨v, hv⟩ := v
    obtain ⟨n, hn⟩ : ∃ n, G.rank v = n := ⟨_, rfl⟩
    induction n using Nat.strong_induction_on generalizing v with
    | _ n ih =>
      rw [evalAll_apply]
      have e : (fun w : {w // w ∈ G.parents v ∧ v ∈ U} => evalAll s ⟨w.1, Finset.mem_univ _⟩) =
          argOf t v := funext fun w =>
        ih _ (hn ▸ G.rank_strict_mono _ _ (mem_parents.mp w.2.1)) w.1 (Finset.mem_univ _) rfl
      rw [e]
      exact h ⟨v, hv⟩

/-! ## The law of a response function -/

variable [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)]

/-- The assignments of response functions are finite. -/
instance fintypeRespAssign :
    Fintype (Assignment (α := respTypes G U α) (Finset.univ : Finset V)) :=
  inferInstanceAs (Fintype (∀ v : {v // v ∈ (Finset.univ : Finset V)}, respTypes G U α v.1))

variable (G U) in
/-- The parent values of a latent, from the arguments of its response function. -/
def toPa {u : V} (hu : u ∈ U) (π : RIn G U α u) : ∀ w : {w // w ∈ G.parents u}, α w.1 :=
  fun w => π ⟨w.1, w.2, hu⟩

/-- **The law of the response function of a latent**: independent draws from its kernel,
one for each configuration of its parents. -/
noncomputable def respLaw (M : G.CausalModel α) {u : V} (hu : u ∈ U) :
    PMF (respTypes G U α u) :=
  PMF.ofFintype (fun ε => ∏ π, M.kernel u (toPa G U hu π) (ε π)) <|
    (Fintype.prod_sum fun π (a : α u) => M.kernel u (toPa G U hu π) a).symm.trans
      (Finset.prod_eq_one fun _ _ => (tsum_fintype _).symm.trans (PMF.tsum_coe _))

theorem respLaw_apply (M : G.CausalModel α) {u : V} (hu : u ∈ U) (ε : respTypes G U α u) :
    respLaw M hu ε = ∏ π, M.kernel u (toPa G U hu π) (ε π) := rfl

/-- **One coordinate of the response function** has the law of the kernel there. -/
theorem sum_respLaw (M : G.CausalModel α) {u : V} (hu : u ∈ U) (π₀ : RIn G U α u) (b : α u) :
    ∑ r : respTypes G U α u, (if r π₀ = b then respLaw M hu r else 0) =
      M.kernel u (toPa G U hu π₀) b := by
  set F : ∀ _ : RIn G U α u, α u → ℝ≥0∞ := fun π a =>
    if π = π₀ then (if a = b then M.kernel u (toPa G U hu π) a else 0)
    else M.kernel u (toPa G U hu π) a
  have hterm : ∀ r : respTypes G U α u,
      (if r π₀ = b then respLaw M hu r else 0) = ∏ π, F π (r π) := by
    intro r
    rw [respLaw_apply]
    split_ifs with h
    · refine Finset.prod_congr rfl fun π _ => ?_
      simp only [F]
      split_ifs with h1 h2
      · rfl
      · exact absurd (h1 ▸ h) h2
      · rfl
    · refine (Finset.prod_eq_zero (Finset.mem_univ π₀) ?_).symm
      simp only [F, if_pos, if_neg h]
  refine (Finset.sum_congr rfl fun r _ => hterm r).trans
    ((Fintype.prod_sum F).symm.trans ?_)
  rw [Finset.prod_eq_single π₀]
  · simp only [F, if_pos]
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
  · intro π _ hπ
    simp only [F, if_neg hπ]
    exact (tsum_fintype _).symm.trans (PMF.tsum_coe _)
  · intro h
    exact absurd (Finset.mem_univ _) h

/-! ## The represented model -/

variable (U) in
/-- **The representation of `M` on `exo G U`**: a latent draws its response function from
`respLaw`; an observed `c` evaluates the values of its parents in `G` from its parents in
`exo G U`, and draws from the kernel of `M` there. -/
noncomputable def represent (M : G.CausalModel α) : (exo G U).CausalModel (respTypes G U α) where
  fin := fun _ => inferInstance
  deq := fun _ => inferInstance
  kernel := fun c pa =>
    if hc : c ∈ U then respLaw M hc
    else (M.kernel c fun p => evalL (paClosed_exoParents c) pa p.1
      (mem_exoParents_of_parent hc p.2)).map (wrapV G U)

/-- The kernel factor of a latent in the representation is the law of its response
function. -/
theorem kfac_represent_lat (M : G.CausalModel α)
    (s : Assignment (α := respTypes G U α) Finset.univ) {u : V} (hu : u ∈ U) :
    kfac (represent U M) Finset.univ s u = respLaw M hu (s ⟨u, Finset.mem_univ u⟩) := by
  rw [kfac_univ]
  simp only [represent, dif_pos hu]

/-- **The kernel factor of an observed vertex in the representation** is its kernel factor
in `M` at the evaluated values. -/
theorem kfac_represent_obs (M : G.CausalModel α)
    (s : Assignment (α := respTypes G U α) Finset.univ) {c : V} (hc : c ∉ U) :
    kfac (represent U M) Finset.univ s c = kfac M Finset.univ (evalAll s) c := by
  rw [kfac_univ, kfac_univ]
  simp only [represent, dif_neg hc]
  rw [map_wrapV_apply hc]
  exact congrArg₂ (fun A B => M.kernel c A B)
    (funext fun p => evalL_restrict paClosed_univ (paClosed_exoParents c)
      (Finset.subset_univ _) s p.1 _)
    (evalAll_obs s hc).symm

/-! ## The joints -/

/-- The sum over the response functions with the evaluation `t`. -/
theorem map_evalAll_apply (P : PMF (Assignment (α := respTypes G U α) Finset.univ))
    (t : Assignment (α := α) Finset.univ) :
    (P.map evalAll) t = ∑ s, if ∀ v, s v (argOf t v.1) = t v then P s else 0 := by
  rw [PMF.map_apply, tsum_fintype]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h : ∀ v, s v (argOf t v.1) = t v
  · rw [if_pos ((evalAll_eq_iff s t).mpr h).symm, if_pos h]
  · rw [if_neg fun e => h ((evalAll_eq_iff s t).mp e.symm), if_neg h]

/-- **The evaluation maps a product of kernel factors to a product of kernel factors**, when
the observed factors agree at the evaluated values and the latent factors are the laws of
the response functions on one side and the kernels on the other. -/
theorem map_evalAll_eq (M : G.CausalModel α)
    {P : PMF (Assignment (α := respTypes G U α) Finset.univ)}
    {Q : PMF (Assignment (α := α) Finset.univ)}
    (kP : Assignment (α := respTypes G U α) Finset.univ → V → ℝ≥0∞)
    (kQ : Assignment (α := α) Finset.univ → V → ℝ≥0∞)
    (hP : ∀ s, P s = ∏ v, kP s v) (hQ : ∀ t, Q t = ∏ v, kQ t v)
    (hobs : ∀ s v, v ∉ U → kP s v = kQ (evalAll s) v)
    (hlat : ∀ s v (hv : v ∈ U), kP s v = respLaw M hv (s ⟨v, Finset.mem_univ v⟩))
    (hlatQ : ∀ t v (hv : v ∈ U),
      kQ t v = M.kernel v (toPa G U hv (argOf t v)) (t ⟨v, Finset.mem_univ v⟩)) :
    P.map evalAll = Q := by
  ext t
  set F : ∀ v : {v // v ∈ (Finset.univ : Finset V)}, respTypes G U α v.1 → ℝ≥0∞ :=
    fun v r => if r (argOf t v.1) = t v then
      (if hv : v.1 ∈ U then respLaw M hv r else kQ t v.1) else 0
  have hterm : ∀ s, (if ∀ v, s v (argOf t v.1) = t v then P s else 0) = ∏ v, F v (s v) := by
    intro s
    simp only [F]
    rw [Fintype.prod_ite_zero]
    split_ifs with h
    · have ht := (evalAll_eq_iff s t).mpr h
      rw [hP s, ← Finset.prod_coe_sort Finset.univ]
      refine Finset.prod_congr rfl fun v _ => ?_
      by_cases hv : v.1 ∈ U
      · rw [dif_pos hv, hlat s v.1 hv]
      · rw [dif_neg hv, hobs s v.1 hv, ht]
    · rfl
  rw [map_evalAll_apply, hQ, Finset.sum_congr rfl fun s _ => hterm s]
  refine (Fintype.prod_sum F).symm.trans ?_
  rw [← Finset.prod_coe_sort Finset.univ (kQ t)]
  refine Finset.prod_congr rfl fun v _ => ?_
  by_cases hv : v.1 ∈ U
  · simp only [F, dif_pos hv]
    exact (sum_respLaw M hv _ _).trans (hlatQ t v.1 hv).symm
  · simp only [F, dif_neg hv]
    rw [Finset.sum_eq_single (wrapV G U (t v))]
    · exact if_pos rfl
    · intro r _ hr
      rw [if_neg]
      intro e
      rw [emptyArg_eq hv (argOf t v.1)] at e
      exact hr ((eq_wrapV_iff hv r _).mpr e)
    · intro h
      exact absurd (Finset.mem_univ _) h

/-- **A8, the joint**: evaluating the response functions maps the joint of the
representation to the joint of `M`. -/
theorem fullJoint_represent (M : G.CausalModel α) :
    (represent U M).fullJoint.map evalAll = M.fullJoint :=
  map_evalAll_eq M _ _ (fullJoint_apply_prod _) (fullJoint_apply_prod _)
    (fun s _ hv => kfac_represent_obs M s hv) (fun s _ hv => kfac_represent_lat M s hv)
    (fun t v _ => kfac_univ M t v)

/-- **A8, under an intervention** on an observed set `X`. -/
theorem fullJoint_do_represent (M : G.CausalModel α) {X : Finset V} (hX : X ⊆ Uᶜ)
    (x : Assignment (α := α) X) :
    (doModel (represent U M) X (wrapR G U x)).fullJoint.map evalAll =
      (doModel M X x).fullJoint := by
  have hXU : ∀ v ∈ U, v ∉ X := fun v hv hvX => Finset.mem_compl.mp (hX hvX) hv
  refine map_evalAll_eq M _ _ (fullJoint_apply_prod _) (fullJoint_apply_prod _)
    (fun s v hvU => ?_) (fun s v hv => ?_) (fun t v hv => ?_)
  · rw [kfac_doModel, kfac_doModel]
    by_cases hvX : v ∈ X
    · rw [dif_pos hvX, dif_pos hvX]
      have e : s ⟨v, Finset.mem_univ v⟩ = wrapR G U x ⟨v, hvX⟩ ↔
          evalAll s ⟨v, Finset.mem_univ v⟩ = x ⟨v, hvX⟩ := by
        rw [evalAll_obs s hvU]
        exact eq_wrapV_iff hvU _ _
      by_cases h : evalAll s ⟨v, Finset.mem_univ v⟩ = x ⟨v, hvX⟩
      · rw [if_pos (e.mpr h), if_pos h]
      · rw [if_neg (mt e.mp h), if_neg h]
    · rw [dif_neg hvX, dif_neg hvX]
      exact kfac_represent_obs M s hvU
  · rw [kfac_doModel, dif_neg (hXU v hv)]
    exact kfac_represent_lat M s hv
  · rw [kfac_doModel, dif_neg (hXU v hv)]
    exact kfac_univ M t v

omit [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)] in
/-- An assignment of observed vertices, read from constant response functions. -/
def unwrapR {S : Finset V} (hS : S ⊆ Uᶜ) (b : Assignment (α := respTypes G U α) S) :
    Assignment (α := α) S :=
  fun v => b v (emptyArg (Finset.mem_compl.mp (hS v.2)))

omit [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)] in
theorem wrapR_unwrapR {S : Finset V} (hS : S ⊆ Uᶜ) (b : Assignment (α := respTypes G U α) S) :
    wrapR G U (unwrapR hS b) = b :=
  funext fun v => ((eq_wrapV_iff (Finset.mem_compl.mp (hS v.2)) (b v) _).mpr rfl).symm

omit [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)] in
/-- On an observed set the evaluation reads the constant response functions. -/
theorem restrict_evalAll {S : Finset V} (hS : S ⊆ Uᶜ)
    (s : Assignment (α := respTypes G U α) Finset.univ) :
    (evalAll s).restrict (Finset.subset_univ S) = unwrapR hS (s.restrict (Finset.subset_univ S)) :=
  funext fun v => evalAll_obs s (Finset.mem_compl.mp (hS v.2))

omit [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)] in
/-- Marginals on an observed set, from a joint and its evaluation. -/
theorem marginal_of_map_evalAll {S : Finset V} (hS : S ⊆ Uᶜ)
    (P : PMF (Assignment (α := respTypes G U α) Finset.univ)) :
    P.map (Assignment.restrict (Finset.subset_univ S)) =
      ((P.map evalAll).map (Assignment.restrict (Finset.subset_univ S))).map (wrapR G U) := by
  rw [PMF.map_comp, PMF.map_comp]
  congr 1
  funext s
  show s.restrict (Finset.subset_univ S) =
    wrapR G U ((evalAll s).restrict (Finset.subset_univ S))
  rw [restrict_evalAll hS, wrapR_unwrapR]

/-- **The observed marginals of the representation** are those of `M`, wrapped. -/
theorem marginal_represent (M : G.CausalModel α) {S : Finset V} (hS : S ⊆ Uᶜ) :
    (represent U M).marginal S = (M.marginal S).map (wrapR G U) := by
  unfold marginal
  rw [marginal_of_map_evalAll hS, fullJoint_represent]

/-- **The marginals of the representation under an intervention** on an observed set are
those of `M`, wrapped. -/
theorem marginal_do_represent (M : G.CausalModel α) {X S : Finset V} (hX : X ⊆ Uᶜ)
    (hS : S ⊆ Uᶜ) (x : Assignment (α := α) X) :
    (doModel (represent U M) X (wrapR G U x)).marginal S =
      ((doModel M X x).marginal S).map (wrapR G U) := by
  unfold marginal
  rw [marginal_of_map_evalAll hS, fullJoint_do_represent M hX x]

end PearlDoCalculus.ADMG

namespace PearlDoCalculus.ADMG

variable {V : Type} [DecidableEq V] [Fintype V] {G : DAG V} {U : Finset V} {α : V → Type}

/-- **A8, the forward projection lemma**: every model on `G` is represented on `exo G U`,
whose latents are roots, with the value types `respTypes G U α`, with the same marginals on
observed sets, with and without an intervention on an observed set (the mirror of
`exo_embed`). -/
theorem exo_represent (M : G.CausalModel α) :
    ∃ M' : (exo G U).CausalModel (respTypes G U α),
      (∀ (S : Finset V), S ⊆ Uᶜ → M'.marginal S = (M.marginal S).map (wrapR G U)) ∧
      ∀ (X : Finset V), X ⊆ Uᶜ → ∀ (x : Assignment (α := α) X) (S : Finset V), S ⊆ Uᶜ →
        (doModel M' X (wrapR G U x)).marginal S =
          ((doModel M X x).marginal S).map (wrapR G U) := by
  let _ := M.fin
  let _ := M.deq
  exact ⟨represent U M, fun _ hS => marginal_represent M hS,
    fun _ hX x _ hS => marginal_do_represent M hX hS x⟩

end PearlDoCalculus.ADMG
