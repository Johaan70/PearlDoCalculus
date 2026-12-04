/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.Ctf.SeedModel
public import PearlDoCalculus.Ctf.Query

/-!
# Transfer of identifiability along a pointwise simulation (phase 4, unit M2)

A *pointwise simulation* of the models on `(G, α)` by models on `(G', α')`, with the same
latents `U`, is given by a map of response functions `liftR` at each vertex and bijections
`e` of the observed value types, such that in every unit and under every intervention on
observed vertices each observed vertex takes the image of its value (`Sim`). The lifted
model draws each response function from the original law and maps it (`liftM`, a seed
model).

Then the lifted models have the same probabilities of observed queries and of
single-world events (`pr_liftM`, `holds_lift_inst`, `holds_lift_world`), they agree on P\*
when the originals do (`agree_liftM`), their observed law is positive when the original's
is (`marginal_liftM_ne_zero`), and so **identifiability on `G'` gives identifiability on
`G`** (`ctfIdentifiable_of_sim`).

**Main results.** `mapI`, `Sim`, `liftM`, `pr_liftM`, `holds_lift_inst`,
`holds_lift_world`, `agree_liftM`, `marginal_liftM_ne_zero`, `ctfIdentifiable_of_sim`.
-/

@[expose] public section

open PearlDoCalculus DAG DAG.CausalModel DoCalculus
open scoped ENNReal

namespace PearlDoCalculus.Ctf

variable {V : Type} [DecidableEq V] [Fintype V] {G G' : DAG V} {U : Finset V}
  {α α' : V → Type}

/-- An intervention on observed vertices, mapped by the bijections of the observed values
(latents are never set). -/
def mapI (U : Finset V) (e : ∀ v, v ∉ U → (α v ≃ α' v)) (x : Interv α) : Interv α' :=
  fun v => if h : v ∈ U then none else (x v).map (e v h)

/-- **A pointwise simulation**: the lifted unit gives every observed vertex the image of its
value, under every intervention on observed vertices. -/
def Sim (G G' : DAG V) (U : Finset V) (e : ∀ v, v ∉ U → (α v ≃ α' v))
    (liftR : ∀ v, Resp G α v → Resp G' α' v) : Prop :=
  ∀ (r : Profile G α) (x : Interv α), (∀ u ∈ U, x u = none) → ∀ v (h : v ∉ U),
    eval (fun w => liftR w (r w)) (mapI U e x) v = e v h (eval r x v)

variable [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)] [∀ v, Fintype (α' v)]
  [∀ v, DecidableEq (α' v)]

/-- **The lifted model**: the response function of `v` is the image of one drawn from `M`. -/
noncomputable def liftM (liftR : ∀ v, Resp G α v → Resp G' α' v) (M : SCM G α) : SCM G' α' :=
  seedSCM (fun v => M.resp v) liftR

open Classical in
theorem pr_liftM (liftR : ∀ v, Resp G α v → Resp G' α' v) (M : SCM G α)
    (E : Profile G' α' → Prop) :
    pr (liftM liftR M) E = pr M (fun r => E (fun w => liftR w (r w))) := by
  rw [liftM, pr_seedSCM, pr_eq_sum]
  rfl

variable {e : ∀ v, v ∉ U → (α v ≃ α' v)} {liftR : ∀ v, Resp G α v → Resp G' α' v}

omit [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)] [∀ v, Fintype (α' v)]
  [∀ v, DecidableEq (α' v)] in
/-- **Observed queries hold in the lifted unit exactly when they hold in the unit.** -/
theorem holds_lift_inst (hS : Sim G G' U e liftR) {q : SQuery V} (hq : q.Observed U)
    (ι : Interp q α) (ι' : Interp q α') (hι : ∀ v (h : v ∉ U) n, ι'.val v n = e v h (ι.val v n))
    (r : Profile G α) :
    Holds (fun w => liftR w (r w)) (q.inst ι') ↔ Holds r (q.inst ι) := by
  rw [holds_inst_iff, holds_inst_iff]
  refine forall₂_congr fun a ha => ?_
  have hx : instSub ι'.val a.sub = mapI U e (instSub ι.val a.sub) := by
    funext v
    unfold mapI instSub
    split_ifs with h
    · rw [(hq a ha).2 v h]
      rfl
    · cases a.sub v with
      | none => rfl
      | some n => simp [hι v h]
  have hav := (hq a ha).1
  rw [hx, hS r _ (fun u hu => by simp [instSub, (hq a ha).2 u hu]) a.v hav, hι a.v hav]
  exact (e a.v hav).injective.eq_iff

/-- The image of an assignment of observed vertices. -/
def mapA (e : ∀ v, v ∉ U → (α v ≃ α' v)) {S : Finset V} (hS : S ⊆ Uᶜ)
    (a : Assignment (α := α) S) : Assignment (α := α') S :=
  fun v => e v.1 (Finset.mem_compl.mp (hS v.2)) (a v)

/-- The preimage of an assignment of observed vertices. -/
def unmapA (e : ∀ v, v ∉ U → (α v ≃ α' v)) {S : Finset V} (hS : S ⊆ Uᶜ)
    (a : Assignment (α := α') S) : Assignment (α := α) S :=
  fun v => (e v.1 (Finset.mem_compl.mp (hS v.2))).symm (a v)

omit [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)]
  [∀ v, Fintype (α' v)] [∀ v, DecidableEq (α' v)] in
theorem mapA_unmapA {S : Finset V} (hS : S ⊆ Uᶜ) (a : Assignment (α := α') S) :
    mapA e hS (unmapA e hS a) = a := by
  funext v
  simp [mapA, unmapA]

omit [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)] [∀ v, Fintype (α' v)]
  [∀ v, DecidableEq (α' v)] in
/-- **Single-world events hold in the lifted unit exactly when they hold in the unit.** -/
theorem holds_lift_world (hS : Sim G G' U e liftR) {X : Finset V} (hX : X ⊆ Uᶜ)
    (x : Assignment (α := α) X) (y : Assignment (α := α) Uᶜ) (r : Profile G α) :
    Holds (fun w => liftR w (r w)) (world (mapA e hX x) (mapA e subset_rfl y)) ↔
      Holds r (world x y) := by
  have hx : ofAssign (mapA e hX x) = mapI U e (ofAssign x) := by
    funext v
    unfold mapI ofAssign mapA
    by_cases hvU : v ∈ U
    · rw [dif_pos hvU, dif_neg (fun hv => Finset.mem_compl.mp (hX hv) hvU)]
    · rw [dif_neg hvU]
      by_cases hvX : v ∈ X
      · rw [dif_pos hvX, dif_pos hvX]
        rfl
      · rw [dif_neg hvX, dif_neg hvX]
        rfl
  rw [holds_world_iff, holds_world_iff, hx]
  constructor
  · intro h
    funext v
    have := congrFun h v
    simp only [Assignment.restrict, evalAll, mapA] at this
    rw [hS r _ (fun u hu => by
      have : u ∉ X := fun hu' => Finset.mem_compl.mp (hX hu') hu
      simp [ofAssign, this])
      v.1 (Finset.mem_compl.mp v.2)] at this
    exact (e _ _).injective this
  · intro h
    funext v
    have := congrFun h v
    simp only [Assignment.restrict, evalAll, mapA] at this ⊢
    rw [hS r _ (fun u hu => by
      have : u ∉ X := fun hu' => Finset.mem_compl.mp (hX hu') hu
      simp [ofAssign, this])
      v.1 (Finset.mem_compl.mp v.2), this]

theorem prob_lift_world (hS : Sim G G' U e liftR) (M : SCM G α) {X : Finset V} (hX : X ⊆ Uᶜ)
    (x : Assignment (α := α) X) (y : Assignment (α := α) Uᶜ) :
    prob (liftM liftR M) (world (mapA e hX x) (mapA e subset_rfl y)) = prob M (world x y) := by
  rw [prob_eq_pr, pr_liftM, prob_eq_pr]
  exact pr_congr M fun r => holds_lift_world hS hX x y r

/-- **The lifted models agree on P\*** when the originals do. -/
theorem agree_liftM (hS : Sim G G' U e liftR) {M₁ M₂ : SCM G α} (hA : AgreeStar U M₁ M₂) :
    AgreeStar U (liftM liftR M₁) (liftM liftR M₂) := by
  intro X hX x'
  ext y'
  rw [← mapA_unmapA hX x', ← mapA_unmapA (e := e) subset_rfl y', marginal_eq_prob_world,
    marginal_eq_prob_world, prob_lift_world hS M₁, prob_lift_world hS M₂,
    ← marginal_eq_prob_world, ← marginal_eq_prob_world, hA X hX]

/-- **The lifted model has a positive observed law** when the original has. -/
theorem marginal_liftM_ne_zero (hS : Sim G G' U e liftR) {M : SCM G α}
    (hpos : ∀ a, M.toCM.marginal Uᶜ a ≠ 0) (a' : Assignment (α := α') Uᶜ) :
    (liftM liftR M).toCM.marginal Uᶜ a' ≠ 0 := by
  let x₀ : Assignment (α := α) (∅ : Finset V) := fun v => absurd v.2 (Finset.notMem_empty _)
  have hx : mapA e (Finset.empty_subset _) x₀ = fun v => absurd v.2 (Finset.notMem_empty _) :=
    funext fun v => absurd v.2 (Finset.notMem_empty _)
  rw [← mapA_unmapA (e := e) subset_rfl a',
    marginal_eq_doModel_empty _ _ (mapA e (Finset.empty_subset _) x₀), marginal_eq_prob_world,
    prob_lift_world hS M, ← marginal_eq_prob_world, ← marginal_eq_doModel_empty]
  exact hpos _

/-- **Identifiability transfers back along a pointwise simulation.** -/
theorem ctfIdentifiable_of_sim (hS : Sim G G' U e liftR) {q : SQuery V} (hq : q.Observed U)
    (h : CtfIdentifiable G' U α' q) : CtfIdentifiable G U α q := by
  classical
  intro ι M₁ M₂ hA hpos
  have hne : ∀ v, Nonempty (α' v) := (liftM liftR M₁).nonempty
  let ι' : Interp q α' :=
    { val := fun v n => if h : v ∈ U then Classical.arbitrary _ else e v h (ι.val v n)
      inj := fun v a ha b hb hab => by
        by_cases hv : v ∈ U
        · obtain ⟨c, hc, hc'⟩ := ha
          rcases hc' with ⟨rfl, -⟩ | hs
          · exact absurd hv (hq c hc).1
          · rw [(hq c hc).2 v hv] at hs
            exact absurd hs (by simp)
        · simp only [dif_neg hv] at hab
          exact ι.inj v ha hb ((e v hv).injective hab) }
  have hι : ∀ v (h : v ∉ U) n, ι'.val v n = e v h (ι.val v n) := fun v h n => dif_neg h
  have := h ι' (liftM liftR M₁) (liftM liftR M₂) (agree_liftM hS hA)
    (marginal_liftM_ne_zero hS hpos)
  rw [prob_eq_pr, prob_eq_pr, pr_liftM, pr_liftM] at this
  rw [prob_eq_pr, prob_eq_pr, ← pr_congr M₁ (fun r => holds_lift_inst hS hq ι ι' hι r),
    ← pr_congr M₂ (fun r => holds_lift_inst hS hq ι ι' hι r)]
  exact this

end PearlDoCalculus.Ctf
