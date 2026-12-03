/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.Nested.Kernel
public import PearlDoCalculus.ADMG.Projection
public import PearlDoCalculus.Identification.Identify
public import PearlDoCalculus.Identification.IdSound

/-!
# Fixing a latent-DAG law gives Tian's c-factors, one step

`docs/design-phase3.md`, item 4, part 1. A DAG `G` on `V` with latent vertices `U`, all of
them roots (the owner's decision 4), and its latent projection `A = proj G U` on the
observed vertices `{v // v ∉ U}`.

**Translation.** A full assignment of the observed vertices is an assignment of `Uᶜ`
(`toObs`, an `Equiv` whose two directions are `rfl` on values). An observed set `R` becomes
the set of vertices `latClose G U R`: `R` with the latents that point into it. The kernel of
a model is `obsK M`, the observed law read through `toObs`.

**Dictionary** (with root latents): `A.dir a b` is `G.edge a b` (`proj_dir`), and `A.bi a b`
says that `a ≠ b` have a common latent parent (`proj_bi`). A sum of `Q[latClose R]` over
observed coordinates is the sum of `Q_marg` (`sumOut_toObs`, `sumOut_Q_marg`), and a block
closed under common latent parents splits off (`Q_latClose_split`).

**The step** (`fixK_Q`): if `r` is fixable after `W`, fixing `r` in the kernel
`Q[latClose Wᶜ]` gives `Q[latClose (insert r W)ᶜ]`, for every positive law. The proof, with
`D` the district of `r` after `W` and `De` the strict descendants of `r` there:
* `De` avoids the Markov blanket, so summing it out first gives `Q[latClose (Wᶜ ∖ De)]`
  (`Q_marg`), in which `r` has no children;
* there the block `latClose D` splits off, and the rest does not depend on `x_r`;
* so both marginals of the fixing step are that rest times a factor of the block, `Q[D]`
  and `Σ_{x_r} Q[D] = Q[D ∖ {r}]` (`Q_marg` again, since `r` has no children in `D`);
* the rest cancels, and `Q[D ∖ {r}]` times the factor outside `D` is
  `Q[latClose (Wᶜ ∖ {r})]` (`Q_split_rel`).

**Main definitions.** `Nested.obsα`, `Nested.toObs`, `Nested.obsK`, `Nested.latClose`.

**Main results.** `Nested.proj_dir`, `Nested.proj_bi`, `Nested.sumOut_toObs`,
`Nested.Q_ne_zero`, `Nested.sumOut_Q_marg`, `Nested.Q_latClose_split`,
`Nested.obsK_eq_Q`, `Nested.fixK_Q`.
-/

@[expose] public section

open PearlDoCalculus PearlDoCalculus.DAG PearlDoCalculus.DAG.CausalModel
open Identification.CFactor
open scoped ENNReal

namespace PearlDoCalculus.Nested

variable {V : Type*} [DecidableEq V] [Fintype V] {α : V → Type*}

/-! ## Observed assignments and sets -/

/-- The value types of the observed vertices. -/
abbrev obsα (α : V → Type*) (U : Finset V) : {v // v ∉ U} → Type _ := fun o => α o.1

/-- **Full assignments of the projection's vertices are assignments of `Uᶜ`.** -/
def toObs (U : Finset V) :
    Assignment (α := obsα α U) (Finset.univ : Finset {v // v ∉ U}) ≃ Assignment (α := α) Uᶜ where
  toFun x v := x ⟨⟨v.1, Finset.mem_compl.mp v.2⟩, Finset.mem_univ _⟩
  invFun a o := a ⟨o.1.1, Finset.mem_compl.mpr o.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem toObs_apply (U : Finset V) (x : Assignment (α := obsα α U) Finset.univ)
    (v : {v // v ∈ Uᶜ}) :
    toObs U x v = x ⟨⟨v.1, Finset.mem_compl.mp v.2⟩, Finset.mem_univ _⟩ := rfl

/-- **The kernel of a model**: its observed law, read through `toObs`. -/
noncomputable def obsK {G : DAG V} (U : Finset V) (M : G.CausalModel α) :
    ADMG.Kern (obsα α U) :=
  fun x => M.marginal Uᶜ (toObs U x)

/-- **An observed set with the latents that point into it.** -/
def latClose (G : DAG V) (U : Finset V) (R : Finset {v // v ∉ U}) : Finset V :=
  R.map (Function.Embedding.subtype _) ∪ U.filter (fun u => ∃ r ∈ R, G.edge u r.1)

variable {G : DAG V} {U : Finset V}

theorem mem_latClose_obs {R : Finset {v // v ∉ U}} {v : V} (hv : v ∉ U) :
    v ∈ latClose G U R ↔ (⟨v, hv⟩ : {v // v ∉ U}) ∈ R := by
  unfold latClose
  simp only [Finset.mem_union, Finset.mem_map, Function.Embedding.coe_subtype,
    Finset.mem_filter]
  constructor
  · rintro (⟨o, ho, rfl⟩ | ⟨hu, _⟩)
    · exact ho
    · exact absurd hu hv
  · exact fun h => Or.inl ⟨_, h, rfl⟩

theorem mem_latClose_lat {R : Finset {v // v ∉ U}} {u : V} (hu : u ∈ U) :
    u ∈ latClose G U R ↔ ∃ r ∈ R, G.edge u r.1 := by
  unfold latClose
  simp only [Finset.mem_union, Finset.mem_map, Function.Embedding.coe_subtype,
    Finset.mem_filter]
  constructor
  · rintro (⟨o, _, rfl⟩ | ⟨_, h⟩)
    · exact absurd hu o.2
    · exact h
  · exact fun h => Or.inr ⟨hu, h⟩

theorem latClose_empty : latClose G U ∅ = ∅ := by
  ext v
  by_cases hv : v ∈ U
  · simp [mem_latClose_lat hv]
  · simp [mem_latClose_obs hv]

theorem latClose_mono {R R' : Finset {v // v ∉ U}} (h : R ⊆ R') :
    latClose G U R ⊆ latClose G U R' := by
  intro v hv
  by_cases hvU : v ∈ U
  · obtain ⟨s, hs, e⟩ := (mem_latClose_lat hvU).mp hv
    exact (mem_latClose_lat hvU).mpr ⟨s, h hs, e⟩
  · exact (mem_latClose_obs hvU).mpr (h ((mem_latClose_obs hvU).mp hv))

theorem latClose_inter_of_subset {R R' : Finset {v // v ∉ U}} (h : R' ⊆ R) :
    latClose G U R ∩ latClose G U R' = latClose G U R' :=
  Finset.inter_eq_right.mpr (latClose_mono h)

/-- With root latents, `latClose G U R` contains its latent parents. -/
theorem isLatClosed_latClose (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u) (R : Finset {v // v ∉ U}) :
    IsLatClosed G U (latClose G U R) := by
  intro v hv u hu e
  by_cases hvU : v ∈ U
  · exact absurd e (hroot v hvU u)
  · exact (mem_latClose_lat hu).mpr ⟨⟨v, hvU⟩, (mem_latClose_obs hvU).mp hv, e⟩

/-- **A block closed under common latent parents**: no latent edge into `latClose R`
crosses the boundary of `latClose D`. -/
theorem latClose_block (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u) {R D : Finset {v // v ∉ U}}
    (hbi : ∀ a ∈ D, ∀ b ∈ R, ∀ u ∈ U, G.edge u a.1 → G.edge u b.1 → b ∈ D) :
    ∀ u ∈ U, ∀ v ∈ latClose G U R, G.edge u v →
      (u ∈ latClose G U D ↔ v ∈ latClose G U D) := by
  intro u hu v hv e
  have hvU : v ∉ U := fun h => hroot v h u e
  rw [mem_latClose_lat hu, mem_latClose_obs hvU]
  rw [mem_latClose_obs hvU] at hv
  constructor
  · rintro ⟨d, hd, e'⟩
    exact hbi d hd _ hv u hu e' e
  · exact fun h => ⟨_, h, e⟩

/-- **An ancestral part**: if `R'` contains the parents in `R` of its members, then
`latClose R'` contains the parents in `latClose R` of its members. -/
theorem latClose_anc (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u) {R R' : Finset {v // v ∉ U}}
    (hanc : ∀ p ∈ R, ∀ v ∈ R', G.edge p.1 v.1 → p ∈ R') :
    ∀ v ∈ latClose G U R ∩ latClose G U R', ∀ p ∈ latClose G U R, G.edge p v →
      p ∈ latClose G U R' := by
  intro v hv p hp e
  have hvR' := (Finset.mem_inter.mp hv).2
  by_cases hvU : v ∈ U
  · exact absurd e (hroot v hvU p)
  rw [mem_latClose_obs hvU] at hvR'
  by_cases hpU : p ∈ U
  · exact (mem_latClose_lat hpU).mpr ⟨_, hvR', e⟩
  · rw [mem_latClose_obs hpU] at hp ⊢
    exact hanc _ hp _ hvR' e

theorem latClose_inter_eq {R D : Finset {v // v ∉ U}}
    (hbi : ∀ a ∈ D, ∀ b ∈ R, ∀ u ∈ U, G.edge u a.1 → G.edge u b.1 → b ∈ D) :
    latClose G U R ∩ latClose G U D = latClose G U (D ∩ R) := by
  ext v
  rw [Finset.mem_inter]
  by_cases hvU : v ∈ U
  · simp only [mem_latClose_lat hvU, Finset.mem_inter]
    constructor
    · rintro ⟨⟨s, hs, e⟩, ⟨d, hd, e'⟩⟩
      exact ⟨s, ⟨hbi d hd s hs v hvU e' e, hs⟩, e⟩
    · rintro ⟨t, ⟨htD, htR⟩, e⟩
      exact ⟨⟨t, htR, e⟩, ⟨t, htD, e⟩⟩
  · simp only [mem_latClose_obs hvU, Finset.mem_inter]
    tauto

theorem latClose_inter_compl_eq {R R1 D : Finset {v // v ∉ U}} (h1 : R1 ⊆ R)
    (h2 : ∀ o ∈ R, o ∉ R1 → o ∈ D) :
    latClose G U R1 ∩ (latClose G U D)ᶜ = latClose G U R ∩ (latClose G U D)ᶜ := by
  ext v
  simp only [Finset.mem_inter, Finset.mem_compl]
  by_cases hvU : v ∈ U
  · simp only [mem_latClose_lat hvU]
    constructor
    · rintro ⟨⟨s, hs, e⟩, hn⟩
      exact ⟨⟨s, h1 hs, e⟩, hn⟩
    · rintro ⟨⟨s, hs, e⟩, hn⟩
      refine ⟨⟨s, ?_, e⟩, hn⟩
      by_contra hs1
      exact hn ⟨s, h2 s hs hs1, e⟩
  · simp only [mem_latClose_obs hvU]
    constructor
    · rintro ⟨hs, hn⟩
      exact ⟨h1 hs, hn⟩
    · rintro ⟨hs, hn⟩
      refine ⟨?_, hn⟩
      by_contra hs1
      exact hn (h2 _ hs hs1)

/-! ## The projection with root latents -/

theorem mem_latReach_of_root (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u) {a c : V} :
    c ∈ ADMG.latReach G U a ↔ G.edge a c := by
  rw [ADMG.mem_latReach]
  constructor
  · rintro ⟨b, hab, hbc⟩
    rcases Relation.ReflTransGen.cases_head hbc with rfl | ⟨d, hbd, _⟩
    · exact hab
    · exact absurd hab (hroot b hbd.1 a)
  · exact fun h => ⟨c, h, .refl⟩

/-- With root latents, an arrow of the projection is an edge of `G`. -/
theorem proj_dir (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u) {a b : {v // v ∉ U}} :
    (ADMG.proj G U).dir a b ↔ G.edge a.1 b.1 :=
  mem_latReach_of_root hroot

/-- With root latents, an arc of the projection is a common latent parent. -/
theorem proj_bi (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u) {a b : {v // v ∉ U}} :
    (ADMG.proj G U).bi a b ↔ a ≠ b ∧ ∃ u ∈ U, G.edge u a.1 ∧ G.edge u b.1 := by
  show (a ≠ b ∧ ∃ u ∈ U, a.1 ∈ ADMG.latReach G U u ∧ b.1 ∈ ADMG.latReach G U u) ↔ _
  simp only [mem_latReach_of_root hroot]

/-! ## Sums of observed coordinates -/

/-- The assignments of an observed set `X`, as assignments of the same vertices of `V`. -/
def obsEquiv {X : Finset {v // v ∉ U}} {X' : Finset V} (hX' : X' ⊆ Uᶜ)
    (hmem : ∀ v (h : v ∉ U), v ∈ X' ↔ (⟨v, h⟩ : {v // v ∉ U}) ∈ X) :
    Assignment (α := obsα α U) X ≃ Assignment (α := α) X' where
  toFun y v := y ⟨⟨v.1, Finset.mem_compl.mp (hX' v.2)⟩, (hmem _ _).mp v.2⟩
  invFun y' o := y' ⟨o.1.1, (hmem _ o.1.2).mpr o.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem toObs_setOn {X : Finset {v // v ∉ U}} {X' : Finset V} (hX' : X' ⊆ Uᶜ)
    (hmem : ∀ v (h : v ∉ U), v ∈ X' ↔ (⟨v, h⟩ : {v // v ∉ U}) ∈ X)
    (x : Assignment (α := obsα α U) Finset.univ) (y : Assignment (α := obsα α U) X) :
    toObs U (ADMG.setOn x y) = updX U X' (toObs U x) (obsEquiv hX' hmem y) := by
  funext v
  rw [toObs_apply]
  unfold updX
  by_cases h : v.1 ∈ X'
  · rw [dif_pos h, ADMG.setOn_apply_mem _ _ _ ((hmem _ _).mp h)]
    rfl
  · rw [dif_neg h, ADMG.setOn_apply_notMem _ _ _ (fun h' => h ((hmem _ _).mpr h'))]
    rfl

/-- **Summing observed coordinates** of a function of the observed values is the sum over
the same vertices of `V`, written with `updX`, as in `Q_marg`. -/
theorem sumOut_toObs {X : Finset {v // v ∉ U}} {X' : Finset V} (hX' : X' ⊆ Uᶜ)
    (hmem : ∀ v (h : v ∉ U), v ∈ X' ↔ (⟨v, h⟩ : {v // v ∉ U}) ∈ X)
    (F : Assignment (α := α) Uᶜ → ℝ≥0∞) (x : Assignment (α := obsα α U) Finset.univ) :
    ADMG.sumOut X (fun z => F (toObs U z)) x =
      ∑' x' : Assignment (α := α) X', F (updX U X' (toObs U x) x') := by
  unfold ADMG.sumOut
  rw [← (obsEquiv hX' hmem).tsum_eq]
  exact tsum_congr fun y => by
    show F (toObs U (ADMG.setOn x y)) = _
    rw [toObs_setOn hX' hmem]

/-! ## Factors of observed sets -/

section factors

variable [∀ v, Nonempty (α v)]

/-- **Positivity passes to every factor** of a set that contains its latent parents. -/
theorem Q_ne_zero (M : G.CausalModel α) {T : Finset V} (hT : IsLatClosed G U T)
    (hpos : ∀ b, M.marginal Uᶜ b ≠ 0) (a : Assignment (α := α) Uᶜ) : Q M U T a ≠ 0 := by
  have h0 := hpos a
  rw [marginal_eq_Q] at h0
  unfold Q at h0
  obtain ⟨w, hw⟩ : ∃ w, ∏ v ∈ (Finset.univ : Finset V),
      kfac M Finset.univ (fill U Finset.univ a w) v ≠ 0 := by
    by_contra hc
    exact h0 (ENNReal.tsum_eq_zero.mpr fun w => by
      by_contra hw
      exact hc ⟨w, hw⟩)
  have hsub : U ∩ T ⊆ U ∩ Finset.univ := fun v hv =>
    Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv).1, Finset.mem_univ v⟩
  have hfill : ∀ z, (z ∈ U → z ∈ T) →
      fill U T a (w.restrict hsub) ⟨z, Finset.mem_univ z⟩ =
        fill U Finset.univ a w ⟨z, Finset.mem_univ z⟩ := by
    intro z hz
    by_cases hzU : z ∈ U
    · simp [fill, hzU, hz hzU, Assignment.restrict]
    · simp [fill, hzU]
  have hprod : ∏ v ∈ T, kfac M Finset.univ (fill U T a (w.restrict hsub)) v ≠ 0 := by
    rw [Finset.prod_congr rfl (fun v hv => kfac_congr M _ _ v (hfill v (fun _ => hv))
      (fun u hu => hfill u (fun huU => hT v hv u huU (DAG.mem_parents.mp hu))))]
    exact Finset.prod_ne_zero_iff.mpr fun v _ =>
      Finset.prod_ne_zero_iff.mp hw v (Finset.mem_univ v)
  unfold Q
  exact fun h => hprod (ENNReal.tsum_eq_zero.mp h _)

/-- A factor does not change when coordinates outside its vertices and their parents are
overwritten. -/
theorem Q_toObs_setOn (M : G.CausalModel α) (T : Finset V) {Y : Finset {v // v ∉ U}}
    (hY : ∀ o ∈ Y, o.1 ∉ T ∧ ∀ t ∈ T, ¬ G.edge o.1 t)
    (z : Assignment (α := obsα α U) Finset.univ) (y : Assignment (α := obsα α U) Y) :
    Q M U T (toObs U (ADMG.setOn z y)) = Q M U T (toObs U z) := by
  refine Q_local M U T _ _ fun v hv hvT => ?_
  have hnot : (⟨v, hv⟩ : {v // v ∉ U}) ∉ Y := fun hm => by
    obtain ⟨h1, h2⟩ := hY _ hm
    rcases hvT with h | ⟨t, ht, e⟩
    · exact h1 h
    · exact h2 t ht e
  show ADMG.setOn z y ⟨⟨v, hv⟩, Finset.mem_univ _⟩ = z ⟨⟨v, hv⟩, Finset.mem_univ _⟩
  exact ADMG.setOn_apply_notMem _ _ _ hnot

/-- **Summing out the observed vertices of `R ∖ R'`**, for `R'` ancestral inside `R`, turns
`Q[latClose R]` into `Q[latClose R']` (`Q_marg`). -/
theorem sumOut_Q_marg (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u) (M : G.CausalModel α)
    {R R' : Finset {v // v ∉ U}} (hanc : ∀ p ∈ R, ∀ v ∈ R', G.edge p.1 v.1 → p ∈ R')
    (hR' : R' ⊆ R) (X : Finset {v // v ∉ U}) (hX : ∀ o, o ∈ X ↔ o ∈ R ∧ o ∉ R')
    (x : Assignment (α := obsα α U) Finset.univ) :
    ADMG.sumOut X (fun z => Q M U (latClose G U R) (toObs U z)) x =
      Q M U (latClose G U R') (toObs U x) := by
  rw [sumOut_toObs (X' := (latClose G U R ∩ (latClose G U R')ᶜ) \ U)
      (fun v hv => Finset.mem_compl.mpr (Finset.mem_sdiff.mp hv).2)
      (fun v hv => by
        simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_compl, mem_latClose_obs hv,
          hX]
        tauto)
      (Q M U (latClose G U R)) x,
    Q_marg M U _ _ (isLatClosed_latClose hroot R) (latClose_anc hroot hanc) _,
    latClose_inter_of_subset hR']

/-- **Partial sums of a factor are at most 1.** -/
theorem sumOut_Q_le_one (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u) (M : G.CausalModel α)
    {R X : Finset {v // v ∉ U}} (hX : X ⊆ R) (x : Assignment (α := obsα α U) Finset.univ) :
    ADMG.sumOut X (fun z => Q M U (latClose G U R) (toObs U z)) x ≤ 1 := by
  calc _ ≤ ADMG.sumOut R (fun z => Q M U (latClose G U R) (toObs U z)) x :=
        ADMG.sumOut_le_of_subset hX _ x
    _ = Q M U (latClose G U ∅) (toObs U x) :=
        sumOut_Q_marg hroot M (by simp) (Finset.empty_subset _) R (by simp) x
    _ = 1 := by rw [latClose_empty, Q_empty]

/-- **A block closed under common latent parents splits off** (`Q_split_rel`). -/
theorem Q_latClose_split (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u) (M : G.CausalModel α)
    {R D : Finset {v // v ∉ U}} (hDR : D ⊆ R)
    (hbi : ∀ a ∈ D, ∀ b ∈ R, ∀ u ∈ U, G.edge u a.1 → G.edge u b.1 → b ∈ D)
    (a : Assignment (α := α) Uᶜ) :
    Q M U (latClose G U R) a =
      Q M U (latClose G U D) a * Q M U (latClose G U R ∩ (latClose G U D)ᶜ) a := by
  rw [Q_split_rel M U _ _ (isLatClosed_latClose hroot R) (latClose_block hroot hbi) a,
    latClose_inter_of_subset hDR]

/-- **The kernel of a model is the factor of all observed vertices.** -/
theorem obsK_eq_Q (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u) (M : G.CausalModel α)
    (x : Assignment (α := obsα α U) Finset.univ) :
    obsK U M x = Q M U (latClose G U Finset.univ) (toObs U x) := by
  have hcl : ∀ u ∈ U, ∀ v ∈ (Finset.univ : Finset V), G.edge u v →
      (u ∈ latClose G U Finset.univ ↔ v ∈ latClose G U Finset.univ) := by
    intro u hu v _ e
    have hvU : v ∉ U := fun h => hroot v h u e
    rw [mem_latClose_lat hu, mem_latClose_obs hvU]
    exact ⟨fun _ => Finset.mem_univ _, fun _ => ⟨⟨v, hvU⟩, Finset.mem_univ _, e⟩⟩
  have hlat : Finset.univ ∩ (latClose G U Finset.univ)ᶜ ⊆ U := by
    intro v hv
    by_contra hvU
    exact (Finset.mem_compl.mp (Finset.mem_inter.mp hv).2)
      ((mem_latClose_obs hvU).mpr (Finset.mem_univ _))
  unfold obsK
  rw [marginal_eq_Q, Q_split_rel M U Finset.univ (latClose G U Finset.univ)
      (fun _ _ _ _ _ => Finset.mem_univ _) hcl _,
    Finset.univ_inter, Q_lat M U (Finset.univ ∩ (latClose G U Finset.univ)ᶜ) hlat _, mul_one]

end factors

/-! ## Fixing one vertex -/

section fix

variable [∀ v, Nonempty (α v)]

/-- **Fixing a fixable vertex turns one c-factor into the next** (`docs/design-phase3.md`,
item 4): for a positive law of a model with root latents, fixing `r` after `W` in the kernel
`Q[latClose Wᶜ]` gives `Q[latClose (insert r W)ᶜ]`. -/
theorem fixK_Q (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u) (M : G.CausalModel α)
    (hpos : ∀ b, M.marginal Uᶜ b ≠ 0) (W : Finset {v // v ∉ U}) (r : {v // v ∉ U})
    (hr : (ADMG.proj G U).Fixable W r) (x : Assignment (α := obsα α U) Finset.univ) :
    (ADMG.proj G U).fixK W r (fun z => Q M U (latClose G U Wᶜ) (toObs U z)) x =
      Q M U (latClose G U (insert r W)ᶜ) (toObs U x) := by
  obtain ⟨hrW, hfix⟩ := ADMG.fixable_iff.mp hr
  set A := ADMG.proj G U with hA
  set D := (A.fixG W).dis r with hD
  set De := ((A.fixG W).desc r).erase r with hDe
  set R1 : Finset {v // v ∉ U} := (insert r W)ᶜ with hR1
  set R' : Finset {v // v ∉ U} := Wᶜ \ De with hR'
  set mbS := A.mb W r with hmbS
  set Sg := Wᶜ \ insert r mbS with hSg
  set q : ADMG.Kern (obsα α U) := fun z => Q M U (latClose G U Wᶜ) (toObs U z) with hq
  set E := latClose G U R' ∩ (latClose G U D)ᶜ with hE
  -- facts about the fixing
  have hDW : ∀ d ∈ D, d ∉ W := fun d hd => ADMG.notMem_of_mem_dis_fixG hrW hd
  have hdescW : ∀ t ∈ (A.fixG W).desc r, t ∉ W := by
    intro t ht
    have h' := ADMG.mem_desc.mp ht
    clear ht
    induction h' with
    | refl => exact hrW
    | tail _ hbc _ => exact hbc.2
  have hstep : ∀ t ∈ (A.fixG W).desc r, ∀ c : {v // v ∉ U}, G.edge t.1 c.1 → c ∉ W →
      c ∈ (A.fixG W).desc r := fun t ht c e hc =>
    ADMG.mem_desc.mpr ((ADMG.mem_desc.mp ht).tail ⟨(proj_dir hroot).mpr e, hc⟩)
  have hnoback : ∀ t ∈ (A.fixG W).desc r, ¬ G.edge t.1 r.1 := fun t ht e => by
    have h1 : G.rank r.1 ≤ G.rank t.1 := ADMG.rank_le_of_mem_desc ht
    have h2 := G.rank_strict_mono _ _ e
    omega
  have hnoself : ∀ v : {v // v ∉ U}, ¬ G.edge v.1 v.1 := fun v e => by
    have := G.rank_strict_mono _ _ e
    omega
  have hrdesc : r ∈ (A.fixG W).desc r := ADMG.self_mem_desc r
  have hrD : r ∈ D := ADMG.self_mem_dis r
  have hbi : ∀ a ∈ D, ∀ b : {v // v ∉ U}, b ∉ W → ∀ u ∈ U, G.edge u a.1 → G.edge u b.1 →
      b ∈ D := by
    intro a ha b hb u hu ea eb
    by_cases hab : a = b
    · exact hab ▸ ha
    · exact ADMG.mem_dis.mpr ((ADMG.mem_dis.mp ha).tail
        ⟨(proj_bi hroot).mpr ⟨hab, u, hu, ea, eb⟩, hDW a ha, hb⟩)
  have hmb_pa : ∀ o : {v // v ∉ U}, ∀ d ∈ D, G.edge o.1 d.1 → o ∈ mbS := fun o d hd e =>
    Finset.mem_union_left _ (ADMG.mem_paSet.mpr ⟨d, hd, (proj_dir hroot).mpr e, hDW d hd⟩)
  have hmb_D : ∀ d ∈ D, d ≠ r → d ∈ mbS := fun d hd hne =>
    Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hne, hd⟩)
  have hmb_inv : ∀ o ∈ mbS, (∃ d ∈ D, G.edge o.1 d.1) ∨ (o ≠ r ∧ o ∈ D) := by
    intro o ho
    rcases Finset.mem_union.mp ho with h | h
    · obtain ⟨d, hd, e⟩ := ADMG.mem_paSet.mp h
      exact Or.inl ⟨d, hd, (proj_dir hroot).mp e.1⟩
    · exact Or.inr (Finset.mem_erase.mp h)
  have hr_mb : r ∉ mbS := by
    intro h
    rcases hmb_inv r h with ⟨d, hd, e⟩ | ⟨hne, _⟩
    · have hdr : d = r := hfix d (hstep r hrdesc d e (hDW d hd)) hd
      exact hnoself r (hdr ▸ e)
    · exact hne rfl
  have hDe_mb : ∀ o ∈ De, o ∉ mbS := by
    intro o ho hmb
    obtain ⟨hne, hod⟩ := Finset.mem_erase.mp ho
    rcases hmb_inv o hmb with ⟨d, hd, e⟩ | ⟨_, hoD⟩
    · have hdr : d = r := hfix d (hstep o hod d e (hDW d hd)) hd
      exact hnoback o hod (hdr ▸ e)
    · exact hne (hfix o hod hoD)
  have hDe_Sg : De ⊆ Sg := by
    intro o ho
    obtain ⟨hne, hod⟩ := Finset.mem_erase.mp ho
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr (hdescW o hod), fun h => ?_⟩
    rcases Finset.mem_insert.mp h with h | h
    · exact hne h
    · exact hDe_mb o ho h
  have hSg_out : ∀ o ∈ Sg, o ∉ D ∧ ∀ d ∈ D, ¬ G.edge o.1 d.1 := by
    intro o ho
    have hn := (Finset.mem_sdiff.mp ho).2
    refine ⟨fun hoD => hn ?_, fun d hd e => hn (Finset.mem_insert_of_mem (hmb_pa o d hd e))⟩
    by_cases hor : o = r
    · exact hor ▸ Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (hmb_D o hoD hor)
  have hanc1 : ∀ p ∈ Wᶜ, ∀ v ∈ R', G.edge p.1 v.1 → p ∈ R' := by
    intro p hp v hv e
    obtain ⟨hvW, hvDe⟩ := Finset.mem_sdiff.mp hv
    refine Finset.mem_sdiff.mpr ⟨hp, fun hpDe => hvDe ?_⟩
    obtain ⟨_, hpd⟩ := Finset.mem_erase.mp hpDe
    refine Finset.mem_erase.mpr ⟨fun hvr => hnoback p hpd (hvr ▸ e), ?_⟩
    exact hstep p hpd v e (Finset.mem_compl.mp hvW)
  have hDR' : D ⊆ R' := by
    intro d hd
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr (hDW d hd), fun h => ?_⟩
    obtain ⟨hne, hdd⟩ := Finset.mem_erase.mp h
    exact hne (hfix d hdd hd)
  have hrchild : ∀ v ∈ R', ¬ G.edge r.1 v.1 := by
    intro v hv e
    obtain ⟨hvW, hvDe⟩ := Finset.mem_sdiff.mp hv
    refine hvDe (Finset.mem_erase.mpr ⟨fun hvr => hnoself r (hvr ▸ e), ?_⟩)
    exact hstep r hrdesc v e (Finset.mem_compl.mp hvW)
  have hanc2 : ∀ p ∈ D, ∀ v ∈ D ∩ R1, G.edge p.1 v.1 → p ∈ D ∩ R1 := by
    intro p hp v hv e
    obtain ⟨hvD, hvR1⟩ := Finset.mem_inter.mp hv
    refine Finset.mem_inter.mpr ⟨hp, Finset.mem_compl.mpr fun h => ?_⟩
    rcases Finset.mem_insert.mp h with hpr | hpW
    · have hvr : v = r := hfix v (hstep r hrdesc v (hpr ▸ e) (hDW v hvD)) hvD
      exact Finset.mem_compl.mp hvR1 (hvr ▸ Finset.mem_insert_self _ _)
    · exact hDW p hp hpW
  -- the factors
  have hlatD : ∀ o : {v // v ∉ U}, o ∉ D → (∀ d ∈ D, ¬ G.edge o.1 d.1) →
      o.1 ∉ latClose G U D ∧ ∀ t ∈ latClose G U D, ¬ G.edge o.1 t := by
    intro o h1 h2
    refine ⟨fun h => h1 ((mem_latClose_obs o.2).mp h), fun t ht e => ?_⟩
    by_cases htU : t ∈ U
    · exact hroot t htU o.1 e
    · exact h2 ⟨t, htU⟩ ((mem_latClose_obs htU).mp ht) e
  have hE_r : ∀ o ∈ ({r} : Finset {v // v ∉ U}), o.1 ∉ E ∧ ∀ t ∈ E, ¬ G.edge o.1 t := by
    intro o ho
    rw [Finset.mem_singleton.mp ho]
    refine ⟨fun h => (Finset.mem_compl.mp (Finset.mem_inter.mp h).2)
      ((mem_latClose_obs r.2).mpr hrD), fun t ht e => ?_⟩
    by_cases htU : t ∈ U
    · exact hroot t htU r.1 e
    · exact hrchild ⟨t, htU⟩ ((mem_latClose_obs htU).mp (Finset.mem_inter.mp ht).1) e
  -- step 1: the marginal of `r` and its blanket
  set Gf : ADMG.Kern (obsα α U) := ADMG.sumOut (Sg \ De) (fun z => Q M U E (toObs U z))
    with hGf
  have hm2 : ∀ z, ADMG.sumOut Sg q z = Gf z * Q M U (latClose G U D) (toObs U z) := by
    intro z
    rw [ADMG.sumOut_eq_of_eq (Finset.sdiff_union_of_subset hDe_Sg).symm q,
      ADMG.sumOut_union Finset.sdiff_disjoint]
    have hin : ADMG.sumOut De q = fun z => Q M U E (toObs U z) *
        Q M U (latClose G U D) (toObs U z) := by
      funext z
      rw [sumOut_Q_marg hroot M hanc1 Finset.sdiff_subset De (fun o => ?_) z,
        Q_latClose_split hroot M hDR'
          (fun a ha b hb => hbi a ha b (Finset.mem_compl.mp (Finset.mem_sdiff.mp hb).1)) _,
        mul_comm]
      simp only [hR', Finset.mem_sdiff, Finset.mem_compl, not_and, not_not]
      constructor
      · intro ho
        exact ⟨hdescW o (Finset.mem_erase.mp ho).2, fun _ => ho⟩
      · rintro ⟨hoW, h⟩
        exact h hoW
    rw [hin]
    exact ADMG.sumOut_mul_const (fun z => Q M U E (toObs U z))
      (fun z => Q M U (latClose G U D) (toObs U z))
      (fun z y => Q_toObs_setOn M _ (fun o ho => hlatD o (hSg_out o (Finset.mem_sdiff.mp ho).1).1
        (hSg_out o (Finset.mem_sdiff.mp ho).1).2) z y) z
  -- step 2: the marginal of the blanket
  have hm1 : ADMG.sumOut (Wᶜ \ mbS) q x =
      Q M U (latClose G U (D ∩ R1)) (toObs U x) * Gf x := by
    have hsplit : Wᶜ \ mbS = {r} ∪ Sg := by
      ext o
      simp only [hSg, Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton,
        Finset.mem_insert, Finset.mem_compl]
      constructor
      · rintro ⟨hoW, hom⟩
        by_cases hor : o = r
        · exact Or.inl hor
        · exact Or.inr ⟨hoW, fun h => h.elim hor hom⟩
      · rintro (rfl | ⟨hoW, h⟩)
        · exact ⟨hrW, hr_mb⟩
        · exact ⟨hoW, fun hom => h (Or.inr hom)⟩
    have hrSg : r ∉ Sg := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_self _ _)
    rw [ADMG.sumOut_eq_of_eq hsplit q,
      ADMG.sumOut_union (Finset.disjoint_singleton_left.mpr hrSg),
      show ADMG.sumOut Sg q = fun z => Q M U (latClose G U D) (toObs U z) * Gf z from
        funext fun z => (hm2 z).trans (mul_comm _ _)]
    have hGinv : ∀ z (y : Assignment (α := obsα α U) {r}), Gf (ADMG.setOn z y) = Gf z :=
      fun z y => ADMG.sumOut_setOn_of_invariant
        (Finset.disjoint_singleton_right.mpr fun h => hrSg (Finset.mem_sdiff.mp h).1)
        (fun z y => Q_toObs_setOn M E hE_r z y) z y
    rw [ADMG.sumOut_mul_const _ Gf hGinv x,
      sumOut_Q_marg hroot M hanc2 Finset.inter_subset_left {r} (fun o => ?_) x]
    constructor
    · intro ho
      rw [Finset.mem_singleton.mp ho]
      exact ⟨hrD, fun h => Finset.mem_compl.mp (Finset.mem_inter.mp h).2
        (Finset.mem_insert_self _ _)⟩
    · rintro ⟨hoD, hn⟩
      refine Finset.mem_singleton.mpr (by_contra fun hor => hn (Finset.mem_inter.mpr
        ⟨hoD, Finset.mem_compl.mpr fun h => (Finset.mem_insert.mp h).elim hor (hDW o hoD)⟩))
  -- step 3: the kernel and the target, split along the block of `D`
  have hbiW : ∀ a ∈ D, ∀ b ∈ (Wᶜ : Finset {v // v ∉ U}), ∀ u ∈ U, G.edge u a.1 →
      G.edge u b.1 → b ∈ D := fun a ha b hb => hbi a ha b (Finset.mem_compl.mp hb)
  have hbi1 : ∀ a ∈ D, ∀ b ∈ R1, ∀ u ∈ U, G.edge u a.1 → G.edge u b.1 → b ∈ D :=
    fun a ha b hb => hbi a ha b (fun h => Finset.mem_compl.mp hb (Finset.mem_insert_of_mem h))
  have hqx : q x = Q M U (latClose G U D) (toObs U x) *
      Q M U (latClose G U Wᶜ ∩ (latClose G U D)ᶜ) (toObs U x) :=
    Q_latClose_split hroot M (fun d hd => Finset.mem_compl.mpr (hDW d hd)) hbiW _
  have htgt : Q M U (latClose G U R1) (toObs U x) =
      Q M U (latClose G U (D ∩ R1)) (toObs U x) *
        Q M U (latClose G U Wᶜ ∩ (latClose G U D)ᶜ) (toObs U x) := by
    rw [Q_split_rel M U _ _ (isLatClosed_latClose hroot R1) (latClose_block hroot hbi1) _,
      latClose_inter_eq hbi1,
      latClose_inter_compl_eq (R := Wᶜ)
        (fun o ho => Finset.mem_compl.mpr fun h => Finset.mem_compl.mp ho
          (Finset.mem_insert_of_mem h))
        (fun o ho ho1 => by
          have : o = r := by
            by_contra hor
            exact ho1 (Finset.mem_compl.mpr fun h =>
              (Finset.mem_insert.mp h).elim hor (Finset.mem_compl.mp ho))
          exact this ▸ hrD)]
  -- step 4: cancel
  have h0 : ADMG.sumOut Sg q x ≠ 0 :=
    ADMG.sumOut_ne_zero _ (Q_ne_zero M (isLatClosed_latClose hroot _) hpos _)
  have htop : ADMG.sumOut Sg q x ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (sumOut_Q_le_one hroot M Finset.sdiff_subset x)
  unfold ADMG.fixK
  rw [ADMG.margK_eq, ADMG.margK_eq, hm1, hqx, htgt, eq_comm, ENNReal.eq_div_iff h0 htop, hm2 x]
  ring

end fix

end PearlDoCalculus.Nested
