/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.Nested.Tian
public import PearlDoCalculus.Nested.Reach

/-!
# Fixing a latent-DAG law along sequences: c-factors, invariance, effects, factorization

`docs/design-phase3.md`, items 2 and 4, part 2. `G` is a DAG on `V` whose latents `U` are
roots, and `A = proj G U`.

**Along a valid sequence** the fixing steps of `fixK_Q` chain (`fixSeqK_Q`): fixing the
kernel of a model along a valid sequence `l` gives Tian's factor
`Q[latClose l.toFinsetᶜ]` (`fixSeqK_eq_Q`). So two valid sequences for the same set give the
same kernel (`fixSeqK_invariant_lat`). **This order invariance is proved only for laws of
latent-DAG models**; for other laws the kernel may depend on the sequence
(`Nested.Verma.fix_order_matters`), and the general theorem of the source is left to a
phase 3b.

**Effects.** Holding the fixed vertices at `xv` by intervention gives the fixed kernel on
the agreeing assignments and `0` elsewhere (`do_eq_Q`, `fixSeqK_eq_do`).

**Factorization.** `fixSet A R p` is the kernel of some valid sequence for `Rᶜ`, chosen,
and `0` when `R` is not reachable. For latent-DAG laws the choice does not matter, the
factor of a reachable set is the product of the factors of its districts
(`fixSet_factor_lat`), and the law factorizes in the nested sense
(`nestedFactorizes_lat`).

**Main definitions.** `ADMG.fixSet`, `ADMG.DependsOn`, `ADMG.NestedFactorizes`.

**Main results.** `Nested.fixSeqK_eq_Q`, `Nested.fixSeqK_invariant_lat`, `Nested.do_eq_Q`,
`Nested.fixSeqK_eq_do`, `Nested.Q_districts`, `Nested.fixSet_lat`,
`Nested.fixSet_factor_lat`, `Nested.nestedFactorizes_lat`.
-/

@[expose] public section

open PearlDoCalculus PearlDoCalculus.DAG PearlDoCalculus.DAG.CausalModel DoCalculus
open Identification.CFactor
open scoped ENNReal

namespace PearlDoCalculus.ADMG

variable {O : Type*} [DecidableEq O] [Fintype O] {α : O → Type*}

/-- **The kernel after fixing `Rᶜ`**: along some valid sequence for `Rᶜ`, chosen; `0` if
`R` is not reachable. -/
noncomputable def fixSet (A : ADMG O) (R : Finset O) (q : Kern α) : Kern α :=
  if h : A.Reachable R then A.fixSeqK ∅ (Classical.choose h) q else 0

theorem fixSet_of_reachable (A : ADMG O) {R : Finset O} (h : A.Reachable R) (q : Kern α) :
    A.fixSet R q = A.fixSeqK ∅ (Classical.choose h) q := dif_pos h

/-- A kernel depends only on the coordinates in `S`. -/
def DependsOn (q : Kern α) (S : Finset O) : Prop :=
  ∀ x x' : Assignment (α := α) (Finset.univ : Finset O),
    (∀ v ∈ S, x ⟨v, Finset.mem_univ v⟩ = x' ⟨v, Finset.mem_univ v⟩) → q x = q x'

/-- **The nested factorization** (the source's `thm:global-reachable-factorization`, in
the form of valid sequences): the kernel of every valid sequence is a product over the
districts of the random vertices, of factors that depend only on a district and its
parents. -/
def NestedFactorizes (A : ADMG O) (p : Kern α) : Prop :=
  ∀ l, A.ValidSeq ∅ l → ∃ f : Finset O → Kern α,
    (∀ D ∈ A.districtsIn l.toFinsetᶜ, DependsOn (f D) (D ∪ (A.fixG l.toFinset).paSet D)) ∧
    ∀ x, A.fixSeqK ∅ l p x = ∏ D ∈ A.districtsIn l.toFinsetᶜ, f D x

end PearlDoCalculus.ADMG

namespace PearlDoCalculus.Nested

variable {V : Type*} [DecidableEq V] [Fintype V] {α : V → Type*} [∀ v, Nonempty (α v)]
  {G : DAG V} {U : Finset V}

/-! ## Along a sequence -/

/-- **Fixing along a valid sequence turns one c-factor into the next.** -/
theorem fixSeqK_Q (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u) (M : G.CausalModel α)
    (hpos : ∀ b, M.marginal Uᶜ b ≠ 0) :
    ∀ (l : List {v // v ∉ U}) (W : Finset {v // v ∉ U}), (ADMG.proj G U).ValidSeq W l →
      (ADMG.proj G U).fixSeqK W l (fun z => Q M U (latClose G U Wᶜ) (toObs U z)) =
        fun z => Q M U (latClose G U (W ∪ l.toFinset)ᶜ) (toObs U z) := by
  intro l
  induction l with
  | nil => intro W _; simp
  | cons r l ih =>
    intro W hl
    obtain ⟨hr, hl'⟩ := ADMG.validSeq_cons.mp hl
    rw [ADMG.fixSeqK_cons,
      show (ADMG.proj G U).fixK W r (fun z => Q M U (latClose G U Wᶜ) (toObs U z)) =
        fun z => Q M U (latClose G U (insert r W)ᶜ) (toObs U z) from
        funext (fixK_Q hroot M hpos W r hr), ih _ hl', List.toFinset_cons,
      Finset.insert_union, Finset.union_insert]

/-- **The kernel of a model, fixed along a valid sequence, is Tian's c-factor** of the
random vertices. -/
theorem fixSeqK_eq_Q (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u) (M : G.CausalModel α)
    (hpos : ∀ b, M.marginal Uᶜ b ≠ 0) (l : List {v // v ∉ U})
    (hl : (ADMG.proj G U).ValidSeq ∅ l) (x : Assignment (α := obsα α U) Finset.univ) :
    (ADMG.proj G U).fixSeqK ∅ l (obsK U M) x =
      Q M U (latClose G U l.toFinsetᶜ) (toObs U x) := by
  have h0 : obsK U M = fun z => Q M U (latClose G U (∅ : Finset {v // v ∉ U})ᶜ) (toObs U z) := by
    funext z
    rw [Finset.compl_empty, obsK_eq_Q hroot]
  rw [h0, fixSeqK_Q hroot M hpos l ∅ hl, Finset.empty_union]

/-- **Order invariance, for laws of latent-DAG models**: two valid sequences for the same
set give the same kernel. -/
theorem fixSeqK_invariant_lat (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u) (M : G.CausalModel α)
    (hpos : ∀ b, M.marginal Uᶜ b ≠ 0) {l l' : List {v // v ∉ U}}
    (hl : (ADMG.proj G U).ValidSeq ∅ l) (hl' : (ADMG.proj G U).ValidSeq ∅ l')
    (h : l.toFinset = l'.toFinset) :
    (ADMG.proj G U).fixSeqK ∅ l (obsK U M) = (ADMG.proj G U).fixSeqK ∅ l' (obsK U M) := by
  funext x
  rw [fixSeqK_eq_Q hroot M hpos l hl, fixSeqK_eq_Q hroot M hpos l' hl', h]

/-! ## Effects -/

omit [DecidableEq V] [Fintype V] [∀ v, Nonempty (α v)] in
theorem mem_map_subtype {F : Finset {v // v ∉ U}} {v : V} (hv : v ∉ U) :
    v ∈ F.map (Function.Embedding.subtype _) ↔ (⟨v, hv⟩ : {v // v ∉ U}) ∈ F := by
  simp only [Finset.mem_map, Function.Embedding.coe_subtype]
  constructor
  · rintro ⟨o, ho, rfl⟩
    exact ho
  · exact fun h => ⟨_, h, rfl⟩

omit [∀ v, Nonempty (α v)] in
theorem map_subtype_subset (F : Finset {v // v ∉ U}) :
    F.map (Function.Embedding.subtype _) ⊆ Uᶜ := by
  intro v hv
  obtain ⟨o, _, rfl⟩ := Finset.mem_map.mp hv
  exact Finset.mem_compl.mpr o.2

open Classical in
/-- `do_eq_Q` for a set `X` of vertices of `V` given by its members. -/
theorem do_eq_Q_aux (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u) (M : G.CausalModel α)
    (F : Finset {v // v ∉ U}) (X : Finset V) (hXO : X ⊆ Uᶜ)
    (hXF : ∀ v (h : v ∉ U), v ∈ X ↔ (⟨v, h⟩ : {v // v ∉ U}) ∈ F)
    (xv : Assignment (α := α) X) (a : Assignment (α := α) Uᶜ) :
    (doModel M X xv).marginal Uᶜ a =
      if (∀ v : {v // v ∈ X}, a ⟨v.1, hXO v.2⟩ = xv v)
        then Q M U (latClose G U Fᶜ) a else 0 := by
  have hUX : ∀ u ∈ U, u ∉ X := fun u hu h => Finset.mem_compl.mp (hXO h) hu
  have hcl' : IsClosedBlock (cutIn G X) U Xᶜ := by
    intro u hu v e
    exact ⟨fun _ => Finset.mem_compl.mpr (show G.edge u v ∧ v ∉ X from e).2,
      fun _ => Finset.mem_compl.mpr (hUX u hu)⟩
  have h1 : Q (doModel M X xv) U Xᶜ a = Q M U Xᶜ a := by
    unfold Q
    refine tsum_congr (fun w => Finset.prod_congr rfl (fun v hv => ?_))
    rw [kfac_doModel, dif_neg (Finset.mem_compl.mp hv)]
  have h2 : Q M U Xᶜ a = Q M U (latClose G U Fᶜ) a := by
    have hT : IsLatClosed G U Xᶜ := fun v _ u hu _ => Finset.mem_compl.mpr (hUX u hu)
    have hcl : ∀ u ∈ U, ∀ v ∈ Xᶜ, G.edge u v →
        (u ∈ latClose G U Fᶜ ↔ v ∈ latClose G U Fᶜ) := by
      intro u hu v hv e
      have hvU : v ∉ U := fun h => hroot v h u e
      have hvF : (⟨v, hvU⟩ : {v // v ∉ U}) ∈ Fᶜ :=
        Finset.mem_compl.mpr fun h => Finset.mem_compl.mp hv ((hXF v hvU).mpr h)
      exact ⟨fun _ => (mem_latClose_obs hvU).mpr hvF,
        fun _ => (mem_latClose_lat hu).mpr ⟨_, hvF, e⟩⟩
    have hsub : latClose G U Fᶜ ⊆ Xᶜ := by
      intro v hv
      refine Finset.mem_compl.mpr fun hvX => ?_
      by_cases hvU : v ∈ U
      · exact hUX v hvU hvX
      · exact Finset.mem_compl.mp ((mem_latClose_obs hvU).mp hv) ((hXF v hvU).mp hvX)
    have hlat : Xᶜ ∩ (latClose G U Fᶜ)ᶜ ⊆ U := by
      intro v hv
      by_contra hvU
      obtain ⟨hvX, hvL⟩ := Finset.mem_inter.mp hv
      exact Finset.mem_compl.mp hvL ((mem_latClose_obs hvU).mpr (Finset.mem_compl.mpr
        fun h => Finset.mem_compl.mp hvX ((hXF v hvU).mpr h)))
    rw [Q_split_rel M U _ _ hT hcl a, Finset.inter_eq_right.mpr hsub, Q_lat M U _ hlat a,
      mul_one]
  have h3 : ∑' w : Assignment (α := α) (U ∩ X),
      ∏ v ∈ X \ X, kfac M Finset.univ (fill U X a w) v = 1 := by
    have key := lat_one M U X a
    simp only [Finset.sdiff_self, Finset.prod_empty]
    rwa [tsum_congr (fun w => Finset.prod_eq_one (fun v hv =>
      absurd (Finset.mem_inter.mp hv).2 (hUX v (Finset.mem_inter.mp hv).1)))] at key
  rw [marginal_factor (doModel M X xv) U Xᶜ hcl' a, h1, h2, compl_compl,
    Q_do_gen M U X X hXO xv a, h3, mul_one]
  by_cases h : ∀ v : {v // v ∈ X}, a ⟨v.1, hXO v.2⟩ = xv v
  · rw [if_pos h, Finset.prod_eq_one (fun v _ => if_pos (h ⟨v.1, (Finset.mem_inter.mp v.2).2⟩)),
      mul_one]
  · rw [if_neg h]
    push Not at h
    obtain ⟨v, hv⟩ := h
    rw [Finset.prod_eq_zero (i := ⟨v.1, Finset.mem_inter.mpr ⟨v.2, v.2⟩⟩) (Finset.mem_univ _)
      (if_neg hv), mul_zero]

open Classical in
/-- **A c-factor is an effect.** Holding the observed vertices of `F` at `xv` by
intervention gives, on the observed vertices, `Q[latClose Fᶜ]` where the values agree with
`xv`, and `0` elsewhere. -/
theorem do_eq_Q (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u) (M : G.CausalModel α)
    (F : Finset {v // v ∉ U}) (xv : Assignment (α := α) (F.map (Function.Embedding.subtype _)))
    (a : Assignment (α := α) Uᶜ) :
    (doModel M (F.map (Function.Embedding.subtype _)) xv).marginal Uᶜ a =
      if (∀ v : {v // v ∈ F.map (Function.Embedding.subtype _)},
          a ⟨v.1, map_subtype_subset F v.2⟩ = xv v)
        then Q M U (latClose G U Fᶜ) a else 0 :=
  do_eq_Q_aux hroot M F _ (map_subtype_subset F) (fun _ h => mem_map_subtype h) xv a

open Classical in
/-- **The fixed kernel is the effect of holding the fixed vertices**: by intervention on
the vertices of a valid sequence, the observed law is the fixed kernel where the values
agree with `xv`, and `0` elsewhere. -/
theorem fixSeqK_eq_do (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u) (M : G.CausalModel α)
    (hpos : ∀ b, M.marginal Uᶜ b ≠ 0) (l : List {v // v ∉ U})
    (hl : (ADMG.proj G U).ValidSeq ∅ l)
    (xv : Assignment (α := α) (l.toFinset.map (Function.Embedding.subtype _)))
    (a : Assignment (α := α) Uᶜ) :
    (doModel M (l.toFinset.map (Function.Embedding.subtype _)) xv).marginal Uᶜ a =
      if (∀ v : {v // v ∈ l.toFinset.map (Function.Embedding.subtype _)},
          a ⟨v.1, map_subtype_subset l.toFinset v.2⟩ = xv v)
        then (ADMG.proj G U).fixSeqK ∅ l (obsK U M) ((toObs U).symm a) else 0 := by
  rw [do_eq_Q hroot M, fixSeqK_eq_Q hroot M hpos l hl, Equiv.apply_symm_apply]

/-! ## Districts -/

/-- Two districts after `W` that meet are equal. -/
theorem dis_eq_of_inter {A : ADMG {v // v ∉ U}} {W : Finset {v // v ∉ U}}
    {d d' b : {v // v ∉ U}} (hb : b ∈ (A.fixG W).dis d) (hb' : b ∈ (A.fixG W).dis d') :
    (A.fixG W).dis d = (A.fixG W).dis d' :=
  (ADMG.dis_eq_of_mem hb).symm.trans (ADMG.dis_eq_of_mem hb')

/-- A district after `W` contains every non-fixed vertex with a common latent parent. -/
theorem dis_bi_closed (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u) {W : Finset {v // v ∉ U}}
    {d : {v // v ∉ U}} (hd : d ∉ W) :
    ∀ a ∈ ((ADMG.proj G U).fixG W).dis d, ∀ b : {v // v ∉ U}, b ∉ W → ∀ u ∈ U,
      G.edge u a.1 → G.edge u b.1 → b ∈ ((ADMG.proj G U).fixG W).dis d := by
  intro a ha b hb u hu ea eb
  by_cases hab : a = b
  · exact hab ▸ ha
  · exact ADMG.mem_dis.mpr ((ADMG.mem_dis.mp ha).tail
      ⟨(proj_bi hroot).mpr ⟨hab, u, hu, ea, eb⟩, ADMG.notMem_of_mem_dis_fixG hd ha, hb⟩)

theorem dis_subset_compl {A : ADMG {v // v ∉ U}} {R : Finset {v // v ∉ U}}
    {d : {v // v ∉ U}} (hd : d ∈ R) : (A.fixG Rᶜ).dis d ⊆ R := fun x hx => by
  have := ADMG.notMem_of_mem_dis_fixG (fun h => Finset.mem_compl.mp h hd) hx
  simpa using this

/-- **The factor of a set is the product of the factors of its districts.** -/
theorem Q_districts (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u) (M : G.CausalModel α)
    (R : Finset {v // v ∉ U}) (a : Assignment (α := α) Uᶜ) :
    Q M U (latClose G U R) a =
      ∏ D ∈ (ADMG.proj G U).districtsIn R, Q M U (latClose G U D) a := by
  set A := ADMG.proj G U
  have hmem : ∀ D ∈ A.districtsIn R, ∃ d ∈ R, D = (A.fixG Rᶜ).dis d := by
    intro D hD
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hD
    exact ⟨d, hd, rfl⟩
  have hbiD : ∀ D ∈ A.districtsIn R, ∀ a ∈ D, ∀ b ∈ R, ∀ u ∈ U, G.edge u a.1 →
      G.edge u b.1 → b ∈ D := by
    intro D hD a ha b hb u hu ea eb
    obtain ⟨d, hd, rfl⟩ := hmem D hD
    exact dis_bi_closed hroot (fun h => Finset.mem_compl.mp h hd) a ha b
      (fun h => Finset.mem_compl.mp h hb) u hu ea eb
  rw [Q_prod_rel M U (fun D => latClose G U D) (A.districtsIn R) (latClose G U R)
    (latClose G U R) le_rfl (isLatClosed_latClose hroot R)
    (fun D hD => latClose_block hroot (hbiD D hD)) ?_ ?_ a]
  · refine Finset.prod_congr rfl fun D hD => ?_
    obtain ⟨d, hd, rfl⟩ := hmem D hD
    rw [latClose_inter_of_subset (dis_subset_compl hd)]
  · intro D hD D' hD' hne
    rw [Finset.disjoint_left]
    intro v hv hv'
    apply hne
    obtain ⟨d, hd, rfl⟩ := hmem D hD
    obtain ⟨d', hd', rfl⟩ := hmem D' hD'
    by_cases hvU : v ∈ U
    · obtain ⟨b, hb, e⟩ := (mem_latClose_lat hvU).mp hv
      obtain ⟨b', hb', e'⟩ := (mem_latClose_lat hvU).mp hv'
      have hb'R : b' ∈ R := dis_subset_compl hd' hb'
      exact dis_eq_of_inter (hbiD _ hD b hb b' hb'R v hvU e e') hb'
    · exact dis_eq_of_inter ((mem_latClose_obs hvU).mp hv) ((mem_latClose_obs hvU).mp hv')
  · intro v hv
    rw [Finset.mem_biUnion]
    by_cases hvU : v ∈ U
    · obtain ⟨b, hb, e⟩ := (mem_latClose_lat hvU).mp hv
      exact ⟨_, Finset.mem_image_of_mem _ hb,
        (mem_latClose_lat hvU).mpr ⟨b, ADMG.self_mem_dis b, e⟩⟩
    · have hvR := (mem_latClose_obs hvU).mp hv
      exact ⟨_, Finset.mem_image_of_mem _ hvR,
        (mem_latClose_obs hvU).mpr (ADMG.self_mem_dis _)⟩

/-! ## The factor of a reachable set, and the nested factorization -/

/-- For latent-DAG laws, the kernel after fixing `Rᶜ` is `Q[latClose R]`, whichever valid
sequence is chosen. -/
theorem fixSet_lat (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u) (M : G.CausalModel α)
    (hpos : ∀ b, M.marginal Uᶜ b ≠ 0) {R : Finset {v // v ∉ U}}
    (hR : (ADMG.proj G U).Reachable R) (x : Assignment (α := obsα α U) Finset.univ) :
    (ADMG.proj G U).fixSet R (obsK U M) x = Q M U (latClose G U R) (toObs U x) := by
  obtain ⟨hl, hlR⟩ := Classical.choose_spec hR
  rw [ADMG.fixSet_of_reachable _ hR, fixSeqK_eq_Q hroot M hpos _ hl, hlR, compl_compl]

/-- **The factor of a reachable set is the product of the factors of its districts**
(the source's `thm:global-reachable-factorization`), for latent-DAG laws. -/
theorem fixSet_factor_lat (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u) (M : G.CausalModel α)
    (hpos : ∀ b, M.marginal Uᶜ b ≠ 0) {R : Finset {v // v ∉ U}}
    (hR : (ADMG.proj G U).Reachable R) (x : Assignment (α := obsα α U) Finset.univ) :
    (ADMG.proj G U).fixSet R (obsK U M) x =
      ∏ D ∈ (ADMG.proj G U).districtsIn R, (ADMG.proj G U).fixSet D (obsK U M) x := by
  rw [fixSet_lat hroot M hpos hR, Q_districts hroot M]
  refine Finset.prod_congr rfl fun D hD => ?_
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hD
  rw [fixSet_lat hroot M hpos (ADMG.intrinsic_of_district hR hd).1]

/-- **Laws of latent-DAG models factorize in the nested sense.** -/
theorem nestedFactorizes_lat (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u) (M : G.CausalModel α)
    (hpos : ∀ b, M.marginal Uᶜ b ≠ 0) : (ADMG.proj G U).NestedFactorizes (obsK U M) := by
  intro l hl
  refine ⟨fun D z => Q M U (latClose G U D) (toObs U z), fun D hD => ?_, fun x => ?_⟩
  · intro z z' hzz
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hD
    have hDR := dis_subset_compl (A := ADMG.proj G U) hd
    refine Q_local M U _ _ _ fun v hv hvT => ?_
    refine hzz ⟨v, hv⟩ ?_
    rcases hvT with h | ⟨t, ht, e⟩
    · exact Finset.mem_union_left _ ((mem_latClose_obs hv).mp h)
    · by_cases htU : t ∈ U
      · exact absurd e (hroot t htU v)
      · have htD := (mem_latClose_obs htU).mp ht
        refine Finset.mem_union_right _ (ADMG.mem_paSet.mpr ⟨⟨t, htU⟩, htD, ?_, ?_⟩)
        · exact (proj_dir hroot).mpr e
        · have := hDR htD
          simpa using this
  · rw [fixSeqK_eq_Q hroot M hpos l hl, Q_districts hroot M]

end PearlDoCalculus.Nested
