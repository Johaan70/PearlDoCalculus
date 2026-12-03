/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.Nested.TianSeq
public import PearlDoCalculus.ADMG.Complete

/-!
# The ID check, read through fixing

`docs/design-phase3.md`, item 4, the decision half. `IdAlgo.idCheck G U X Y` runs Tian's
IDENTIFY on the c-components of the ancestors of `Y` in `G_{X̄}`; `ADMG.idCheckF X Y` asks
whether every district of `Y*` is reachable in the projection. For DAGs whose latents are
roots the two agree (`idCheck_eq_idCheckF`), so an effect is identifiable exactly when every
district of `Y*` is reachable (`idCheckF_iff`, with `Hedge.idCheck_iff`): the fixing
reading of ID completeness, the source's `thm:1-line-id` as a decision.

**Good sets, on the fixing side.** `F ⊇ D` is good for `D` (`GoodF`) when, after fixing
everything outside `F`, each vertex of `F` has a descendant in `D` and lies in the district
of a vertex of `D`. For `D` joined by arcs inside itself (`BiConn`), `D` is reachable
exactly when it is its only good set (`reachable_iff_goodF`):
* a valid sequence for `Dᶜ` would fix a first vertex `v` of a larger good set `F`, while
  nothing of `F` is fixed yet, so `v` is fixable after `Fᶜ` (`fixable_mono`); but there `v`
  has a descendant in `D`, in its own district;
* the greedy rounds stop at a set `W`; if a vertex of `Wᶜ` had no descendant in `D`, or
  were in no district of a vertex of `D`, one of largest rank would be fixable, so `Wᶜ` is
  good, hence `D`.

**Good sets, on the IDENTIFY side.** `ADMG.identifyTop_iff` (phase 1) says that
`identifyTop G U C` is true exactly when `C` is its only good set in `G`. With root latents
a good set of `G` for `latClose D` has the good observed part, and the `latClose` of a good
observed set is good in `G` (`goodF_of_good`, `good_of_goodF`), so
`identifyTop G U (latClose D)` is `Reachable D` (`identifyTop_latClose`).

**The ancestors and blocks of `idCheck`.** With root latents, the observed vertices outside
`X` of the ancestors of `Y` in `G_{X̄}` are `Y*`, and the c-component of `y` there is the
`latClose` of the district of `y` in `Y*` (`ccIn_cut_eq`).

**Main definitions.** `ADMG.GoodF`, `ADMG.BiConn`.

**Main results.** `ADMG.reachable_iff_goodF`, `Nested.identifyTop_latClose`,
`Nested.idCheck_eq_idCheckF`, `Nested.idCheckF_iff`.
-/

@[expose] public section

open PearlDoCalculus PearlDoCalculus.DAG DoCalculus IdAlgo Identification
open Identification.CFactor

namespace PearlDoCalculus.ADMG

variable {O : Type*} [DecidableEq O] [Fintype O] {A : ADMG O}

/-- **A good set for `D`**: after fixing everything outside `F`, each vertex of `F` has a
descendant in `D` and lies in the district of a vertex of `D`. -/
def GoodF (A : ADMG O) (D F : Finset O) : Prop :=
  D ⊆ F ∧ (∀ v ∈ F, ∃ d ∈ D, d ∈ (A.fixG Fᶜ).desc v) ∧
    (∀ v ∈ F, ∃ d ∈ D, v ∈ (A.fixG Fᶜ).dis d)

/-- `D` is joined by arcs inside itself. -/
def BiConn (A : ADMG O) (D : Finset O) : Prop :=
  ∀ d ∈ D, ∀ d' ∈ D, d' ∈ (A.fixG Dᶜ).dis d

theorem notMem_of_mem_desc_fixG {W : Finset O} {r t : O} (hr : r ∉ W)
    (h : t ∈ (A.fixG W).desc r) : t ∉ W := by
  have h' := mem_desc.mp h
  clear h
  induction h' with
  | refl => exact hr
  | tail _ hbc _ => exact hbc.2

/-- **The first vertex of `S` in a valid sequence** is fixable after a set that adds to `W`
only vertices of the sequence outside `S`. -/
theorem first_fixable (S : Finset O) :
    ∀ (l : List O) (W : Finset O), A.ValidSeq W l → (∃ x ∈ l, x ∈ S) →
      ∃ v ∈ S, ∃ W', W ⊆ W' ∧ W' ⊆ W ∪ l.toFinset ∧ (∀ w ∈ W', w ∉ W → w ∉ S) ∧
        A.Fixable W' v := by
  intro l
  induction l with
  | nil => rintro W _ ⟨x, hx, _⟩; simp at hx
  | cons r l ih =>
    rintro W hl ⟨x, hx, hxS⟩
    obtain ⟨hr, hl'⟩ := validSeq_cons.mp hl
    by_cases hrS : r ∈ S
    · exact ⟨r, hrS, W, subset_rfl, Finset.subset_union_left, fun w hw hn => absurd hw hn, hr⟩
    · have hxl : x ∈ l := by
        rcases List.mem_cons.mp hx with rfl | h
        · exact absurd hxS hrS
        · exact h
      obtain ⟨v, hv, W', h1, h2, h3, h4⟩ := ih (insert r W) hl' ⟨x, hxl, hxS⟩
      refine ⟨v, hv, W', (Finset.subset_insert r W).trans h1, fun w hw => ?_, fun w hw hn => ?_,
        h4⟩
      · rcases Finset.mem_union.mp (h2 hw) with h | h
        · rcases Finset.mem_insert.mp h with rfl | h
          · exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_cons_self ..))
          · exact Finset.mem_union_left _ h
        · exact Finset.mem_union_right _
            (List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp h)))
      · by_cases hwr : w = r
        · exact hwr ▸ hrS
        · exact h3 w hw fun h => (Finset.mem_insert.mp h).elim hwr hn

/-- **Reachability as the uniqueness of a good set**: for `D` joined by arcs inside itself,
`D` is reachable exactly when it is its only good set. -/
theorem reachable_iff_goodF {D : Finset O} (hD : A.BiConn D) :
    A.Reachable D ↔ ∀ F, A.GoodF D F → F = D := by
  constructor
  · rintro ⟨l, hl, hlD⟩ F hF
    by_contra hne
    have hex : ∃ x ∈ l, x ∈ F \ D := by
      by_contra hc
      apply hne
      refine Finset.Subset.antisymm (fun x hxF => ?_) hF.1
      by_contra hxD
      exact hc ⟨x, List.mem_toFinset.mp (hlD ▸ Finset.mem_compl.mpr hxD),
        Finset.mem_sdiff.mpr ⟨hxF, hxD⟩⟩
    obtain ⟨v, hv, W', -, h2, h3, h4⟩ := first_fixable (F \ D) l ∅ hl hex
    obtain ⟨hvF, hvD⟩ := Finset.mem_sdiff.mp hv
    have hW'F : W' ⊆ Fᶜ := by
      intro w hw
      have hwD : w ∉ D := by
        have := h2 hw
        rw [Finset.empty_union, hlD] at this
        exact Finset.mem_compl.mp this
      refine Finset.mem_compl.mpr fun hwF => h3 w hw (Finset.notMem_empty w)
        (Finset.mem_sdiff.mpr ⟨hwF, hwD⟩)
    have hfix := fixable_mono hW'F (fun h => Finset.mem_compl.mp h hvF) h4
    obtain ⟨_, hfx⟩ := fixable_iff.mp hfix
    obtain ⟨d, hdD, hdesc⟩ := hF.2.1 v hvF
    obtain ⟨d0, hd0D, hvdis⟩ := hF.2.2 v hvF
    have hd : d ∈ (A.fixG Fᶜ).dis d0 :=
      dis_fixG_mono (Finset.compl_subset_compl.mpr hF.1) d0 (hD d0 hd0D d hdD)
    have hdv : d = v := hfx d hdesc (by rw [dis_eq_of_mem hvdis]; exact hd)
    exact hvD (hdv ▸ hdD)
  · intro h
    set Wf := (A.fixRound D)^[Dᶜ.card] ∅ with hWf
    have hfixpt : ∀ r, r ∉ D → A.Fixable Wf r → r ∈ Wf := fun r hrD hr => by
      have hfp : A.fixRound D Wf = Wf := fixRound_fix D
      rw [← hfp]
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrD, hr⟩)
    have hWfD : Wf ⊆ Dᶜ := fixRound_iter_subset D _
    have hgood : A.GoodF D Wfᶜ := by
      unfold GoodF
      rw [compl_compl]
      refine ⟨fun d hd => Finset.mem_compl.mpr fun h => Finset.mem_compl.mp (hWfD h) hd,
        ?_, ?_⟩
      · by_contra hc
        push Not at hc
        set N := Wfᶜ.filter (fun v => ∀ d ∈ D, d ∉ (A.fixG Wf).desc v) with hN
        obtain ⟨v0, hv0, hv0'⟩ := hc
        obtain ⟨v, hvN, hmax⟩ := Finset.exists_max_image N A.rank
          ⟨v0, Finset.mem_filter.mpr ⟨hv0, hv0'⟩⟩
        obtain ⟨hvW, hvd⟩ := Finset.mem_filter.mp hvN
        have hvW' : v ∉ Wf := Finset.mem_compl.mp hvW
        have hvD : v ∉ D := fun h => hvd v h (self_mem_desc v)
        refine Finset.mem_compl.mp hvW (hfixpt v hvD (fixable_iff.mpr ⟨hvW', fun t ht _ => ?_⟩))
        have htN : t ∈ N := Finset.mem_filter.mpr
          ⟨Finset.mem_compl.mpr (notMem_of_mem_desc_fixG hvW' ht),
            fun d hd hdt => hvd d hd (desc_trans ht hdt)⟩
        exact eq_of_mem_desc_rank ht (hmax t htN)
      · by_contra hc
        push Not at hc
        set N := Wfᶜ.filter (fun v => ∀ d ∈ D, v ∉ (A.fixG Wf).dis d) with hN
        obtain ⟨v0, hv0, hv0'⟩ := hc
        obtain ⟨v, hvN, hmax⟩ := Finset.exists_max_image N A.rank
          ⟨v0, Finset.mem_filter.mpr ⟨hv0, hv0'⟩⟩
        obtain ⟨hvW, hvd⟩ := Finset.mem_filter.mp hvN
        have hvW' : v ∉ Wf := Finset.mem_compl.mp hvW
        have hvD : v ∉ D := fun h => hvd v h (self_mem_dis v)
        refine Finset.mem_compl.mp hvW (hfixpt v hvD (fixable_iff.mpr ⟨hvW', fun t ht htd => ?_⟩))
        have htN : t ∈ N := Finset.mem_filter.mpr
          ⟨Finset.mem_compl.mpr (notMem_of_mem_dis_fixG hvW' htd),
            fun d hd hdt => hvd d hd (dis_trans hdt (dis_symm htd))⟩
        exact eq_of_mem_desc_rank ht (hmax t htN)
    have hWeq : Wf = Dᶜ := by
      have := h _ hgood
      rw [← this, compl_compl]
    obtain ⟨l, hl, hlW⟩ := exists_validSeq_fixRound (A := A) D Dᶜ.card
    exact ⟨l, hl, hlW.trans hWeq⟩

end PearlDoCalculus.ADMG

namespace PearlDoCalculus.Nested

variable {V : Type*} [DecidableEq V] [Fintype V] {G : DAG V} {U : Finset V}

theorem cutIn_edge {X : Finset V} {a b : V} : (cutIn G X).edge a b ↔ G.edge a b ∧ b ∉ X :=
  Iff.rfl

/-! ## Good sets in `G` and in the projection -/

/-- **The `latClose` of a good observed set is good in `G`.** -/
theorem good_of_goodF (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u) {D F : Finset {v // v ∉ U}}
    (hF : (ADMG.proj G U).GoodF D F) :
    ADMG.Good G U (latClose G U D) (latClose G U F) := by
  set A := ADMG.proj G U
  set T := latClose G U F
  have hC : latClose G U D ⊆ T := latClose_mono hF.1
  have hobsT : ∀ o : {v // v ∉ U}, o ∈ F → o.1 ∈ T := fun o ho => (mem_latClose_obs o.2).mpr ho
  refine ⟨hC, Finset.Subset.antisymm (ancIn_subset G T _ hC) ?_,
    Finset.Subset.antisymm (ccIn_subset G U T _ hC) ?_⟩
  · have hobs : ∀ o ∈ F, o.1 ∈ ancIn G T (latClose G U D) := by
      intro o ho
      obtain ⟨d, hdD, hd⟩ := hF.2.1 o ho
      have key : ∀ a, Relation.ReflTransGen (A.fixG Fᶜ).dir a d → a ∈ F →
          a.1 ∈ ancIn G T (latClose G U D) := by
        intro a h
        induction h using Relation.ReflTransGen.head_induction_on with
        | refl => exact fun _ => anc_sup G T _ ((mem_latClose_obs d.2).mpr hdD)
        | @head a c hab _ ih =>
          intro haF
          have hcF : c ∈ F := by simpa using hab.2
          exact anc_closed G T _ hC _ (hobsT _ haF) ⟨_, ih hcF, (proj_dir hroot).mp hab.1⟩
      exact key o (ADMG.mem_desc.mp hd) ho
    intro v hv
    by_cases hvU : v ∈ U
    · obtain ⟨o, ho, e⟩ := (mem_latClose_lat hvU).mp hv
      exact anc_closed G T _ hC v hv ⟨o.1, hobs o ho, e⟩
    · exact hobs ⟨v, hvU⟩ ((mem_latClose_obs hvU).mp hv)
  · have hobs : ∀ o ∈ F, o.1 ∈ ccIn G U T (latClose G U D) := by
      intro o ho
      obtain ⟨d, hdD, hd⟩ := hF.2.2 o ho
      have h' := ADMG.mem_dis.mp hd
      clear hd ho
      induction h' with
      | refl => exact cc_sup G U T _ ((mem_latClose_obs d.2).mpr hdD)
      | @tail b c _ hbc ih =>
        obtain ⟨hbi, _, hcF⟩ := hbc
        obtain ⟨_, u, hu, eb, ec⟩ := (proj_bi hroot).mp hbi
        have hcF' : c ∈ F := by simpa using hcF
        have huT : u ∈ T := (mem_latClose_lat hu).mpr ⟨c, hcF', ec⟩
        have huC := cc_closed G U T _ hC u huT ⟨b.1, ih, Or.inr ⟨hu, eb⟩⟩
        exact cc_closed G U T _ hC c.1 (hobsT c hcF') ⟨u, huC, Or.inl ⟨hu, ec⟩⟩
    intro v hv
    by_cases hvU : v ∈ U
    · obtain ⟨o, ho, e⟩ := (mem_latClose_lat hvU).mp hv
      exact cc_closed G U T _ hC v hv ⟨o.1, hobs o ho, Or.inr ⟨hvU, e⟩⟩
    · exact hobs ⟨v, hvU⟩ ((mem_latClose_obs hvU).mp hv)

/-- The observed vertices of a set of vertices of `V`. -/
def obsPart (U : Finset V) (F : Finset V) : Finset {v // v ∉ U} :=
  Finset.univ.filter (fun o => o.1 ∈ F)

theorem mem_obsPart {F : Finset V} {o : {v // v ∉ U}} : o ∈ obsPart U F ↔ o.1 ∈ F := by
  simp [obsPart]

/-- **A good set of `G` has a good observed part**, and its latents point into it. -/
theorem goodF_of_good (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u) {D : Finset {v // v ∉ U}}
    {F : Finset V} (hF : ADMG.Good G U (latClose G U D) F) :
    (ADMG.proj G U).GoodF D (obsPart U F) ∧ ∀ u ∈ F, u ∈ U → u ∈ latClose G U (obsPart U F) := by
  classical
  set A := ADMG.proj G U
  set Fo := obsPart U F
  obtain ⟨hC, hanc, hcc⟩ := hF
  have hDF : ∀ d ∈ D, d.1 ∈ F := fun d hd => hC ((mem_latClose_obs d.2).mpr hd)
  refine ⟨⟨fun d hd => mem_obsPart.mpr (hDF d hd), ?_, ?_⟩, ?_⟩
  · set B := F.filter (fun v => v ∈ U ∨ ∃ h : v ∉ U, ∃ d ∈ D, d ∈ (A.fixG Foᶜ).desc ⟨v, h⟩)
    have hB : ancIn G F (latClose G U D) ⊆ B := by
      refine ADMG.ancIn_subset_of G (fun v hv => Finset.mem_filter.mpr ⟨hC hv, ?_⟩)
        fun v hvF a ha e => Finset.mem_filter.mpr ⟨hvF, ?_⟩
      · by_cases hvU : v ∈ U
        · exact Or.inl hvU
        · exact Or.inr ⟨hvU, _, (mem_latClose_obs hvU).mp hv, ADMG.self_mem_desc _⟩
      · by_cases hvU : v ∈ U
        · exact Or.inl hvU
        · have haU : a ∉ U := fun h => hroot a h v e
          obtain ⟨haF, hcase⟩ := Finset.mem_filter.mp ha
          rcases hcase with h | ⟨_, d, hd, hdesc⟩
          · exact absurd h haU
          · refine Or.inr ⟨hvU, d, hd, ADMG.mem_desc.mpr (Relation.ReflTransGen.head ?_
              (ADMG.mem_desc.mp hdesc))⟩
            exact ⟨(proj_dir hroot).mpr e, fun h => Finset.mem_compl.mp h
              (mem_obsPart.mpr haF)⟩
    intro o ho
    have := hB (hanc.symm ▸ mem_obsPart.mp ho)
    rcases (Finset.mem_filter.mp this).2 with h | ⟨_, d, hd, hdesc⟩
    · exact absurd h o.2
    · exact ⟨d, hd, hdesc⟩
  · set B := F.filter (fun v => (v ∈ U ∧ ∃ o : {v // v ∉ U}, o.1 ∈ F ∧ G.edge v o.1 ∧
        ∃ d ∈ D, o ∈ (A.fixG Foᶜ).dis d) ∨
      (∃ h : v ∉ U, ∃ d ∈ D, (⟨v, h⟩ : {v // v ∉ U}) ∈ (A.fixG Foᶜ).dis d))
    have hB : ccIn G U F (latClose G U D) ⊆ B := by
      refine ADMG.ccIn_subset_of G U (fun v hv => Finset.mem_filter.mpr ⟨hC hv, ?_⟩)
        fun w hwF b hb hr => Finset.mem_filter.mpr ⟨hwF, ?_⟩
      · by_cases hvU : v ∈ U
        · obtain ⟨d, hd, e⟩ := (mem_latClose_lat hvU).mp hv
          exact Or.inl ⟨hvU, d, hDF d hd, e, d, hd, ADMG.self_mem_dis d⟩
        · exact Or.inr ⟨hvU, _, (mem_latClose_obs hvU).mp hv, ADMG.self_mem_dis _⟩
      · obtain ⟨hbF, hcase⟩ := Finset.mem_filter.mp hb
        rcases hr with ⟨hbU, e⟩ | ⟨hwU, e⟩
        · have hwU : w ∉ U := fun h => hroot w h b e
          rcases hcase with ⟨_, o, hoF, eo, d, hd, hod⟩ | ⟨h, _⟩
          · refine Or.inr ⟨hwU, d, hd, ?_⟩
            by_cases hwo : (⟨w, hwU⟩ : {v // v ∉ U}) = o
            · exact hwo ▸ hod
            · refine ADMG.mem_dis.mpr ((ADMG.mem_dis.mp hod).tail ⟨(proj_bi hroot).mpr
                ⟨Ne.symm hwo, b, hbU, eo, e⟩, ?_, ?_⟩)
              · exact fun h => Finset.mem_compl.mp h (mem_obsPart.mpr hoF)
              · exact fun h => Finset.mem_compl.mp h (mem_obsPart.mpr hwF)
          · exact absurd hbU h
        · have hbU : b ∉ U := fun h => hroot b h w e
          rcases hcase with ⟨h, _⟩ | ⟨_, d, hd, hbd⟩
          · exact absurd h hbU
          · exact Or.inl ⟨hwU, ⟨b, hbU⟩, hbF, e, d, hd, hbd⟩
    intro o ho
    have := hB (hcc.symm ▸ mem_obsPart.mp ho)
    rcases (Finset.mem_filter.mp this).2 with ⟨h, _⟩ | ⟨_, d, hd, hod⟩
    · exact absurd h o.2
    · exact ⟨d, hd, hod⟩
  · set B := F.filter (fun v => v ∈ U → ∃ o : {v // v ∉ U}, o.1 ∈ F ∧ G.edge v o.1)
    have hB : ancIn G F (latClose G U D) ⊆ B := by
      refine ADMG.ancIn_subset_of G (fun v hv => Finset.mem_filter.mpr ⟨hC hv, fun hvU => ?_⟩)
        fun v hvF a ha e => Finset.mem_filter.mpr ⟨hvF, fun hvU => ?_⟩
      · obtain ⟨d, hd, e⟩ := (mem_latClose_lat hvU).mp hv
        exact ⟨d, hDF d hd, e⟩
      · have haU : a ∉ U := fun h => hroot a h v e
        exact ⟨⟨a, haU⟩, (Finset.mem_filter.mp ha).1, e⟩
    intro u hu huU
    obtain ⟨o, hoF, e⟩ := (Finset.mem_filter.mp (hB (hanc.symm ▸ hu))).2 huU
    exact (mem_latClose_lat huU).mpr ⟨o, mem_obsPart.mpr hoF, e⟩

/-- **IDENTIFY on `latClose D` decides the reachability of `D`**, for `D` joined by arcs
inside itself and root latents. -/
theorem identifyTop_latClose (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u)
    {D : Finset {v // v ∉ U}} (hD : (ADMG.proj G U).BiConn D) :
    identifyTop G U (latClose G U D) = true ↔ (ADMG.proj G U).Reachable D := by
  rw [ADMG.identifyTop_iff, ADMG.reachable_iff_goodF hD]
  constructor
  · intro h F hF
    have he := h _ (good_of_goodF hroot hF)
    ext o
    rw [← mem_latClose_obs (G := G) o.2, he, mem_latClose_obs o.2]
  · intro h F hF
    obtain ⟨hgood, hlat⟩ := goodF_of_good hroot hF
    have hFo := h _ hgood
    refine Finset.Subset.antisymm (fun v hv => ?_) hF.1
    by_cases hvU : v ∈ U
    · rw [← hFo]
      exact hlat v hv hvU
    · rw [mem_latClose_obs hvU, ← hFo]
      exact mem_obsPart.mpr hv

/-! ## The ancestors and blocks of `idCheck` -/

section check

variable (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u) {X Y : Finset {v // v ∉ U}}
include hroot

omit hroot in
theorem notMem_of_mem_ystar (hXY : Disjoint X Y) {o : {v // v ∉ U}}
    (h : o ∈ (ADMG.proj G U).ystar X Y) : o ∉ X := by
  obtain ⟨y, hy, hr⟩ := ADMG.mem_ystar.mp h
  rcases Relation.ReflTransGen.cases_tail hr with rfl | ⟨b, _, hb⟩
  · exact Finset.disjoint_right.mp hXY hy
  · exact hb.2

/-- **The observed ancestors of `Y` in `G_{X̄}`, outside `X`, are `Y*`.** -/
theorem mem_ancIn_cut_iff (hXY : Disjoint X Y) {v : V} (hvU : v ∉ U) :
    (v ∈ ancIn (cutIn G (X.map (Function.Embedding.subtype _))) Finset.univ
        (Y.map (Function.Embedding.subtype _)) ∧ v ∉ X.map (Function.Embedding.subtype _)) ↔
      (⟨v, hvU⟩ : {v // v ∉ U}) ∈ (ADMG.proj G U).ystar X Y := by
  classical
  set Xh := X.map (Function.Embedding.subtype _)
  set Yh := Y.map (Function.Embedding.subtype _)
  set K := cutIn G Xh
  constructor
  · rintro ⟨hv, hvX⟩
    set B := Finset.univ.filter (fun v => v ∈ U ∨ v ∈ Xh ∨
      ∃ h : v ∉ U, (⟨v, h⟩ : {v // v ∉ U}) ∈ (ADMG.proj G U).ystar X Y)
    have hB : ancIn K Finset.univ Yh ⊆ B := by
      refine ADMG.ancIn_subset_of K (fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
        fun w _ a ha e => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      · obtain ⟨o, ho, rfl⟩ := Finset.mem_map.mp hy
        exact Or.inr (Or.inr ⟨o.2, ADMG.mem_ystar.mpr ⟨o, ho, .refl⟩⟩)
      · by_cases hwU : w ∈ U
        · exact Or.inl hwU
        by_cases hwX : w ∈ Xh
        · exact Or.inr (Or.inl hwX)
        obtain ⟨e, haX⟩ := cutIn_edge.mp e
        have haU : a ∉ U := fun h => hroot a h w e
        rcases (Finset.mem_filter.mp ha).2 with h | h | ⟨_, hay⟩
        · exact absurd h haU
        · exact absurd h haX
        · obtain ⟨y, hy, hr⟩ := ADMG.mem_ystar.mp hay
          refine Or.inr (Or.inr ⟨hwU, ADMG.mem_ystar.mpr ⟨y, hy, hr.tail ⟨?_, ?_⟩⟩⟩)
          · exact (proj_dir hroot).mpr e
          · exact fun h => hwX ((mem_map_subtype hwU).mpr h)
    rcases (Finset.mem_filter.mp (hB hv)).2 with h | h | ⟨_, h⟩
    · exact absurd h hvU
    · exact absurd h hvX
    · exact h
  · intro h
    obtain ⟨y, hy, hr⟩ := ADMG.mem_ystar.mp h
    have key : ∀ o, Relation.ReflTransGen ((ADMG.proj G U).upOut X) y o →
        o.1 ∈ ancIn K Finset.univ Yh ∧ o ∉ X := by
      intro o hr
      induction hr with
      | refl =>
        exact ⟨anc_sup K _ _ ((mem_map_subtype y.2).mpr hy), Finset.disjoint_right.mp hXY hy⟩
      | @tail b a _ hba ih =>
        refine ⟨anc_closed K _ _ (Finset.subset_univ _) a.1 (Finset.mem_univ _)
          ⟨b.1, ih.1, cutIn_edge.mpr ⟨(proj_dir hroot).mp hba.1, fun h' =>
            ih.2 ((mem_map_subtype b.2).mp h')⟩⟩, hba.2⟩
    obtain ⟨h1, h2⟩ := key _ hr
    exact ⟨h1, fun h' => h2 ((mem_map_subtype hvU).mp h')⟩

/-- **The c-component of `y` among the ancestors in `G_{X̄}`** is the `latClose` of the
district of `y` in `Y*`. -/
theorem ccIn_cut_eq (hXY : Disjoint X Y) {o : {v // v ∉ U}}
    (ho : o ∈ (ADMG.proj G U).ystar X Y) :
    ccIn (cutIn G (X.map (Function.Embedding.subtype _))) U
        (ancIn (cutIn G (X.map (Function.Embedding.subtype _))) Finset.univ
          (Y.map (Function.Embedding.subtype _))) {o.1} =
      latClose G U (((ADMG.proj G U).fixG ((ADMG.proj G U).ystar X Y)ᶜ).dis o) := by
  set Xh := X.map (Function.Embedding.subtype _)
  set Yh := Y.map (Function.Embedding.subtype _)
  set K := cutIn G Xh
  set S := ancIn K Finset.univ Yh
  set Ys := (ADMG.proj G U).ystar X Y
  set D := ((ADMG.proj G U).fixG Ysᶜ).dis o
  have hoW : o ∉ Ysᶜ := fun h => Finset.mem_compl.mp h ho
  have hDY : D ⊆ Ys := dis_subset_compl ho
  have hSobs : ∀ c ∈ Ys, c.1 ∈ S ∧ c.1 ∉ Xh := fun c hc =>
    (mem_ancIn_cut_iff hroot hXY c.2).mpr hc
  have hoS : {o.1} ⊆ S := Finset.singleton_subset_iff.mpr (hSobs o ho).1
  apply Finset.Subset.antisymm
  · refine ADMG.ccIn_subset_of K U (Finset.singleton_subset_iff.mpr
      ((mem_latClose_obs o.2).mpr (ADMG.self_mem_dis o))) fun w hwS b hb hr => ?_
    rcases hr with ⟨hbU, e⟩ | ⟨hwU, e⟩
    · obtain ⟨e, hwX⟩ := cutIn_edge.mp e
      have hwU : w ∉ U := fun h => hroot w h b e
      have hwY : (⟨w, hwU⟩ : {v // v ∉ U}) ∈ Ys := (mem_ancIn_cut_iff hroot hXY hwU).mp ⟨hwS, hwX⟩
      obtain ⟨d, hd, ed⟩ := (mem_latClose_lat hbU).mp hb
      exact (mem_latClose_obs hwU).mpr (dis_bi_closed hroot hoW d hd _
        (fun h => Finset.mem_compl.mp h hwY) b hbU ed e)
    · obtain ⟨e, _⟩ := cutIn_edge.mp e
      have hbU : b ∉ U := fun h => hroot b h w e
      exact (mem_latClose_lat hwU).mpr ⟨⟨b, hbU⟩, (mem_latClose_obs hbU).mp hb, e⟩
  · have hlatS : ∀ u ∈ U, ∀ c ∈ Ys, G.edge u c.1 → u ∈ S := fun u _ c hc e =>
      anc_closed K _ _ (Finset.subset_univ _) u (Finset.mem_univ _)
        ⟨c.1, (hSobs c hc).1, cutIn_edge.mpr ⟨e, (hSobs c hc).2⟩⟩
    have hobs : ∀ c ∈ D, c.1 ∈ ccIn K U S {o.1} := by
      intro c hc
      have h' := ADMG.mem_dis.mp hc
      induction h' with
      | refl => exact cc_sup K U S _ (Finset.mem_singleton_self _)
      | @tail b c hob hbc ih =>
        obtain ⟨hbi, hbW, hcW⟩ := hbc
        obtain ⟨_, u, hu, eb, ec⟩ := (proj_bi hroot).mp hbi
        have hbY : b ∈ Ys := by simpa using hbW
        have hcY : c ∈ Ys := by simpa using hcW
        have huS := hlatS u hu c hcY ec
        have huC := cc_closed K U S _ hoS u huS
          ⟨b.1, ih (ADMG.mem_dis.mpr hob), Or.inr ⟨hu, cutIn_edge.mpr ⟨eb, (hSobs b hbY).2⟩⟩⟩
        exact cc_closed K U S _ hoS c.1 (hSobs c hcY).1
          ⟨u, huC, Or.inl ⟨hu, cutIn_edge.mpr ⟨ec, (hSobs c hcY).2⟩⟩⟩
    intro v hv
    by_cases hvU : v ∈ U
    · obtain ⟨d, hd, e⟩ := (mem_latClose_lat hvU).mp hv
      exact cc_closed K U S _ hoS v (hlatS v hvU d (hDY hd) e)
        ⟨d.1, hobs d hd, Or.inr ⟨hvU, cutIn_edge.mpr ⟨e, (hSobs d (hDY hd)).2⟩⟩⟩
    · exact hobs ⟨v, hvU⟩ ((mem_latClose_obs hvU).mp hv)

omit hroot in
/-- The districts of `Y*` are joined by arcs inside themselves. -/
theorem biConn_dis {A : ADMG {v // v ∉ U}} {W : Finset {v // v ∉ U}} {o : {v // v ∉ U}}
    (ho : o ∉ W) : A.BiConn ((A.fixG W).dis o) := by
  unfold ADMG.BiConn
  intro d hd d' hd'
  have h1 : (A.fixG ((A.fixG W).dis o)ᶜ).dis o = (A.fixG W).dis o := ADMG.dis_fixG_compl ho
  have hd2 : d ∈ (A.fixG ((A.fixG W).dis o)ᶜ).dis o := by
    rw [h1]
    exact hd
  rw [ADMG.dis_eq_of_mem hd2, h1]
  exact hd'

/-- **The ID check is the fixing check**, for root latents. -/
theorem idCheck_eq_idCheckF (hXY : Disjoint X Y) :
    idCheck G U (X.map (Function.Embedding.subtype _)) (Y.map (Function.Embedding.subtype _)) =
      (ADMG.proj G U).idCheckF X Y := by
  rw [Bool.eq_iff_iff, ADMG.idCheckF_iff_reachable]
  unfold idCheck
  rw [decide_eq_true_iff]
  constructor
  · intro h D hD
    obtain ⟨o, ho, rfl⟩ := Finset.mem_image.mp hD
    have hoW : o ∉ ((ADMG.proj G U).ystar X Y)ᶜ := fun h' => Finset.mem_compl.mp h' ho
    obtain ⟨h1, h2⟩ := (mem_ancIn_cut_iff hroot hXY o.2).mpr ho
    have := h o.1 h1 o.2 h2
    rw [ccIn_cut_eq hroot hXY ho] at this
    exact (identifyTop_latClose hroot (biConn_dis hoW)).mp this
  · intro h v hv hvU hvX
    have ho := (mem_ancIn_cut_iff hroot hXY hvU).mp ⟨hv, hvX⟩
    have hoW : (⟨v, hvU⟩ : {v // v ∉ U}) ∉ ((ADMG.proj G U).ystar X Y)ᶜ :=
      fun h' => Finset.mem_compl.mp h' ho
    rw [show v = (⟨v, hvU⟩ : {v // v ∉ U}).1 from rfl, ccIn_cut_eq hroot hXY ho]
    exact (identifyTop_latClose hroot (biConn_dis hoW)).mpr
      (h _ (Finset.mem_image_of_mem _ ho))

/-- **ID completeness, read through fixing**: for root latents, `P(Y | do(X))` is
identifiable for all value types exactly when every district of `Y*` is reachable. -/
theorem idCheckF_iff (hXY : Disjoint X Y) :
    (ADMG.proj G U).idCheckF X Y = true ↔
      ∀ (α : V → Type) [∀ v, Nonempty (α v)],
        Identifiable G α Uᶜ (X.map (Function.Embedding.subtype _))
          (Y.map (Function.Embedding.subtype _)) := by
  rw [← idCheck_eq_idCheckF hroot hXY]
  exact Hedge.idCheck_iff G U _ _ hroot (map_subtype_subset X) (map_subtype_subset Y)
    fun y hy hyX => by
      obtain ⟨o, ho, rfl⟩ := Finset.mem_map.mp hy
      exact Finset.disjoint_right.mp hXY ho ((mem_map_subtype o.2).mp hyX)

end check

end PearlDoCalculus.Nested
