/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.Nested.Markov
public import PearlDoCalculus.ADMG.MSepComplete
public import PearlDoCalculus.Graphoid.DSep

/-!
# Laws of latent DAGs are globally nested Markov

`docs/design-phase3.md`, item 3, the source's `thm:dags_in_nested`: for a DAG whose latents
are roots, the positive observed law of every model obeys the global nested Markov property
for the latent projection (`nestedMarkov_lat`).

**The graph.** In `G^{|W}` (`augW`) the fixed vertices form a hub: no edge points into
them, their arcs join them only to each other, and every two of them are joined. So if
both `X` and `Y` are m-connected to a fixed vertex outside `Z`, they are m-connected to
each other (`hub_connect`, by the ball: a run from `x` reaches a fixed vertex `v` it may
leave by any edge, `hub_source`, and from there the arcs of the hub lead into a run that
ends at `y`). So an m-separation of `X` and `Y` given `Z` separates one of them from the
fixed vertices outside `Z` too (`augW_split`), and without the added arcs
(`msep_of_augW`). After fixing `W`, the projection is the projection of `G_{W̄}`
(`fixG_proj`).

**The law.** Let the fixed vertices be random: `softDo M X π` replaces the kernel of each
vertex of `X` by a law `π` with no parents, on `G_{X̄}`. With positive `π` (the observed
marginals of `M`, `obsMarg`), its observed law is the fixed kernel times `∏ π`
(`softDo_marginal`), positive. If `X` is m-separated from `Y` and from the fixed
vertices outside `Z`, given `Z`, d-separation gives `X ⊥ Y ∪ (W ∖ Z) | Z` in it; dividing
out `∏ π`, the conditional of `X` in the kernel is the ratio of its marginals on `X ∪ Z`
and `Z`, a function of `X ∪ Z` (`funOf_lat`).

**Main definitions.** `ADMG.ballFrom`, `Nested.softDo`, `Nested.obsMarg`.

**Main results.** `ADMG.hub_connect`, `ADMG.augW_split`, `Nested.fixG_proj`,
`Nested.nestedMarkov_lat`.
-/

@[expose] public section

open PearlDoCalculus PearlDoCalculus.DAG PearlDoCalculus.DAG.CausalModel
open scoped ENNReal

namespace PearlDoCalculus.ADMG

variable {O : Type*} [DecidableEq O] [Fintype O]

/-- **m-separation is symmetric**, for vertices outside `Z`. -/
theorem msep_symm {A : ADMG O} {Z : Finset O} {x y : O} (hx : x ∉ Z) (hy : y ∉ Z)
    (h : A.MSep Z x y) : A.MSep Z y x := by
  have hxy : x ≠ y := ((msep_iff_ball A Z x y).mp h).1
  rw [← msepSet_singleton, msepSet_iff_dsepSet] at h ⊢
  exact Graphoid.dsep_symm (by simpa using hx) (by simpa using hy) (by simpa using hxy) h

/-- The states the ball reaches from `x`. -/
def ballFrom (A : ADMG O) (Z : Finset O) (x : O) (t : O × Bool) : Prop :=
  ∃ s, A.mStart x s ∧ Relation.ReflTransGen (A.mNext Z) s t

section hub

variable {A : ADMG O} {Z H : Finset O}

theorem pass_false {o : Bool} {m : O} (hm : m ∉ Z) : A.pass Z false o m := by
  cases o <;> exact hm

/-- From a vertex outside `Z` that the ball reaches with a tail, or from its start, it
leaves by any edge. -/
theorem ballFrom_of_free {x v : O} (hv : v ∉ Z) (hfree : v = x ∨ A.ballFrom Z x (v, false))
    {t : O × Bool} (ht : ∃ o, A.Step v t.1 o t.2) : A.ballFrom Z x t := by
  rcases hfree with rfl | ⟨s, hs, hr⟩
  · exact ⟨t, ht, .refl⟩
  · obtain ⟨o, hst⟩ := ht
    exact ⟨s, hs, hr.tail ⟨o, hst, pass_false hv⟩⟩

variable (h1 : ∀ c, ∀ w ∈ H, ¬ A.dir c w) (h2 : ∀ c w, w ∈ H → A.bi c w → c ∈ H)
include h1 h2

/-- **A run that reaches the hub has a free vertex in it**: a vertex of the hub outside `Z`
that is the start, or that the ball reaches with a tail. -/
theorem hub_source {x w : O} (hx : x ∉ Z) (hw : w ∈ H) (hwZ : w ∉ Z)
    (h : ¬ A.MSep Z x w) : ∃ v ∈ H, v ∉ Z ∧ (v = x ∨ A.ballFrom Z x (v, false)) := by
  rw [msep_iff_ball] at h
  by_cases hxw : x = w
  · exact ⟨x, hxw ▸ hw, hx, Or.inl rfl⟩
  push Not at h
  obtain ⟨⟨c, k⟩, hs, j, hr⟩ := h hxw
  have key : ∀ t, Relation.ReflTransGen (A.mNext Z) (c, k) t → t.1 ∈ H →
      (t.1 ∉ Z ∨ t.2 = true) → ∃ v ∈ H, v ∉ Z ∧ (v = x ∨ A.ballFrom Z x (v, false)) := by
    intro t ht
    induction ht with
    | refl =>
      intro hcH hcase
      have hs0 := hs
      obtain ⟨o, hst⟩ := hs
      rcases hst with ⟨e, -, -⟩ | ⟨-, -, hk⟩ | ⟨e, -, -⟩
      · exact absurd e (h1 _ _ hcH)
      · obtain rfl : k = false := hk
        rcases hcase with hz | hz
        · exact ⟨c, hcH, hz, Or.inr ⟨(c, false), hs0, .refl⟩⟩
        · cases hz
      · exact ⟨x, h2 x c hcH e, hx, Or.inl rfl⟩
    | @tail t' t hrt' hnext ih =>
      intro htH hcase
      have hn := hnext
      obtain ⟨o, hst, hpass⟩ := hnext
      rcases hst with ⟨e, -, -⟩ | ⟨-, -, hj⟩ | ⟨e, ho, -⟩
      · exact absurd e (h1 _ _ htH)
      · rcases hcase with hz | hz
        · refine ⟨t.1, htH, hz, Or.inr ⟨(c, k), hs, ?_⟩⟩
          have : t = (t.1, false) := Prod.ext rfl hj
          rw [← this]
          exact hrt'.tail hn
        · rw [hj] at hz
          cases hz
      · have ht'H : t'.1 ∈ H := h2 _ _ htH e
        cases ht'2 : t'.2
        · rw [ht'2, ho] at hpass
          have : t' = (t'.1, false) := Prod.ext rfl ht'2
          exact ⟨t'.1, ht'H, hpass, Or.inr ⟨(c, k), hs, this ▸ hrt'⟩⟩
        · exact ih ht'H (Or.inr ht'2)
  exact key (w, j) hr hw (Or.inl hwZ)

/-- **Two sets that reach the hub reach each other**: if `x` and `y` are m-connected given
`Z` to vertices of the hub outside `Z`, they are m-connected. -/
theorem hub_connect (h3 : ∀ w ∈ H, ∀ w' ∈ H, w ≠ w' → A.bi w w') {x y w w' : O}
    (hx : x ∉ Z) (hy : y ∉ Z) (hxy : x ≠ y) (hw : w ∈ H) (hwZ : w ∉ Z) (hw' : w' ∈ H)
    (hw'Z : w' ∉ Z) (hxw : ¬ A.MSep Z x w) (hyw : ¬ A.MSep Z y w') : ¬ A.MSep Z x y := by
  obtain ⟨v, hvH, hvZ, hfree⟩ := hub_source h1 h2 hx hw hwZ hxw
  have hfree' : ∀ t : O × Bool, (∃ o, A.Step v t.1 o t.2) → A.ballFrom Z x t :=
    fun t ht => ballFrom_of_free hvZ hfree ht
  have hwy : ¬ A.MSep Z w' y := fun h => hyw (msep_symm hw'Z hy h)
  suffices hreach : ∃ k, A.ballFrom Z x (y, k) by
    obtain ⟨k, s, hs, hr⟩ := hreach
    intro hsep
    exact ((msep_iff_ball A Z x y).mp hsep).2 s hs k hr
  have hv_reach : v ≠ x → A.ballFrom Z x (v, false) := fun hvx => hfree.resolve_left hvx
  rw [msep_iff_ball] at hwy
  by_cases hw'y : w' = y
  · subst hw'y
    by_cases hvy : v = w'
    · subst hvy
      exact ⟨false, hv_reach fun h => hxy h.symm⟩
    · exact ⟨true, hfree' (w', true) ⟨true, Or.inr (Or.inr ⟨h3 v hvH w' hw' hvy, rfl, rfl⟩)⟩⟩
  push Not at hwy
  obtain ⟨⟨c, k0⟩, hs, k, hr⟩ := hwy hw'y
  have cont : A.ballFrom Z x (c, k0) → ∃ k, A.ballFrom Z x (y, k) :=
    fun ⟨s, hs', hr'⟩ => ⟨k, s, hs', hr'.trans hr⟩
  obtain ⟨o, hst⟩ := hs
  by_cases hvw' : v = w'
  · subst hvw'
    exact cont (hfree' _ ⟨o, hst⟩)
  have hw'true : A.ballFrom Z x (w', true) :=
    hfree' _ ⟨true, Or.inr (Or.inr ⟨h3 v hvH w' hw' hvw', rfl, rfl⟩)⟩
  rcases hst with ⟨e, -, hk⟩ | ⟨e, -, -⟩ | ⟨e, -, hk⟩
  · obtain ⟨s, hs', hr'⟩ := hw'true
    exact cont ⟨s, hs', hr'.tail ⟨false, Or.inl ⟨e, rfl, hk⟩, hw'Z⟩⟩
  · exact absurd e (h1 _ _ hw')
  · obtain rfl : k0 = true := hk
    have hcH : c ∈ H := h2 _ _ hw' (A.bi_symm _ _ e)
    by_cases hcv : c = v
    · subst hcv
      rcases Relation.ReflTransGen.cases_head hr with heq | ⟨s2, hn, hr2⟩
      · have hcy : c = y := congrArg Prod.fst heq
        exact ⟨false, hcy ▸ hv_reach fun h => hxy (h ▸ hcy)⟩
      · obtain ⟨o2, hst2, -⟩ := hn
        obtain ⟨s, hs', hr'⟩ := hfree' s2 ⟨o2, hst2⟩
        exact ⟨k, s, hs', hr'.trans hr2⟩
    · exact cont (hfree' (c, true) ⟨true, Or.inr (Or.inr ⟨h3 v hvH c hcH (Ne.symm hcv), rfl, rfl⟩)⟩)

end hub

/-- **An m-separation in `G^{|W}` separates one side from the fixed vertices outside
`Z`.** -/
theorem augW_split {A : ADMG O} {W Z X Y : Finset O} (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z)
    (hXY : Disjoint X Y) (h : ((A.fixG W).augW W).MSepSet Z X Y) :
    ((A.fixG W).augW W).MSepSet Z X (W \ Z) ∨ ((A.fixG W).augW W).MSepSet Z Y (W \ Z) := by
  by_contra hc
  push Not at hc
  obtain ⟨hx, hy⟩ := hc
  unfold MSepSet at hx hy
  push Not at hx hy
  obtain ⟨x, hxX, w, hw, hxw⟩ := hx
  obtain ⟨y, hyY, w', hw', hyw⟩ := hy
  obtain ⟨hwW, hwZ⟩ := Finset.mem_sdiff.mp hw
  obtain ⟨hw'W, hw'Z⟩ := Finset.mem_sdiff.mp hw'
  refine hub_connect (A := (A.fixG W).augW W) (H := W) (fun c w hw e => e.2 hw)
    (fun c w hw e => e.elim (fun e => absurd hw e.2.2) (fun e => e.1))
    (fun w hw w' hw' hne => Or.inr ⟨hw, hw', hne⟩) (Finset.disjoint_left.mp hXZ hxX)
    (Finset.disjoint_left.mp hYZ hyY) (fun h => Finset.disjoint_left.mp hXY hxX (h ▸ hyY))
    hwW hwZ hw'W hw'Z hxw hyw (h x hxX y hyY)

/-- **Removing the added arcs keeps an m-separation.** -/
theorem msep_of_augW {A : ADMG O} {W Z : Finset O} {x y : O} (h : (A.augW W).MSep Z x y) :
    A.MSep Z x y := by
  rw [msep_iff_ball] at h ⊢
  have hstep : ∀ a b o j, A.Step a b o j → (A.augW W).Step a b o j := by
    rintro a b o j (h | h | ⟨e, h⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨Or.inl e, h⟩)
  refine ⟨h.1, fun s ⟨o, hs⟩ j hr => h.2 s ⟨o, hstep _ _ _ _ hs⟩ j ?_⟩
  refine Relation.ReflTransGen.mono (fun a b hab => ?_) _ _ hr
  obtain ⟨o, hab, hp⟩ := hab
  exact ⟨o, hstep _ _ _ _ hab, hp⟩

end PearlDoCalculus.ADMG

namespace PearlDoCalculus.Nested

open DoCalculus

variable {V : Type*} [DecidableEq V] [Fintype V] {G : DAG V} {U : Finset V}

/-- **Fixing commutes with the projection**, for root latents: fixing `W` in the
projection of `G` gives the projection of `G_{W̄}`. -/
theorem fixG_proj (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u) (W : Finset {v // v ∉ U}) :
    (ADMG.proj G U).fixG W = ADMG.proj (cutIn G (W.map (Function.Embedding.subtype _))) U := by
  have hroot' : ∀ u ∈ U, ∀ w, ¬ (cutIn G (W.map (Function.Embedding.subtype _))).edge w u :=
    fun u hu w e => hroot u hu w e.1
  have hW : ∀ b : {v // v ∉ U}, b.1 ∈ W.map (Function.Embedding.subtype _) ↔ b ∈ W :=
    fun b => mem_map_subtype b.2
  refine ADMG.ext (fun a b => ?_) (fun a b => ?_) (fun _ => rfl)
  · rw [ADMG.fixG_dir, proj_dir hroot, proj_dir hroot']
    exact ⟨fun ⟨e, hb⟩ => ⟨e, fun h => hb ((hW b).mp h)⟩,
      fun ⟨e, hb⟩ => ⟨e, fun h => hb ((hW b).mpr h)⟩⟩
  · rw [ADMG.fixG_bi, proj_bi hroot, proj_bi hroot']
    constructor
    · rintro ⟨⟨hne, u, hu, ea, eb⟩, ha, hb⟩
      exact ⟨hne, u, hu, ⟨ea, fun h => ha ((hW a).mp h)⟩, ⟨eb, fun h => hb ((hW b).mp h)⟩⟩
    · rintro ⟨hne, u, hu, ⟨ea, ha⟩, ⟨eb, hb⟩⟩
      exact ⟨⟨hne, u, hu, ea, eb⟩, fun h => ha ((hW a).mpr h), fun h => hb ((hW b).mpr h)⟩

omit [Fintype V] in
theorem obsSet_map (S : Finset {v // v ∉ U}) :
    ADMG.obsSet U (S.map (Function.Embedding.subtype _)) = S := by
  ext o
  rw [Finset.mem_subtype]
  exact mem_map_subtype o.2

end PearlDoCalculus.Nested

/-! ## The fixed vertices made random -/

namespace PearlDoCalculus.Nested

open DoCalculus Identification.CFactor

variable {V : Type*} [DecidableEq V] [Fintype V] {α : V → Type*} {G : DAG V} {U : Finset V}

/-- **The fixed vertices made random**: on `G_{X̄}`, each vertex of `X` draws its value
from `π`, with no parents. -/
noncomputable def softDo (M : G.CausalModel α) (X : Finset V) (π : ∀ v, PMF (α v)) :
    (cutIn G X).CausalModel α where
  fin := M.fin
  deq := M.deq
  kernel := fun v p =>
    if hv : v ∈ X then π v
    else M.kernel v (fun u => p ⟨u.1, mem_parents_cutIn.mpr ⟨u.2, hv⟩⟩)

theorem kfac_softDo (M : G.CausalModel α) (X : Finset V) (π : ∀ v, PMF (α v))
    (u : Assignment (α := α) (Finset.univ : Finset V)) (v : V) :
    kfac (softDo M X π) Finset.univ u v =
      if v ∈ X then π v (u ⟨v, Finset.mem_univ v⟩) else kfac M Finset.univ u v := by
  have hc : v ∈ (Finset.univ : Finset V) ∧ (cutIn G X).parents v ⊆ Finset.univ :=
    ⟨Finset.mem_univ v, Finset.subset_univ _⟩
  have hc' : v ∈ (Finset.univ : Finset V) ∧ G.parents v ⊆ Finset.univ :=
    ⟨Finset.mem_univ v, Finset.subset_univ _⟩
  unfold kfac
  simp only [dif_pos hc, dif_pos hc']
  by_cases hv : v ∈ X
  · simp only [softDo, dif_pos hv, if_pos hv]
  · simp only [softDo, dif_neg hv, if_neg hv]
    all_goals rfl

variable [∀ v, Nonempty (α v)]

/-- The factor of the random fixed vertices is the product of their laws. -/
theorem Q_softDo_self (M : G.CausalModel α) (X : Finset V) (hXO : X ⊆ Uᶜ)
    (π : ∀ v, PMF (α v)) (a : Assignment (α := α) Uᶜ) :
    Q (softDo M X π) U X a = ∏ v : {v // v ∈ X}, π v.1 (a ⟨v.1, hXO v.2⟩) := by
  unfold Q
  have hUX : ∀ v, v ∉ U ∩ X := fun v h =>
    Finset.mem_compl.mp (hXO (Finset.mem_inter.mp h).2) (Finset.mem_inter.mp h).1
  have hterm : ∀ w : Assignment (α := α) (U ∩ X),
      ∏ v ∈ X, kfac (softDo M X π) Finset.univ (fill U X a w) v =
        ∏ v : {v // v ∈ X}, π v.1 (a ⟨v.1, hXO v.2⟩) := by
    intro w
    rw [← Finset.prod_coe_sort X]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [kfac_softDo, if_pos v.2, fill_x U X (Finset.mem_compl.mp (hXO v.2)) a w]
  simp_rw [hterm]
  have w0 : Assignment (α := α) (U ∩ X) := fun v => absurd v.2 (hUX v.1)
  exact tsum_eq_single w0 fun w hw => absurd (funext fun v => absurd v.2 (hUX v.1)) hw

/-- `softDo_marginal` for a set `X` of vertices of `V` given by its members. -/
theorem softDo_marginal_aux (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u) (M : G.CausalModel α)
    (F : Finset {v // v ∉ U}) (X : Finset V) (hXO : X ⊆ Uᶜ)
    (hXF : ∀ v (h : v ∉ U), v ∈ X ↔ (⟨v, h⟩ : {v // v ∉ U}) ∈ F)
    (π : ∀ v, PMF (α v)) (a : Assignment (α := α) Uᶜ) :
    (softDo M X π).marginal Uᶜ a =
      Q M U (latClose G U Fᶜ) a * ∏ v : {v // v ∈ X}, π v.1 (a ⟨v.1, hXO v.2⟩) := by
  have hUX : ∀ u ∈ U, u ∉ X := fun u hu h => Finset.mem_compl.mp (hXO h) hu
  have hcl' : IsClosedBlock (cutIn G X) U Xᶜ := by
    intro u hu v e
    exact ⟨fun _ => Finset.mem_compl.mpr (show G.edge u v ∧ v ∉ X from e).2,
      fun _ => Finset.mem_compl.mpr (hUX u hu)⟩
  have h1 : Q (softDo M X π) U Xᶜ a = Q M U Xᶜ a := by
    unfold Q
    refine tsum_congr (fun w => Finset.prod_congr rfl (fun v hv => ?_))
    rw [kfac_softDo, if_neg (Finset.mem_compl.mp hv)]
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
  rw [marginal_factor (softDo M X π) U Xᶜ hcl' a, h1, h2, compl_compl,
    Q_softDo_self M X hXO π a]

/-- **The observed law with the fixed vertices random** is the c-factor of the rest times
the laws of the fixed vertices. -/
theorem softDo_marginal (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u) (M : G.CausalModel α)
    (F : Finset {v // v ∉ U}) (π : ∀ v, PMF (α v)) (a : Assignment (α := α) Uᶜ) :
    (softDo M (F.map (Function.Embedding.subtype _)) π).marginal Uᶜ a =
      Q M U (latClose G U Fᶜ) a *
        ∏ v : {v // v ∈ F.map (Function.Embedding.subtype _)},
          π v.1 (a ⟨v.1, map_subtype_subset F v.2⟩) :=
  softDo_marginal_aux hroot M F _ (map_subtype_subset F) (fun _ h => mem_map_subtype h) π a

/-- The observed marginal of `M` at `v`, a positive law if the observed law is positive. -/
noncomputable def obsMarg (M : G.CausalModel α) (U : Finset V) (v : V) : PMF (α v) :=
  if hv : v ∈ Uᶜ then (M.marginal Uᶜ).map (fun a => a ⟨v, hv⟩)
  else PMF.pure (Classical.arbitrary _)

theorem obsMarg_ne_zero (M : G.CausalModel α) (hpos : ∀ b, M.marginal Uᶜ b ≠ 0) {v : V}
    (hv : v ∈ Uᶜ) (c : α v) : obsMarg M U v c ≠ 0 := by
  classical
  unfold obsMarg
  rw [dif_pos hv, PMF.map_apply]
  let a : Assignment (α := α) Uᶜ := fun w =>
    if h : w.1 = v then cast (congrArg α h.symm) c else Classical.arbitrary _
  have ha : a ⟨v, hv⟩ = c := by simp [a]
  intro h0
  have := ENNReal.tsum_eq_zero.mp h0 a
  rw [if_pos ha.symm] at this
  exact hpos a this

/-- **The observed law with the fixed vertices random is positive.** -/
theorem softDo_pos (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u) (M : G.CausalModel α)
    (hpos : ∀ b, M.marginal Uᶜ b ≠ 0) (F : Finset {v // v ∉ U}) (a : Assignment (α := α) Uᶜ) :
    (softDo M (F.map (Function.Embedding.subtype _)) (obsMarg M U)).marginal Uᶜ a ≠ 0 := by
  rw [softDo_marginal hroot M F _ a]
  exact mul_ne_zero (Q_ne_zero M (isLatClosed_latClose hroot _) hpos a)
    (Finset.prod_ne_zero_iff.mpr fun v _ => obsMarg_ne_zero M hpos (map_subtype_subset F v.2) _)

omit [∀ v, Nonempty (α v)] in
/-- **A marginal of a law on the observed vertices**, on any set of them, is the sum over
the others. -/
theorem map_restrict_eq_tsum' (P : PMF (Assignment (α := α) Uᶜ)) {T : Finset V} (hT : T ⊆ Uᶜ)
    (a : Assignment (α := α) Uᶜ) :
    (P.map (Assignment.restrict hT)) (a.restrict hT) =
      ∑' x' : Assignment (α := α) (Uᶜ \ T), P (updX U (Uᶜ \ T) a x') := by
  classical
  have hD : Uᶜ \ T ⊆ Uᶜ := Finset.sdiff_subset
  have hr : ∀ (a' : Assignment (α := α) Uᶜ) (x' : Assignment (α := α) (Uᶜ \ T)),
      (updX U (Uᶜ \ T) a' x').restrict hT = a'.restrict hT := fun a' x' => by
    funext ⟨v, hv⟩
    have : v ∉ Uᶜ \ T := fun h => (Finset.mem_sdiff.mp h).2 hv
    simp only [Assignment.restrict, updX, dif_neg this]
  rw [PMF.map_apply, tsum_updX U _ hD (a.restrict hD)
    (fun a' => if a.restrict hT = a'.restrict hT then P a' else 0)]
  rw [tsum_eq_single a]
  · rw [if_pos rfl]
    refine tsum_congr fun x' => ?_
    rw [hr, if_pos rfl]
  · intro a' hne
    by_cases h1 : a'.restrict hD = a.restrict hD
    · rw [if_pos h1]
      refine ENNReal.tsum_eq_zero.mpr fun x' => if_neg fun h2 => hne ?_
      rw [hr] at h2
      funext v
      by_cases hv : v.1 ∈ T
      · exact (congrFun h2 ⟨v.1, hv⟩).symm
      · exact congrFun h1 ⟨v.1, Finset.mem_sdiff.mpr ⟨v.2, hv⟩⟩
    · rw [if_neg h1]

/-- **A marginal of the law with the fixed vertices random**, on a set that contains them,
is the marginal of the fixed kernel times the laws of the fixed vertices. -/
theorem marginal_softDo_eq (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u) (M : G.CausalModel α)
    (hpos : ∀ b, M.marginal Uᶜ b ≠ 0) (l : List {v // v ∉ U})
    (hl : (ADMG.proj G U).ValidSeq ∅ l) (π : ∀ v, PMF (α v)) {S : Finset {v // v ∉ U}}
    {T : Finset V} (hT : T ⊆ Uᶜ)
    (hST : ∀ v (h : v ∉ U), v ∈ T ↔
      ((⟨v, h⟩ : {v // v ∉ U}) ∈ S ∨ (⟨v, h⟩ : {v // v ∉ U}) ∈ l.toFinset))
    (x : Assignment (α := obsα α U) Finset.univ) :
    (softDo M (l.toFinset.map (Function.Embedding.subtype _)) π).marginal T
        ((toObs U x).restrict hT) =
      ADMG.margK l.toFinset S ((ADMG.proj G U).fixSeqK ∅ l (obsK U M)) x *
        ∏ v : {v // v ∈ l.toFinset.map (Function.Embedding.subtype _)},
          π v.1 (toObs U x ⟨v.1, map_subtype_subset l.toFinset v.2⟩) := by
  rw [← marginal_restrict _ hT, map_restrict_eq_tsum' _ hT]
  have hconst : ∀ x' : Assignment (α := α) (Uᶜ \ T),
      ∏ v : {v // v ∈ l.toFinset.map (Function.Embedding.subtype _)},
          π v.1 (updX U (Uᶜ \ T) (toObs U x) x' ⟨v.1, map_subtype_subset l.toFinset v.2⟩) =
        ∏ v : {v // v ∈ l.toFinset.map (Function.Embedding.subtype _)},
          π v.1 (toObs U x ⟨v.1, map_subtype_subset l.toFinset v.2⟩) := fun x' =>
    Finset.prod_congr rfl fun v _ => by
      have hvU : v.1 ∉ U := Finset.mem_compl.mp (map_subtype_subset l.toFinset v.2)
      have hvT : v.1 ∈ T := (hST v.1 hvU).mpr (Or.inr ((mem_map_subtype hvU).mp v.2))
      simp only [updX, dif_neg (fun h => (Finset.mem_sdiff.mp h).2 hvT)]
  simp_rw [softDo_marginal hroot M _ π, hconst]
  rw [ENNReal.tsum_mul_right]
  congr 1
  have hq : (ADMG.proj G U).fixSeqK ∅ l (obsK U M) =
      fun z => Q M U (latClose G U l.toFinsetᶜ) (toObs U z) :=
    funext (fixSeqK_eq_Q hroot M hpos l hl)
  rw [hq, ADMG.margK_eq, sumOut_toObs (X' := Uᶜ \ T) Finset.sdiff_subset (fun v h => by
    simp only [Finset.mem_sdiff, Finset.mem_compl, hST v h]
    tauto) _ x]

/-- **The conditional of `X` in the fixed kernel is a function of `X ∪ Z`** when, after
fixing, `X` is m-separated from `Y` and from the fixed vertices outside `Z`, given `Z`.
With the fixed vertices random, d-separation gives `X ⊥ Y ∪ (W ∖ Z) | Z`; the conditional
is then the ratio of the marginals on `X ∪ Z` and `Z`. -/
theorem funOf_lat (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u) (M : G.CausalModel α)
    (hpos : ∀ b, M.marginal Uᶜ b ≠ 0) (l : List {v // v ∉ U})
    (hl : (ADMG.proj G U).ValidSeq ∅ l) {X Y Z : Finset {v // v ∉ U}}
    (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z)
    (h : ((ADMG.proj G U).fixG l.toFinset).MSepSet Z X (Y ∪ (l.toFinset \ Z))) :
    ADMG.FunOf l.toFinset ((ADMG.proj G U).fixSeqK ∅ l (obsK U M)) X Y Z := by
  have hY'Z : Disjoint (Y ∪ (l.toFinset \ Z)) Z :=
    Finset.disjoint_union_left.mpr ⟨hYZ, Finset.sdiff_disjoint⟩
  rw [fixG_proj hroot] at h
  have hsub : ∀ S : Finset {v // v ∉ U}, S.map (Function.Embedding.subtype _) ⊆ Uᶜ :=
    map_subtype_subset
  have hCI := ADMG.condIndep_of_msepSet_proj (cutIn G (l.toFinset.map (Function.Embedding.subtype _)))
    U (Z.map (Function.Embedding.subtype _)) (X.map (Function.Embedding.subtype _))
    ((Y ∪ (l.toFinset \ Z)).map (Function.Embedding.subtype _)) (hsub _) (hsub _) (hsub _)
    (Finset.disjoint_map _ |>.mpr hXZ) (Finset.disjoint_map _ |>.mpr hY'Z)
    (by rwa [obsSet_map, obsSet_map, obsSet_map])
    (softDo M (l.toFinset.map (Function.Embedding.subtype _)) (obsMarg M U))
  set Ms := softDo M (l.toFinset.map (Function.Embedding.subtype _)) (obsMarg M U)
  set Xh := X.map (Function.Embedding.subtype fun v => v ∉ U)
  set Yh := (Y ∪ (l.toFinset \ Z)).map (Function.Embedding.subtype fun v => v ∉ U)
  set Zh := Z.map (Function.Embedding.subtype fun v => v ∉ U)
  have hA : Xh ∪ Yh ∪ Zh ⊆ Uᶜ :=
    Finset.union_subset (Finset.union_subset (hsub _) (hsub _)) (hsub _)
  have hB : Xh ∪ Zh ⊆ Uᶜ := Finset.union_subset (hsub _) (hsub _)
  have hC : Yh ∪ Zh ⊆ Uᶜ := Finset.union_subset (hsub _) (hsub _)
  have hD : Zh ⊆ Uᶜ := hsub _
  have hposS : ∀ b, Ms.marginal Uᶜ b ≠ 0 := softDo_pos hroot M hpos _
  have hmem : ∀ (S : Finset {v // v ∉ U}) v (h : v ∉ U),
      v ∈ S.map (Function.Embedding.subtype _) ↔ (⟨v, h⟩ : {v // v ∉ U}) ∈ S :=
    fun _ _ h => mem_map_subtype h
  set q := (ADMG.proj G U).fixSeqK ∅ l (obsK U M)
  set Pi : Assignment (α := obsα α U) Finset.univ → ℝ≥0∞ := fun z =>
    ∏ v : {v // v ∈ l.toFinset.map (Function.Embedding.subtype _)},
      obsMarg M U v.1 (toObs U z ⟨v.1, map_subtype_subset l.toFinset v.2⟩)
  have hPi0 : ∀ z, Pi z ≠ 0 := fun z =>
    Finset.prod_ne_zero_iff.mpr fun v _ => obsMarg_ne_zero M hpos (map_subtype_subset _ v.2) _
  have hPit : ∀ z, Pi z ≠ ⊤ := fun z => ENNReal.prod_ne_top fun v _ => PMF.apply_ne_top _ _
  have eA : ∀ z, Ms.marginal (Xh ∪ Yh ∪ Zh) ((toObs U z).restrict hA) =
      ADMG.margK l.toFinset (X ∪ Y ∪ Z) q z * Pi z := fun z =>
    marginal_softDo_eq hroot M hpos l hl _ hA (fun v h => by
      simp only [Xh, Yh, Zh, Finset.mem_union, hmem _ v h, Finset.mem_sdiff]
      tauto) z
  have eC : ∀ z, Ms.marginal (Yh ∪ Zh) ((toObs U z).restrict hC) =
      ADMG.margK l.toFinset (Y ∪ Z) q z * Pi z := fun z =>
    marginal_softDo_eq hroot M hpos l hl _ hC (fun v h => by
      simp only [Yh, Zh, Finset.mem_union, hmem _ v h, Finset.mem_sdiff]
      tauto) z
  have key : ∀ z, ADMG.margK l.toFinset (X ∪ Y ∪ Z) q z / ADMG.margK l.toFinset (Y ∪ Z) q z =
      Ms.marginal (Xh ∪ Zh) ((toObs U z).restrict hB) /
        Ms.marginal Zh ((toObs U z).restrict hD) := by
    intro z
    have hci := hCI ((toObs U z).restrict hA)
    change Ms.marginal (Xh ∪ Yh ∪ Zh) ((toObs U z).restrict hA) *
        Ms.marginal Zh ((toObs U z).restrict hD) =
      Ms.marginal (Xh ∪ Zh) ((toObs U z).restrict hB) *
        Ms.marginal (Yh ∪ Zh) ((toObs U z).restrict hC) at hci
    have hC0 := marginal_restrict_ne_zero Ms hC (toObs U z) (hposS _)
    have hD0 := marginal_restrict_ne_zero Ms hD (toObs U z) (hposS _)
    rw [← ENNReal.mul_div_mul_right _ _ (hPi0 z) (hPit z), ← eA z, ← eC z,
      ENNReal.div_eq_div_iff hD0 (PMF.apply_ne_top _ _) hC0 (PMF.apply_ne_top _ _),
      mul_comm _ (Ms.marginal (Xh ∪ Yh ∪ Zh) _), mul_comm (Ms.marginal (Yh ∪ Zh) _)]
    exact hci
  intro x x' hagree
  rw [key x, key x']
  have hr : ∀ (T : Finset V) (hT : T ⊆ Uᶜ),
      (∀ v (h : v ∉ U), v ∈ T → (⟨v, h⟩ : {v // v ∉ U}) ∈ X ∪ Z) →
        (toObs U x).restrict hT = (toObs U x').restrict hT := by
    intro T hT hTXZ
    funext ⟨v, hv⟩
    exact hagree _ (hTXZ v (Finset.mem_compl.mp (hT hv)) hv)
  rw [hr _ hB (fun v h hv => by
      rcases Finset.mem_union.mp hv with hv | hv
      · exact Finset.mem_union_left _ ((hmem _ v h).mp hv)
      · exact Finset.mem_union_right _ ((hmem _ v h).mp hv)),
    hr _ hD (fun v h hv => Finset.mem_union_right _ ((hmem _ v h).mp hv))]

/-- **Laws of latent DAGs are globally nested Markov** (the source's `thm:dags_in_nested`):
for root latents, the positive observed law of a model obeys the global nested Markov
property for the latent projection. -/
theorem nestedMarkov_lat (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u) (M : G.CausalModel α)
    (hpos : ∀ b, M.marginal Uᶜ b ≠ 0) : (ADMG.proj G U).NestedMarkov (obsK U M) := by
  intro l hl X Y Z hXY hXZ hYZ hsep
  have hsep' : (((ADMG.proj G U).fixG l.toFinset).augW l.toFinset).MSepSet Z Y X :=
    fun y hy x hx => ADMG.msep_symm (Finset.disjoint_left.mp hXZ hx)
      (Finset.disjoint_left.mp hYZ hy) (hsep x hx y hy)
  have side : ∀ {X Y : Finset {v // v ∉ U}}, Disjoint X Z → Disjoint Y Z →
      (((ADMG.proj G U).fixG l.toFinset).augW l.toFinset).MSepSet Z X Y →
      (((ADMG.proj G U).fixG l.toFinset).augW l.toFinset).MSepSet Z X (l.toFinset \ Z) →
      Disjoint X l.toFinset ∧
        ADMG.FunOf l.toFinset ((ADMG.proj G U).fixSeqK ∅ l (obsK U M)) X Y Z := by
    intro X Y hXZ hYZ h1 h2
    refine ⟨Finset.disjoint_left.mpr fun x hx hxW => ?_, funOf_lat hroot M hpos l hl hXZ hYZ
      fun x hx v hv => ?_⟩
    · have := h2 x hx x (Finset.mem_sdiff.mpr ⟨hxW, Finset.disjoint_left.mp hXZ hx⟩)
      exact ((ADMG.msep_iff_ball _ Z x x).mp this).1 rfl
    · rcases Finset.mem_union.mp hv with hv | hv
      · exact ADMG.msep_of_augW (h1 x hx v hv)
      · exact ADMG.msep_of_augW (h2 x hx v hv)
  rcases ADMG.augW_split hXZ hYZ hXY hsep with h | h
  · exact Or.inl (side hXZ hYZ hsep h)
  · exact Or.inr (side hYZ hXZ hsep' h)

end PearlDoCalculus.Nested
