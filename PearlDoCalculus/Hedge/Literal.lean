/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.Hedge.FromID

/-!
# SP08's hedge, literally (phase V, unit V3b)

`Hedge.IsHedge` is the hedge of Shpitser and Pearl (JMLR 2008, Defs. 15–16, p. 1950) in
set form: two vertex sets, each c-connected, each reaching the roots of the smaller one
inside itself. SP08's C-forests are subgraphs instead: some edges of `G` are dropped, so
that each vertex keeps at most one child. This file states SP08's definitions as written
and proves that they define the same obstruction.

**Latents as vertices.** SP08 draws a hidden common cause as a bidirected arc between two
observed vertices. Here it is a latent vertex with edges to its children. So in a C-forest:
* the forest condition, "each vertex has at most one child", is about the observed
  vertices; the edges out of a latent vertex are its arcs, and it keeps any number of them;
* the C-component condition, "connected by bidirected arcs", says that any two observed
  vertices of the forest are joined by a chain of steps `a ← u → b` through latents `u`
  of the forest, along edges of the forest (`confStep`);
* the roots `R` are the observed vertices with no child in the forest.

`IsCForest G U S E R` is such a C-forest: the vertex set `S`, the edges `E`, the roots `R`.
`IsHedgeSP G U X Y` is SP08's Def. 16 with these C-forests: `R`-rooted C-forests `F'` a
subgraph of `F`, `X` meeting `F` and not `F'`, and `R` inside the ancestors of `Y` in the
graph with the edges into `X` cut. (SP08's `F` is the larger forest; in `IsHedge` the names
are swapped.)

**The result** (`isHedgeSP_iff`). With parentless latents and `X` observed, as in the
completeness theorem `Hedge.idCheck_iff`, such a hedge exists exactly when sets with
`IsHedge` exist for the same query.
* From `IsHedge G U X Y F F'` (`isHedgeSP_of_isHedge`): keep every edge out of a latent
  inside the set; give every observed vertex outside the roots one child, inside `F` if it
  lies in `F` (`forestE`, `ch`). The roots `rootsIn G F` are observed
  (`rootsIn_not_mem_U`).
* From SP08's hedge (`isHedge_of_isHedgeSP`): take the observed vertices of each forest
  and the latents with a child in it (`vertsOf`). The roots of the smaller set lie in `R`,
  and every vertex of the larger set reaches them by following its forest edges.

**Main results.** `Hedge.IsCForest`, `Hedge.IsHedgeSP`, `Hedge.isHedgeSP_of_isHedge`,
`Hedge.isHedge_of_isHedgeSP`, `Hedge.isHedgeSP_iff`.
-/

@[expose] public section

open PearlDoCalculus DAG DoCalculus Identification Identification.CFactor IdAlgo Classical

namespace Hedge

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- Two vertices share a latent parent along the edges `E`: one bidirected arc of SP08. -/
def confStep (U : Finset V) (E : V → V → Prop) (a b : V) : Prop :=
  ∃ u ∈ U, E u a ∧ E u b

/-- **An `R`-rooted C-forest** (SP08 Def. 15, p. 1950), with latents as vertices: a
subgraph `(S, E)` of `G` in which each observed vertex keeps at most one child, any two
observed vertices are joined by arcs through latents of the forest, and the roots `R` are
the observed vertices with no child. -/
structure IsCForest (G : DAG V) (U S : Finset V) (E : V → V → Prop) (R : Finset V) :
    Prop where
  /-- The edges of the forest are edges of `G` between vertices of `S`. -/
  edge : ∀ a b, E a b → a ∈ S ∧ b ∈ S ∧ G.edge a b
  /-- Each observed vertex has at most one child in the forest. -/
  one : ∀ v ∈ S, v ∉ U → ∀ b c, E v b → E v c → b = c
  /-- A C-component: the observed vertices are joined by arcs of the forest. -/
  conn : ∀ a ∈ S, a ∉ U → ∀ b ∈ S, b ∉ U → Relation.ReflTransGen (confStep U E) a b
  /-- The roots are the observed vertices with no child in the forest. -/
  root : ∀ v, v ∈ R ↔ v ∈ S ∧ v ∉ U ∧ ∀ w, ¬ E v w

/-- **A hedge for `P_x(y)`** (SP08 Def. 16, p. 1950): `R`-rooted C-forests `F` and `F'`,
`F'` a subgraph of `F`, `X` occurring only in `F`, and `R` among the ancestors of `Y` in
`G_{X̄}`. -/
def IsHedgeSP (G : DAG V) (U X Y : Finset V) : Prop :=
  ∃ (F : Finset V) (E : V → V → Prop) (F' : Finset V) (E' : V → V → Prop) (R : Finset V),
    IsCForest G U F E R ∧ IsCForest G U F' E' R ∧ F' ⊆ F ∧ (∀ a b, E' a b → E a b) ∧
      (∃ x ∈ X, x ∈ F) ∧ (∀ x ∈ X, x ∉ F') ∧ R ⊆ ancIn (cutIn G X) Finset.univ Y

variable {G : DAG V} {U X Y : Finset V}

/-! ## From a library hedge to SP08's -/

/-- A vertex of `ancIn G T C` outside `C` has a child in `T`. -/
lemma exists_child_of_mem_ancIn {T C : Finset V} (hC : C ⊆ T) {v : V}
    (hv : v ∈ ancIn G T C) (hvC : v ∉ C) : ∃ w ∈ T, G.edge v w := by
  have hsub := ancIn_min G T C (C ∪ T.filter (fun v => ∃ w ∈ T, G.edge v w))
    Finset.subset_union_left (fun v hvT ⟨a, ha, e⟩ => by
      refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvT, a, ?_, e⟩)
      rcases Finset.mem_union.mp ha with h | h
      · exact hC h
      · exact (Finset.mem_filter.mp h).1)
  rcases Finset.mem_union.mp (hsub hv) with h | h
  · exact absurd h hvC
  · exact (Finset.mem_filter.mp h).2

/-- **The roots of a hedge are observed**, when the latents have no parents: a latent root
would be all of `F`, and then all of `F'`. -/
theorem rootsIn_not_mem_U (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u) {F F' : Finset V}
    (h : IsHedge G U X Y F F') : ∀ r ∈ rootsIn G F, r ∉ U := by
  intro r hr hrU
  obtain ⟨hrF, hrno⟩ := Finset.mem_filter.mp hr
  have hF : ∀ a ∈ F, a = r := by
    intro a ha
    rcases (mem_ccomp.mp (h.conn a ha r hrF)).cases_tail with h1 | ⟨z, _, hst⟩
    · exact h1.symm
    · unfold latStep at hst
      rcases hst with ⟨_, _, _, e⟩ | ⟨_, _, hzF, e⟩
      · exact absurd e (hroot r hrU z)
      · exact absurd e (hrno z hzF)
  have hF' : F' ⊆ {r} := by
    rw [← h.rootF']
    refine ancIn_min G F' _ {r} (fun x hx => ?_) (fun v _ ⟨a, ha, e⟩ => ?_)
    · exact Finset.mem_singleton.mpr (hF x (Finset.mem_filter.mp hx).1)
    · rw [Finset.mem_singleton.mp ha] at e
      exact absurd e (hroot r hrU v)
  apply h.ne
  refine Finset.Subset.antisymm h.sub fun x hx => ?_
  rw [Finset.mem_singleton.mp (hF' hx)]
  exact hrF

/-- The edges of a C-forest on `T` with roots `R`: every edge out of a latent inside `T`,
and from an observed vertex outside `R` the edge to its chosen child `c a`. -/
def forestE (G : DAG V) (U T R : Finset V) (c : V → V) (a b : V) : Prop :=
  a ∈ T ∧ b ∈ T ∧ G.edge a b ∧ (a ∈ U ∨ (a ∉ R ∧ b = c a))

/-- **A c-connected set gives a C-forest**, once each observed vertex outside `R` has a
chosen child in the set. -/
theorem isCForest_forestE (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u) {T R : Finset V}
    {c : V → V} (hRT : R ⊆ T) (hRU : ∀ r ∈ R, r ∉ U)
    (hc : ∀ a ∈ T, a ∉ U → a ∉ R → c a ∈ T ∧ G.edge a (c a)) (hconn : CConn G U T) :
    IsCForest G U T (forestE G U T R c) R where
  edge _ _ h := ⟨h.1, h.2.1, h.2.2.1⟩
  one v _ hv b b' hb hb' := by
    rw [(hb.2.2.2.resolve_left hv).2, (hb'.2.2.2.resolve_left hv).2]
  conn a ha haU b hb hbU := by
    have key : ∀ z, Relation.ReflTransGen (latStep (DAG.induce G T) U) a z →
        (z ∉ U → Relation.ReflTransGen (confStep U (forestE G U T R c)) a z) ∧
        (z ∈ U → ∃ w, Relation.ReflTransGen (confStep U (forestE G U T R c)) a w ∧
          forestE G U T R c z w) := by
      intro z hz
      induction hz with
      | refl => exact ⟨fun _ => .refl, fun h => absurd h haU⟩
      | @tail z z' _ hst ih =>
        unfold latStep at hst
        rcases hst with ⟨hzU, hzT, hz'T, e⟩ | ⟨hz'U, hz'T, hzT, e⟩
        · have hz'U : z' ∉ U := fun h => hroot z' h z e
          obtain ⟨w, hw, hE⟩ := ih.2 hzU
          exact ⟨fun _ => hw.tail ⟨z, hzU, hE, hzT, hz'T, e, Or.inl hzU⟩,
            fun h => absurd h hz'U⟩
        · have hzU : z ∉ U := fun h => hroot z h z' e
          exact ⟨fun h => absurd hz'U h, fun _ => ⟨z, ih.1 hzU, hz'T, hzT, e, Or.inl hz'U⟩⟩
    exact (key b (mem_ccomp.mp (hconn a ha b hb))).1 hbU
  root v := by
    constructor
    · intro hv
      refine ⟨hRT hv, hRU v hv, fun w hw => ?_⟩
      rcases hw.2.2.2 with h | ⟨h, _⟩
      · exact hRU v hv h
      · exact h hv
    · rintro ⟨hvT, hvU, hno⟩
      by_contra hvR
      obtain ⟨h1, h2⟩ := hc v hvT hvU hvR
      exact hno (c v) ⟨hvT, h1, h2, Or.inr ⟨hvR, rfl⟩⟩

/-- The chosen child of `a`: one in `F` if there is one, else one in `F'`. -/
noncomputable def ch (G : DAG V) (F F' : Finset V) (a : V) : V :=
  if h : ∃ b ∈ F, G.edge a b then h.choose
  else if h' : ∃ b ∈ F', G.edge a b then h'.choose else a

lemma ch_spec {F F' : Finset V} (hsub : F ⊆ F') {a : V} :
    ((∃ b ∈ F, G.edge a b) → ch G F F' a ∈ F ∧ G.edge a (ch G F F' a)) ∧
    ((∃ b ∈ F', G.edge a b) → ch G F F' a ∈ F' ∧ G.edge a (ch G F F' a)) := by
  constructor
  · intro h
    rw [ch, dif_pos h]
    exact h.choose_spec
  · intro h'
    by_cases h : ∃ b ∈ F, G.edge a b
    · rw [ch, dif_pos h]
      exact ⟨hsub h.choose_spec.1, h.choose_spec.2⟩
    · rw [ch, dif_neg h, dif_pos h']
      exact h'.choose_spec

/-- **A library hedge gives SP08's hedge.** -/
theorem isHedgeSP_of_isHedge (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u) {F F' : Finset V}
    (h : IsHedge G U X Y F F') : IsHedgeSP G U X Y := by
  have hRF : rootsIn G F ⊆ F := Finset.filter_subset _ _
  have hRU := rootsIn_not_mem_U hroot h
  refine ⟨F', forestE G U F' (rootsIn G F) (ch G F F'), F,
    forestE G U F (rootsIn G F) (ch G F F'), rootsIn G F, ?_, ?_, h.sub, ?_, h.meet,
    fun x hx hxF => h.out x hxF hx, h.anc⟩
  · refine isCForest_forestE hroot (hRF.trans h.sub) hRU (fun a ha _ haR => ?_) h.conn'
    refine (ch_spec h.sub).2 (exists_child_of_mem_ancIn (hRF.trans h.sub) ?_ haR)
    rw [h.rootF']
    exact ha
  · refine isCForest_forestE hroot hRF hRU (fun a ha _ haR => (ch_spec h.sub).1 ?_) h.conn
    by_contra hno
    exact haR (Finset.mem_filter.mpr ⟨ha, fun w hw e => hno ⟨w, hw, e⟩⟩)
  · intro a b hab
    exact ⟨h.sub hab.1, h.sub hab.2.1, hab.2.2⟩

/-! ## From SP08's hedge to a library hedge -/

/-- The vertex set of a C-forest as the library reads it: the observed vertices, and the
latents with a child in the forest. -/
noncomputable def vertsOf (U S : Finset V) (E : V → V → Prop) : Finset V :=
  S.filter (fun v => v ∉ U ∨ ∃ w, E v w)

lemma mem_vertsOf {S : Finset V} {E : V → V → Prop} {v : V} :
    v ∈ vertsOf U S E ↔ v ∈ S ∧ (v ∉ U ∨ ∃ w, E v w) :=
  Finset.mem_filter

section Forest

variable {S R : Finset V} {E : V → V → Prop}

/-- With parentless latents, the child of a forest edge is observed. -/
lemma IsCForest.child_obs (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u) (hF : IsCForest G U S E R)
    {a b : V} (h : E a b) : b ∉ U :=
  fun hb => hroot b hb a (hF.edge a b h).2.2

lemma IsCForest.mem_verts_left (hF : IsCForest G U S E R) {a b : V} (h : E a b) :
    a ∈ vertsOf U S E :=
  mem_vertsOf.mpr ⟨(hF.edge a b h).1, Or.inr ⟨b, h⟩⟩

lemma IsCForest.mem_verts_right (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u)
    (hF : IsCForest G U S E R) {a b : V} (h : E a b) : b ∈ vertsOf U S E :=
  mem_vertsOf.mpr ⟨(hF.edge a b h).2.1, Or.inl (hF.child_obs hroot h)⟩

/-- **The vertex set of a C-forest is c-connected.** An arc `a ← u → b` is two latent
steps, and a latent of the set is one latent step from its child. -/
theorem IsCForest.cconn (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u) (hF : IsCForest G U S E R) :
    CConn G U (vertsOf U S E) := by
  have hstep : ∀ a b, confStep U E a b →
      Relation.ReflTransGen (latStep (DAG.induce G (vertsOf U S E)) U) a b := by
    rintro a b ⟨u, hu, ha, hb⟩
    have huT := hF.mem_verts_left ha
    have h1 : latStep (DAG.induce G (vertsOf U S E)) U a u :=
      Or.inr ⟨hu, huT, hF.mem_verts_right hroot ha, (hF.edge _ _ ha).2.2⟩
    have h2 : latStep (DAG.induce G (vertsOf U S E)) U u b :=
      Or.inl ⟨hu, huT, hF.mem_verts_right hroot hb, (hF.edge _ _ hb).2.2⟩
    exact (Relation.ReflTransGen.single h1).tail h2
  have hrep : ∀ a ∈ vertsOf U S E, ∃ o, o ∈ S ∧ o ∉ U ∧
      Relation.ReflTransGen (latStep (DAG.induce G (vertsOf U S E)) U) a o := by
    intro a ha
    obtain ⟨haS, hor⟩ := mem_vertsOf.mp ha
    by_cases haU : a ∈ U
    · obtain ⟨w, hw⟩ := hor.resolve_left (not_not.mpr haU)
      exact ⟨w, (hF.edge _ _ hw).2.1, hF.child_obs hroot hw, Relation.ReflTransGen.single
        (Or.inl ⟨haU, ha, hF.mem_verts_right hroot hw, (hF.edge _ _ hw).2.2⟩)⟩
    · exact ⟨a, haS, haU, .refl⟩
  intro a ha b hb
  obtain ⟨oa, hoaS, hoaU, hao⟩ := hrep a ha
  obtain ⟨ob, hobS, hobU, hbo⟩ := hrep b hb
  have hlift : ∀ a b, Relation.ReflTransGen (confStep U E) a b →
      Relation.ReflTransGen (latStep (DAG.induce G (vertsOf U S E)) U) a b := by
    intro a b hab
    induction hab with
    | refl => exact .refl
    | tail _ hst ih => exact ih.trans (hstep _ _ hst)
  have hoo := hlift oa ob (hF.conn oa hoaS hoaU ob hobS hobU)
  have : Std.Symm (latStep (DAG.induce G (vertsOf U S E)) U) := ⟨fun _ _ h => Or.symm h⟩
  exact mem_ccomp.mpr ((hao.trans hoo).trans (Std.Symm.symm _ _ hbo))

end Forest

/-- **SP08's hedge gives a library hedge**: the vertex sets of the two forests. -/
theorem isHedge_of_isHedgeSP (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u) (hX : ∀ x ∈ X, x ∉ U)
    (h : IsHedgeSP G U X Y) : ∃ F F', IsHedge G U X Y F F' := by
  obtain ⟨S, E, S', E', R, hF, hF', hsub, hE, ⟨x, hxX, hxS⟩, hout, hanc⟩ := h
  have hFsS' : vertsOf U S' E' ⊆ S' := Finset.filter_subset _ _
  have hsl : vertsOf U S' E' ⊆ vertsOf U S E := fun v hv => by
    obtain ⟨hvS, hor⟩ := mem_vertsOf.mp hv
    exact mem_vertsOf.mpr ⟨hsub hvS, hor.imp id fun ⟨w, hw⟩ => ⟨w, hE _ _ hw⟩⟩
  have hxl : x ∈ vertsOf U S E := mem_vertsOf.mpr ⟨hxS, Or.inl (hX x hxX)⟩
  have hRs : R ⊆ vertsOf U S' E' := fun r hr => by
    obtain ⟨hrS, hrU, _⟩ := (hF'.root r).mp hr
    exact mem_vertsOf.mpr ⟨hrS, Or.inl hrU⟩
  have hroots : rootsIn G (vertsOf U S' E') ⊆ R := by
    intro v hv
    obtain ⟨hvFs, hno⟩ := Finset.mem_filter.mp hv
    have hnoE : ∀ w, ¬ E' v w := fun w hw =>
      hno w (hF'.mem_verts_right hroot hw) (hF'.edge _ _ hw).2.2
    obtain ⟨hvS, hvU | ⟨w, hw⟩⟩ := mem_vertsOf.mp hvFs
    · exact (hF'.root v).mpr ⟨hvS, hvU, hnoE⟩
    · exact absurd hw (hnoE w)
  have hRl : rootsIn G (vertsOf U S' E') ⊆ vertsOf U S E :=
    (Finset.filter_subset _ _).trans hsl
  have hsA : vertsOf U S' E' ⊆ ancIn G (vertsOf U S E) (rootsIn G (vertsOf U S' E')) := by
    have := ancIn_min G (vertsOf U S' E') (rootsIn G (vertsOf U S' E'))
      (ancIn G (vertsOf U S E) (rootsIn G (vertsOf U S' E'))) (anc_sup _ _ _)
      (fun v hv hex => anc_closed G _ _ hRl v (hsl hv) hex)
    rwa [ancIn_roots] at this
  have hlA : vertsOf U S E ⊆ ancIn G (vertsOf U S E) (rootsIn G (vertsOf U S' E')) := by
    by_contra hno
    obtain ⟨v, hv, hmax⟩ := Finset.exists_max_image _ G.rank (Finset.sdiff_nonempty.mpr hno)
    obtain ⟨hvl, hvA⟩ := Finset.mem_sdiff.mp hv
    by_cases hch : ∃ w, E v w
    · obtain ⟨w, hw⟩ := hch
      have e := (hF.edge _ _ hw).2.2
      have hwA : w ∈ ancIn G (vertsOf U S E) (rootsIn G (vertsOf U S' E')) := by
        by_contra hwA
        exact absurd (hmax w (Finset.mem_sdiff.mpr ⟨hF.mem_verts_right hroot hw, hwA⟩))
          (not_le.mpr (G.rank_strict_mono _ _ e))
      exact hvA (anc_closed G _ _ hRl v hvl ⟨w, hwA, e⟩)
    · obtain ⟨hvS, hvU | hex⟩ := mem_vertsOf.mp hvl
      · exact hvA (hsA (hRs ((hF.root v).mpr ⟨hvS, hvU, fun w hw => hch ⟨w, hw⟩⟩)))
      · exact hch hex
  refine ⟨vertsOf U S' E', vertsOf U S E,
    { sub := hsl
      ne := fun heq => hout x hxX (hFsS' (by rw [heq]; exact hxl))
      rootF := ancIn_roots G _
      rootF' := Finset.Subset.antisymm (ancIn_subset G _ _ hRl) hlA
      out := fun v hv hvX => hout v hvX (hFsS' hv)
      meet := ⟨x, hxX, hxl⟩
      anc := hroots.trans hanc
      conn := hF'.cconn hroot
      conn' := hF.cconn hroot }⟩

/-- **SP08's hedge and the library's hedge define the same obstruction.** With parentless
latents and `X` observed, a hedge for `P_x(y)` in the sense of SP08 Defs. 15–16 exists
exactly when sets `F ⊊ F'` with `IsHedge G U X Y F F'` exist. -/
theorem isHedgeSP_iff (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u) (hX : ∀ x ∈ X, x ∉ U) :
    IsHedgeSP G U X Y ↔ ∃ F F', IsHedge G U X Y F F' :=
  ⟨isHedge_of_isHedgeSP hroot hX, fun ⟨_, _, h⟩ => isHedgeSP_of_isHedge hroot h⟩

end Hedge
