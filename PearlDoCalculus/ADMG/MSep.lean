/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.ADMG.Projection
public import PearlDoCalculus.Computable.DSep

/-!
# m-separation, and the separation theorems A2 and A3

m-separation is d-separation for ADMGs (`docs/design-admg.md`). It is defined by walks, as
in the textbooks: a walk may use directed edges in either direction and bidirected arcs
(`MWalk`). An interior vertex is a *collider* when both edges meet it with an arrowhead,
counting both ends of an arc `↔`; a walk is blocked by `Z` if it has a non-collider in `Z`,
or a collider with no descendant in `Z` (`MWalk.blockedAux`, through `pass`). `MSep A Z x y`
holds when every walk from `x` to `y` is blocked.

**The ball.** As for DAGs (`Computable/DSep`), m-separation is decided by a ball whose
state is a vertex and the mark of the edge by which it arrived (an arrowhead or a tail):
`mNext` is one move, allowed when the vertex lets the walk pass, and `mStart` the first
move out of `x`. Every walk with no blocking vertex is a run of the ball and conversely
(`reach_of_not_blockedAux`, `exists_walk_of_reach`), so `MSep` holds exactly when `x ≠ y`
and no run from `x` reaches `y` (`msep_iff_ball`). A DAG is an ADMG without arcs
(`ofDAG`), and there the ball is the Bayes ball, so m-separation is d-separation
(`dsep_iff_msep_ofDAG`).

**A3.** For observed `x`, `y` and an observed conditioning set, d-separation in `G` is
m-separation in the latent projection (`dsep_iff_msep_proj`). One direction expands each
edge of the projection into its path through latents (`reach_of_proj_reach`). The other
follows a run of the ball in `G` and keeps, while it is inside a stretch of latents, the
observed vertex where the stretch began and the move of the projection that the stretch
will become (`SimInv`): a stretch that goes down becomes an edge `o → c`, one that goes up
and then down an arc `o ↔ c` (or nothing, if it returns to `o`), and a bounce at a latent
collider with a descendant in `Z` becomes a bounce at the first observed vertex on the way
down to `Z` (`simInv_step`). With A1 the exogenous form has the same separations
(`dsep_obs_exo`, and `dsepSet_obs_exo` for sets).

**A2.** The canonical DAG `canon A` of an ADMG puts a latent root `(a, b)` with children
`a` and `b` on every arc `a ↔ b` (and on its reverse; the duplicate changes nothing). Its
latent projection is `A` again, up to the obvious bijection (`canonEquiv`), and
m-separation is invariant under such bijections (`msep_map_iff`), so A3 gives
`msep_iff_dsep`. Through it m-separation is decidable (`decMSep`), and `decide` computes
it with the Bayes ball of `canon A`.

**Main results.** `ADMG.Reaches`, `ADMG.MWalk`, `ADMG.pass`, `ADMG.MSep`, `ADMG.MSepSet`,
`ADMG.msep_iff_ball`, `ADMG.ofDAG`, `ADMG.dsep_iff_msep_ofDAG`,
`ADMG.dsep_iff_msep_proj`, `ADMG.dsep_obs_exo` and `ADMG.dsepSet_obs_exo` (A3),
`ADMG.canon`, `ADMG.msep_iff_dsep` (A2), the instance `ADMG.decMSep`.
-/

@[expose] public section

open PearlDoCalculus DAG BayesBall

namespace PearlDoCalculus.ADMG

universe u

/-- A map of relations carries runs to runs. -/
lemma rtg_map {α β : Type*} {r : α → α → Prop} {q : β → β → Prop} (f : α → β)
    (hf : ∀ a b, r a b → q (f a) (f b)) {a b : α} (h : Relation.ReflTransGen r a b) :
    Relation.ReflTransGen q (f a) (f b) := by
  induction h with
  | refl => exact .refl
  | tail _ hst ih => exact ih.tail (hf _ _ hst)

/-! ## Walks and m-separation -/

section msep

variable {O : Type u} [DecidableEq O] [Fintype O]

/-- `A.Reaches a b`: `b` is a descendant of `a` (`a` included). -/
def Reaches (A : ADMG O) : O → O → Prop := Relation.ReflTransGen A.dir

/-- A walk in an ADMG: steps along directed edges, forward or backward, and along arcs. -/
inductive MWalk (A : ADMG O) : O → O → Type u
  | nil (v : O) : MWalk A v v
  | fwd {a b c : O} : A.dir a b → MWalk A b c → MWalk A a c
  | bwd {a b c : O} : A.dir b a → MWalk A b c → MWalk A a c
  | bi {a b c : O} : A.bi a b → MWalk A b c → MWalk A a c

/-- **Passing a vertex.** A walk that meets `m` with an arrowhead at `m` (`h`) on the edge
it comes in by, and with an arrowhead at `m` (`o`) on the edge it leaves by, passes `m`
given `Z`: a collider (two arrowheads) when it has a descendant in `Z`, a non-collider when
it is outside `Z`. -/
def pass (A : ADMG O) (Z : Finset O) : Bool → Bool → O → Prop
  | true, true, m => ∃ z ∈ Z, A.Reaches m z
  | _, _, m => m ∉ Z

/-- `m` blocks, entered with the mark `i` (`none` at the start of the walk, which does
not block) and left with an arrowhead at `m` when `o`. -/
def blocksAt (A : ADMG O) (Z : Finset O) : Option Bool → Bool → O → Prop
  | none, _, _ => False
  | some h, o, m => ¬ A.pass Z h o m

/-- The walk has a blocking vertex, given the mark `i` by which its start was entered. A
step `fwd` leaves with a tail and arrives with an arrowhead, `bwd` the reverse, and `bi`
has an arrowhead at both ends. -/
def blockedAux (A : ADMG O) (Z : Finset O) : Option Bool → {m t : O} → MWalk A m t → Prop
  | _, _, _, .nil _ => False
  | i, m, _, .fwd _ r => A.blocksAt Z i false m ∨ blockedAux A Z (some true) r
  | i, m, _, .bwd _ r => A.blocksAt Z i true m ∨ blockedAux A Z (some false) r
  | i, m, _, .bi _ r => A.blocksAt Z i true m ∨ blockedAux A Z (some true) r

/-- **m-separation**: every walk from `x` to `y` is blocked by `Z`. -/
def MSep (A : ADMG O) (Z : Finset O) (x y : O) : Prop :=
  ∀ p : MWalk A x y, A.blockedAux Z none p

/-- m-separation of sets: every pair is m-separated. -/
def MSepSet (A : ADMG O) (Z X Y : Finset O) : Prop :=
  ∀ x ∈ X, ∀ y ∈ Y, A.MSep Z x y

/-! ## The ball -/

/-- One edge from `a` to `b` with its marks: an arrowhead at `a` when `o`, at `b` when
`j`. -/
def Step (A : ADMG O) (a b : O) (o j : Bool) : Prop :=
  (A.dir a b ∧ o = false ∧ j = true) ∨ (A.dir b a ∧ o = true ∧ j = false) ∨
    (A.bi a b ∧ o = true ∧ j = true)

/-- **One move of the ball**: the state is a vertex and the mark by which the ball came
in; it moves along an edge if the vertex lets it pass. -/
def mNext (A : ADMG O) (Z : Finset O) (s t : O × Bool) : Prop :=
  ∃ o, A.Step s.1 t.1 o t.2 ∧ A.pass Z s.2 o s.1

/-- **The first move** out of `x`: along any edge, since the start does not block. -/
def mStart (A : ADMG O) (x : O) (s : O × Bool) : Prop := ∃ o, A.Step x s.1 o s.2

variable (A : ADMG O) (Z : Finset O)

/-- **Every walk with no blocking vertex is a run of the ball.** -/
theorem reach_of_not_blockedAux {m t : O} (p : MWalk A m t) (h : Bool)
    (hp : ¬ A.blockedAux Z (some h) p) :
    ∃ j, Relation.ReflTransGen (A.mNext Z) (m, h) (t, j) := by
  induction p generalizing h with
  | nil v => exact ⟨h, .refl⟩
  | fwd e r ih =>
    simp only [blockedAux, blocksAt, not_or, not_not] at hp
    obtain ⟨j, hr⟩ := ih true hp.2
    exact ⟨j, .head ⟨false, Or.inl ⟨e, rfl, rfl⟩, hp.1⟩ hr⟩
  | bwd e r ih =>
    simp only [blockedAux, blocksAt, not_or, not_not] at hp
    obtain ⟨j, hr⟩ := ih false hp.2
    exact ⟨j, .head ⟨true, Or.inr (Or.inl ⟨e, rfl, rfl⟩), hp.1⟩ hr⟩
  | bi e r ih =>
    simp only [blockedAux, blocksAt, not_or, not_not] at hp
    obtain ⟨j, hr⟩ := ih true hp.2
    exact ⟨j, .head ⟨true, Or.inr (Or.inr ⟨e, rfl, rfl⟩), hp.1⟩ hr⟩

/-- **Every run of the ball traces a walk with no blocking vertex.** -/
theorem exists_walk_of_reach {s t : O × Bool} (hr : Relation.ReflTransGen (A.mNext Z) s t) :
    ∃ p : MWalk A s.1 t.1, ¬ A.blockedAux Z (some s.2) p := by
  induction hr using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨.nil _, by simp [blockedAux]⟩
  | head hst _ ih =>
    obtain ⟨p, hp⟩ := ih
    obtain ⟨o, hs, hpass⟩ := hst
    rcases hs with ⟨e, rfl, hj⟩ | ⟨e, rfl, hj⟩ | ⟨e, rfl, hj⟩
    · rw [hj] at hp
      exact ⟨.fwd e p, by simp only [blockedAux, blocksAt, not_or, not_not]; exact ⟨hpass, hp⟩⟩
    · rw [hj] at hp
      exact ⟨.bwd e p, by simp only [blockedAux, blocksAt, not_or, not_not]; exact ⟨hpass, hp⟩⟩
    · rw [hj] at hp
      exact ⟨.bi e p, by simp only [blockedAux, blocksAt, not_or, not_not]; exact ⟨hpass, hp⟩⟩

/-- **m-separation by the ball**: `x ≠ y`, and no run of the ball from a first move out of
`x` reaches `y`. -/
theorem msep_iff_ball (x y : O) :
    A.MSep Z x y ↔
      x ≠ y ∧ ∀ s, A.mStart x s → ∀ j, ¬ Relation.ReflTransGen (A.mNext Z) s (y, j) := by
  constructor
  · intro hsep
    refine ⟨?_, ?_⟩
    · rintro rfl
      exact hsep (.nil x)
    · rintro ⟨n, k⟩ ⟨o, hs⟩ j hr
      obtain ⟨p, hp⟩ := exists_walk_of_reach A Z hr
      rcases hs with ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
      · have := hsep (.fwd e p)
        simp only [blockedAux, blocksAt, false_or] at this
        exact hp this
      · have := hsep (.bwd e p)
        simp only [blockedAux, blocksAt, false_or] at this
        exact hp this
      · have := hsep (.bi e p)
        simp only [blockedAux, blocksAt, false_or] at this
        exact hp this
  · rintro ⟨hxy, h⟩ p
    by_contra hp
    cases p with
    | nil => exact hxy rfl
    | @fwd _ b _ e r =>
      simp only [blockedAux, blocksAt, false_or] at hp
      obtain ⟨j, hr⟩ := reach_of_not_blockedAux A Z r true hp
      exact h (b, true) ⟨false, Or.inl ⟨e, rfl, rfl⟩⟩ j hr
    | @bwd _ b _ e r =>
      simp only [blockedAux, blocksAt, false_or] at hp
      obtain ⟨j, hr⟩ := reach_of_not_blockedAux A Z r false hp
      exact h (b, false) ⟨true, Or.inr (Or.inl ⟨e, rfl, rfl⟩)⟩ j hr
    | @bi _ b _ e r =>
      simp only [blockedAux, blocksAt, false_or] at hp
      obtain ⟨j, hr⟩ := reach_of_not_blockedAux A Z r true hp
      exact h (b, true) ⟨true, Or.inr (Or.inr ⟨e, rfl, rfl⟩)⟩ j hr

end msep

/-! ## Invariance under a bijection -/

section map

variable {O O' : Type u} [DecidableEq O] [Fintype O] [DecidableEq O'] [Fintype O']
variable {A : ADMG O} {A' : ADMG O'} (e : O ≃ O')
  (hdir : ∀ a b, A.dir a b ↔ A'.dir (e a) (e b)) (hbi : ∀ a b, A.bi a b ↔ A'.bi (e a) (e b))

include hdir in
lemma reaches_map {a b : O} : A.Reaches a b ↔ A'.Reaches (e a) (e b) := by
  constructor
  · exact fun h => rtg_map e (fun _ _ h => (hdir _ _).mp h) h
  · intro h
    have := rtg_map e.symm (fun p q (h : A'.dir p q) => (hdir _ _).mpr
      (by simpa only [Equiv.apply_symm_apply] using h)) h
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at this
    exact this

include hdir in
lemma pass_map (Z : Finset O) (h o : Bool) (m : O) :
    A.pass Z h o m ↔ A'.pass (Z.map e.toEmbedding) h o (e m) := by
  cases h <;> cases o <;> simp only [pass, Finset.mem_map_equiv, Equiv.symm_apply_apply]
  constructor
  · rintro ⟨z, hz, hr⟩
    exact ⟨e z, by simpa using hz, (reaches_map e hdir).mp hr⟩
  · rintro ⟨z, hz, hr⟩
    refine ⟨e.symm z, hz, (reaches_map e hdir).mpr ?_⟩
    simpa only [Equiv.apply_symm_apply] using hr

include hdir hbi in
lemma step_map (a b : O) (o j : Bool) : A.Step a b o j ↔ A'.Step (e a) (e b) o j := by
  simp only [Step, hdir, hbi]

include hdir hbi in
lemma reach_map (Z : Finset O) {s t : O × Bool} :
    Relation.ReflTransGen (A.mNext Z) s t ↔
      Relation.ReflTransGen (A'.mNext (Z.map e.toEmbedding)) (e s.1, s.2) (e t.1, t.2) := by
  have fwd : ∀ s t, A.mNext Z s t → A'.mNext (Z.map e.toEmbedding) (e s.1, s.2) (e t.1, t.2) :=
    fun s t ⟨o, hs, hp⟩ =>
      ⟨o, (step_map e hdir hbi _ _ _ _).mp hs, (pass_map e hdir _ _ _ _).mp hp⟩
  constructor
  · exact fun h => rtg_map (fun s : O × Bool => (e s.1, s.2)) fwd h
  · intro h
    have := rtg_map (r := A'.mNext (Z.map e.toEmbedding)) (q := A.mNext Z)
      (fun s : O' × Bool => (e.symm s.1, s.2))
      (fun p q ⟨o, hs, hp⟩ => ⟨o, (step_map e hdir hbi _ _ _ _).mpr
        (by simpa only [Equiv.apply_symm_apply] using hs),
        (pass_map e hdir _ _ _ _).mpr (by simpa only [Equiv.apply_symm_apply] using hp)⟩) h
    simpa only [Equiv.symm_apply_apply] using this

include hdir hbi in
/-- **m-separation is invariant under a bijection of the vertices** that preserves the
edges and the arcs. -/
theorem msep_map_iff (Z : Finset O) (x y : O) :
    A.MSep Z x y ↔ A'.MSep (Z.map e.toEmbedding) (e x) (e y) := by
  rw [msep_iff_ball, msep_iff_ball]
  refine and_congr e.injective.ne_iff.symm ⟨fun h s hs j hr => ?_, fun h s hs j hr => ?_⟩
  · obtain ⟨o, hs⟩ := hs
    refine h (e.symm s.1, s.2) ⟨o, (step_map e hdir hbi _ _ _ _).mpr
      (by simpa only [Equiv.apply_symm_apply] using hs)⟩ j ((reach_map e hdir hbi Z).mpr ?_)
    simpa only [Equiv.apply_symm_apply] using hr
  · obtain ⟨o, hs⟩ := hs
    exact h (e s.1, s.2) ⟨o, (step_map e hdir hbi _ _ _ _).mp hs⟩ j
      ((reach_map e hdir hbi Z).mp hr)

end map

/-! ## DAGs: m-separation is d-separation -/

section dag

variable {V : Type u} [DecidableEq V] [Fintype V]

/-- A DAG as an ADMG without arcs. -/
def ofDAG (G : DAG V) : ADMG V where
  dir := G.edge
  decDir := G.decEdge
  bi _ _ := False
  decBi := fun _ _ => instDecidableFalse
  bi_symm := fun _ _ h => h
  bi_irrefl := fun _ h => h
  rank := G.rank
  rank_strict_mono := G.rank_strict_mono

/-- A ball state of `Computable/DSep` as a state of the ball here: coming from a parent is
coming in with an arrowhead. -/
def toS (s : BallState V) : V × Bool :=
  (s.node, match s.dir with | .fromParent => true | .fromChild => false)

/-- The inverse of `toS`. -/
def ofS (s : V × Bool) : BallState V := ⟨s.1, if s.2 then .fromParent else .fromChild⟩

omit [DecidableEq V] [Fintype V] in
@[simp] lemma toS_ofS (s : V × Bool) : toS (ofS s) = s := by
  obtain ⟨n, _ | _⟩ := s <;> rfl

omit [DecidableEq V] [Fintype V] in
@[simp] lemma ofS_toS (s : BallState V) : ofS (toS s) = s := by
  obtain ⟨n, _ | _⟩ := s <;> rfl

variable (G : DAG V) (Z : Finset V)

lemma bbNext_iff (s t : BallState V) :
    bbNext G Z (Computable.ancSet G Z) s t ↔ (ofDAG G).mNext Z (toS s) (toS t) := by
  obtain ⟨m, _ | _⟩ := s <;> obtain ⟨n, _ | _⟩ := t <;>
    simp [bbNext, mNext, Step, pass, toS, ofDAG, Computable.mem_ancSet, Reaches, DAG.Reaches] <;>
    tauto

lemma mem_startSet_iff (x : V) (s : BallState V) :
    s ∈ Computable.startSet G x ↔ (ofDAG G).mStart x (toS s) := by
  obtain ⟨n, _ | _⟩ := s <;> simp [Computable.startSet, mStart, Step, toS, ofDAG]

lemma reach_ofDAG_iff {s t : BallState V} :
    Relation.ReflTransGen (bbNext G Z (Computable.ancSet G Z)) s t ↔
      Relation.ReflTransGen ((ofDAG G).mNext Z) (toS s) (toS t) := by
  constructor
  · exact fun h => rtg_map toS (fun a b h => (bbNext_iff G Z a b).mp h) h
  · intro h
    have := rtg_map ofS (fun a b h => (bbNext_iff G Z _ _).mpr
      (by simpa only [toS_ofS] using h)) h
    simpa only [ofS_toS] using this

/-- **In a DAG, m-separation is d-separation.** -/
theorem dsep_iff_msep_ofDAG (x y : V) : G.DSeparated Z x y ↔ (ofDAG G).MSep Z x y := by
  rw [Computable.dSeparated_iff_ball, msep_iff_ball]
  refine and_congr Iff.rfl ⟨fun h s hs j hr => ?_, fun h s hs d hr => ?_⟩
  · have hr' := (reach_ofDAG_iff G Z (s := ofS s) (t := ofS (y, j))).mpr
      (by rw [toS_ofS, toS_ofS]; exact hr)
    exact h (ofS s) ((mem_startSet_iff G x _).mpr (by simpa using hs)) (ofS (y, j)).dir hr'
  · refine h (toS s) ((mem_startSet_iff G x s).mp hs) (toS ⟨y, d⟩).2 ?_
    exact (reach_ofDAG_iff G Z).mp hr

end dag

/-! ## Paths through latents -/

section latents

variable {V : Type u} [DecidableEq V] [Fintype V] {G : DAG V} {U : Finset V}

lemma latReach_of_edge {a c : V} (e : G.edge a c) : c ∈ latReach G U a :=
  mem_latReach.mpr ⟨c, e, .refl⟩

lemma latReach_tail {a c d : V} (h : c ∈ latReach G U a) (hc : c ∈ U) (e : G.edge c d) :
    d ∈ latReach G U a := by
  obtain ⟨b, hab, hbc⟩ := mem_latReach.mp h
  exact mem_latReach.mpr ⟨b, hab, hbc.tail ⟨hc, e⟩⟩

lemma latReach_trans {a c d : V} (h : c ∈ latReach G U a) (hc : c ∈ U)
    (h' : d ∈ latReach G U c) : d ∈ latReach G U a := by
  obtain ⟨b, hab, hbc⟩ := mem_latReach.mp h
  obtain ⟨b', hcb', hb'd⟩ := mem_latReach.mp h'
  exact mem_latReach.mpr ⟨b, hab, (hbc.tail ⟨hc, hcb'⟩).trans hb'd⟩

lemma reaches_of_mem_latReach {a c : V} (h : c ∈ latReach G U a) : G.Reaches a c := by
  obtain ⟨b, hab, hbc⟩ := mem_latReach.mp h
  exact (Relation.ReflTransGen.single hab).trans
    (rtg_map id (fun _ _ h => h.2) hbc)

lemma mem_U_of_latEdge_chain {c v : V} (h : Relation.ReflTransGen (latEdge G U) c v)
    (hv : v ∈ U) : c ∈ U := by
  rcases Relation.ReflTransGen.cases_head h with rfl | ⟨d, hcd, _⟩
  · exact hv
  · exact hcd.1

/-- **Descendants in the projection** are the observed descendants in `G`. -/
theorem proj_reaches_iff {a b : V} (ha : a ∉ U) (hb : b ∉ U) :
    (proj G U).Reaches ⟨a, ha⟩ ⟨b, hb⟩ ↔ G.Reaches a b := by
  constructor
  · intro h
    have key : ∀ {p q : {v // v ∉ U}}, (proj G U).Reaches p q → G.Reaches p.1 q.1 := by
      intro p q h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hst ih => exact Relation.ReflTransGen.trans ih (reaches_of_mem_latReach hst)
    exact key h
  · intro h
    have key : ∀ v, G.Reaches v b → ∀ a (ha : a ∉ U), (v = a ∨ v ∈ latReach G U a) →
        (proj G U).Reaches ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro v hv
      induction hv using Relation.ReflTransGen.head_induction_on with
      | refl =>
        rintro a ha (rfl | hl)
        · exact Relation.ReflTransGen.refl
        · exact Relation.ReflTransGen.single hl
      | @head v v' e _ ih =>
        rintro a ha hva
        by_cases hvU : v ∈ U
        · rcases hva with rfl | hl
          · exact absurd hvU ha
          · exact ih a ha (Or.inr (latReach_tail hl hvU e))
        · have h1 : (proj G U).Reaches ⟨a, ha⟩ ⟨v, hvU⟩ := by
            rcases hva with rfl | hl
            · exact Relation.ReflTransGen.refl
            · exact Relation.ReflTransGen.single hl
          exact Relation.ReflTransGen.trans h1 (ih v hvU (Or.inr (latReach_of_edge e)))
    exact key a h a ha (Or.inl rfl)

/-- A latent with an observed descendant `z` reaches, through latents, an observed vertex
that is an ancestor of `z`. -/
lemma exists_obs_of_reaches {u z : V} (h : G.Reaches u z) (hz : z ∉ U) (hu : u ∈ U) :
    ∃ w, w ∉ U ∧ w ∈ latReach G U u ∧ G.Reaches w z := by
  have key : ∀ v, G.Reaches v z → v ∉ U ∨ ∃ w, w ∉ U ∧ w ∈ latReach G U v ∧ G.Reaches w z := by
    intro v hv
    induction hv using Relation.ReflTransGen.head_induction_on with
    | refl => exact Or.inl hz
    | @head v v' e hr ih =>
      right
      by_cases hv' : v' ∈ U
      · rcases ih with h' | ⟨w, hw, hl, hwz⟩
        · exact absurd hv' h'
        · exact ⟨w, hw, latReach_trans (latReach_of_edge e) hv' hl, hwz⟩
      · exact ⟨v', hv', latReach_of_edge e, hr⟩
  rcases key u h with h' | h'
  · exact absurd hu h'
  · exact h'

end latents

/-! ## A3: d-separation in `G` is m-separation in the projection -/

section proj

variable {V : Type u} [DecidableEq V] [Fintype V] {G : DAG V} {U Z : Finset V}

/-- The observed conditioning set, as a set of observed vertices. -/
abbrev obsSet (U Z : Finset V) : Finset {v // v ∉ U} := Z.subtype (fun v => v ∉ U)

lemma pass_proj (hZ : Z ⊆ Uᶜ) {m : V} (hm : m ∉ U) (h o : Bool) :
    (proj G U).pass (obsSet U Z) h o ⟨m, hm⟩ ↔ (ofDAG G).pass Z h o m := by
  cases h <;> cases o <;> simp only [pass, obsSet, Finset.mem_subtype]
  constructor
  · rintro ⟨z, hz, hr⟩
    exact ⟨z.1, hz, (proj_reaches_iff hm z.2).mp hr⟩
  · rintro ⟨z, hz, hr⟩
    have hzU : z ∉ U := Finset.mem_compl.mp (hZ hz)
    exact ⟨⟨z, hzU⟩, hz, (proj_reaches_iff hm hzU).mpr hr⟩

/-! ### From the projection to `G` -/

variable (hZ : Z ⊆ Uᶜ)
include hZ

lemma notMem_Z {v : V} (hv : v ∈ U) : v ∉ Z := fun h => Finset.mem_compl.mp (hZ h) hv

/-- Down a path through latents. -/
lemma down_chain {c v : V} (h : Relation.ReflTransGen (latEdge G U) c v) :
    Relation.ReflTransGen ((ofDAG G).mNext Z) (c, true) (v, true) := by
  induction h with
  | refl => exact .refl
  | tail _ hst ih =>
    exact ih.tail (c := (_, true)) ⟨false, Or.inl ⟨hst.2, rfl, rfl⟩, notMem_Z hZ hst.1⟩

/-- Up a path through latents. -/
lemma up_chain {c v : V} (h : Relation.ReflTransGen (latEdge G U) c v) (hv : v ∈ U) :
    Relation.ReflTransGen ((ofDAG G).mNext Z) (v, false) (c, false) := by
  induction h with
  | refl => exact .refl
  | @tail v' v _ hst ih =>
    exact .head (b := (v', false)) ⟨true, Or.inr (Or.inl ⟨hst.2, rfl, rfl⟩), notMem_Z hZ hv⟩
      (ih hst.1)

/-- Up from `a` to `b ∈ latReach G U a`'s source: the first move goes to a parent `p` of
`a`, and the ball then climbs to `b`. -/
lemma up_path {a b : V} (h : a ∈ latReach G U b) :
    ∃ p, G.edge p a ∧ Relation.ReflTransGen ((ofDAG G).mNext Z) (p, false) (b, false) := by
  obtain ⟨c, hbc, hca⟩ := mem_latReach.mp h
  rcases Relation.ReflTransGen.cases_tail hca with rfl | ⟨a', hca', ha'a⟩
  · exact ⟨b, hbc, .refl⟩
  · have hcU : c ∈ U := mem_U_of_latEdge_chain hca' ha'a.1
    exact ⟨a', ha'a.2, (up_chain hZ hca' ha'a.1).tail (c := (b, false))
      ⟨true, Or.inr (Or.inl ⟨hbc, rfl, rfl⟩), notMem_Z hZ hcU⟩⟩

/-- One move of the ball in the projection is a run of the ball in `G`. -/
lemma reach_of_proj_next {s t : {v // v ∉ U} × Bool}
    (h : (proj G U).mNext (obsSet U Z) s t) :
    Relation.ReflTransGen ((ofDAG G).mNext Z) (s.1.1, s.2) (t.1.1, t.2) := by
  obtain ⟨⟨a, ha⟩, i⟩ := s
  obtain ⟨⟨b, hb⟩, j⟩ := t
  obtain ⟨o, hs, hp⟩ := h
  rw [pass_proj hZ ha] at hp
  rcases hs with ⟨hd, rfl, rfl⟩ | ⟨hd, rfl, rfl⟩ | ⟨⟨_, u, hu, hau, hbu⟩, rfl, rfl⟩
  · obtain ⟨c, hac, hcb⟩ := mem_latReach.mp hd
    exact .head (b := (c, true)) ⟨false, Or.inl ⟨hac, rfl, rfl⟩, hp⟩ (down_chain hZ hcb)
  · obtain ⟨p, hpa, hr⟩ := up_path hZ hd
    exact .head (b := (p, false)) ⟨true, Or.inr (Or.inl ⟨hpa, rfl, rfl⟩), hp⟩ hr
  · obtain ⟨p, hpa, hr⟩ := up_path hZ hau
    obtain ⟨c, huc, hcb⟩ := mem_latReach.mp hbu
    exact .head (b := (p, false)) ⟨true, Or.inr (Or.inl ⟨hpa, rfl, rfl⟩), hp⟩
      (hr.trans (.head (b := (c, true)) ⟨false, Or.inl ⟨huc, rfl, rfl⟩, notMem_Z hZ hu⟩
        (down_chain hZ hcb)))

/-- A first move in the projection is a first move in `G` followed by a run. -/
lemma reach_of_proj_start {x : V} (hx : x ∉ U) {s : {v // v ∉ U} × Bool}
    (h : (proj G U).mStart ⟨x, hx⟩ s) :
    ∃ s0, (ofDAG G).mStart x s0 ∧ Relation.ReflTransGen ((ofDAG G).mNext Z) s0 (s.1.1, s.2) := by
  obtain ⟨⟨b, hb⟩, j⟩ := s
  obtain ⟨o, hs⟩ := h
  rcases hs with ⟨hd, rfl, rfl⟩ | ⟨hd, rfl, rfl⟩ | ⟨⟨_, u, hu, hxu, hbu⟩, rfl, rfl⟩
  · obtain ⟨c, hxc, hcb⟩ := mem_latReach.mp hd
    exact ⟨(c, true), ⟨false, Or.inl ⟨hxc, rfl, rfl⟩⟩, down_chain hZ hcb⟩
  · obtain ⟨p, hpx, hr⟩ := up_path hZ hd
    exact ⟨(p, false), ⟨true, Or.inr (Or.inl ⟨hpx, rfl, rfl⟩)⟩, hr⟩
  · obtain ⟨p, hpx, hr⟩ := up_path hZ hxu
    obtain ⟨c, huc, hcb⟩ := mem_latReach.mp hbu
    exact ⟨(p, false), ⟨true, Or.inr (Or.inl ⟨hpx, rfl, rfl⟩)⟩,
      hr.trans (.head (b := (c, true)) ⟨false, Or.inl ⟨huc, rfl, rfl⟩, notMem_Z hZ hu⟩
        (down_chain hZ hcb))⟩

lemma reach_of_proj_reach {s t : {v // v ∉ U} × Bool}
    (h : Relation.ReflTransGen ((proj G U).mNext (obsSet U Z)) s t) :
    Relation.ReflTransGen ((ofDAG G).mNext Z) (s.1.1, s.2) (t.1.1, t.2) := by
  induction h with
  | refl => exact .refl
  | tail _ hst ih => exact ih.trans (reach_of_proj_next hZ hst)

omit hZ

/-! ### From `G` to the projection -/

variable (G U Z) {x : V} (hx : x ∉ U)

/-- The states the ball reaches in the projection from a first move out of `x`. -/
def PR (s : {v // v ∉ U} × Bool) : Prop :=
  ∃ s0, (proj G U).mStart ⟨x, hx⟩ s0 ∧ Relation.ReflTransGen ((proj G U).mNext (obsSet U Z)) s0 s

/-- The ball of the projection can leave the observed `o` with the mark `om`: `o` is the
start, or a reached state at `o` lets it pass. -/
def CanLeave (o : V) (om : Bool) : Prop :=
  o = x ∨ ∃ (ho : o ∉ U) (i : Bool), PR G U Z hx (⟨o, ho⟩, i) ∧
    (proj G U).pass (obsSet U Z) i om ⟨o, ho⟩

/-- **The invariant of the simulation**, for a state of the ball in `G`:

* at an observed vertex: the projection reaches it (or it is `x`), and can leave it by
  every move that `G` allows from this state;
* at a latent entered from a parent (going down): it lies below an observed `o` that the
  projection can leave with a tail, or below a latent `t` above `o`, with an arrowhead;
* at a latent entered from a child (going up): it lies above an observed `o` that the
  projection can leave with an arrowhead. -/
def SimInv (s : V × Bool) : Prop :=
  (∃ hs : s.1 ∉ U, (s.1 = x ∨ ∃ i, PR G U Z hx (⟨s.1, hs⟩, i)) ∧
      ∀ om, (ofDAG G).pass Z s.2 om s.1 → CanLeave G U Z hx s.1 om) ∨
  (s.1 ∈ U ∧ s.2 = true ∧ ∃ o, o ∉ U ∧ ∃ om, CanLeave G U Z hx o om ∧
      ((om = false ∧ s.1 ∈ latReach G U o) ∨
        (om = true ∧ ∃ t ∈ U, o ∈ latReach G U t ∧ s.1 ∈ latReach G U t))) ∨
  (s.1 ∈ U ∧ s.2 = false ∧ ∃ o, o ∉ U ∧ CanLeave G U Z hx o true ∧ o ∈ latReach G U s.1)

variable {G U Z hx}
variable (hZ : Z ⊆ Uᶜ)
include hZ

omit hZ in
/-- A move of the projection out of a vertex it can leave reaches a new state. -/
lemma pr_of_canLeave {o : V} {om j : Bool} (hc : CanLeave G U Z hx o om) (ho : o ∉ U)
    {n : {v // v ∉ U}} (hs : (proj G U).Step ⟨o, ho⟩ n om j) : PR G U Z hx (n, j) := by
  rcases hc with rfl | ⟨ho', i, ⟨s0, hs0, hr⟩, hp⟩
  · exact ⟨(n, j), ⟨om, hs⟩, .refl⟩
  · exact ⟨s0, hs0, hr.tail ⟨om, hs, hp⟩⟩

lemma simInv_of_pr {n : V} (hn : n ∉ U) {j : Bool} (h : PR G U Z hx (⟨n, hn⟩, j)) :
    SimInv G U Z hx (n, j) :=
  Or.inl ⟨hn, Or.inr ⟨j, h⟩, fun _ hp => Or.inr ⟨hn, j, h, (pass_proj hZ hn _ _).mpr hp⟩⟩

omit hZ in
/-- Back at `o` with an arrowhead, after leaving it with one. -/
lemma simInv_of_canLeave_true {o : V} (ho : o ∉ U) (h : CanLeave G U Z hx o true) :
    SimInv G U Z hx (o, true) := by
  refine Or.inl ⟨ho, ?_, fun om hp => ?_⟩
  · rcases h with h | ⟨_, i, hpr, _⟩
    · exact Or.inl h
    · exact Or.inr ⟨i, hpr⟩
  · cases om
    · rcases h with h | ⟨ho', i, hpr, _⟩
      · exact Or.inl h
      · refine Or.inr ⟨ho', i, hpr, ?_⟩
        cases i <;> simpa [pass, obsSet] using hp
    · exact h

lemma canLeave_of_reached {w : V} (hw : w ∉ U) (hpr : PR G U Z hx (⟨w, hw⟩, true))
    {z : V} (hz : z ∈ Z) (hr : G.Reaches w z) : CanLeave G U Z hx w true :=
  Or.inr ⟨hw, true, hpr, (pass_proj hZ hw true true).mpr ⟨z, hz, hr⟩⟩

lemma simInv_start {s : V × Bool} (h : (ofDAG G).mStart x s) : SimInv G U Z hx s := by
  obtain ⟨n, j⟩ := s
  obtain ⟨o, hs⟩ := h
  rcases hs with ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩ | ⟨h, _⟩
  · by_cases hn : n ∈ U
    · exact Or.inr (Or.inl ⟨hn, rfl, x, hx, false, Or.inl rfl, Or.inl ⟨rfl, latReach_of_edge e⟩⟩)
    · exact simInv_of_pr hZ hn ⟨(⟨n, hn⟩, true), ⟨false, Or.inl ⟨latReach_of_edge e, rfl, rfl⟩⟩,
        .refl⟩
  · by_cases hn : n ∈ U
    · exact Or.inr (Or.inr ⟨hn, rfl, x, hx, Or.inl rfl, latReach_of_edge e⟩)
    · exact simInv_of_pr hZ hn ⟨(⟨n, hn⟩, false),
        ⟨true, Or.inr (Or.inl ⟨latReach_of_edge e, rfl, rfl⟩)⟩, .refl⟩
  · exact h.elim

/-- From an anchor `o` and a descent through latents to the observed `c`: the projection
reaches `c` with an arrowhead, or `c = o` and can be left again. -/
lemma simInv_descend {o c : V} (ho : o ∉ U) (hc : c ∉ U) {om : Bool}
    (hcl : CanLeave G U Z hx o om)
    (hd : (om = false ∧ c ∈ latReach G U o) ∨
      (om = true ∧ ∃ t ∈ U, o ∈ latReach G U t ∧ c ∈ latReach G U t)) :
    SimInv G U Z hx (c, true) ∧ (CanLeave G U Z hx c true ∨
      PR G U Z hx (⟨c, hc⟩, true)) := by
  rcases hd with ⟨rfl, hl⟩ | ⟨rfl, t, ht, hot, hct⟩
  · have hpr := pr_of_canLeave hcl ho (n := ⟨c, hc⟩) (Or.inl ⟨hl, rfl, rfl⟩)
    exact ⟨simInv_of_pr hZ hc hpr, Or.inr hpr⟩
  · by_cases hoc : o = c
    · subst hoc
      exact ⟨simInv_of_canLeave_true ho hcl, Or.inl hcl⟩
    · have hpr := pr_of_canLeave hcl ho (n := ⟨c, hc⟩)
        (Or.inr (Or.inr ⟨⟨fun e => hoc (congrArg Subtype.val e), t, ht, hot, hct⟩, rfl, rfl⟩))
      exact ⟨simInv_of_pr hZ hc hpr, Or.inr hpr⟩

/-- **The invariant is kept by every move of the ball in `G`.** -/
lemma simInv_step {s t : V × Bool} (hi : SimInv G U Z hx s) (h : (ofDAG G).mNext Z s t) :
    SimInv G U Z hx t := by
  obtain ⟨m, hh⟩ := s
  obtain ⟨n, j⟩ := t
  obtain ⟨o, hs, hp⟩ := h
  simp only at hs hp
  rcases hs with ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩ | ⟨hb, _⟩
  rotate_right
  · exact hb.elim
  -- a move down, along `m → n`
  · rcases hi with ⟨hm, _, hleave⟩ | ⟨hmU, rfl, o0, ho0, om0, hcl, hd⟩ |
      ⟨hmU, rfl, o0, ho0, hcl, hl⟩
    · have hcl := hleave false hp
      by_cases hn : n ∈ U
      · exact Or.inr (Or.inl ⟨hn, rfl, m, hm, false, hcl, Or.inl ⟨rfl, latReach_of_edge e⟩⟩)
      · exact simInv_of_pr hZ hn (pr_of_canLeave hcl hm (n := ⟨n, hn⟩)
          (Or.inl ⟨latReach_of_edge e, rfl, rfl⟩))
    · have hd' : (om0 = false ∧ n ∈ latReach G U o0) ∨
          (om0 = true ∧ ∃ t ∈ U, o0 ∈ latReach G U t ∧ n ∈ latReach G U t) := by
        rcases hd with ⟨h1, hl⟩ | ⟨h1, t, ht, hot, hmt⟩
        · exact Or.inl ⟨h1, latReach_tail hl hmU e⟩
        · exact Or.inr ⟨h1, t, ht, hot, latReach_tail hmt hmU e⟩
      by_cases hn : n ∈ U
      · exact Or.inr (Or.inl ⟨hn, rfl, o0, ho0, om0, hcl, hd'⟩)
      · exact (simInv_descend hZ ho0 hn hcl hd').1
    · have hd' : (true = false ∧ n ∈ latReach G U o0) ∨
          (true = true ∧ ∃ t ∈ U, o0 ∈ latReach G U t ∧ n ∈ latReach G U t) :=
        Or.inr ⟨rfl, m, hmU, hl, latReach_of_edge e⟩
      by_cases hn : n ∈ U
      · exact Or.inr (Or.inl ⟨hn, rfl, o0, ho0, true, hcl, hd'⟩)
      · exact (simInv_descend hZ ho0 hn hcl hd').1
  -- a move up, along `n → m`
  · rcases hi with ⟨hm, _, hleave⟩ | ⟨hmU, rfl, o0, ho0, om0, hcl, hd⟩ |
      ⟨hmU, rfl, o0, ho0, hcl, hl⟩
    · have hcl := hleave true hp
      by_cases hn : n ∈ U
      · exact Or.inr (Or.inr ⟨hn, rfl, m, hm, hcl, latReach_of_edge e⟩)
      · exact simInv_of_pr hZ hn (pr_of_canLeave hcl hm (n := ⟨n, hn⟩)
          (Or.inr (Or.inl ⟨latReach_of_edge e, rfl, rfl⟩)))
    · -- a bounce at the latent collider `m`, which has a descendant in `Z`
      obtain ⟨z, hz, hmz⟩ := (show ∃ z ∈ Z, G.Reaches m z from hp)
      have hzU : z ∉ U := Finset.mem_compl.mp (hZ hz)
      obtain ⟨w, hw, hmw, hwz⟩ := exists_obs_of_reaches hmz hzU hmU
      have hdw : (om0 = false ∧ w ∈ latReach G U o0) ∨
          (om0 = true ∧ ∃ t ∈ U, o0 ∈ latReach G U t ∧ w ∈ latReach G U t) := by
        rcases hd with ⟨h1, hl⟩ | ⟨h1, t, ht, hot, hmt⟩
        · exact Or.inl ⟨h1, latReach_trans hl hmU hmw⟩
        · exact Or.inr ⟨h1, t, ht, hot, latReach_trans hmt hmU hmw⟩
      have hclw : CanLeave G U Z hx w true := by
        rcases (simInv_descend hZ ho0 hw hcl hdw).2 with h | h
        · exact h
        · exact canLeave_of_reached hZ hw h hz hwz
      have hnw : w ∈ latReach G U n := latReach_trans (latReach_of_edge e) hmU hmw
      by_cases hn : n ∈ U
      · exact Or.inr (Or.inr ⟨hn, rfl, w, hw, hclw, hnw⟩)
      · exact simInv_of_pr hZ hn (pr_of_canLeave hclw hw (n := ⟨n, hn⟩)
          (Or.inr (Or.inl ⟨hnw, rfl, rfl⟩)))
    · have hno : o0 ∈ latReach G U n := latReach_trans (latReach_of_edge e) hmU hl
      by_cases hn : n ∈ U
      · exact Or.inr (Or.inr ⟨hn, rfl, o0, ho0, hcl, hno⟩)
      · exact simInv_of_pr hZ hn (pr_of_canLeave hcl ho0 (n := ⟨n, hn⟩)
          (Or.inr (Or.inl ⟨hno, rfl, rfl⟩)))

lemma simInv_reach {s t : V × Bool} (hi : SimInv G U Z hx s)
    (h : Relation.ReflTransGen ((ofDAG G).mNext Z) s t) : SimInv G U Z hx t := by
  induction h with
  | refl => exact hi
  | tail _ hst ih => exact simInv_step hZ ih hst

omit hZ

/-- **A3, for two vertices**: for observed `x`, `y` and an observed conditioning set,
d-separation in `G` is m-separation in the latent projection. -/
theorem dsep_iff_msep_proj (hZ : Z ⊆ Uᶜ) {x y : V} (hx : x ∉ U) (hy : y ∉ U) :
    G.DSeparated Z x y ↔ (proj G U).MSep (obsSet U Z) ⟨x, hx⟩ ⟨y, hy⟩ := by
  rw [dsep_iff_msep_ofDAG, msep_iff_ball, msep_iff_ball]
  constructor
  · rintro ⟨hne, h⟩
    refine ⟨fun e => hne (congrArg Subtype.val e), fun s0 hs0 j hr => ?_⟩
    obtain ⟨s1, hs1, hr1⟩ := reach_of_proj_start hZ hx hs0
    exact h s1 hs1 j (hr1.trans (reach_of_proj_reach hZ hr))
  · rintro ⟨hne, h⟩
    refine ⟨fun e => hne (Subtype.ext e), fun s0 hs0 j hr => ?_⟩
    rcases simInv_reach hZ (simInv_start hZ (hx := hx) hs0) hr with
      ⟨_, hy' | ⟨i, s1, hs1, hr1⟩, _⟩ | ⟨hyU, _⟩ | ⟨hyU, _⟩
    · exact hne (Subtype.ext hy'.symm)
    · exact h s1 hs1 i hr1
    · exact hy hyU
    · exact hy hyU

/-- **A3**: for observed `x`, `y` and an observed conditioning set, d-separation in `G`
equals d-separation in the exogenous form, and both equal m-separation in the latent
projection (`dsep_iff_msep_proj`). -/
theorem dsep_obs_exo (hZ : Z ⊆ Uᶜ) {x y : V} (hx : x ∉ U) (hy : y ∉ U) :
    (exo G U).DSeparated Z x y ↔ G.DSeparated Z x y := by
  rw [dsep_iff_msep_proj (G := exo G U) hZ hx hy, proj_exo, ← dsep_iff_msep_proj hZ hx hy]

/-- **A3 for sets** of observed vertices. -/
theorem dsepSet_obs_exo {X Y : Finset V} (hZ : Z ⊆ Uᶜ) (hX : X ⊆ Uᶜ) (hY : Y ⊆ Uᶜ) :
    SetSound.DSeparatedSet (exo G U) Z X Y ↔ SetSound.DSeparatedSet G Z X Y := by
  unfold SetSound.DSeparatedSet
  refine forall₂_congr fun x hx => forall₂_congr fun y hy => ?_
  rw [dsepPath_iff_dsep, dsepPath_iff_dsep]
  exact dsep_obs_exo hZ (Finset.mem_compl.mp (hX hx)) (Finset.mem_compl.mp (hY hy))

end proj

/-! ## A2: the canonical DAG -/

section canon

variable {O : Type u} [DecidableEq O] [Fintype O] (A : ADMG O)

/-- The edges of the canonical DAG: `a → b` for a directed edge, and from the latent
`(a, b)` to `a` and `b` for an arc `a ↔ b`. -/
def canonEdge : O ⊕ (O × O) → O ⊕ (O × O) → Prop
  | .inl a, .inl b => A.dir a b
  | .inr p, .inl b => A.bi p.1 p.2 ∧ (b = p.1 ∨ b = p.2)
  | _, .inr _ => False

/-- **The canonical DAG** of an ADMG: one latent root for each arc, with the two ends of
the arc as its children. -/
def canon : DAG (O ⊕ (O × O)) where
  edge := canonEdge A
  decEdge := fun u v => match u, v with
    | .inl a, .inl b => inferInstanceAs (Decidable (A.dir a b))
    | .inr p, .inl b => inferInstanceAs (Decidable (A.bi p.1 p.2 ∧ (b = p.1 ∨ b = p.2)))
    | .inl _, .inr _ => inferInstanceAs (Decidable False)
    | .inr _, .inr _ => inferInstanceAs (Decidable False)
  rank := fun v => match v with
    | .inl a => A.rank a + 1
    | .inr _ => 0
  rank_strict_mono := fun u v h => by
    rcases u with a | p <;> rcases v with b | q
    · exact Nat.succ_lt_succ (A.rank_strict_mono a b h)
    · exact h.elim
    · exact Nat.succ_pos _
    · exact h.elim

/-- The latents of the canonical DAG. -/
def canonU : Finset (O ⊕ (O × O)) := Finset.univ.filter (fun v => v.isRight)

omit [DecidableEq O] in
lemma inl_notMem_canonU (a : O) : (Sum.inl a : O ⊕ (O × O)) ∉ canonU := by simp [canonU]

/-- The observed vertices of the canonical DAG are the vertices of `A`. -/
def canonEquiv : O ≃ {v : O ⊕ (O × O) // v ∉ canonU} where
  toFun a := ⟨.inl a, inl_notMem_canonU a⟩
  invFun v := match v with
    | ⟨.inl a, _⟩ => a
    | ⟨.inr _, h⟩ => absurd (by simp [canonU]) h
  left_inv _ := rfl
  right_inv v := by
    rcases v with ⟨a | p, h⟩
    · rfl
    · exact absurd (by simp [canonU]) h

lemma latReach_canon_inl {a : O} {v : O ⊕ (O × O)} :
    v ∈ latReach (canon A) canonU (.inl a) ↔ ∃ b, v = .inl b ∧ A.dir a b := by
  rw [mem_latReach]
  constructor
  · rintro ⟨c, hac, hcv⟩
    rcases c with b | q
    · rcases Relation.ReflTransGen.cases_head hcv with rfl | ⟨d, hd, _⟩
      · exact ⟨b, rfl, hac⟩
      · exact absurd hd.1 (inl_notMem_canonU b)
    · exact hac.elim
  · rintro ⟨b, rfl, h⟩
    exact ⟨.inl b, h, .refl⟩

lemma latReach_canon_inr {p : O × O} {v : O ⊕ (O × O)} :
    v ∈ latReach (canon A) canonU (.inr p) ↔
      ∃ b, v = .inl b ∧ A.bi p.1 p.2 ∧ (b = p.1 ∨ b = p.2) := by
  rw [mem_latReach]
  constructor
  · rintro ⟨c, hpc, hcv⟩
    rcases c with b | q
    · rcases Relation.ReflTransGen.cases_head hcv with rfl | ⟨d, hd, _⟩
      · exact ⟨b, rfl, hpc⟩
      · exact absurd hd.1 (inl_notMem_canonU b)
    · exact hpc.elim
  · rintro ⟨b, rfl, h⟩
    exact ⟨.inl b, h, .refl⟩

lemma proj_canon_dir (a b : O) :
    A.dir a b ↔ (proj (canon A) canonU).dir (canonEquiv a) (canonEquiv b) := by
  show A.dir a b ↔ Sum.inl b ∈ latReach (canon A) canonU (.inl a)
  rw [latReach_canon_inl]
  exact ⟨fun h => ⟨b, rfl, h⟩, fun ⟨c, hc, h⟩ => Sum.inl_injective hc ▸ h⟩

lemma proj_canon_bi (a b : O) :
    A.bi a b ↔ (proj (canon A) canonU).bi (canonEquiv a) (canonEquiv b) := by
  show A.bi a b ↔ (canonEquiv a ≠ canonEquiv b ∧ ∃ u ∈ canonU,
    Sum.inl a ∈ latReach (canon A) canonU u ∧ Sum.inl b ∈ latReach (canon A) canonU u)
  constructor
  · intro h
    refine ⟨fun e => A.bi_irrefl a (by rwa [canonEquiv.injective e] at h ⊢), .inr (a, b),
      by simp [canonU], ?_, ?_⟩
    · exact (latReach_canon_inr A).mpr ⟨a, rfl, h, Or.inl rfl⟩
    · exact (latReach_canon_inr A).mpr ⟨b, rfl, h, Or.inr rfl⟩
  · rintro ⟨hne, u, hu, ha, hb⟩
    rcases u with c | p
    · exact absurd hu (inl_notMem_canonU c)
    · obtain ⟨a', ha', hbi, hpa⟩ := (latReach_canon_inr A).mp ha
      obtain ⟨b', hb', -, hpb⟩ := (latReach_canon_inr A).mp hb
      cases Sum.inl_injective ha'
      cases Sum.inl_injective hb'
      have hab : a ≠ b := fun e => hne (congrArg canonEquiv e)
      rcases hpa with rfl | rfl <;> rcases hpb with rfl | rfl
      · exact absurd rfl hab
      · exact hbi
      · exact A.bi_symm _ _ hbi
      · exact absurd rfl hab

/-- **A2: m-separation in `A` is d-separation in its canonical DAG.** -/
theorem msep_iff_dsep (Z : Finset O) (x y : O) :
    A.MSep Z x y ↔
      (canon A).DSeparated (Z.map ⟨Sum.inl, Sum.inl_injective⟩) (.inl x) (.inl y) := by
  have hZ : Z.map ⟨Sum.inl, Sum.inl_injective⟩ ⊆ (canonU : Finset (O ⊕ (O × O)))ᶜ := by
    intro v hv
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hv
    exact Finset.mem_compl.mpr (inl_notMem_canonU a)
  rw [dsep_iff_msep_proj hZ (inl_notMem_canonU x) (inl_notMem_canonU y),
    msep_map_iff canonEquiv (proj_canon_dir A) (proj_canon_bi A)]
  have hset : Z.map canonEquiv.toEmbedding =
      obsSet canonU (Z.map ⟨Sum.inl, Sum.inl_injective⟩) := by
    ext v
    rcases v with ⟨a | p, h⟩
    · simp [obsSet, canonEquiv]
    · exact absurd (by simp [canonU]) h
  rw [hset]
  rfl

/-- **m-separation is decidable**, through A2 and the Bayes ball of the canonical DAG. -/
instance decMSep (Z : Finset O) (x y : O) : Decidable (A.MSep Z x y) :=
  decidable_of_iff _ (msep_iff_dsep A Z x y).symm

instance decMSepSet (Z X Y : Finset O) : Decidable (A.MSepSet Z X Y) := by
  unfold MSepSet
  infer_instance

end canon

end PearlDoCalculus.ADMG
