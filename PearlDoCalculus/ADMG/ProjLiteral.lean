/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.ADMG.Projection
public import PearlDoCalculus.Soundness.WalkPath

/-!
# The latent projection of RERS, literally (phase V, unit V3b)

`ADMG.proj` defines the latent projection through `latReach`: `a → b` when `a` reaches `b`
by a directed path whose middle vertices are latent, and `a ↔ b` when `a ≠ b` and some
latent reaches both in this way. RERS Definition A.2 (Richardson, Evans, Robins and
Shpitser 2023, suppl. p. 3) is stated with paths instead. For distinct observed `a`, `b`:

* "(i) G(V) contains an edge a → b if there is a directed path a → ··· → b on which every
  non-endpoint vertex is in L";
* "(ii) G(V) contains an edge a ↔ b if there exists a path between a and b such that the
  non-endpoints are all non-colliders in L, and such that the edge adjacent to a and the
  edge adjacent to b both have arrowheads at those vertices."

This file states (i) and (ii) as written, with the library's paths in a DAG (a `DAG.Walk`
whose vertices are distinct, `DAG.Walk.IsPath`): `LitDir` and `LitBi`. `projLit G U` is the
ADMG they define, and `projLit_eq` proves it equal to `proj G U`. No assumption is made on
the latents: they may have parents.

**Proof.**
* (i) is `latReach` (`litDir_iff`): a directed walk is a path, since the rank increases
  along it.
* (ii) from a path (`litBi_iff`, forward): the path starts with a step into `a` and ends with
  a step into `b`, and has no collider, so it goes backwards from `a` to a latent source
  `u` and forwards from `u` to `b` (`exists_source`). So `u` reaches both.
* (ii) to a path (`litBi_iff`, backward): among the latents that reach both `a` and `b`,
  take `u` of greatest rank. Its two directed paths to `a` and to `b` meet only at `u`: a
  later common vertex would be a latent of greater rank reaching both. The first path
  reversed, followed by the second (`revApp`), is then a path with the properties of
  (ii).

**Main results.** `ADMG.LitDir`, `ADMG.LitBi`, `ADMG.litDir_iff`, `ADMG.litBi_iff`,
`ADMG.projLit`, `ADMG.projLit_eq`.
-/

@[expose] public section

open PearlDoCalculus DAG Classical

namespace PearlDoCalculus.ADMG

variable {V : Type*} [DecidableEq V] [Fintype V] {G : DAG V} {U : Finset V}

namespace ProjLit

/-! ## Walks in a DAG: directions and marks -/

/-- Every step goes forward: a directed walk. -/
def AllFwd : {a b : V} → Walk G a b → Prop
  | _, _, .nil _ => True
  | _, _, .fwd _ r => AllFwd r
  | _, _, .bwd _ _ => False

/-- The first step points backwards, so the edge at the start has its arrowhead there. -/
def StartsBwd : {a b : V} → Walk G a b → Prop
  | _, _, .bwd _ _ => True
  | _, _, _ => False

/-- The last step points forwards, so the edge at the end has its arrowhead there. -/
def EndsFwd : {a b : V} → Walk G a b → Prop
  | _, _, .nil _ => False
  | _, _, .fwd _ r => r.length = 0 ∨ EndsFwd r
  | _, _, .bwd _ r => EndsFwd r

/-- **Every non-endpoint vertex is a non-collider in `U`.** The mark `i` says how the
current vertex was entered: `none` at the start (an endpoint), `some true` by a forward step
(an arrowhead at it), `some false` by a backward step (a tail at it). A vertex is a
collider when it is entered with an arrowhead and left by a backward step, whose arrowhead
is also at it. The end vertex is not checked. -/
def LatNonColl (U : Finset V) : Option Bool → {a b : V} → Walk G a b → Prop
  | _, _, _, .nil _ => True
  | i, a, _, .fwd _ r => (i ≠ none → a ∈ U) ∧ LatNonColl U (some true) r
  | i, a, _, .bwd _ r => (i ≠ none → a ∈ U ∧ i ≠ some true) ∧ LatNonColl U (some false) r

/-- The first walk reversed, followed by the second. -/
def revApp : {u a b : V} → Walk G u a → Walk G u b → Walk G a b
  | _, _, _, .nil _, s => s
  | _, _, _, .fwd e r, s => revApp r (.bwd e s)
  | _, _, _, .bwd e r, s => revApp r (.fwd e s)

lemma support_ne_nil {a b : V} (p : Walk G a b) : p.support ≠ [] := by
  cases p <;> simp [Walk.support]

lemma support_head {a b : V} (p : Walk G a b) : p.support = a :: p.support.tail := by
  cases p <;> simp [Walk.support]

lemma dropLast_fwd {a b c : V} (e : G.edge a b) (r : Walk G b c) :
    (Walk.fwd e r).support.dropLast = a :: r.support.dropLast := by
  show (a :: r.support).dropLast = _
  exact List.dropLast_cons_of_ne_nil (support_ne_nil r)

lemma dropLast_bwd {a b c : V} (e : G.edge b a) (r : Walk G b c) :
    (Walk.bwd e r).support.dropLast = a :: r.support.dropLast := by
  show (a :: r.support).dropLast = _
  exact List.dropLast_cons_of_ne_nil (support_ne_nil r)

lemma start_mem_dropLast {a b : V} (r : Walk G a b) (h : r.length ≠ 0) :
    a ∈ r.support.dropLast := by
  cases r with
  | nil => exact absurd rfl h
  | fwd e r => rw [dropLast_fwd]; exact List.mem_cons_self
  | bwd e r => rw [dropLast_bwd]; exact List.mem_cons_self

/-! ## Directed walks -/

lemma rank_le_of_allFwd {a b : V} (p : Walk G a b) (hp : AllFwd p) :
    ∀ v ∈ p.support, G.rank a ≤ G.rank v := by
  induction p with
  | nil => intro v hv; rw [List.mem_singleton.mp hv]
  | fwd e r ih =>
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact le_rfl
    · exact (G.rank_strict_mono _ _ e).le.trans (ih hp v hv)
  | bwd e r _ => exact (hp : False).elim

lemma rank_lt_of_mem_tail {a b : V} (p : Walk G a b) (hp : AllFwd p) :
    ∀ v ∈ p.support.tail, G.rank a < G.rank v := by
  cases p with
  | nil => intro v hv; simp [Walk.support] at hv
  | fwd e r => exact fun v hv => (G.rank_strict_mono _ _ e).trans_le (rank_le_of_allFwd r hp v hv)
  | bwd e r => exact (hp : False).elim

/-- **A directed walk is a path**: the rank increases along it. -/
lemma isPath_of_allFwd {a b : V} (p : Walk G a b) (hp : AllFwd p) : p.IsPath := by
  induction p with
  | nil => exact List.nodup_singleton _
  | @fwd a' b' c' e r ih =>
    show (a' :: r.support).Nodup
    refine List.nodup_cons.mpr ⟨fun ha => ?_, ih hp⟩
    exact absurd (rank_le_of_allFwd r hp a' ha) (not_le.mpr (G.rank_strict_mono _ _ e))
  | bwd e r _ => exact (hp : False).elim

/-- A chain of steps out of latents is a directed walk whose vertices, except the last, are
latent. -/
lemma exists_dirWalk {c a : V} (h : Relation.ReflTransGen (latEdge G U) c a) :
    ∃ r : Walk G c a, AllFwd r ∧ ∀ v ∈ r.support.dropLast, v ∈ U := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨.nil _, trivial, by simp [Walk.support]⟩
  | head hcd _ ih =>
    obtain ⟨r, hr, hU⟩ := ih
    refine ⟨.fwd hcd.2 r, hr, ?_⟩
    rw [dropLast_fwd]
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact hcd.1
    · exact hU v hv

/-- Conversely, from any vertex of such a walk the steps out of latents lead to its end. -/
lemma rtg_of_dirWalk {c a : V} (r : Walk G c a) (hr : AllFwd r)
    (hU : ∀ v ∈ r.support.dropLast, v ∈ U) :
    ∀ w ∈ r.support, Relation.ReflTransGen (latEdge G U) w a := by
  induction r with
  | nil => intro w hw; rw [List.mem_singleton.mp hw]
  | @fwd c' d' a' e r ih =>
    rw [dropLast_fwd] at hU
    have hU' : ∀ v ∈ r.support.dropLast, v ∈ U := fun v hv => hU v (List.mem_cons_of_mem _ hv)
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact Relation.ReflTransGen.head ⟨hU _ List.mem_cons_self, e⟩
        (ih hr hU' _ (Walk.start_mem_support r))
    · exact ih hr hU' w hw
  | bwd e r _ => exact (hr : False).elim

lemma mem_latReach_of_rtg {w a : V} (h : Relation.ReflTransGen (latEdge G U) w a)
    (hne : w ≠ a) : w ∈ U ∧ a ∈ latReach G U w := by
  rcases h.cases_head with h | ⟨d, hwd, hda⟩
  · exact absurd h hne
  · exact ⟨hwd.1, mem_latReach.mpr ⟨d, hwd.2, hda⟩⟩

lemma mem_latReach_of_rtg_edge {u y a : V} (h : Relation.ReflTransGen (latEdge G U) u y)
    (hy : y ∈ U) (e : G.edge y a) : a ∈ latReach G U u := by
  rcases h.cases_head with rfl | ⟨d, hud, hdy⟩
  · exact mem_latReach.mpr ⟨a, e, .refl⟩
  · exact mem_latReach.mpr ⟨d, hud.2, hdy.tail ⟨hy, e⟩⟩

/-! ## From a path of (ii) to a common latent ancestor -/

/-- Entered by an arrowhead, a walk with no collider goes forwards to its end. -/
lemma rtg_of_latNonColl_true {x b : V} (p : Walk G x b)
    (hp : LatNonColl U (some true) p) : Relation.ReflTransGen (latEdge G U) x b := by
  induction p with
  | nil => exact .refl
  | fwd e r ih => exact Relation.ReflTransGen.head ⟨hp.1 (Option.some_ne_none _), e⟩ (ih hp.2)
  | bwd e r _ => exact absurd rfl (hp.1 (Option.some_ne_none _)).2

lemma start_mem_U {x b : V} (h : Bool) (p : Walk G x b) (hp : LatNonColl U (some h) p)
    (he : EndsFwd p) : x ∈ U := by
  cases p with
  | nil => exact (he : False).elim
  | fwd e r => exact hp.1 (Option.some_ne_none _)
  | bwd e r => exact (hp.1 (Option.some_ne_none _)).1

/-- **The source.** Entered by a tail and ending with a step forwards, a walk with no
collider goes backwards to a latent `u` and then forwards to its end. -/
lemma exists_source {x b : V} (p : Walk G x b) (hp : LatNonColl U (some false) p)
    (he : EndsFwd p) :
    ∃ u ∈ U, Relation.ReflTransGen (latEdge G U) u x ∧ b ∈ latReach G U u := by
  induction p with
  | nil => exact (he : False).elim
  | fwd e r _ =>
    exact ⟨_, hp.1 (Option.some_ne_none _), .refl,
      mem_latReach.mpr ⟨_, e, rtg_of_latNonColl_true r hp.2⟩⟩
  | bwd e r ih =>
    obtain ⟨u, hu, huy, hb⟩ := ih hp.2 he
    exact ⟨u, hu, huy.tail ⟨start_mem_U false r hp.2 he, e⟩, hb⟩

/-! ## From a common latent ancestor to a path of (ii) -/

lemma support_revApp {u a b : V} (q : Walk G u a) (s : Walk G u b) :
    (revApp q s).support = q.support.reverse ++ s.support.tail := by
  induction q with
  | nil => exact support_head s
  | fwd e r ih =>
    show (revApp r (Walk.bwd e s)).support = _
    rw [ih]
    simp only [Walk.support, List.tail_cons, List.reverse_cons, List.append_assoc,
      List.singleton_append]
    rw [← support_head s]
  | bwd e r ih =>
    show (revApp r (Walk.fwd e s)).support = _
    rw [ih]
    simp only [Walk.support, List.tail_cons, List.reverse_cons, List.append_assoc,
      List.singleton_append]
    rw [← support_head s]

lemma startsBwd_revApp {u a b : V} (q : Walk G u a) (s : Walk G u b) (hq : AllFwd q)
    (hs : StartsBwd s) : StartsBwd (revApp q s) := by
  induction q with
  | nil => exact hs
  | fwd e r ih => exact ih (Walk.bwd e s) hq (by exact True.intro)
  | bwd e r _ => exact (hq : False).elim

lemma endsFwd_revApp {u a b : V} (q : Walk G u a) (s : Walk G u b) (hs : EndsFwd s) :
    EndsFwd (revApp q s) := by
  induction q with
  | nil => exact hs
  | fwd e r ih => exact ih (Walk.bwd e s) hs
  | bwd e r ih => exact ih (Walk.fwd e s) (Or.inr hs)

lemma endsFwd_of_allFwd {a b : V} (p : Walk G a b) (hp : AllFwd p) (h : p.length ≠ 0) :
    EndsFwd p := by
  induction p with
  | nil => exact absurd rfl h
  | fwd e r ih =>
    by_cases hr : r.length = 0
    · exact Or.inl hr
    · exact Or.inr (ih hp hr)
  | bwd e r _ => exact (hp : False).elim

lemma latNonColl_of_dir {a b : V} (p : Walk G a b) (hp : AllFwd p)
    (hU : ∀ v ∈ p.support.dropLast, v ∈ U) (i : Option Bool) : LatNonColl U i p := by
  induction p generalizing i with
  | nil => trivial
  | fwd e r ih =>
    rw [dropLast_fwd] at hU
    exact ⟨fun _ => hU _ List.mem_cons_self,
      ih hp (fun v hv => hU v (List.mem_cons_of_mem _ hv)) _⟩
  | bwd e r _ => exact (hp : False).elim

lemma latNonColl_revApp {u a b : V} (q : Walk G u a) (s : Walk G u b) (hq : AllFwd q)
    (hU : ∀ v ∈ q.support.dropLast, v ∈ U)
    (hs : LatNonColl U (if q.length = 0 then none else some false) s) :
    LatNonColl U none (revApp q s) := by
  induction q with
  | nil v => rw [if_pos (show (Walk.nil v : Walk G v v).length = 0 from rfl)] at hs; exact hs
  | @fwd u' y a' e r ih =>
    rw [if_neg (show ¬ (Walk.fwd e r).length = 0 from Nat.succ_ne_zero _)] at hs
    rw [dropLast_fwd] at hU
    have hrU : ∀ v ∈ r.support.dropLast, v ∈ U := fun v hv => hU v (List.mem_cons_of_mem _ hv)
    refine ih (Walk.bwd e s) hq hrU ?_
    by_cases hr0 : r.length = 0
    · rw [if_pos hr0]
      exact ⟨fun hn => absurd rfl hn, hs⟩
    · rw [if_neg hr0]
      exact ⟨fun _ => ⟨hrU _ (start_mem_dropLast r hr0), by decide⟩, hs⟩
  | bwd e r _ => exact (hq : False).elim

end ProjLit

open ProjLit

/-! ## RERS Definition A.2 -/

variable (G U) in
/-- **RERS Definition A.2 (i)**: `a ≠ b`, and there is a directed path `a → ··· → b` on
which every non-endpoint vertex is latent. -/
def LitDir (a b : V) : Prop :=
  a ≠ b ∧ ∃ p : Walk G a b, p.IsPath ∧ AllFwd p ∧ ∀ v ∈ p.support.tail.dropLast, v ∈ U

variable (G U) in
/-- **RERS Definition A.2 (ii)**: `a ≠ b`, and there is a path between `a` and `b` whose
non-endpoints are all latent non-colliders, and whose edges at `a` and at `b` have their
arrowheads there. -/
def LitBi (a b : V) : Prop :=
  a ≠ b ∧ ∃ p : Walk G a b, p.IsPath ∧ StartsBwd p ∧ EndsFwd p ∧ LatNonColl U none p

/-- **(i) is `latReach`.** -/
theorem litDir_iff {a b : V} : LitDir G U a b ↔ b ∈ latReach G U a := by
  constructor
  · rintro ⟨hne, p, -, hp, hU⟩
    cases p with
    | nil => exact absurd rfl hne
    | fwd e r => exact mem_latReach.mpr ⟨_, e, rtg_of_dirWalk r hp hU _ (Walk.start_mem_support r)⟩
    | bwd e r => exact (hp : False).elim
  · intro h
    obtain ⟨c, e, hc⟩ := mem_latReach.mp h
    obtain ⟨r, hr, hU⟩ := exists_dirWalk hc
    refine ⟨fun hab => ?_, .fwd e r, isPath_of_allFwd _ hr, hr, hU⟩
    subst hab
    exact lt_irrefl _ (rank_lt_of_mem_latReach h)

/-- **(ii) is "some latent reaches both"**, for observed `a` and `b`. -/
theorem litBi_iff {a b : V} (ha : a ∉ U) (hb : b ∉ U) :
    LitBi G U a b ↔ a ≠ b ∧ ∃ u ∈ U, a ∈ latReach G U u ∧ b ∈ latReach G U u := by
  constructor
  · rintro ⟨hne, p, -, hs, he, hl⟩
    cases p with
    | nil => exact (hs : False).elim
    | fwd e r => exact (hs : False).elim
    | bwd e r =>
      obtain ⟨u, hu, huy, hbu⟩ := exists_source r hl.2 he
      exact ⟨hne, u, hu, mem_latReach_of_rtg_edge huy (start_mem_U false r hl.2 he) e, hbu⟩
  · rintro ⟨hne, u0, hu0, ha0, hb0⟩
    obtain ⟨u, huS, hmax⟩ := Finset.exists_max_image
      (U.filter fun w => a ∈ latReach G U w ∧ b ∈ latReach G U w) G.rank
      ⟨u0, Finset.mem_filter.mpr ⟨hu0, ha0, hb0⟩⟩
    obtain ⟨hu, hau, hbu⟩ := Finset.mem_filter.mp huS
    obtain ⟨c1, e1, h1⟩ := mem_latReach.mp hau
    obtain ⟨c2, e2, h2⟩ := mem_latReach.mp hbu
    obtain ⟨r1, hr1, hU1⟩ := exists_dirWalk h1
    obtain ⟨r2, hr2, hU2⟩ := exists_dirWalk h2
    have hqU : ∀ v ∈ (Walk.fwd e1 r1).support.dropLast, v ∈ U := by
      rw [dropLast_fwd]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact hu
      · exact hU1 v hv
    have hsU : ∀ v ∈ (Walk.fwd e2 r2).support.dropLast, v ∈ U := by
      rw [dropLast_fwd]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact hu
      · exact hU2 v hv
    refine ⟨hne, revApp (Walk.fwd e1 r1) (Walk.fwd e2 r2), ?_, ?_, ?_, ?_⟩
    · show (revApp (Walk.fwd e1 r1) (Walk.fwd e2 r2)).support.Nodup
      rw [support_revApp]
      refine List.nodup_append.mpr ⟨List.nodup_reverse.mpr (isPath_of_allFwd (Walk.fwd e1 r1) hr1),
        List.Nodup.sublist (List.tail_sublist _) (isPath_of_allFwd (Walk.fwd e2 r2) hr2),
        fun w hw w' hw' heq => ?_⟩
      subst heq
      have hwa := rtg_of_dirWalk (Walk.fwd e1 r1) hr1 hqU w (List.mem_reverse.mp hw)
      have hwb := rtg_of_dirWalk (Walk.fwd e2 r2) hr2 hsU w ((List.tail_sublist _).subset hw')
      have hrank := rank_lt_of_mem_tail (Walk.fwd e2 r2) hr2 w hw'
      have hwa' : w ≠ a := by
        rintro rfl
        exact ha (mem_latReach_of_rtg hwb hne).1
      have hwb' : w ≠ b := by
        rintro rfl
        exact hb (mem_latReach_of_rtg hwa (Ne.symm hne)).1
      obtain ⟨hwU, haw⟩ := mem_latReach_of_rtg hwa hwa'
      obtain ⟨-, hbw⟩ := mem_latReach_of_rtg hwb hwb'
      exact absurd (hmax w (Finset.mem_filter.mpr ⟨hwU, haw, hbw⟩)) (not_le.mpr hrank)
    · exact startsBwd_revApp r1 (Walk.bwd e1 (Walk.fwd e2 r2)) hr1 (by exact True.intro)
    · exact endsFwd_revApp _ _ (endsFwd_of_allFwd (Walk.fwd e2 r2) hr2 (Nat.succ_ne_zero _))
    · refine latNonColl_revApp (Walk.fwd e1 r1) _ hr1 hqU ?_
      rw [if_neg (show ¬ (Walk.fwd e1 r1).length = 0 from Nat.succ_ne_zero _)]
      exact latNonColl_of_dir (Walk.fwd e2 r2) hr2 hsU _

variable (G U) in
/-- **The latent projection of RERS Definition A.2**, as an ADMG on the observed
vertices. -/
noncomputable def projLit : ADMG {v // v ∉ U} where
  dir a b := LitDir G U a.1 b.1
  decDir := fun _ _ => Classical.dec _
  bi a b := LitBi G U a.1 b.1
  decBi := fun _ _ => Classical.dec _
  bi_symm a b h := by
    obtain ⟨hne, u, hu, h1, h2⟩ := (litBi_iff a.2 b.2).mp h
    exact (litBi_iff b.2 a.2).mpr ⟨Ne.symm hne, u, hu, h2, h1⟩
  bi_irrefl _ h := h.1 rfl
  rank a := G.rank a.1
  rank_strict_mono _ _ h := rank_lt_of_mem_latReach (litDir_iff.mp h)

variable (G U) in
/-- **RERS's latent projection is the library's.** -/
theorem projLit_eq : projLit G U = proj G U := by
  refine ADMG.ext (fun a b => litDir_iff) (fun a b => ?_) (fun _ => rfl)
  show LitBi G U a.1 b.1 ↔ (a ≠ b ∧ ∃ u ∈ U, a.1 ∈ latReach G U u ∧ b.1 ∈ latReach G U u)
  rw [litBi_iff a.2 b.2, Ne, Ne, Subtype.ext_iff]

end PearlDoCalculus.ADMG
