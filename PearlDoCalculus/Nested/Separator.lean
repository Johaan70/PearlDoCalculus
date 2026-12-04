/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.Nested.Invariance
public import PearlDoCalculus.Nested.MarkovLat

/-!
# A nested factorization is nested Markov

`docs/design-phase3b.md`, item 2, second direction: `P^c_f ⊆ P^c_m`, so the source's
`prop:nested_global_factorization` for positive laws.

* **The separator** (the check C3). In a graph `C` whose edges are edges of `B`, the
  closure of `X` under the hyperedges `D ∪ pa(D)` of the districts of `C`, through
  vertices outside `Z` (`famClosure`), misses `Y` when `X` and `Y` are m-separated by `Z`
  in `B` and every hyperedge lies in the ancestors of `X ∪ Y ∪ Z` (`famClosure_disjoint`).
  The ball reaches every vertex of the closure (`ballArr_hyper`): a vertex the ball
  reaches that has no descendant in `Z` is an ancestor of `X` or of `Y`, so the ball can
  restart at it from `X` with a tail, or it reaches `Y` (`ballArr_anc`).
* **A product along a separator gives an independence** (`funOf_of_split`): if the
  margin of `q` on an ancestral set is `F · G`, with `F` a function of `L ∪ Z` and `G` of
  the rest, and `X ⊆ L` misses `Y`, `Z` and `W`, then `q(x_X | x_Y, x_Z)` is a function of
  `x_X, x_Z`.
* **Fixing a childless vertex of a kernel that factorizes at the top is summing it out**
  (`fixK_childless`); so the margin on an ancestral set is the kernel of a valid sequence
  (`margin_seq`), and it factorizes over the districts of the induced graph.
* So a positive law that nested-factorizes is nested Markov
  (`nestedMarkov_of_nestedFactorizes`), and the three properties are equivalent
  (`nestedMarkov_iff_nestedFactorizes`, `nestedFactorizes_iff_K`).

**Main definitions.** `ADMG.ballArr`, `ADMG.MAdj`, `ADMG.famClosure`, `ADMG.TopFactor`,
`ADMG.FactorFrom`.

**Main results.** `ADMG.famClosure_disjoint`, `ADMG.funOf_of_split`,
`ADMG.fixK_childless`, `ADMG.margin_seq`, `ADMG.nestedMarkov_of_nestedFactorizes`,
`ADMG.nestedMarkov_iff_nestedFactorizes`, `ADMG.nestedFactorizes_iff_K`.
-/

@[expose] public section

open PearlDoCalculus.DAG.CausalModel
open scoped ENNReal

namespace PearlDoCalculus.ADMG

variable {O : Type*} [DecidableEq O] [Fintype O] {α : O → Type*}

/-! ## The separator -/

/-- The ball from some vertex of `X` reaches `c`, or `c` is in `X`. -/
def ballArr (B : ADMG O) (Z X : Finset O) (c : O) : Prop :=
  c ∈ X ∨ ∃ x ∈ X, ∃ h, B.ballFrom Z x (c, h)

/-- `u` and `v` lie in one hyperedge `D ∪ pa(D)` of a district of `C` through `N`. -/
def MAdj (C : ADMG O) (N : Finset O) (u v : O) : Prop :=
  ∃ d ∈ N, u ∈ C.dis d ∪ C.paSet (C.dis d) ∧ v ∈ C.dis d ∪ C.paSet (C.dis d)

/-- **The closure of `X` under the hyperedges, through vertices outside `Z`.** -/
noncomputable def famClosure (C : ADMG O) (N Z X : Finset O) : Finset O := by
  classical
  exact Finset.univ.filter fun v =>
    v ∉ Z ∧ ∃ x ∈ X, Relation.ReflTransGen (fun a b => C.MAdj N a b ∧ b ∉ Z) x v

theorem mem_famClosure {C : ADMG O} {N Z X : Finset O} {v : O} :
    v ∈ C.famClosure N Z X ↔
      v ∉ Z ∧ ∃ x ∈ X, Relation.ReflTransGen (fun a b => C.MAdj N a b ∧ b ∉ Z) x v := by
  unfold famClosure
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

section graph

variable {B C : ADMG O} {Z X Y : Finset O}


/-- The ball goes down a directed path with no vertex in `Z`. -/
theorem ballFrom_desc {x c w : O} (hcw : B.Reaches c w) (hc : ∀ z ∈ Z, ¬ B.Reaches c z)
    {h : Bool} (hb : B.ballFrom Z x (c, h)) : ∃ h', B.ballFrom Z x (w, h') := by
  have hcw' : Relation.ReflTransGen B.dir c w := hcw
  clear hcw
  induction hcw' with
  | refl => exact ⟨h, hb⟩
  | @tail m w' hcm hmw ih =>
    obtain ⟨hm, s, hs, hr⟩ := ih
    have hmZ : m ∉ Z := fun hmZ => hc m hmZ hcm
    exact ⟨true, s, hs, hr.tail ⟨false, Or.inl ⟨hmw, rfl, rfl⟩, by cases hm <;> exact hmZ⟩⟩


/-- The ball from the end of a directed path with no vertex in `Z` goes up to its start,
which it reaches with a tail. -/
theorem ballFrom_anc {c w : O} (hcw : B.Reaches c w) (hc : ∀ z ∈ Z, ¬ B.Reaches c z) :
    c = w ∨ B.ballFrom Z w (c, false) := by
  have hcw' : Relation.ReflTransGen B.dir c w := hcw
  clear hcw
  induction hcw' using Relation.ReflTransGen.head_induction_on with
  | refl => exact Or.inl rfl
  | @head c m hcm hmw ih =>
    have hm : ∀ z ∈ Z, ¬ B.Reaches m z := fun z hz hmz =>
      hc z hz (Relation.ReflTransGen.head hcm hmz)
    rcases ih hm with e | ⟨s, hs, hr⟩
    · subst e
      exact Or.inr ⟨(c, false), ⟨true, Or.inr (Or.inl ⟨hcm, rfl, rfl⟩)⟩, .refl⟩
    · have hmZ : m ∉ Z := fun hmZ => hm m hmZ .refl
      exact Or.inr ⟨s, hs, hr.tail ⟨true, Or.inr (Or.inl ⟨hcm, rfl, rfl⟩), hmZ⟩⟩


theorem no_ball (hsep : B.MSepSet Z X Y) {x y : O} (hx : x ∈ X) (hy : y ∈ Y) {h : Bool}
    (hb : B.ballFrom Z x (y, h)) : False := by
  obtain ⟨s, hs, hr⟩ := hb
  exact ((msep_iff_ball B Z x y).mp (hsep x hx y hy)).2 s hs h hr


/-- **A reached vertex with no descendant in `Z`** is in `X`, or the ball from `X` reaches
it with a tail: it is an ancestor of `X` or of `Y`, and not of `Y`. -/
theorem ballArr_anc (hsep : B.MSepSet Z X Y) {c w : O} (hw : w ∈ X ∨ w ∈ Y)
    (hcw : B.Reaches c w) (hc : ∀ z ∈ Z, ¬ B.Reaches c z) (harr : B.ballArr Z X c) :
    c ∈ X ∨ ∃ x ∈ X, B.ballFrom Z x (c, false) := by
  rcases hw with hwX | hwY
  · rcases ballFrom_anc hcw hc with rfl | hb
    · exact Or.inl hwX
    · exact Or.inr ⟨w, hwX, hb⟩
  · exfalso
    rcases harr with hcX | ⟨x, hx, h, hb⟩
    · have hcw' : Relation.ReflTransGen B.dir c w := hcw
      rcases Relation.ReflTransGen.cases_head hcw' with rfl | ⟨m, hcm, hmw⟩
      · exact ((msep_iff_ball B Z c c).mp (hsep c hcX c hwY)).1 rfl
      · have hm : ∀ z ∈ Z, ¬ B.Reaches m z := fun z hz hmz =>
          hc z hz (Relation.ReflTransGen.head hcm hmz)
        obtain ⟨h', hb'⟩ := ballFrom_desc (x := c) (h := true) hmw hm
          ⟨(m, true), ⟨false, Or.inl ⟨hcm, rfl, rfl⟩⟩, .refl⟩
        exact no_ball hsep hcX hwY hb'
    · obtain ⟨h', hb'⟩ := ballFrom_desc hcw hc hb
      exact no_ball hsep hx hwY hb'


/-- **From a reached ancestor outside `Z`, the ball leaves by any edge.** -/
theorem leave_any (hsep : B.MSepSet Z X Y) {c : O} (hS : ∃ w ∈ X ∪ Y ∪ Z, B.Reaches c w)
    (hcZ : c ∉ Z) (harr : B.ballArr Z X c) :
    ∃ x ∈ X, ∀ t : O × Bool, (∃ o, B.Step c t.1 o t.2) → B.ballFrom Z x t := by
  by_cases hreach : ∃ z ∈ Z, B.Reaches c z
  · rcases harr with hcX | ⟨x, hx, h, s, hs, hr⟩
    · exact ⟨c, hcX, fun t ht => ⟨t, ht, .refl⟩⟩
    · refine ⟨x, hx, fun t ⟨o, hst⟩ => ⟨s, hs, hr.tail ⟨o, hst, ?_⟩⟩⟩
      cases h <;> cases o
      exacts [hcZ, hcZ, hcZ, hreach]
  · have hc : ∀ z ∈ Z, ¬ B.Reaches c z := fun z hz hcz => hreach ⟨z, hz, hcz⟩
    obtain ⟨w, hw, hcw⟩ := hS
    have hw' : w ∈ X ∨ w ∈ Y := by
      rcases Finset.mem_union.mp hw with h | h
      · exact Finset.mem_union.mp h
      · exact absurd hcw (hc w h)
    rcases ballArr_anc hsep hw' hcw hc harr with hcX | ⟨x, hx, hb⟩
    · exact ⟨c, hcX, fun t ht => ⟨t, ht, .refl⟩⟩
    · exact ⟨x, hx, fun t ht => ballFrom_of_free hcZ (Or.inr hb) ht⟩


/-- **From an ancestor the ball reaches with an arrowhead, it leaves by an arrowhead.** -/
theorem leave_arrow (hsep : B.MSepSet Z X Y) {c x : O} (hS : ∃ w ∈ X ∪ Y ∪ Z, B.Reaches c w)
    (hx : x ∈ X) (hb : B.ballFrom Z x (c, true)) :
    ∃ x' ∈ X, ∀ t : O × Bool, B.Step c t.1 true t.2 → B.ballFrom Z x' t := by
  by_cases hreach : ∃ z ∈ Z, B.Reaches c z
  · obtain ⟨s, hs, hr⟩ := hb
    exact ⟨x, hx, fun t hst => ⟨s, hs, hr.tail ⟨true, hst, hreach⟩⟩⟩
  · have hcZ : c ∉ Z := fun hcZ => hreach ⟨c, hcZ, .refl⟩
    obtain ⟨x', hx', hall⟩ := leave_any hsep hS hcZ (Or.inr ⟨x, hx, true, hb⟩)
    exact ⟨x', hx', fun t hst => hall t ⟨true, hst⟩⟩

/-- **The ball crosses a hyperedge**: if it reaches one vertex of `D ∪ pa(D)` outside `Z`,
it reaches every other. -/
theorem ballArr_hyper (hdir : ∀ a b, C.dir a b → B.dir a b)
    (hbi : ∀ a b, C.bi a b → B.bi a b) (hsep : B.MSepSet Z X Y) {d : O}
    (hS : ∀ v ∈ C.dis d ∪ C.paSet (C.dis d), ∃ w ∈ X ∪ Y ∪ Z, B.Reaches v w) {u v : O}
    (hu : u ∈ C.dis d ∪ C.paSet (C.dis d)) (hv : v ∈ C.dis d ∪ C.paSet (C.dis d))
    (huZ : u ∉ Z) (harr : B.ballArr Z X u) : B.ballArr Z X v := by
  set D := C.dis d
  obtain ⟨d0, hd0, hbase⟩ : ∃ d0 ∈ D,
      (∃ x ∈ X, ∀ t : O × Bool, B.Step d0 t.1 true t.2 → B.ballFrom Z x t) ∧
        B.ballArr Z X d0 := by
    obtain ⟨x, hx, hall⟩ := leave_any hsep (hS u hu) huZ harr
    rcases Finset.mem_union.mp hu with huD | hupa
    · exact ⟨u, huD, ⟨x, hx, fun t hst => hall t ⟨true, hst⟩⟩, harr⟩
    · obtain ⟨d0, hd0, e⟩ := mem_paSet.mp hupa
      have hb : B.ballFrom Z x (d0, true) :=
        hall (d0, true) ⟨false, Or.inl ⟨hdir _ _ e, rfl, rfl⟩⟩
      exact ⟨d0, hd0, leave_arrow hsep (hS d0 (Finset.mem_union_left _ hd0)) hx hb,
        Or.inr ⟨x, hx, true, hb⟩⟩
  have hD0 : C.dis d0 = D := dis_eq_of_mem hd0
  have hP : ∀ m, Relation.ReflTransGen C.bi d0 m →
      (∃ x ∈ X, ∀ t : O × Bool, B.Step m t.1 true t.2 → B.ballFrom Z x t) ∧
        B.ballArr Z X m := by
    intro m hm
    induction hm with
    | refl => exact hbase
    | @tail m m' hm hmm' ih =>
      obtain ⟨⟨x, hx, hleave⟩, -⟩ := ih
      have hb : B.ballFrom Z x (m', true) :=
        hleave (m', true) (Or.inr (Or.inr ⟨hbi _ _ hmm', rfl, rfl⟩))
      have hm'D : m' ∈ D := hD0 ▸ mem_dis.mpr (hm.tail hmm')
      exact ⟨leave_arrow hsep (hS m' (Finset.mem_union_left _ hm'D)) hx hb,
        Or.inr ⟨x, hx, true, hb⟩⟩
  have hPD : ∀ m ∈ D, _ := fun m hm => hP m (mem_dis.mp (hD0.symm ▸ hm))
  rcases Finset.mem_union.mp hv with hvD | hvpa
  · exact (hPD v hvD).2
  · obtain ⟨d1, hd1, e⟩ := mem_paSet.mp hvpa
    obtain ⟨⟨x, hx, hleave⟩, -⟩ := hPD d1 hd1
    exact Or.inr ⟨x, hx, false, hleave (v, false) (Or.inr (Or.inl ⟨hdir _ _ e, rfl, rfl⟩))⟩

/-- **The separator (C3)**: the closure of `X` misses `Y`. -/
theorem famClosure_disjoint (hdir : ∀ a b, C.dir a b → B.dir a b)
    (hbi : ∀ a b, C.bi a b → B.bi a b) (hsep : B.MSepSet Z X Y) (hXZ : Disjoint X Z)
    {N : Finset O}
    (hS : ∀ d ∈ N, ∀ v ∈ C.dis d ∪ C.paSet (C.dis d), ∃ w ∈ X ∪ Y ∪ Z, B.Reaches v w) :
    Disjoint (C.famClosure N Z X) Y := by
  rw [Finset.disjoint_left]
  intro v hv hvY
  obtain ⟨-, x, hx, hr⟩ := mem_famClosure.mp hv
  have key : ∀ m, Relation.ReflTransGen (fun a b => C.MAdj N a b ∧ b ∉ Z) x m →
      m ∉ Z ∧ B.ballArr Z X m := by
    intro m hm
    induction hm with
    | refl => exact ⟨Finset.disjoint_left.mp hXZ hx, Or.inl hx⟩
    | @tail m m' _ hmm' ih =>
      obtain ⟨⟨d, hd, hmH, hm'H⟩, hm'Z⟩ := hmm'
      exact ⟨hm'Z, ballArr_hyper hdir hbi hsep (hS d hd) hmH hm'H ih.1 ih.2⟩
  rcases (key v hr).2 with hvX | ⟨x', hx', h, hb⟩
  · exact ((msep_iff_ball B Z v v).mp (hsep v hvX v hvY)).1 rfl
  · exact no_ball hsep hx' hvY hb


theorem famClosure_closed {C : ADMG O} {N Z X : Finset O} {u v d : O}
    (hu : u ∈ C.famClosure N Z X) (hd : d ∈ N) (huH : u ∈ C.dis d ∪ C.paSet (C.dis d))
    (hvH : v ∈ C.dis d ∪ C.paSet (C.dis d)) (hvZ : v ∉ Z) : v ∈ C.famClosure N Z X := by
  obtain ⟨-, x, hx, hr⟩ := mem_famClosure.mp hu
  exact mem_famClosure.mpr ⟨hvZ, x, hx, hr.tail ⟨⟨d, hd, huH, hvH⟩, hvZ⟩⟩


theorem subset_famClosure {C : ADMG O} {N Z X : Finset O} (hXZ : Disjoint X Z) :
    X ⊆ C.famClosure N Z X := fun x hx =>
  mem_famClosure.mpr ⟨Finset.disjoint_left.mp hXZ hx, x, hx, .refl⟩

end graph

/-! ## A product along a separator gives an independence -/

/-- Summing out keeps the dependence on what is not summed out. -/
theorem dependsOn_sumOut {q : Kern α} {S : Finset O} (hq : DependsOn q S) (T : Finset O) :
    DependsOn (sumOut T q) (S \ T) := by
  intro x x' h
  unfold sumOut
  refine tsum_congr fun y => hq _ _ fun v hv => ?_
  by_cases hvT : v ∈ T
  · rw [setOn_apply_mem _ _ ⟨v, Finset.mem_univ v⟩ hvT,
      setOn_apply_mem _ _ ⟨v, Finset.mem_univ v⟩ hvT]
  · rw [setOn_apply_notMem _ _ ⟨v, Finset.mem_univ v⟩ hvT,
      setOn_apply_notMem _ _ ⟨v, Finset.mem_univ v⟩ hvT]
    exact h v (Finset.mem_sdiff.mpr ⟨hv, hvT⟩)

/-- A product summed over a set one factor does not read. -/
theorem sumOut_const_mul {T : Finset O} (c f : Kern α)
    (hc : ∀ (z : Assignment (α := α) (Finset.univ : Finset O)) (y : Assignment (α := α) T),
      c (setOn z y) = c z) (x : Assignment (α := α) (Finset.univ : Finset O)) :
    sumOut T (fun z => c z * f z) x = c x * sumOut T f x := by
  rw [show (fun z => c z * f z) = fun z => f z * c z from funext fun z => mul_comm _ _,
    sumOut_mul_const f c hc, mul_comm]

/-- **A product along a separator gives an independence**: if the margin of `q` on `S` is
`F · G`, with `F` a function of `L ∪ Z` and `G` not reading `L`, and `X ⊆ L`, where `L`
misses `Y`, `Z` and `W`, then `q(x_X | x_Y, x_Z)` is a function of `x_X, x_Z`. -/
theorem funOf_of_split {W : Finset O} {q : Kern α} (hq : PosKern W q)
    {S L X Y Z : Finset O} {F G : Kern α} (hWS : W ⊆ S)
    (hSq : sumOut Sᶜ q = fun x => F x * G x) (hF : DependsOn F (L ∪ Z)) (hG : DependsOn G Lᶜ)
    (hXL : X ⊆ L) (hLS : L ⊆ S) (hLW : Disjoint L W) (hLY : Disjoint L Y)
    (hLZ : Disjoint L Z) (hYS : Y ⊆ S) (hZS : Z ⊆ S) : FunOf W q X Y Z := by
  set A1 := L \ X
  set B1 := ((S \ W) \ L) \ (Y ∪ Z)
  set F' := sumOut A1 F
  set G' := sumOut B1 G
  have hF' : DependsOn F' ((L ∪ Z) \ A1) := dependsOn_sumOut hF A1
  have hG' : DependsOn G' (Lᶜ \ B1) := dependsOn_sumOut hG B1
  have hd1 : Disjoint A1 Sᶜ := Finset.disjoint_left.mpr fun v hv hvS =>
    Finset.mem_compl.mp hvS (hLS (Finset.mem_sdiff.mp hv).1)
  have hd2 : Disjoint B1 (A1 ∪ Sᶜ) := by
    rw [Finset.disjoint_left]
    intro v hv hv'
    simp only [B1, A1, Finset.mem_sdiff, Finset.mem_union, Finset.mem_compl] at hv hv'
    rcases hv' with h | h
    · exact hv.1.2 h.1
    · exact h hv.1.1.1
  have hinner : sumOut (B1 ∪ (A1 ∪ Sᶜ)) q = fun x => F' x * G' x := by
    funext x
    rw [sumOut_union hd2, sumOut_union hd1, hSq]
    have h1 : sumOut A1 (fun z => F z * G z) = fun z => F' z * G z := by
      funext z
      exact sumOut_mul_const F G (hG.setOn (Finset.disjoint_left.mpr fun v hv hvL =>
        Finset.mem_compl.mp hvL (Finset.mem_sdiff.mp hv).1)) z
    rw [h1]
    exact sumOut_const_mul F' G (hF'.setOn (Finset.disjoint_left.mpr fun v hv hv' => by
      simp only [B1, A1, Finset.mem_sdiff, Finset.mem_union] at hv hv'
      rcases hv'.1 with h | h
      · exact hv.1.2 h
      · exact hv.2 (Or.inr h))) x
  have hset1 : Wᶜ \ (X ∪ Y ∪ Z) = B1 ∪ (A1 ∪ Sᶜ) := by
    ext v
    simp only [B1, A1, Finset.mem_sdiff, Finset.mem_union, Finset.mem_compl]
    constructor
    · rintro ⟨hvW, hv⟩
      by_cases hvS : v ∈ S
      · by_cases hvL : v ∈ L
        · exact Or.inr (Or.inl ⟨hvL, fun h => hv (Or.inl (Or.inl h))⟩)
        · exact Or.inl ⟨⟨⟨hvS, hvW⟩, hvL⟩, fun h => hv (h.elim (fun h => Or.inl (Or.inr h))
            Or.inr)⟩
      · exact Or.inr (Or.inr hvS)
    · rintro (⟨⟨⟨hvS, hvW⟩, hvL⟩, hv⟩ | ⟨hvL, hvX⟩ | hvS)
      · exact ⟨hvW, fun h => h.elim (fun h => h.elim (fun h => hvL (hXL h))
          fun h => hv (Or.inl h)) fun h => hv (Or.inr h)⟩
      · refine ⟨Finset.disjoint_left.mp hLW hvL, fun h => ?_⟩
        rcases h with (h | h) | h
        · exact hvX h
        · exact Finset.disjoint_left.mp hLY hvL h
        · exact Finset.disjoint_left.mp hLZ hvL h
      · refine ⟨fun h => hvS (hWS h), fun h => hvS ?_⟩
        rcases h with (h | h) | h
        · exact hLS (hXL h)
        · exact hYS h
        · exact hZS h
  have hset2 : Wᶜ \ (Y ∪ Z) = X ∪ (B1 ∪ (A1 ∪ Sᶜ)) := by
    rw [← hset1]
    ext v
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_compl]
    constructor
    · rintro ⟨hvW, hv⟩
      by_cases hvX : v ∈ X
      · exact Or.inl hvX
      · exact Or.inr ⟨hvW, fun h => h.elim (fun h => h.elim hvX fun h => hv (Or.inl h))
          fun h => hv (Or.inr h)⟩
    · rintro (hvX | ⟨hvW, hv⟩)
      · exact ⟨fun h => Finset.disjoint_left.mp hLW (hXL hvX) h, fun h => h.elim
          (fun h => Finset.disjoint_left.mp hLY (hXL hvX) h)
          fun h => Finset.disjoint_left.mp hLZ (hXL hvX) h⟩
      · exact ⟨hvW, fun h => hv (h.elim (fun h => Or.inl (Or.inr h)) Or.inr)⟩
  have hdX : Disjoint X (B1 ∪ (A1 ∪ Sᶜ)) := by
    rw [Finset.disjoint_left]
    intro v hvX hv
    simp only [B1, A1, Finset.mem_sdiff, Finset.mem_union, Finset.mem_compl] at hv
    rcases hv with h | h | h
    · exact h.1.2 (hXL hvX)
    · exact h.2 hvX
    · exact h (hLS (hXL hvX))
  have hM1 : ∀ x, margK W (X ∪ Y ∪ Z) q x = F' x * G' x := fun x => by
    rw [margK_eq, hset1, hinner]
  have hM2 : ∀ x, margK W (Y ∪ Z) q x = sumOut X F' x * G' x := fun x => by
    rw [margK_eq, hset2, sumOut_union hdX, hinner]
    exact sumOut_mul_const F' G' (hG'.setOn (Finset.disjoint_left.mpr fun v hvX hv =>
      Finset.mem_compl.mp (Finset.mem_sdiff.mp hv).1 (hXL hvX))) x
  have hratio : ∀ x, margK W (X ∪ Y ∪ Z) q x / margK W (Y ∪ Z) q x = F' x / sumOut X F' x := by
    intro x
    have h0 := margK_ne_zero hq (Y ∪ Z) x
    have ht := margK_ne_top hq (Y ∪ Z) x
    rw [hM2 x] at h0 ht
    have hG0 : G' x ≠ 0 := fun h => h0 (by rw [h, mul_zero])
    have hS0 : sumOut X F' x ≠ 0 := fun h => h0 (by rw [h, zero_mul])
    have hGt : G' x ≠ ⊤ := fun h => ht (by rw [h, ENNReal.mul_top hS0])
    rw [hM1 x, hM2 x, ENNReal.mul_div_mul_right _ _ hG0 hGt]
  intro x x' hxx'
  rw [hratio x, hratio x']
  have hFx : F' x = F' x' := hF' x x' fun v hv => by
    simp only [A1, Finset.mem_sdiff, Finset.mem_union, not_and, not_not] at hv
    refine hxx' v (Finset.mem_union.mpr ?_)
    rcases hv.1 with h | h
    · exact Or.inl (hv.2 h)
    · exact Or.inr h
  have hSx : sumOut X F' x = sumOut X F' x' := dependsOn_sumOut hF' X x x' fun v hv => by
    simp only [A1, Finset.mem_sdiff, Finset.mem_union, not_and, not_not] at hv
    refine hxx' v (Finset.mem_union.mpr ?_)
    rcases hv.1.1 with h | h
    · exact Or.inl (hv.1.2 h)
    · exact Or.inr h
  rw [hFx, hSx]

/-! ## Fixing a childless vertex is summing it out -/

/-- **A factorization at the top**: a product over the districts, each factor reading only
its district and its parents. -/
def TopFactor (A : ADMG O) (W : Finset O) (q : Kern α) : Prop :=
  ∃ f : Finset O → Kern α,
    (∀ D ∈ A.districtsIn Wᶜ, DependsOn (f D) (D ∪ (A.fixG W).paSet D)) ∧
      ∀ x, q x = ∏ D ∈ A.districtsIn Wᶜ, f D x

/-- **The nested factorization after `W`**: every kernel reached by a valid sequence
factorizes at the top. -/
def FactorFrom (A : ADMG O) (W : Finset O) (q : Kern α) : Prop :=
  ∀ l, A.ValidSeq W l → A.TopFactor (W ∪ l.toFinset) (A.fixSeqK W l q)

variable {A : ADMG O} {W : Finset O} {q : Kern α}

theorem factorFrom_of_nestedFactorizes {p : Kern α} (h : A.NestedFactorizes p) :
    A.FactorFrom ∅ p := fun l hl => by
  rw [Finset.empty_union]
  exact h l hl

theorem FactorFrom.top (h : A.FactorFrom W q) : A.TopFactor W q := by
  have := h [] trivial
  rwa [List.toFinset_nil, Finset.union_empty, fixSeqK_nil] at this

theorem FactorFrom.fixK (h : A.FactorFrom W q) {c : O} (hc : A.Fixable W c) :
    A.FactorFrom (insert c W) (A.fixK W c q) := by
  intro l hl
  have := h (c :: l) ⟨hc, hl⟩
  have e : W ∪ (c :: l).toFinset = insert c W ∪ l.toFinset := by
    ext v
    simp only [Finset.mem_union, Finset.mem_insert, List.toFinset_cons]
    tauto
  rwa [e, fixSeqK_cons] at this

theorem FactorFrom.fixSeqK (h : A.FactorFrom W q) {l : List O} (hl : A.ValidSeq W l) :
    A.FactorFrom (W ∪ l.toFinset) (A.fixSeqK W l q) := by
  intro l' hl'
  have := h (l ++ l') (validSeq_append.mpr ⟨hl, hl'⟩)
  rwa [fixSeqK_append, List.toFinset_append, ← Finset.union_assoc] at this

/-- A random vertex with no child is fixable. -/
theorem fixable_of_childless {r : O} (hrW : r ∉ W) (hch : ∀ c, ¬ (A.fixG W).dir r c) :
    A.Fixable W r := by
  refine fixable_iff.mpr ⟨hrW, fun t ht _ => ?_⟩
  rcases Relation.ReflTransGen.cases_head (mem_desc.mp ht) with h | ⟨c, e, -⟩
  · exact h.symm
  · exact absurd e (hch c)

/-- **Fixing a childless vertex of a kernel that factorizes at the top is summing it
out.** -/
theorem fixK_childless (hq : PosKern W q) (hT : A.TopFactor W q) {r : O} (hrW : r ∉ W)
    (hch : ∀ c, ¬ (A.fixG W).dir r c) : A.fixK W r q = sumOut {r} q := by
  obtain ⟨f, hdep, hprod⟩ := hT
  have hfix := fixable_of_childless hrW hch
  set Dr := (A.fixG W).dis r
  have hDr : Dr ∈ A.districtsIn Wᶜ := by
    unfold districtsIn
    rw [compl_compl]
    exact Finset.mem_image_of_mem _ (Finset.mem_compl.mpr hrW)
  set g := f Dr
  set h : Kern α := fun x => ∏ D ∈ (A.districtsIn Wᶜ).erase Dr, f D x
  have hgh : q = fun x => g x * h x := funext fun x => by
    rw [hprod x, ← Finset.mul_prod_erase _ _ hDr]
  set M := A.mb W r
  have hrM : r ∉ M := A.notMem_mb_of_fixable hfix
  have hgdep : DependsOn g (insert r M) := (hdep Dr hDr).mono fun v hv => by
    rcases Finset.mem_union.mp hv with hv | hv
    · by_cases hvr : v = r
      · rw [hvr]; exact Finset.mem_insert_self r M
      · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hvr, hv⟩))
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hv)
  have hhdep : DependsOn h ({r}ᶜ) := by
    refine dependsOn_prod _ fun D hD => (hdep D (Finset.mem_of_mem_erase hD)).mono ?_
    obtain ⟨hDne, hD'⟩ := Finset.mem_erase.mp hD
    unfold districtsIn at hD'
    rw [compl_compl] at hD'
    obtain ⟨d, -, rfl⟩ := Finset.mem_image.mp hD'
    intro v hv
    rw [Finset.mem_compl, Finset.mem_singleton]
    rintro rfl
    rcases Finset.mem_union.mp hv with hv | hv
    · exact hDne (dis_eq_of_mem hv).symm
    · obtain ⟨b, -, e⟩ := mem_paSet.mp hv
      exact hch b e
  set E := Wᶜ \ insert r M
  set H := sumOut E h
  have hH : ∀ (z : Assignment (α := α) (Finset.univ : Finset O))
      (y : Assignment (α := α) ({r} : Finset O)), H (setOn z y) = H z :=
    (dependsOn_sumOut hhdep E).setOn (by simp)
  have hE : ∀ x, margK W (insert r M) q x = g x * H x := fun x => by
    rw [margK_eq, hgh]
    exact sumOut_const_mul g h (hgdep.setOn (Finset.sdiff_disjoint)) x
  have hsetM : Wᶜ \ M = {r} ∪ E := by
    ext v
    simp only [E, Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton, Finset.mem_insert,
      Finset.mem_compl]
    constructor
    · rintro ⟨hvW, hvM⟩
      by_cases hvr : v = r
      · exact Or.inl hvr
      · exact Or.inr ⟨hvW, fun h => h.elim hvr hvM⟩
    · rintro (rfl | ⟨hvW, hv⟩)
      · exact ⟨hrW, hrM⟩
      · exact ⟨hvW, fun h => hv (Or.inr h)⟩
  have hM : ∀ x, margK W M q x = sumOut {r} g x * H x := fun x => by
    rw [margK_eq, hsetM, sumOut_union (by simp [E]), show sumOut E q = fun z => g z * H z from
      funext fun z => by rw [← hE z, margK_eq]]
    exact sumOut_mul_const g H hH x
  have hsum : ∀ x, sumOut {r} q x = h x * sumOut {r} g x := fun x => by
    rw [hgh, sumOut_mul_const g h (hhdep.setOn (by simp)) x, mul_comm]
  funext x
  have h0 := margK_ne_zero hq (insert r M) x
  have ht := margK_ne_top hq (insert r M) x
  rw [hE x] at h0 ht
  show q x * margK W M q x / margK W (insert r M) q x = sumOut {r} q x
  rw [hE x, hM x, hsum x, congrFun hgh x,
    show g x * h x * (sumOut {r} g x * H x) = h x * sumOut {r} g x * (g x * H x) by ring]
  exact ENNReal.mul_div_cancel_right h0 ht

/-- **The margin on an ancestral set is the kernel of a valid sequence**: fix the vertices
outside it in decreasing rank. -/
theorem margin_seq (n : ℕ) : ∀ {W : Finset O} {q : Kern α}, PosKern W q → A.FactorFrom W q →
    ∀ {S : Finset O}, (A.fixG W).IsAncestral S → W ⊆ S → Sᶜ.card = n →
      ∃ l, A.ValidSeq W l ∧ l.toFinset = Sᶜ ∧ A.fixSeqK W l q = sumOut Sᶜ q := by
  induction n with
  | zero =>
    intro W q _ _ S _ _ hn
    have he : Sᶜ = ∅ := Finset.card_eq_zero.mp hn
    exact ⟨[], trivial, by rw [he]; rfl, by rw [he, sumOut_empty]; rfl⟩
  | succ n ih =>
    intro W q hq hF S hS hWS hn
    have hne : Sᶜ.Nonempty := by
      rw [← Finset.card_pos, hn]
      omega
    obtain ⟨r, hrS, hmax⟩ := Finset.exists_max_image Sᶜ A.rank hne
    have hrS' : r ∉ S := Finset.mem_compl.mp hrS
    have hrW : r ∉ W := fun h => hrS' (hWS h)
    have hch : ∀ c, ¬ (A.fixG W).dir r c := by
      intro c e
      by_cases hcS : c ∈ S
      · exact hrS' (hS r c e hcS)
      · have := hmax c (Finset.mem_compl.mpr hcS)
        exact absurd (A.rank_strict_mono r c e.1) (not_lt.mpr this)
    have hfix := fixable_of_childless hrW hch
    have hS' : (A.fixG (insert r W)).IsAncestral (insert r S) := by
      intro a b e hb
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact absurd (Finset.mem_insert_self _ W) e.2
      · exact Finset.mem_insert_of_mem
          (hS a b ⟨e.1, fun h => e.2 (Finset.mem_insert_of_mem h)⟩ hb)
    have hcard : (insert r S)ᶜ.card = n := by
      rw [Finset.compl_insert, Finset.card_erase_of_mem hrS, hn]
      rfl
    obtain ⟨l, hl, hlset, hval⟩ := ih (A.posKern_fixK hq hfix) (hF.fixK hfix) hS'
      (Finset.insert_subset_insert r hWS) hcard
    refine ⟨r :: l, ⟨hfix, hl⟩, ?_, ?_⟩
    · rw [List.toFinset_cons, hlset, Finset.compl_insert, Finset.insert_erase hrS]
    · rw [fixSeqK_cons, hval, fixK_childless hq hF.top hrW hch, ← sumOut_union (by simp),
        Finset.compl_insert, Finset.union_comm, ← Finset.insert_eq, Finset.insert_erase hrS]

/-! ## Factorizes implies Markov -/

/-- **One side of an m-separation in `G^{|W}` gives case (a) of the independence**, for a
positive kernel whose kernels factorize at the top. -/
theorem funOf_of_msep (hq : PosKern W q) (hF : A.FactorFrom W q) {X Y Z : Finset O}
    (hXZ : Disjoint X Z) (hsep : ((A.fixG W).augW W).MSepSet Z X Y)
    (hsepW : ((A.fixG W).augW W).MSepSet Z X (W \ Z)) :
    Disjoint X W ∧ FunOf W q X Y Z := by
  classical
  set B := (A.fixG W).augW W
  set Y' := Y ∪ (W \ Z)
  have hsep' : B.MSepSet Z X Y' := fun x hx y hy =>
    (Finset.mem_union.mp hy).elim (hsep x hx y) (hsepW x hx y)
  have hXW : Disjoint X W := by
    rw [Finset.disjoint_left]
    intro x hx hxW
    exact ((msep_iff_ball B Z x x).mp (hsepW x hx x
      (Finset.mem_sdiff.mpr ⟨hxW, Finset.disjoint_left.mp hXZ hx⟩))).1 rfl
  refine ⟨hXW, ?_⟩
  set S : Finset O := Finset.univ.filter fun v => ∃ w ∈ X ∪ Y' ∪ Z, B.Reaches v w
  have hmemS : ∀ v, v ∈ S ↔ ∃ w ∈ X ∪ Y' ∪ Z, B.Reaches v w := fun v => by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
  have hself : ∀ v ∈ X ∪ Y' ∪ Z, v ∈ S := fun v hv => (hmemS v).mpr ⟨v, hv, .refl⟩
  have hanc : (A.fixG W).IsAncestral S := by
    intro a b e hb
    obtain ⟨w, hw, hbw⟩ := (hmemS b).mp hb
    exact (hmemS a).mpr ⟨w, hw, Relation.ReflTransGen.head (show B.dir a b from e) hbw⟩
  have hWS : W ⊆ S := fun w hw => by
    by_cases hwZ : w ∈ Z
    · exact hself w (Finset.mem_union_right _ hwZ)
    · exact hself w (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hw, hwZ⟩))))
  have hXS : X ⊆ S := fun v hv =>
    hself v (Finset.mem_union_left _ (Finset.mem_union_left _ hv))
  have hYS : Y ⊆ S := fun v hv =>
    hself v (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ hv)))
  have hZS : Z ⊆ S := fun v hv => hself v (Finset.mem_union_right _ hv)
  obtain ⟨lS, hlS, hlSset, hlSval⟩ := margin_seq _ hq hF hanc hWS rfl
  have hTop := (hF.fixSeqK hlS).top
  rw [hlSset, hlSval] at hTop
  obtain ⟨f, hdep, hprod⟩ := hTop
  set C := A.fixG (W ∪ Sᶜ)
  set N := (W ∪ Sᶜ)ᶜ
  have hdisN : ∀ D ∈ A.districtsIn N, ∃ d ∈ N, D = C.dis d := fun D hD => by
    unfold districtsIn at hD
    rw [compl_compl] at hD
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hD
    exact ⟨d, hd, rfl⟩
  have hdir : ∀ a b, C.dir a b → B.dir a b := fun a b e =>
    ⟨e.1, fun h => e.2 (Finset.mem_union_left _ h)⟩
  have hbi : ∀ a b, C.bi a b → B.bi a b := fun a b e =>
    Or.inl ⟨e.1, fun h => e.2.1 (Finset.mem_union_left _ h),
      fun h => e.2.2 (Finset.mem_union_left _ h)⟩
  have hHS : ∀ d ∈ N, ∀ v ∈ C.dis d ∪ C.paSet (C.dis d), v ∈ S := by
    intro d hd v hv
    have hdW : d ∉ W ∪ Sᶜ := Finset.mem_compl.mp hd
    have hout : ∀ b ∈ C.dis d, b ∈ S ∧ b ∉ W := fun b hb => by
      have := notMem_of_mem_dis_fixG hdW hb
      simp only [Finset.mem_union, Finset.mem_compl, not_or, not_not] at this
      exact ⟨this.2, this.1⟩
    rcases Finset.mem_union.mp hv with hv | hv
    · exact (hout v hv).1
    · obtain ⟨b, hb, e⟩ := mem_paSet.mp hv
      exact hanc v b ⟨e.1, (hout b hb).2⟩ (hout b hb).1
  set L := C.famClosure N Z X
  have hLY' : Disjoint L Y' := famClosure_disjoint hdir hbi hsep' hXZ fun d hd v hv =>
    (hmemS v).mp (hHS d hd v hv)
  have hXL : X ⊆ L := subset_famClosure hXZ
  have hLZ : Disjoint L Z := Finset.disjoint_left.mpr fun v hv => (mem_famClosure.mp hv).1
  have hLY : Disjoint L Y := Finset.disjoint_of_subset_right Finset.subset_union_left hLY'
  have hLW : Disjoint L W := by
    rw [Finset.disjoint_left]
    intro v hv hvW
    exact Finset.disjoint_left.mp hLY' hv (Finset.mem_union_right _
      (Finset.mem_sdiff.mpr ⟨hvW, (mem_famClosure.mp hv).1⟩))
  have hLS : L ⊆ S := by
    intro v hv
    obtain ⟨-, x, hx, hr⟩ := mem_famClosure.mp hv
    clear hv
    induction hr with
    | refl => exact hXS hx
    | @tail m m' _ hmm' _ =>
      obtain ⟨⟨d, hd, -, hm'H⟩, -⟩ := hmm'
      exact hHS d hd m' hm'H
  set Ds := A.districtsIn N
  set p : Finset O → Prop := fun D => ∃ v ∈ D ∪ C.paSet D, v ∈ L
  set F : Kern α := fun x => ∏ D ∈ Ds.filter p, f D x
  set G : Kern α := fun x => ∏ D ∈ Ds.filter (fun D => ¬ p D), f D x
  have hFdep : DependsOn F (L ∪ Z) := by
    refine dependsOn_prod _ fun D hD => (hdep D (Finset.mem_of_mem_filter D hD)).mono ?_
    obtain ⟨hDs, u, huH, huL⟩ := Finset.mem_filter.mp hD
    obtain ⟨d, hd, rfl⟩ := hdisN D hDs
    intro v hvH
    by_cases hvZ : v ∈ Z
    · exact Finset.mem_union_right _ hvZ
    · exact Finset.mem_union_left _ (famClosure_closed huL hd huH hvH hvZ)
  have hGdep : DependsOn G Lᶜ := by
    refine dependsOn_prod _ fun D hD => (hdep D (Finset.mem_of_mem_filter D hD)).mono ?_
    have hnp := (Finset.mem_filter.mp hD).2
    intro v hvH
    exact Finset.mem_compl.mpr fun hvL => hnp ⟨v, hvH, hvL⟩
  have hSq : sumOut Sᶜ q = fun x => F x * G x := funext fun x => by
    rw [hprod x]
    exact (Finset.prod_filter_mul_prod_filter_not Ds p (fun D => f D x)).symm
  exact funOf_of_split hq hWS hSq hFdep hGdep hXL hLS hLW hLY hLZ hYS hZS

/-- **A positive law that nested-factorizes is nested Markov** (the second direction of
the source's `prop:nested_global_factorization`). -/
theorem nestedMarkov_of_nestedFactorizes
    (P : PMF (Assignment (α := α) (Finset.univ : Finset O))) (hpos : ∀ x, P x ≠ 0)
    (h : A.NestedFactorizes ⇑P) : A.NestedMarkov ⇑P := by
  intro l hl X Y Z hXY hXZ hYZ hsep
  have hq : PosKern l.toFinset (A.fixSeqK ∅ l ⇑P) := by
    have := A.posKern_fixSeqK l (posKern_pmf P hpos) hl
    rwa [Finset.empty_union] at this
  have hF : A.FactorFrom l.toFinset (A.fixSeqK ∅ l ⇑P) := by
    have := (factorFrom_of_nestedFactorizes h).fixSeqK hl
    rwa [Finset.empty_union] at this
  rcases augW_split hXZ hYZ hXY hsep with hX | hY
  · exact Or.inl (funOf_of_msep hq hF hXZ hsep hX)
  · have hsep' : ((A.fixG l.toFinset).augW l.toFinset).MSepSet Z Y X := fun y hy x hx =>
      msep_symm (Finset.disjoint_left.mp hXZ hx) (Finset.disjoint_left.mp hYZ hy)
        (hsep x hx y hy)
    exact Or.inr (funOf_of_msep hq hF hYZ hsep' hY)

/-- **`prop:nested_global_factorization`**: a positive law is globally nested Markov if and
only if it nested-factorizes. -/
theorem nestedMarkov_iff_nestedFactorizes
    (P : PMF (Assignment (α := α) (Finset.univ : Finset O))) (hpos : ∀ x, P x ≠ 0) :
    A.NestedMarkov ⇑P ↔ A.NestedFactorizes ⇑P :=
  ⟨A.nestedFactorizes_of_nestedMarkov P hpos, nestedMarkov_of_nestedFactorizes P hpos⟩

/-- **The literal definition with kernel factors is the same**, for positive laws. -/
theorem nestedFactorizes_iff_K (P : PMF (Assignment (α := α) (Finset.univ : Finset O)))
    (hpos : ∀ x, P x ≠ 0) : A.NestedFactorizes ⇑P ↔ A.NestedFactorizesK ⇑P :=
  ⟨fun h => A.nestedFactorizesK_of_nestedMarkov P hpos (nestedMarkov_of_nestedFactorizes P hpos h),
    fun h => h.nestedFactorizes⟩

end PearlDoCalculus.ADMG
