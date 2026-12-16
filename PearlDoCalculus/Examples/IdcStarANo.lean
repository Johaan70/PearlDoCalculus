/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.Examples.MergeRewrite
public import PearlDoCalculus.Examples.DeltaSplit

/-!
# The amended IDC\* says NO on B10's two test-run suspects and on B15's query

`docs/design-phase4b.md`, check C7. `Examples/MergeRewrite` and `Examples/DeltaSplit` prove
these queries identifiable; this file proves that `idcStarA` says NO on each and that each is
residual, as `Examples/RCounter` does for B11's query:

* **suspect 1** of B10's test run, on `V0 → V1 → V2 → V3` with `V0 ↔ V3` (`chain03`):
  `P(V0 = 1, V3 = 1 | V2_{v0=1} = 0, V2_{v1=0} = 1)` (`idcStarA_s1`, `residual_s1`);
* **suspect 2**, on `V0 → V1`, `V0, V1 → V2`, `V2 → V3` (`med3`):
  `P(V1_{v0=0} = 1, V3_{v0=0} = 1 | V2_{v0=0,v1=1} = 1, V2_{v1=0} = 0)` (`idcStarA_s2`,
  `residual_s2`);
* **B15's query**, on `g15`, for `(a, b) = (0, 1)` and `(1, 0)`:
  `P(V0 = a | V1_{v0=a} = 0, V2_{v0=a} = 0, V3_{v0=b,v1=0} = 0)` (`idcStarA_01`,
  `idcStarA_10`, `residual_01`, `residual_10`).

All four take the same path (`idcStarA_false_of_stuck`): S2 keeps γ, lines 1 and 3 do not
apply, line 4 moves no event of δ, and the check fails on δ and on `γ ∧ δ`. Line 4's test
fails on an event when an open walk joins a copy of γ to the event's copy in the twin graph
without the edges out of that copy, given the other copies of δ (`RCounter.test4_false`).
The walks, found by a search over the twin graph:

* suspect 1, both events: `V3 ← V2 ← R2 → V2_{v0=1}` and `V3 ← V2 ← R2 → V2_{v1=0}`;
* suspect 2, both events: `V3_{v0=0} ← V2_{v0=0} ← R2 → V2_{…}`;
* B15, `V2_{v0=a}`: `V0 ← L4 → V2_{v0=a}`; `V3_{v0=b,v1=0}`: `V0 ← L4 → V2_{v1=0} →
  V3_{v0=b,v1=0}`; `V1_{v0=a}`: the same walk on, through the collider `V3_{v0=b,v1=0}`, which
  δ observes, `← L5 → V1_{v0=a}`.

`R2` is the response node of `V2`, `L4` and `L5` the latents. The facts about copies and the
checks of lines 1, 3 and 5 are computed (`decide +kernel`); the walks are given by hand, since
`decide` does not evaluate `dsepSetB` on the twin graph (`Examples/RCounter`).

**Main results.** `idcStarA_false_of_stuck`, `residual_of_stuck`, `idcStarA_s1`, `residual_s1`,
`idcStarA_s2`, `residual_s2`, `idcStarA_01`, `idcStarA_10`, `residual_01`, `residual_10`.
-/

@[expose] public section

open PearlDoCalculus DAG DAG.CausalModel DoCalculus PearlDoCalculus.Ctf
open Examples.RCounter (setAt chain03 test4_false edge_resp edge_copy mem_tSet_subSet
  inr_notMem_tSet)

namespace Examples.IdcStarANo

/-! ## The path to a NO -/

section General

variable {V : Type} [DecidableEq V] [Fintype V] {G : DAG V} {U : Finset V} {γ δ : SQuery V}

/-- **Stuck at line 5**: if S2 keeps γ, no event of δ moves and the check fails on δ, the
amended IDC\* says NO. -/
theorem idcStarA_false_of_stuck (hS2 : dropImplied G U γ δ = γ) (hne : γ ≠ [])
    (h4 : ∀ e ∈ δ, test4 G U γ δ e = false) (hz1 : zeroQ G U δ = false)
    (hz2 : zeroQ G U (γ ++ δ) = false) (hck : ctfCheck G U δ = false) :
    idcStarA G U γ δ = false := by
  have hf : δ.find? (test4 G U γ δ) = none :=
    List.find?_eq_none.mpr fun e he => by simp [h4 e he]
  have hE : γ.isEmpty = false := by simpa using hne
  unfold idcStarA
  cases δ.length with
  | zero => simp [idcStarAN, hS2, hz1, hz2, hE, line5A, hck]
  | succ n => simp [idcStarAN, hS2, hf, hz1, hz2, hE, line5A, hck]

/-- **Residual**: under the same conditions line 5 receives the query itself, and if the
check fails on `γ ∧ δ` too, it is residual. -/
theorem residual_of_stuck (hS2 : dropImplied G U γ δ = γ) (h4 : ∀ e ∈ δ, test4 G U γ δ e = false)
    (hck : ctfCheck G U δ = false) (hck2 : ctfCheck G U (γ ++ δ) = false) :
    Residual G U (line5Pair G U γ δ).1 (line5Pair G U γ δ).2 := by
  have hf : δ.find? (test4 G U γ δ) = none :=
    List.find?_eq_none.mpr fun e he => by simp [h4 e he]
  have : line5Pair G U γ δ = (γ, δ) := by
    unfold line5Pair
    cases δ.length with
    | zero => simp [line5PairN, hS2]
    | succ n => simp [line5PairN, hS2, hf]
  rw [this]
  exact ⟨hck, hck2⟩

/-- S2 keeps a one-event γ that δ does not imply. -/
theorem dropImplied_one {e : SAtom V} (h : impliedB G U δ e = false) :
    dropImplied G U [e] δ = [e] := by
  simp [dropImplied, dropImpliedAux, h]

/-- S2 keeps a two-event γ when neither event is implied by the other and δ. -/
theorem dropImplied_two {e₁ e₂ : SAtom V} (h₁ : impliedB G U (e₂ :: δ) e₁ = false)
    (h₂ : impliedB G U (e₁ :: δ) e₂ = false) : dropImplied G U [e₁, e₂] δ = [e₁, e₂] := by
  simp [dropImplied, dropImpliedAux, h₁, h₂]

/-- The edge from a latent to a copy of one of its children. -/
theorem edge_lat {K : Finset (V × SInterv V)} {u v : V} {t : SInterv V} (h : (v, t) ∈ K)
    (hu : u ∈ U) (hp : u ∈ G.parents v) :
    (twinG G U K).edge (.inr u) (.inl ⟨(v, t), h⟩) := Or.inr ⟨hu, hp⟩

/-! ### Four open walks

In each, `x = (w, t)` is a copy of γ, not of δ, and `k` is the copy of the event `e` of δ.
`Z` is the set of the other copies of δ. -/

/-- **A fork at a response node**: `x ← (v, s) ← R_v → k`, with `k = (v, s')`. -/
theorem test4_fork {e : SAtom V} {w v : V} {t s s' : SInterv V}
    (he : copyOf G e = (v, s')) (hk : (v, s') ∈ vars G U (γ ++ δ))
    (hx : (w, t) ∈ vars G U (γ ++ δ)) (hc : (v, s) ∈ vars G U (γ ++ δ))
    (hxγ : (w, t) ∈ γ.copies G) (hxδ : (w, t) ∉ δ.copies G)
    (hp : v ∈ G.parents w) (hU : v ∉ U) (ht : t v = none) (hm : minimize G t v = s)
    (hne : s ≠ s') (hZ : (v, s) ∉ (δ.copies G).erase (v, s')) :
    test4 G U γ δ e = false := by
  refine test4_false he hk hx hxγ hxδ
    (.bwd (b := .inl ⟨_, hc⟩) ⟨edge_copy hc hx hp hU ht hm, ?_⟩
      (.bwd (b := .inr v) ⟨edge_resp hc, by simp⟩ (.fwd ⟨edge_resp hk, by simp⟩ (.nil _)))) ?_
  · simpa using hne
  · simp only [Walk.Blocked, Walk.blockedAux, not_or]
    exact ⟨by rw [mem_tSet_subSet]; exact hZ, inr_notMem_tSet, not_false⟩

/-- **A fork at a latent**: `x ← L_u → k`. -/
theorem test4_lat {e : SAtom V} {w v u : V} {t s' : SInterv V}
    (he : copyOf G e = (v, s')) (hk : (v, s') ∈ vars G U (γ ++ δ))
    (hx : (w, t) ∈ vars G U (γ ++ δ)) (hxγ : (w, t) ∈ γ.copies G) (hxδ : (w, t) ∉ δ.copies G)
    (hu : u ∈ U) (hpw : u ∈ G.parents w) (hpv : u ∈ G.parents v) :
    test4 G U γ δ e = false := by
  refine test4_false he hk hx hxγ hxδ
    (.bwd (b := .inr u) ⟨edge_lat hx hu hpw, by simp⟩ (.fwd ⟨edge_lat hk hu hpv, by simp⟩ (.nil _)))
    ?_
  simp only [Walk.Blocked, Walk.blockedAux, not_or]
  exact ⟨inr_notMem_tSet, not_false⟩

/-- **A fork at a latent, then a copy edge**: `x ← L_u → (v, s) → k`, with `k = (y, s')`. -/
theorem test4_lat_copy {e : SAtom V} {w v u y : V} {t s s' : SInterv V}
    (he : copyOf G e = (y, s')) (hk : (y, s') ∈ vars G U (γ ++ δ))
    (hx : (w, t) ∈ vars G U (γ ++ δ)) (hc : (v, s) ∈ vars G U (γ ++ δ))
    (hxγ : (w, t) ∈ γ.copies G) (hxδ : (w, t) ∉ δ.copies G)
    (hu : u ∈ U) (hpw : u ∈ G.parents w) (hpv : u ∈ G.parents v)
    (hp : v ∈ G.parents y) (hU : v ∉ U) (ht : s' v = none) (hm : minimize G s' v = s)
    (hne : (v, s) ≠ (y, s')) (hZ : (v, s) ∉ (δ.copies G).erase (y, s')) :
    test4 G U γ δ e = false := by
  refine test4_false he hk hx hxγ hxδ
    (.bwd (b := .inr u) ⟨edge_lat hx hu hpw, by simp⟩
      (.fwd (b := .inl ⟨_, hc⟩) ⟨edge_lat hc hu hpv, by simp⟩
        (.fwd ⟨edge_copy hc hk hp hU ht hm, ?_⟩ (.nil _)))) ?_
  · simpa using hne
  · simp only [Walk.Blocked, Walk.blockedAux, not_or]
    exact ⟨inr_notMem_tSet, by rw [mem_tSet_subSet]; exact hZ, not_false⟩

/-- **Through a collider that δ observes**: `x ← L_u → (v, s) → (y, r) ← L_u' → k`, with
`(y, r)` a copy of δ other than `k = (z, s')`. -/
theorem test4_collider {e : SAtom V} {w v u y u' z : V} {t s r s' : SInterv V}
    (he : copyOf G e = (z, s')) (hk : (z, s') ∈ vars G U (γ ++ δ))
    (hx : (w, t) ∈ vars G U (γ ++ δ)) (hc : (v, s) ∈ vars G U (γ ++ δ))
    (hmv : (y, r) ∈ vars G U (γ ++ δ))
    (hxγ : (w, t) ∈ γ.copies G) (hxδ : (w, t) ∉ δ.copies G)
    (hu : u ∈ U) (hpw : u ∈ G.parents w) (hpv : u ∈ G.parents v)
    (hp : v ∈ G.parents y) (hU : v ∉ U) (ht : r v = none) (hm : minimize G r v = s)
    (hu' : u' ∈ U) (hpy : u' ∈ G.parents y) (hpz : u' ∈ G.parents z)
    (hne : (v, s) ≠ (z, s')) (hZc : (v, s) ∉ (δ.copies G).erase (z, s'))
    (hZm : (y, r) ∈ (δ.copies G).erase (z, s')) :
    test4 G U γ δ e = false := by
  have hZ : (.inl ⟨_, hmv⟩ : TNode (vars G U (γ ++ δ))) ∈
      tSet (subSet (vars G U (γ ++ δ)) ((δ.copies G).erase (z, s'))) := by
    rw [mem_tSet_subSet]
    exact hZm
  refine test4_false he hk hx hxγ hxδ
    (.bwd (b := .inr u) ⟨edge_lat hx hu hpw, by simp⟩
      (.fwd (b := .inl ⟨_, hc⟩) ⟨edge_lat hc hu hpv, by simp⟩
        (.fwd (b := .inl ⟨_, hmv⟩) ⟨edge_copy hc hmv hp hU ht hm, ?_⟩
          (.bwd (b := .inr u') ⟨edge_lat hmv hu' hpy, by simp⟩
            (.fwd ⟨edge_lat hk hu' hpz, by simp⟩ (.nil _)))))) ?_
  · simpa using hne
  · simp only [Walk.Blocked, Walk.blockedAux, not_or, not_forall, not_not]
    exact ⟨inr_notMem_tSet, by rw [mem_tSet_subSet]; exact hZc, ⟨_, hZ, Relation.ReflTransGen.refl⟩,
      inr_notMem_tSet, not_false⟩

end General

/-! ## Suspect 1 of B10's test run -/

section S1

open Examples.MergeRewrite (emp γ1 δ1)

/-- The copies, the subscripts and the checks that the NO uses, each one computed. -/
structure Facts1 : Prop where
  k3 : ((3 : Fin 5), emp) ∈ vars chain03 {4} (γ1 ++ δ1)
  k2 : ((2 : Fin 5), emp) ∈ vars chain03 {4} (γ1 ++ δ1)
  ka : ((2 : Fin 5), setAt 0 1) ∈ vars chain03 {4} (γ1 ++ δ1)
  kb : ((2 : Fin 5), setAt 1 0) ∈ vars chain03 {4} (γ1 ++ δ1)
  ea : copyOf chain03 ⟨2, setAt 0 1, 0⟩ = (2, setAt 0 1)
  eb : copyOf chain03 ⟨2, setAt 1 0, 1⟩ = (2, setAt 1 0)
  g3 : ((3 : Fin 5), emp) ∈ γ1.copies chain03
  d3 : ((3 : Fin 5), emp) ∉ δ1.copies chain03
  za : ((2 : Fin 5), emp) ∉ (δ1.copies chain03).erase (2, setAt 0 1)
  zb : ((2 : Fin 5), emp) ∉ (δ1.copies chain03).erase (2, setAt 1 0)
  na : emp ≠ setAt 0 1
  nb : emp ≠ setAt 1 0
  m2 : minimize chain03 emp 2 = emp
  p23 : (2 : Fin 5) ∈ chain03.parents 3
  i1 : impliedB chain03 {4} (⟨3, emp, 1⟩ :: δ1) ⟨0, emp, 1⟩ = false
  i2 : impliedB chain03 {4} (⟨0, emp, 1⟩ :: δ1) ⟨3, emp, 1⟩ = false
  z1 : zeroQ chain03 {4} δ1 = false
  z2 : zeroQ chain03 {4} (γ1 ++ δ1) = false
  ck1 : ctfCheck chain03 {4} δ1 = false
  ck2 : ctfCheck chain03 {4} (γ1 ++ δ1) = false

theorem facts1 : Facts1 := by constructor <;> decide +kernel

/-- **The event on `V2_{v0=1}` stays**: `V3 ← V2 ← R2 → V2_{v0=1}` is open. -/
theorem test4_s1a : test4 chain03 {4} γ1 δ1 ⟨2, setAt 0 1, 0⟩ = false :=
  test4_fork (G := chain03) (U := {4}) (γ := γ1) (δ := δ1) (w := 3) (t := emp) (s := emp)
    facts1.ea facts1.ka facts1.k3 facts1.k2 facts1.g3 facts1.d3 facts1.p23 (by decide) rfl
    facts1.m2 facts1.na facts1.za

/-- **The event on `V2_{v1=0}` stays**: `V3 ← V2 ← R2 → V2_{v1=0}` is open. -/
theorem test4_s1b : test4 chain03 {4} γ1 δ1 ⟨2, setAt 1 0, 1⟩ = false :=
  test4_fork (G := chain03) (U := {4}) (γ := γ1) (δ := δ1) (w := 3) (t := emp) (s := emp)
    facts1.eb facts1.kb facts1.k3 facts1.k2 facts1.g3 facts1.d3 facts1.p23 (by decide) rfl
    facts1.m2 facts1.nb facts1.zb

/-- **No event of δ moves.** -/
theorem test4_s1 {e : SAtom (Fin 5)} (he : e ∈ δ1) : test4 chain03 {4} γ1 δ1 e = false := by
  simp only [δ1, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact test4_s1a
  · exact test4_s1b

/-- **On suspect 1, the amended IDC\* says NO.** -/
theorem idcStarA_s1 : idcStarA chain03 {4} γ1 δ1 = false :=
  idcStarA_false_of_stuck (dropImplied_two facts1.i1 facts1.i2) (by simp [γ1])
    (fun _ he => test4_s1 he) facts1.z1 facts1.z2 facts1.ck1

/-- **Suspect 1 is residual.** -/
theorem residual_s1 : Residual chain03 {4} (line5Pair chain03 {4} γ1 δ1).1
    (line5Pair chain03 {4} γ1 δ1).2 :=
  residual_of_stuck (dropImplied_two facts1.i1 facts1.i2) (fun _ he => test4_s1 he)
    facts1.ck1 facts1.ck2

end S1

/-! ## Suspect 2 of B10's test run -/

section S2

open Examples.MergeRewrite (med3 s01 γ2 δ2)

/-- The copies, the subscripts and the checks that the NO uses, each one computed. -/
structure Facts2 : Prop where
  k3 : ((3 : Fin 4), setAt 0 0) ∈ vars med3 ∅ (γ2 ++ δ2)
  k2 : ((2 : Fin 4), setAt 0 0) ∈ vars med3 ∅ (γ2 ++ δ2)
  ka : ((2 : Fin 4), s01) ∈ vars med3 ∅ (γ2 ++ δ2)
  kb : ((2 : Fin 4), setAt 1 0) ∈ vars med3 ∅ (γ2 ++ δ2)
  ea : copyOf med3 ⟨2, s01, 1⟩ = (2, s01)
  eb : copyOf med3 ⟨2, setAt 1 0, 0⟩ = (2, setAt 1 0)
  g3 : ((3 : Fin 4), setAt 0 0) ∈ γ2.copies med3
  d3 : ((3 : Fin 4), setAt 0 0) ∉ δ2.copies med3
  za : ((2 : Fin 4), setAt 0 0) ∉ (δ2.copies med3).erase (2, s01)
  zb : ((2 : Fin 4), setAt 0 0) ∉ (δ2.copies med3).erase (2, setAt 1 0)
  na : (setAt 0 0 : SInterv (Fin 4)) ≠ s01
  nb : (setAt 0 0 : SInterv (Fin 4)) ≠ setAt 1 0
  t2 : (setAt 0 0 : SInterv (Fin 4)) 2 = none
  m2 : minimize med3 (setAt 0 0) 2 = setAt 0 0
  p23 : (2 : Fin 4) ∈ med3.parents 3
  u2 : (2 : Fin 4) ∉ (∅ : Finset (Fin 4))
  i1 : impliedB med3 ∅ (⟨3, setAt 0 0, 1⟩ :: δ2) ⟨1, setAt 0 0, 1⟩ = false
  i2 : impliedB med3 ∅ (⟨1, setAt 0 0, 1⟩ :: δ2) ⟨3, setAt 0 0, 1⟩ = false
  z1 : zeroQ med3 ∅ δ2 = false
  z2 : zeroQ med3 ∅ (γ2 ++ δ2) = false
  ck1 : ctfCheck med3 ∅ δ2 = false
  ck2 : ctfCheck med3 ∅ (γ2 ++ δ2) = false

theorem facts2 : Facts2 := by constructor <;> decide +kernel

/-- **The event on `V2_{v0=0,v1=1}` stays**: `V3_{v0=0} ← V2_{v0=0} ← R2 → V2_{v0=0,v1=1}`
is open. -/
theorem test4_s2a : test4 med3 ∅ γ2 δ2 ⟨2, s01, 1⟩ = false :=
  test4_fork (G := med3) (U := ∅) (γ := γ2) (δ := δ2) (w := 3) (t := setAt 0 0) (s := setAt 0 0)
    facts2.ea facts2.ka facts2.k3 facts2.k2 facts2.g3 facts2.d3 facts2.p23 facts2.u2 facts2.t2
    facts2.m2 facts2.na facts2.za

/-- **The event on `V2_{v1=0}` stays**: `V3_{v0=0} ← V2_{v0=0} ← R2 → V2_{v1=0}` is open. -/
theorem test4_s2b : test4 med3 ∅ γ2 δ2 ⟨2, setAt 1 0, 0⟩ = false :=
  test4_fork (G := med3) (U := ∅) (γ := γ2) (δ := δ2) (w := 3) (t := setAt 0 0) (s := setAt 0 0)
    facts2.eb facts2.kb facts2.k3 facts2.k2 facts2.g3 facts2.d3 facts2.p23 facts2.u2 facts2.t2
    facts2.m2 facts2.nb facts2.zb

/-- **No event of δ moves.** -/
theorem test4_s2 {e : SAtom (Fin 4)} (he : e ∈ δ2) : test4 med3 ∅ γ2 δ2 e = false := by
  simp only [δ2, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact test4_s2a
  · exact test4_s2b

/-- **On suspect 2, the amended IDC\* says NO.** -/
theorem idcStarA_s2 : idcStarA med3 ∅ γ2 δ2 = false :=
  idcStarA_false_of_stuck (dropImplied_two facts2.i1 facts2.i2) (by simp [γ2])
    (fun _ he => test4_s2 he) facts2.z1 facts2.z2 facts2.ck1

/-- **Suspect 2 is residual.** -/
theorem residual_s2 : Residual med3 ∅ (line5Pair med3 ∅ γ2 δ2).1 (line5Pair med3 ∅ γ2 δ2).2 :=
  residual_of_stuck (dropImplied_two facts2.i1 facts2.i2) (fun _ he => test4_s2 he)
    facts2.ck1 facts2.ck2

end S2

/-! ## B15's query -/

section B15

open Examples.DeltaSplit (g15 U15 emp s3 gamma15 delta15)

/-- The copies, the subscripts and the checks that the NO uses, for the labels `a` of `V0`
in γ and δ and `b` of `V0` in V3's event. -/
structure Facts15 (a b : ℕ) : Prop where
  k0 : ((0 : Fin 6), emp) ∈ vars g15 U15 (gamma15 a ++ delta15 a b)
  k1 : ((1 : Fin 6), setAt 0 a) ∈ vars g15 U15 (gamma15 a ++ delta15 a b)
  k2 : ((2 : Fin 6), setAt 0 a) ∈ vars g15 U15 (gamma15 a ++ delta15 a b)
  k2' : ((2 : Fin 6), setAt 1 0) ∈ vars g15 U15 (gamma15 a ++ delta15 a b)
  k3 : ((3 : Fin 6), s3 b) ∈ vars g15 U15 (gamma15 a ++ delta15 a b)
  e1 : copyOf g15 ⟨1, setAt 0 a, 0⟩ = (1, setAt 0 a)
  e2 : copyOf g15 ⟨2, setAt 0 a, 0⟩ = (2, setAt 0 a)
  e3 : copyOf g15 ⟨3, s3 b, 0⟩ = (3, s3 b)
  g0 : ((0 : Fin 6), emp) ∈ (gamma15 a).copies g15
  d0 : ((0 : Fin 6), emp) ∉ (delta15 a b).copies g15
  t2 : s3 b 2 = none
  m2 : minimize g15 (s3 b) 2 = setAt 1 0
  p23 : (2 : Fin 6) ∈ g15.parents 3
  u2 : (2 : Fin 6) ∉ U15
  l4 : (4 : Fin 6) ∈ U15
  l5 : (5 : Fin 6) ∈ U15
  p40 : (4 : Fin 6) ∈ g15.parents 0
  p42 : (4 : Fin 6) ∈ g15.parents 2
  p51 : (5 : Fin 6) ∈ g15.parents 1
  p53 : (5 : Fin 6) ∈ g15.parents 3
  n3 : ((2 : Fin 6), (setAt 1 0 : SInterv (Fin 6))) ≠ (3, s3 b)
  n1 : ((2 : Fin 6), (setAt 1 0 : SInterv (Fin 6))) ≠ (1, setAt 0 a)
  z3 : ((2 : Fin 6), setAt 1 0) ∉ ((delta15 a b).copies g15).erase (3, s3 b)
  z1 : ((2 : Fin 6), setAt 1 0) ∉ ((delta15 a b).copies g15).erase (1, setAt 0 a)
  z31 : ((3 : Fin 6), s3 b) ∈ ((delta15 a b).copies g15).erase (1, setAt 0 a)
  imp : impliedB g15 U15 (delta15 a b) ⟨0, emp, a⟩ = false
  zq1 : zeroQ g15 U15 (delta15 a b) = false
  zq2 : zeroQ g15 U15 (gamma15 a ++ delta15 a b) = false
  ck1 : ctfCheck g15 U15 (delta15 a b) = false
  ck2 : ctfCheck g15 U15 (gamma15 a ++ delta15 a b) = false

theorem facts15_01 : Facts15 0 1 := by constructor <;> decide +kernel

theorem facts15_10 : Facts15 1 0 := by constructor <;> decide +kernel

variable {a b : ℕ}

/-- **The event on `V1_{v0=a}` stays**: `V0 ← L4 → V2_{v1=0} → V3_{v0=b,v1=0} ← L5 → V1_{v0=a}`
is open, through the collider `V3_{v0=b,v1=0}`, which δ observes. -/
theorem test4_15_v1 (F : Facts15 a b) :
    test4 g15 U15 (gamma15 a) (delta15 a b) ⟨1, setAt 0 a, 0⟩ = false :=
  test4_collider (G := g15) (U := U15) (γ := gamma15 a) (δ := delta15 a b) (w := 0) (t := emp)
    (u := 4) (v := 2) (s := setAt 1 0) (y := 3) (r := s3 b) (u' := 5)
    F.e1 F.k1 F.k0 F.k2' F.k3 F.g0 F.d0 F.l4 F.p40 F.p42 F.p23 F.u2 F.t2 F.m2 F.l5 F.p53 F.p51
    F.n1 F.z1 F.z31

/-- **The event on `V2_{v0=a}` stays**: `V0 ← L4 → V2_{v0=a}` is open. -/
theorem test4_15_v2 (F : Facts15 a b) :
    test4 g15 U15 (gamma15 a) (delta15 a b) ⟨2, setAt 0 a, 0⟩ = false :=
  test4_lat (G := g15) (U := U15) (γ := gamma15 a) (δ := delta15 a b) (w := 0) (t := emp)
    (u := 4) F.e2 F.k2 F.k0 F.g0 F.d0 F.l4 F.p40 F.p42

/-- **The event on `V3_{v0=b,v1=0}` stays**: `V0 ← L4 → V2_{v1=0} → V3_{v0=b,v1=0}` is open. -/
theorem test4_15_v3 (F : Facts15 a b) :
    test4 g15 U15 (gamma15 a) (delta15 a b) ⟨3, s3 b, 0⟩ = false :=
  test4_lat_copy (G := g15) (U := U15) (γ := gamma15 a) (δ := delta15 a b) (w := 0) (t := emp)
    (u := 4) (v := 2) (s := setAt 1 0) F.e3 F.k3 F.k0 F.k2' F.g0 F.d0 F.l4 F.p40 F.p42 F.p23 F.u2
    F.t2 F.m2 F.n3 F.z3

/-- **No event of δ moves.** -/
theorem test4_15 (F : Facts15 a b) {e : SAtom (Fin 6)} (he : e ∈ delta15 a b) :
    test4 g15 U15 (gamma15 a) (delta15 a b) e = false := by
  simp only [delta15, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · exact test4_15_v1 F
  · exact test4_15_v2 F
  · exact test4_15_v3 F

/-- **The amended IDC\* says NO on B15's query**, for labels with these facts. -/
theorem idcStarA_15 (F : Facts15 a b) : idcStarA g15 U15 (gamma15 a) (delta15 a b) = false :=
  idcStarA_false_of_stuck (dropImplied_one F.imp) (by simp [gamma15]) (fun _ he => test4_15 F he)
    F.zq1 F.zq2 F.ck1

/-- **B15's query is residual**, for labels with these facts. -/
theorem residual_15 (F : Facts15 a b) :
    Residual g15 U15 (line5Pair g15 U15 (gamma15 a) (delta15 a b)).1
      (line5Pair g15 U15 (gamma15 a) (delta15 a b)).2 :=
  residual_of_stuck (dropImplied_one F.imp) (fun _ he => test4_15 F he) F.ck1 F.ck2

/-- **For `(a, b) = (0, 1)`, the amended IDC\* says NO.** -/
theorem idcStarA_01 : idcStarA g15 U15 (gamma15 0) (delta15 0 1) = false :=
  idcStarA_15 facts15_01

/-- **For `(a, b) = (1, 0)`, the amended IDC\* says NO.** -/
theorem idcStarA_10 : idcStarA g15 U15 (gamma15 1) (delta15 1 0) = false :=
  idcStarA_15 facts15_10

/-- **For `(a, b) = (0, 1)`, the query is residual.** -/
theorem residual_01 : Residual g15 U15 (line5Pair g15 U15 (gamma15 0) (delta15 0 1)).1
    (line5Pair g15 U15 (gamma15 0) (delta15 0 1)).2 :=
  residual_15 facts15_01

/-- **For `(a, b) = (1, 0)`, the query is residual.** -/
theorem residual_10 : Residual g15 U15 (line5Pair g15 U15 (gamma15 1) (delta15 1 0)).1
    (line5Pair g15 U15 (gamma15 1) (delta15 1 0)).2 :=
  residual_15 facts15_10

end B15

end Examples.IdcStarANo
