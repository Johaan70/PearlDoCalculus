/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.ADMG.MSep

/-!
# m-separation by walks and by paths (phase V, unit V3b)

`ADMG.MSep` is defined over walks, which may repeat vertices. The literature (RERS suppl.
p. 2) defines m-separation over paths: every path between the two vertices is blocked.
This file proves the two definitions equivalent (`msepPath_iff_msep`), as
`DAG.dsepPath_iff_dsep` does for d-separation in a DAG.

**Proof.** Every path is a walk, so separation by walks gives separation by paths. For the
converse, a shortest open walk is a path. If an open walk visits `v` twice, cut out the
loop between the two visits (`exists_loop`); the shorter walk is still open
(`not_blocked_shortcut`). Only `v` changes: it is now entered as at its first visit and
left as after its second. A short case analysis shows that `v` still lets the walk pass
(`pass_shortcut`). The one hard case is a new collider at `v` where the loop left `v`
along a directed edge `v → w`. Then the loop, being open, either reaches `Z` from `w`, which
gives `v` a descendant in `Z`, or comes back to `v` by a directed path from `w` (`descend`),
which would be a directed cycle.

**Main results.** `ADMG.MWalk.append`, `ADMG.MWalk.length`, `ADMG.MWalk.support`,
`ADMG.MWalk.IsPath`, `ADMG.MSepPath`, `ADMG.blockedAux_append`, `ADMG.exists_open_path`,
`ADMG.msepPath_iff_msep`.
-/

@[expose] public section

universe u

namespace PearlDoCalculus.ADMG

variable {O : Type u} [DecidableEq O] [Fintype O] {A : ADMG O}

namespace MWalk

/-- Two walks, one after the other. -/
def append : {a b c : O} → MWalk A a b → MWalk A b c → MWalk A a c
  | _, _, _, .nil _, q => q
  | _, _, _, .fwd e r, q => .fwd e (append r q)
  | _, _, _, .bwd e r, q => .bwd e (append r q)
  | _, _, _, .bi e r, q => .bi e (append r q)

/-- The number of edges of a walk. -/
def length : {a b : O} → MWalk A a b → ℕ
  | _, _, .nil _ => 0
  | _, _, .fwd _ r => r.length + 1
  | _, _, .bwd _ r => r.length + 1
  | _, _, .bi _ r => r.length + 1

/-- The vertices of a walk, in order, from its start to its end. -/
def support : {a b : O} → MWalk A a b → List O
  | _, _, .nil v => [v]
  | a, _, .fwd _ r => a :: r.support
  | a, _, .bwd _ r => a :: r.support
  | a, _, .bi _ r => a :: r.support

/-- **A path**: a walk that visits no vertex twice. -/
def IsPath {a b : O} (p : MWalk A a b) : Prop := p.support.Nodup

/-- The mark by which the walk enters its last vertex, given the mark `i` by which its
first vertex was entered. -/
def endMark : Option Bool → {a b : O} → MWalk A a b → Option Bool
  | i, _, _, .nil _ => i
  | _, _, _, .fwd _ r => endMark (some true) r
  | _, _, _, .bwd _ r => endMark (some false) r
  | _, _, _, .bi _ r => endMark (some true) r

theorem length_append {a b c : O} (p : MWalk A a b) (q : MWalk A b c) :
    (p.append q).length = p.length + q.length := by
  induction p with
  | nil => simp only [append, length, Nat.zero_add]
  | fwd _ _ ih => simp only [append, length, ih]; omega
  | bwd _ _ ih => simp only [append, length, ih]; omega
  | bi _ _ ih => simp only [append, length, ih]; omega

theorem endMark_some (h : Bool) {a b : O} (r : MWalk A a b) : ∃ h', endMark (some h) r = some h' := by
  induction r generalizing h with
  | nil => exact ⟨h, rfl⟩
  | fwd _ _ ih => exact ih true
  | bwd _ _ ih => exact ih false
  | bi _ _ ih => exact ih true

/-- A walk splits at any vertex it visits. -/
theorem exists_split {a b v : O} (p : MWalk A a b) (hv : v ∈ p.support) :
    ∃ (p1 : MWalk A a v) (p2 : MWalk A v b), p1.append p2 = p := by
  induction p with
  | nil w =>
    have hvw : v = w := List.mem_singleton.mp hv
    subst hvw
    exact ⟨.nil _, .nil _, rfl⟩
  | @fwd a' b' c' e r ih =>
    rcases List.mem_cons.mp hv with rfl | hv
    · exact ⟨.nil _, .fwd e r, rfl⟩
    · obtain ⟨p1, p2, h⟩ := ih hv
      exact ⟨.fwd e p1, p2, by show MWalk.fwd e (p1.append p2) = _; rw [h]⟩
  | @bwd a' b' c' e r ih =>
    rcases List.mem_cons.mp hv with rfl | hv
    · exact ⟨.nil _, .bwd e r, rfl⟩
    · obtain ⟨p1, p2, h⟩ := ih hv
      exact ⟨.bwd e p1, p2, by show MWalk.bwd e (p1.append p2) = _; rw [h]⟩
  | @bi a' b' c' e r ih =>
    rcases List.mem_cons.mp hv with rfl | hv
    · exact ⟨.nil _, .bi e r, rfl⟩
    · obtain ⟨p1, p2, h⟩ := ih hv
      exact ⟨.bi e p1, p2, by show MWalk.bi e (p1.append p2) = _; rw [h]⟩

/-- **A walk that is not a path has a loop**: a nonempty walk from a vertex back to it. -/
theorem exists_loop {a b : O} (p : MWalk A a b) (hp : ¬ p.IsPath) :
    ∃ (v : O) (p1 : MWalk A a v) (q : MWalk A v v) (p3 : MWalk A v b),
      0 < q.length ∧ p1.append (q.append p3) = p := by
  induction p with
  | nil w => exact absurd (List.nodup_singleton w) hp
  | @fwd a' b' c' e r ih =>
    by_cases ha : a' ∈ r.support
    · obtain ⟨r1, r3, h⟩ := exists_split r ha
      exact ⟨a', .nil _, .fwd e r1, r3, Nat.succ_pos _,
        by show MWalk.fwd e (r1.append r3) = _; rw [h]⟩
    · obtain ⟨v, p1, q, p3, hq, h⟩ := ih fun hr => hp (List.nodup_cons.mpr ⟨ha, hr⟩)
      exact ⟨v, .fwd e p1, q, p3, hq, by show MWalk.fwd e (p1.append (q.append p3)) = _; rw [h]⟩
  | @bwd a' b' c' e r ih =>
    by_cases ha : a' ∈ r.support
    · obtain ⟨r1, r3, h⟩ := exists_split r ha
      exact ⟨a', .nil _, .bwd e r1, r3, Nat.succ_pos _,
        by show MWalk.bwd e (r1.append r3) = _; rw [h]⟩
    · obtain ⟨v, p1, q, p3, hq, h⟩ := ih fun hr => hp (List.nodup_cons.mpr ⟨ha, hr⟩)
      exact ⟨v, .bwd e p1, q, p3, hq, by show MWalk.bwd e (p1.append (q.append p3)) = _; rw [h]⟩
  | @bi a' b' c' e r ih =>
    by_cases ha : a' ∈ r.support
    · obtain ⟨r1, r3, h⟩ := exists_split r ha
      exact ⟨a', .nil _, .bi e r1, r3, Nat.succ_pos _,
        by show MWalk.bi e (r1.append r3) = _; rw [h]⟩
    · obtain ⟨v, p1, q, p3, hq, h⟩ := ih fun hr => hp (List.nodup_cons.mpr ⟨ha, hr⟩)
      exact ⟨v, .bi e p1, q, p3, hq, by show MWalk.bi e (p1.append (q.append p3)) = _; rw [h]⟩

end MWalk

open MWalk

/-- **m-separation by paths** (RERS suppl. p. 2): every path from `x` to `y` is blocked by
`Z`. -/
def MSepPath (A : ADMG O) (Z : Finset O) (x y : O) : Prop :=
  ∀ p : MWalk A x y, p.IsPath → A.blockedAux Z none p

variable (Z : Finset O)

/-- A walk followed by another is blocked when the first is, or the second is, entered by
the mark with which the first ends. -/
theorem blockedAux_append (i : Option Bool) {a b c : O} (p : MWalk A a b) (q : MWalk A b c) :
    A.blockedAux Z i (p.append q) ↔ A.blockedAux Z i p ∨ A.blockedAux Z (endMark i p) q := by
  induction p generalizing i with
  | nil => simp only [append, blockedAux, endMark, false_or]
  | fwd _ _ ih => simp only [append, blockedAux, endMark, ih, or_assoc]
  | bwd _ _ ih => simp only [append, blockedAux, endMark, ih, or_assoc]
  | bi _ _ ih => simp only [append, blockedAux, endMark, ih, or_assoc]

lemma rank_le_of_reaches {b c : O} (h : A.Reaches b c) : A.rank b ≤ A.rank c := by
  induction h with
  | refl => exact le_rfl
  | tail _ e ih => exact ih.trans (A.rank_strict_mono _ _ e).le

/-- **Descent.** A walk entered at `b` by an arrowhead and not blocked either reaches `Z`
from `b` along directed edges, or goes from `b` to its end along directed edges. -/
theorem descend {b c : O} (q : MWalk A b c) (hq : ¬ A.blockedAux Z (some true) q) :
    (∃ z ∈ Z, A.Reaches b z) ∨ A.Reaches b c := by
  induction q with
  | nil => exact Or.inr .refl
  | fwd e r ih =>
    rcases ih fun h => hq (Or.inr h) with ⟨z, hz, hr⟩ | hr
    · exact Or.inl ⟨z, hz, Relation.ReflTransGen.head e hr⟩
    · exact Or.inr (Relation.ReflTransGen.head e hr)
  | bwd e r _ =>
    exact Or.inl (not_not.mp fun h => hq (Or.inl h))
  | bi e r _ =>
    exact Or.inl (not_not.mp fun h => hq (Or.inl h))

/-- Entering `v` as at one visit and leaving it as after another keeps the walk open,
provided `v` has a descendant in `Z` whenever the first visit left `v` by a tail. -/
lemma pass_shortcut {h1 o2 h2 o : Bool} {v : O} (p1 : A.pass Z h1 o2 v) (p2 : A.pass Z h2 o v)
    (hd : o2 = false → ∃ z ∈ Z, A.Reaches v z) : A.pass Z h1 o v := by
  cases h1 <;> cases o2 <;> cases h2 <;> cases o <;> simp_all [pass]

/-- **A loop at `v` can be cut out.** If a nonempty loop at `v` is open when `v` is entered
by the mark `some h1`, and `v` lets the walk leave by `o` after the loop, then it lets the
walk leave by `o` directly. -/
lemma pass_of_loop {v : O} (h1 : Bool) (q : MWalk A v v) (hq : 0 < q.length)
    (hnb : ¬ A.blockedAux Z (some h1) q) (o : Bool)
    (h2o : ¬ A.blocksAt Z (endMark (some h1) q) o v) : A.pass Z h1 o v := by
  cases q with
  | nil => exact absurd hq (Nat.lt_irrefl 0)
  | fwd e r =>
    obtain ⟨h2, hh2⟩ := endMark_some true r
    have p1 : A.pass Z h1 false v := not_not.mp fun h => hnb (Or.inl h)
    have p2 : A.pass Z h2 o v := by
      have := h2o
      simp only [endMark, hh2] at this
      exact not_not.mp this
    refine pass_shortcut Z p1 p2 fun _ => ?_
    rcases descend Z r fun h => hnb (Or.inr h) with ⟨z, hz, hr⟩ | hr
    · exact ⟨z, hz, Relation.ReflTransGen.head e hr⟩
    · exact absurd (rank_le_of_reaches hr) (not_le.mpr (A.rank_strict_mono _ _ e))
  | bwd e r =>
    obtain ⟨h2, hh2⟩ := endMark_some false r
    have p1 : A.pass Z h1 true v := not_not.mp fun h => hnb (Or.inl h)
    have p2 : A.pass Z h2 o v := by
      have := h2o
      simp only [endMark, hh2] at this
      exact not_not.mp this
    exact pass_shortcut Z p1 p2 fun h => absurd h (by decide)
  | bi e r =>
    obtain ⟨h2, hh2⟩ := endMark_some true r
    have p1 : A.pass Z h1 true v := not_not.mp fun h => hnb (Or.inl h)
    have p2 : A.pass Z h2 o v := by
      have := h2o
      simp only [endMark, hh2] at this
      exact not_not.mp this
    exact pass_shortcut Z p1 p2 fun h => absurd h (by decide)

/-- **Cutting out a loop keeps a walk open.** -/
theorem not_blocked_shortcut {a v b : O} (p1 : MWalk A a v) (q : MWalk A v v)
    (p3 : MWalk A v b) (hq : 0 < q.length)
    (h : ¬ A.blockedAux Z none (p1.append (q.append p3))) :
    ¬ A.blockedAux Z none (p1.append p3) := by
  rw [blockedAux_append, blockedAux_append, not_or, not_or] at h
  obtain ⟨h1, hq', h3⟩ := h
  rw [blockedAux_append, not_or]
  refine ⟨h1, ?_⟩
  generalize endMark none p1 = m at hq' h3 ⊢
  cases p3 with
  | nil => exact fun h => h
  | fwd e r =>
    refine fun hb => h3 (hb.imp_left fun hm => ?_)
    · rcases m with _ | h1
      · exact hm.elim
      · exact absurd (pass_of_loop Z h1 q hq hq' false fun h => h3 (Or.inl h)) hm
  | bwd e r =>
    refine fun hb => h3 (hb.imp_left fun hm => ?_)
    · rcases m with _ | h1
      · exact hm.elim
      · exact absurd (pass_of_loop Z h1 q hq hq' true fun h => h3 (Or.inl h)) hm
  | bi e r =>
    refine fun hb => h3 (hb.imp_left fun hm => ?_)
    · rcases m with _ | h1
      · exact hm.elim
      · exact absurd (pass_of_loop Z h1 q hq hq' true fun h => h3 (Or.inl h)) hm

/-- **An open walk gives an open path** between the same vertices. -/
theorem exists_open_path {x y : O} (n : ℕ) :
    ∀ p : MWalk A x y, p.length = n → ¬ A.blockedAux Z none p →
      ∃ p' : MWalk A x y, p'.IsPath ∧ ¬ A.blockedAux Z none p' := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro p hn hp
    by_cases hpath : p.IsPath
    · exact ⟨p, hpath, hp⟩
    obtain ⟨v, p1, q, p3, hq, rfl⟩ := exists_loop p hpath
    refine ih _ ?_ (p1.append p3) rfl (not_blocked_shortcut Z p1 q p3 hq hp)
    rw [← hn, length_append, length_append, length_append]
    omega

/-- **m-separation by paths is m-separation by walks.** -/
theorem msepPath_iff_msep (x y : O) : A.MSepPath Z x y ↔ A.MSep Z x y := by
  constructor
  · intro h p
    by_contra hp
    obtain ⟨p', hpath, hp'⟩ := exists_open_path Z _ p rfl hp
    exact hp' (h p' hpath)
  · intro h p _
    exact h p

end PearlDoCalculus.ADMG
