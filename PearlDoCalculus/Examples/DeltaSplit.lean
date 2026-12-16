/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.Ctf.MergeDelta
public import PearlDoCalculus.Examples.RCounter

/-!
# The suspect of B10's second run, from the merges in δ (unit B15)

`docs/design-phase4b.md`, unit B15. The graph `g15`: `V0 → V1 → V2`, `V0, V1, V2 → V3`,
`V0 ↔ V2` (latent `4`) and `V1 ↔ V3` (latent `5`). The query, for labels `a` and `b`:

`P(V0 = a | V1_{v0=a} = 0, V2_{v0=a} = 0, V3_{v0=b,v1=0} = 0)`.

B10's second run found it with `(a, b) = (0, 1)` and `(1, 0)`; `idcStarA` says NO on both,
and neither of B11's tests explains them (B10's computation; the NO is proved in
`Examples/IdcStarANo`, `idcStarA_01` and `idcStarA_10`).

**Why it is identifiable** (`identifiable`, `identifiable_01`, `identifiable_10`):
1. Given `V1_{v0=a} = 0` and `V2_{v0=a} = 0`, the copy `V2_{v0=b,v1=0}` is merged with
   `V2_{v0=a}` (its parent `V1` is set to `0` in one and observed at `0` in the other), so
   `V3_{v0=b,v1=0}` is merged with `V3_{v0=b,v1=0,v2=0}` (`merged_v3`): δ becomes δ₁.
2. Given `V1_{v0=a} = 0`, `V2_{v0=a}` is merged with `V2_{v1=0}` (`merged_v2`): δ₁ becomes δ₂.
3. δ₂ splits into `δa = V2_{v1=0} = 0`, which reads `U2` and the latent `4`, and
   `δb = V1_{v0=a} = 0, V3_{v0=b,v1=0,v2=0} = 0`, which reads `U1`, `U3` and the latent `5`.
   γ reads `U0` and the latent `4`. So `P(γ | δ) = P(V0 = a | V2_{v1=0} = 0)`: the factor
   `P(δb)`, a cross-world event on `V1 ↔ V3`, cancels.
4. The check says YES on `γ ∧ δa` and on `δa` (line 5).

The difference from B11 (`Examples/MergeRewrite`): there the merges rewrite γ, and all of δ
drops out. Here γ (`V0 = a`, a root's event) has nothing to rewrite; the merges rewrite δ,
and only a part of δ drops out.

**Main results.** `g15`, `gamma15`, `delta15`, `merged_v3`, `merged_v2`, `holds_delta15`,
`observed15`,
`identifiable`, `identifiable_01`, `identifiable_10`.
-/

@[expose] public section

open PearlDoCalculus DAG DAG.CausalModel DoCalculus PearlDoCalculus.Ctf
open Examples.RCounter (setAt)

namespace Examples.DeltaSplit

/-- The graph `V0 → V1 → V2`, `V0, V1, V2 → V3`, with a latent `4` of `V0` and `V2` and a
latent `5` of `V1` and `V3`. -/
def g15 : DAG (Fin 6) where
  edge u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 0 ∧ v = 3) ∨ (u = 1 ∧ v = 3) ∨
    (u = 2 ∧ v = 3) ∨ (u = 4 ∧ (v = 0 ∨ v = 2)) ∨ (u = 5 ∧ (v = 1 ∨ v = 3))
  decEdge u v := inferInstanceAs (Decidable ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨
    (u = 0 ∧ v = 3) ∨ (u = 1 ∧ v = 3) ∨ (u = 2 ∧ v = 3) ∨ (u = 4 ∧ (v = 0 ∨ v = 2)) ∨
    (u = 5 ∧ (v = 1 ∨ v = 3))))
  rank v := if v = 4 ∨ v = 5 then 0 else v.val + 1
  rank_strict_mono := by decide

/-- The latents. -/
def U15 : Finset (Fin 6) := {4, 5}

theorem root15 : ∀ u ∈ U15, ∀ w, ¬ g15.edge w u := by decide

/-- The empty subscript. -/
def emp : SInterv (Fin 6) := fun _ => none

/-- The subscript `v0 = b, v1 = 0`. -/
def s3 (b : ℕ) : SInterv (Fin 6) := fun u => if u = 0 then some b else if u = 1 then some 0 else none

/-- The subscript `v0 = b, v1 = 0, v2 = 0`. -/
def s3' (b : ℕ) : SInterv (Fin 6) := fun u =>
  if u = 0 then some b else if u = 1 then some 0 else if u = 2 then some 0 else none

/-- γ: `V0 = a`. -/
def gamma15 (a : ℕ) : SQuery (Fin 6) := [⟨0, emp, a⟩]

/-- δ: `V1_{v0=a} = 0, V2_{v0=a} = 0, V3_{v0=b,v1=0} = 0`. -/
def delta15 (a b : ℕ) : SQuery (Fin 6) := [⟨1, setAt 0 a, 0⟩, ⟨2, setAt 0 a, 0⟩, ⟨3, s3 b, 0⟩]

/-- δ₁: δ with `V3_{v0=b,v1=0,v2=0}`. -/
def delta1 (a b : ℕ) : SQuery (Fin 6) := [⟨1, setAt 0 a, 0⟩, ⟨2, setAt 0 a, 0⟩, ⟨3, s3' b, 0⟩]

/-- δ₂: δ₁ with `V2_{v1=0}`. -/
def delta2 (a b : ℕ) : SQuery (Fin 6) := [⟨1, setAt 0 a, 0⟩, ⟨2, setAt 1 0, 0⟩, ⟨3, s3' b, 0⟩]

/-- `δa`, the part of δ₂ that stays: `V2_{v1=0} = 0`. -/
def deltaA : SQuery (Fin 6) := [⟨2, setAt 1 0, 0⟩]

/-- `δb`, the part of δ₂ that drops out: `V1_{v0=a} = 0, V3_{v0=b,v1=0,v2=0} = 0`. -/
def deltaB (a b : ℕ) : SQuery (Fin 6) := [⟨1, setAt 0 a, 0⟩, ⟨3, s3' b, 0⟩]

/-- The evidence of the first rewrite: the events of δ on `V1` and `V2`. -/
def E1 (a : ℕ) : SQuery (Fin 6) := [⟨1, setAt 0 a, 0⟩, ⟨2, setAt 0 a, 0⟩]

/-- The evidence of the second rewrite: the event of δ on `V1`. -/
def E2 (a : ℕ) : SQuery (Fin 6) := [⟨1, setAt 0 a, 0⟩]

theorem parents_3 {p : Fin 6} (hp : p ∈ g15.parents 3) : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 5 := by
  have := mem_parents.mp hp; revert this; revert p; decide

theorem parents_2 {p : Fin 6} (hp : p ∈ g15.parents 2) : p = 1 ∨ p = 4 := by
  have := mem_parents.mp hp; revert this; revert p; decide

/-- The latents have no parents, so the copies of a latent that no subscript sets are merged. -/
theorem merged_latent {E : SQuery (Fin 6)} {u : Fin 6} (hu : u = 4 ∨ u = 5) {s t : SInterv (Fin 6)}
    (hs : s u = none) (ht : t u = none) : Merged g15 E u s t :=
  .parents hs ht fun w hw => absurd (mem_parents.mp hw) (by rcases hu with rfl | rfl <;> revert w <;> decide)

/-- **The first merges**: given `V1_{v0=a} = 0` and `V2_{v0=a} = 0`, `V2_{v0=b,v1=0}` is merged
with `V2_{v0=a}`, so `V3_{v0=b,v1=0}` with `V3_{v0=b,v1=0,v2=0}`. -/
theorem merged_v3 (a b : ℕ) : Merged g15 (E1 a) 3 (s3 b) (s3' b) := by
  have m2 : Merged g15 (E1 a) 2 (s3 b) (setAt 0 a) := by
    refine .parents (by simp [s3]) (by simp [setAt]) fun p hp => ?_
    rcases parents_2 hp with rfl | rfl
    · exact .symm (.obs (n := 0) (.head _) (by simp [s3]))
    · exact merged_latent (.inl rfl) (by simp [s3]) (by simp [setAt])
  refine .parents (by simp [s3]) (by simp [s3']) fun p hp => ?_
  rcases parents_3 hp with rfl | rfl | rfl | rfl
  · exact .set (n := b) (by simp [s3]) (by simp [s3'])
  · exact .set (n := 0) (by simp [s3]) (by simp [s3'])
  · exact .trans m2 (.obs (n := 0) (.tail _ (.head _)) (by simp [s3']))
  · exact merged_latent (.inr rfl) (by simp [s3]) (by simp [s3'])

/-- **The second merge**: given `V1_{v0=a} = 0`, `V2_{v0=a}` is merged with `V2_{v1=0}`. -/
theorem merged_v2 (a : ℕ) : Merged g15 (E2 a) 2 (setAt 0 a) (setAt 1 0) := by
  refine .parents (by simp [setAt]) (by simp [setAt]) fun p hp => ?_
  rcases parents_2 hp with rfl | rfl
  · exact .obs (n := 0) (.head _) (by simp [setAt])
  · exact merged_latent (.inl rfl) (by simp [setAt]) (by simp [setAt])

/-- **δ is the event `δa ∧ δb`**, by the two rewrites and a reordering. -/
theorem holds_delta15 (a b : ℕ) (β : Fin 6 → Type) (f : ∀ v, ℕ → β v) (r : Profile g15 β) :
    Holds r ((delta15 a b).instF f) ↔ Holds r ((deltaA ++ deltaB a b).instF f) := by
  have R1 : Rewrite g15 (E1 a) (delta15 a b) (delta1 a b) :=
    .cons ⟨rfl, rfl, .refl _ _⟩ (.cons ⟨rfl, rfl, .refl _ _⟩ (.cons ⟨rfl, rfl, merged_v3 a b⟩ .nil))
  have R2 : Rewrite g15 (E2 a) (delta1 a b) (delta2 a b) :=
    .cons ⟨rfl, rfl, .refl _ _⟩ (.cons ⟨rfl, rfl, merged_v2 a⟩ (.cons ⟨rfl, rfl, .refl _ _⟩ .nil))
  have h1 : ∀ e ∈ E1 a, e ∈ delta15 a b ∧ e ∈ delta1 a b := by
    intro e he
    simp only [E1, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact ⟨.head _, .head _⟩
    · exact ⟨.tail _ (.head _), .tail _ (.head _)⟩
  have h2 : ∀ e ∈ E2 a, e ∈ delta1 a b ∧ e ∈ delta2 a b := by
    intro e he
    simp only [E2, List.mem_cons, List.not_mem_nil, or_false] at he
    subst he
    exact ⟨.head _, .head _⟩
  exact (R1.holds_iff_of_kept h1 f r).trans ((R2.holds_iff_of_kept h2 f r).trans
    (holds_instF_perm (List.Perm.swap _ _ _) f r))

/-- The labels of `γ ∧ δa` are labels of the query. -/
theorem labels15 (a b : ℕ) (v : Fin 6) :
    (gamma15 a ++ deltaA).labelsAt v ⊆ (gamma15 a ++ delta15 a b).labelsAt v := by
  rintro n ⟨e, he, h⟩
  simp only [gamma15, deltaA, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨_, .head _, h⟩
  · rcases h with ⟨rfl, rfl⟩ | h
    · exact ⟨⟨2, setAt 0 a, 0⟩, by simp [gamma15, delta15], Or.inl ⟨rfl, rfl⟩⟩
    · simp only [setAt] at h
      split_ifs at h with hv
      obtain rfl := Option.some.inj h
      exact ⟨⟨3, s3 b, 0⟩, by simp [gamma15, delta15], Or.inr (by subst hv; simp [s3])⟩

/-- `γ ∧ δa` mentions only observed vertices. -/
theorem observed15 (a : ℕ) : (gamma15 a ++ deltaA).Observed U15 := by
  intro e he
  simp only [gamma15, deltaA, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨show (0 : Fin 6) ∉ U15 by decide, fun _ _ => rfl⟩
  · refine ⟨show (2 : Fin 6) ∉ U15 by decide, fun u hu => ?_⟩
    simp only [U15, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl <;> rfl

/-- **The query is identifiable**, for every set of values, when `γ ∧ δa` and `δb` read
disjoint response functions and the check says YES on `γ ∧ δa` and on `δa`:
`P(γ | δ) = P(V0 = a | V2_{v1=0} = 0)`. -/
theorem identifiable (a b : ℕ)
    (hD : Disjoint (SQuery.reads g15 (gamma15 a ++ deltaA)) ((deltaB a b).reads g15))
    (h1 : ctfCheck g15 U15 (gamma15 a ++ deltaA) = true) (h2 : ctfCheck g15 U15 deltaA = true) :
    IdcAll g15 U15 (gamma15 a) (delta15 a b) :=
  idcAll_of_split_check root15 (holds_delta15 a b) hD (labels15 a b) (observed15 a) h1 h2

/-- **The suspect of B10's second run is identifiable**, for every set of values:
`P(V0 = 0 | V1_{v0=0} = 0, V2_{v0=0} = 0, V3_{v0=1,v1=0} = 0) = P(V0 = 0 | V2_{v1=0} = 0)`. -/
theorem identifiable_01 : IdcAll g15 U15 (gamma15 0) (delta15 0 1) :=
  identifiable 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- **The same with `V0`'s labels swapped**:
`P(V0 = 1 | V1_{v0=1} = 0, V2_{v0=1} = 0, V3_{v0=0,v1=0} = 0) = P(V0 = 1 | V2_{v1=0} = 0)`. -/
theorem identifiable_10 : IdcAll g15 U15 (gamma15 1) (delta15 1 0) :=
  identifiable 1 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Examples.DeltaSplit
