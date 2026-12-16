/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.Ctf.Merge
public import PearlDoCalculus.Examples.RCounter

/-!
# B11's query and B10's two suspects, from the merges

`docs/design-phase4b.md`, unit B13: three corollaries of the general lemma of `Ctf/Merge`.
In each, make-cg's merges rewrite one event of γ, the rewritten γ′ reads response functions
that δ does not read, and the check says YES on γ′. So `P(γ | δ) = P(γ′)` is identifiable,
for every set of values (`idcAll_of_rewrite_check`). In all three, `idcStarA` says NO (for
B11's query, proved in `Examples/RCounter`; for the two suspects, in `Examples/IdcStarANo`).

* **B11's query** (`identifiable`, for any graph of `RCounter.Shape`;
  `identifiable_chain`, `identifiable_chain03`):
  `P(V3_{v1=0} = 1 | V1_{v0=0} = 0, V2_{v0=0} = 0, V2_{v0=1} = 1)`. Given δ, `V2_{v1=0}` is
  merged with `V2_{v0=0}`, so `V3_{v1=0}` with `V3_{v2=0}` (`merged_b11`).
* **Suspect 1** of B10's test run (`identifiable_s1`), on `V0 → V1 → V2 → V3` with
  `V0 ↔ V3`: `P(V0 = 1, V3 = 1 | V2_{v0=1} = 0, V2_{v1=0} = 1)`. Given γ's own `V0 = 1`, which
  stays in γ′, and δ, `V3` is merged with `V3_{v2=0}`: γ′ is `V0 = 1, V3_{v2=0} = 1`.
* **Suspect 2** (`identifiable_s2`), on `V0 → V1`, `V0, V1 → V2`, `V2 → V3` (`med3`):
  `P(V1_{v0=0} = 1, V3_{v0=0} = 1 | V2_{v0=0,v1=1} = 1, V2_{v1=0} = 0)`. Given γ's own
  `V1_{v0=0} = 1` and δ, `V3_{v0=0}` is merged with `V3_{v2=1}`.

**Main results.** `merged_b11`, `identifiable`, `identifiable_chain`, `identifiable_chain03`,
`identifiable_s1`, `med3`, `identifiable_s2`.
-/

@[expose] public section

open PearlDoCalculus DAG DAG.CausalModel DoCalculus PearlDoCalculus.Ctf
open Examples.RCounter (setAt gamma delta Shape chain chain03 shape_chain shape_chain03
  labels_gamma observed_gamma)

namespace Examples.MergeRewrite

/-! ## B11's query -/

section B11

variable {V : Type} [DecidableEq V] [Fintype V] {G : DAG V} {U : Finset V} {a b c d : V}

/-- **The merges of B11**: given δ, `d_{b=0}` and `d_{c=0}` are merged. -/
theorem merged_b11 (S : Shape G U a b c d) :
    Merged G (delta a b c) d (setAt b 0) (setAt c 0) := by
  have hc : Merged G (delta a b c) c (setAt b 0) (setAt c 0) := by
    refine .trans (t := setAt a 0) (.parents (if_neg S.bc.symm) (if_neg S.ac.symm) fun p hp => ?_)
      (.obs (n := 0) (.tail _ (.head _)) (if_pos rfl))
    obtain rfl := S.pc p (mem_parents.mp hp)
    exact .symm (.obs (n := 0) (.head _) (if_pos rfl))
  refine .parents (if_neg S.bd.symm) (if_neg S.cd.symm) fun p hp => ?_
  rcases S.pd p (mem_parents.mp hp) with rfl | hU
  · exact hc
  · exact .parents (if_neg fun h : p = b => S.bU (h ▸ hU)) (if_neg fun h : p = c => S.cU (h ▸ hU))
      fun w hw => (S.root p hU w (mem_parents.mp hw)).elim

/-- **B11's query is identifiable**, as a corollary of the merges: γ′ = `d_{c=0} = 1`. -/
theorem identifiable (S : Shape G U a b c d)
    (hD : Disjoint ((gamma c d).reads G) ((delta a b c).reads G))
    (h : ctfCheck G U (gamma c d) = true) : IdcAll G U (gamma b d) (delta a b c) :=
  idcAll_of_rewrite_check (γ' := gamma c d) S.root (.cons ⟨rfl, rfl, merged_b11 S⟩ .nil)
    (fun _ he => Or.inl he) hD (labels_gamma a b c d) (observed_gamma S) h

end B11

/-- **On the chain**, B11's query is identifiable, from the merges. -/
theorem identifiable_chain : IdcAll chain ∅ (gamma 1 3) (delta 0 1 2) :=
  identifiable shape_chain (by decide +kernel) (by decide +kernel)

/-- **With `V0 ↔ V3`**, B11's query is identifiable, from the merges. -/
theorem identifiable_chain03 : IdcAll chain03 {4} (gamma 1 3) (delta 0 1 2) :=
  identifiable shape_chain03 (by decide +kernel) (by decide +kernel)

/-! ## Suspect 1: `P(V0 = 1, V3 = 1 | V2_{v0=1} = 0, V2_{v1=0} = 1)` with `V0 ↔ V3` -/

section S1

/-- The empty subscript. -/
def emp : SInterv (Fin 5) := fun _ => none

/-- γ: `V0 = 1, V3 = 1`. -/
def γ1 : SQuery (Fin 5) := [⟨0, emp, 1⟩, ⟨3, emp, 1⟩]

/-- δ: `V2_{v0=1} = 0, V2_{v1=0} = 1`. -/
def δ1 : SQuery (Fin 5) := [⟨2, setAt 0 1, 0⟩, ⟨2, setAt 1 0, 1⟩]

/-- γ′: `V0 = 1, V3_{v2=0} = 1`. -/
def γ1' : SQuery (Fin 5) := [⟨0, emp, 1⟩, ⟨3, setAt 2 0, 1⟩]

/-- The evidence: γ's `V0 = 1`, which γ′ keeps, and δ. -/
def E1 : SQuery (Fin 5) := ⟨0, emp, 1⟩ :: δ1

/-- **The merges**: `V0 = 1` merges `V1` with `V1_{v0=1}`, hence `V2` with `V2_{v0=1}`, which
δ observes at `0`; so `V3` is merged with `V3_{v2=0}`. -/
theorem merged_s1 : Merged chain03 E1 3 emp (setAt 2 0) := by
  have m2 : Merged chain03 E1 2 emp (setAt 0 1) := by
    refine .parents rfl (by decide) fun p hp => ?_
    obtain rfl : p = 1 := by have := mem_parents.mp hp; revert this; revert p; decide
    refine .parents rfl (by decide) fun q hq => ?_
    obtain rfl : q = 0 := by have := mem_parents.mp hq; revert this; revert q; decide
    exact .obs (n := 1) (.head _) (by decide)
  refine .parents rfl (by decide) fun p hp => ?_
  obtain rfl | rfl : p = 2 ∨ p = 4 := by
    have := mem_parents.mp hp; revert this; revert p; decide
  · exact .trans m2 (.obs (n := 0) (.tail _ (.head _)) (by decide))
  · exact .parents rfl (by decide) fun w hw => absurd (mem_parents.mp hw) (by revert w; decide)

/-- **Suspect 1 is identifiable**, for every set of values: `P(γ | δ) = P(V0 = 1, V3_{v2=0} = 1)`. -/
theorem identifiable_s1 : IdcAll chain03 {4} γ1 δ1 := by
  have hR : Rewrite chain03 E1 γ1 γ1' :=
    .cons ⟨rfl, rfl, Merged.refl _ _⟩ (.cons ⟨rfl, rfl, merged_s1⟩ .nil)
  refine idcAll_of_rewrite_check shape_chain03.root hR ?_ (by decide +kernel)
    (labelsAt_of_rewrite hR ?_) ?_ (by decide +kernel)
  · intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact Or.inr ⟨.head _, .head _⟩
    · exact Or.inl he
  · intro e he v n h
    simp only [γ1', List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · simp [emp] at h
    · simp only [setAt] at h
      split_ifs at h with hv
      obtain rfl := Option.some.inj h
      exact ⟨⟨2, setAt 0 1, 0⟩, by simp [γ1, δ1], Or.inl ⟨hv.symm, rfl⟩⟩
  · intro e he
    simp only [γ1', List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> decide

end S1

/-! ## Suspect 2: `P(V1_{v0=0} = 1, V3_{v0=0} = 1 | V2_{v0=0,v1=1} = 1, V2_{v1=0} = 0)` -/

section S2

/-- The graph `V0 → V1`, `V0 → V2`, `V1 → V2`, `V2 → V3`, without latents. -/
def med3 : DAG (Fin 4) where
  edge u v := (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3)
  decEdge u v := inferInstanceAs (Decidable
    ((u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3)))
  rank v := v.val
  rank_strict_mono := by decide

/-- The subscript `v0 = 0, v1 = 1`. -/
def s01 : SInterv (Fin 4) := fun u => if u = 0 then some 0 else if u = 1 then some 1 else none

/-- γ: `V1_{v0=0} = 1, V3_{v0=0} = 1`. -/
def γ2 : SQuery (Fin 4) := [⟨1, setAt 0 0, 1⟩, ⟨3, setAt 0 0, 1⟩]

/-- δ: `V2_{v0=0,v1=1} = 1, V2_{v1=0} = 0`. -/
def δ2 : SQuery (Fin 4) := [⟨2, s01, 1⟩, ⟨2, setAt 1 0, 0⟩]

/-- γ′: `V1_{v0=0} = 1, V3_{v2=1} = 1`. -/
def γ2' : SQuery (Fin 4) := [⟨1, setAt 0 0, 1⟩, ⟨3, setAt 2 1, 1⟩]

/-- The evidence: γ's `V1_{v0=0} = 1`, which γ′ keeps, and δ. -/
def E2 : SQuery (Fin 4) := ⟨1, setAt 0 0, 1⟩ :: δ2

/-- **The merges**: `V2_{v0=0}` and `V2_{v0=0,v1=1}` have `V0` set to `0` in both, and `V1`
observed at `1` in one and set to `1` in the other; δ observes the second at `1`. So
`V3_{v0=0}` is merged with `V3_{v2=1}`. -/
theorem merged_s2 : Merged med3 E2 3 (setAt 0 0) (setAt 2 1) := by
  have m2 : Merged med3 E2 2 (setAt 0 0) s01 := by
    refine .parents (by decide) (by decide) fun p hp => ?_
    obtain rfl | rfl : p = 0 ∨ p = 1 := by
      have := mem_parents.mp hp; revert this; revert p; decide
    · exact .set (n := 0) (by decide) (by decide)
    · exact .obs (n := 1) (.head _) (by decide)
  refine .parents (by decide) (by decide) fun p hp => ?_
  obtain rfl : p = 2 := by have := mem_parents.mp hp; revert this; revert p; decide
  exact .trans m2 (.obs (n := 1) (.tail _ (.head _)) (by decide))

/-- **Suspect 2 is identifiable**, for every set of values:
`P(γ | δ) = P(V1_{v0=0} = 1, V3_{v2=1} = 1)`. -/
theorem identifiable_s2 : IdcAll med3 ∅ γ2 δ2 := by
  have hR : Rewrite med3 E2 γ2 γ2' :=
    .cons ⟨rfl, rfl, Merged.refl _ _⟩ (.cons ⟨rfl, rfl, merged_s2⟩ .nil)
  refine idcAll_of_rewrite_check (by simp) hR ?_ (by decide +kernel)
    (labelsAt_of_rewrite hR ?_) ?_ (by decide +kernel)
  · intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact Or.inr ⟨.head _, .head _⟩
    · exact Or.inl he
  · intro e he v n h
    simp only [γ2', List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · simp only [setAt] at h
      split_ifs at h with hv
      obtain rfl := Option.some.inj h
      exact ⟨⟨1, setAt 0 0, 1⟩, by simp [γ2, δ2], Or.inr (by simp [setAt, hv])⟩
    · simp only [setAt] at h
      split_ifs at h with hv
      obtain rfl := Option.some.inj h
      exact ⟨⟨2, s01, 1⟩, by simp [γ2, δ2], Or.inl ⟨hv.symm, rfl⟩⟩
  · intro e he
    simp only [γ2', List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> decide

end S2

end Examples.MergeRewrite
