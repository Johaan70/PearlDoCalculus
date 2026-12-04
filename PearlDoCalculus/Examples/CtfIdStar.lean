/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.Ctf.IdStar
public import PearlDoCalculus.Examples.Ctf

/-!
# Witnesses for G1 and G2, the repairs of ID\* (phase 4, unit M10)

`docs/design-phase4.md`, item 4, G1 and G2; `Ctf/IdStar`. Each witness is an identifiable
query on which a literal reading of ID\* goes wrong. The literal reading is computed by
`decide`, and identifiability comes from the repaired ID\* (`Ctf.idStar_iff`).

* **G1, line 8 needs minimized subscripts** (check D5a). On `X → Z → Y`, `X ↔ Y`, with a
  latent `U = 3` (`g1G` of `Examples/Ctf`), take the query `P(y_{x,z}, x')`. The printed
  line 8, on the events as written, sees `x` in the subscript of `Y_{x,z}` and `x'` as the
  value of `X`, in one c-component, and fails (`g1_lit8`). The query is identifiable
  (`g1_witness`): minimized, `Y_{x,z}` is `Y_z`.
* **G2, the literal line-6 subscript** (check D5b). On `X → W → Y`, `X ↔ Y` (`g2G`), take
  the effect of treatment on the treated through a mediator, `P(x', y_x)`. The node `W_x`
  is a c-component by itself, and its literal subscript `v(G′) ∖ {W_x}` with its own world
  sets `X` to both `x'` and `x` (`g2_lit6`). The query is identifiable (`g2_witness`).
* **Line 8 as printed misses the w-graph.** On `X → Y`, `P(y_x, y'_{x'})` is not
  identifiable (`pns_not_identifiable`). Its conflict is between two
  subscript values, `x, x' ∈ sub(S)`, so the printed line 8 (`x ∈ sub(S)`, `x' ∈ ev(S)`)
  does not see it (`pns_lit8`). The reading used here, after SP08 Thm 32, does
  (`pns_idStar`, `pns_cgWitness`).
-/

@[expose] public section

namespace Examples.CtfIdStar

open PearlDoCalculus PearlDoCalculus.Ctf Examples.Ctf

/-- The subscript `X = x, Z = z`: `X = 0` with label `1`, `Z = 1` with label `0`. -/
def sXZ : SInterv (Fin 4) := ![some 1, some 0, none, none]

/-- `P(y_{x,z}, x')`: `Y = 2` under `x, z`, and `X` with label `0 ≠ 1`. -/
def g1Q : SQuery (Fin 4) := [⟨2, sXZ, 0⟩, ⟨0, fun _ => none, 0⟩]

theorem g1_root : ∀ u ∈ ({3} : Finset (Fin 4)), ∀ w, ¬ g1G.edge w u := by decide

theorem g1_observed : g1Q.Observed {3} := by
  simp [SQuery.Observed, g1Q, sXZ]

/-- The printed line 8 fails on G1's query. -/
theorem g1_lit8 : lit8Fail g1G {3} g1Q = true := by decide

/-- The repaired ID\* succeeds on G1's query. -/
theorem g1_idStar : (idStar g1G {3} g1Q).isSome = true := by decide

/-- **The witness of G1**: the printed line 8 fails on an identifiable query. -/
theorem g1_witness : lit8Fail g1G {3} g1Q = true ∧
    ∀ (β : Fin 4 → Type) [∀ v, Fintype (β v)] [∀ v, DecidableEq (β v)],
      CtfIdentifiable g1G {3} β g1Q :=
  ⟨g1_lit8, (idStar_iff g1_root g1_observed).mp g1_idStar⟩

/-- `X = 0 → W = 1 → Y = 2`, with a latent `U = 3` and `U → X`, `U → Y`. -/
def g2G : DAG (Fin 4) where
  edge a b := (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 3 ∧ b = 0) ∨ (a = 3 ∧ b = 2)
  decEdge := fun a b => inferInstanceAs
    (Decidable ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 3 ∧ b = 0) ∨ (a = 3 ∧ b = 2)))
  rank := ![1, 2, 3, 0]
  rank_strict_mono := by decide

/-- `P(x', y_x)`: `X` with label `0`, and `Y` under `X = 1`. -/
def g2Q : SQuery (Fin 4) := [⟨0, fun _ => none, 0⟩, ⟨2, sx 1, 0⟩]

theorem g2_root : ∀ u ∈ ({3} : Finset (Fin 4)), ∀ w, ¬ g2G.edge w u := by decide

theorem g2_observed : g2Q.Observed {3} := by
  simp [SQuery.Observed, g2Q, sx]

/-- The literal line-6 subscript is ill-formed on G2's query. -/
theorem g2_lit6 : lit6IllFormed g2G {3} g2Q = true := by decide

/-- The repaired ID\* succeeds on G2's query. -/
theorem g2_idStar : (idStar g2G {3} g2Q).isSome = true := by decide

/-- **The witness of G2**: the literal line-6 subscript is ill-formed on an identifiable
query. -/
theorem g2_witness : lit6IllFormed g2G {3} g2Q = true ∧
    ∀ (β : Fin 4 → Type) [∀ v, Fintype (β v)] [∀ v, DecidableEq (β v)],
      CtfIdentifiable g2G {3} β g2Q :=
  ⟨g2_lit6, (idStar_iff g2_root g2_observed).mp g2_idStar⟩

/-- The printed line 8 passes the w-graph. -/
theorem pns_lit8 : lit8Fail twoG ∅ pnsQ = false := by decide

/-- The repaired ID\* fails on the w-graph. -/
theorem pns_idStar : idStar twoG ∅ pnsQ = none := by decide

/-- SP08 Thm 32's witness on the w-graph. -/
theorem pns_cgWitness : CgWitness twoG ∅ pnsQ :=
  cgWitness_iff.mpr (by rw [pns_idStar]; rfl)

/-- The w-graph's query is not identifiable. -/
theorem pns_not_identifiable :
    ∃ (β : Fin 2 → Type) (_ : ∀ v, Fintype (β v)) (_ : ∀ v, DecidableEq (β v)),
      ¬ CtfIdentifiable twoG ∅ β pnsQ :=
  (not_identifiable_iff_cgWitness (by simp) (by simp [SQuery.Observed])).mpr pns_cgWitness

end Examples.CtfIdStar
