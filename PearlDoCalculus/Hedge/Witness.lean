/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.Hedge.FromID

/-!
# Deciding a hedge

This file makes `IsHedge G U X Y F F'` decidable, so that `decide` checks on a concrete
graph that a given pair of sets is a hedge (`docs/design-hedge-witness.md`, unit 1).

**Why.** When `lake exe idcheck` says no, it prints the hedge that blocks identification,
and its certificate proves by `decide` that the printed sets form a hedge for the query.
Seven of the nine fields of `IsHedge` are decidable as they stand. The other two say that
`F` and `F'` are c-connected (`CConn`), and `CConn` is stated with the c-component
`ccomp`, a filter over `ReflTransGen` that does not compute.

**How.** `cconn_iff_ccIn` restates `CConn` with the computable closure `ccIn` that the ID
check uses: `F` is c-connected exactly when the closure of every node of `F` inside `F` is
all of `F`. It follows from `IdAlgo.ccIn_eq`. `isHedge_iff` restates `IsHedge` as a
conjunction in which `CConn` is replaced in this way, and the instance
`instDecidableIsHedge` decides that conjunction. No definition changes.

**Main results.** `cconn_iff_ccIn`, `isHedge_iff`, the instance `instDecidableIsHedge`.
-/

@[expose] public section

open PearlDoCalculus DAG DAG.CausalModel DoCalculus Identification Identification.CFactor
open IdAlgo

namespace Hedge

variable {V : Type*} [DecidableEq V] [Fintype V]

/-! ## Deciding `IsHedge` -/

/-- **C-connectedness through `ccIn`**: `F` is c-connected inside itself exactly when, for
every node `a` of `F`, the closure of `{a}` under latent steps inside `F` is all of `F`. -/
theorem cconn_iff_ccIn (G : DAG V) (U F : Finset V) :
    CConn G U F ↔ ∀ a ∈ F, F ⊆ ccIn G U F {a} := by
  constructor
  · intro h a ha b hb
    rw [ccIn_eq G U F a ha]
    exact Finset.mem_inter.mpr ⟨hb, h a ha b hb⟩
  · intro h a ha b hb
    have hb' := h a ha hb
    rw [ccIn_eq G U F a ha] at hb'
    exact (Finset.mem_inter.mp hb').2

/-- **`IsHedge` as a decidable conjunction**: the nine fields in order, with `CConn`
replaced by its `ccIn` form (`cconn_iff_ccIn`). -/
theorem isHedge_iff (G : DAG V) (U X Y F F' : Finset V) :
    IsHedge G U X Y F F' ↔
      F ⊆ F' ∧ F ≠ F' ∧ ancIn G F (rootsIn G F) = F ∧ ancIn G F' (rootsIn G F) = F' ∧
      (∀ v ∈ F, v ∉ X) ∧ (∃ x ∈ X, x ∈ F') ∧
      rootsIn G F ⊆ ancIn (cutIn G X) Finset.univ Y ∧
      (∀ a ∈ F, F ⊆ ccIn G U F {a}) ∧ (∀ a ∈ F', F' ⊆ ccIn G U F' {a}) := by
  rw [← cconn_iff_ccIn, ← cconn_iff_ccIn]
  constructor
  · intro h
    exact ⟨h.sub, h.ne, h.rootF, h.rootF', h.out, h.meet, h.anc, h.conn, h.conn'⟩
  · intro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-- **`IsHedge` is decidable**, through `isHedge_iff`. So `decide` checks a hedge on a
concrete graph. -/
instance instDecidableIsHedge (G : DAG V) (U X Y F F' : Finset V) :
    Decidable (IsHedge G U X Y F F') :=
  decidable_of_iff _ (isHedge_iff G U X Y F F').symm

end Hedge
