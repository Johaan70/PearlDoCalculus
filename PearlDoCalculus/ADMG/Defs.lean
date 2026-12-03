/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.DAG

/-!
# Acyclic directed mixed graphs

An ADMG has directed edges `a → b` and bidirected arcs `a ↔ b` on its vertices. It is
the graph that the latent projection of a DAG with latent vertices gives on the observed
ones (`ADMG/Projection`), and the language in which the classical identification results
are stated (`docs/design-admg.md`). The input of `lake exe idcheck` (`a -> b`, `a <-> b`)
is an ADMG.

* `ADMG O`: decidable relations `dir` and `bi` on a finite vertex type `O`; `bi` is
  symmetric and irreflexive, and a rank increases along `dir`, so the directed part is
  acyclic.
* `ADMG.ext`: two ADMGs with the same edges, arcs and rank are equal.

**Main definitions.** `ADMG`, `ADMG.ext`.
-/

@[expose] public section

namespace PearlDoCalculus

/-- **An acyclic directed mixed graph** on a finite vertex type `O`: directed edges `dir`,
acyclic through a rank as in `DAG`, and bidirected arcs `bi`, symmetric and
irreflexive. -/
structure ADMG (O : Type*) [DecidableEq O] [Fintype O] where
  /-- The directed edges `a → b`. -/
  dir : O → O → Prop
  /-- The directed edges are decidable. -/
  decDir : DecidableRel dir
  /-- The bidirected arcs `a ↔ b`. -/
  bi : O → O → Prop
  /-- The bidirected arcs are decidable. -/
  decBi : DecidableRel bi
  /-- An arc has no direction. -/
  bi_symm : ∀ a b, bi a b → bi b a
  /-- No arc joins a vertex to itself. -/
  bi_irrefl : ∀ a, ¬ bi a a
  /-- A rank that increases along the directed edges. -/
  rank : O → ℕ
  /-- Acyclicity of the directed part. -/
  rank_strict_mono : ∀ a b, dir a b → rank a < rank b

attribute [instance] ADMG.decDir ADMG.decBi

namespace ADMG

variable {O : Type*} [DecidableEq O] [Fintype O]

/-- Two ADMGs with the same edges, arcs and rank are equal. -/
theorem ext {A B : ADMG O} (hd : ∀ a b, A.dir a b ↔ B.dir a b)
    (hb : ∀ a b, A.bi a b ↔ B.bi a b) (hr : ∀ a, A.rank a = B.rank a) : A = B := by
  obtain ⟨d, dd, b, db, s, i, r, m⟩ := A
  obtain ⟨d', dd', b', db', s', i', r', m'⟩ := B
  have h1 : d = d' := funext fun x => funext fun y => propext (hd x y)
  have h2 : b = b' := funext fun x => funext fun y => propext (hb x y)
  have h3 : r = r' := funext hr
  subst h1 h2 h3
  have h4 : dd = dd' := Subsingleton.elim _ _
  have h5 : db = db' := Subsingleton.elim _ _
  subst h4 h5
  rfl

end ADMG

end PearlDoCalculus
