# Design note: conditional independence as a graphoid

*30 November 2026. An owner-approved phase in four units.*

## Goal

Conditional independence is so far a property of a causal model, `CausalModel.CondIndep M X Y Z`,
and the library has only the pieces of the graphoid axioms that its proofs needed
(`Completeness.condIndep_symm`, `condIndep_drop_right`, `condIndep_single`, stated for
models). This phase states conditional independence for an arbitrary joint law, proves the
graphoid axioms for it, and proves the same axioms for d-separation of sets:

1. **A general definition.** `Graphoid.CondIndep P X Y Z` for any `PMF` on full
   assignments, and `CausalModel.CondIndep M X Y Z ↔ Graphoid.CondIndep M.fullJoint X Y Z`.
2. **Semi-graphoid axioms** for it: symmetry, decomposition, weak union, contraction.
   **Intersection** under positivity, and a three-bit counterexample without it.
3. **The axioms for d-separation** (`SetSound.DSeparatedSet`): symmetry, decomposition,
   weak union, contraction, intersection (with no positivity), and composition.

Nothing proved changes: the public results and the frozen files stay as they are, and the
new files are leaves of the import graph.

## Files and names

A new folder `PearlDoCalculus/Graphoid/`, namespace `Graphoid`, imported by the root file
after `Computable`.

* `Graphoid/CondIndep.lean` (unit 1). Definitions and the tools of the proofs.
* `Graphoid/Axioms.lean` (unit 2). `condIndep_symm`, `condIndep_decomp`,
  `condIndep_weakUnion`, `condIndep_contraction`.
* `Graphoid/Intersection.lean` (unit 2). `condIndep_intersection`,
  `intersection_fails_without_positivity`.
* `Graphoid/DSep.lean` (unit 3). `dsep_symm`, `dsep_decomp`, `dsep_weakUnion`,
  `dsep_contraction`, `dsep_intersection`, `dsep_composition`.

The names do not clash with `Completeness.condIndep_symm` (another namespace); that lemma
and its neighbours stay as they are.

## Unit 1: the definition

A joint law is `P : PMF (Assignment (Finset.univ : Finset V))`, the type of
`CausalModel.fullJoint`. Its marginal on `S` is `marg P S := P.map (restrict _)`, and

```lean
def CondIndep (P) (X Y Z : Finset V) : Prop :=
  ∀ w : Assignment (X ∪ Y ∪ Z),
    marg P (X ∪ Y ∪ Z) w * marg P Z (w.restrict _) =
      marg P (X ∪ Z) (w.restrict _) * marg P (Y ∪ Z) (w.restrict _)
```

This is the definition of `CausalModel.CondIndep` with `M.marginal` replaced by `marg P`.
Since `M.marginal S` is by definition `M.fullJoint.map (restrict _)`, the special case is
`Iff.rfl` (checked in a prototype):

```lean
theorem CausalModel.condIndep_iff_fullJoint (M : G.CausalModel α) :
    M.CondIndep X Y Z ↔ Graphoid.CondIndep M.fullJoint X Y Z := Iff.rfl
```

**The mass form.** The proofs compare marginals on many different sets (`X ∪ (Y ∪ W) ∪ Z`,
`X ∪ Y ∪ (Z ∪ W)`, …), which are equal as sets but carry assignments of different types.
To avoid casts between them, the proofs work with one full assignment `ω` and the mass of
its restriction, `mass P S ω := marg P S (ω.restrict _)`, which depends on `S` only as a
`Finset`, so equal sets are rewritten freely. A `PMF` on full assignments makes every value
type nonempty, so every assignment on `X ∪ Y ∪ Z` is a restriction and

```lean
theorem condIndep_iff_mass : CondIndep P X Y Z ↔
    ∀ ω, mass P (X ∪ Y ∪ Z) ω * mass P Z ω = mass P (X ∪ Z) ω * mass P (Y ∪ Z) ω
```

Three facts about `mass` carry all the proofs:

* `mass_mono`: `S ⊆ T → mass P T ω ≤ mass P S ω`, and `mass_le_one`;
* `mass_congr`: if `ω` and `ω'` agree on `S`, they have the same mass on `S`;
* `mass_sum`: for `W` disjoint from `S`, summing over the values `u` of `W`,
  `∑' u, mass P (S ∪ W) (upd ω W u) = mass P S ω`, where `upd ω W u` is `ω` with the
  values on `W` replaced by `u`.

## Unit 2: the axioms for a joint law

Write `p(S)` for `mass P S ω`. All sums are `tsum`s in `ℝ≥0∞`, so no value type has to be
finite and no division occurs; a factor is cancelled only when it is nonzero (and it is
never `⊤`, since masses are at most `1`).

* **Symmetry** `X ⊥ Y | Z → Y ⊥ X | Z`: the sets are equal, the product commutes.
* **Decomposition** `X ⊥ Y ∪ W | Z → X ⊥ Y | Z`, for `W` disjoint from `X`, `Y`, `Z`: sum
  the equation at `upd ω W u` over `u` (`mass_sum`, `mass_congr`).
* **Weak union** `X ⊥ Y ∪ W | Z → X ⊥ Y | Z ∪ W`, for `Y` disjoint from `X`, `W`, `Z`: with
  decomposition `X ⊥ W | Z`, both sides of the goal times `p(Z)` are
  `p(XZ) p(YZW) p(ZW)`; cancel `p(Z)`, and if `p(Z) = 0` then `p(ZW) = p(XZW) = 0`.
* **Contraction** `X ⊥ Y | Z → X ⊥ W | Z ∪ Y → X ⊥ Y ∪ W | Z`, with no disjointness: the goal
  times `p(YZ)` follows from the two hypotheses; cancel `p(YZ)`, and if `p(YZ) = 0` then
  `p(XYWZ) = p(YWZ) = 0`.
* **Intersection** `X ⊥ Y | Z ∪ W → X ⊥ W | Z ∪ Y → X ⊥ Y ∪ W | Z`, for `W` disjoint from
  `X`, `Y`, `Z` and a law positive on `X ∪ Y ∪ W ∪ Z`. The two hypotheses share the factor
  `a = p(XYZW) ≠ 0`; cancelling it gives `p(ZW) p(XYZ) = p(YZ) p(XZW)` for every `ω`.
  Summing over the values of `W` gives `p(Z) p(XYZ) = p(YZ) p(XZ)`, that is `X ⊥ Y | Z`,
  and contraction with the second hypothesis finishes.
* **The counterexample.** Three bits that are equal, `x = y = w`, uniform on `{000, 111}`
  (`V = Fin 3`, values `Bool`). Given either of the other two, `x` is determined, so
  `x ⊥ y | w` and `x ⊥ w | y` hold; but `x` and `{y, w}` are dependent:
  `p(000) · 1 = 1/2 ≠ 1/4 = p(x = 0) · p(y = w = 0)`. Positivity fails (`p(010) = 0`).

## Unit 3: the axioms for d-separation

`DSeparatedSet G Z X Y` is pairwise path d-separation, so decomposition
(`X ⊥ Y ∪ W | Z → X ⊥ Y | Z`) and composition (`X ⊥ Y | Z → X ⊥ W | Z → X ⊥ Y ∪ W | Z`)
are immediate, with no hypotheses.

**Symmetry, weak union, contraction by transfer.** For pairwise disjoint sets, d-separation
is exactly independence in every model (`Completeness.dsepSet_iff`, sound and complete). So
an axiom that holds for every joint law holds for d-separation: from the hypotheses, every
model on `G` satisfies the independences; by unit 2 (applied to `M.fullJoint`) it satisfies
the conclusion; by completeness the conclusion is a d-separation. These three are stated
for pairwise disjoint `X`, `Y`, `W`, `Z`, the setting of the graphoid axioms.

**Intersection by a graph argument.** The transfer does not work here: the probabilistic
intersection needs positivity, and the models of the completeness proof are not positive.
But d-separation satisfies intersection with no condition beyond `X ∩ (Y ∪ W) = ∅`: if a
walk from `x ∈ X` to `Y ∪ W` is open given `Z`, cut it at its first vertex `c` in `Y ∪ W`.
The cut walk has no interior vertex in `Y ∪ W`, so it stays open given `Z ∪ S` for every
`S ⊆ Y ∪ W` (a non-collider is not in `Z ∪ S`, and a collider that is an ancestor of `Z` is
one of `Z ∪ S`). If `c ∈ Y`, take `S = W` against `X ⊥ Y | Z ∪ W`; if `c ∈ W`, take
`S = Y` against `X ⊥ W | Z ∪ Y`. The cut is one induction on walks
(`exists_first_open`), and `DAG.dsep_of_dsepPath` moves between walks and paths.

## Risks

* **Bookkeeping of set expressions.** Many sets are written in several ways. The mass form
  makes each rewrite a `Finset` equality (`ext; simp; tauto`), with no casts.
* **Sums.** `mass_sum` swaps two `tsum`s (`ENNReal.tsum_comm`); for each full assignment
  exactly one `u` matches (`tsum_eq_single`).

## The commits

One commit and tag per unit, each after `scripts/check.sh` says `CHECK OK`: this note
(`v4.270`), unit 1 (`v4.271`), unit 2 (`v4.272`), unit 3 (`v4.273`). Then stop and report.

## Progress

* `v4.270`: this note.
* `v4.271`: unit 1, `Graphoid/CondIndep`.
* `v4.272`: unit 2, `Graphoid/Axioms` and `Graphoid/Intersection`.
* `v4.273`: unit 3, `Graphoid/DSep`. The phase is done.
