# Design note: phase 2, beyond the current hypotheses

*3 December 2026. Approved by the owner on the same day, with the decisions at the end.
Phase 2 of
`docs/roadmap.md` has four items: (1) effects with overlapping `X`, `Y` (and `W`);
(2) the completeness of m-separation; (3) the Verma converse; (4) binary variables. Each
section gives the definitions, the target theorems as Lean statements, sanity theorems on
textbook examples, units with sizes, and risks, largest first. The units of all four
items are collected at the end, followed by the freeze plan.*

New theorems sit beside the frozen ones: `Hedge.idCheck_iff`, `Idc.idcCheck_iff`,
`ADMG.idCheck_iff_general`, `ADMG.idcCheck_iff_general` and the other frozen statements
keep their names and statements. As in phase 1, the theorems that use A4 (the
embedding) are stated for `{V : Type}`.

Sizes: S is up to about 150 lines of Lean, M is 150 to 400, and L is more than 400.

---

## 1. Overlapping `X`, `Y` and `W`

### What is true, and what was checked

The question is which disjointness hypotheses of A6 and A7 can be dropped:

* `hXY` in `idCheck_iff_general`;
* `hYX`, `hYW` and `hXW` in `idcCheck_iff_general`.

**The definitions reduce.**

* *ID.* `Identifiable G α O X Y` compares
  `(doModel M X (t|X)).marginal Y (t|Y)` for `t : Assignment (Y ∪ X)`. In
  `doModel M X x` the vertices of `X` are point masses at `x`
  (`DoCalculus.doModel_marginal_self`), and the values of `t` on `X ∩ Y` are those of
  `t|X`. So the `Y`-marginal at `t|Y` equals the `(Y \ X)`-marginal at `t|(Y \ X)`, and
  `Identifiable G α O X Y ↔ Identifiable G α O X (Y \ X)` for all value types. This is a
  short lemma.
* *IDC.* `Idc.IdentifiableCond G α O X Y Z W` depends on `Y` and `W` only through the
  two sets `Y ∪ Z ∪ (X ∪ W)` and `Z ∪ (X ∪ W)`. With `Y' = Y \ (X ∪ W)` and
  `W' = W \ X` both sets are unchanged. So `IdentifiableCond G α O X Y Z W` and
  `IdentifiableCond G α O X Y' Z W'` are the same proposition up to rewriting equal
  `Finset`s.

**The ID check agrees** (argument checked by hand, to be checked in Python in unit 1).

* `idCheck G U X Y = idCheck G U X (Y \ X)` for observed `X`. In `cutIn G X` a vertex of
  `X` has no parents, so its ancestors there are itself, and
  `ancIn (cutIn G X) univ Y = ancIn (cutIn G X) univ (Y \ X) ∪ (X ∩ Y)`.
* The loop of `idCheck` skips the vertices of `X`.
* The extra vertices of `X ∩ Y` never enter a c-closure `ccIn (cutIn G X) U S {y}`: they
  would need a latent parent in the cut graph, or would have to be latent.

**The IDC check does not agree for `Y ∩ X` or `Y ∩ W`** (verified, by `#eval` of
`Computable.idcCheckC` on a scratch file, not in the repository). Take the graph `ovG` on
`Fin 4`:

* vertices `u = 0` (latent), `x = 1`, `w = 2`, `y = 3`;
* edges `u → x`, `u → w`, `x → w`, `x → y`.

| query | `idcCheckC ovG {0} …` | the same query as |
|---|---|---|
| `P(y \| do x, w)`: `X = {x}`, `Y = {y}`, `W = {w}` | `true` | itself |
| `X = {x}`, `Y = {x, y}`, `W = {w}` | `false` | the first (`Y ∩ X = {x}`) |
| `X = {x}`, `Y = {w, y}`, `W = {w}` | `false` | the first (`Y ∩ W = {w}`) |
| `X = {x}`, `Y = {y}`, `W = {x, w}` | `true` | the first (`X ∩ W = {x}`) |

The reason is the rule-2 test `Idc.Movable`. It asks for the d-separation of `Y` and `w`
in `G_{X̄ ∪ M, w̲}`, and d-separation never separates a vertex from itself (`w ∈ Y`), nor
from a child (`x ∈ Y`, `x → w`), even when the vertex is in the conditioning set. So `w`
is not moved. The ID check then meets the bow `x → w`, `x ↔ w` and says no, although
`P(y | do x, w) = P(y | x)` is identifiable.

So `idcCheck` itself is not complete without `hYX` and `hYW`. Its completeness on
overlapping queries needs the query to be normalized first. The ID check needs no
normalization.

**`X ∩ W` (conjecture, to be checked in Python in unit 1).** I expect
`idcCheck G U X Y W = idcCheck G U X Y (W \ X)` when `Y` is disjoint from `X ∪ W`:

* a vertex `w ∈ X ∩ W` is isolated in `G_{X̄ ∪ M, w̲}`, so it is moved in round 1;
* it is in the conditioning set of every other test either way.

If the check finds a counterexample, `hXW` stays for the raw check, as `hYX` and `hYW` do.

### Which hypotheses go, and which stay

| theorem | goes | stays |
|---|---|---|
| ID (`idCheck_iff_overlap`) | `hXY` | `hXO`, `hY` |
| IDC, normalized check (`idcCheckN_iff`) | `hYX`, `hYW`, `hXW` | `hXO`, `hY`, `hWO` |
| IDC, raw check (`idcCheck_iff_overlapXW`) | `hXW` (if unit 1 confirms) | `hXO`, `hY`, `hWO`, `hYX`, `hYW` (counterexample `ovG`) |

The observation hypotheses stay:

* **`hY`.** For a latent root `u` and `Y = {u}`, the loop of `idCheck` is empty, so the
  check says yes. But `P(u | do x)` is not determined by the observed law: two models
  can differ in `P(u)` and both ignore `u`. Worked by hand.
* **`hXO` and `hWO`.** An intervention on, or conditioning on, a latent is outside what
  the definitions are about. Nothing is claimed.

### Definitions

```lean
/-- The IDC check on the normalized query: `Y` without `X ∪ W`, `W` without `X`. -/
noncomputable def idcCheckN (G : DAG V) (U X Y W : Finset V) : Bool :=
  Idc.idcCheck G U X (Y \ (X ∪ W)) (W \ X)
```

`Computable.idcCheckC` gives the same on the normalized sets, so `decide` evaluates it;
no new computable definition is needed.

### Target theorems (`PearlDoCalculus/ADMG/Overlap.lean`, namespace `PearlDoCalculus.ADMG`)

```lean
theorem identifiable_sdiff_iff {α : V → Type*} (G : DAG V) (O X Y : Finset V) :
    Identifiable G α O X Y ↔ Identifiable G α O X (Y \ X)

theorem idCheck_sdiff (G : DAG V) (U X Y : Finset V) (hXO : X ⊆ Uᶜ) :
    idCheck G U X Y = idCheck G U X (Y \ X)

/-- A6 without `hXY`. -/
theorem idCheck_iff_overlap (G : DAG V) (U X Y : Finset V) (hXO : X ⊆ Uᶜ) (hY : Y ⊆ Uᶜ) :
    idCheck G U X Y = true ↔
      ∀ (α : V → Type) [∀ v, Nonempty (α v)], Identifiable G α Uᶜ X Y

theorem identifiableCond_congr {α : V → Type*} {G : DAG V} {O X Y Y' Z W W' : Finset V}
    (h₁ : Y ∪ Z ∪ (X ∪ W) = Y' ∪ Z ∪ (X ∪ W')) (h₂ : Z ∪ (X ∪ W) = Z ∪ (X ∪ W')) :
    Idc.IdentifiableCond G α O X Y Z W ↔ Idc.IdentifiableCond G α O X Y' Z W'

/-- A7 without any disjointness, for the normalized check. -/
theorem idcCheckN_iff (G : DAG V) (U X Y W : Finset V) (hXO : X ⊆ Uᶜ) (hY : Y ⊆ Uᶜ)
    (hWO : W ⊆ Uᶜ) :
    idcCheckN G U X Y W = true ↔
      ∀ (α : V → Type) [∀ v, Nonempty (α v)], Idc.IdentifiableCond G α Uᶜ X Y ∅ W

theorem idcCheckN_eq (G : DAG V) (U X Y W : Finset V) (hYX : Disjoint Y X)
    (hYW : Disjoint Y W) (hXW : Disjoint X W) :
    idcCheckN G U X Y W = Idc.idcCheck G U X Y W

/-- If unit 1 confirms it: the raw check ignores `X ∩ W`. -/
theorem idcCheck_sdiff_X (G : DAG V) (U X Y W : Finset V) (hXO : X ⊆ Uᶜ) (hWO : W ⊆ Uᶜ)
    (hYX : Disjoint Y X) (hYW : Disjoint Y W) :
    Idc.idcCheck G U X Y W = Idc.idcCheck G U X Y (W \ X)

/-- A7 without `hXW`, for the raw check (if unit 1 confirms `idcCheck_sdiff_X`). -/
theorem idcCheck_iff_overlapXW (G : DAG V) (U X Y W : Finset V) (hXO : X ⊆ Uᶜ)
    (hY : Y ⊆ Uᶜ) (hWO : W ⊆ Uᶜ) (hYX : Disjoint Y X) (hYW : Disjoint Y W) :
    Idc.idcCheck G U X Y W = true ↔
      ∀ (α : V → Type) [∀ v, Nonempty (α v)], Idc.IdentifiableCond G α Uᶜ X Y ∅ W

/-- The raw check is not complete without `hYX`: the query `P(x, y | do x, w)` on `ovG`. -/
theorem idcCheck_overlap_incomplete :
    Computable.idcCheckC ovG {0} {1} {1, 3} {2} = false ∧
      ∀ (α : Fin 4 → Type) [∀ v, Nonempty (α v)],
        Idc.IdentifiableCond ovG α ({0} : Finset (Fin 4))ᶜ {1} {1, 3} ∅ {2}
```

The two `iff` theorems are proved by rewriting both sides to the normalized query and
applying A6 and A7. Their `→` directions do not need A4, but the statements are given
for `V : Type`, like A6 and A7.

### Sanity theorems (`Examples/Overlap.lean`, by `decide`)

* `ovG`: the four values of the table above, and
  `idCheck ovG {0} {1} {1, 3} = idCheck ovG {0} {1} {3}` (both `true`),
  `idCheck ovG {0} {1} {1, 2} = idCheck ovG {0} {1} {2}` (both `false`).
* Textbook graphs: on the front-door graph `P(x, y | do x)` is identifiable and on the
  bow it is not (`idCheck` with `Y = {x, y}`).
* After unit 3: `idcCheck_overlap_incomplete`, from `idcCheckN_iff`.

### Risks, largest first

1. **The raw IDC check is incomplete on overlapping queries.** This is a finding, not a
   failure: the general IDC theorem is stated for `idcCheckN`. Question for the owner:
   should `lake exe idcheck` normalize the query? I propose that it does, and says so in
   its output.
2. **The `X ∩ W` conjecture may be false.** If unit 1 finds a counterexample,
   `idcCheck_sdiff_X` and `idcCheck_iff_overlapXW` are dropped, and `hXW` stays for the
   raw check.
3. **Assignments over equal but syntactically different sets.** For example,
   `Assignment (Y ∪ X)` and `Assignment ((Y \ X) ∪ X)`. The plan is to state the two
   reductions through a general lemma over a set equation (`h₁`, `h₂` above), proved by
   `subst` on a generalized set, as in the existing `restrict` lemmas.
4. **The point-mass computation for `identifiable_sdiff_iff`.** It rests on
   `doModel_marginal_self` and the restriction lemmas of `CausalModel`; expected M.

---

## 2. Completeness of m-separation

### Definitions

None. `ADMG.MSep` and `ADMG.MSepSet` (by walks), `ADMG.proj`, `ADMG.obsSet` and
`ADMG.canon` exist from phase 1.

### Target theorems (`PearlDoCalculus/ADMG/MSepComplete.lean`)

The ADMG version of `Completeness.dsepSet_iff`. A3 (`dsep_iff_msep_proj`, with
`DAG.dsepPath_iff_dsep`) turns m-separation in the projection into d-separation in `G`,
and `dsepSet_iff` does the rest.

```lean
/-- m-separation in the projection is exactly the conditional independence of all models
on `G`, for observed sets. -/
theorem msepSet_proj_iff (G : DAG V) (U Z X Y : Finset V) (hZ : Z ⊆ Uᶜ) (hX : X ⊆ Uᶜ)
    (hY : Y ⊆ Uᶜ) (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z) (hXY : Disjoint X Y) :
    (proj G U).MSepSet (obsSet U Z) (obsSet U X) (obsSet U Y) ↔
      ∀ (k : ℕ) (M : G.CausalModel fun _ => Fin (k + 1) → Bool), M.CondIndep X Y Z

/-- Soundness for every choice of value types. -/
theorem condIndep_of_msepSet_proj {α : V → Type*} (G : DAG V) (U Z X Y : Finset V)
    (hZ : Z ⊆ Uᶜ) (hX : X ⊆ Uᶜ) (hY : Y ⊆ Uᶜ) (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z)
    (h : (proj G U).MSepSet (obsSet U Z) (obsSet U X) (obsSet U Y))
    (M : G.CausalModel α) : M.CondIndep X Y Z

/-- The intrinsic form: an ADMG through its canonical DAG (A2). -/
theorem msepSet_iff {O : Type*} [DecidableEq O] [Fintype O] (A : ADMG O)
    (Z X Y : Finset O) (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z) (hXY : Disjoint X Y) :
    A.MSepSet Z X Y ↔
      ∀ (k : ℕ) (M : (canon A).CausalModel fun _ => Fin (k + 1) → Bool),
        M.CondIndep (X.map ⟨Sum.inl, Sum.inl_injective⟩) (Y.map ⟨Sum.inl, Sum.inl_injective⟩)
          (Z.map ⟨Sum.inl, Sum.inl_injective⟩)
```

**Value types of the countermodels.** They are those of `dsepSet_iff`: every vertex,
latents included, takes values in `Fin (k + 1) → Bool` (bit vectors of length `k + 1`),
with `k` depending on the query. The proof of `dsepSet_iff` needs several bits per vertex
to carry an open path. The theorems do not claim that `Bool` (`k = 0`) suffices.

### Sanity theorems (`Examples/ADMG.lean`)

The S-3 instances of phase 1, turned into statements about models:

* in `colLatG`, `0 ⊥ 1` holds in every model (m-separated);
* `0 ⊥ 1 | 3` fails in some model with bit-vector values (not m-separated);
* the same pattern on `chainLatG`, and on the bow ADMG `x → y`, `x ↔ y`, where `x` and
  `y` are dependent in some model.

### Risks, largest first

1. **Moving between `Finset V` and `Finset {v // v ∉ U}`** (`obsSet`), and between `O`
   and `O ⊕ (O × O)` for the canonical form. Small, with the map lemmas of
   `ADMG/MSep` (`msep_map_iff`).
2. **Path-based and walk-based d-separation.** `DSeparatedSet` is path-based and
   `dsep_iff_msep_proj` is walk-based; `DAG.dsepPath_iff_dsep` connects them. No risk
   beyond bookkeeping.

---

## 3. The Verma converse

### The claim

The Verma graph `vG` (`Verma.lean`): `u = 0` latent, `a = 1`, `b = 2`, `c = 3`, `d = 4`,
with edges `a → b → c → d`, `u → b`, `u → d`. Its ADMG is
`a → b → c → d`, `b ↔ d`.

`Verma.verma_constraint` (frozen) says that in every model on `vG` with positive `P`,
`Σ_b P(a,b,c,d) P(a,b) / (P(a,b,c) P(a))` does not depend on `a`.

The converse: there is a positive law on `(a, b, c, d)` that satisfies every conditional
independence the Verma ADMG implies, yet violates the constraint. So the constraint is
not a consequence of the independences, and no model on `vG` produces this law.

**The law.** Let `vG'` be `vG` with the extra edge `a → d`, and `M'` a model on `vG'`
with Boolean values:

* `a`, `b`, `c` are fair coins that ignore their parents;
* `d` equals `a` with probability `3/4` and ignores its other parents;
* `u` has any distribution.

Then `P(a,b,c,d) = 1/8 · q(d | a)` with `q(d | a) = 3/4` if `d = a` and `1/4`
otherwise, and the Verma sum is `Σ_b q(d | a) · 1/2 = q(d | a)`. For `d = 0` it is `3/4`
when `a = 0` and `1/4` when `a = 1`.

### "Every independence the graph implies"

This is defined by m-separation of disjoint observed sets in the Verma ADMG
`proj vG {0}`. By item 2 (`msepSet_proj_iff`) these are exactly the conditional
independences that hold in every model on `vG` (with bit-vector values). So the
definition is not arbitrary.

```lean
namespace VermaConverse

/-- The Verma graph with the extra edge `a → d`. -/
def vG' : DAG (Fin 5) where
  edge u v := Verma.vG.edge u v ∨ (u = 1 ∧ v = 4)
  decEdge := …
  rank v := v.val
  rank_strict_mono := …

/-- The conditional independences the Verma ADMG implies: m-separations of disjoint sets
of observed vertices. -/
def Implied (X Y Z : Finset (Fin 5)) : Prop :=
  X ⊆ {0}ᶜ ∧ Y ⊆ {0}ᶜ ∧ Z ⊆ {0}ᶜ ∧ Disjoint X Z ∧ Disjoint Y Z ∧ Disjoint X Y ∧
    (ADMG.proj Verma.vG {0}).MSepSet (ADMG.obsSet {0} Z) (ADMG.obsSet {0} X)
      (ADMG.obsSet {0} Y)

/-- The Verma functional of a law on the observed vertices: the formula of
`Verma.vermaF`, with the marginals taken from `P`. -/
noncomputable def vermaL (P : PMF (Assignment (α := fun _ : Fin 5 => Bool)
    ({0} : Finset (Fin 5))ᶜ)) (a : Assignment (α := fun _ : Fin 5 => Bool)
    ({0} : Finset (Fin 5))ᶜ) : ENNReal := …
```

### Target theorems (`PearlDoCalculus/VermaConverse.lean`)

```lean
/-- **The list is complete**: between two observed vertices the only m-separation is
`a ⊥ c | b`. -/
theorem implied_pair_iff (x y : Fin 5) (Z : Finset (Fin 5)) (hx : x ≠ 0) (hy : y ≠ 0)
    (hZ : Z ⊆ {0}ᶜ) (hxZ : x ∉ Z) (hyZ : y ∉ Z) :
    Implied {x} {y} Z ↔ (({x, y} : Finset (Fin 5)) = {1, 3} ∧ Z = {2})

/-- `vermaF` depends on the model only through its observed law. -/
theorem vermaF_eq_vermaL (M : Verma.vG.CausalModel fun _ => Bool) :
    Verma.vermaF M = vermaL (M.marginal ({0} : Finset (Fin 5))ᶜ)

/-- **The Verma converse.** A positive law, the observed law of a model on `vG'`, that
satisfies every independence the Verma ADMG implies, violates the Verma constraint, and
so is the observed law of no model on the Verma graph. -/
theorem verma_converse :
    ∃ M' : vG'.CausalModel (fun _ => Bool),
      (∀ b, M'.marginal ({0} : Finset (Fin 5))ᶜ b ≠ 0) ∧
      (∀ X Y Z, Implied X Y Z → M'.CondIndep X Y Z) ∧
      (∃ a a' : Assignment (α := fun _ : Fin 5 => Bool) ({0} : Finset (Fin 5))ᶜ,
        a ⟨3, by decide⟩ = a' ⟨3, by decide⟩ ∧ a ⟨4, by decide⟩ = a' ⟨4, by decide⟩ ∧
        ∑' x' : Assignment (α := fun _ : Fin 5 => Bool)
            (({0, 2, 4} ∩ ({0, 4} : Finset (Fin 5))ᶜ) \ {0}),
            vermaL (M'.marginal {0}ᶜ) (updX {0} _ a x') ≠
          ∑' x' : Assignment (α := fun _ : Fin 5 => Bool)
            (({0, 2, 4} ∩ ({0, 4} : Finset (Fin 5))ᶜ) \ {0}),
            vermaL (M'.marginal {0}ᶜ) (updX {0} _ a' x')) ∧
      ∀ M : Verma.vG.CausalModel (fun _ => Bool),
        M.marginal ({0} : Finset (Fin 5))ᶜ ≠ M'.marginal ({0} : Finset (Fin 5))ᶜ
```

**The proof.**

* **The independences, without arithmetic.** By `implied_pair_iff`, an implied
  independence with `X` and `Y` nonempty is `{a} ⊥ {c} | {b}` or its mirror. Since
  `MSepSet` is pairwise, every implied triple is a d-separation of `vG'`; this is checked
  by `decide` on the two pairs, and is vacuous when `X` or `Y` is empty.
  `SetSound.dsep_sound_set` on `M'` then gives `CondIndep`.
* **Positivity.** All kernels are positive.
* **The violation.** Compute four marginals of `M'` explicitly.
* **The last conjunct.** If `M` had the same observed law, `vermaF_eq_vermaL` and
  `verma_constraint` would make the two sums equal.

**Optional strengthening (unit 7).** The same with the latent `u` of any nonempty finite
type `β`, all observed vertices `Bool`. This rules out that a larger latent could produce
the law. It needs value types `vα β : Fin 5 → Type` with `vα β 0 = β`, and a
transport of `Assignment {0}ᶜ` between `vα β` and `fun _ => Bool`. The constraint itself
holds for any value types, so only this bookkeeping is new.

### Sanity theorems

* `implied_pair_iff` is itself the textbook list: the only independence of the Verma
  graph is `a ⊥ c | b` (Verma and Pearl 1990; Tian and Pearl 2002 on testable
  implications; from memory, not rechecked in the sources for this note).
* `vG'` keeps it: `DSeparatedSet vG' {2} {1} {3}` by `decide`.
* A model on `vG` itself, with the same kernels except that `d` ignores `a`, satisfies
  the constraint (by `verma_constraint`), and its sums are equal by computation. This
  checks the arithmetic against the theorem.

### Risks, largest first

1. **The arithmetic, in the type of `Verma.verma_constraint`.** Marginals are `PMF`s, so
   values are in `ENNReal`, and `vermaF` divides. Plan:
   * build every kernel from `PMF.bernoulli` (parameters in `ℝ≥0`), so every value is the
     coercion of an `ℝ≥0`;
   * compute `M'.marginal {0}ᶜ` as `1/8 · q(d | a)`. The latent `u` is summed out, since
     no kernel reads it: `fullJoint_apply_prod`, then a sum over `u` equal to `1`;
   * get the marginals on `{a,b}`, `{a,b,c}` and `{a}` from it by `marginal_restrict`
     and finite sums;
   * push everything to `ℝ≥0` (`ENNReal.coe_mul`, `coe_add`, `coe_div` with nonzero
     denominators) and close with `norm_num`.

   The division is only by positive dyadic numbers. Estimated L. Fallback: avoid
   division by comparing `P(a,b,c,d) P(a,b)` with `P(a,b,c) P(a)` cross-multiplied, and
   use `vermaF_eq_Q` on the side of `M`.
2. **The cost of `decide` for the list.** Deciding m-separation through the canonical
   DAG took about 4 s per instance in S-3 (the canonical DAG of a 5-vertex ADMG has 30
   vertices). Instead, `implied_pair_iff` goes through A3 to d-separation in `vG` itself
   (5 vertices), decided by Bayes-ball (`Computable.dsepSetB_iff`). That is at most 12
   ordered pairs × 4 sets `Z` = 48 instances (192 if `Z` ranges over all observed
   subsets before the side conditions).
   * First measure one instance.
   * If the total is over a minute, split by pair into 12 theorems, or 6 using
     symmetry.
   * If it is still too slow, use the short argument. Adjacent pairs (`a–b`, `b–c`,
     `c–d`) and `b–d` (through `u`, never in `Z`) are never separated. `a–d` is open
     through `a → b → c → d` unless `b` or `c` is in `Z`, and through
     `a → b ← u → d` when `b` or its descendant `c` is in `Z`. `a–c` is open for
     `Z = ∅`, `{d}` (along `a → b → c`) and `{b, d}` (along `a → b ← u → d ← c`). That
     is seven explicit open walks, and one separation by `decide`.
3. **Dependent value types for the optional strengthening.** `vα β v` reduces to `Bool`
   only for literal `v`. Hence the transport map; kept out of the main theorem.
4. **What "implied" covers.** Only conditional independences of disjoint observed sets.
   Functional constraints such as Verma's own are deliberately excluded: they are what
   the theorem separates from the independences.

---

## 4. Binary variables: literature note

**Question.** Does a no from the ID check imply non-identifiability already when every
variable is binary (`α = fun _ => Bool`)?

### What the sources say

Verified, read in the source. Both PDFs were fetched, their compressed text streams
were decompressed, and the passages read.

* **Shpitser and Pearl, "Identification of Joint Interventional Distributions in
  Recursive Semi-Markovian Causal Models", AAAI 2006** (UCLA technical report R-327),
  Appendix.
  * Proof of Theorem 3 (C-trees): "All variables in U ∪ V are binary. All exogenous
    variables are distributed uniformly. All endogenous variables except Y are set to
    the bit parity of the values of their parents."
  * Proof of Theorem 4 (hedges): "We will consider counterexamples with the induced graph
    H = De(F)_G ∩ An(Y)_{G_x̄}. Without loss of generality, assume H is a forest. … As
    before, we have two models with binary nodes."
* **Shpitser and Pearl, "Complete Identification Methods for the Causal Hierarchy",
  JMLR 9 (2008)**, Appendix.
  * Proof of the C-tree theorem: "We can assume without loss of generality that each
    unobservable U in G has exactly two observable children. We construct two models
    with binary nodes."
  * Proof of Theorem 17 (hedges): "As before, we assume each U has two observable
    children. We construct two models with binary nodes."
  * Positivity, p. 1968: "we 'soften' our two models with new unobservable binary U_R
    for every R ∈ R which assumes value 1 with very small probability p".
  * Extension to the rest of `An(Y)`: "Without loss of generality, assume every node in
    I has at most one child. Let each node I in I be equal to the bit parity of its
    parents. Moreover, each I has an exogenous parent U_I …"

Not verified:

* Huang and Valtorta, "Pearl's Calculus of Intervention Is Complete", UAI 2006: only the
  abstract was read, which says nothing about cardinality. The text extracted from the
  PDF had no passage on it, but the extraction was partial.
* Tian and Pearl, "A General Identification Condition for Causal Effects", AAAI 2002:
  not read (the URL tried returned 404).
* Work on margins of discrete Bayesian networks with latents of bounded cardinality
  (R. J. Evans, for example "Graphs for margins of Bayesian networks", Scand. J. Stat.
  2016, and "Margins of discrete Bayesian networks", Ann. Statist. 2018): from memory,
  not read for this note; whether it treats identification is a guess.
* Meek, "Strong completeness and faithfulness in Bayesian networks", UAI 1995 (whether
  d-separation is complete already for binary variables): from memory, not verified.

### What this means

My reading, a guess and not a statement in a source:

* **The published claim.** Hedge counterexamples with binary variables, in the
  semi-Markovian setting, where every latent is one bidirected arc with exactly two
  observed children. The claim rests on two reductions "without loss of generality":
  each latent has exactly two observable children, and the relevant graph is a forest.
* **The forest reduction looks sound with binary values.** A model on a subgraph with
  fewer edges is a model on the whole graph, whose kernels ignore some parents, with the
  same value types.
* **The two-children reduction is where binary may fail** for this library's setting
  (DAGs with latents). A latent with three observed children gives three bidirected
  arcs. If the C-forest's spanning tree uses two of them, the latent is counted an odd
  number of times in the parity, and cannot be split without giving it two bits.
* **So the question splits into two cases.**
  * *Every latent a root with two children*, as in the canonical DAG `canon A` of an
    ADMG: the sources claim binary models suffice; not checked in Lean.
  * *General DAGs with latents*: open as far as this note knows. Likely binary observed
    variables with larger latent types suffice; all-binary is unknown.
* **This library's own countermodels are not binary.** `Hedge.PM.Val2 U v` is a bit
  vector times `ZMod 2` at every vertex, and `dsepSet_iff` uses `Fin (k + 1) → Bool`.
* **One binary result exists already.** `CFactor.tian_iff` (frozen) is stated for
  `fun _ => Bool`, for a single `x`, `Y` all other observed vertices, and latent roots.

### Recommendation

**Defer.** A Lean proof would redo the hedge construction (`Hedge/ParityModels`,
`Hedge/Product`) with one bit per vertex, and formalize the two reductions. The second
of them is open for latents with three or more children. That is a phase of its own, L
or more, best after phase 3. Phase 2 keeps only this note, and the roadmap records the
question as deferred.

---

## Units

| unit | content | size | tag |
|---|---|---|---|
| 1 | Item 1 sanity: `verification/overlap_checks.py`, exhaustive on graphs with at most 5 vertices. It checks `idCheck(Y) = idCheck(Y \ X)` and the `X ∩ W` conjecture, and counts the raw-IDC disagreements for `Y ∩ X` and `Y ∩ W`. Then `Examples/Overlap.lean` with `ovG` and the textbook overlaps, by `decide`. Stop and report if the `X ∩ W` conjecture fails. | S | v4.311 |
| 2 | `ADMG/Overlap`, ID: `identifiable_sdiff_iff`, `idCheck_sdiff`, `idCheck_iff_overlap` | M | v4.312 |
| 3 | `ADMG/Overlap`, IDC: `identifiableCond_congr`, `idcCheckN`, `idcCheckN_iff`, `idcCheckN_eq`, `idcCheck_sdiff_X` and `idcCheck_iff_overlapXW` (if unit 1 confirms), `idcCheck_overlap_incomplete`; the tool normalizes the query, if the owner agrees | M | v4.313 |
| 4 | `ADMG/MSepComplete`: `msepSet_proj_iff`, `condIndep_of_msepSet_proj`, `msepSet_iff`; S-3 instances as statements about models | S | v4.314 |
| 5 | `VermaConverse`, part 1: `vG'`, `Implied`, `implied_pair_iff` (measure `decide` first), `vG'` keeps `a ⊥ c \| b` | S–M | v4.315 |
| 6 | `VermaConverse`, part 2: `vermaL`, `vermaF_eq_vermaL`, the model `M'`, its marginals, `verma_converse` | L | v4.316 |
| 7 | Optional: the converse with a latent of any finite type | M | v4.317 |
| 8 | Docs (HANDOFF, README, `results.md`, roadmap), and the freeze files prepared for the owner; stop | S | v4.318 |

Each unit is one commit and one tag after `CHECK OK` and `PHASES OK`.

## Freeze plan

At the end of the phase, `verification/phases.txt` gets a line

```
phase2   v4.3NN     verification/StatementsPhase2.lean   verification/statements_phase2.txt
```

where `v4.3NN` is the tag of the freezing commit. `StatementsPhase2.lean` prints the
following, so that a change to any of them shows as a difference:

* the definitions the new statements depend on and that are not frozen yet:
  * `ADMG.ADMG`, `ADMG.MWalk`, `ADMG.pass`, `ADMG.blocksAt`, `ADMG.blockedAux`,
    `ADMG.MSep`, `ADMG.MSepSet`;
  * `ADMG.latEdge`, `ADMG.latReach`, `ADMG.proj`, `ADMG.obsSet`, `ADMG.canon`;
  * `ADMG.idcCheckN`, `VermaConverse.vG'`, `VermaConverse.Implied`,
    `VermaConverse.vermaL`;
* the statements: `idCheck_iff_overlap`, `identifiable_sdiff_iff`, `idCheck_sdiff`,
  `identifiableCond_congr`, `idcCheckN_iff`, `idcCheckN_eq`, `idcCheck_iff_overlapXW`
  (if proved), `idcCheck_overlap_incomplete`, `msepSet_proj_iff`,
  `condIndep_of_msepSet_proj`, `msepSet_iff`, `implied_pair_iff`, `vermaF_eq_vermaL`,
  `verma_converse` (and the optional strengthening, if proved);
* their axioms.

Who writes what, as `CLAUDE.md` now requires:

* `phases.txt` and the phase files are the owner's. Unit 8 proposes the Lean file's
  content in this note, or, with the owner's go-ahead, writes `StatementsPhase2.lean`
  and the manifest line.
* The owner runs `scripts/check_phases.sh --baseline phase2`.
* The freezing commit is tagged, and `check_phases.sh` is run again after the tag.

## Questions for the owner

1. Approve the normalized check `idcCheckN` as the form of A7 without disjointness, and
   the counterexample `ovG` as the reason the raw check keeps `hYX` and `hYW`?
2. Should `lake exe idcheck` normalize overlapping queries (unit 3)?
3. Unit 7 (latent of any type in the Verma converse): in phase 2, or skip?
4. Defer the binary question (item 4) to a later phase, as recommended?

## Decisions

The owner's answers, 3 December 2026:

1. `idcCheckN` is the form of A7 without disjointness, and `ovG` is the reason the raw
   check keeps `hYX` and `hYW`.
2. `lake exe idcheck` normalizes overlapping queries, and says in its output that it did
   and what the normalized query is.
3. Unit 7 is part of phase 2, and the version with a latent of any type is the main
   statement of the Verma converse, since that is what the literature means; the `Bool`
   version stays as a lemma.
4. The binary question is deferred; the analysis of the two reductions is recorded in
   `docs/roadmap.md`.

The units run without a stop, unless a check finds a counterexample or something needs the
owner's decision; the phase stops before the freeze, so that the owner runs the baseline.

## Progress

* `v4.311`: unit 1. `verification/overlap_checks.py` (output `overlap_checks_output.txt`):
  on every DAG with at most 4 vertices and latent sets of at most 2 vertices (latents may
  have parents), and on 108 random DAGs with 5 and 6 vertices, every query. Claim A, the
  ID check for `Y` and `Y \ X`: 89 000 queries, no counterexample. Claim B, the IDC check
  for `W` and `W \ X` when `Y` misses `X ∪ W` (the conjecture of item 1): 141 000 queries,
  no counterexample, so `idcCheck_sdiff_X` and `idcCheck_iff_overlapXW` stay in the plan.
  When `Y` meets `X ∪ W`, the raw check differs from the normalized one on 6 292 of
  1.7 million queries, always raw no and normalized yes. The smallest instance has three
  vertices: `u → x`, `u → w`, `x → w`, the query `P(w | do x, w)`. The Lean comparison: 36
  instances, 30 of them overlapping, the same answers. `Examples/Overlap`: `ovG` and the
  textbook overlaps by `decide`.
* `v4.312`: unit 2, `ADMG/Overlap`: `marginal_doModel_sdiff` (from
  `doModel_marginal_self`: a full assignment of positive probability under `do(X = x)`
  agrees with `x` on `X`), `identifiable_sdiff_iff`, `idCheck_sdiff` (the extra vertices
  `X ∩ Y` of the ancestral set never enter a c-closure), and `idCheck_iff_overlap`.
* `v4.313`: unit 3, the IDC part of `ADMG/Overlap`. `identifiableCond_congr` goes through
  `CondOn`, the definition with the two compared sets as parameters, so the set equations
  are used by `subst`. `idcCheck_sdiff_X` needs only `Disjoint Y X`: a vertex of `X ∩ W`
  has no edges in `G_{X̄ ∪ M, w̲}` (`movable_of_mem_X`), so it moves in the first round;
  from then on a round on `W` is a round on `W \ X` plus `W ∩ X` (`moveRound_sdiff`), and
  the run on `W \ X` has reached its fixed point by round `|W|`. `idcCheckN_iff`,
  `idcCheckN_eq`, `idcCheck_iff_overlapXW`; `Examples.Overlap.idcCheck_overlap_incomplete`.
  `lake exe idcheck` normalizes an overlapping query and prints `normalized: P(…)` before
  the answer; a query with `Y ⊆ X ∪ W` is reported as trivial.
* `v4.314`: unit 4, `ADMG/MSepComplete`: `msepSet_proj_iff_dsepSet` (A3 for sets),
  `msepSet_proj_iff`, `condIndep_of_msepSet_proj`, `msepSet_iff_dsepSet` (A2 for sets),
  `msepSet_iff`. The sanity theorems are in `Examples/ADMG`: `colLat_condIndep`,
  `chainLat_dependent`, and on the ADMGs `bowA` (`x → y`, `x ↔ y`) and `arcA`
  (`a ↔ c ← b`), `bowA_dependent` and `arcA_condIndep`, whose m-separations are decided
  by `decide` through A2.
* `v4.315`: unit 5, `VermaConverse` part 1: `vG'`, `Implied`, `implied_pair_iff`,
  `vG'_sep`, and `implied_dsep` (every implied independence is a d-separation of `vG'`).
  The cost of `decide` was measured first: the whole list, all pairs and all sets `Z`
  (`dsepB_pairs`, on the Bool check `Computable.dsepB` of `vG`), takes about 7 s with
  `decide +kernel` once `synthInstance.maxSize` is raised for the `Decidable` instance; no
  split and no fallback were needed.
* `v4.316`: unit 6, `VermaConverse` part 2: `vermaL`, `vermaF_eq_vermaL`, `vG'_identify`
  and `vermaL_eq_Q` (the proof of `verma_identify` replayed on `vG'`, whose extra edge
  changes none of the ancestral sets), the model `M'`, `Q_M'`, `vermaSum_M'` (the Verma sum
  is `q(d | a)`), the check `vermaSum_M0` on `vG`, and `verma_converse_bool`. The kernels are
  `PMF.ofFintype` with values `2⁻¹`, `3/4`, `1/4` in `ENNReal` rather than
  `PMF.bernoulli`: no coercions from `ℝ≥0` were needed, and `3/4 ≠ 1/4` is checked through
  `ENNReal.toReal`. Going through `Q` avoided computing the four marginals.
* `v4.317`: unit 7, the main statement `verma_converse` for a latent of any type `β`
  (the owner's decision; finite, since a model carries `Fintype` instances): value types
  `vα β`, the transport `castE` (`Equiv.piCongrRight` of `Equiv.cast`), and `obsLaw M`.
  The Boolean proof was split into `vermaSum_M'_ne`, `M'_condIndep` and `M'_not_vG` (any
  value types with a bijection to Boolean assignments), which both theorems use;
  destructuring `verma_converse_bool` instead made Lean unfold `M'` and time out. The file
  sets `backward.proofsInPublic`, so the `by decide` proofs in the statements print
  inline, as in `Verma.lean`.
* `v4.318`: unit 8, closing: the axioms of the phase-2 results in
  `verification/AxiomCheck.lean` (24 lines, all standard; 136 in
  `axiom_check_output.txt`), the roadmap, HANDOFF and README, and the freeze proposal
  below. The phase stops here, before the freeze.

## Freeze proposal (v4.318)

The proposed `verification/StatementsPhase2.lean` is below. It was run with
`lake env lean` at v4.318: 308 lines of output, no errors, and all 22 `#print axioms`
lines standard. Compared with the plan above it adds:

* the definitions `ADMG.Reaches` (used by `pass`), `ADMG.latEdge`, `ADMG.canonEdge`;
* `Computable.moveRoundC`, `movedSetC`, `idcCheckC` and the statement `idcCheckC_eq`,
  since `idcCheck_overlap_incomplete` is stated with `idcCheckC`;
* `Examples.Overlap.ovG`, and `VermaConverse.vα`, `castE` and `obsLaw`, on which the
  main statement of the Verma converse depends;
* the statements `marginal_doModel_sdiff`, `idcCheck_sdiff_X`, `msepSet_proj_iff_dsepSet`,
  `msepSet_iff_dsepSet` (A3 and A2 for sets), `implied_dsep`, `vermaL_eq_Q` and
  `verma_converse_bool`.

`blockedAux` is printed by its defining equation (`#check @….eq_def`), as `DoFree` and
`vars` are in phase 1, because `#print` shows its structural recursion as `brecOn`.

**Decisions for the owner.**

1. **Who writes the files.** With the owner's go-ahead, the next step writes this file to
   `verification/StatementsPhase2.lean` and appends the manifest line

   ```
   phase2   v4.319     verification/StatementsPhase2.lean   verification/statements_phase2.txt
   ```

   in one commit tagged `v4.319`. The owner then runs
   `scripts/check_phases.sh --baseline phase2`. Or the owner writes both files.
2. **Auxiliary proof names.** Three definition bodies print the names of their lifted
   proofs: `Examples.Overlap.ovG._proof_1` and `VermaConverse.vG'._proof_2`
   (`rank_strict_mono`), and `VermaConverse.vermaL._proof_1` to `_proof_4` (the subset
   proofs of the restrictions). The names are numbered within each declaration, so they
   change only when the declaration does. If the owner prefers a reference without them,
   `set_option pp.proofs false` prints them as `⋯`; the phase-1 reference has none,
   because its definitions have no such proofs. (Corrected in v4.319: `pp.proofs false`
   is Lean's default and hides only compound proofs; lifted proofs print by name whatever
   the option, and no option turns the lifting off for definitions.)

```lean
/-
The frozen statements of phase 2 (v4.311–v4.317): queries whose sets overlap, the
completeness of m-separation, and the converse of the Verma constraint.
`scripts/check_phases.sh` runs this file and compares its output with
`verification/statements_phase2.txt` (see `verification/phases.txt`). No later step may
change any line of that output; only the owner changes this file and the reference.

The definitions printed are those the statements depend on and that
`verification/PublicStatements.lean` and `verification/StatementsPhase1.lean` do not
already freeze. The `#print axioms` lines freeze the axioms as well.
-/
import PearlDoCalculus

set_option pp.fullNames true

/-! ## Definitions -/

-- ADMGs, m-separation, the latent projection and the canonical DAG (phase 1, used here)
#print PearlDoCalculus.ADMG
#print PearlDoCalculus.ADMG.Reaches
#print PearlDoCalculus.ADMG.MWalk
#print PearlDoCalculus.ADMG.pass
#print PearlDoCalculus.ADMG.blocksAt
#check @PearlDoCalculus.ADMG.blockedAux.eq_def
#print PearlDoCalculus.ADMG.MSep
#print PearlDoCalculus.ADMG.MSepSet
#print PearlDoCalculus.ADMG.latEdge
#print PearlDoCalculus.ADMG.latReach
#print PearlDoCalculus.ADMG.proj
#print PearlDoCalculus.ADMG.obsSet
#print PearlDoCalculus.ADMG.canonEdge
#print PearlDoCalculus.ADMG.canon
-- the computed IDC check (in `idcCheck_overlap_incomplete`)
#print Computable.moveRoundC
#print Computable.movedSetC
#print Computable.idcCheckC
-- new in phase 2
#print PearlDoCalculus.ADMG.idcCheckN
#print Examples.Overlap.ovG
#print VermaConverse.vG'
#print VermaConverse.Implied
#print VermaConverse.vermaL
#print VermaConverse.vα
#print VermaConverse.castE
#print VermaConverse.obsLaw

/-! ## Statements -/

-- overlapping queries (v4.311–v4.313)
#check @Computable.idcCheckC_eq
#check @PearlDoCalculus.ADMG.marginal_doModel_sdiff
#check @PearlDoCalculus.ADMG.identifiable_sdiff_iff
#check @PearlDoCalculus.ADMG.idCheck_sdiff
#check @PearlDoCalculus.ADMG.idCheck_iff_overlap
#check @PearlDoCalculus.ADMG.identifiableCond_congr
#check @PearlDoCalculus.ADMG.idcCheck_sdiff_X
#check @PearlDoCalculus.ADMG.idcCheckN_iff
#check @PearlDoCalculus.ADMG.idcCheckN_eq
#check @PearlDoCalculus.ADMG.idcCheck_iff_overlapXW
#check @Examples.Overlap.idcCheck_overlap_incomplete

-- the completeness of m-separation (v4.314)
#check @PearlDoCalculus.ADMG.msepSet_proj_iff_dsepSet
#check @PearlDoCalculus.ADMG.msepSet_proj_iff
#check @PearlDoCalculus.ADMG.condIndep_of_msepSet_proj
#check @PearlDoCalculus.ADMG.msepSet_iff_dsepSet
#check @PearlDoCalculus.ADMG.msepSet_iff

-- the Verma converse (v4.315–v4.317)
#check @VermaConverse.implied_pair_iff
#check @VermaConverse.implied_dsep
#check @VermaConverse.vermaF_eq_vermaL
#check @VermaConverse.vermaL_eq_Q
#check @VermaConverse.verma_converse_bool
#check @VermaConverse.verma_converse

/-! ## Axioms -/

#print axioms Computable.idcCheckC_eq
#print axioms PearlDoCalculus.ADMG.marginal_doModel_sdiff
#print axioms PearlDoCalculus.ADMG.identifiable_sdiff_iff
#print axioms PearlDoCalculus.ADMG.idCheck_sdiff
#print axioms PearlDoCalculus.ADMG.idCheck_iff_overlap
#print axioms PearlDoCalculus.ADMG.identifiableCond_congr
#print axioms PearlDoCalculus.ADMG.idcCheck_sdiff_X
#print axioms PearlDoCalculus.ADMG.idcCheckN_iff
#print axioms PearlDoCalculus.ADMG.idcCheckN_eq
#print axioms PearlDoCalculus.ADMG.idcCheck_iff_overlapXW
#print axioms Examples.Overlap.idcCheck_overlap_incomplete
#print axioms PearlDoCalculus.ADMG.msepSet_proj_iff_dsepSet
#print axioms PearlDoCalculus.ADMG.msepSet_proj_iff
#print axioms PearlDoCalculus.ADMG.condIndep_of_msepSet_proj
#print axioms PearlDoCalculus.ADMG.msepSet_iff_dsepSet
#print axioms PearlDoCalculus.ADMG.msepSet_iff
#print axioms VermaConverse.implied_pair_iff
#print axioms VermaConverse.implied_dsep
#print axioms VermaConverse.vermaF_eq_vermaL
#print axioms VermaConverse.vermaL_eq_Q
#print axioms VermaConverse.verma_converse_bool
#print axioms VermaConverse.verma_converse
```
* `v4.319`: the freeze, as the owner decided: `verification/StatementsPhase2.lean` (the
  proposal with `set_option pp.proofs false`) and the line `phase2 v4.319` in
  `verification/phases.txt`; the owner ran the baseline. `backward.proofsInPublic` in
  `VermaConverse` is now set with `in` on `verma_converse` and `verma_converse_bool`
  only: without it their statements print proofs lifted from earlier declarations
  (`M'_not_vG._proof_1`, `qd._proof_1`), which `pp.proofs false` does not hide. The
  definition bodies of `ovG`, `vG'` and `vermaL` print their own lifted proofs by name
  (`abstractNestedProofs`, which no option turns off).
