# Design note: a computable identification check

*30 November 2026. Steps 1–3 of an owner-approved phase; step 4 is designed later with the
owner.*

## Goal

The library proves that the ID check `IdAlgo.idCheck` and the IDC check `Idc.idcCheck`
decide identifiability (`Hedge.idCheck_iff`, `Idc.idcCheck_iff`, and the triangles
`DoCalc.docalc_triangle`, `Idc.idc_triangle`). `idCheck` is a `Bool` that computes, but
`idcCheck` is `noncomputable`: its rounds of moves filter by `Idc.Movable`, a d-separation
statement, with classical decidability, because the project had no proved decidable
criterion for d-separation (`docs/design-idc.md`, design choice 2).

This phase makes both checks run on concrete graphs, with `#eval` and with `decide`, so
that a computed answer is a theorem about identifiability:

1. **d-separation is decidable.** Prove the converse of the Bayes-ball direction in
   `Soundness/BayesBall` (if the ball cannot reach `y`, then `x` and `y` are d-separated),
   and decide `SetSound.DSeparatedSet` by a computed reachability search, with a proof that
   it agrees.
2. **A computable IDC check.** Check that `IdAlgo.idCheck` runs with `#eval` on graphs over
   `Fin n`, and define `idcCheckC` with the computed instance, with a theorem
   `idcCheckC = idcCheck`, so every proved result about `idcCheck` applies to it.
3. **Examples.** `Examples/Computable.lean`: the bow, the front-door graph and Example C
   of `notes/tails-gap.md`, for both checks, by `decide`.
4. **A command-line tool** (not in this phase; designed with the owner).

Nothing proved changes: the public results and the frozen files stay as they are, no
constructor is added to `Derives`, and the new files are leaves of the import graph.

## Files and names

All new names are in the namespace `Computable`, in a new folder
`PearlDoCalculus/Computable/`, imported by the root file after `Idc/Complete`.

* `Computable/Reach.lean` (step 1). `reachSet r A`: the states that a decidable relation
  `r` reaches from a finite set `A` in a finite type, by iterating
  `A ↦ A ∪ {t | ∃ s ∈ A, r s t}` once per state. `mem_reachSet`:
  `t ∈ reachSet r A ↔ ∃ s ∈ A, ReflTransGen r s t`. The fixed point is
  `IdAlgo.iter_fix` with `T = univ`. `ancSet G Z`, the ancestors of `Z`, is the search
  along reversed edges (`mem_ancSet`).
* `Computable/DSep.lean` (step 1). The converse of Bayes-ball and the decision procedure
  (below): `bbReachable_of_not_blockedAux`, `dSeparated_of_not_bbReachable`,
  `dSeparated_iff_not_bbReachable`, `dSeparated_iff_ball`, `dsepB`, `dsepB_iff`,
  `dsepSetB`, `dsepSetB_iff`, and `Decidable` instances for `DAG.DSeparated`,
  `DAG.DSeparatedPath` and `SetSound.DSeparatedSet`.
* `Computable/Idc.lean` (step 2). `decMovable`, `moveRoundC`, `movedSetC`, `idcCheckC`,
  `idcCheckC_eq : idcCheckC G U X Y W = idcCheck G U X Y W`, and as examples of the
  transfer `idcCheckC_iff` and `idcCheckC_triangle`.
* `Examples/Computable.lean` (step 3).

## Step 1: the converse of Bayes-ball

The ball's state is a vertex with the direction it came from (`BallState`, `BallDir`), and
`bbNext` is one move. `Soundness/BayesBall` shows that every run traces a walk with no
blocking vertex (`not_blocked_of_bbReachable`). The converse is an induction on the walk:
a walk `p` from `m` to `t` with no blocking vertex, read with the incoming direction of
`d1`, is traced by the ball from `(m, d1)` to some state at `t`. Each of the four cases
(step `fwd` or `bwd`, coming from a parent or a child) is one move: a non-collider outside
`Z` lets the ball pass, an open collider (an ancestor of `Z`) bounces it.

**The start vertex.** In `Blocking.lean` the start of a walk is not interior, so it does
not block even when it lies in `Z`, while the ball treats its start as a vertex it passes
through. So the literal converse needs `x ∉ Z`:

```lean
theorem dSeparated_iff_not_bbReachable (hx : x ∉ Z) :
    G.DSeparated Z x y ↔ ∀ d1 d2, ¬ bbReachable G Z ⟨x, d1⟩ ⟨y, d2⟩
```

The checks call d-separation with sets that may meet `Z` (the equation `idcCheckC =
idcCheck` must hold for all inputs, not only those with the disjointness assumptions of the
theorems), so the decision procedure must not assume `x ∉ Z`. It starts the search one step
after `x`: in each child of `x` coming from a parent, and in each parent of `x` coming from
a child (`startSet G x`). Then, with no assumption,

```lean
theorem dSeparated_iff_ball :
    G.DSeparated Z x y ↔ x ≠ y ∧
      ∀ s ∈ startSet G x, ∀ d, ¬ ReflTransGen (bbNext G Z (ancSet G Z)) s ⟨y, d⟩
```

`x ≠ y` is needed because the empty walk is open.

**Computation.** `bbReachable` uses the ancestors of `Z` as a classically filtered set;
`bbReachable_iff` replaces it by `ancSet G Z`. `BallState V` gets a `Fintype` instance
through `V × BallDir`, and `bbNext` a `DecidableRel` instance by cases on the direction.
Then

```lean
def dsepB (G : DAG V) (Z : Finset V) (x y : V) : Bool :=
  decide (x ≠ y ∧ ∀ d, ⟨y, d⟩ ∉ reachSet (bbNext G Z (ancSet G Z)) (startSet G x))
theorem dsepB_iff : dsepB G Z x y = true ↔ G.DSeparated Z x y
theorem dsepSetB_iff : dsepSetB G Z X Y = true ↔ SetSound.DSeparatedSet G Z X Y
```

with `DAG.dsepPath_iff_dsep` for the path-based definition that `DSeparatedSet` uses. The
instances are `decidable_of_iff` from these. They live in `Computable/DSep`, which no
existing file imports, so no existing proof sees a second instance for these `Prop`s.

## Step 2: the computable IDC check

`IdAlgo.idCheck` is a `decide` over `Finset` operations on computable closures, so it runs
as it is; the step checks this with `#eval` on graphs over `Fin n` (`idG`, the bow, the
front-door graph, Example C). `Idc.moveRound` filters by `Movable` under `open Classical`.
`Computable/Idc` defines the same round without `Classical`, so that the filter uses
`decMovable` (built from `decDSeparatedSet`):

```lean
def moveRoundC (G : DAG V) (X Y W M : Finset V) : Finset V :=
  M ∪ (W \ M).filter (fun w => Movable G X Y M (W \ M) w)
def movedSetC (G : DAG V) (X Y W : Finset V) : Finset V := (moveRoundC G X Y W)^[W.card] ∅
def idcCheckC (G : DAG V) (U X Y W : Finset V) : Bool :=
  IdAlgo.idCheck G U (X ∪ movedSetC G X Y W) (Y ∪ (W \ movedSetC G X Y W))
theorem idcCheckC_eq : idcCheckC G U X Y W = idcCheck G U X Y W
```

The two filters differ only in the instance, so `moveRoundC_eq` is `Finset.ext` with
`Finset.mem_filter`, and the rest is rewriting. `Idc.idcCheck` itself stays as it is: the
results of IDC and the audit `verification/AuditIdc.lean` are stated with it.

## Step 3: examples

Vertex numbering puts the latent variables first, as roots, with `rank v = v`.

| Graph | Latents | Query | `idCheck` | Query | `idcCheck` |
|---|---|---|---|---|---|
| bow `Bow.bowG`: `u → x, u → y, x → y` | `{u}` | `P(y \| do x)` | no | `P(y \| do x)`, `W = ∅` | no |
| front door: `u → x, u → y, x → m → y` | `{u}` | `P(y \| do x)` | yes | `P(y \| do x, m)` | yes (`m` moves) |
| | | | | `P(y \| do m, x)` | yes (`x` stays) |
| Example C with `y → z` | `{u, u2, u4}` | `P(z \| do x)` | no (the hedge) | `P(y \| do x, z)` | no (case 2) |

The bow with `W = ∅` checks that `idcCheck` reduces to `idCheck` when nothing is
conditioned on. In the front-door graph `m` moves (`y ⊥ m | x` once the edges into `x` and
out of `m` are removed), so `P(y | do x, m) = P(y | do(x, m))`; `x` does not move from
`P(y | do m, x)` (the path `x ← u → y`), but `P(y, x | do m)` is identifiable by the
back-door formula. Example C is the graph of `verification/idc_checks.py`, section 3
(`x → w, r → w, w → r2, r2 → z, y → z`, `u: r ↔ r2`, `u2: w ↔ x`, `u4: x ↔ r2`), where the
condition on `z` cannot be moved and `P(y, z | do x)` has the hedge. Each line is a
theorem by `decide`, and by the soundness and completeness theorems a statement about
identifiability; a few d-separation facts are proved by `decide` too. A prototype of
these checks runs in about five seconds for Example C (nine vertices) with plain
`decide`, so neither `native_decide` nor a kernel-only `decide` is needed.

## Risks

* **Speed of `decide`.** The kernel unfolds `Finset` operations over `Fin n` and the
  iterated searches. The prototype shows this is fast enough for these graphs; larger
  graphs are for `#eval` and the step 4 tool.
* **Instance clashes.** A second `Decidable` instance for `DSeparatedSet` next to
  `Classical.propDecidable` could make two filters differ syntactically. The new
  instances are only visible to the new files, and the transfer theorems compare the
  filters by membership, never by the instance.

## The commits

One commit and tag per unit, each after `scripts/check.sh` says `CHECK OK`: this note
(`v4.264`), step 1 (`v4.265`), step 2 (`v4.266`), step 3 (`v4.267`). Then stop and report
before step 4.

## Step 4: the command-line tool

Specified by the owner after step 3. `lake exe idcheck [--certify[=PATH]] FILE`.

* **Input.** One item per line, `#` for comments: `a -> b` (a directed edge), `a <-> b`
  (a hidden common cause, which becomes a latent vertex with edges to `a` and `b`), a bare
  name (a variable without edges), and one line `query: Y | do(X)` or
  `query: Y | do(X), W` with comma-separated names (`X` may be empty). Names are letters,
  digits, `_`, `'` and `.`.
* **Output.** `yes` or `no`; with `W` also `moved: {…}`, the moved set of IDC. Errors
  (unreadable lines, unknown names, overlapping `Y`, `X`, `W`, a directed cycle) go to
  standard error with exit code 1. The disjointness is required because the completeness
  theorems assume it.
* **Numbering.** Latents first (`0, …, k - 1`, one per `<->` line), then the observed
  variables in a topological order (Kahn's algorithm, ties in the order of the file). Every
  edge then goes up, so the graph is a `DAG (Fin n)` with `rank v = v`, edges given as a
  list of pairs, and `rank_strict_mono` by `decide`; the latents are roots, as the
  completeness theorems require.
* **How it computes.** An executable that imports the library would link Mathlib, and the
  Mathlib cache has no compiled C objects: building it means compiling thousands of C files.
  So `Tool/IdCheck.lean` imports only Lean's core library. It writes the graph and the sets
  as a Lean file importing `PearlDoCalculus.Computable.Idc`, with `#eval` of
  `IdAlgo.idCheck` (no `W`) or `Computable.idcCheckC` and `Computable.movedSetC`, and runs
  `$LEAN` (set by `lake exe`) on it. The answer is therefore computed by the functions the
  theorems are about, by Lean's interpreter; the tool itself only parses and prints. It
  needs the library built (`lake build`); it is a default target, so the gate compiles it.
* **Certificates.** `--certify` writes the same header with theorems instead of `#eval`:
  `check : idCheck G U X Y = b` (or `moved` and `check` for IDC) by `decide`, and the
  consequence by `Hedge.idCheck_iff` or `Computable.idcCheckC_iff`, with every hypothesis
  by `decide`: `identifiable` for yes, `not_identifiable` (for some value types) for no.
  `lake env lean FILE` checks it with the kernel. The certificate lists the numbering; the
  translation from the text is not verified.
* **Not in this step:** the hedge witness and the formula, later phases.

## Progress

* `v4.264`: this note.
* `v4.265`: step 1, `Computable/Reach` and `Computable/DSep`.
* `v4.266`: step 2, `Computable/Idc`; `#guard` runs of `idCheck` and `idcCheckC` on
  `IdAlgo.idG` and the bow.
* `v4.267`: step 3, `Examples/Computable`; every line of the table above is a theorem by
  `decide`, the whole file builds in about 20 seconds. Example C needs
  `maxRecDepth 100000`.
* `v4.268`: step 4, `Tool/IdCheck.lean` with `examples/frontdoor.txt` and
  `examples/bow.txt`. Checked on both examples, the IDC queries of the front-door graph and
  Example C (the same answers as `Examples/Computable`; the certificates check, Example C in
  about 10 seconds), and the error cases.
