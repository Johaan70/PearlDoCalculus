# Design note: a hedge witness in `idcheck`

*3 December 2026. Approved by the owner on the same day, with three decisions (see
"Decisions" at the end): print both a textbook line and the exact sets; for IDC the hedge
of the failing case; include `not_identifiable_of_hedge`.*

## Goal

When `lake exe idcheck` answers `no`, it should also say **why**: print the hedge that
blocks identification, and put into the certificate a theorem, proved by `decide`, that
the printed sets form a hedge for the query. On the bow graph (`examples/bow.txt`) the tool
should print

```
no
hedge for P(y | do(x)):
  F  = {y, [x <-> y]}
  F' = {x, y, [x <-> y]}
  roots = {y}
```

and the certificate should contain

```lean
/-- The hedge printed by the tool. -/
def F : Finset (Fin 3) := {0, 2}
def F' : Finset (Fin 3) := {0, 1, 2}
def R : Finset (Fin 3) := {2}

/-- Its roots. -/
theorem roots : Hedge.rootsIn G F = R := by decide

/-- **The printed sets form a hedge for `P(Y | do(X))`**, by `decide`. -/
theorem hedge : Hedge.IsHedge G U X Y F F' := by decide
```

followed by the two theorems that connect this hedge to the completeness proof (see
"The connection to `idCheck_false_hedge`" below).

Today the tool prints only `no`, and the certificate proves `idCheck G U X Y = false` by
`decide` and `¬ ∀ α, Identifiable G α Uᶜ X Y` through `Hedge.idCheck_iff`. Both stay
as they are. The hedge is added.

## What is printed, and what is checked

The library's hedge is `Hedge.IsHedge G U X Y F F'` (`Hedge/Defs.lean`, Shpitser and
Pearl, JMLR 2008, Def. 16, in set form). Its statement is in
`verification/public_statements.txt` and does not change. Two points matter for the
output.

* **The names are swapped relative to the paper.** In the library `F ⊊ F'`: `F` is the
  smaller set, the one that avoids `X`, and `F'` the larger one, which meets `X`. The tool
  uses the library's names, and its usage text says `F ⊊ F'`.
* **The sets contain latent vertices.** The library's sets are sets of vertices of `G`,
  the latents included. In the bow, `F = {L, y}`, where `L` is the latent of `x <-> y`,
  although `x ∉ F`. The tool prints the observed vertices by name, followed by the latents
  inside the set, written as their arcs in brackets (`[x <-> y]`). So the printed sets are
  exactly the sets of the certificate, with nothing left out. The certificate lists the
  numbering, as it does today.

The **roots** are `R = rootsIn G F`, the vertices of `F` with no child inside `F`. They
are always observed: a latent vertex of `F` has a child in `F`, since `F` is c-connected
and contains an observed vertex.

As with the formula, the printed text is display only and not verified. What the kernel
checks is the theorem `hedge` about the Lean terms `F` and `F'` of the certificate.

## Deciding `IsHedge`

`IsHedge` is a structure of nine facts about finite sets. Seven of them are decidable over
`Fin n` as they stand: they use `ancIn`, `cutIn` and `rootsIn`, which are computable, and
the edge relation, which is decidable (`DAG.decEdge`). The other two, `conn` and `conn'`,
use `CConn G U F`, which is stated with `ccomp`, the c-component as a filter over
`ReflTransGen`. That function is `noncomputable`, so `decide` cannot evaluate it.

The fix is a lemma and an instance, with no change to any definition:

* `cconn_iff_ccIn : CConn G U F ↔ ∀ a ∈ F, F ⊆ ccIn G U F {a}`. It follows from the
  existing `ccIn_eq` (`IdAlgo`): `ccIn G U T {y} = T ∩ ccomp (G[T]) U y` for `y ∈ T`.
  `ccIn` is the computable closure that `idCheck` already uses.
* `instance : Decidable (IsHedge G U X Y F F')`, by `decidable_of_iff` with the
  conjunction of the nine fields, in which `CConn` is replaced by its `ccIn` form.

The statement of `IsHedge` is untouched; an instance adds nothing to it. With the
instance, `theorem hedge : IsHedge G U X Y F F' := by decide` is checked by the kernel's
evaluation of `ancIn` and `ccIn` on `Fin n`, the same evaluation that already checks
`idCheck` in every certificate.

## Computing the witness

The hedge is the one that the proof of step H2 (`Hedge/FromID`) builds. When the check
says no, there is an observed `y ∉ X` among the ancestors `S` of `Y` in `G_{X̄}` for which
IDENTIFY fails on the block `D` of `y` (the c-component of `y` in `G_{X̄}[S]`). IDENTIFY
then stops at a set `T` with `D ⊊ T` (`Stuck G U D T`), and `(D, T)` is the hedge. So the
witness is computed in three layers, all in a new module `Hedge/Witness.lean`.

* `stuckAt G U : ℕ → Finset V → Finset V → Option (Finset V)` follows `identifyN` case
  by case, and returns `some T` where `identifyN` returns `false` because
  `ancIn G T C = T`. `stuckTop G U D` starts it as `identifyTop` does.
* `hedgeAt G U X Y y : Option (Finset V × Finset V)`, for a single candidate `y`: the
  block `D`, and `stuckTop G U D`.
* `hedgeFrom G U X Y : List V → Option (Finset V × Finset V)`: the first `y` in the
  list that is in `S`, observed, not in `X`, and for which `hedgeAt` gives `some`. A list
  rather than a `Finset` gives a fixed, computable order. The tool passes
  `List.finRange n`, so the witness belongs to the first such `y` in the tool's numbering.

The theorems:

* `stuckAt_stuck`: `stuckAt G U n T C = some T₀ → Stuck G U C T₀`, under the hypotheses of
  `identifyN_false`; and `stuckTop_isSome : (stuckTop G U D).isSome ↔ identifyTop G U D =
  false`. The proof follows the induction of `identifyN_false`.
* `hedge_of_stuck`: for `y ∈ S` observed, `y ∉ X`, `X ⊆ Uᶜ` and `Stuck G U D T` with `D`
  the block of `y`, `IsHedge G U X Y D T`. This is the body of the present proof of
  `idCheck_false_hedge`, lifted out as a lemma.
* `hedgeFrom_spec`: `X ⊆ Uᶜ → hedgeFrom G U X Y l = some (F, F') → IsHedge G U X Y F F'`.
* `hedgeFrom_isSome`: if every vertex is in `l`, then
  `(hedgeFrom G U X Y l).isSome ↔ idCheck G U X Y = false`.

## The connection to `idCheck_false_hedge`

`Hedge.idCheck_false_hedge` (public, statement frozen) says: if `X` is observed and the ID
check says no, then `∃ F F', IsHedge G U X Y F F'`. Its proof picks the `y` and the `T`
that `idCheck_false` gives, and assembles the nine fields from `stuck_hedge_pre`,
`block_reach` and `stuck_reach`. The design ties the printed hedge to it in three ways.

1. **Same construction.** The proof of `idCheck_false_hedge` is rewritten as
   `idCheck_false` followed by `hedge_of_stuck`, with its statement unchanged. The witness
   uses the same lemma, so the printed pair is the pair the proof of H2 builds: the block
   `D` of a `y` on which the check fails, and the set `T` where IDENTIFY stops. It is not
   a hedge found by a separate search.
2. **In the certificate, the witness is the library's.** The certificate states
   `theorem witness : Hedge.hedgeFrom G U X Y (List.finRange n) = some (F, F') := by decide`.
   So the printed sets are the output of a library function about which `hedgeFrom_spec`
   and `hedgeFrom_isSome` are proved, not only a pair that happens to pass the check.
   `hedge` is then proved twice: by `decide`, as asked, and by `hedgeFrom_spec` applied to
   `witness`.
3. **The printed hedge blocks identification on its own.** Step H4,
   `Hedge.PM.hedge_not_ident_Y` (public), takes any hedge and gives non-identifiability
   with the value types `Val2 U`. The certificate applies it to `hedge`:

   ```lean
   /-- **The printed hedge blocks identification** (step H4, `Hedge.PM.hedge_not_ident_Y`):
   `P(Y | do(X))` is not identifiable with the value types `Val2 U`. -/
   theorem not_identifiable_of_hedge :
       ¬ Identifiable G (Hedge.PM.Val2 U) Uᶜ X Y :=
     Hedge.PM.hedge_not_ident_Y G U hedge (by decide) (by decide) (by decide) (by decide)
   ```

   This is a second proof of the `no` answer that does not go through `idCheck` at all, only
   through the checked hedge. It is also more explicit than `not_identifiable`: it names
   the value types.

Together: H2 (`idCheck_false_hedge`) guarantees that a hedge exists whenever the check
says no. The tool prints the one that the proof of H2 constructs, and the certificate
checks that it is a hedge and derives non-identifiability from it by H4.

## Conditional queries (IDC)

For `P(Y | do(X), W)` the check is `idcCheckC G U X Y W =
idCheck G U X' (Y ∪ W')`, with `X' = X ∪ M`, `W' = W ∖ M` and `M` the moved set. The
completeness proof (`Idc.idc_only_if`) splits into two cases, and each uses a hedge for an
unconditional query.

* **Case 1:** `idCheck G U X' W' = true`. The hedge is for `P(Y ∪ W' | do(X'))`
  (`idc_only_if_case1_CVal`).
* **Case 2:** `idCheck G U X' W' = false`. The hedge is for `P(W' | do(X'))`
  (`idc_only_if_case2`): the conditioning set itself is not identifiable.

The tool follows the proof. It computes `idCheck G U X' W'`, prints `hedge for
P(Y ∪ W' | do(X'))` in case 1 and `hedge for P(W' | do(X'))` in case 2, with the names of
the input file, and the certificate proves `IsHedge G U X' S F F'` for that query `S` by
`decide`, with `X'` and `S` written as sets. For IDC the certificate does **not** derive
the conditional non-identifiability from the hedge. That conclusion stays with
`idcCheckC_iff`, as today, because the two case lemmas take the hedge from
`idCheck_false_hedge` rather than as an argument. Restating them with an explicit hedge is
possible, but it is outside this item.

## The tool

* The generated file gets one more `#eval` after `no`. It prints the line
  `IDCHECK-HEDGE` with `F`, `F'` and `R` as lists of vertex numbers, through
  `List.finRange n` as for the moved set today. For IDC it also prints the case (the query
  of the hedge). The tool maps the numbers to names, observed vertices first and latents
  as `[a <-> b]`, and writes `F`, `F'` and `R` into the certificate with `finsetLit`.
* `--raw` does not affect the hedge.
* README, `docs/results.md` and the header of `Tool/IdCheck.lean` describe the new lines
  of output and the new theorems of the certificate.

## Target theorems

* **H-T1 (bow).** `Hedge.hedgeFrom Bow.bowG {0} {1} {2} (List.finRange 3) =
  some ({0, 2}, {0, 1, 2})` and `IsHedge Bow.bowG {0} {1} {2} {0, 2} {0, 1, 2}`, both by
  `decide`.
  `bow_hedge` (`∃ F F', …`) keeps its statement.
* **H-T2 (a hedge with two observed vertices in `F`).** The graph `x -> z -> y`,
  `x <-> z`, `z <-> y`, query `P(y | do(x))`. Traced by hand: `S` is everything, the block
  of `y` is `D = {L₁, L₂, z, y}`, and IDENTIFY stops at all five vertices. So
  `F = {z, y, [x <-> z], [z <-> y]}`, `F' = {x, z, y, [x <-> z], [z <-> y]}`, and the
  roots are `{y}`. The trace is checked by `decide` in unit 1.
* **H-T3 (tool).** On the `no` examples (`examples/bow.txt`, and an IDC query whose
  answer is no), the certificate checks with `lake env lean`, with `hedge`, `witness` and
  (for ID) `not_identifiable_of_hedge`.

## Risks

* **Cost of `decide`.** `IsHedge` is decided by evaluating `ancIn` and `ccIn` in the
  kernel. `conn'` needs one closure per vertex of `F'`, more than `idCheck` itself needs.
  On the examples this is small, since the certificates check in 5 to 7 seconds. On a
  graph with dozens of vertices it could be slow; unit 3 measures it.
* **The choice of `y`.** The witness belongs to the first failing `y` in the numbering.
  It is a hedge, but not necessarily the smallest one. A smallest hedge would need a
  search over subsets, with no theorem that it is smallest; I do not propose it.
* **The display of latents.** A latent in `F` may have one child outside `F` (the bow's
  `F` contains `[x <-> y]` without `x`). This is faithful to the set form of the library,
  but differs from drawings in which a bidirected arc belongs to a set only when both
  ends do. See the first question below.
* **Frozen files.** Nothing in `scripts/check.sh` or `verification/` changes. The public
  statements of `IsHedge`, `idCheck_false_hedge` and `hedge_not_ident_Y` stay as they
  are; only the proof of `idCheck_false_hedge` is restructured.

## Units

1. **`Hedge/Witness`, deciding.** `cconn_iff_ccIn`, the `Decidable` instance, and H-T1
   and H-T2 for `IsHedge` by `decide`. Library only.
2. **`Hedge/Witness`, the witness.** `stuckAt`, `stuckTop`, `hedgeAt`, `hedgeFrom`, with
   `stuckAt_stuck`, `stuckTop_isSome`, `hedge_of_stuck`, `hedgeFrom_spec` and
   `hedgeFrom_isSome`. The proof of `idCheck_false_hedge` is rewritten with
   `hedge_of_stuck`. H-T1 and H-T2 for `hedgeFrom`, by `decide`.
3. **The tool.** The hedge lines, the certificate theorems (`roots`, `hedge`, `witness`,
   and `not_identifiable_of_hedge` for ID), the IDC case, H-T3. README,
   `docs/results.md`, HANDOFF and the roadmap updated.

One commit and tag per unit, each after `CHECK OK`.

## Questions for the owner

1. **Latents in the printed sets.** Print them as in the library's sets (`[x <-> y]` in
   `F` above, so the printed sets are exactly the certificate's sets), or print only the
   observed vertices plus the arcs with both ends in the set, and leave the full sets to
   the certificate? I propose the first.
2. **IDC.** Print the hedge of the failing case (case 1: for `Y ∪ W'`, case 2: for `W'`),
   as proposed, or always the hedge for `Y ∪ W'`, which is what `idcCheckC` evaluates?
   A hedge for `W'` is also a hedge for `Y ∪ W'`, since `anc` only grows with the
   outcome set, so both choices give a valid hedge.
3. **`not_identifiable_of_hedge`.** Include it in the ID certificate, as proposed? It
   adds a few seconds of checking at most, and it shows the printed hedge doing the work
   of the `no` answer.

## Decisions

The owner's answers to the three questions (3 December 2026):

1. **Print both.** A textbook line with the observed vertices of `F` and `F'` and the
   bidirected arcs with both ends inside each set, and a second line with the exact sets
   as the certificate uses them, latents included.
2. **IDC:** the hedge of the failing case, as proposed.
3. **`not_identifiable_of_hedge`:** included in the ID certificate.

## Progress

* `v4.296`: unit 1. `Hedge/Witness`: `cconn_iff_ccIn`, `isHedge_iff` and the instance
  `instDecidableIsHedge`. `Examples/HedgeWitness`: H-T1 (`bow_isHedge`) and H-T2
  (`chain_isHedge`, `chain_roots`, `chain_idCheck`) by `decide`, and that the front-door
  graph has no hedge (`fd_no_hedge`, over all 256 pairs of sets). One finding: in set
  form the bow has **two** hedges, `F = {y}` and `F = {u, y}`, both with
  `F' = {u, x, y}` (`bow_hedges`). The proof of H2 builds the second, since its `F` is the
  c-closure of `y` in `G_{X̄}`, which takes in the latent. The textbook line of the tool
  shows both as `F = {y}`, which is the textbook hedge.
* `v4.297`: unit 2. `Hedge/FromID`: `hedge_of_stuck`, and the proof of
  `idCheck_false_hedge` through it, statement unchanged. `Hedge/Witness`: `stuckAt`,
  `stuckTop`, `block`, `hedgeAt`, `hedgeFrom`, with `stuckAt_stuck`, `stuckAt_isSome`,
  `stuckTop_stuck`, `stuckTop_isSome`, `hedgeAt_spec`, `hedgeAt_isSome`, `hedgeFrom_spec`,
  `hedgeFrom_isSome_iff` and `hedgeFrom_isSome`. `Examples/HedgeWitness`: H-T1 and H-T2
  for the witness (`bow_witness`, `chain_witness`), the bow's hedge a second time through
  `hedgeFrom_spec` (`bow_isHedge_of_witness`), `none` on the front door (`fd_witness`), and
  Example C: `F = {u, u4, r, r2}`, `F' = {u, u2, u4, x, r, w, r2}`, with two roots, `r`
  and `r2` (`exC_witness`, `exC_isHedge`, `exC_roots`).
* `v4.298`: unit 3, the tool. After `no` it prints the witness in two lines, as decided:

  ```
  hedge for P(y | do(x)), F ⊊ F':
    F = {y}, F' = {x, y} (x <-> y), roots {y}
    as sets in the certificate: F = {y, [x <-> y]}, F' = {x, y, [x <-> y]}
  ```

  The certificate has `F`, `F'`, `R`, and `witness`, `roots`, `hedge` by `decide`; for ID
  also `not_identifiable_of_hedge`; for IDC `hedge_case`, and each proof first rewrites
  with `moved`. H-T3: on eight inputs (front door, back door, bow, chain, Example C with
  `P(y | do(x), z)` in case 2, the bow with a child `w` of `x` and `P(y | do(x), w)` in
  case 1, and the two conditional front-door queries), all 16 certificates, with and
  without `--raw`, check with `lake env lean`. **Cost** (the risk named above): on the bow
  and the chain the hedge adds at most 2 seconds. On Example C (9 vertices) the
  certificate takes about 26 seconds instead of 13. About 8 to 10 seconds of that is
  `hedge_case`, a second ID check on the graph; `witness`, `roots` and `hedge` together
  take about 3 to 4 seconds.
