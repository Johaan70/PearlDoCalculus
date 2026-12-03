# Design note: ADMGs, latent projection, and completeness without parentless latents

*3 December 2026. Draft for the owner's review; no Lean yet. The owner's earlier message
that specified this note ("Part 2") was not available when it was written. The note
follows phase 1 of `docs/roadmap.md`, from the owner's own text: "ADMGs, latent
projection, m-separation; the projection lemma (a model whose latents have parents has a
model on the projected graph, with parentless latents, giving the same observational and
interventional laws), so ID and IDC completeness hold without parentless latents." It
should be checked against that message.*

## Goal

Every completeness result of the library assumes that the latent vertices have no
parents:

```lean
(hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u)
```

It appears in `Hedge.idCheck_iff`, `Hedge.PM.hedge_not_ident_Y`, `DoCalc.docalc_complete`,
`DoCalc.docalc_triangle`, `Idc.idcCheck_iff`, `Idc.idc_triangle` and
`Identification.CFactor.tian_iff`. The soundness results do not need it
(`IdAlgo.idCheck_sound`, `Idc.idcCheck_sound`), and neither does step H2,
`Hedge.idCheck_false_hedge`. Phase 1 removes the hypothesis from the completeness of ID
and of IDC:

```lean
theorem idCheck_iff_general (G : DAG V) (U X Y : Finset V)
    (hXO : X ⊆ Uᶜ) (hY : Y ⊆ Uᶜ) (hXY : ∀ y ∈ Y, y ∉ X) :
    idCheck G U X Y = true ↔
      ∀ (α : V → Type) [∀ v, Nonempty (α v)], Identifiable G α Uᶜ X Y
```

and the same for `idcCheck_iff`. On the way it introduces ADMGs, the latent projection
and m-separation, the language in which the classical results are stated. The input of
`lake exe idcheck` (`a -> b`, `a <-> b`) is already an ADMG.

The existing statements stay as they are; the new ones are added next to them.

## The key observation: which direction of the projection lemma is needed

The roadmap states the projection lemma in the **forward** direction: a model on `G`,
whose latents may have parents, gives a model on a graph with parentless latents with the
same observational and interventional laws. That direction transfers
**identifiability** from the graph with parentless latents to `G`. But the soundness of
the ID check on `G` already holds without the hypothesis.

Completeness needs the **backward** direction. When the check says no, the library
builds two models that disagree on the effect, on a graph with parentless latents. These
must become models on `G`. So the main lemma of the phase is an **embedding**: every model
on the graph with parentless latents is simulated by a model on `G`, with the same
observed law and the same laws under interventions on observed sets. This direction is
free to choose the value types of `G`'s latents, which is all completeness needs, since
it asserts non-identifiability for *some* value types.

The note proposes both directions, with the backward one first (units 3 and 6). Question 2
at the end asks the owner to confirm.

## The vehicle: the exogenous form `exo G U`, on the same vertices

A graph with parentless latents is needed on which the existing completeness theorems
apply. Two candidates:

1. **The canonical DAG of the latent projection**: one parentless latent for each
   bidirected arc `a <-> b` of the projection, on a new vertex type such as
   `O ⊕ Sym2 O`.
2. **The exogenous form `exo G U`**, on the same vertex type `V` with the same latent set
   `U`. Latents lose their parents. A latent `u` gets an edge to every observed `c` that
   `u` reaches by a directed path whose interior is latent. An observed `a` gets an edge
   to every observed `c` that it reaches in the same way. Latent-to-latent edges and edges
   into latents disappear. The rank of `G` is still a rank.

I propose the **exogenous form**, for three reasons:

* **No change of vertex type.** `Identifiable G α Uᶜ X Y` and
  `Identifiable (exo G U) α' Uᶜ X Y` are about the same `V`, `U`, `X`, `Y`. The
  canonical DAG would need maps between `V`, the observed subtype and `O ⊕ Sym2 O` in
  every statement.
* **Both directions are exact.** In `exo G U` a latent keeps all its observed descendants
  as children, so the forward direction holds: each latent `u` of `G` becomes the noise
  `ε_u` of its kernel, a parentless latent whose value is a function from parent values
  to values. With pairwise latents the forward direction is **false** in general: three
  observed vertices with one common latent are not, as a model class, the same as three
  pairwise latents (the "triangle" structure). The projection loses that difference, and
  identification does not see it, but a model-level lemma would.
* **Its latent projection is the projection of `G`**, so the ADMG view is recovered by a
  theorem (`proj_exo`), not by construction.

## Definitions

* `ADMG O`: a vertex type `O` with a decidable directed relation `dir`, acyclic through a
  rank as in `DAG`, and a decidable, symmetric, irreflexive bidirected relation `bi`.
* `proj G U : ADMG {v // v ∉ U}`, the latent projection. `a → b` if `G` has a directed
  path from `a` to `b` with latent interior. `a ↔ b` if `a ≠ b` and some latent `u` reaches
  both `a` and `b` by directed paths with latent interior. It is computable through the
  reachability of `Computable/Reach`.
* `exo G U : DAG V`, the exogenous form above, computable in the same way.
* `ADMG.MSep A Z X Y`, m-separation, defined by walks as in the textbooks: a walk is
  blocked by `Z` if it has a non-collider in `Z`, or a collider (two arrowheads, counting
  both ends of `↔`) with no descendant in `Z`. Decided by `decide` through the
  equivalence with d-separation in the canonical DAG of `A` (theorem A2).

## Target theorems

Sanity theorems first (rule 2 of the roadmap), on graphs where the answer is known, by
`decide`:

* **S-1.** On a graph with a latent chain, for example `a → u₁ → u₂ → y`, `u₁ → x`,
  `x → y` with `u₁`, `u₂` latent: the projection is `a → x`, `a → y`, `x → y`,
  `x ↔ y`, and `exo` has the edges listed above.
* **S-2.** `proj (exo G U) U = proj G U` on the examples, and on the bow, the front-door
  graph and Example C, where the latents are already parentless, `exo G U = G`.
* **S-3.** d-separation of observed sets in `G` equals m-separation in `proj G U`, on
  three graphs, including one with a latent that has an observed parent.
* **S-4.** `idCheck G U X Y = idCheck (exo G U) U X Y` on graphs with latents that have
  parents, among them a front-door graph whose confounder has an observed parent.

Main theorems:

* **A1 `proj_exo`**: `proj (exo G U) U = proj G U`.
* **A2 `msep_iff_dsep`**: m-separation in an ADMG equals d-separation of the same sets in
  its canonical DAG.
* **A3 `dsep_obs_exo`**: for observed sets, d-separation in `G` equals d-separation in
  `exo G U`, and both equal m-separation in `proj G U` (the classical theorem that the
  latent projection preserves separation among observed vertices).
* **A4 `exo_embed`** (the backward projection lemma): for every model `M` on `exo G U` with
  value types `α`, there is a model on `G`, with value types `embedTypes α` (the same on
  observed vertices), with the same observed marginal and the same do-marginals for every
  observed intervention. A latent `u` of `G` carries the tuple of the values of `exo`'s
  latents that reach `u` through latents, and of the observed vertices that feed into `u`
  through latents. Its kernel draws its own `ε_u` and copies the rest from its parents.
  Every observed vertex then finds the inputs of its `exo` kernel among its parents in `G`.
* **A5 `idCheck_exo`**: `idCheck G U X Y = idCheck (exo G U) U X Y` for observed `X`, `Y`.
  This is the combinatorial core, and the main risk (see below).
* **A6 `idCheck_iff_general`**: the statement in the goal. `→` is `idCheck_sound`. For
  `←`: if the check says no, then A5 gives no on `exo G U`, where the latents have no
  parents. `hedge_not_ident_Y` gives models with types `Val2 U` that disagree, and A4 moves
  them to `G` with types `embedTypes (Val2 U)`.
* **A7 `idcCheck_iff_general`**: the same for IDC. The moved set is the same in `G` and
  `exo G U` by A3, since it is defined by d-separation of observed sets. The two checks
  then agree by A5, and A4 moves the counterexamples of `idc_only_if`, which are stated
  with `IdentifiableCond`.
* **A8 `exo_represent`** (the forward projection lemma, optional): every model on `G` is
  represented by a model on `exo G U` with the same laws, the latent `u` becoming its noise
  `ε_u` with values in the functions from `u`'s parent values to `u`'s values.

## Risks

* **A5 may be false in a corner case.** IDENTIFY works inside subsets `T`, and the
  c-components inside `T` follow latent steps. In `G` a latent path `u₁ → u₂ → c` needs
  `u₂ ∈ T`. In `exo G U` the edge `u₁ → c` does not. I expect the subsets that IDENTIFY
  forms to keep such `u₂`, since `u₂` is an ancestor of `c` and a latent neighbour of
  `u₁`, but I have not proved it. **Before any Lean**, unit 2 checks A5 exhaustively in
  Python on all small graphs (up to 6 vertices, with up to 3 latents that may have
  parents), as `verification/idc_checks.py` did for IDC. If A5 fails, the fallback is to
  transfer the hedge instead of the check: map a hedge of `G` (H2 holds without the
  hypothesis) to a hedge of `exo G U`. That has its own subtlety: a root of `F` in `G` may
  gain a child in `exo G U` through a latent outside `F`.
* **A4 is a model construction** of the size of the product models of `Hedge/Product`:
  dependent tuple types, a joint distribution that is a pushforward, and equality of
  do-marginals. The existing switch-model lemmas (`Msw`, `marg_Msw_eq`) are the closest
  precedent. It is the largest unit, and may need splitting.
* **m-separation by walks** needs walks with two kinds of edges. If its equivalence with
  the canonical DAG (A2) proves costly, m-separation can instead be *defined* as
  d-separation in the canonical DAG, with the walk form as a later theorem. See question 3.
* **Value types.** `embedTypes α` puts tuples on the latents of `G`. Identifiability on `G`
  quantifies over all value types (`∀ α : V → Type`), so completeness may choose them.
  But the counterexample has large latent types, unlike the two-valued ones on parentless
  graphs.

## Files

* `ADMG/Defs.lean`: `ADMG`, the canonical DAG of an ADMG.
* `ADMG/Projection.lean`: `proj`, `exo`, A1, and the computable versions.
* `ADMG/MSep.lean`: m-separation, A2, A3.
* `ADMG/Embed.lean`: A4.
* `ADMG/Complete.lean`: A5, A6, A7.
* `ADMG/Represent.lean` (optional): A8.
* `Examples/ADMG.lean`: S-1 to S-4.
* `verification/exo_checks.py`: the exhaustive check of A5, with its output.

## Units

1. `ADMG/Defs`, `ADMG/Projection` and `Examples/ADMG`: the definitions, S-1 and S-2, A1.
2. `verification/exo_checks.py`: A5 checked on all small graphs. A design decision point:
   if it fails, I stop and report, with the counterexample.
3. `ADMG/Embed`: A4 (possibly two units).
4. `ADMG/MSep`: m-separation, A2, A3, S-3.
5. `ADMG/Complete`: A5 and S-4, then A6.
6. A7 for IDC.
7. Optional: A8.

One commit and tag per unit, each after `CHECK OK`. At the end of the phase the owner
freezes the statements of A6 and A7 (rule 4 of the roadmap).

## Questions for the owner

1. **The vehicle.** The exogenous form `exo G U` on the same vertices, as proposed, or the
   canonical DAG of the projection with one latent per arc, on a new vertex type?
2. **The direction.** The backward lemma (A4) is what completeness needs, and the forward
   lemma (A8), as worded in the roadmap, is optional. Is that the intended reading of
   phase 1? Should the roadmap's sentence be corrected?
3. **m-separation.** Define it by walks, as in the textbooks, and prove the equivalence
   with the canonical DAG (proposed), or define it through the canonical DAG?
4. **The specification.** Does this match the earlier "Part 2" message, which I did not
   have?
