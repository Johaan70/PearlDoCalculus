# Design note: ADMGs, latent projection, and completeness without parentless latents

*3 December 2026. Approved by the owner on the same day, with the decisions at the end:
the exogenous form `exo G U`; the backward embedding A4 is the main lemma and the forward
A8 is optional, for later; m-separation by walks, with A2 as the check. The first draft
was written from phase 1 of `docs/roadmap.md`, without the owner's message that
specified it; the two sections that message also asked for, on Causalean and on the
literature, were added after the review.*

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

## How this fits Causalean

Causalean's standard graphs already have parentless latents: the invariants of
`SWIGGraph` make latents and fixed nodes roots, and the bridge translates a graph of this
library into one only under the hypothesis `hU : ∀ u ∈ U, ∀ w, ¬ G.edge w u`
(`docs/design-bridge.md`, `Bridge.toSWIG`). So the phase does not change the bridge: on
graphs whose latents are roots, `exo G U` has the same edges as `G` (S-2), and the new
theorems say nothing new there.

What the phase adds lies outside Causalean's class, in graphs whose latents have parents.
Two of its results could later serve Causalean users, as pull requests under rule 5 of the
roadmap, once the phase is done:

* the forward lemma A8, which brings a model with such latents into Causalean's standard
  form (latents as exogenous roots) with the same laws. That is the step a user would
  need before applying Causalean's ID results to such a model; it is optional here and
  left for later;
* the latent projection and m-separation, if Causalean wants ADMGs as a graph type. Its
  bidirected confounding (`directlyConfounded`) is already the projection's `↔` for root
  latents.

The embedding A4 and the completeness theorems A6 and A7 stay here, since Causalean has
no completeness theorem to extend.

## Literature

The bibliographic details below were written from memory and are to be checked against
the sources before the phase's statements are frozen.

* **The latent projection.** T. Verma and J. Pearl, "Equivalence and synthesis of causal
  models", *Proceedings of UAI* 6 (1990), 220–227; T. Verma, "Graphical aspects of causal
  models", Technical Report R-191, UCLA (1993). The projection onto the observed vertices,
  and the fact that it preserves d-separation among them (A3).
* **Identification needs only the projection.** J. Tian and J. Pearl, "A general
  identification condition for causal effects", *Proceedings of AAAI* (2002), and "On the
  testable implications of causal models with hidden variables", *Proceedings of UAI*
  (2002): with Verma's projection, a model may be assumed semi-Markovian, with each latent
  a root. I. Shpitser and J. Pearl, "Complete identification methods for the causal
  hierarchy", *Journal of Machine Learning Research* 9 (2008), 1941–1979, and Y. Huang and
  M. Valtorta, "Pearl's calculus of intervention is complete", *Proceedings of UAI* (2006),
  state completeness for semi-Markovian models. This phase proves, in Lean, the reduction
  these papers take from the literature (A4, A5).
* **m-separation.** T. Richardson and P. Spirtes, "Ancestral graph Markov models",
  *Annals of Statistics* 30 (2002), 962–1030, where the name is introduced; T. Richardson,
  "Markov properties for acyclic directed mixed graphs", *Scandinavian Journal of
  Statistics* 30 (2003), 145–157, for ADMGs and the global Markov property.
* **Latents as exogenous roots, and what the bidirected arcs lose.** R. J. Evans,
  "Graphs for margins of Bayesian networks", *Scandinavian Journal of Statistics* 43
  (2016), 625–648: a latent may be replaced by exogenous latents without changing the
  model of the observed margin (the idea of `exo` and A8), and the margin is described by
  hyperedges (mDAGs), not by pairwise arcs alone. T. Fritz, "Beyond Bell's theorem:
  correlation scenarios", *New Journal of Physics* 14 (2012), 103001: the triangle, where
  three pairwise latents give fewer laws than one common latent.
* **Later phases.** T. S. Richardson, R. J. Evans, J. M. Robins and I. Shpitser, "Nested
  Markov properties for acyclic directed mixed graphs", *Annals of Statistics* 51 (2023),
  334–361 (phase 3).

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

## Decisions

The owner's answers (3 December 2026):

1. **The vehicle:** the exogenous form `exo G U`, as proposed.
2. **The direction:** the backward embedding A4 is the main lemma; the forward A8 is
   optional, for later. The roadmap is corrected accordingly.
3. **m-separation:** by walks, with A2 (the equivalence with d-separation in the
   canonical DAG) as the check.
4. **The specification** also asked for the sections on Causalean and on the
   literature, now added.

Go-ahead for units 1, 2 and 3. If the exhaustive check of unit 2 finds a counterexample
to A5, the work stops there and the counterexample is reported; otherwise it stops after
unit 3 (A4) for review.

## Progress

* `v4.301`: unit 1. `ADMG/Defs`: `ADMG`, `ADMG.ext`. `ADMG/Projection`: `latEdge`,
  `latReach` (computed by `Computable.reachSet`, `mem_latReach`), `exo` with `exo_root` and
  `exo_edge_of_root` (with root latents `exo G U` has the edges of `G`, the general form of
  S-2), `latReach_exo`, `proj`, and A1, `proj_exo`. `Examples/ADMG`: S-1 on the latent chain
  `a → u₁ → u₂ → y`, `u₁ → x`, `x → y` (the edges of `exo`, and `a → x`, `a → y`, `x → y`,
  `x ↔ y` in the projection), and S-2 on the bow, the front-door graph and Example C. The
  canonical DAG of an ADMG moves from `ADMG/Defs` to unit 4, where m-separation needs it.
* `v4.302`: unit 2. `verification/exo_checks.py` transcribes `ancIn`, `ccIn`,
  `identifyN`, `identifyTop`, `idCheck`, `cutIn`, `latReach` and `exo` on bitmasks and
  compares `idCheck G U X Y` with `idCheck (exo G U) U X Y` for all observed `X` and
  nonempty observed `Y` (overlap allowed). Exhaustive on every graph with at most 5
  vertices and every latent set of at most 3 vertices in which a latent has a parent
  (22 785 graphs, 1 387 822 queries, 30 410 with the answer no); random on 10 000 graphs
  with 6 vertices and 1 500 with 7 (5 874 728 queries, 257 288 no). No counterexample. The
  Lean evaluation of the same function agrees with the transcription on 40 instances, 20
  of them no. The output is `verification/exo_checks_output.txt`. The exhaustive range is
  5 vertices rather than the 6 of "Risks": the 32 768 graphs with 6 vertices and 41 latent
  sets each are about 1.3 million instances, with up to 1 024 queries each: many hours in
  Python, so 6 and 7 vertices are sampled.
* `v4.303`: unit 3, A4, in one unit. `ADMG/Embed`: a vertex `v` *needs* the vertices
  `w` with `v ∈ latReach G U w` (for an observed `v`, its parents in `exo G U`); a latent
  carries itself and what it needs, an observed vertex only itself (`carry`). Every needed
  vertex is carried by a parent (`exists_parent_carry`, the last edge of the path through
  latents), and `src` chooses one. The kernel of `embed M` at `v` reads the needed values
  at `src`, draws the value of `v` from `M`, and copies the rest. The joint is the
  pushforward by `expand` (`fullJoint_embed`): on a consistent assignment the factors are
  those of `M` (`kfac_embed_of_cons`), and on an inconsistent one a latent of least rank
  with a wrong copy has the factor `0` (`exists_kfac_embed_eq_zero`). Under `do(X)` for
  observed `X` the same holds (`fullJoint_do_embed`), since the zero factor sits at a
  latent. A4 itself is `exo_embed`; `identifiable_exo_of_embed` and its contrapositive
  `not_identifiable_of_exo` carry it to `Identifiable`. Two points for A6: the file takes
  `V : Type` (not `Type*`), so that `embedTypes G U α` lies in `Type` like the value types
  over which `idCheck_iff` quantifies; and the latent types are tuples, as foreseen under
  "Value types". `Examples/ADMG` adds `chainLat_carry` and `chainLat_needs_y` by
  `decide`. The forward direction (A8) is not needed and was not started.
* `v4.304`: unit 4. `ADMG/MSep`: m-separation by walks (`MWalk`, `blockedAux` through
  `pass`, `MSep`, `MSepSet`) and its ball (`mNext`, `mStart`, `msep_iff_ball`, both
  directions by induction, as `Computable/DSep` does for DAGs). A DAG is an ADMG without
  arcs (`ofDAG`), where the ball is the Bayes ball (`dsep_iff_msep_ofDAG`). A3 is
  `dsep_iff_msep_proj`, proved on balls rather than on walks: a move of the projection's
  ball expands into a run of `G`'s ball along a path through latents
  (`reach_of_proj_next`), and a run of `G`'s ball keeps the invariant `SimInv`, which, at
  a latent, records the observed vertex where the stretch of latents began and whether it
  will become an edge `o → c` or an arc `o ↔ c`; a bounce at a latent collider with a
  descendant in `Z` becomes a bounce at the first observed vertex on a path down to `Z`
  (`exists_obs_of_reaches`), and a stretch that returns to its start leaves the ball where
  it was. `dsep_obs_exo` and `dsepSet_obs_exo` follow with A1. A2 is `msep_iff_dsep`: the
  canonical DAG `canon A` on `O ⊕ (O × O)` has a latent root `(a, b)` with children `a`,
  `b` for each arc; its projection is `A` up to `canonEquiv` (`proj_canon_dir`,
  `proj_canon_bi`), and m-separation is invariant under such a bijection
  (`msep_map_iff`), so A2 follows from A3. The instance `decMSep` decides m-separation
  through A2. S-3 (`Examples/ADMG`): chosen instances on the latent chain, on a front-door
  graph whose confounder has an observed parent, and on a latent collider `a → l ← b`,
  `l → w` (separated by `∅`, open given `{w}`); `decide` takes about 4 seconds per
  instance on these graphs (the m-separation side runs the Bayes ball of a canonical DAG
  with 12 vertices), so an exhaustive check over all pairs and sets was too slow.
* `v4.305`: unit 5, A5 and A6, in `ADMG/Complete`. A5 is not proved by following the two
  runs of the check step by step: they compute different sets. `G` may close `D` over a
  latent with no observed descendant, or over a latent child shared by two latents, and
  then takes one more round of IDENTIFY (`verification/exo_checks.py` found 62 833 queries
  on graphs with at most 5 vertices where the sets differ, and 4 832 where even their
  observed parts differ, all with the same answer). The proof instead characterizes
  `identifyTop` without fuel: call `F` good for `D` when `D ⊆ F`, `ancIn F D = F` and
  `ccIn F D = F`; good sets are kept by every round, and the set where a run says no is
  good, so `identifyTop` says yes exactly when `D` is the only good set
  (`identifyN_iff`, `identifyTop_iff`). Then: with `LatClosed` (latent parents stay in the
  set) and `ObsBelow` (latents of the set reach observed vertices of the set) the
  ancestors and c-closures of `G` and `exo G U` compare as needed
  (`ancIn_exo_subset`, `ancIn_subset_exo`, `ccIn_exo_subset`, `ccIn_subset_exo`); the
  ancestral set `S` and the c-components `D` of the check are equal
  (`cutIn (exo G U) X = exo (cutIn G X) U`, `cutIn_exo`); a good set of `G` is good in
  `exo G U` (`good_exo_of_good`), and a good set `F` of `exo G U`, with the latents on
  paths through latents from `F` to observed vertices of `F`, is good in `G`
  (`good_of_good_exo`). A6 is `idCheck_iff_general`, with `V : Type` as decided. S-4 (in
  `Examples/ADMG`): the front-door graph whose confounder has an observed parent, the
  latent chain, a bow with a dead latent child and a graph with a shared latent child;
  and A6 on the latent chain (`chainLat_not_identifiable`).
* `v4.306`: unit 6, A7, `idcCheck_iff_general`, in `ADMG/Complete`. The rule-2 test of
  IDC is a d-separation of observed sets in `G_{X̄ ∪ M, w̲}`; `cutIn_exo` and
  `cutOut_exo` move the cuts inside `exo`, and A3 (`dsepSet_obs_exo`) gives the same
  test, so the moved sets agree (`movedSet_exo`) and A5 gives `idcCheck_exo`. A4 carries
  `IdentifiableCond` like `Identifiable` (`identifiableCond_exo_of_embed`). `V : Type`, as
  in A6. Examples: `chainLat_not_identifiableCond` and `fdPar_idcCheck`.
