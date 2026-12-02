# Design note: a bridge to Causalean

*30 November 2026. Docs only: no Lean code is written in this phase. The bridge itself
would be a later, owner-approved phase in a separate repository.*

Causalean is the Lean library in [github.com/Jiyuan-Tan/CausalForge](https://github.com/Jiyuan-Tan/CausalForge)
(directory `Causalean/`). Read at commit `a7085d8` (depth-1 clone into `~/CausalForge`, not
built), which pins Lean `v4.33.0` and Mathlib `db584cd6`, the versions this repository has
used since v4.281.

Causalean proves the **soundness** of an executable ID check (`idAlgorithm_sound`) and says
in its own documentation that a `false` answer "carries no nonidentifiability or hedge
claim". This repository proves the **completeness** of its own ID check
(`Hedge.idCheck_iff`). The bridge would connect the two checks, so that a `false` from
Causalean's checker means non-identifiability in Causalean's own sense.

**Marking.** **[read]** means checked by reading Causalean's source at `a7085d8`.
**[guess]** means not checked: an inference, an estimate, or something that only a build
can settle. Nothing about Causalean here has been compiled.

## 1. Dictionary

| Notion | Causalean | This repository |
|---|---|---|
| Graph | `Causalean.Graph.DAG V`: `edge`, `decEdge`, `acyclic : ∀ v, ¬ TransGen edge v v` **[read]** | `PearlDoCalculus.DAG V`: `edge`, `decEdge`, `rank`, `rank_strict_mono` |
| Vertices | `SWIGNode N` = `.random n` or `.fixed n` for each base variable `n : N` **[read]** | the vertices `V` themselves |
| Causal diagram | `SWIGGraph N`: `dag : DAG (SWIGNode N)` and three sets `fixed`, `observed`, `unobserved`, with invariants (latents and fixed nodes are roots; every child of a classified node is observed; every edge endpoint is classified) **[read]** | a `DAG V` and a latent set `U : Finset V`; the observed set is `Uᶜ`; `idCheck_iff` assumes the latents are roots |
| Standard graph | `SWIGGraph.isStandard G := G.fixed = ∅` **[read]** | every graph (there are no fixed nodes) |
| Latents | random nodes in `unobserved`; a latent with two distinct observed children makes them `directlyConfounded` **[read]** | vertices in `U`; `latStep` joins a latent to its children |
| C-components | `cComponentOf` (bidirected BFS with fuel `card (SWIGNode N)`), `cComponentSet := observed.image cComponentOf`; components contain observed nodes only **[read]** | `ccomp G U x` (closure under `latStep`), `IdAlgo.ccIn`; components contain latents and observed nodes |
| Induced subgraph | `SWIGGraph.induce R`: observed `R ∩ observed`, the latents with an edge into it, edges inside **[read]** | `DAG.induce G T` and the `T`-relative `ancIn`, `ccIn` |
| Causal model | `SCM N Ω extends SWIGGraph N`: a deterministic measurable `structFun` for each observed node, a probability measure `latentDist` for each latent root; the randomness lives only in the latents **[read]** | `G.CausalModel α`: a kernel `PMF (α v)` for **every** vertex, observed or latent |
| Value types | one family `Ω : N → Type*` with `MeasurableSpace` instances, the same for every model compared **[read]** | one family `α : V → Type*` with `Fintype`, `DecidableEq` in the model; `idCheck_iff` quantifies over all `α : V → Type` with `Nonempty` |
| Observational law | `obsKernel M : Kernel (FixedValues M) (ObservedValues M)`, the push-forward of the latent product through `evalMap` (recursion along a topological order) **[read]** | `M.marginal Uᶜ : PMF (Assignment Uᶜ)` |
| Positivity | `DiscretePositive M`: every observed assignment has nonzero point mass at every fixed slice; `StandardDiscretePositive M := M.isStandard ∧ DiscretePositive M` **[read]** | `∀ a, M₁.marginal O a ≠ 0` for the first model (the second follows from equal marginals) |
| Identifiability | `IdentifiableUnder G Af As Φ`: any two SCMs with `toSWIGGraph = G`, both satisfying `Af` and `As`, and with `HEq` observational kernels, have `Φ M₁ = Φ M₂` **[read]** | `Identification.Identifiable G α O X Y`: any two models with equal marginals on `O`, the first positive, have equal `P(Y = t_Y \| do(X = t_X))` for every `t` |
| Query | `interventionalQuery X Y : CausalQuery N Ω (Kernel (values on X.image random) (values on Y))`, which is `doKernelY` through the SWIG split `fixSet X` on valid standard models and a dummy kernel otherwise; `X : Finset N`, `Y : Finset (SWIGNode N)` **[read]** | `P(Y \| do(X))` as the family of numbers `(doModel M X t_X).marginal Y t_Y`; `X Y : Finset V` |
| Intervention | the SWIG split: the random copy of `x` keeps its incoming edges, the fixed copy carries the outgoing ones (`splitMono`, `fixSet`) **[read]** | `doModel M X t` replaces the kernels at `X` by point masses; graph side `cutIn G X` (`G_{X̄}`) |
| The ID check | `idAlgorithm fuel G X Y : Bool` with the fuel-bounded recursion `cFactorReachableRecB` **[read]** | `IdAlgo.idCheck G U X Y : Bool`, with `identifyN` at fuel `card V + 1` inside `identifyTop` |
| Its theorem | `idAlgorithm_sound`: `true` → `IdentifiableUnder G (fun _ => True) StandardDiscretePositive (interventionalQuery X Y)`, on a standard graph, for finite `Ω` that are standard Borel, nonempty, with measurable singletons, **provided the class is inhabited** (`hNonempty`) **[read]** | `Hedge.idCheck_iff`: `idCheck = true ↔ ∀ α, Identifiable G α Uᶜ X Y`, for root latents and `X, Y ⊆ Uᶜ`, `Y ∩ X = ∅` |

### Where the two differ

1. **Measure-theoretic SCMs vs finite kernels.** Causalean's laws are `Measure`s and
   `Kernel`s, built by pushing a product measure through an evaluation map defined by
   recursion along a topological order, with casts (`evalMap`, `evalObservedAux`)
   **[read]**. Our laws are `PMF`s built as products of kernel factors. In the finite case the
   two meet at point masses. Causalean has a file of point-mass lemmas
   (`SCM/ID/DiscreteID/Mass.lean`: `singletonMass_map_eq_sum_fiber`, `singletonMass_comp_eq_sum`,
   …) **[read]**. Whether it already states the factorisation "mass of an observed assignment =
   sum over latent assignments of the product of latent masses times the indicator that the
   structural equations hold" is **[guess]**. Its density files (`Density/MassBridge`,
   `Density/QMass`) suggest it does.
2. **Randomness only in the latents.** An observed node of an `SCM` is a deterministic
   function of its parents **[read]**. In our models every vertex has a kernel. Two
   consequences:
   - An SCM can always be read as one of our models (point-mass kernels at observed nodes).
     The converse needs every observed node with a non-deterministic kernel to have a latent
     parent whose value can carry that node's noise.
   - If an observed node has no latent parent, `DiscretePositive` forces its value type to
     have exactly one element. Given its parents, the node then takes one value, and
     positivity needs every value. So on such a graph, with a value type of two or more
     elements there, the class `StandardDiscretePositive` is **empty**, and `IdentifiableUnder`
     holds vacuously **[guess, but a short argument]**. This is why `idAlgorithm_sound`
     carries `hNonempty`, and why the target theorem (b) must choose `Ω` with care.
3. **A fixed `Ω` vs all value types.** `IdentifiableUnder` is for one family `Ω`. Our
   completeness quantifies over all `α : V → Type`. A non-identifiability result in their
   sense must therefore name an `Ω` (an existential), and it must make the class nonempty.
4. **SWIG random and fixed nodes.** A Causalean graph lives on `SWIGNode N`, which has twice as
   many vertices. On a standard graph the fixed copies are isolated. Random nodes that are
   neither observed nor latent may exist but must be isolated (`dag_edges_classified`)
   **[read]**. We have no such nodes: every vertex is in `U` or `Uᶜ`. The translation below
   produces a graph with no unclassified random node, so the converse translation is only
   needed up to such isolated nodes.
5. **Two forms of intervention.** Causalean's `doKernelY` uses the SWIG split `fixSet X` and
   evaluates the outcome at a fixed treatment value **[read]**. We replace kernels
   (`doModel`). On a standard graph both give the law of `Y` in the mutilated model. That
   Causalean has a lemma saying so in point-mass form is **[guess]**.
6. **The fuel bound.** `cFactorReachableRecB G 0 _ _ = false` **[read]**. Each recursive call
   goes from `T` to a component `C'` of the induced graph on `A = inducedAncestral G T C`. On
   observed nodes `A ⊆ T`, and the step is only taken when `A ≠ T`, so `C' ⊆ A ⊊ T` **[read
   from the definitions; the inclusion `A ⊆ T` for `T ⊆ observed` is a short lemma, not
   checked]**. The depth is therefore at most the number of observed nodes, and
   `fuel ≥ Fintype.card N + 1` suffices **[guess, with this argument]**. Our `identifyTop`
   uses `Fintype.card V + 1`.
7. **Components with or without latents.** Their sets `T, C` in the recursion are observed
   only. Our `identifyN` works with sets that also contain latents (`ccIn` and `ancIn`
   include them). The two match through a "tight" invariant: the latent part of a set
   equals the set of latent parents of its observed part. `ccIn` and `ancIn` preserve
   tightness when the latents are roots, and for tight sets `A = C ↔ A ∩ Uᶜ = C ∩ Uᶜ`
   **[guess, the main lemma of (a)]**.
8. **Small conventions.** Causalean's checker also tests `Y ⊆ observed`,
   `random x ∉ Y` and `interventionValid X G` itself **[read]**. Our `idCheck_iff` takes
   these as hypotheses (`X ⊆ Uᶜ`, `Y ⊆ Uᶜ`, `∀ y ∈ Y, y ∉ X`). Their positivity
   hypothesis is on both models, ours on the first. Their observational equivalence is
   `HEq` of kernels **[read]**, which is equality once the graphs are equal.

## 2. Target theorems

Notation: `V` with `[DecidableEq V] [Fintype V]`; `open Causalean.Graph Causalean.SCM.ID`.
Both libraries name a structure `DAG`, so names are written qualified.

### The translation (definitions, no theorem)

```lean
/-- Our graph with root latents `U`, as a standard SWIG graph: random copies carry the
edges, fixed copies are isolated, `observed = Uᶜ.image random`,
`unobserved = U.image random`, `fixed = ∅`. Acyclicity from `rank`. -/
def Bridge.toSWIG (G : PearlDoCalculus.DAG V) (U : Finset V)
    (hU : ∀ u ∈ U, ∀ w, ¬ G.edge w u) : SWIGGraph V

theorem Bridge.toSWIG_isStandard (G U hU) : (Bridge.toSWIG G U hU).isStandard
```

The `SWIGGraph` invariants hold because the latents are roots (so every child of a
latent is observed) and every vertex is in `U` or `Uᶜ` **[read: the list of invariants;
the proofs are guesses, each a few lines]**.

### (a) The two checks agree

```lean
theorem Bridge.idAlgorithm_eq_idCheck (G : PearlDoCalculus.DAG V) (U X Y : Finset V)
    (hU : ∀ u ∈ U, ∀ w, ¬ G.edge w u) (hX : X ⊆ Uᶜ) (hY : Y ⊆ Uᶜ)
    (hXY : ∀ y ∈ Y, y ∉ X) (fuel : ℕ) (hfuel : Fintype.card V + 1 ≤ fuel) :
    idAlgorithm fuel (Bridge.toSWIG G U hU) X (Y.image SWIGNode.random) =
      IdAlgo.idCheck G U X Y
```

The hypotheses are those of `Hedge.idCheck_iff`, so (a) and `idCheck_iff` can be
combined directly. A form for a general standard `SWIGGraph` (translated back by
`Bridge.ofSWIG`, with a rank taken from `dag.topoOrder`) is an extension. It needs an
invariance lemma for isolated unclassified nodes, so it is not part of the target.

### (b) A `false` from Causalean's checker means non-identifiability

```lean
/-- A finite discrete value family, bundled so that it can be quantified. -/
structure Bridge.FinFamily (V : Type*) where
  Ω : V → Type
  [meas : ∀ v, MeasurableSpace (Ω v)]       -- `⊤` in the construction
  [fin : ∀ v, Fintype (Ω v)]
  [deq : ∀ v, DecidableEq (Ω v)]
  [ne : ∀ v, Nonempty (Ω v)]
  [msc : ∀ v, MeasurableSingletonClass (Ω v)]

theorem Bridge.not_identifiableUnder_of_idAlgorithm_false
    (G : PearlDoCalculus.DAG V) (U X Y : Finset V)
    (hU : ∀ u ∈ U, ∀ w, ¬ G.edge w u) (hX : X ⊆ Uᶜ) (hY : Y ⊆ Uᶜ)
    (hXY : ∀ y ∈ Y, y ∉ X) (fuel : ℕ) (hfuel : Fintype.card V + 1 ≤ fuel)
    (h : idAlgorithm fuel (Bridge.toSWIG G U hU) X (Y.image SWIGNode.random) = false) :
    ∃ F : Bridge.FinFamily V,
      (∃ M : Causalean.SCM V F.Ω, M.toSWIGGraph = Bridge.toSWIG G U hU ∧
        DiscreteID.StandardDiscretePositive M) ∧
      ¬ IdentifiableUnder (Bridge.toSWIG G U hU) (fun _ => True)
          DiscreteID.StandardDiscretePositive
          (interventionalQuery (Ω := F.Ω) X (Y.image SWIGNode.random))
```

The first conjunct (the class is inhabited) keeps the statement from being met by an
empty class, which difference 2 shows is possible. With (a) and `idAlgorithm_sound`,
(b) gives the converse that Causalean lacks. On a standard graph with root latents, if
`idAlgorithm` answers `false`, some finite `Ω` has an inhabited class in which the
effect is not identifiable.

Route: (a) turns `false` into `idCheck = false`. `Hedge.idCheck_false_hedge` gives a hedge
`F ⊊ F'`, and `Hedge.PM.hedge_not_ident` gives the two parity models with equal positive
observed laws and different effects. Three steps then translate them:

- **(b1) Trivial types off the hedge.** In the parity models, observed nodes outside `F'`
  are uniform and, it seems, read by no kernel inside `F'` (`Hedge/ParityModels`, "How",
  item 3) **[guess for "read by no kernel"]**. Re-type them as `PUnit`. A general lemma says
  that a vertex whose kernel ignores its parents and whose value no other kernel reads can
  be re-typed to `PUnit` without changing the laws of the other vertices, before or after
  `do`.
- **(b2) Noise into a latent parent.** Every observed node of `F'` has a latent parent: `F'`
  is c-connected with at least two nodes, and latents are roots **[guess, short]**. The
  only non-deterministic observed kernel inside `F'` is the noisy root `r0`
  (`PM.kfac_r0`). The other observed kernels in `F'` are indicators (`PM.kfac_obs`)
  **[read in our own code]**. Move `r0`'s noise into one latent parent: its value type becomes
  `Val U ℓ × ZMod 2`, with law uniform × `noise`. In general, a response-function lemma
  does this for any node with a latent parent. The noise type is the finite function type
  `(parent values → α v)`, with the product law of the kernels.
- **(b3) Our model as an SCM.** For a model whose observed kernels are point masses, define
  `Bridge.toSCM M : Causalean.SCM V α'` (`structFun` the point value, `latentDist` the
  kernel's `toMeasure`). Prove that the point masses of `obsKernel` and of
  `interventionalQuery` equal our `marginal Uᶜ` and `(doModel M X t).marginal Y`.

### (c) Optional: identifiability in the positive finite-discrete case

```lean
/-- (c1) Our identifiability for `α = F.Ω` gives Causalean's. -/
theorem Bridge.identifiableUnder_of_identifiable (F : Bridge.FinFamily V)
    (G : PearlDoCalculus.DAG V) (U X Y : Finset V) (hU : ∀ u ∈ U, ∀ w, ¬ G.edge w u)
    (hX : X ⊆ Uᶜ) (hY : Y ⊆ Uᶜ) (hXY : ∀ y ∈ Y, y ∉ X)
    (h : Identification.Identifiable G F.Ω Uᶜ X Y) :
    IdentifiableUnder (Bridge.toSWIG G U hU) (fun _ => True)
      DiscreteID.StandardDiscretePositive
      (interventionalQuery (Ω := F.Ω) X (Y.image SWIGNode.random))

/-- (c2) The converse, over all finite families: Causalean-identifiability for every
finite `Ω` gives `idCheck = true`, hence our identifiability for every `α`. -/
theorem Bridge.idCheck_of_identifiableUnder (G U X Y hU hX hY hXY)
    (h : ∀ F : Bridge.FinFamily V, IdentifiableUnder (Bridge.toSWIG G U hU) (fun _ => True)
      DiscreteID.StandardDiscretePositive
      (interventionalQuery (Ω := F.Ω) X (Y.image SWIGNode.random))) :
    IdAlgo.idCheck G U X Y = true
```

(c1) needs only the direction SCM → our model (`Bridge.ofSCM`: point-mass kernels at
observed nodes, `latentDist` as a `PMF` at latents), and (b3)'s mass lemmas. It does not
use hedges. (c2) is (b) and (a) in contrapositive. With `IdAlgo.idCheck_sound`, (c1) also
gives an independent proof of `idAlgorithm_sound` on graphs of the form `toSWIG G U hU`,
which is a useful cross-check of the two developments. A same-`Ω` converse of (c1) is not
targeted: Causalean's class is smaller than ours (difference 2), so identifiability in its
sense for one fixed `Ω` need not give ours for that `α`.

## 3. Main lemmas, risks, size

Sizes are rough guesses in lines of Lean, by comparison with this repository (35 000
lines in all; `IdAlgo.lean` with `identifyN`, `ccIn` and `idCheck` is about 300).

**(a) The checks agree. About 800–1500 lines.**
- `toSWIG` and its invariants. Their `cComponentOf` on `toSWIG` equals our
  `ccomp ∩ Uᶜ` (through their `mem_bidirectedBFS_iff_reachable` **[read: the theorem
  exists]**).
- Their `induce` and `inducedAncestral` on `toSWIG` against our `DAG.induce`, `ancIn`.
- The tight-set invariant (difference 7) and `ccIn`/`containingCComponent` on tight sets.
- The split graph: the observed part of `(splitMono X).dag.ancestralSet Y` equals
  `ancIn (cutIn G X) univ Y ∖ (U ∪ X)`. Its components equal our blocks `ccIn (cutIn G X) U S {y}`
  minus latents. Cutting the edges into `X` and splitting at `X` give the same
  c-components on the ancestors of `Y`, because a random `x ∉ Y` is not an ancestor in the
  split graph.
- Fuel: `cFactorReachableRecB` is stable from `card V + 1` on, and our `identifyN` at
  `card V + 1` matches it step by step.
- Risks: their definitions sit in `@[expose] public section` **[read]**, so they unfold, but
  `bidirectedBFS` has its own fuel, and `splitMono` is a sizeable construction
  (`Graph/SWIGSplitMono.lean`). Mismatch in edge cases (`Y = ∅`, `X = ∅`, isolated nodes)
  is easy to get wrong.

**(b) Non-identifiability. About 2 500–5 000 lines; the largest part.**
- (b1) the re-typing lemma for unread noise vertices; (b2) the response-function or
  noise-moving lemma; (b3) `toSCM` and the mass formulas for `obsKernel` and `doKernelY` on
  finite discrete types. Also `MeasurableSpace := ⊤` instances, `StandardBorelSpace` for
  finite discrete types (needed only to combine with `idAlgorithm_sound`) **[guess:
  Mathlib has it for countable discrete spaces]**, and `HEq` of the kernels.
- Risks:
  - (b3) is measure theory on the recursive, cast-laden `evalMap`. If Causalean lacks the
    finite factorisation lemma (difference 1), proving it is most of the work.
  - (b1) touches the internals of our parity models. The claim that no kernel inside `F'`
    reads the values outside `F'` needs to be checked in `Hedge/ParityModels`.
  - The universe of `Ω` (`Type` here, `Type*` there) is a small risk.

**(c) Optional. (c1) about 600–1 200 lines once (b3) exists; (c2) a few lines.**
- `ofSCM`, positivity transfer (`DiscretePositive` → our marginal positivity), and the
  `doModel`/`doKernelY` mass identity. These are the same identities as (b3), read in the
  other direction.

**Common risks.**
- **The module system.** Causalean is built with `requiresModuleSystem = true`, and its files
  start with `module` and `public import` **[read]**. A non-module file can import both:
  settled by the unit 0 build (section 6). A module file cannot import a non-module file
  (checked on 1 December 2026: Lean stops with ``cannot import non-`module` … from
  `module` ``), so a bridge written as a Causalean module needs this library as modules.
  Since v4.285 every library file is a module.
- **Name clashes.** Both libraries define `DAG` (`PearlDoCalculus.DAG`,
  `Causalean.Graph.DAG`), and both extend Mathlib namespaces (ours `Finset`, `PMF`,
  `ENNReal`; theirs `MeasureTheory`, `ProbabilityTheory`). A clash of full names would show
  at the first build **[guess: none expected]**.
- **A moving target.** Causalean changes quickly (its pipeline commits). The bridge must pin
  a commit and treat updates as separate steps.

## 4. Import closure and whether it fits this machine

Computed by following the `import` lines of the source, starting from
`Causalean.SCM.ID.DiscreteID.Checker`, which imports the query, `Identifiable`,
`Positive` and the whole recursive ID soundness proof **[read: computed from the files]**:

- **177 Causalean modules, about 54 800 lines**, plus 84 Mathlib modules named directly
  (Mathlib comes from the shared cache).
- **Neither FoML nor optlib is in the closure.** Both are vendored path dependencies in
  `third_party/` (500 KB and 200 KB) **[read]**, used elsewhere in Causalean (14 files import
  them), so Lake resolves them but does not build them.
- The graph part alone (`SWIG`, `CComponents`, `SWIGSplitMono`, `Induce`): 5 modules,
  about 2 600 lines. Enough for (a) except `idAlgorithm` itself, which sits at the end of
  the 177-module closure.
- **Dependency pins.** Mathlib, batteries, aesop, Qq, proofwidgets, importGraph, plausible,
  LeanSearchClient and Cli are at the same revisions in both manifests **[read]**. Causalean
  adds `checkdecls`, through FoML. So one Mathlib cache serves both.

**Does it fit?** This machine has 2 cores, about 4 GB RAM (plus 2 GB swap) and about 12 GB
of free disk at the time of writing.

- **Disk.** The CausalForge repository is about 600 MB checked out, of which 380 MB is
  `CausalSmith/` (not Lean). Lake clones the whole repository for a git dependency. The
  177 Causalean modules took **310 MB** of build output (measured in unit 0). **Fits**, as
  long as Mathlib is shared with this repository and not copied (section 6).
- **Time.** **14 minutes** for the first build under the settings of section 6 (measured).
- **Memory.** It fits under a 2500 MB cap with no OOM kills, though the cap was reached
  and some memory went to swap (measured, section 6).

## 5. Where the bridge lives

A **separate repository** (for example `PearlCausaleanBridge`), with:

- `lean-toolchain` `leanprover/lean4:v4.33.0`;
- `require PearlDoCalculus from git "https://github.com/Johaan70/PearlDoCalculus.git" @ "<tag>"`
  (a release tag of this repository, v4.281 or later);
- `require Causalean from git "https://github.com/Jiyuan-Tan/CausalForge.git" @ "<commit>"`
  (at present `a7085d8`);
- Mathlib last, at `db584cd6`. Causalean's lakefile explains that Mathlib must come last
  so that its pins win **[read]**.

Neither library depends on the other, and neither changes. This repository's frozen
files, gate and public statements are untouched. The bridge has its own gate: a full
build, no `sorry`, and `#print axioms` of the bridge theorems. An update of either side
is a separate, pinned step.

**Setup rule, from unit 0.** The bridge repository must share Mathlib and its dependencies
by symlinks to `~/PearlDoCalculus/.lake/packages`, and must **never run
`lake exe cache get`**. In unit 0 that command decompressed all of Mathlib again into the
new package directory, about 7 GB, even though the files were already present as hard
links. The symlink set-up itself has not yet been tried in a build **[guess that it
works]**.

## 6. Unit 0: the build experiment (30 November 2026)

No mathematics, and nothing committed to this repository. A minimal Lake package in
`~/bridge-test` (Lean `v4.33.0`) required this repository (`path ../PearlDoCalculus`),
Causalean (`path ../CausalForge`, commit `a7085d8`) and Mathlib `db584cd6`, in that order.
Its one file `BridgeTest.lean` imported `PearlDoCalculus.Hedge.Complete` and
`Causalean.SCM.ID.DiscreteID.Checker` and ran `#check` on `Hedge.idCheck_iff` and
`Causalean.SCM.ID.idAlgorithm_sound`. Results, measured:

- **The import works across the module system.** The file is not a module, and both
  `#check`s print the full statements. Lean gives one warning: Causalean "is designed for
  use with the module system; consider adding `module` to the start of this file". It is
  advice, not an error.
- **Build: 14 min 7 s** wall time, 3337 jobs, 0 errors. Run as
  `systemd-run --user --scope -p MemoryMax=2500M`, with `nice -n 19` and
  `LEAN_NUM_THREADS=1`, wrapped in `/usr/bin/time -v`. CPU time was 861 s user and 161 s
  system.
- **Memory: no OOM kills.** The scope's peak was the cap (2 621 440 000 bytes). The kernel
  reclaimed memory at the limit 3414 times and swapped at most 155 MB. The largest single
  process had a maximum resident set of 2 736 008 kB (`time -v`). This is above the cap,
  probably because it counts memory-mapped Mathlib files charged outside the scope.
- **177 Causalean modules, 310 MB** of build output in `~/CausalForge/.lake/build`; this
  repository's modules were reused, not rebuilt. The 606 warnings all came from Causalean's
  own files.
- **The disk lesson.** The package directory of `~/bridge-test` was made of hard links to
  this repository's `.lake/packages`, so that it would cost no disk. `lake exe cache get`
  nevertheless decompressed 8312 Mathlib files again, replaced the links with new files,
  and used about 7 GB. Free disk fell from 11 GB to 3.6 GB until the directory was
  removed. This repository's build was not affected: `lake build --no-build` still found
  all 2743 targets up to date. Hence the setup rule of section 5.
