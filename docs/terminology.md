# Terminology: the standard terms and the names used here

*For a reader who knows the literature on counterfactual identification and wants to find a
notion in this repository. Written at tag `v4.446` (unit D1), revised at `v4.447` (unit D2). The
companion document is [reviewers-guide.md](reviewers-guide.md), which says what is proved, checked,
searched and conjectured, in these terms.*

The standard terms are those of

* **SP08**: I. Shpitser and J. Pearl, "Complete Identification Methods for the Causal
  Hierarchy", *Journal of Machine Learning Research* 9 (2008), 1941–1979
  ([jmlr.org](https://www.jmlr.org/papers/v9/shpitser08a.html)).

Every term was looked up in the text of the published PDF. The column "in SP08" gives a page
where the term stands, or says **not in SP08**. Three other sources are cited for terms that
SP08 does not have:

* **MSR19**: D. Malinsky, I. Shpitser and T. Richardson, "A Potential Outcomes Calculus for
  Identifying Conditional Path-Specific Effects", AISTATS 2019,
  [arXiv:1903.03662](https://arxiv.org/abs/1903.03662).
* **SRR20**: I. Shpitser, T. Richardson and J. Robins, "Multivariate Counterfactual Systems and
  Causal Graphical Models", [arXiv:2008.06017](https://arxiv.org/abs/2008.06017). Pages are those
  of the PDF of version 2.
* **CLB21**: J. Correa, S. Lee and E. Bareinboim, "Nested Counterfactual Identification from
  Arbitrary Surrogate Experiments", NeurIPS 2021.

Files are given relative to `PearlDoCalculus/`, and Lean names without the prefix
`PearlDoCalculus.Ctf.` where the file is under `Ctf/`.

## 1. Terms that are not in SP08

| term | what was found |
|---|---|
| **consistency** | **Not in SP08 under this name.** It is MSR19's Proposition 1 (p. 2), whose form is the one used here: for disjoint `A` and `B`, if `B(a) = b` then `V(a, b) = V(a)`, for every variable `V` outside `A` and `B`. SRR20 has the same property (eq. 2, p. 8). The name is also used for the special case `a = ∅`, `B = b` implies `V(b) = V` (MSR19, footnote 2); `Ctf.consistency` (`Ctf/Axioms.lean`) is that case. SP08 has the same fact as the Axiom of Composition (named pp. 1946 and 1960) and uses it in Lemma 24 (p. 1958). |
| **rule 3** of the potential-outcomes calculus | **Not in SP08**, where "rule 3" is the third rule of the do-calculus (p. 1947). The potential-outcomes rule is in MSR19 (section 4) and SRR20 (p. 16): `p(Y(x, z)) = p(Y(x))` when no `z` is an ancestor of `Y` in the graph where `x` and `z` are set. The derivations here use the stronger form, equality of the two *variables*, which SRR20 states in its footnote 23 (p. 16). |
| **potential-outcomes calculus**, potential outcome | **Not in SP08**; MSR19 and SRR20. SP08 says *counterfactual*. |
| **zero-probability query** | **The phrase is not in SP08.** SP08 says that γ is *inconsistent* "and so `P(γ) = 0`" (p. 1959), that make-cg returns INCONSISTENT (p. 1959), and that line 2 of ID\* returns "probability 0" (p. 1962). |

## 2. Models, graphs and queries

| standard term | in SP08 | name here (file) | difference in meaning |
|---|---|---|---|
| causal diagram | p. 1944 | `DAG V` with a set `U` of latent vertices; `ADMG V` with bidirected arcs (`DAG.lean`, `ADMG/Defs.lean`) | The counterfactual files work on a DAG with the latent vertices shown, not on bidirected arcs; a latent may have any number of children. The theorems named `_exo` drop the assumption that latents are roots. |
| causal model, with functions `F` and `P(u)` | p. 1944 | `SCM`, `Profile`, `eval` (`Ctf/Model.lean`) | A unit `u` is one response function per vertex, latent vertices included, drawn independently; value sets are finite. |
| submodel `M_x`; `Y_x` | p. 1944 | `SInterv` (a subscript), `SAtom.sub` (`Ctf/Query.lean`) | The same. Values are *labels*; an interpretation maps labels to values, so a query says only which values are equal. |
| counterfactual event `y_x` | p. 1944 | `SAtom` (`Ctf/Query.lean`) | The same: a vertex, a subscript, a value. |
| conjunction of counterfactual events `γ`, `δ` | p. 1944 | `SQuery`, a list of `SAtom` (`Ctf/Query.lean`) | The same. Only observed variables may occur, in events and in subscripts (`SQuery.Observed`). |
| `P*`, the set of all experiments | p. 1956 | `AgreeStar` (`Ctf/Query.lean`) | `AgreeStar` says that two models have the same `P*`. |
| `P(γ)` identifiable from `P*` | Def. 2, p. 1945 | `CtfIdentifiable` (`Ctf/Query.lean`) | Equal in any two models with the same `P*`; a positive observed law is assumed. |
| `P(γ \| δ)` identifiable from `P*` | Def. 2, p. 1945 | `CtfIdentifiableCond` (`Ctf/Idc.lean`); `IdcAll` (`Ctf/IdcAmended.lean`) | The *value* `P(γ \| δ)` agrees in any two such models in which `δ` has positive probability. `IdcAll`: for every choice of finite value sets. |
| removing redundant subscripts | p. 1963 | `minimize` (`Ctf/Ancestral.lean`) | Done to every event from the start, not only where ID\* needs it. |

## 3. Parallel worlds, merging, and the counterfactual graph

| standard term | in SP08 | name here (file) | difference in meaning |
|---|---|---|---|
| parallel worlds graph; for two worlds, twin network graph | pp. 1957, 1955 | **the twin graph**, `twinG` (`Ctf/Twin.lean`) | Despite its name here, it has any number of worlds. It keeps only the ancestors of the query's events, with redundant subscripts removed, and the `U` nodes are replaced by one node per vertex, latent or observed, for its response function, shared by all worlds. Its nodes are **not** merged: it is not the counterfactual graph. |
| two nodes are the same random variable (Lemma 24) | p. 1958 | `Merged`, `Merged.eval_eq` (`Ctf/Merge.lean`) | **Merges**: the equalities forced by the events `E` given as evidence, closed under "all parents equal". `Merged.eval_eq` is Lemma 24 for the whole closure, unit by unit. |
| merging nodes into one (Lemma 25) | p. 1958 | `Rewrite`, `idcAll_of_rewrite`, `idcAll_of_rewrite_check` (`Ctf/Merge.lean`) | Here a merge *rewrites an event* of γ to another subscript of the same variable, and keeps the query's value. The graph is left alone. |
| the same, on the events of δ | no separate term | `cond_eq_of_split`, `idcAll_of_split`, `idcAll_of_split_check` (`Ctf/MergeDelta.lean`) | δ's events are rewritten with the merges that δ itself forces; then the part of δ that is independent of the rest of the query is dropped. |
| make-cg | Fig. 10, p. 1959 | `makeCg` (`Ctf/Graph.lean`) | Run with redundant subscripts already removed. Returns `none` for INCONSISTENT. |
| counterfactual graph `G_γ` | p. 1959 | `Cg`, `cgNodes`, `cgClass`, `cgKnown`, `cgPar` (`Ctf/Graph.lean`) | A node is the class of merged copies. Parents fixed by a subscript are not drawn as nodes. |
| INCONSISTENT; `P(γ) = 0` | p. 1959 | **`zeroQ`** (`Ctf/Check.lean`); `makeCg_eq_none_iff`, `prob_eq_zero_of_inconsistent` (`Ctf/Graph.lean`) | `zeroQ` is true exactly when make-cg returns INCONSISTENT; it also covers line 2 of ID\* (an event `x_x'`). It implies that the probability is 0 in every model. |
| counterfactuals linked by a C-component of `G_γ` | Def. 9, p. 1947 | `comp`, `comps` (`Ctf/Check.lean`) | C-components of the vertices that occur, not of the merged nodes. |

## 4. ID\* and IDC\*

| standard term | in SP08 | name here (file) | difference in meaning |
|---|---|---|---|
| ID\* | Fig. 12, p. 1961 | `idStar`, `idStar_iff` (`Ctf/IdStar.lean`) | With three repairs of the text as printed, all argued for in [design-phase4.md](design-phase4.md), section 3: redundant subscripts removed before line 8 (G1), line 6's subscripts read from each node's own parents (G2), and when line 6 applies (G3). |
| "ID\* does not fail" | line 8, p. 1961 | **`ctfCheck`** (`Ctf/Check.lean`) | `ctfCheck = zeroQ \|\| def6`, where `def6` is CLB21's Definition 6. It is true exactly when `idStar` returns an expression (`idStar_eq`, `Ctf/IdStar.lean`). It answers yes or no, and gives no expression. |
| IDC\* | Fig. 12, p. 1961 | `idcStar` (`Ctf/Idc.lean`), `idcStarA` (`Ctf/IdcAmended.lean`), **`idcStarM`** (`Ctf/IdcMerged.lean`) | Three versions, each extending the one before. Each answers yes or no, not with an expression. See the next table. |
| UNDEFINED | p. 1961 | none | Where SP08 returns UNDEFINED, `idcStarA` and `idcStarM` answer yes: no model gives δ positive probability, so identifiability holds vacuously. |
| FAIL | p. 1961 | the answer `false` | For `idcStarA` and `idcStarM` a FAIL is proved to mean "not identifiable" only outside the **residual** (section 5). |

**The five lines of IDC\*, side by side.** γ′ and δ′ are the current conjunctions.

| line | SP08, Fig. 12 | `idcStarA` (`Ctf/IdcAmended.lean`) | `idcStarM` (`Ctf/IdcMerged.lean`) | difference |
|---|---|---|---|---|
| 1 | if `ID*(G, δ) = 0`, return UNDEFINED | `zeroQ` of δ: yes | as `idcStarA` | The answer is yes, not UNDEFINED. |
| 2 | `(G′, γ′ ∧ δ′) = make-cg(G, γ ∧ δ)` | `dropImplied` (`Ctf/CondExact.lean`): drop the events of γ that the rest of the query implies | as `idcStarA` | **Not the same step.** Here line 2 merges nothing that line 4 can use. |
| 3 | if INCONSISTENT, return 0 | `zeroQ` of `γ′ ∧ δ`: yes; also yes if γ′ is empty | as `idcStarA` | The second answer (value 1) has no counterpart in SP08. |
| M | (part of line 2) | none | `mergeStep`: rewrite δ's events by the merges that the rest of δ forces, then γ's by those that δ and the rest of γ force; then drop the events of δ that share no random part with γ, directly or through other events of δ | `idcStarM` regains here what make-cg does in SP08, and cancels an independent part of δ. The cancellation has no counterpart in Fig. 12. |
| 4 | if some `y_x` in δ′ has `(Y_x ⊥ γ′)` in `G′` without the edges out of `y_x`, move it to the subscripts and start again | `test4`, `step4` (`Ctf/Idc.lean`) | as `idcStarA`, after M | The separation is tested **given the other events of δ′**, and in the unmerged parallel worlds graph (`twinG`); the event is moved into the subscripts of δ′ too, not only of γ′. As we read Fig. 12 it has neither; that is the suspected erratum G4 ([reviewers-guide.md](reviewers-guide.md), item P11). |
| 5 | `P′ = ID*(G, γ′ ∧ δ′)`; return `P′ / P′(δ)` | `line5A`: yes if `ctfCheck` holds for `γ′ ∧ δ′` and for `δ′` | as `idcStarA` | No expression is built. ID\* is asked separately about δ′, where SP08 sums `P′`. |

In Lean, lines 1 to 5 are one recursive function each, `idcStarAN` and `idcStarMN`; the pair that
line 5 receives is `line5Pair` and `line5PairM`.

## 5. Notions of this repository, with no term in SP08

These names are the repository's own. The standard terms can describe them, not name them.

| name here | in SP08 | Lean name (file) | meaning in the standard terms |
|---|---|---|---|
| **the residual** | **no term** | `Residual` (`Ctf/IdcAmended.lean`) | IDC\* fails at line 5, and ID\* fails both on `γ′ ∧ δ′` and on `δ′`. When ID\* fails on just one of them, the query is proved not identifiable: the classes **L1** (it fails on `γ′ ∧ δ′`) and **L2** (on `δ′`). |
| **case J** and **Lemma J** | **no term** | `lemmaJ`, `caseJ`, `not_idcCond_of_caseJ` (`Ctf/LemmaJ.lean`) | Take a pair of models that shows `P(γ′ ∧ δ′)` not identifiable, where `γ′ ∧ δ′` has probability 0 in one and positive probability in the other. If δ′ is possible in the first too, the same pair shows that `P(γ′ \| δ′)` is not identifiable: it is 0 in one model and positive in the other. |
| **case D** | **no term** | residual and `caseJ` false (`Ctf/LemmaJ.lean`) | The rest of the residual: in every such pair that the completeness proof of `ctfCheck` builds, δ′ has probability 0 in the first model, so Lemma J says nothing. No theorem covers case D in general. |
| **conjecture R** | **no term** | stated in [design-phase4b.md](design-phase4b.md), section 3.4 | Every residual query of `idcStarA` is not identifiable for some value sets. **False.** |
| **conjecture R_M** | **no term** | stated in [design-phase4b.md](design-phase4b.md), section B14.9 | Every FAIL of `idcStarM` means not identifiable for some value sets. Open. |

## 6. The derivation style of the potential-outcomes calculus

| standard term | in SP08 | name here (file) | difference in meaning |
|---|---|---|---|
| rule 3 (exclusion) as an equality of variables: `Y_{x,z} = Y_x` when `Z` is not an ancestor of `Y` once `X` is set | **not in SP08** (section 1) | `eval_instSub_minimize` (`Ctf/Query.lean`); the constructors `Merged.set` and `Merged.parents` (`Ctf/Merge.lean`) | Holds for every unit. `Merged` builds it parent by parent. |
| consistency: `Z_x = z` implies `Y_x = Y_{x,z}` | **not in SP08 under this name** (section 1; MSR19, Proposition 1); as Composition, pp. 1946 and 1960 | the constructors `Merged.obs` and `Merged.parents` (`Ctf/Merge.lean`) | Holds for every unit in which `Z_x = z`. `Merged.obs` is the case `Y = Z`, which Proposition 1 leaves out and which holds because `Z_{x,z} = z`; `Merged.parents` carries it on to descendants. |
| independence of counterfactuals with no random part in common | p. 1944 (the `U` variables) | `readsAt`, `SQuery.reads`, `prob_append_of_disjoint` (`Ctf/Merge.lean`) | Decided from the set of random parts (response functions and latents) that an event can depend on. |
| Axiom of Effectiveness, `X_x = x` | pp. 1946, 1962 | `Merged.set` (`Ctf/Merge.lean`); line 2 of ID\*, inside `zeroQ` (`Ctf/Check.lean`) | The same. |
| do-calculus rule 2, on the parallel worlds graph | p. 1946; p. 1963 for line 4 | `twin_rule2` (`Ctf/Twin.lean`) | The same rule, for copies in several worlds. |
