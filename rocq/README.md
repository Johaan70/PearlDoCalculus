# The core in Rocq (phase V, unit V5)

An independent formalization of the core of the library, written in Rocq from the
published sources, not from the Lean files. The plan, the owner's decisions and the
progress are in [`docs/design-rocq.md`](../docs/design-rocq.md).

* **Toolchain:** Rocq 9.3.0 with MathComp 2.6.0 and Rocq's Stdlib 9.2.0, from the official
  image `mathcomp/mathcomp:2.6.0-rocq-prover-9.3`, pinned by digest in `check.sh`.
  Probabilities are in a general MathComp number field (`numFieldType`).
* **Where it builds:** only in GitHub Actions (`.github/workflows/rocq.yml`), on pushes
  that touch `rocq/`, on every tag, and by hand. Nothing is installed on the server.
* **The gate:** `check.sh` scans for forbidden constructs (`scan.py`), builds and audits
  the assumptions of the theorems in `audit.txt` (`build.sh`, in the image), and turns
  Rocq errors into annotations (`annotate.py`). It prints `ROCQ CHECK OK`.
* **The work branch** is `rocq-wip`. `ci_wait.sh SHA` waits for the run of a commit and
  prints its result and annotations through the public API, without a login.
* **Who writes it:** the subagent `rocq-writer` (`.claude/agents/rocq-writer.md`), in a
  sparse worktree that holds only `rocq/` and `.github/`.

| file | content |
|---|---|
| `theories/Graph.v` | R2: graphs with latent vertices, adjacency, parents, children, ancestors and descendants (reflexive), directed paths, acyclicity |
| `theories/DSep.v` | R2: paths with edge directions, colliders, blocking (Pearl09 Def. 1), d-separation of vertices and of pairwise disjoint sets (since V4), d-connection; sanity theorems (chain, fork, collider, adjacent vertices) |
| `theories/DSepCheck.v` | R2: the computable d-separation check and its reflection lemma `dsepP` |
| `theories/DSepExamples.v` | R2: the check on the chain, fork and colliders, by `vm_compute` |
| `theories/DepFun.v` | R3: assignments as dependent finite functions: the sum of a product over all of them, the update of one coordinate, agreement on a set |
| `theories/Model.v` | R3: SP08's probabilistic causal model on a graph (`pcm`), the solution of its equations, the probability of an event (SP08 p. 1944), marginals, conditionals, the submodel M_x of do(x) and P_x(y) (Pearl09 eq. (7)); sanity theorems |
| `theories/Factorization.v` | R3: the factorization (Pearl09 eq. (15)), the kernels as conditional probabilities, the truncated factorization under do(x) (Pearl09 eq. (17)) |
| `theories/Identifiable.v` | R4: positivity of the observed law, identifiability of P(y \| do(x)) in a graph (Pearl09 Def. 2, SP08 Def. 2), with the observed value sets of the two models identified; sanity theorem |
| `theories/Bow.v` | R4: the bow graph (SP08 Fig. 1 (a)), SP08's two models of the proof of Theorem 10 made positive, and the theorem that P(y \| do(x)) is not identifiable in it, for every number field |
| `theories/Criteria.v` | R5: back-door and front-door paths, the back-door criterion (Pearl09 Def. 3), the front-door criterion (SP08 p. 1949), each for pairwise disjoint sets (since V4), and their computable checks with reflection lemmas |
| `theories/Adjustment.v` | R5: general lemmas for the formulas: sums over the values of vertices, locality and normalization of the kernels, positivity of marginals, P_x(y) as a sum of truncated products |
| `theories/BackDoor.v` | R5: the back-door graph Z → X, Z → Y, X → Y; {Z} satisfies the back-door criterion; the back-door formula (Pearl09 eq. (25)) in every model on it with a positive observed law |
| `theories/FrontDoor.v` | R5: the front-door graph (SP08 Fig. 2 (e)); {Z} satisfies the front-door criterion and no set the back-door criterion; the front-door formula in every model on it with a positive observed law |
| `theories/Transport.v` | R5b: two models with identified observed value sets and equal observed laws have equal marginals and conditionals on observed vertices at corresponding assignments (sums carried along the identification) |
| `theories/FrontDoorId.v` | R5b: the front-door effect is identifiable (Pearl09 Def. 2), derived from the front-door formula, for every number field |
| `theories/MixedGraph.v` | R6: mixed graphs on vertices that are natural numbers, induced subgraphs, G_{X̄}, ancestors (`AnP`), districts and C(G) (`districtP`, `CP`, `district_eq`), the latent projection of a corpus graph; computable, with reflection lemmas |
| `theories/IdAlgorithm.v` | R6: the ID algorithm of SP08 Fig. 4, lines 1–7: one step (`id_step`), the recursion with fuel (`ID`), the proof that the fuel suffices (`ID_total`, `ID_terminates`), the check `id_check` and its corpus form `id_case_check` (an `option bool`: `None` rejects a graph whose latent vertices have parents, since V4) |
| `theories/IdExamples.v` | R6: the ID check on the graphs of SP08 Figs. 1, 2, 3 and 6 and R5's back-door graph, against the paper's stated answers, and the run of ID on Fig. 3 (a), by `vm_compute` |
| `theories/Reach.v` | R7: `iter_fix` (iteration stopping at a fixpoint) and `reach_to` (reachability to a list), with their correctness theorems |
| `theories/DSepFast.v` | R7: the fast d-separation check by a search over walks, `dsepfP` (it reflects R2's `dsep`), `dsepf_dsepb` (it equals R2's `dsepb`); the acyclicity check `acyclicbP` |
| `theories/CorpusGraph.v` | R7: a corpus graph as an R2 graph (`cgraph`), its d-separation and acyclicity checks with reflection lemmas |
| `theories/IdFast.v` | R7: the ID check with tabulated relations and each set computed once, `id_case_fastE` (it equals R6's `id_case_check`) |
| `theories/CorpusFormat.v` | R7: the types of the corpus format (`CORPUS.md` section 6) |
| `theories/VTree.v` | R8: value trees, the tables of the formula check (`vget_build`, `vget_upd`) |
| `theories/FormulaSem.v` | R8: the semantics of the formula cases over a record of field operations: models (SP08 Def. 1), their solutions under do(x), P_x(w) (SP08 p. 1944), the value of a formula (`CORPUS.md` 5.3), the shortcuts of the check (tables of M_x, their marginals, a table per subformula), and the evaluation of a case in a model |
| `theories/FormulaQ.v` | R8: the field operations on Stdlib's rationals `Q`, used by the check |
| `theories/FormulaList.v` | R8: lemmas on value lists, environments, one pass along a topological order, aggregated weights, marginals (`marg_wq`), the memo of subformulas |
| `theories/FormulaR.v` | R8: the field operations in a MathComp number field; laws over a common denominator (`law_sum1`) |
| `theories/FormulaLink.v` | R8: a corpus model as an R3 model (`cpcm`); the computed solution is R3's (`csol_sol`) and the computed P_x(w) is R3's `Pdo` (`px_def_Pdo`) |
| `theories/FormulaFast.v` | R8: the shortcuts equal the direct definitions (`px_fast_def`, `ptab_ofE`, `dpt_spec`, `model_positive_spec`); every result of the evaluation of a case over R is the formula's value and R3's P_x(y) (`model_eval_spec`) |
| `theories/CorpusCheck.v` | R7, R8: well-formedness of the cases, the formula check (reasons 0, 1, 2) and its details (`formula_details`), the failure list `corpus_failures`, the pass rule `corpus_ok`, and what a passing corpus guarantees |
| `theories/CorpusSample.v` | R7, R8: a sample corpus from the papers with negative controls (one of them a formula case), the back-door, front-door and napkin formulas in positive models, malformed cases, zero denominators, and the checker on them, by `vm_compute` |
| `theories/FrontDoorReadings.v` | V4 response 4: the examples of reading 22, by `vm_compute`: SP08's literal "no back-door paths from X to Z" fails on its own Fig. 2 (e); a graph with two treatments where the front-door criterion holds but SP08's literal first condition does not, and ID identifies the effect |
| `theories/IdLine5.v` | V4 response 5: the test of line 5 of ID against SP08's "C(G) = {G}": C(G) is empty only for an empty graph, a single c-component is all of G, and the two tests agree on a nonempty graph |
| `theories/IdReadings.v` | V4 response 6: the examples of readings 26, 33 and 57, by `vm_compute`: line 4 read for k = 1 would call ID on its own input on the bow; both corrections of "C(G \ {X}) = {G}" hold on Fig. 3 (a); with an arc W2 ↔ Y2 added to Fig. 3 (a) the run is the paper's |
| `corpus/Run.v` | R7, R8: the runner for the exported corpus `CorpusData.v` (logical path `PearlCorpus`; not in `_CoqProject`); prints the failure list, then the details of the failing formula cases (before the theorem, so that they appear when it fails) |
| `corpus_check.sh` | R7, R8: the corpus check in CI (`.github/workflows/rocq-corpus.yml`): builds `rocq/` in the pinned image, compiles the corpus exported by `verification/RocqCorpus.lean` and `corpus/Run.v`; prints `ROCQ-LEAN AGREEMENT OK` or `FAILED` (written by the main session) |
| `corpus/report.py` | R7, R8: turns the printed failure list into the job summary and annotations, with the text of each failing case; reports every zero denominator (written by the main session) |
| `SOURCES.md` | R1: the source text (quoted, with paper and page) of every concept of R2–R6 |
| `CORPUS.md` | R1, R7: the format of the corpus the Lean side exports for the checker (R7–R8), format version 2 |
| `DEFINITIONS.md` | an index, then each concept of R2–R8, its source and its Rocq definition; the readings taken and their status |
