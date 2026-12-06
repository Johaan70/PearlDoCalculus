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
| `theories/DSep.v` | R2: paths with edge directions, colliders, blocking (Pearl09 Def. 1), d-separation of vertices and sets; sanity theorems (chain, fork, collider, adjacent vertices) |
| `theories/DSepCheck.v` | R2: the computable d-separation check and its reflection lemma `dsepP` |
| `theories/DSepExamples.v` | R2: the check on the chain, fork and colliders, by `vm_compute` |
| `theories/DepFun.v` | R3: assignments as dependent finite functions: the sum of a product over all of them, the update of one coordinate, agreement on a set |
| `theories/Model.v` | R3: SP08's probabilistic causal model on a graph (`pcm`), the solution of its equations, the probability of an event (SP08 p. 1944), marginals, conditionals, the submodel M_x of do(x) and P_x(y) (Pearl09 eq. (7)); sanity theorems |
| `theories/Factorization.v` | R3: the factorization (Pearl09 eq. (15)), the kernels as conditional probabilities, the truncated factorization under do(x) (Pearl09 eq. (17)) |
| `theories/Identifiable.v` | R4: positivity of the observed law, identifiability of P(y \| do(x)) in a graph (Pearl09 Def. 2, SP08 Def. 2), with the observed value sets of the two models identified; sanity theorem |
| `theories/Bow.v` | R4: the bow graph (SP08 Fig. 1 (a)), SP08's two models of the proof of Theorem 10 made positive, and the theorem that P(y \| do(x)) is not identifiable in it, for every number field |
| `theories/Criteria.v` | R5: back-door and front-door paths, the back-door criterion (Pearl09 Def. 3), the front-door criterion (SP08 p. 1949), and their computable checks with reflection lemmas |
| `theories/Adjustment.v` | R5: general lemmas for the formulas: sums over the values of vertices, locality and normalization of the kernels, positivity of marginals, P_x(y) as a sum of truncated products |
| `theories/BackDoor.v` | R5: the back-door graph Z → X, Z → Y, X → Y; {Z} satisfies the back-door criterion; the back-door formula (Pearl09 eq. (25)) in every model on it with a positive observed law |
| `theories/FrontDoor.v` | R5: the front-door graph (SP08 Fig. 2 (e)); {Z} satisfies the front-door criterion and no set the back-door criterion; the front-door formula in every model on it with a positive observed law |
| `theories/Transport.v` | R5b: two models with identified observed value sets and equal observed laws have equal marginals and conditionals on observed vertices at corresponding assignments (sums carried along the identification) |
| `theories/FrontDoorId.v` | R5b: the front-door effect is identifiable (Pearl09 Def. 2), derived from the front-door formula, for every number field |
| `theories/MixedGraph.v` | R6: mixed graphs on vertices that are natural numbers, induced subgraphs, G_{X̄}, ancestors (`AnP`), districts and C(G) (`districtP`, `CP`, `district_eq`), the latent projection of a corpus graph; computable, with reflection lemmas |
| `theories/IdAlgorithm.v` | R6: the ID algorithm of SP08 Fig. 4, lines 1–7: one step (`id_step`), the recursion with fuel (`ID`), the proof that the fuel suffices (`ID_total`, `ID_terminates`), the check `id_check` and its corpus form `id_case_check` |
| `theories/IdExamples.v` | R6: the ID check on the graphs of SP08 Figs. 1, 2, 3 and 6 and R5's back-door graph, against the paper's stated answers, and the run of ID on Fig. 3 (a), by `vm_compute` |
| `SOURCES.md` | R1: the source text (quoted, with paper and page) of every concept of R2–R6 |
| `CORPUS.md` | R1: the format of the corpus the Lean side exports for the checker (R7–R8) |
| `DEFINITIONS.md` | each concept, its source and its Rocq definition; the readings taken |
