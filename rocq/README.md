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
| `SOURCES.md` | R1: the source text (quoted, with paper and page) of every concept of R2–R6 |
| `CORPUS.md` | R1: the format of the corpus the Lean side exports for the checker (R7–R8) |
| `DEFINITIONS.md` | each concept, its source and its Rocq definition; the readings taken |
