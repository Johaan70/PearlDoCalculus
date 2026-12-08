# Design note: an independent formalization of the core in Rocq

*Phase V, unit V5. Design note, v4.379. No Rocq code is written before the owner approves
this note.*

## 0. What this unit is for

The Lean library proves that its check `idCheck` says yes exactly when an effect is
`Identifiable`. That theorem is worth something only if `Identifiable`, the causal model,
`do` and d-separation mean what the literature means. Units V1 to V3b checked that from
three sides:
* V1: a second kernel checks the proofs;
* V2: Python references check the computed answers;
* V3, V3b: a reader checks the definitions against the sources.

None of these gives a second *formal* reading of the definitions, one in which theorems
can be proved. This unit writes the core definitions again in Rocq (formerly Coq), from the
published sources, and proves the textbook facts about them there. A corpus of answers
computed by Lean is then checked against the Rocq definitions by computation, in CI.

The roadmap's item "Restatement in a second system" (section "Throughout") is this unit.

## 1. Toolchain

**Versions.** As found on 5 December 2026 (unit R0 checks them again and pins them):
* **Rocq 9.2** (9.2.0, released 27 March 2026). One secondary source names a 9.3.0 of
  September 2026, which the Rocq release page does not list; R0 settles which is current.
  If the MathComp images exist only for 9.1, R0 uses 9.1. Nothing in this design needs a
  feature newer than 9.0.
* **MathComp 2.5** (the packages `rocq-mathcomp-ssreflect`, `-algebra`, `-fingroup` as
  needed): finite types, `bigop` for finite sums and products, ordered fields (`ssrnum`),
  `fingraph` for reachability.
* **Rocq's Stdlib** (`rocq-stdlib`, a separate package since 9.0), only for `QArith`, the
  rationals with binary integers, used by the corpus checker (section 4).

**Not chosen: infotheo and MathComp-Analysis.** infotheo is a good library of finite
probability, and using its distributions would make the probability layer independent of
both us and Lean. Its distributions `{fdist R A}` need `R : realType`, from MathComp-Analysis.
That has two costs:
* every statement would rest on MathComp-Analysis's classical axioms (functional and
  propositional extensionality, constructive indefinite description);
* a `realType` cannot be computed with, so the corpus would need a second, computable
  layer anyway.

What this unit needs from probability is small: finite sums and products in an ordered
field. A distribution is a function into the field, non-negative and summing to 1. So the
recommendation is MathComp only, with the probabilities in an arbitrary
`R : numFieldType` (an ordered field). The definitions and the sanity theorems then hold
for every such `R`, the rationals and the reals included, with no axiom at all. This is
owner question Q1.

**Computing.** MathComp's `rat` is built on unary natural numbers, too slow for rational
probabilities with large denominators. The corpus evaluator is written once over a record of
field operations, so the same code is evaluated over `R` in proofs and over Stdlib's `Q`
in the corpus. Agreement is then exact: no floating point, unlike V2's 10⁻⁹.

**Where it runs.** On GitHub Actions only, in `.github/workflows/rocq.yml`:
* the job uses `rocq-community/docker-coq-action` with the official `mathcomp/mathcomp`
  image for the chosen Rocq version, pinned by its digest;
* it runs on pushes that touch `rocq/`, on every tag, and by hand.

Nothing is installed on this server. Docker is present here, but the image is 2 to 3 GB
and the disk has 7.7 GB free, which the owner's 6 GB floor does not allow.

**The edit loop without a local Rocq.** The writer pushes to a work branch (`rocq-wip`).
The workflow turns every Rocq error into a GitHub annotation (file, line, message), and
the public API serves annotations without a login, so the writer reads them with `curl`.
A round trip is likely 3 to 6 minutes. This is the second largest risk (section 6). If it
proves too slow, a capped local install (opam, about 1.5 GB, `MemoryMax=2500M`) is the
fallback, only with the owner's consent (Q3).

**The Rocq gate.** `rocq/check.sh`, run in CI before every commit that touches `rocq/`,
the counterpart of `scripts/check.sh`:
* the build completes with no error;
* no `Admitted`, `admit`, `Axiom`, `Parameter`, `Conjecture`, top-level `Hypothesis`,
  `native_compute`, `Unset Guard Checking`, `Unset Positivity Checking`,
  `Unset Universe Checking` or `Extraction` outside comments;
* `Print Assumptions` of every main theorem prints `Closed under the global context`.

`vm_compute` is allowed: its result is checked by the kernel's own conversion, which is
part of Rocq's trusted base, as kernel reduction is of Lean's. `native_compute` is not,
since it adds the OCaml compiler to the trusted base, as `native_decide` would in Lean.

## 2. Independence

**The rule.** The Rocq definitions are written from the published sources only:
* Pearl (2009), "Causal inference in statistics: An overview";
* Shpitser and Pearl (2008), JMLR, and (2006), UAI;
* Richardson, Evans, Robins and Shpitser (2023), with its supplement.

The writer of Rocq code does not read:
* the Lean files;
* the Lean blocks and "choices to check" of `docs/definitions.md`;
* the design notes;
* the V2 references in `verification/`.

**How the rule is kept.**
1. **A source pack first** (unit R1): `rocq/SOURCES.md` quotes, from the papers, each
   definition the Rocq code will state, with page numbers, and nothing else. It is typed
   from the papers, not copied from `docs/definitions.md`.
2. **Fresh sessions and a separate agent.** The Rocq code is written in new sessions, by a
   new subagent `rocq-writer` (`.claude/agents/rocq-writer.md`). It works in a sparse
   checkout that holds only `rocq/` and `.github/`, with permission rules that deny reading
   `PearlDoCalculus/`, `docs/` and `verification/`. This session, which has read
   `docs/definitions.md`, writes no Rocq code.
3. **Blind order.** All Rocq definitions (units R2 to R6) are written and tagged before
   the Lean exporter of the corpus exists. The first comparison is then blind, and neither
   side has been adjusted to the other.
4. **Changes after the first run cite a page.** A Rocq definition changed after the first
   corpus run must cite a page of a source as the reason, not a corpus case. Every such
   change is logged in `rocq/DEFINITIONS.md`.
5. **Different formulations where the sources allow them,** so that a shared slip has to
   happen twice in different shapes:

   | concept | Lean | Rocq |
   |---|---|---|
   | acyclicity | a rank that increases along edges | no directed cycle (Pearl) |
   | d-separation | walks, proved equal to paths | simple paths, Pearl09 Def. 1 |
   | causal model | a kernel per vertex; the joint by recursion on the rank | SP08 Def. 1: functions and independent noise; the joint is the law of the solution (SP08 p. 1944) |
   | factorization | a lemma | a theorem in Rocq, Pearl09 eq. (15) |
   | ID check | Tian's non-recursive form (RERS Thm. 48) | SP08 Fig. 4, lines 1–7, recursively |
   | names | Lean's | the papers' |

   The structural definition of the model (row 3) is owner question Q2.
6. **A reading sheet.** `rocq/DEFINITIONS.md` sets each Rocq definition beside its quote.
   For each ambiguous sentence it records which reading was taken, *before* anyone compares
   with `docs/definitions.md`. Then the owner can read three columns for each concept: the
   source, Rocq, Lean.

**What this does not achieve.** The same model family writes both formalizations. The
clean room prevents copying; it does not prevent the same misreading of the same
sentence. Two models trained alike tend to resolve an ambiguity the same way: whether a
hedge's roots come from the smaller forest; whether "X only occur in F" means that `X`
meets `F`; positivity; walks or paths. This repository has a record of such slips: V2's
hedge reference first misread SP08's Def. 15, and V3 found wrong citation numbers. So
Rocq-Lean agreement is evidence that the two readings agree, not that both are right. The
defences against a shared misreading are:
* the different formulations above;
* the owner's own comparison with the sources;
* the adversarial review by a model from another family that the roadmap already requires.

This unit does not replace any of them. The note recommends a review of the Rocq
definitions by another family between R6 and R7, before the first corpus run (Q4).

## 3. Scope, in order of value

All definitions are over a finite vertex set `'I_n`, with value sets `'I_k`.

**S1. The core definitions.** The bulk of the unit's value.
* A DAG with latent vertices: an edge relation, acyclic, and a set `L` of latents (RERS's
  hidden-variable DAG, p. 343). Parents, ancestors, descendants.
* d-separation: Pearl09 Def. 1, by simple paths.
* A causal model with finite value sets: SP08 Def. 1, a function for each vertex of its
  parents and its own noise, and independent finite noise with a law in `R`. The joint law
  of all vertices is the law of the solution. Marginals, and conditionals `P(y | z)` where
  `P(z) > 0`.
* The do-model: SP08's submodel, with the function of each vertex of `X` replaced by the
  constant (Pearl09 eq. (7)).
* `Identifiable`: Pearl09 Def. 2, for the class of models on `G` with given value sets
  and positive observed law (SP08 p. 1962). It says: any two models with the same
  observed law give the same `P(y | do(x))`, for every `y` and `x`.

**S2. The ID check as a computable function.** SP08 Fig. 4, lines 1–7, as a decision
on `(G, L, X, Y)`, with c-components and ancestors computed. Termination is by the size
of the graph. Also computable d-separation, by enumeration of simple paths, proved equal
to the definition.

**S3. Sanity theorems proved in Rocq,** for every ordered field `R`:
* d-separation: a chain is open given `∅` and blocked given its middle vertex; a collider
  is blocked given `∅` and opened given itself or a descendant; a fork as a chain;
* Pearl09's eq. (15) as a theorem: the joint law is the product of the conditional laws
  `P(vᵢ | paᵢ)`; and the truncated product (eq. (17)) under `do`;
* the bow is not identifiable: two explicit models with binary values, the same positive
  observed law and different `P(y | do(x))`;
* the back-door formula `P(y | do(x)) = Σ_z P(y | x, z) P(z)` on the back-door graph;
* the front-door formula `P(y | do(x)) = Σ_m P(m | x) Σ_{x'} P(y | x', m) P(x')`, both in
  every model with a positive observed law;
* the ID check, by `vm_compute`: no on the bow, yes on the front door, the back door and a
  graph that needs the recursion of line 7; on the graphs of SP08's figures, the answers
  the paper states.

**S4. The corpus check** (section 4).

**Not in this unit:** IDC, the do-calculus, ADMGs and m-separation, fixing,
counterfactuals. They could be later units on the same pattern if this one proves its
worth.

## 4. Cross-system agreement

**The corpus.** A Lean file `verification/RocqCorpus.lean` (not a library module, so not
frozen and not gated by `check_phases.sh`). Its `#eval` prints Rocq source:
`rocq/corpus/Corpus.v`, made only of constructors of plain data (natural numbers, lists,
Booleans, and a small expression type defined in `rocq/Corpus/Format.v`). A case is one of:
* **d-separation:** a graph, a triple `(X, Y, Z)`, and the answer of `Computable.dsepSetB`;
* **ID:** a graph with latents, a query `(X, Y)`, and the answer of `IdAlgo.idCheck`;
* **formula:** a query that `idCheck` accepts, the formula `Formula.idFormulaS` as an
  expression, and three models in SP08's form with positive rational parameters.

**Graphs.**
* The textbook graphs (bow, front door, back door, Verma, napkin, SP08's figures).
* All graphs with at most 4 observed vertices and at most 2 latents with two children each.
* Random graphs with 5 to 7 vertices from a fixed-seed generator in the same Lean file.
* Sizes: about 3 000 d-separation cases, 2 000 ID cases and 100 formulas, three models
  each, adjusted in R7 to what `vm_compute` does in a few minutes.

**What Rocq checks**, in `rocq/Corpus/Check.v`, by `vm_compute`:
* d-separation and ID: Rocq's function gives Lean's answer;
* formulas: the exported expression, evaluated by Rocq's evaluator, equals `P(y | do(x))`
  computed in the model by Rocq's do-model, exactly in `Q`. Rocq's evaluator is written
  from the meaning `P(y | z, do(x)) = P_x(y, z) / P_x(z)` (SP08 p. 1953). Every
  denominator met must be non-zero, or the case fails with the kind "zero denominator".
* the corpus is complete: its case numbers are exactly `0 … N−1`, with `N` printed by Lean
  in a separate line of the header.

Lean exports formulas, not their values: Lean's evaluation is noncomputable (`ℝ≥0∞`). So
the formula check asks whether *Lean's* formula has, under *Rocq's* semantics, the value
of *Rocq's* effect.

**Negative controls.** The corpus also has a few cases marked as expected to fail: the
bow with its ID answer flipped, a front-door formula with a factor dropped, and a d-separation
answer flipped. The check passes only if exactly these fail. This shows that the checker
can see a disagreement.

**CI.** One workflow, two jobs:
1. Ubuntu with elan (as in `cross-check.yml`) builds the library, runs the exporter, and
   uploads the corpus as an artifact.
2. The Rocq container builds `rocq/` and then `Check.v` on that corpus.

It runs on every tag and by hand. The corpus is not committed; its seed and its size are.

**How a disagreement is reported.**
* `Check.v` prints `failures corpus` with `Eval vm_compute`: for each failing case, its
  number, its kind, Lean's answer and Rocq's answer, and for formulas the two rationals.
  The theorem `failures corpus = []` (proved by `vm_compute; reflexivity`) then fails the
  build.
* A small script turns the printed list into the job summary, `ROCQ-LEAN AGREEMENT FAILED:
  k of N cases`, one line per case, and into annotations, readable without a login. The
  full case is in the corpus artifact.
* No case is ever silenced or skipped without the owner's decision.

**Triage, before anything is changed.**
1. Is the case well formed? An exporter fault is fixed in the exporter.
2. A third vote: the V2 Python reference on the same case.
3. Rocq's definition against the source page; Lean's against the same page.
4. The outcome is recorded in `docs/results.md`, in a new section. A fault in a Rocq
   definition is fixed with the page cited (rule 4 of section 2). A Lean definition that
   disagrees with the source is a finding: it goes to the owner, and frozen statements
   change only by the owner's decision.

A disagreement on an ID case has a sharp meaning. Lean proves `idCheck` equal to its
`Identifiable`. So either Rocq's transcription of SP08 Fig. 4 is wrong, or the exporter is,
or Lean's `Identifiable` is not what SP08's algorithm decides. The last is what this unit
is meant to catch.

## 5. What we will not do: reprove completeness

The completeness theorems are not proved again in Rocq: `Hedge.idCheck_iff`,
`DoCalc.docalc_complete`, `Idc.idcCheck_iff`, and the counterfactual ones. Why:
* **Size.** The completeness of ID alone rests on about 12 000 lines of Lean (`Hedge/` and
  `Identification/`), the library on about 58 000. A Rocq proof would be a project of
  months.
* **It answers a question already answered.** The proofs are checked by Lean's kernel and
  by nanoda, an independent kernel (V1). The open risk is not a wrong proof but a wrong
  definition, which makes a correct proof say something else. That risk is what
  restating the definitions addresses, and it needs the definitions and the sanity
  theorems, not the long proofs.
* **A second proof would share the first proof's design.** It would be written by the same
  model family, very likely along the same route (the product models of `Hedge`). It would
  add little independence for its cost.

**What the Rocq statements add:**
* a second formal reading of the core definitions, from the sources, in another system
  with another logic and another library, in different formulations;
* the textbook facts proved about that reading: if the Rocq definitions were wrong, the
  front-door formula or the bow would most likely fail there;
* on a few thousand cases, a computed link: Lean's answers and formulas agree with the
  Rocq definitions and with SP08's algorithm as transcribed in Rocq.

**What they do not add:**
* no theorem connects Lean's `Identifiable` with Rocq's. The link is by cases, and by
  SP08's paper proof that its algorithm decides identifiability;
* Rocq's ID check is not proved to decide Rocq's `Identifiable` (that would be
  completeness);
* nothing about IDC, the do-calculus, nested models or counterfactuals;
* nothing about graphs larger than the corpus's.

## 6. Units, sizes, risks

**Units.** One commit and one tag each. Rocq units are merged into `main` only after a
green `rocq.yml` run on the branch and `rocq/check.sh`. `scripts/check.sh` and
`scripts/check_phases.sh` still gate every commit, and the Lean library does not change.

| unit | content | size (estimate) |
|---|---|---|
| R0 | `rocq/` skeleton, `rocq.yml`, `rocq/check.sh`, error annotations; a deliberate error read back through the API | 200 lines (YAML, shell, one `.v`) |
| R1 | `rocq/SOURCES.md` (quotes and pages), `rocq/CORPUS.md` (corpus format), `.claude/agents/rocq-writer.md` | 400 lines of prose |
| R2 | graphs, paths, d-separation, its computable form; chain, fork, collider | 500 lines |
| R3 | SP08 models, joint law, do-model, marginals; eq. (15) and (17) as theorems | 800–1 200 lines |
| R4 | `Identifiable`; the bow is not identifiable | 300–400 lines |
| R5 | back-door and front-door formulas | 600–1 000 lines |
| R6 | ID (SP08 Fig. 4) computable, with its examples; then review by another model family (Q4) | 500 lines |
| R7 | the Lean exporter, `Check.v`, negative controls, the two CI jobs; d-separation and ID cases | 300 Lean, 300 Rocq, 100 YAML |
| R8 | formula cases: the expression type, the evaluator over `Q` | 400 lines |
| R9 | `rocq/DEFINITIONS.md`; `docs/results.md` section; roadmap, HANDOFF, README | prose |

In all, about 4 000 to 5 000 lines of Rocq. **Stop rule:** if a unit grows past twice its
estimate, stop and ask the owner. The rule applies to the whole unit, not only to a part of
it, and to every unit, not only R3 and R5 (owner's decision, v4.394; section 7). The fallback for R3 is Pearl09's eq. (15) as the
definition of the joint law, which is simpler and less independent.

**Risks, largest first.**
1. **Shared misreadings.** One model family writes both sides (section 2). Reduced by
   the different formulations, the blind order and the reviews; not removable.
2. **A slow edit loop.** Only CI can run Rocq, so each compile takes minutes. MathComp
   proofs need many small iterations, so R3 and R5 could take several sessions each.
   Mitigations: small files; the annotations; the Q3 fallback.
3. **The size of R3 and R5.** Factorization from a structural model, and the front-door
   algebra with `bigop`, are the real proofs of the unit. Mitigation: the stop rule, and
   its fallback.
4. **Toolchain drift.** Which Rocq and MathComp images exist (9.2 or 9.1). Mitigation:
   R0 pins the image by digest; nothing depends on a recent feature.
5. **`vm_compute` cost.** The joint law of a structural model is computed by enumerating
   the noise, which grows exponentially, and rationals grow in `Q`. Mitigation: at most 7
   vertices and small noise sets in formula cases; R7 sizes the corpus to the time.
6. **An exporter fault that hides a case.** Mitigations: the count of `0 … N−1`, and the
   negative controls.
7. **Different arithmetic.** Lean computes in `ℝ≥0∞`, where `a / 0 = ∞`; Rocq in an
   ordered field. Formulas are compared only in positive models, and any zero denominator
   fails the case, so the conventions never meet.

## 7. The owner's decisions (v4.380)

The owner approved the note on 5 December 2026, with these answers:
* **Q1. MathComp only.** Probabilities are stated over a general MathComp number field
  (`numFieldType`), so that both the rationals and the reals are instances. No infotheo,
  no MathComp-Analysis.
* **Q2. SP08's structural causal model is the definition.** The factorization formula
  (Pearl09 eq. (15)) is proved as a theorem in Rocq. The Rocq side then starts from a
  different point than Lean, which is the point of the exercise. The stop rule stays at
  twice an estimate.
* **Q3. CI first.** Only if the loop is clearly too slow after R2 may Rocq be installed on
  the server: with opam in the home directory, under the memory cap (`MemoryMax=2500M`),
  stopping before free disk falls below 6 GB.
* **Q4. The owner runs the review, with Gemini and GPT.** It is unit V4 of phase V
  (`docs/roadmap.md`). It is not needed before the first corpus run, but V5 is not done
  until it has happened.

**The stop rule (v4.394).** After R8, the owner ruled that the stop rule at twice the
estimate (section 6) applies to the whole unit, not only to a part of it: when a unit
grows past twice its estimate, the writer stops and asks the owner before going on. R8
went past it: about 2 100 lines of Rocq against 400, because its brief applied the rule to
the link theorem only.

**Stops.** Work goes on from R0, one commit and tag per unit, and stops for the owner's
review after R3 and after R5, or earlier if a corpus run disagrees with Lean.

**Versions fixed for R0.** Docker Hub has MathComp 2.6.0 images for Rocq 9.0 to 9.3 (9.3
built on 5 November 2026). R0 uses `mathcomp/mathcomp:2.6.0-rocq-prover-9.3`, pinned by
digest.

## 8. Progress

* `v4.379`: this note.
* `v4.380`: the owner's decisions recorded (section 7); V4 added to the roadmap.
* `v4.381`, **R0, the toolchain:** `rocq/` with `_CoqProject`, the gate `rocq/check.sh`
  (`scan.py`, `build.sh`, `annotate.py`, `audit.txt`), `rocq/ci_wait.sh`, the workflow
  `.github/workflows/rocq.yml`, and the agent `.claude/agents/rocq-writer.md`.
  * **Versions,** as the image reports them: rocq-core 9.3.0, MathComp 2.6.0 (`boot`,
    `order`, `algebra`, `field` and the group libraries), rocq-stdlib 9.2.0, so `QArith` is
    there for R8. MathComp 2.6 has no `all_ssreflect`; the files import the modules they
    use (`ssreflect`, `fintype`, `bigop`, `ssralg`, `ssrnum`, ...).
  * **The loop:** three runs on `rocq-wip`. A deliberate error came back through the
    public API as an annotation with file, line and message, and so did the toolchain
    versions, as a notice. A run takes 65 to 82 seconds; with the polling, a round trip
    is 2 to 3 minutes. The scan was tested on a file with forbidden words in comments and
    strings, and with `Variable` and `Context` inside and outside sections.
  * **A correction to section 2, rule 2:** an agent definition cannot carry its own
    permission rules, and a project-wide rule that denies reading the Lean files would
    stop the main session and the cleanup agent too. So the clean room is kept by the
    sparse worktree, which holds no Lean file, and by the agent's instructions, which
    forbid reading the main checkout or other paths through git. It is a rule, not a
    lock.
* `v4.382`, **R1, the source pack:** written by the writer agent from the four papers,
  which it downloaded to `/home/johan/rocq-sources/` (not committed), in one CI round.
  * `rocq/SOURCES.md` (751 lines): the text of the sources for every concept of R2–R6,
    with pages, including SP08 Fig. 4 verbatim and the edge lists of SP08's Figs. 1, 2, 3,
    5 and 6 with the answers the paper states.
  * `rocq/CORPUS.md` (248 lines): the corpus format, plain data, chosen by the writer.
  * `rocq/DEFINITIONS.md` (448 lines): the reading sheet, with 35 readings taken so far.
    Among them: printed sentences of Pearl09 Def. 2 and of SP08's front-door formula and
    Fig. 3 example read as apparent misprints; SP08's front-door wording, "no back-door
    path from X to Z", which, read literally, does not hold in the paper's own example and
    is read as "no unblocked back-door path". These are readings, not findings: none has
    been checked against published errata (owner's instruction, v4.385). Also: ID line 4
    applies only with at least two c-components, or the algorithm would not terminate. RERS's
    pages are cited by the arXiv numbering, which differs from the journal's after
    p. 361 (this note's "p. 343" for the hidden-variable DAG is p. 344 there).
  * **One point for R8:** the format's semantics put `q / 0 = 0`. Section 4 asks that a
    zero denominator fail the case, so the R8 checker must report every zero denominator
    it meets, whatever the value it computes.
  * The agent type `rocq-writer` was not yet loaded in this session, so R1 ran as a
    general-purpose agent told to read only its instructions file.
* `v4.383`, **R2, graphs and d-separation** (585 lines of Rocq; estimate 500): `Graph.v`,
  `DSep.v`, `DSepCheck.v`, `DSepExamples.v`; `Skeleton.v` removed.
  * **Definitions:** a graph on `'I_n` with a latent set; acyclicity as "no simple directed
    path closed by an edge" (a loop included); reflexive ancestors and descendants, with
    RERS's sentence as a theorem (`ancestorP`); simple paths that record the direction of
    each edge; blocking by Pearl09 Def. 1 (i) and (ii); d-separation of sets.
  * **Theorems** (19, each closed under the global context): adjacent vertices are never
    d-separated, for every acyclic graph; the chain, the fork and the collider, open and
    blocked, as general statements about any graph that contains the pattern; a collider
    opened by a descendant; the computable check `dsepb` reflects `dsep` for every graph
    (`dsepP`); the textbook examples by `vm_compute`.
  * **The loop (owner's question Q3):** 4 CI rounds, about 7 minutes of waiting in all,
    each round 1.5 to 2 minutes; each failed round had one small error. So the CI-only
    loop is not too slow, and nothing is installed on the server.
  * **For R7:** `dsepb` enumerates every list of steps, which grows quickly with the
    number of vertices; the corpus's 7-vertex cases may need a faster check, proved equal
    to `dsepb`.
  * Readings 36–39 added; among them, R2 puts no condition on the latents, and the check
    builds its own vertex list instead of MathComp's enumeration, which may not reduce
    under `vm_compute` (not tested).
* `v4.384`, **R3, models and factorization** (653 lines; estimate 800–1 200):
  `DepFun.v`, `Model.v`, `Factorization.v`.
  * **The model** `pcm R G` is SP08 Def. 1: a finite, nonempty value set for every vertex;
    a private background variable for every vertex, with a law in `R`, independent
    (`P(u) = ∏ P(uᵢ)`); a mechanism for every vertex that reads only its parents and its
    background. SP08's `U` is the latents' backgrounds together with the private
    backgrounds of the observed vertices (reading 40). The solution of the equations is
    computed in `n` rounds and is the unique solution in an acyclic graph.
  * **Laws:** `prob M W w`, the sum of `P(u)` over the backgrounds whose solution agrees
    with `w` on `W` (SP08 p. 1944); `joint`, `observed_law`, `cond` (with `q / 0 = 0`, as
    in MathComp); `kernel M v`, the law of the mechanism's output given the parents; the
    submodel `M_x` and `Pdo` (Pearl09 eq. (7)).
  * **Theorems** (20 more, all closed): eq. (15), `factorization`, the joint law is the
    product of the kernels in every acyclic graph; `kernel_cond`, the kernel equals the
    conditional `P(vᵢ | paᵢ)` of the joint law wherever `P(paᵢ) ≠ 0`, which is Pearl's own
    reading of the factor; eq. (17), `truncated_factorization`; the solution is unique and
    depends only on the ancestors' backgrounds; the law sums to 1; marginals of marginals;
    `do(∅)` changes nothing; `X = x` has probability 1 under `do(X = x)`.
  * **Readings** 40–46 added. The intervention accepts any `X`; "X observed" will be a
    hypothesis from R4 on, as will "latents have no parents" (`latent_exogenous`); R3's
    theorems need neither.
  * **The loop:** 6 CI rounds, about 16.5 minutes, one small error each.
  * **Stop for the owner's review** (section 7).
* The owner reviewed R0–R3 (good) and asked for R4 and R5, then a stop. The apparent
  misprints in Pearl09 and SP08 are readings, not findings: they are recorded in
  `rocq/DEFINITIONS.md` (a paragraph at the head of "Readings taken" says so), and
  `docs/results.md` makes no claim about errors in the literature until each has been
  checked against published errata.
* `v4.385`, **R4, identifiability** (367 lines; estimate 300–400): `Identifiable.v`,
  `Bow.v`.
  * **Definitions:** `positive_law M` (P(v) > 0 for every observed assignment, SP08
    p. 1962); `same_observed_values M1 M2` (a family of equalities of the observed value
    sets) and `corresp` (assignments that agree on the observed vertices along it);
    `Identifiable R G X Y`, Pearl09 Def. 2: for acyclic G with parentless latents and
    X, Y observed, any two models on G with positive observed laws that agree at
    corresponding assignments give the same P_x(y) for all corresponding x, y. The value
    sets of latents and backgrounds may differ between the two models.
  * **Theorems** (7 more, all closed): the observed law itself is identifiable
    (`observed_law_identifiable`); the bow is acyclic with a parentless latent; SP08's two
    models of Theorem 10 (p. 1967), made positive by a fair coin at Y, have the same
    positive observed law (1/4 at each point) but P_x(Y = 0) = 1/4 and 1/2, so
    `bow_not_identifiable`, for every `R : numFieldType`.
  * **Readings:** 2, 18, 19 confirmed; 47 (how the equal value sets are stated) and 48
    (the bow as a hidden-variable DAG) added; readings 1, 22, 23, 33, 34 reworded as
    readings.
  * **The loop:** 4 CI rounds. The writer could not open the PDFs this time (the PDF
    reader needs `pdftoppm`, which is not installed), so R4 cites pages through the quotes
    in `rocq/SOURCES.md`, which it typed from the papers in R1.
* `v4.386`, **R5, back-door and front-door** (753 lines; estimate 600–1 000):
  `Criteria.v`, `Adjustment.v`, `BackDoor.v`, `FrontDoor.v`.
  * **Definitions:** back-door and front-door paths (a simple path whose first edge
    points into, or away from, its start; SP08 p. 1947, Pearl09 p. 114);
    `backdoor_criterion G X Y S` (Pearl09 Def. 3: S observed, no element of S a reflexive
    descendant of X, S blocks every back-door path); `frontdoor_criterion G X Y Z` (SP08
    p. 1949 as in reading 22: Z observed, Z intercepts every directed path from X to Y, no
    back-door path from X to Z is open given ∅, X blocks every back-door path from Z to Y);
    `frontdoor_blocked` (reading 22 (a), for comparison); computable checks with
    reflection lemmas for every graph.
  * **Theorems** (22 more, all closed): general lemmas on sums of kernels and on P_x(y)
    as a sum of truncated products (`Pdo_truncated`); on the back-door graph
    (Z → X, Z → Y, X → Y) {Z} meets the criterion and ∅ does not, and
    `backdoor_formula`: P_x(y) = Σ_z P(y | x, z) P(z); on the front-door graph
    (X → Z → Y, latent U → X, U → Y, SP08 Fig. 2 (e)) {Z} meets the front-door criterion,
    no set meets the back-door criterion, and `frontdoor_formula`:
    P_x(y) = Σ_z P(z | x) Σ_{x'} P(y | z, x') P(x'). Both formulas hold in every model with
    a positive observed law, for every `R : numFieldType` and arbitrary finite value sets
    (latent and background ones included).
  * **Not done:** the general theorem "back-door criterion implies eq. (25)" for every
    graph (it needs the global Markov property), and the corollary that the front-door
    effect is `Identifiable` in R4's sense (it needs the observed marginals compared
    across two models along R4's value-set identification).
  * **Readings:** 20, 22, 23 confirmed; 21 revised (pairwise disjointness is not part of
    the criterion, which Pearl09 Def. 3 does not ask for; X, Y disjoint is a condition of
    the formula); 49 (sums over one vertex's values as `upd`), 50 (the two graphs), 51
    (positivity) added. No PDF tool was needed: the quotes in `SOURCES.md` sufficed.
  * **The loop:** 4 CI rounds.
  * **Stop for the owner's review** (section 7).
* The owner reviewed R4 and R5 (good) and asked for the README unit, a third kernel check,
  then R5b and R6, with a stop after R6.
* `v4.390`, **R5b, the front-door effect is identifiable** (271 lines): `Transport.v`,
  `FrontDoorId.v`.
  * **Definitions:** `same_observed_law E` (R4's hypothesis on the laws, named);
    `same_observed_values_sym`; `transport` (an assignment of M2 that matches one of M1 on
    the observed vertices and keeps given latent values; a helper, not a reading).
  * **Theorems** (5 more, all closed): `sum_reindex`; `sum_corresp` (a sum over the values
    of observed vertices is the same in both models, along the identification);
    `prob_corresp` and `cond_corresp` (marginals and conditionals of the observed law on
    observed vertices are equal at corresponding assignments, SP08 pp. 1944, 1953), for
    every graph; and `frontdoor_identifiable`: `Identifiable R fdG [set fX] [set fY]`, for
    every `R : numFieldType`, derived from `frontdoor_formula` (SP08 p. 1949, "Whenever
    these three conditions hold, the effect of X on Y is identifiable"). No R4 or R5
    statement changed.
  * **Readings:** 52 added (Pearl09 p. 109 states only "identifiable implies expressible";
    the converse, from the formula, is proved, not assumed; positivity is used only through
    the formula).
  * **The loop:** 3 CI rounds.
* `v4.391`, **R6, the ID check** (679 lines; estimate 500): `MixedGraph.v`,
  `IdAlgorithm.v`, `IdExamples.v`.
  * **Form:** vertices `nat`, sets `seq nat`, so that everything reduces under
    `vm_compute`; the corpus wrapper `id_case_check g X Y` takes a graph in CORPUS.md's form
    `(n, edges, latents)`, computes its latent projection (RERS Def. A.2, latents
    parentless) and runs the check on the observed vertices.
  * **Definitions:** induced subgraphs, reachability and closures, ancestors `An`, `G_X̄`,
    siblings, districts and c-components `C(G)` (SP08 pp. 1945–1948, SP06 p. 3, RERS
    Def. 3 and Suppl. pp. 1–3); `id_step`, SP08 Fig. 4 lines 1–7 in order, and `ID`, the
    recursion with fuel, returning `Some true` (an expression), `Some false` (FAIL at
    line 5) or `None` (fuel spent); `id_check`. The order π is not formalized: it only
    shapes the expressions of lines 6 and 7, and the check returns a boolean.
  * **Theorems** (21 more, all closed): reflection lemmas for the graph computations
    (`AnP`, `districtP`, `district_eq`, `CP`, `C_proper`); termination: every recursive call
    decreases `|V|² + |V \ X|` (`id_step_dec`), so the fuel `|V|² + |V| + 1` is proved
    enough (`ID_terminates`) and a false answer is always a FAIL (`id_check_false`).
  * **Examples, by `vm_compute`,** each with the page of SP08's claim: not identifiable on
    all eight graphs of Fig. 1 (the bow included), identifiable on all seven of Fig. 2
    (the front door included), on R5's back-door graph, and on Fig. 3 (a); not on
    Fig. 3 (b) (the hedge); Fig. 6 (a) no, (b) yes. On Fig. 3 (a) the lines that fire are
    3, 4, 2, 7, 2, 1, 2, 1, 2, 6; the first step is line 3 with W = {W1}, and line 7 fires
    on Fig. 5 (a) with S′ = {W1, Y1}, as on pp. 1952–1953.
  * **Readings:** 53–58 added; 28 confirmed. Reading 57: SP08's walk-through on Fig. 3 (a)
    (p. 1953) says "C(G \ {X, W}) = {Y1, W2 → Y2}", but the figure as drawn has no arc
    between W2 and Y2 (its bidirected arcs are W1 ↔ Y1, X ↔ W2, W1 ↔ W2, W1 ↔ Y2), so
    there are three c-components and one more line 2/1 pair fires; the final answer, and
    the formula, are the same, since W2 → Y2 is unconfounded there. The main session
    checked the drawing from the PDF's vector paths with pypdf (in a home-directory
    venv; `pip --user` is refused by PEP 668). A reading, not a claimed erratum.
  * **The loop:** 6 CI rounds for the code, and one for the documents (reading 57).
  * **Stop for the owner's review** (section 7).
* The owner reviewed R6 (good): reading 57 stays a reading. Next, R7 and R8, with a stop
  after the first full corpus run, or at once if Rocq and Lean disagree on any case. The
  owner's review of the Rocq definitions (V4) is not needed before that run.
* `v4.393`, **R7, the corpus: d-separation and ID cases.**
  * **The Lean side** (main session): `verification/RocqCorpus.lean` writes `CorpusData.v`
    in CORPUS.md's format, version 2, from a fixed seed (20261206), in 17 s. Every graph is
    built in a canonical topological form and relabelled by a random permutation of all its
    vertices, latent ones included; the rank that the library's `DAG` needs is carried
    along, and the program checks that every listed edge increases it, so Lean decides
    exactly the exported graph.
    * 2 497 d-separation cases (`Computable.dsepSetB`; 1 092 separated): 16 textbook
      cases; every graph on 2 and 3 vertices with every triple of disjoint sets; every
      graph on 4 vertices with every pair of single vertices and every `Z` among the other
      two; 400 random graphs with 5 to 7 observed and up to 3 latent vertices.
    * 2 902 ID cases (`IdAlgo.idCheck`; 2 594 identifiable): 8 textbook queries (bow,
      front door, back door, napkin, Verma); every graph with at most 3 observed vertices
      and at most 2 latents with two children (distinct pairs) with every query; every
      such graph with 4 observed vertices with one random query; 400 random graphs with 5
      to 7 observed vertices and up to 3 latents with 2 or 3 children.
    * Two negative controls, the last case of each list: the chain open given ∅, and the
      bow, with their answers flipped.
    * The design's "all graphs with at most 4 observed vertices" is kept for the graphs;
      with 4 observed vertices each graph gets one query, not all 65, to stay within
      CORPUS.md's 3 000 cases per list.
    * As a test of the exporter, the V2 Python references (`cross_check.py`) were run on the
      exported file: they agree with Lean's answers on every case except the two controls.
  * **The Rocq side** (writer agent, 9 CI rounds): `Reach.v`, `DSepFast.v` (a walk search
    proved to reflect R2's `dsep` and equal to `dsepb`), `CorpusGraph.v`, `IdFast.v` (proved
    equal to R6's `id_case_check`), `CorpusFormat.v`, `CorpusCheck.v` (well-formedness, the
    failure list and the pass rule, with theorems that in a passing corpus every
    non-control case is well formed and agrees), `CorpusSample.v` (a sample from the papers
    with two controls and malformed cases), `corpus/Run.v`; 26 theorems added to
    `audit.txt`; CORPUS.md version 2 (the controls list, 3 000 cases per list, 12
    vertices); readings 59–66. The writer did not see the Lean corpus.
  * **The run** (`.github/workflows/rocq-corpus.yml`: a Lean job exports the corpus as an
    artifact; a Rocq job runs `rocq/corpus_check.sh`, which compiles it and `Run.v` in the
    pinned image, and `rocq/corpus/report.py`, which writes the summary and annotations).
    First run, branch `corpus-wip`, before this tag: **ROCQ-LEAN AGREEMENT OK**, all 5 397
    cases that are not controls agree, both controls disagree; `corpus_agrees` proved by
    `vm_compute` and closed under the global context; 26 s to load the data, 36 s to check.
    The export in CI had the same SHA-256 as the one made on the server.
* `v4.394`, **R8, the corpus: formula cases.**
  * **The Lean side** (main session): `verification/RocqCorpus.lean` adds 100 formula cases
    after the other two lists, which stay byte-identical to R7's. Each is a query that
    `IdAlgo.idCheck` accepts, Lean's formula `Formula.idFormulaS`, and three random models
    in SP08's form: the identifiable textbook queries, then random queries
    (`|X ∪ Y| ≤ 3`) on graphs with 2 to 5 observed vertices and up to 2 shared latent
    vertices. Every observed vertex has a private latent parent and the function
    `(r(other parents) + private value) mod |v|`, so every model is positive; 2 or 3
    values per vertex, at most 512 background assignments. The last case is the control:
    the front-door formula with its first product replaced by its left factor. An
    optional count gives a timing slice: the first cases of the full list and the control
    (the workflow's input `formula_cases`).
    * **A format change** (main session, during R8): 27 of Lean's formulas leave an observed
      vertex free outside `X ∪ Y` (the napkin formula leaves `W2` free), because the effect
      does not depend on its value. `CORPUS.md` 5.3 and 5.4 now allow such free vertices
      `W` and require the equality at every value of `W` (the stronger reading).
    * As a test of the exporter, an exact Python evaluation (`fractions`) of every formula
      case agrees with `P_x(y)` in every model, except for the control; no zero
      denominator.
  * **The Rocq side** (writer agent, in two sessions; the first stopped at the usage limit
    after 16 CI rounds, the second took 12): `FormulaSem.v` (the semantics over a record
    of field operations: background law, solution of `M_x`, `P_x(w)`, the formula's value
    and its zero-denominator flag), `FormulaQ.v` (Stdlib's `Q`), `FormulaR.v` (any
    `numFieldType`), `FormulaList.v`, `VTree.v`, `FormulaLink.v` (the corpus model as an
    R3 `pcm`; `px_def_Pdo`: the computed `P_x(w)` is R3's `Pdo`), `FormulaFast.v` (one
    table per subformula, each distinct subformula once; `dpt_spec`, `model_eval_spec`:
    every value the check computes is the direct definition's, with its flag, and R3's
    probability under do); the formula check with reasons 0, 1 and 2 and
    `formula_details` in `CorpusCheck.v`; formula cases in `CorpusSample.v` (back door,
    front door, the napkin with `W2` free, a control, a non-positive model, a zero
    denominator); 23 theorems added to `audit.txt`; readings 67–77. The link theorem is
    proved in full; not proved is only that the `Q` instance computes what the field
    instance does, which rests on both running the same code (reading 67). About 1 800
    lines in new files and 330 added to the check and the sample, against an estimate of
    400 (see the stop rule, section 7). `vm_compute` only; the writer did not see the
    Lean corpus.
  * **One change by the main session** to `rocq/corpus/Run.v`: `formula_details` is printed
    before the theorem `corpus_agrees`, so that the details appear when the theorem fails
    (in the order of the R8 brief, a failure would have stopped `coqc` before them).
  * **The runs**, branch `corpus-wip`, before this tag. A slice of 20 formula cases first,
    at the owner's request, to measure the time: OK, 42 s to check (R7's lists alone took
    36 s), so about 0.3 s per formula case. Then the full corpus: **ROCQ-LEAN AGREEMENT
    OK**, all 5 499 cases (2 497 d-separation, 2 902 ID, 100 formula) agree except the
    three negative controls, which disagree; no zero denominator; `corpus_agrees` proved by
    `vm_compute` and closed under the global context; 28 s to load the data, 65 s to
    check; 7.5 minutes for the Lean job and 4 for the Rocq job. The export in CI had the
    same SHA-256 as the one made on the server.
* The owner reviewed R8 and the full corpus run (good), and decided that the stop rule
  stays in the writer's instructions too.
* `v4.395`, **R9, the documents.**
  * **The writer** (1 CI round): `rocq/DEFINITIONS.md` covers R2–R8, with an index of the
    32 concepts (file, Rocq names, readings), every final name, and a table of the
    readings that were provisional in R1, with the unit that settled each and its page.
    Reading 21 had been revised in R5 (pairwise disjointness dropped, Pearl09 Def. 3,
    p. 114); no reading changed in substance after the first corpus run. It also drafted
    the review file below, outside the repository (its worktree has no `docs/`).
  * **`docs/review-rocq.md`** (1 250 lines): the material for unit V4, self-contained for
    a reviewer of another model family: a preamble with the sources and a primer on the
    notation, instructions with an answer format, 15 items (each with the source quotes,
    the Rocq code, the readings condensed and the statements of the sanity theorems), and
    the readings that read a printed sentence against its letter. The main session
    checked that all 454 lines of code occur verbatim in `rocq/theories/` and all 83
    quoted fragments in `rocq/SOURCES.md` or `rocq/CORPUS.md`, and compared several
    condensed readings with the sheet. It is longer than the 600–900 lines planned
    because the verbatim code and quotes take about 750; the checker's internals,
    readings 59–66, 73, 74, 76 and 77, and code comments are left out.
  * **`docs/results.md`**: a section "The core restated in Rocq": how it was written, the
    different formulations, what is proved, the corpus and its result, what it shows and
    what it does not.
  * V5 is done when the owner's review (V4) has happened.
* `v4.397`, **V4 response 2, disjointness** (about 264 changed Rocq lines; estimate 200).
  The reviewers (Gemini) found that d-separation of sets and the back-door and front-door
  criteria lacked the disjointness conditions under which the sources use them.
  * **The writer** (1 CI round): `dsep` is now `disjoint3 X Y S` (X, Y, S pairwise
    disjoint) together with `blocks_all`, its old body; `dconnected` is `disjoint3` with
    the negation of `blocks_all`, so overlapping sets are neither d-separated nor
    d-connected (new reading 78, `overlap_neither`, `dconnected_dsep`).
    `backdoor_criterion` and `frontdoor_criterion` require the pairwise disjointness of
    their three sets. The computable checks (`dsepb`, `dsepf`) test it too, with their
    reflection lemmas.
  * **Where the sources state it.** No definition states it (Pearl09 Def. 1, SP08 Def. 4,
    SP06 Def. 1, RERS Suppl. pp. 2–3); the set form is used for disjoint sets in RERS
    p. 344 (Proposition 1), p. 351 (Def. 13) and SP06 Def. 2, p. 3. For the back-door
    criterion no page states it, and for the front-door criterion SP08 p. 1949 states it
    only for Z ("downstream of X but upstream of Y"); there it is recorded as the owner's
    decision (readings 8, 21, 22 revised).
  * The sanity theorems gained the hypotheses the definitions now need (`a ∉ S`,
    `uniq [:: a; b; c]`; without the second, `fork_dsep` and `collider_dsep` would be
    false for a = c).
  * **The corpus** (a trial run of the same `rocq/` tree, since a tag runs it only after
    the commit): all 5 499 cases agree, the three negative controls disagree. The corpus
    asks disjoint sets of its d-separation cases already, so no answer could change.
* `v4.398`, **V4 response 3, latents without parents are checked** (about 196 changed Rocq
  lines; estimate 120). The reviewers (Gemini; Copilot noted the specialization) found
  that the projection and `id_case_check` assume that latent vertices have no parents,
  without checking it.
  * **The writer** (2 CI rounds: a missing import, then green): `id_case_check` returns
    `option bool`, `None` exactly when an edge ends in a latent vertex
    (`latent_exogenousb`; `id_case_check_rejected`), so a rejection cannot be read as
    "not identifiable"; `id_case_fast` likewise, with its equality theorem. The corpus
    checker uses the same test for well-formed graphs and compares with
    `Some expected`; a well-formed case is never rejected (`graph_ok_accepted`,
    `id_ok_accepted`). `CorpusSample.latent_parent_graph` (X → L → Y, X ← U → Y, L and U
    latent) is rejected, and on it the unguarded check would say "identifiable" although
    the true latent projection is the bow (`latent_parent_rejected`, by `vm_compute`).
    New reading 79.
  * **The `idcheck` tool** (main session): a latent comes from an arc `a <-> b` and has
    edges to `a` and `b` only, so the input cannot give it a parent; the tool checks it
    anyway before writing the Lean file and rejects the graph otherwise, and every
    generated file proves `latents_roots` by `decide` before anything is evaluated. The
    three example certificates check; a certificate edited to give a latent a parent
    fails at `latents_roots`.
  * **The corpus** (trial run of the same tree): all 5 499 cases agree, the three negative
    controls disagree.
* `v4.399`, **V4 response 4, the front-door criterion against Pearl09 p. 116** (reading 22
  about 77 lines longer, estimate 60; a new file of 95 lines). Copilot doubted the
  criterion against SP08's wording; Gemini found it matches Pearl09.
  * **No definition changed.** Pearl09 has no named front-door definition: its one
    front-door passage is the derivation of eq. (26) on p. 116, which SOURCES.md R5.5
    already quotes. SP08 attributes the criterion to Pearl 1995 and 2000, which are not
    in the source pack. Reading 22 now ties each of the five conjuncts of
    `frontdoor_criterion` to that passage, and argues on paper that condition 1 of Def. 3
    for {X} follows from the conjunct `backdoor_blocked G X Z set0`.
  * **SP08's wording.** Its three conditions are compared one by one with the
    definition: (3) coincides; (1) is read as "intercepts every directed path" (reading
    (b)), not "blocks every front-door path" (a); (2) is read as "no unblocked back-door
    path", not "no back-door path".
  * **Examples** (`theories/FrontDoorReadings.v`, by `vm_compute`): SP08's own Fig. 2 (e)
    has a back-door path from X to Z, so condition (2) read literally fails where SP08
    says the criterion holds (`fdG_literal_backdoor`); on a graph with two treatments,
    {Z} satisfies the criterion (`fd2_frontdoor`), fails reading (a)
    (`fd2_not_frontdoor_paths`), and ID identifies the effect (`fd2_id`). For a single
    treatment the reading argues, not in Rocq, that (a) and (b) agree once (2) and (3)
    hold; the writer's search of all DAGs up to 5 vertices, outside the repository,
    found no counterexample.
  * **The corpus**: not rerun before the merge, since no definition or checker changed;
    the tag's run checks it.
* `v4.400`, **V4 response 5, line 5 of ID** (about 38 lines of reading 56, estimate 30;
  a new file of 54 lines). Copilot asked that line 5's `size (C G V) <= 1` be documented
  against SP08's "C(G) = {G}".
  * **The proofs** (`theories/IdLine5.v`): a single c-component has exactly the vertices
    of V (`C_single`); C(G_V) is empty only when V is (`C_nonempty`); so on a nonempty V
    the test `<= 1` is `== 1` (`line5_test`); on V = ∅ with X nonempty, line 5 fires
    (`line5_empty`).
  * **The invariant** (argued in reading 56, line by line, not a Rocq theorem; no Rocq
    proof uses it): Y nonempty, Y ⊆ V and X ∩ Y = ∅ hold at every recursive call, so V is
    nonempty at every line 5. `<= 1` differs from `== 1` only on V = ∅, outside the
    invariant, where `== 1` would reach line 7 with a call that does not decrease the
    measure `mu`.
  * **The corpus**: not rerun before the merge (no definition or checker changed); the
    tag's run checks it.
* `v4.401`, **V4 response 6, alternatives and examples for the readings** (about 104
  lines of `DEFINITIONS.md`, estimate 120; a new file of 62 lines). GPT advised that each
  reading be justified by its alternatives and an example where the choice matters.
  * **Readings 1, 22, 23, 26, 33, 34 and 57** each gained the paragraphs "Alternatives"
    and "Where it matters"; no reading taken changed. The choice matters in reading 1
    (the literal Def. 2 would make even the observed law of X → Y unidentifiable), 22
    (the examples of v4.399), 23 (the literal sum is not a law of Y), 26 (the literal
    line 4 never ends on the bow, `bow_k1`, and ID could never fail) and 34 (the literal
    formula does not depend on y_2). It does not matter in 33 (both corrections hold on
    Fig. 3 (a), `fig3a_C`) and changes only the trace in 57 (`fig3a_C_XW1`; with an arc
    W_2 ↔ Y_2 the trace is the paper's, `fig3a_arc_lines`, and the answer is the same).
  * **New file** `theories/IdReadings.v` (by `vm_compute`): `bow_k1`, `fig3a_C`,
    `fig3a_C_XW1`, `fig3a_arc_lines`.
  * **The corpus**: not rerun before the merge (no definition or checker changed); the
    tag's run checks it.
