# Roadmap

*December 2026. A plan, not a promise. The dates assume the pace of the work so far and
may slip. The order of the phases matters more than the dates: each phase builds on the
one before it.*

The project has proved what it set out to prove: the completeness of the ID algorithm
(`Hedge.idCheck_iff`), the completeness of the do-calculus for identification
(`DoCalc.docalc_complete`), and the completeness of IDC (`Idc.idcCheck_iff`), for finite
DAGs with finite value types and latents that are roots; since phase 1, the completeness
of ID and IDC also without the hypothesis on the latents (`ADMG.idCheck_iff_general`,
`ADMG.idcCheck_iff_general`). This file says what comes next.

## Rules for every phase

1. **A design note before code.** Each phase starts with a note in `docs/` with the
   definitions, the target theorems, the files and the risks. The owner approves it
   before any Lean is written.
2. **Sanity theorems before main theorems.** New definitions are first tested on textbook
   examples: small graphs where the answer is known, proved by `decide` or by hand. A
   main theorem about a definition is only worth proving once the definition gives the
   right answers on the examples.
3. **Small units.** One unit is one commit and one tag, after `scripts/check.sh` says
   `CHECK OK`. A unit that cannot be made to build is reverted, not patched around.
4. **Statements frozen at the end of each phase.** The statements of a phase's main
   results are frozen when the phase ends: the owner adds them to the frozen statements
   that the gate checks. After that they change only with the owner's decision.
5. **Causalean first, where it fits.** Anything that fits Causalean
   ([CausalForge](https://github.com/Jiyuan-Tan/CausalForge)) goes there as a pull
   request, and this repository keeps only what does not fit there.

## Phase 0: finish the current work (December 2026)

- Finish pull request #17 to Causalean
  ([Jiyuan-Tan/CausalSmith#17](https://github.com/Jiyuan-Tan/CausalSmith/pull/17)), open
  and awaiting Jiyuan Tan's review. He has replied that version A is the faithful
  statement of the classical result, that variant B is not needed, and that
  `DiscretePositive` stays unchanged.
- Simplify the identifying formulas as proved steps, so that `lake exe idcheck` prints the
  textbook front-door and back-door formulas (`docs/design-simplify.md`). Done at
  v4.290–v4.294, with the IDC denominator as the last unit.
- A hedge witness in `idcheck`: when the answer is no, print the hedge that makes the
  effect non-identifiable, and prove in the certificate, by `decide`, that it is a hedge
  for the query (`docs/design-hedge-witness.md`). Done at v4.295–v4.298.
- A kernel replay: done at v4.287 with `leanchecker`, the toolchain's successor of
  lean4checker (`docs/results.md`, "Kernel replay with leanchecker"). It replays every
  declaration with **Lean's own kernel**, so it guards against everything outside the
  kernel (metaprogramming that adds declarations without the kernel, corrupted `.olean`
  files), but it is not an independent implementation: a bug in the kernel itself would
  pass.
- **The next verification step:** an external kernel, fed by `lean4export`. Now phase V,
  unit V1 (below).

## Phase 1: ADMGs and latent projection (done, v4.299–v4.306; frozen at v4.309)

- Acyclic directed mixed graphs (ADMGs), the latent projection of a DAG with latents onto
  its observed vertices, and m-separation.
- **The projection lemma, backward (the main lemma).** Every model on the exogenous form
  `exo G U`, where the latents have no parents, is simulated by a model on `G` with the
  same observational and interventional laws. Completeness needs this direction: the
  two models that disagree on the effect are built on a graph with parentless latents
  and must become models on `G`.
- With it, the completeness of ID and of IDC holds without the hypothesis that the
  latents are parentless (soundness already holds without it).
- Optional, for later: the forward direction, a model whose latents have parents has a
  model on `exo G U` with the same laws. It is not needed for completeness, but it is
  the step that brings such a model into Causalean's standard form.
- Design note: `docs/design-admg.md` (v4.299, approved in v4.300). Done: the definitions
  and A1 (v4.301), the exhaustive check of A5 (v4.302), the backward lemma A4,
  `ADMG.exo_embed` (v4.303), m-separation with A2 and A3 (v4.304), A5 and the completeness
  of ID without root latents, `ADMG.idCheck_iff_general` (v4.305), and of IDC,
  `ADMG.idcCheck_iff_general` (v4.306).
- **Done and frozen.** The axioms of its main results are checked in
  `verification/AxiomCheck.lean` (v4.307). Its statements, with those of the
  simplification and the hedge witness, are frozen as phase 1 in `verification/phases.txt`
  and checked by the second gate `scripts/check_phases.sh` (v4.309).

## Phase 2: beyond the current hypotheses (done, v4.311–v4.318; frozen at v4.319)

Design note: `docs/design-phase2.md` (v4.310, approved). Frozen as phase 2 in
`verification/phases.txt` (v4.319), with `verification/StatementsPhase2.lean`.

- Effects with overlapping `X` and `Y` (done): the ID check is complete for overlapping `X`
  and `Y` (`ADMG.idCheck_iff_overlap`), the normalized IDC check for any overlap
  (`ADMG.idcCheckN_iff`), and the raw IDC check when `Y` misses `X ∪ W`
  (`ADMG.idcCheck_iff_overlapXW`; not otherwise, `Examples.Overlap.idcCheck_overlap_incomplete`).
  `lake exe idcheck` normalizes overlapping queries.
- Completeness of m-separation (done): `ADMG.msepSet_proj_iff`, `ADMG.msepSet_iff`.
- **The Verma converse** (done): a positive law on four Boolean variables satisfies every
  conditional independence of the Verma ADMG and violates the Verma constraint, so it is
  the observed law of no model on the Verma graph, whatever the type of the latent
  (`VermaConverse.verma_converse`). The constraint is not a consequence of the
  independences.
- The binary-variable question: **deferred** (owner's decision, v4.311). The literature
  note is section 4 of `docs/design-phase2.md`. What is known and what is not:
  - Shpitser and Pearl (AAAI 2006, JMLR 2008; quotes verified in the sources) build the
    two non-identifying models "with binary nodes", after two reductions "without loss of
    generality": every latent has exactly two observable children, and the relevant
    graph (`H = De(F) ∩ An(Y)` in 2006, the nodes `I` of `An(Y) \ De(R)` in 2008) is a
    forest.
  - The forest reduction looks sound with binary values (our analysis, not in the
    sources): a model on a graph with fewer edges is a model on the full graph whose
    kernels ignore some parents, with the same value types.
  - The two-children reduction is where binary may fail in this library's setting, DAGs
    with latents. A latent with three observed children gives three bidirected arcs; if
    the spanning tree of a C-forest uses two of them, the parity argument counts the
    latent an odd number of times, and splitting it needs two bits. So: for graphs whose
    latents are roots with exactly two children (the canonical DAG of an ADMG), the
    sources claim binary models suffice; for general latents, all-binary is open, and
    binary observed variables with larger latent types are the likely answer.
  - This library's countermodels are not binary (`Hedge.PM.Val2`, and `Fin (k + 1) → Bool`
    in `dsepSet_iff`); `CFactor.tian_iff` is the one binary result.
  - A Lean proof would redo the hedge construction with one bit per vertex and formalize
    both reductions: a phase of its own, after phase 3.

## Phase 3: nested Markov models (March 2027)

- Fixing, reachable sets and the nested factorization.
- Identification of a c-factor is the same as a fixing sequence.
- Design note: `docs/design-phase3.md` (v4.320), approved on 3 December 2026.
- Done (v4.321–v4.330): fixing on graphs and kernels; for laws of latent DAGs, fixing
  gives Tian's c-factors, order invariance and the factorization over districts; the ID
  check as reachability of districts (`Nested.idCheckF_iff`); the global nested Markov
  property, which laws of latent DAGs have (`Nested.nestedMarkov_lat`); the Verma
  constraint as a nested independence, and the nested model strictly smaller than the
  ordinary one. Frozen at v4.331 (`verification/StatementsPhase3.lean`), in the `fixSeqK`
  form; `fixSet`, `fixSet_factor_lat` and `NestedFactorizes` are not frozen.
- Phase 3b (design note: `docs/design-phase3b.md`, v4.332, approved on 3 December 2026):
  - the general invariance theorem for every nested Markov law, with the CADMG Markov
    theory;
  - the global property equivalent to the nested factorization and to the ordered local
    property;
  - **A8, `exo_represent`** (`docs/design-admg.md`, optional in phase 1 and not started),
    for latents with parents in the statements about laws. The bridge of phase 3 assumes
    latents without parents. For the graph statements and the ID check, A1
    (`proj (exo G U) U = proj G U`) and A5 (`idCheck G U X Y = idCheck (exo G U) U X Y`)
    already carry the results to latents with parents. The statements about laws
    (`fixSeqK_eq_Q`, `fixSeqK_invariant_lat`, `nestedMarkov_lat`) speak of models on a
    graph whose latents are roots, so for a general `G` they apply to models on
    `exo G U`. A4 (`exo_embed`) goes one way: every model on `exo G U` is simulated by a
    model on `G` with the same observed and interventional laws. So every law these
    theorems cover is a law of some model on `G`, but not every model on `G` is reached.
    To cover every model on `G`, the converse is needed: A8, a model on `exo G U` with the
    same observed (and interventional) laws as a given model on `G`, which would carry
    `nestedMarkov_lat` and invariance to every latent DAG.
  - Done (v4.333–v4.342): the general invariance theorem for every positive nested
    Markov law (`ADMG.fixSeqK_invariant`, with `fixSet_eq` and `fixSet_factor`); the
    global property equivalent to the nested factorization
    (`ADMG.nestedMarkov_iff_nestedFactorizes`, `nestedFactorizes_iff_K`); A8 for finite
    value types (`ADMG.exo_represent`; false for infinite ones, `docs/results.md`); and
    phase 3's law statements for every latent DAG (`Nested.nestedMarkov_general`,
    `fixSeqK_eq_do_general`, `idCheck_eq_idCheckF_general`). Not done: the ordered local
    property (it could wait, as the note said) and the PR box of C8 in Lean (unit 11,
    deferred with the Bell inequality). Frozen at v4.344
    (`verification/StatementsPhase3b.lean`), with `NestedFactorizes`,
    `NestedFactorizesK` and `fixSet`.

## Phase 4: counterfactuals (done without M12, v4.346–v4.362; frozen at v4.363)

Design note: `docs/design-phase4.md` (v4.345), approved on 4 December 2026. Work started
at v4.346; progress is in the note's Progress section. Frozen at v4.363
(`verification/StatementsPhase4.lean`), with `idcStar` as it is (G4 repaired) and the
witnesses of the suspected errata G1, G2 and G4.

- Structural causal models with response functions, and potential outcomes.
- The Galles-Pearl axioms.
- Twin networks and counterfactual graphs.
- Soundness and completeness of ID*; soundness of IDC* (with G4 repaired).
- Then nested counterfactuals.
- Conditional completeness (M12) moved to phase 4b (owner's decision, 4 December 2026).

## Phase 4b: conditional counterfactual completeness

Design note: `docs/design-phase4b.md` (v4.366), approved by the owner with the answers
recorded in its section 10 (v4.367). G6 is retired as a claim; E2 and (198, 2) stay as
sanity examples. No 4b code before phase V (verification); phase V closed at v4.404, and
4b starts with the oracle D12 (unit B1).
* **The reading.** Identifiability of the value `P(γ | δ)`, as frozen in
  `Ctf.CtfIdentifiableCond`; the conditional distribution is a corollary.
* **The procedure.** An exact decision procedure, built from steps that keep the
  conditional. Line 5 is exact when `δ′` or `γ′ ∧ δ′` is identifiable. The residual rests on
  a conjecture, R.
* **Check D11** (`verification/phase4b_open_split.py`): D9's 83 open failures split into:
  * 55 decided by the frozen `ctfCheck_iff` through lemma L1;
  * 2 decided by lemma L2;
  * 26 residual, one of them identifiable with binary values only.
* **The units.** First an exact oracle (D12), then the amended IDC\* as `idcStarA`, sound and
  exact outside the residual. M12 only after D12 is clean and R has a proof on paper.
* **Check D12** (unit B1, v4.405, `verification/phase4b_oracle.py`): on D9's 1 209 queries
  and 37 608 queries on three observed vertices, every NO has an exactly verified pair of
  models, the 8 219 residual queries included, and every YES value is right. So R holds on
  the corpus and no query is open. The merged-graph test T2 is unsound (YES on 4 witnessed
  queries; on 3 of them D9's implementation of it returns wrong values). Two witness
  generators were added to close the corpus: larger value sets (W1+) and latent swaps
  (W4).
* **Check D13** (v4.406, `verification/phase4b_binary.py`): of the 57 queries that needed a
  third value, 34 are identifiable when every value set has two values, 15 have a binary
  witness, and 8 are open for two values. W4's construction was not found in the
  literature.
* **Check C2** (v4.411, `verification/phase4b_binary_sort.py`): of the 34, 3 are trivial
  (0 in every binary model, by exhaustion of the values) and 31 non-trivial (a positive
  value, identified from P\*, that depends on the model). The suspected finding on the
  binary question rests on the 31; the single-query example of v4.406 is trivial and
  withdrawn.
* **W4-A** (v4.412, `docs/design-phase4b.md`, section "W4-A"): lemma W4 on paper. The two
  latent-swap models agree on P\*, by an involution of the latent bit for each term.
  Passed the owner's adversarial review (GPT, Gemini).
* **Unit W4-B** (v4.413): lemma W4 in Lean, `Ctf/W4.lean` (`w4_pstar_eq`), and D12's
  smallest W4 case not identifiable, `Examples/W4Smallest.lean` (`not_idc_w4`). The Lean
  construction equals `w4_models` on D12's 18 W4 cases
  (`verification/phase4b_w4_lean.py`). Stop for the owner's review.
* **Check C3** (v4.414): `.github/workflows/lean-cross-full.yml`, started by hand. It runs
  Lean's `idcStarA` on all 38 817 queries of D12 against the C1 port, in three runs of 20
  shards (`verification/phase4b_cross_full.py`). Full run (v4.419): 38 695 agree, none
  disagrees, 122 timed out at 600 s. The rerun at 3 600 s (C4, v4.420) settled 119 of them:
  38 814 agree, three D9 queries are undecided. The rerun at 9 000 s (v4.423) settled them:
  all 38 817 agree, none disagrees, times out or fails (about 1 550 000 Lean seconds).
* **Unit B5** (v4.415, `docs/design-phase4b.md`, section "B5"): conjecture R on paper,
  not proved. Lemma J (from the chain models of the check's completeness proof) proves
  the residual queries of case J not identifiable: 7 138 of D12's 8 219. Case D (1 081)
  lacks a separation lemma; every query there has an exact witness
  (`verification/phase4b_r_cases.py`). Stop for the owner's review.
* **Unit B6** (v4.416): lemma J in Lean, `Ctf/LemmaJ.lean`, with reduction 1 and a
  computable case test. `not_idcCond_of_caseJ` proves the original query not identifiable
  when `idcStarA` says NO and `caseJ` holds for its line-5 pair. Lean's test holds on all
  7 138 case-J queries of D12, and on 20 more (`verification/phase4b_lemmaJ_cross.py`).
* **Unit B7** (v4.417, `docs/design-phase4b.md`, section "B7"): case D-chain on paper, not
  proved structurally. With noise `ε`, the chain models separate exactly when a polynomial
  `Δ = N_A R_B − N_B R_A` is not zero. 907 of D12's 942 D-chain queries have a
  combinatorial certificate (orders of noisy rescues) and 35 a numerical one. The 139
  D-open queries have `Δ ≡ 0` (`verification/phase4b_dchain.py`). Stop for the owner's
  review.
* **Unit B8** (v4.421, `docs/design-phase4b.md`, section "B8"): case D-open. Independent noise
  separates none of the 139 queries, since the chain models leave latents unused; noise
  correlated through those latents separates all 139, with a combinatorial certificate
  (lemma B8.4, the joint rescue; `verification/phase4b_dopen.py`). Open: conjecture R′, that
  every case-D query has one. Stop for the owner's review.
* **Unit B11** (v4.422, `docs/design-phase4b.md`, section "B11"): a suspected counterexample to
  conjecture R, under verification. `Examples/RCounter.lean` proves, for a query on a chain of
  four vertices, that `idcStarA` says NO and that the query is identifiable. The published IDC\*
  can say YES on it (`verification/phase4b_rcounter.py`). B10's search stopped there
  (`verification/phase4b_four.py`); B9 is not started. Stop for the owner.
* **Unit B10** (v4.424, `docs/design-phase4b.md`, section "B10"): the search on four vertices,
  `.github/workflows/four-vertices.yml`, started by hand. The whole corpus of two and three
  events, a uniform sample of four; every suspect is tested against B11's mechanism. Stop for
  the owner to run it.
* **Unit X1** (v4.418, `docs/design-exclusion.md`, `Ctf/Exclusion`; not part of 4b): the
  exclusion restriction `Y(z, a) = Y(z', a)` holds in every model on the graph exactly when
  every directed path from `Z` to `Y` passes through `A`. Stop for the owner's review.
* **Unit B2** (v4.407, `Ctf/NoiseTransfer`): lemma N (noise keeps agreement on P\*, gives
  a positive observed law and positive probability to every possible observed event, and
  is continuous at no noise) and lemma E (a witness survives larger value sets,
  `not_idcCond_enlarge`).
* **Unit B3** (v4.408, `Ctf/CondExact`): lemma T (a step that keeps the conditional keeps
  identifiability both ways), S2 and line 4 as such steps, and lemmas L1 and L2, so line 5
  is exact whenever the check passes on δ or on `γ ∧ δ`.
* **Unit B4** (v4.409, `Ctf/IdcAmended`): the amended IDC\* (`idcStarA`), sound
  (`idcStarA_sound`) and exact outside the residual (`idcStarA_exact`), on every latent
  DAG through `exo`; the sanity table (`verification/SanityPhase4b.lean`); and a Lean
  witness that D11's residual query (15, 3) is not identifiable
  (`Examples/IdcStar153`). Stop for the owner's review.
* **Check C1** (v4.410, `verification/phase4b_cross.py`): a Python port of `idcStarA`
  gives the oracle's answer, class for class, on all 38 817 queries of D12; Lean agrees
  with the port on a stratified sample of 64 (one timeout). Lean on the whole corpus would
  take about 150 CPU hours. In CI with a Lean sample of 8.

Background: check D9 (`verification/phase4_idc_reference.py`, design note Progress
v4.360).
- IDC\* with G4 repaired is sound (`Ctf.idcStar_sound`) but appears incomplete. This is
  the suspected finding G6: D8's `m_only` query, where `P(γ | δ) = 1` because γ follows
  from δ.
- The amendment: drop the events of γ that are in a make-cg node with an event of δ,
  before line 4. In D9 it fails on no query that is certainly identifiable; 83 failures
  are open.
- CLB21 Lemma 3, the planned route to completeness, appears to have a gap (G7): its "if and
  only if" fails in one direction under each reading of "the factor is identifiable"
  (D9's E1 and E3).
- Steps:
  1. A correct criterion for conditional queries, with a proof on paper, checked by D9
     on the 83 open queries.
  2. The amended IDC\* in Lean, and its soundness.
  3. Its completeness against that criterion (`idcStar_iff`).
- Adversarial review of G6 and G7 (material: `docs/review-phase4.md`) before either is
  stated in `docs/results.md`.

## Phase V: verification (done, v4.368–v4.403; closed at v4.404)

The owner put this phase before phase 4b's code (v4.367). It is closed (v4.404), after the
owner's review of the V4 responses:
* **Kernels:** every proof is checked by three independent kernels (Lean, nanoda, Gruszka)
  and by Lean4Lean, on every tag (V1, V1c, V1b).
* **Procedures:** the computable procedures are cross-checked against Python references on
  every tag (V2).
* **Definitions:** a definitions sheet for the non-specialist (V3), its arguments proved
  (V3b), an independent Rocq restatement of the core that agrees with Lean on a corpus of
  5 499 cases (V5), and a review by two model families with its responses (V4).
* **Not done, and deferred:** the general formulas and the soundness of ID in Rocq (phase
  V6, below). Phase V's Lean theorems (V3b, the V4 responses) are not in a phase statement
  file; whether to freeze them is the owner's decision.

**Unit V1: an external kernel check** (v4.368, fixed in v4.369; `docs/results.md`, "External kernel check
with nanoda"). Set up, and run on every tag and by hand.
* **The checker:** nanoda (`nanoda_lib` commit `7aa17cf`, crate 0.4.33), an independent
  Lean 4 kernel written in Rust.
* **The input:** an export written by `lean4export` at tag `v4.33.0` (commit `15f6055`,
  format 3.1.0), the tag that matches the toolchain.
* **Where it runs:** on GitHub Actions (`.github/workflows/external-kernel.yml`), not on
  this server.
* **What is checked:** every safe constant of the library, 6 860 of them with the private
  and auxiliary ones, and the 26 317 constants they depend on (12 081 from Mathlib, 7 261
  from Lean core). The 43 `partial` compiler helpers `f._unsafe_rec` are left out: nanoda
  refuses them, and no theorem may use them. Leaving them out fixes the first run's failure
  (v4.369).
  Only the three standard axioms are permitted.
* **What it does not check:** it trusts the exporter, nanoda's own code, and the Nat and
  String extensions. It says nothing about what the statements mean.
* **Not chosen then:** Lean4Lean (branch `arena-v4.33.0`) also reads these exports. It is
  derived from the C++ kernel, so it was kept as a possible further checker; it is unit
  V1b.

**Unit V1b: a third kernel check** (v4.388; `docs/results.md`, "Third kernel check with
Lean4Lean"). Set up, and run on every tag and by hand.
* **The checker:** Lean4Lean (branch `arena-v4.33.0`, commit `f38a450`), the Lean 4 kernel
  written in Lean, on the same export as V1, made again in its own workflow
  (`.github/workflows/lean4lean.yml`).
* **The first run:** all 25 461 kernel additions of the export checked, in 1 min 37 s.
* **Independence:** partial. Lean4Lean is derived from the C++ kernel, and says so. So
  it is kept, described as such, but not counted as an independent check (owner's
  decision after review). The checker written from scratch is unit V1c.

**Unit V1c: a third independent kernel check** (v4.389; `docs/results.md`, "Third
independent kernel check with Gruszka"). Asked for by the owner after the review of V1b.
Set up, and run on every tag and by hand, beside Lean4Lean.
* **The checker:** Gruszka 0.2.7 (commit `1eb4f7e`), a Lean 4 kernel written from scratch
  in Rust, with normalization by evaluation for definitional equality; the same export as
  V1, converted by `susz pack` (crate `susz` 0.5.0), in its own workflow
  (`.github/workflows/gruszka.yml`).
* **The first runs:** the whole export accepted in about 4 s; a negative control, the proof
  of `Hedge.idCheck_iff` replaced by another theorem's (`verification/tamper_export.py`),
  rejected at that theorem.
* **So:** every proof has three independent kernel checks (Lean, nanoda, Gruszka), all
  three behind the same exporter.
* **The same negative control for nanoda and Lean4Lean** (v4.392): both must reject the
  tampered export; Lean4Lean names `Hedge.idCheck_iff`, nanoda fails its definitional
  equality check (`docs/results.md`).

**Unit V2: a cross-check of the computable procedures** (v4.370; `docs/results.md`,
"Cross-check of the computable procedures").
* **What runs:** every computable procedure on random graphs with fixed seeds, through
  generated `#eval` files and `lake exe idcheck`.
* **The procedures:** d- and m-separation, `idCheck`, `idcCheckC`, `idcCheckN`, the fixing
  check, the formulas with and without simplification, the hedge witness, `ctfCheck`,
  `idStar` and `idcStar`.
* **The references:** Python, written from the papers. Their independence is stated for
  each one.
* **Formulas** are compared by their value in random positive models.
* **Where it runs:** in GitHub Actions (`.github/workflows/cross-check.yml`); on this server
  only the small scale.

**Unit V3: a definitions sheet** (v4.371; `docs/definitions.md`).
* **For whom:** a mathematician who is not a specialist in causal inference, checking that
  each definition means what the literature means.
* **What it covers:** DAGs and latents, causal models and their joint law, `do`,
  conditional independence, d-separation, ADMGs and the latent projection, m-separation,
  identifiability and its conditional form, the `Derives` rules, `idCheck` and hedges,
  fixing and the nested Markov property, structural models and counterfactual
  probability, and counterfactual identifiability with its conditional form.
* **For each:** plain words, the textbook formula with source and page, the Lean text with
  file and line, the sanity theorems, and the choices to check.

**Unit V3b: the sheet's arguments as theorems** (v4.372 onward). Five equivalences that
`docs/definitions.md` argued in prose, each proved in Lean, one commit and tag each:
* conditional identifiability, cross-multiplied, is the equality of the two conditionals
  (v4.372, `Idc.identifiableCond_iff_ratio`);
* a structural model with finite noise and deterministic functions gives the same
  counterfactual probabilities as its response-function form (v4.373,
  `Ctf.NoiseSCM.prob_eq`);
* for a query with fixed values, identifiability depends only on the pattern of equal
  values, so the symbolic form is the fixed-value form (v4.374,
  `Ctf.ctfIdentifiable_symOf_iff`);
* SP08's hedge, with C-forests as subgraphs, exists exactly when a library hedge does
  (v4.375, `Hedge.isHedgeSP_iff`);
* m-separation by walks is m-separation by paths in an ADMG (v4.376,
  `ADMG.msepPath_iff_msep`);
* the latent projection of RERS Definition A.2, with paths, is the library's (v4.377,
  `ADMG.projLit_eq`);
* README states near the top that "identifiable" means among models with a positive
  observed law (v4.378).

**The README unit** (v4.387). The README names the verification standard the *Aanderaa
Architecture* (every lemma and theorem confirmed by at least three mutually independent
checks) and tabulates its layers; today every proof has two independent kernel checks.
`docs/auditing.md` is a guide for an auditor.

**Unit V4: review of the definitions by other model families.** The owner runs it, with
Gemini and GPT, on the definitions (`docs/definitions.md`) and on the Rocq definitions of
V5. It is not needed before V5's first corpus run, but V5 is not done until it has
happened. Done by the owner, with Gemini (Google), Copilot and GPT; Copilot is built on
OpenAI models, so Copilot and GPT are one model family and the review drew on two
families. Item 9 of `docs/review-rocq.md` (the bow) was cut off when the file was split,
so no reviewer saw it. Gemini found the most serious point, that `Identifiable` fixes the
latent DAG where SP08 Def. 2 fixes only the causal diagram; the findings, by reviewer, and
the responses are in the appendix of `docs/review-rocq.md` (v4.402). The responses are one
unit each. The first (v4.396): `Identifiable` is per latent DAG, and the ID check and the
effect it identifies depend only on the latent projection (`ADMG.effect_eq_of_proj`).
The second (v4.397): the pairwise disjointness of the sets in Rocq's d-separation and
back-door and front-door criteria. The third (v4.398): Rocq's ID entry point and the
`idcheck` tool reject latents with parents instead of assuming none. The fourth (v4.399):
reading 22 justifies the front-door criterion against Pearl09 p. 116 and compares it
with SP08's wording, with examples where the two differ. The fifth (v4.400): line 5's test
`size (C G V) <= 1` is shown to state SP08's C(G) = {G} under the recursion's invariant. The sixth
(v4.401): seven readings give their alternatives and an example where the choice matters.
The seventh (v4.402): this record and the appendix.
After reviewing the first, the owner asked for the disjoint-union step it had only
described (unit 1b, v4.403): `ADMG.effect_eq_of_proj_sum` states the theorem for latent
DAGs on `O ⊕ L₁` and `O ⊕ L₂`, with no condition on the latents.

**Unit V5: the core restated in Rocq** (design note `docs/design-rocq.md`, v4.379,
approved with the owner's decisions in its section 7, v4.380).
* **What:** the core definitions written again in Rocq from the sources (DAGs with latents,
  d-separation, structural models and their law, `do`, `Identifiable`), SP08's ID as a
  computable function, and the textbook facts proved there (chain, collider, the bow,
  front door, back door).
* **Agreement:** a corpus of graphs, ID answers and formulas exported from Lean, checked
  by computation in Rocq, in GitHub Actions.
* **Not done:** the completeness theorems are not reproved.
* **R7** (v4.393): the d-separation and ID cases of the corpus (2 497 and 2 902), exported
  from Lean and checked in Rocq on every tag (`.github/workflows/rocq-corpus.yml`); first
  run: every case agrees, and the negative controls disagree.
* **R8** (v4.394): the formula cases (100, each Lean's formula in three positive models),
  evaluated exactly in Rocq by code proved equal to the Rocq model's probability under
  do. First full run: all 5 499 cases agree, with three negative controls, which
  disagree; no zero denominator.
* **R9** (v4.395): the documents: `rocq/DEFINITIONS.md` final, a section in
  `docs/results.md`, and `docs/review-rocq.md`, the material for V4. V5 is done when the
  owner's review (V4) has happened.

## Phase V6: the general formulas and the soundness of ID in Rocq (deferred)

Not planned now (owner's decision, v4.404). Phase V's Rocq restatement proves the back-door
and front-door formulas on the example graphs of the papers, and decides ID by computation;
the V4 review (Gemini) named this scope. V6 would prove in Rocq, from the sources:
* the back-door formula for every graph and every set that satisfies the back-door
  criterion (Pearl09 Def. 3, eq. (25));
* the front-door formula for every graph and every set that satisfies the front-door
  criterion (reading 22);
* the soundness of ID: when ID returns an expression, it equals `P_x(y)` in every positive
  model on the graph (SP08 Thm 38, p. 1970).

The completeness theorems would still not be reproved. V6 would follow phase V's rules: the
writer works from the sources only, without reading the Lean library.

## Phase 5: transportability and selection bias (autumn 2027)

- Selection diagrams, and the completeness of sID.
- Recoverability from selection bias.

## Phase 5b: laws with zeros (positivity)

The frozen theorems assume, in places, a positive observed law (as in
`Identification.Identifiable`, and phase 4's `CtfIdentifiable`). This phase asks what
holds without it.
- **An inventory:**
  - which frozen public theorems (the phase statement files under `verification/`)
    have a positivity hypothesis;
  - which use it only to divide;
  - which need it for completeness (countermodels that must be positive).
- **Identifiability on the support.** Define identifiability for laws with zeros:
  - two models must agree where the observed law is positive;
  - queries are defined where their conditioning events have positive probability.

  Then decide which completeness theorems still hold, with which algorithms (for example
  ID with a positivity check per conditional), and which fail, with Lean witnesses.
- **Statements stay frozen.** New results are added beside the frozen ones, under new
  names.

## Phase 6: continuous variables (2028, with Causalean)

- Continuous variables through kernels, with absolute continuity in place of positivity.
  This is done together with Causalean, whose laws are already measures.

## Throughout

- **Kernel checks** on every tag after phase 0: the external kernels nanoda (phase V, unit
  V1) and Gruszka (unit V1c), and Lean4Lean (unit V1b), on the export of the tag, in
  GitHub Actions; `leanchecker` by hand.
- **Restatement in a second system.** The key definitions and statements are restated in
  Rocq (formerly Coq), so that a reader can check that the definitions mean what they
  should without trusting Lean's elaboration. Now phase V, unit V5 (above).
- **Adversarial review of definitions.** Before any new finding is claimed, a model from
  another family reviews the definitions with the aim of breaking them: a wrong
  definition can make a true-looking theorem say nothing.
