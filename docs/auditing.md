# Auditing the library

*A guide for a mathematician who wants to audit PearlDoCalculus, written from the state
of the repository at tag `v4.391` (December 2026).*

You do not need to read the proofs. Lean's kernel checks them, and two more kernels,
written from scratch by other authors, check them again (step 4). What a machine cannot
check is whether the **definitions** mean what the literature means, and whether the
**statements** say what the README claims. That is where an audit is worth your time. This guide takes you there
in order, from the cheapest check to the most demanding.

The layers of checking, and what each does and does not establish, are in the README's
table, [The Aanderaa Architecture](../README.md#the-aanderaa-architecture). Background
on causal inference is not assumed: [docs/definitions.md](definitions.md) explains each
notion in plain words first.

## 0. What you are asked to trust

Every result rests on:
* **Lean 4's kernel**, version `v4.33.0` (`lean-toolchain`). nanoda and Gruszka, two
  kernels written separately from it, by other authors, check the same proofs (step 4),
  so a fault in Lean's kernel would have to be repeated in both to go unnoticed.
* **Lean's three standard axioms**: `propext`, `Classical.choice`, `Quot.sound`. They
  make the logic classical, as in ordinary mathematics. No other axiom is used (step 3).
* **Mathlib's definitions** at commit `db584cd6` (`lake-manifest.json`): finite sets
  (`Finset`), finite probability distributions (`PMF`), and the extended non-negative
  reals (`ℝ≥0∞`), in which probabilities are computed.
* **This library's definitions**: graphs, causal models, `do`, d-separation,
  identifiability, the checks. These are what you are asked to audit (step 2).

Nothing else is trusted: the tactics that wrote the proofs, the automation, and the AI
assistant that helped write them are all outside the trusted base, since the kernel
re-checks every proof term.

## 1. Build the library and run the gates

```bash
git clone https://github.com/Johaan70/PearlDoCalculus && cd PearlDoCalculus
lake exe cache get        # the compiled Mathlib, so that Mathlib is not rebuilt
lake build                # must end in "Build completed successfully"
scripts/check.sh          # must end in "CHECK OK"
scripts/check_phases.sh   # must end in "PHASES OK"
```

Lean is installed by [elan](https://github.com/leanprover/elan), which reads the version
from `lean-toolchain`. The build compiles 186 library files (about 58 000 lines) on top
of the downloaded Mathlib.

**What `scripts/check.sh` does**, in four steps (read the script; it is short):
1. a full build, with no error and no warning in the log that a declaration uses `sorry` (the word
   in straight quotes or, as Lean 4.33 prints it, in backticks; before `v5.0` the script looked only
   for straight quotes, so step 1 did not see it). Steps 2 and 3 rule out a `sorry` in the library
   as well, and `verification/Headline.lean` is built with warnings as errors;
2. a scan of every library file, comments removed, for `sorry`, `admit`, `axiom`,
   `native_decide`, `implemented_by`, `@[extern` and `unsafe`; there must be none;
3. `verification/AuditV480.lean` prints the axioms of the public results; all 15 lines
   must read `[propext, Classical.choice, Quot.sound]`;
4. `verification/PublicStatements.lean` prints the exact statements of the public
   results, which must equal the frozen text in `verification/public_statements.txt`.

**What `scripts/check_phases.sh` does:** for each finished phase listed in
`verification/phases.txt` (phases 1, 2, 3, 3b and 4, and `guide` and `guide2`, the theorems
of [reviewers-guide.md](reviewers-guide.md) that the others do not print), it runs the
statements file named there (`verification/StatementsPhaseN.lean`,
`verification/StatementsGuide.lean`, `verification/StatementsGuide2.lean`) and compares the printed definitions, statements and
axioms line for line with the frozen reference (`verification/statements_phaseN.txt`,
`verification/statements_guide.txt`, `verification/statements_guide2.txt`). It
also checks that these files are unchanged since the tag that froze them.

The same two scripts run in GitHub Actions on every push to `main` (the Build badge).
The scripts and the frozen files are changed only by the owner, so a statement cannot be
weakened quietly to make a proof go through.

## 2. Read the statements and the definitions

**The statements.** `verification/Headline.lean` restates the 15 main results in full, each
with a one-line comment in the standard terms. In the library, start with the README's two headline theorems, `Hedge.idCheck_iff`
and `DoCalc.docalc_triangle`, and the table below them. For the exact form Lean checks,
with every implicit argument and full names, read the frozen files:
* `verification/public_statements.txt`: the definitions of `Identifiable`, `idCheck` and
  `IsHedge`, and the statements of the public results;
* `verification/statements_phase1.txt` to `statements_phase4.txt`: those of each phase;
* `verification/statements_guide.txt`: those on IDC\* without and with merging, and the core
  definitions (`DAG`, `CausalModel`, `doModel`) that the other files do not print;
* `verification/statements_guide2.txt`: `DoCalc.docalc_triangle`, `Idc.idcCheck_iff`, the examples of the
  reviewers' guide, and the definitions under them (IDENTIFY, walks, blocking, d-separation of sets).

Or print them yourself:

```bash
lake env lean verification/AuditFinal.lean    # definitions, statements, axioms
```

While reading a statement, check:
* **its hypotheses.** For example `hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u` (the latents have
  no parents), `hXO : X ⊆ Uᶜ` (the intervened variables are observed), disjointness of
  `X` and `Y`. Are they the ones the literature states, and no stronger?
* **its quantifiers.** `∀ (α : V → Type) [∀ v, Nonempty (α v)], Identifiable G α Uᶜ X Y`
  says "identifiable for every choice of nonempty finite value types". Completeness
  then means: if the check says no, there are value types for which the effect is not
  identifiable. The countermodels use bit vectors, not single bits (README, "Scope
  limits").
* **positivity.** "Identifiable" compares only models whose observed law is positive.
  This is the setting of Shpitser and Pearl (2008) and of Tian; it makes the
  completeness theorems stronger (README, near the top).

**The definitions.** [docs/definitions.md](definitions.md) is the definitions sheet. For
each core notion it gives the notion in plain words, the textbook formula with source and
page, the Lean text with file and line, the sanity theorems, and the **choices to check**:
every place where the Lean definition differs from the literature or could be questioned.
Go through it with the sources open. The core definitions are in these files:

| notion | Lean name | file |
|---|---|---|
| DAG (acyclic by a rank) | `DAG` | `PearlDoCalculus/DAG.lean` |
| causal model, joint law, marginal | `CausalModel`, `fullJoint`, `marginal` | `PearlDoCalculus/CausalModel.lean` |
| conditional independence | `CausalModel.CondIndep` | `PearlDoCalculus/CausalModel.lean` |
| intervention `do(X = x)` | `doModel` | `PearlDoCalculus/DoCalculus.lean` |
| d-separation (walks) | `DSeparated` | `PearlDoCalculus/DSeparation.lean` |
| identifiability | `Identification.Identifiable` | `PearlDoCalculus/Identification/Basic.lean` |
| conditional identifiability | `Idc.IdentifiableCond` | `PearlDoCalculus/Idc.lean` |
| the ID check | `IdAlgo.idCheck` | `PearlDoCalculus/IdAlgo.lean` |
| hedge | `Hedge.IsHedge` | `PearlDoCalculus/Hedge/Defs.lean` |

Where the library's formulation differs from the textbook's (walks for paths, a rank for
"no directed cycle", latents as vertices, cross-multiplied conditionals), the two are
proved equivalent in Lean. The sheet names each such theorem; six of them were added for
this purpose (unit V3b: `Idc.identifiableCond_iff_ratio`, `Ctf.NoiseSCM.prob_eq`,
`Ctf.ctfIdentifiable_symOf_iff`, `Hedge.isHedgeSP_iff`, `ADMG.msepPath_iff_msep`,
`ADMG.projLit_eq`). Read the statement of each equivalence as carefully as the
definition: it is what lets the textbook definition stand in for the library's.

**Sanity theorems** are the cheapest test of a definition: a wrong definition of
d-separation would fail on the chain or the collider, a wrong `Identifiable` on the bow
or the front door. The sheet lists them; the examples are in
`PearlDoCalculus/Examples/`, most proved by `decide`.

## 3. The axioms

`scripts/check.sh` checks the axioms of the 15 public results. For the other main
results:

```bash
lake env lean verification/AxiomCheck.lean    # 266 axiom lines, all standard
```

The output at the last run is `verification/axiom_check_output.txt`. For any other
theorem, write a file with `import PearlDoCalculus` and `#print axioms Name`, and run it
with `lake env lean`. A theorem that depended on an unfinished proof would show
`sorryAx`.

## 4. The kernel checks

**Lean's kernel** checks every proof during `lake build`.

**nanoda**, an independent implementation of Lean's type theory written in Rust by
another author, checks the same proofs on every tag, in GitHub Actions
(`.github/workflows/external-kernel.yml`, the External kernel check badge):
* `lean4export` writes every declaration of the library, and every declaration of Lean
  core and Mathlib that they depend on, to a file;
* `verification/export_coverage.py` checks that the file contains all of them;
* nanoda checks the file, with only the three standard axioms permitted.
* as a negative control, nanoda must reject a copy of the file in which the proof of
  `Hedge.idCheck_iff` is replaced by another theorem's (`verification/tamper_export.py`);
  an annotation of the run gives nanoda's panic.

Open the workflow's run for a tag and read its job summary: a PASS line, the commit, the
export's SHA-256, the counts by package, and nanoda's last line, `Checked N declarations
with no errors`, where `N` must equal the export's count. What it trusts (chiefly the
exporter, which reads the build output with Lean's own code) is in
[docs/results.md](results.md#external-kernel-check-with-nanoda).

**leanchecker**, shipped with Lean, replays the build output with Lean's own kernel:

```bash
verification/kernel_check.sh            # every module of the library
verification/kernel_check.sh --fresh    # all constants of the import closure, from empty
```

It catches a declaration that reached the environment without the kernel, or a
corrupted build file, but not a bug in the kernel itself, since it is the same kernel. It
was last run at tag `v4.286` (`verification/kernel_check_output.txt`).

**Lean4Lean**, the Lean 4 kernel written in Lean, checks the same export again on every
tag (`.github/workflows/lean4lean.yml`, the Lean4Lean kernel check badge). The job summary
and an annotation of the run give the number of declarations it checked, which must equal
the export's count of kernel additions. It must also reject the tampered copy of the export
used for nanoda and Gruszka, at `Hedge.idCheck_iff`. It is derived from Lean's C++ kernel, as its
authors say, so it guards against faults of the C++ code more than against faults of its
design ([docs/results.md](results.md#third-kernel-check-with-lean4lean)).

**Gruszka**, a Lean 4 kernel written from scratch in Rust that decides definitional
equality by normalization by evaluation, checks the same export on every tag
(`.github/workflows/gruszka.yml`, the Gruszka kernel check badge), after converting it with
`susz pack`. Its last line must be `accepted`. As a negative control, the same workflow
replaces the proof of `Hedge.idCheck_iff` in a copy of the export by another theorem's
proof (`verification/tamper_export.py`), and Gruszka must reject the copy at that theorem;
both annotations of the run say what happened
([docs/results.md](results.md#third-independent-kernel-check-with-gruszka)).

So today every proof has **four** kernel checks, of which **three** are independent:
Lean's kernel, nanoda and Gruszka. All three checks of the export share one link, the
exporter, which reads the build output with Lean's own code. To test that link, compare
the SHA-256 of the export in the job summaries of the three workflows for one tag: the
export is deterministic, so they must agree.

## 5. The computed answers

The checks `idCheck`, the IDC check, d-separation and the others are computable
functions, and the theorems prove them correct for all graphs. A second, cheap test of
the same thing: run them on random graphs against references written in Python from the
papers, not from the Lean code.

```bash
python3 -I verification/cross_check.py . --scale small   # a few cases per procedure
```

The full run (`--scale ci`, about 2 000 cases) is in GitHub Actions on every tag (the
Cross-check badge). [docs/results.md](results.md#cross-check-of-the-computable-procedures)
lists each reference, its source, and whether it is independent of the Lean code.

You can also run the check on a graph of your own:

```bash
lake exe idcheck examples/frontdoor.txt             # yes, and the formula
lake exe idcheck --certify examples/bow.txt         # no, the hedge, and a certificate
lake env lean examples/bow.lean                     # the kernel checks the certificate
```

The certificate states the answer as a theorem proved by `decide`, with its consequence
for identifiability, so the kernel checks the answer itself. Only the translation from
the text file to the graph is not verified; the certificate lists the numbering of the
vertices so that you can compare it with the input by eye.

## 6. The second formalization in Rocq

The directory `rocq/` holds a formalization of the core written again in Rocq, from the
papers, by an agent that does not read the Lean files: graphs and d-separation by paths,
SP08's structural causal models with the factorization proved as a theorem,
`Identifiable` after Pearl (2009) Def. 2, the bow not identifiable, the back-door and
front-door formulas, the front-door effect identifiable, and the ID algorithm of SP08
Fig. 4 as a computable check with the answers the paper states for its figures. [rocq/README.md](../rocq/README.md) lists the files;
`rocq/DEFINITIONS.md` sets each Rocq definition beside its source quote
(`rocq/SOURCES.md`) and records every reading of an ambiguous sentence. It builds in
GitHub Actions (the Rocq badge), where its gate `rocq/check.sh` also prints the
assumptions of every main theorem, all `Closed under the global context`.

Reading the Rocq definitions beside the Lean ones and the sources gives three columns per
notion. Where Rocq and Lean read a sentence differently, one of them misread it. The
plan, and what it does not establish, are in [docs/design-rocq.md](design-rocq.md): no
theorem connects the two formalizations, and the comparison by computation on a corpus
of graphs is not built yet.

## 7. Where to push hardest

The results the project claims as new are listed in the README,
[Contributions](../README.md#contributions). They deserve the most scrutiny, since no
reference proof exists to compare with:
* the gap in the published hedge argument, and its repair:
  [notes/tails-gap.md](../notes/tails-gap.md), with exact numbers reproduced by
  `verification/h4_checks.py`;
* the Verma converse for a latent of any type (`VermaConverse.verma_converse`);
* A8 (`ADMG.exo_represent`), and its counterexample for infinite value types, which is on
  paper only ([docs/results.md](results.md#negative-results));
* the conditioning set of IDC\* line 4, and the suspected errata G1 and G2 in ID\*:
  [docs/review-phase4.md](review-phase4.md) is written to be checked without the
  repository, with the published text, our reading, the smallest example and the
  strongest argument against each claim, and ends with questions for a reviewer;
* the positivity finding in Causalean, an argument on paper in
  [pull request #17](https://github.com/Jiyuan-Tan/CausalSmith/pull/17);
* the IDC check on overlapping queries (`Examples.Overlap.idcCheck_overlap_incomplete`).

None of these has been reviewed by an outside expert. Where the project reads a printed
sentence of a paper as a misprint, it is recorded as a reading, not as a finding, until it
has been checked against the published errata.

## 8. Known limits and open items

* **Finite value types, finite graphs.** No continuous variables.
* **Positivity.** Identifiability compares only models with a positive observed law.
  What holds without it is phase 5b of the roadmap.
* **Binary variables.** That a no of the ID check excludes identifiability with all
  variables binary is proved only in special cases (`tian_iff`, hedge families). The
  countermodels use bit vectors.
* **The printers are not verified.** The formula and the hedge printed by `idcheck` are
  display only; the certificate proves the expression, not its printed text.
* **Phase 4b** (conditional counterfactual completeness, M12) has a design note but no
  code. The suspected findings G6 and G7 are material for review, not claims.
* **A citation slip in a doc comment.** `Hedge.IsHedge` (`Hedge/Defs.lean`) cites SP08
  "Def. 5"; the hedge is SP08 Def. 16 (`docs/definitions.md`, section 18).
* **Not in Lean:** the counterexample to A8 for infinite types; the PR box of the
  phase-3b check C8; the ordered local Markov property.

## 9. Reporting a problem

Open an issue on [GitHub](https://github.com/Johaan70/PearlDoCalculus/issues). The most
useful report names the Lean declaration, the source with its page, and the reading you
think the definition or statement gets wrong. A disagreement about a definition is the
most valuable kind: a wrong definition can make a correct proof say something else.
