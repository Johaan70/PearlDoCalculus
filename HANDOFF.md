# Handoff: state of PearlDoCalculus and how to continue

Written for whoever continues this project: the author, another person, or an
AI assistant starting without the conversations that produced it. Status as of
tag `v5.7` (December 2026; since `v4.281` on Lean v4.33.0 and Mathlib db584cd6, the
versions Causalean uses; since `v4.285` every library file is a Lean `module`): the mathematics is done (completeness of the ID algorithm,
`Hedge.idCheck_iff`, since `v4.80`; completeness of the do-calculus for identification,
`DoCalc.docalc_complete`, and the triangle `DoCalc.docalc_triangle`, since `v4.240`), and
the cleanup is finished (`v4.86`–`v4.214`; summary in section 0).

After the cleanup, `Completeness/Trek` was merged into `Completeness/Chain` (v4.215), and
the README was cut to a short overview, with the detailed results in `docs/results.md` and
the release and audit history in section 9 (v4.216). The cleanup plan and its progress log
were moved to `docs/history/` (v4.217), and the JMLR 2008 reference (v4.218) and a
"Related work" section (v4.219) were added to `notes/tails-gap.md`. GitHub Actions runs
`scripts/check.sh` on pushes and pull requests to `main` (`.github/workflows/build.yml`,
v4.220), and the external kernel check by nanoda on every tag
(`.github/workflows/external-kernel.yml`, v4.368), and the cross-check of the computable
procedures on every tag (`.github/workflows/cross-check.yml`, v4.370). `docs/definitions.md`
(v4.371) sets each core definition beside the literature's, for a reader who is not a
specialist.

A new project has started: the completeness of the do-calculus for identification, planned
in `docs/design-docalc-completeness.md` (v4.221). Phase 1 begins with the expressions of the
do-calculus and their value in a causal model, `DoCalc/Expr` (v4.222), and the lemma that a
positive observed marginal makes every interventional marginal of observed variables
positive, `DoCalc/Positivity` (v4.223; it replaces the version in `Idc`, which assumed
nonempty value types). Phase 2 starts with the laws of sums over sets of variables,
`DoCalc/Sum` (v4.224), and the derivations `Derives`, with the safe divisors
`Expr.Positive` (`DoCalc/Derives`, `DoCalc/Positivity`, v4.225). The three rules hold
for expressions in every positive model, from the existing rule theorems (`DoCalc/Rules`,
v4.226). Every derivation is sound in every model with a positive observed marginal,
`derives_sound`, and a derivation of `P(Y | do(X))` into an observed expression without
`do` gives identifiability, `identifiable_of_derives` (`DoCalc/Soundness`, v4.227).
Phase 3 starts with rule 3 for non-ancestors as a derived step: an intervention on
variables that are not ancestors of the query in `G_{X̄}` can be dropped
(`Derives.rule3_nonanc`, `DoCalc/NonAncestors`, v4.228). With it, the effect is a sum
over an ancestral set, `P(Y | do(X)) = Σ_{D ∖ Y} P(D | do(O ∖ D))`
(`Derives.query_ancestral`, `DoCalc/OuterFrame`, v4.229). The c-factor of a set `T` is
the expression `qExpr U T = P(T ∩ O | do(O ∖ T))`, and the `anc` step of IDENTIFY is a
derivation, `Q[T ∩ S] = Σ_{(T ∖ S) ∩ O} Q[T]` (`Derives.anc_step`, `DoCalc/AncStep`,
v4.230). Phase 3 is done.
Phase 4 starts with the graph lemmas of Tian's recursion on a vertex `m` of maximal rank:
`m` is not an ancestor of the rest in `G_{X̄}`, and the side condition of rule 2 in the
block step, `dsepSet_rule2_block` (`DoCalc/MaxVertexGraph`, v4.231). Splitting off `m`
by the chain rule and rules 2 and 3 gives `Q[T] = P_m · Q[T ∖ m]` and, for `S` closed in
`T` with `m ∈ S`, `Q[T ∩ S] = P_m · Q[(T ∖ m) ∩ S]` with the same factor `P_m`
(`Derives.qExpr_split`, `Derives.qExpr_inter_split`, `DoCalc/MaxVertex`, v4.232). By
induction on `T ∖ U`, c-component factorization is a derivation: `Q[T] = Q[T ∩ S] · Q[T ∖ S]`
for `S` closed in `T`, and `Q[T] = ∏ᵢ Q[T ∩ Sᵢ]` for disjoint closed blocks that cover
`T ∖ U` (`Derives.qExpr_factor`, `Derives.qExpr_factor_list`, `DoCalc/Factorization`,
v4.233). To chain the steps of IDENTIFY, an expression whose only `prob` term is `p`
(`Expr.OnlyProb`) can have a derivation of `p` substituted into it (`Expr.substProb`,
`Derives.substProb`, `DoCalc/Subst`, v4.234). The `block` step of IDENTIFY is a
derivation: for `S` closed in `T`, `Q[T ∩ S]` derives an expression over observed
variables whose only `prob` term is `Q[T]` (Tian's formula; `Derives.block_step`,
`DoCalc/BlockStep`, v4.235). The c-components `C_y` of the ID check avoid `X`, are
the same in `G` and in `G_{X̄}`, are closed in `D = An(Y) ∖ U ∖ X`, and are equal or
disjoint, so `Q[D] = ∏ Q[C_y]` is a derivation (`Derives.qExpr_factor_ccIn`,
`DoCalc/Components`, v4.236). Phase 4 is done.
Phase 5 starts with a run of IDENTIFY as one derivation: if IDENTIFY reaches `C` from `T`,
then `Q[C]` derives an expression over observed variables whose only `prob` term is
`Q[T]`, and for `T = V` an expression without `do` (`Derives.of_identifyDerives`,
`Derives.of_identifyDerives_univ`, `DoCalc/Identify`, v4.237). A product over a list
derives the product of the derivations of its factors, so a product of factors that each
derive an observed expression without `do` does so too (`Derives.prodExpr_map`,
`Derives.exists_prodExpr`, `DoCalc/Products`, v4.238).
The do-calculus is complete for identification: with the latents as roots and `X`, `Y`
observed and disjoint, an effect that is identifiable for all value types derives an
observed expression without `do` (`docalc_complete`, `DoCalc/Complete`, v4.239). The proof
goes through `Hedge.idCheck_iff`, the outer frame, the factorization of `Q[D]` into the
c-components of the ID check, and one run of IDENTIFY per component.
With soundness this closes the triangle: the ID check says yes, the effect is identifiable
for all value types, and the effect is derivable are equivalent, as a `List.TFAE`
(`docalc_triangle`, `docalc_triangle_iff`, `DoCalc/Triangle`, v4.240). Phase 5 is done.
Phase 6 is the audit, `verification/AuditDoCalc.lean` (v4.241), run from a fresh clone of
`v4.241` (output `verification/audit_docalc_output.txt`, v4.242; section 9).

The next project is the identification of conditional effects `P(Y | do(X), W)` by
Shpitser and Pearl's IDC algorithm, planned in `docs/design-idc.md` (v4.243; its part B,
the completeness of IDC, is postponed). The IDC check moves every conditioning variable
that rule 2 allows into the intervention and then runs the ID check: the single moves
`Idc.Movable`, `Idc.Move`, `Idc.Reachable`, one round of moves `Idc.moveRound`, the moved
set `Idc.movedSet` and the check `Idc.idcCheck` (`Idc/Check`, v4.244). The order of the
moves does not matter: a movable vertex stays movable after any other move, by subgraph
monotonicity of d-separation (`Idc.Movable.after_move`, checked first by exhaustive
search, `verification/idc_monotone_check.py`), so every set that single moves reach lies
in the moved set, the moved set is reached, and nothing more can be moved from it
(`Idc.Reachable.subset_movedSet`, `Idc.reachable_movedSet`, `Idc.not_movable_movedSet`,
`Idc/Maximal`, v4.245). The check is sound: if it says yes, `P(Y | do(X), W)` is
identifiable (`Idc.idcCheck_sound`, `Idc/Sound`, v4.246), with no hypothesis on the
latents. The moves are one derivation, one step of rule 2 each, and the chain rule, a
cancellation and marginalization turn the result into the ratio
`P(Y ∪ W' | do(X ∪ M)) / Σ_Y P(Y ∪ W' | do(X ∪ M))` (`Idc.derives_frame`); the ID check
identifies the ratio, and soundness of derivations carries this back. Equal values of
`prob Y W X` give `IdentifiableCond` (`Idc.identifiableCond_of_eval`). With the latents as
roots, a yes of the check also gives a derivation of `P(Y | do(X), W)` into an observed
expression without `do`: the frame, with `docalc_complete` for the effect left by the
check in the numerator and under the sum (`Idc.idcCheck_derives`, `Idc/Derivation`,
v4.247). Conversely, every derivation of `P(Y | do(X), W)` into an observed expression
without `do` makes it identifiable, for every family of value types and with no hypothesis
on the latents (`Idc.identifiableCond_of_derives`); `Idc.idcCheck_derives_identifiableCond`
collects the two directions (`Idc/Derivation`, v4.248). Part A of `docs/design-idc.md` is
done; part B, the completeness of IDC, was postponed at that point. Part A was audited from a fresh clone
(`verification/AuditIdc.lean`, output `verification/audit_idc_output.txt`, v4.249). For part B, the
appendix proof of Theorem 6 of the IDC paper is summarized in `docs/design-idc.md` (v4.250),
and its construction was checked exactly (`verification/idc_checks.py`, v4.251). The
theorem held on every graph tested. The printed proof inherits the tails gap of
`notes/tails-gap.md`, and its base case (b) works only when read constructively. A repaired
construction for the "only if" direction is designed in `docs/design-idc.md`, section
"Part B, step 3", and checked in sections 7–11 of the same script (v4.252). It uses the
product models of `Hedge` for `P_x(W)`, Brook's lemma, and a switch at one node of `W`
fed by a path channel. Two of its lemmas (U and P) are checked but not proved. The Lean
proof of part B starts with case 1, where the ID check says yes for the condition
`P(W | do X)`: conditional identifiability and an identifiable condition would make the
joint `P(Y ∪ W | do X)` identifiable (`Idc.identifiable_union`), which the hedge for it
rules out (`Idc.idc_only_if_case1`, `Idc/CaseOne`, v4.253). Case 2 starts with Brook's
lemma in block form: two positive laws on a finite product whose cross ratios agree for
every change of one block that keeps its read part agree on every fiber of the read parts,
and are equal when the fibers have equal mass (`Idc.cross_chain`, `Idc.eq_of_cross`,
`Idc/Brook`, v4.254). Lemma U is proved: under every `do(x)` the read values `a_R` of a set
of observed non-roots of `F'` outside `X` are uniform in both product models of `Hedge`, so
the two models give them the same law (`Hedge.PM.read_law_eq`, `Idc/ReadUniform`, v4.255).
The proof is a general shift of the tree bits, the observed values and the tail bits that
keeps the joint law under `do(x)` (`Hedge.PM.joint2_gsh_do`), with the tree bits solved by
`inc_surj` (`Hedge.PM.exists_incT`). Brook's lemma, Lemma U and the gap of `Yb` on `W` then
give the switch site: a node `W0 ∈ W`, a value `t` of `W` and a value of `W0` with the same
read part, at which the two product models give different cross ratios under `do(x)`
(`Hedge.PM.switch_site`, `Idc/SwitchSite`, v4.256). The tools for the path channel are
general: independent bits and their sums, 2×2 determinants with the determinant of a
trek, and bit networks on a DAG, whose joint weight is a product over the noise terms and
whose noise map is a bijection (`Idc.sum_prodW_mul`, `Idc.det2_trek`, `Idc.joint_BN`,
`Idc.nmap_bijective`, `Idc/BitNet`, v4.257). A node of `W` that is not movable has a
back-door path to `Y`, open given `X ∪ (W ∖ {W0})` in `G` without the edges into `X` and
out of `W0`, with a directed chain from every collider outside `W` to its first node in
`W`; the path avoids `X`, ends with an edge into `W0`, and meets `W` only at colliders
(`Idc.exists_bpath`, `Idc.BPath`, `Idc/BackdoorPath`, v4.258). Lemma P is proved: the path
channel along that path, a bit network with one bit per role, carries the bit `δ` of the
parent of `W0` on the path to `y₀`. Under every `do(x)`, on the event that every
coordinate of `W` is `0`, the 2×2 matrix of the two bits has a nonzero determinant
(`Idc.lemmaP`, `Idc/PathChannel` and `Idc/LemmaP`, v4.259). The proof writes every bit as a sum of noise
terms and goes one trek at a time, from `y₀` to the parent of `W0`, with the colliders
between the treks (`Idc.BPath.det_Me`). The switch couples a model to a channel at one
node: at `W0` the value of the model is translated by `g` when a channel bit of a parent
is `1`. If no other kernel notices the translation, the joint weight factorizes, two
models with the same observed law give switched models with the same observed law, and
positivity carries over (`Idc.Msw`, `Idc.joint_do_Msw`, `Idc.marg_Msw_eq`,
`Idc.marg_Msw_ne_zero`, `Idc/Switch`, v4.260). Case 2 is proved: if no node of `W` is
movable and the ID check fails for `P(W | do X)`, then `P(Y | do X, W)` is not identifiable,
with the value types `Idc.CVal U` (a product-model value and the bits of a path channel;
`Idc.idc_only_if_case2`, `Idc/CaseTwo`, v4.261). The two models are the product models for
`P_x(W)`, switched at the node of the switch site through the path channel of its
back-door path; Lemma P and the switch site make the Möbius map of the conditional one to
one (`Idc.mobius`). The IDC check is complete: if it says no, `P(Y | do X, W)` is not
identifiable with the value types `CVal U` (`Idc.idc_only_if`; case 1 is redone for `CVal U`
with a channel of fair coins and no switch, `Idc.idc_only_if_case1_CVal`, and conditional
identifiability passes to the moved set by rule 2, `Idc.identifiableCond_moved`). With
soundness and Part A this closes the triangle: the IDC check says yes, the conditional
effect is identifiable for every family of value types, and it derives an observed
expression without `do` are equivalent (`Idc.idcCheck_iff`, `Idc.idc_triangle`,
`Idc/Complete`, v4.262). Part B of `docs/design-idc.md` is done; it was audited from a
fresh clone of `v4.262` (`verification/AuditIdc.lean`, output
`verification/audit_idc_output.txt`, v4.263).

The next phase makes the checks compute: d-separation decidable by the Bayes-ball search
with a proof that it agrees, a computable IDC check equal to `Idc.idcCheck`, and examples
by `decide`; planned in `docs/design-computable.md` (v4.264). A command-line tool (step 4)
is designed later with the owner.
Step 1 is done: the converse of Bayes-ball (every open walk is a run of the ball,
`Computable.bbReachable_of_not_blockedAux`; for `x ∉ Z` the ball decides d-separation,
`Computable.dSeparated_iff_not_bbReachable`), and a computed search from the neighbours of
`x` that decides d-separation with no assumption (`Computable.dSeparated_iff_ball`,
`Computable.dsepB_iff`, `Computable.dsepSetB_iff`, with `Decidable` instances for
`DSeparated`, `DSeparatedPath` and `SetSound.DSeparatedSet`), built on a generic
reachability search `Computable.reachSet` (`Computable/Reach`, `Computable/DSep`, v4.265).
Step 2 is done: `IdAlgo.idCheck` runs with `#eval` as it is, and the IDC check computes as
`Computable.idcCheckC`, the same rounds of moves filtered with the computed instance, with
`Computable.idcCheckC_eq : idcCheckC G U X Y W = Idc.idcCheck G U X Y W`; so completeness
and the triangle hold for it (`Computable.idcCheckC_iff`, `Computable.idcCheckC_triangle`,
`Computable/Idc`, v4.266).
Step 3 is done: `Examples/Computable` runs both checks by `decide` on the bow, the
front-door graph and Example C of `notes/tails-gap.md` (with `y → z`), decides the
front-door criterion's d-separations, and turns the answers into statements about
identifiability through soundness and completeness (v4.267). Step 4 is done: the
command-line tool `lake exe idcheck FILE` reads a graph (`a -> b`, `a <-> b`) and a query
(`query: Y | do(X)` or `query: Y | do(X), W`) from a text file and answers yes or no, with
the moved set for IDC; `--certify` writes a Lean file with the answer as a `decide`
theorem and its consequence for identifiability (`Tool/IdCheck.lean`, `examples/`,
v4.268). The tool imports nothing from the library (an executable over Mathlib would need
all of Mathlib compiled to C): it writes the graph over `Fin n` as a Lean file and runs
`lean` on it, which evaluates `IdAlgo.idCheck` or `Computable.idcCheckC`. The hedge
witness and the formula output are later phases.
The "Scope limits" of `README.md` are brought up to date: IDC is proved complete, and with
it the do-calculus for conditional effects; the tool's input translation is not verified
(v4.269).

The next phase treats conditional independence as a graphoid: `Graphoid.CondIndep` for an
arbitrary joint law, with `CausalModel.CondIndep` as the special case of `fullJoint`; the
semi-graphoid axioms for it, intersection under positivity with a counterexample without
it; and the same axioms, with intersection and composition, for d-separation of sets.
Planned in `docs/design-graphoid.md` (v4.270).
Unit 1 is done: `Graphoid.CondIndep P X Y Z` for a joint law `P` on full assignments, with
`CausalModel.CondIndep M X Y Z ↔ Graphoid.CondIndep M.fullJoint X Y Z` by definition
(`Graphoid.condIndep_fullJoint`), and the mass form used by the proofs: the mass of a full
assignment on a set, `Graphoid.condIndep_iff_mass`, monotonicity, and summing out a
disjoint set, `Graphoid.mass_sum` (`Graphoid/CondIndep`, v4.271).
Unit 2 is done: the semi-graphoid axioms hold in every joint law, with no positivity and
no finiteness of the value types: symmetry, decomposition, weak union and contraction
(`Graphoid.condIndep_symm`, `condIndep_decomp`, `condIndep_weakUnion`,
`condIndep_contraction`, `Graphoid/Axioms`). Intersection holds in a law that is positive
on `X ∪ Y ∪ W ∪ Z` (`Graphoid.condIndep_intersection`), and fails without positivity:
for three equal fair bits `x = y = w`, `x ⊥ y | w` and `x ⊥ w | y` hold but `x` and
`{y, w}` are dependent (`Graphoid.intersection_fails_without_positivity`,
`Graphoid.equalBits_not_positive`, `Graphoid/Intersection`, v4.272).
Unit 3 is done: d-separation of sets is a compositional graphoid. Decomposition and
composition hold by the pairwise definition (`Graphoid.dsep_decomp`,
`Graphoid.dsep_composition`). Symmetry, weak union and contraction, for pairwise disjoint
sets, are transferred from the axioms for joint laws through soundness and completeness,
`Completeness.dsepSet_iff` (`Graphoid.dsep_symm`, `dsep_weakUnion`, `dsep_contraction`).
Intersection holds with no positivity, for `X` disjoint from `Y ∪ W`, by a graph argument:
an open walk is cut at its first vertex in `Y ∪ W` (`Graphoid.exists_first_open`,
`Graphoid.dsep_intersection`, `Graphoid/DSep`, v4.273). The phase is done.

The next phase writes out the identifying formula: computable functions that build the
expression for `P(Y | do(X))` and `P(Y | do(X), W)` by the steps of the checks, with
theorems that a yes of the check makes the computed expression derivable, without `do` and
over observed variables; a printer to text (display only, not verified); the formula in the
output of `lake exe idcheck` and in its certificates; and the front-door and back-door
formulas as examples. Planned in `docs/design-formula.md` (v4.274).
Unit 1 is done: the steps of IDENTIFY compute as expressions, with a linear order on `V`
to choose (the largest childless vertex, `Formula.childless`), and each computed
expression is the one its derivation reaches: the block step (`Formula.blockN`,
`Formula.blockN_spec`), a run of IDENTIFY (`Formula.identN`, `Formula.identN_spec`,
following `IdAlgo.identifyN_sound`) and the run from `V` (`Formula.topExpr`,
`Formula.topExpr_spec`, `Formula/Block`). The c-components of the ID check are listed by
`Formula.components` (pairwise disjoint and covering, `Formula.components_spec`), and
`Formula.idFormula G U X Y = Σ_{D ∖ Y} ∏_C topExpr G U C`. If the ID check says yes, then
`P(Y | do(X))` derives `idFormula G U X Y`, which has no `do` and only observed variables
(`Formula.idFormula_derives`, `Formula/Effect`, v4.275).
Unit 2 is done: for a conditional effect, with the moved set `M` of the computed IDC check
and `e = idFormula G U (X ∪ M) (Y ∪ (W ∖ M))`, `Formula.idcFormula G U X Y W = e / Σ_Y e`.
If `Computable.idcCheckC` says yes, then `P(Y | do(X), W)` derives it, with no `do` and
only observed variables (`Formula.idcFormula_derives`, `Formula/Conditional`, v4.276).
Unit 3 is done: `Formula.render name e` prints an expression as text with the variable
names `name` (`P(y | z, do(x))`, `·`, `/`, `Σ_{m}`), and a variable bound by a sum while
it is in use outside gets a prime, so the front-door formula reads
`Σ_{m} (P(m | x) · (Σ_{x'} (P(y | x', m) · P(x'))))`. `Formula.toLean` prints the
expression as a Lean term for the certificates. Both are display only and not verified;
`#guard` lines check them on the front-door formula (`Formula/Print`, v4.277).
Unit 4 is done: `lake exe idcheck` prints the formula after `yes`, as the equation
`P(Y | do(X)) = …` (`Formula.renderEquation`: the variables of the query are primed when a
sum on the right binds them), and with `--certify` the certificate also has the formula
as a Lean term, `formula_eq` (the computed formula is that term, by `decide`) and
`formula_derives` (the query derives it, with no `do` and only observed variables). For
`decide`, equality of expressions is decidable through a Boolean equality
(`DoCalc.Expr.beq`, `DoCalc.Expr.beq_iff_eq`, `Formula/Print`); a derived instance gets
stuck in the kernel. New example `examples/backdoor.txt` (v4.278).
Unit 5 is done: on the front-door graph `Examples.Computable.fdG` and a back-door graph
`bdG` (`z → x`, `z → y`, `x → y`), the textbook formulas `Σ_m P(m | x) Σ_x P(y | x, m) P(x)`
and `Σ_z P(y | z, x) P(z)` are derived by hand in the do-calculus (Pearl's derivations,
side conditions by `decide`), the computed formulas are written out by `decide`, and the
computed expression evaluates to the textbook formula in every model with a positive
observed marginal (`Examples.FormulaExamples.fd_formula_eval`, `bd_formula_eval`; both are
`P(y | do x)`, `fd_formula_effect`, `bd_formula_effect`; `Examples/Formula`, v4.279). The
phase is done; simplifying the formulas is the next one.
The status paragraph of `README.md` is cut to a short status and a list of the proved
parts, one line each; its phase-by-phase account is in this file, and `docs/results.md`
gained sections on the IDC check and the computed checks (v4.280).
The plan for the work after this, phase by phase with the rules that every phase
follows, is [docs/roadmap.md](docs/roadmap.md) (v4.286).
The library passes a second replay in the kernel by `leanchecker`, the toolchain's
successor of lean4checker: per module (126 of 126), and in the fresh mode, which replays
all 404 054 constants of the import closure, Lean core and Mathlib included, into an empty
environment (`verification/kernel_check.sh`, output `verification/kernel_check_output.txt`,
`docs/results.md`, section "Kernel replay with leanchecker"; v4.287). It replays with
Lean's own kernel, so it is not an independent implementation. An external kernel is
phase V, unit V1 (v4.368): nanoda, an independent kernel in Rust, checks an export by
`lean4export` `v4.33.0` of every library constant and of everything it depends on, in
GitHub Actions (`.github/workflows/external-kernel.yml`, on every tag and by hand; the
result is in the job summary). What it checks and what it trusts are in `docs/results.md`,
section "External kernel check with nanoda".
The simplification of the formulas, so that `lake exe idcheck` prints the textbook
front-door and back-door formulas, is designed in `docs/design-simplify.md` (v4.288; approved in v4.289, with the IDC
denominator as the last unit, sum factors last, and the intervened variables printed
first). Every step that changes the expression is a derivation from the existing
constructors of `Derives`, and the printer only chooses notation; no new constructor is
needed.
Unit 1 is done: `Formula.simplify U` rewrites an expression bottom-up by the steps S1–S7
of the note (empty sums, factors `1`, division by `1`, marginals of a `prob` term,
`P(∅ | Z, do X) = 1`, ratios that are conditionals, sum factors last), testing each side
condition itself, and the result is derivable from the original in every DAG, with no
`do` and no variable added (`Formula.simplify_derives`, `simplify_doFree`,
`simplify_vars`). So the simplified formulas are derivable from the query when the check
says yes (`Formula.idFormulaS_derives`, `Formula.idcFormulaS_derives`,
`Formula/Simplify`, v4.290).
Unit 2 is done: the simplified front-door and back-door formulas are the textbook formulas
`fdKnown` and `bdKnown`, as expressions, by `decide` (T1 and T2,
`Examples.FormulaExamples.fd_simplified`, `bd_simplified`). With `idFormulaS_derives`
this gives Pearl's two formulas a second derivation, by the computed steps alone
(`fd_derives_known'`, `bd_derives_known'`), and `simplify` leaves both textbook formulas
as they are (`fd_simplify_known`, `bd_simplify_known`; `Examples/Formula`, v4.291).
Unit 3 is done: a second printer in the textbook style, display only like the first
(`Formula.renderTextbook`, `Formula.renderEquationTextbook`, `Formula/Print`, v4.292).
Products are juxtaposed, a sum reaches to the end of its group (so a sum, product or ratio
as a left factor, and a ratio as a right factor or the body of a sum, are in
parentheses), `Σ_m` for one short name, and in every set the intervened variables of the
query come first. `#guard` lines check that the two textbook formulas, the outputs of T1
and T2, print as `P(y | do(x)) = Σ_m P(m | x) Σ_{x'} P(y | x', m) P(x')` and
`P(y | do(x)) = Σ_z P(y | x, z) P(z)` (T4).
Unit 4 is done: `lake exe idcheck` prints the simplified formula in the textbook style,
and `--raw` prints the unsimplified one as before; the certificates state `formula_eq` and
`formula_derives` for the formula printed (`Formula.idFormulaS_derives`, or with `--raw`
`Formula.idFormula_derives`). On the examples the tool prints the textbook front-door and
back-door formulas, and all certificates check, in about 5 to 7 seconds each (v4.293).
Unit 5 is done, and with it the phase: the IDC denominator. Step S8 pushes a sum inward
(`sum_comm`, `sum_mul`, `mul_comm`) when that removes it everywhere, and step S9 cancels
`(a · b) / b` (`mul_div_cancel`), with the Boolean test `Formula.isPositive` for the
divisor; `DoCalc.Expr.beq` and the `DecidableEq` instance moved from `Formula/Print` to
`Formula/Simplify` for it. On the front-door graph the IDC formula for `P(y | m, do(x))`
simplifies to `Σ_x P(y | x, m) P(x)` and the one for `P(y | x, do(m))` to `P(y | m, x)`,
both derivable from the conditional effect (T5, `Examples.FormulaExamples.fd_idc_simplified`,
`fd_idc_x_simplified`, `fd_idc_derives`, `fd_idc_x_derives`); T1 and T2 still hold, and the
tool prints these formulas (v4.294).
The next item, a hedge witness in `idcheck`, is designed in `docs/design-hedge-witness.md`
(v4.295, not yet approved). After `no` the tool would print the hedge `(F, F')` and its
roots, and the certificate would prove `Hedge.IsHedge G U X Y F F'` by `decide` (with a
`Decidable` instance through `ccIn`). The printed pair is the one the proof of
`Hedge.idCheck_false_hedge` builds, and `Hedge.PM.hedge_not_ident_Y` applied to it gives
non-identifiability directly. Approved in v4.296 with three decisions: the tool prints a
textbook line (observed vertices, and the arcs with both ends in the set) and a line with
the exact sets of the certificate; for IDC the hedge of the failing case; and the ID
certificate includes `not_identifiable_of_hedge`. Unit 1 is done: `IsHedge` is decidable
(`Hedge.cconn_iff_ccIn`, `Hedge.isHedge_iff`, the instance `Hedge.instDecidableIsHedge`,
`Hedge/Witness`), and `decide` checks the hedges of the bow and of a chain with two
latents, and that the front-door graph has none (`Examples/HedgeWitness`, v4.296). In set
form the bow has two hedges, `F = {y}` and `F = {u, y}`, with `F' = {u, x, y}`
(`bow_hedges`). Unit 2 is done: the witness `Hedge.hedgeFrom` computes the hedge that the
proof of H2 builds (`stuckAt` runs IDENTIFY and returns the set where it stops), through
the lemma `Hedge.hedge_of_stuck`, now also the second half of the proof of
`idCheck_false_hedge` (statement unchanged). It is a hedge (`hedgeFrom_spec`), and with
every vertex in the list it exists exactly when the ID check says no
(`hedgeFrom_isSome`); `decide` evaluates it on the bow, the chain, the front door (`none`)
and Example C (v4.297). Unit 3 is done, and with it the item: after `no`, `lake exe
idcheck` prints the witness, a textbook line and the exact sets, and the certificate
proves `witness`, `roots` and `hedge` by `decide`, and for a query without `W`
`not_identifiable_of_hedge` by `Hedge.PM.hedge_not_ident_Y`; for a query with `W`, the
hedge of the failing case of `Idc.idc_only_if`, with `hedge_case` (v4.298).
Phase 1 of the roadmap, ADMGs and completeness without parentless latents, is designed in
`docs/design-admg.md` (v4.299, approved in v4.300 with sections on Causalean and on the
literature added): the exogenous form `exo G U`, the
embedding of its models into `G` (the projection lemma in the direction completeness
needs), and the invariance of the ID check under `exo`, to be checked exhaustively on small
graphs before any Lean. Unit 1 is done: `ADMG` (`ADMG/Defs`), and in `ADMG/Projection`
the paths through latents `ADMG.latReach`, the exogenous form `ADMG.exo` (its latents are
roots, `exo_root`; with root latents it has the edges of `G`, `exo_edge_of_root`), the
latent projection `ADMG.proj`, and A1, `proj_exo`; S-1 and S-2 by `decide` in
`Examples/ADMG` (v4.301). Unit 2 checked A5, the invariance of the ID check under `exo`,
before any proof (`verification/exo_checks.py`, output `exo_checks_output.txt`, v4.302):
on every graph with at most 5 vertices and on 11 500 random graphs with 6 and 7 vertices,
each with a latent that has a parent, the check gives the same answer on `G` and on
`exo G U` for all 7.26 million queries (about 288 000 of them with the answer no), and
`IdAlgo.idCheck` in Lean agrees with the Python transcription on 40 instances (20 with the
answer no). Unit 3 proved A4, the backward projection lemma `ADMG.exo_embed`
(`ADMG/Embed`, v4.303): every model on `exo G U` is simulated by a model `ADMG.embed` on `G`
whose latents carry copies of what reaches them through latents (value types
`ADMG.embedTypes`), with the same marginals on observed sets, with and without an
intervention on an observed set. The joint of `embed M` is the joint of `M` pushed forward
by `expand`: on an assignment whose copies are consistent the kernel factors agree, and
on an inconsistent one a latent of least rank with a wrong copy has the factor `0`. So
identifiability on `G` with the types `embedTypes α` gives identifiability on `exo G U`
with `α` (`identifiable_exo_of_embed`, and the contrapositive `not_identifiable_of_exo`
that completeness will use). Unit 4 added m-separation (`ADMG/MSep`, v4.304), defined by
walks (`ADMG.MWalk`, `ADMG.MSep`) and decided by a ball whose state is a vertex and the
mark it was entered by (`msep_iff_ball`); in a DAG it is d-separation
(`dsep_iff_msep_ofDAG`). A3, `dsep_iff_msep_proj`: for observed vertices and an observed
conditioning set, d-separation in `G` is m-separation in `proj G U`. The proof simulates
runs of the ball: a run in the projection expands into a run in `G`, and a run in `G` is
followed by an invariant (`SimInv`) that remembers, inside a stretch of latents, where the
stretch began and which edge or arc of the projection it will become; a bounce at a latent
collider becomes a bounce at the first observed vertex below it. With A1 this gives
`dsep_obs_exo` and `dsepSet_obs_exo`. A2, `msep_iff_dsep`: m-separation in an ADMG `A`
is d-separation in its canonical DAG `canon A` (one latent root per arc), from A3 and
`proj (canon A) = A` up to a bijection (`msep_map_iff`); it makes m-separation decidable
(`decMSep`). S-3 checks both computations on three graphs in `Examples/ADMG`. Unit 5
proved A5, `ADMG.idCheck_exo` (`ADMG/Complete`, v4.305): the ID check gives the same answer
on `G` and on `exo G U`. The computed sets differ (`G` may close over latents that `exo`
drops), so the proof compares *good* sets instead: `identifyTop` says yes exactly when `D`
is the only set that contains `D`, consists of ancestors of `D` inside itself and is
c-closed (`identifyTop_iff`, IDENTIFY without fuel). A good set of `G` is good in `exo G U`,
and a good set of `exo G U` with the latents on the paths that realize its edges is good in
`G`. With it, A6, `ADMG.idCheck_iff_general`: the completeness of the ID check without the
hypothesis that the latents are roots, for `V : Type`; the counterexample is that of
`Hedge.idCheck_iff` on `exo G U`, moved to `G` by A4. S-4 in `Examples/ADMG`. Unit 6
(v4.306) did the same for IDC, A7 `ADMG.idcCheck_iff_general`: cutting edges commutes with
the exogenous form (`cutIn_exo`, `cutOut_exo`), so by A3 the IDC check moves the same
vertices on `G` and on `exo G U` (`movedSet_exo`), and by A5 gives the same answer
(`idcCheck_exo`); `Idc.idcCheck_iff` on `exo G U` and A4 for conditional effects
(`identifiableCond_exo_of_embed`) finish the proof.

Phase 2 (`docs/design-phase2.md`, approved in v4.310) starts with overlapping queries. Unit
1 (v4.311) checked the claims before any proof (`verification/overlap_checks.py`,
exhaustive on graphs with at most 4 vertices, random ones with 5 and 6, and a comparison
with Lean): the ID check gives the same answer for `Y` and `Y \ X`, and the IDC check the
same for `W` and `W \ X` when `Y` misses `X ∪ W`, with no counterexample; but when `Y`
meets `X` or `W` the IDC check can say no where the normalized query `Y \ (X ∪ W)`,
`W \ X` says yes (6 292 queries, never the other way round). `Examples/Overlap` shows it on
`ovG` by `decide`. So the general IDC theorem of phase 2 is stated for the normalized check.
Unit 2 (v4.312, `ADMG/Overlap`) proved the ID part: under `do(X = x)` the marginal on `Y`
is the one on `Y \ X` (`marginal_doModel_sdiff`), so identifiability for `Y` and `Y \ X`
agree (`identifiable_sdiff_iff`); the check agrees (`idCheck_sdiff`); and A6 holds without
`hXY` (`ADMG.idCheck_iff_overlap`). Unit 3 (v4.313) did IDC: the definition depends on `Y`
and `W` only through two unions (`identifiableCond_congr`); the normalized check
`idcCheckN` (on `Y \ (X ∪ W)`, `W \ X`) is complete for any overlap
(`ADMG.idcCheckN_iff`); the raw check ignores `X ∩ W`, since a vertex of `X ∩ W` is
isolated in the rule-2 graph and moves in the first round, after which the two runs agree
(`idcCheck_sdiff_X`), so it is complete without `hXW` (`ADMG.idcCheck_iff_overlapXW`); and
`Examples.Overlap.idcCheck_overlap_incomplete` shows that `hYX` must stay for it. The tool
normalizes overlapping queries and prints `normalized: P(…)`. Unit 4 (v4.314,
`ADMG/MSepComplete`) proved the completeness of m-separation: for pairwise disjoint observed
sets, m-separation in the projection is the conditional independence of all models on `G`
with bit-vector values (`ADMG.msepSet_proj_iff`), and for an ADMG on its own, of all models
on its canonical DAG (`ADMG.msepSet_iff`); A3 or A2 and `Completeness.dsepSet_iff` do it.
Unit 5 (v4.315, `VermaConverse`) began the converse of the Verma constraint: `Implied X Y Z`
is m-separation of disjoint observed sets in the Verma ADMG, and between two observed
vertices the only one is `a ⊥ c | b` (`implied_pair_iff`, through A3 and one `decide +kernel`
over all pairs and sets on `vG`, about 7 s); the graph `vG'` (`vG` with `a → d`) keeps it, so
every implied independence is a d-separation of `vG'` (`implied_dsep`). Unit 6 (v4.316) gave
the violation: `vermaL P`, the Verma functional of an observed law (`vermaF_eq_vermaL`);
`vG'_identify` and `vermaL_eq_Q`, the proof of `verma_identify` replayed on `vG'`; the model
`M'` (fair coins, `d = a` with probability `3/4`) with `Q_M'` and `vermaSum_M'`, the Verma
sum `q(d | a)`; and `verma_converse_bool`. The arithmetic stayed in `ENNReal`, with values
`2⁻¹`, `3/4` and `1/4` read off the kernels; the fallback (cross-multiplying) was not needed.
Unit 7 (v4.317) made the main statement the one for a latent of any type, as the owner
decided: `verma_converse`, with the value types `vα β` (`β` at `u`, `Bool` elsewhere) and
`obsLaw M`, the observed law transported by `castE`; `vermaL_castE` and `vermaSum_castE`
carry the Verma sum across, and `M'_not_vG` is the argument for any value types with a
bijection to Boolean assignments. Unit 8 (v4.318) closed the phase: the axioms of the phase-2
results in `verification/AxiomCheck.lean` (136 lines in `axiom_check_output.txt`, all
standard), the roadmap, and the proposed `verification/StatementsPhase2.lean` in the design
note. v4.319 froze phase 2: `verification/StatementsPhase2.lean` (with `pp.proofs false`, as
the owner decided) and its line in `verification/phases.txt`; the owner wrote the reference
`statements_phase2.txt` with `scripts/check_phases.sh --baseline phase2`.

Phase 3 (nested Markov models) starts with its design note, `docs/design-phase3.md`
(v4.320), approved by the owner with the decisions at its end: the paper's Markov-blanket
form of the fixing step, general invariance in a phase 3b (until then the fixed kernels
are proved order-invariant only for laws of latent-DAG models), unit 9 included, positive
laws and parentless latents, and `NestedFactorizes` kept out of the freeze. Unit 1
(v4.321) committed the note's checks as `verification/nested_checks.py`, with its output.
Unit 2 (v4.322, `Nested/Fixing`, `Examples/Nested`) defined fixing on graphs as a function
of the fixed set (`fixG`), fixability, valid sequences, reachable and intrinsic sets, with
the two facts the theory runs on: fixability is antitone in the fixed set
(`fixable_mono`), and every district has a fixable vertex (`exists_fixable`). The textbook
graphs are checked by `decide`; `List.permutations` does not reduce in the kernel, so the
examples list the orders explicitly. Unit 3 (v4.323, `Nested/Reach`) decided
reachability: a round fixes every vertex outside `R` that is fixable now, which by
`fixable_mono` is valid in any order, and `reachCheck_iff` shows the rounds reach `Rᶜ`
exactly when some valid sequence does. Every district of a reachable graph is intrinsic
(`intrinsic_of_district`), and `idCheckF`, the ID check read through fixing, is defined;
the examples now decide reachability and `idCheckF` on the textbook graphs. Unit 4
(v4.324, `Nested/Kernel`, `Nested/Verma`) put in the kernel side: a kernel is a function
on full assignments, `sumOut T` sums over the values on `T` (`sumOut_union` splits a sum
along disjoint sets), `margK W S` is the marginal on `S` after fixing `W`, and `fixK`
divides by `q(x_r | x_mb(r))`, written `q · q(x_mb) / q(x_r, x_mb)`. `KIndep` is the
source's Def. 4 read literally, case (a) or case (b); with nothing fixed, case (a) is
ordinary conditional independence for positive laws (`funOf_empty_iff`). On the Verma ADMG,
fixing along ⟨a, c, b⟩ gives the Verma functional for every positive law (`fix_acb`), and
for a law with `c = a xor b` with probability 3/4 the valid orders ⟨a, c⟩ and ⟨c, a⟩ give
different kernels, 1/4 and 3/8 where every value is `false` (`fix_order_matters`).
Unit 5 (v4.325, `Nested/Tian`) connected fixing to Tian's c-factors, for models whose
latents are roots: an observed set `R` becomes `latClose G U R` (`R` with the latents that
point into it), full observed assignments become assignments of `Uᶜ` (`toObs`), and with
root latents the projection's arrows are edges of `G` and its arcs common latent parents
(`proj_dir`, `proj_bi`). Every factor of a latent-closed set is positive when the law is
(`Q_ne_zero`), and the kernel of a model is the factor of all observed vertices
(`obsK_eq_Q`). The step `fixK_Q`: fixing a fixable `r` after `W` turns
`Q[latClose Wᶜ]` into `Q[latClose (insert r W)ᶜ]`. Its proof sums out the strict
descendants of `r` first (they avoid the Markov blanket), splits off the block of the
district of `r`, and cancels the factor outside it.
Unit 6 (v4.326, `Nested/TianSeq`) chained the steps: along a valid sequence the kernel of a
model becomes Tian's `Q[latClose l.toFinsetᶜ]` (`fixSeqK_eq_Q`), so two valid sequences for
the same set give the same kernel (`fixSeqK_invariant_lat`). **Order invariance is proved
only for laws of latent-DAG models**; the general theorem is phase 3b. Holding the fixed
vertices by intervention gives the fixed kernel (`do_eq_Q`, `fixSeqK_eq_do`). `fixSet R`
chooses a valid sequence for `Rᶜ`; for latent-DAG laws it is `Q[latClose R]`, the product
of the factors of the districts of `R` (`Q_districts`, `fixSet_factor_lat`), and the law
factorizes in the nested sense (`nestedFactorizes_lat`; `NestedFactorizes` asks the
dependence only of the districts' factors). `Examples/Nested` has the source's `two_fix`
as a latent DAG, with the paper's two sequences giving the same kernel.
Unit 7 (v4.327, `Nested/IdCheck`) read the ID check through fixing: for root latents,
`IdAlgo.idCheck` on `G` equals `ADMG.idCheckF` on the projection (`idCheck_eq_idCheckF`),
so with `Hedge.idCheck_iff` an effect is identifiable for all value types exactly when
every district of `Y*` is reachable (`idCheckF_iff`). The bridge is phase 1's
`identifyTop_iff` (IDENTIFY says yes exactly when `D` is its only good set): a good set of
`G` for `latClose D` has a good observed part and conversely (`goodF_of_good`,
`good_of_goodF`), and for `D` joined by arcs inside itself, `D` is reachable exactly when
it is its only good set on the fixing side (`reachable_iff_goodF`: a valid sequence
would fix a first vertex of a larger good set, which `fixable_mono` forbids; the greedy
rounds stop at a good set). The ancestors and blocks of `idCheck` are `Y*` and the
`latClose` of its districts (`mem_ancIn_cut_iff`, `ccIn_cut_eq`).
Unit 8 (v4.328, `Nested/Markov`, `Nested/Verma`) defined the global nested Markov
property: `augW` (`G^{|W}`, the fixed vertices joined by arcs), `KGlobalMarkov` (every
m-separation in `(A.fixG W)^{|W}` gives a `KIndep`) and `NestedMarkov` (the kernel of every
valid sequence obeys it). The Verma constraint is a nested independence: for every
positive law, `d ⊥ {a, b} | c` in the kernel of `⟨a, c, b⟩` is the constraint
(`verma_nested_iff`, through `fix_acb_vermaL`: the kernel is `Σ_b vermaL P`, and it sums
to one over `d`); laws of models on the Verma graph satisfy it (`verma_nested`); every
nested Markov kernel satisfies it (`verma_of_nestedMarkov`, the m-separation by `decide`);
and phase 2's `M'` has every ordinary independence of the Verma ADMG but is not nested
Markov (`nested_converse`).
Unit 9 (v4.329, `Nested/MarkovLat`) proved that laws of latent DAGs are globally nested
Markov (`nestedMarkov_lat`, the source's `thm:dags_in_nested`), the check on the
definition of `NestedMarkov`. The graph half: in `G^{|W}` the fixed vertices form a hub
(no edge into them, arcs only among them, all joined), so two sets that both reach it
given `Z` reach each other (`hub_connect`, by the ball), and an m-separation separates one
side from the fixed vertices outside `Z` too (`augW_split`); fixing commutes with the
projection (`fixG_proj`). The law half: with the fixed vertices made random with positive
laws (`softDo`, `obsMarg`), the observed law is the fixed kernel times their laws
(`softDo_marginal`, `marginal_softDo_eq`), and d-separation in `G_{W̄}` gives
`X ⊥ Y ∪ (W ∖ Z) | Z`, which makes the conditional of `X` in the kernel a function of
`X ∪ Z` (`funOf_lat`).

Unit 10 (v4.330) closed the phase: the axioms of the phase-3 results in
`verification/AxiomCheck.lean` (all standard), the docs, and the freeze proposal in
`docs/design-phase3.md`. The freeze (v4.331): `verification/StatementsPhase3.lean` and the
`phase3` line in `phases.txt`, with the statements about laws in the `fixSeqK` form
(`fixSet`, `fixSet_factor_lat` and `NestedFactorizes` are not frozen); the owner writes
the reference `statements_phase3.txt`. **Order invariance of the fixed kernels is proved only for laws
of latent-DAG models** (`fixSeqK_invariant_lat`); for other laws the kernel may depend on
the sequence (`fix_order_matters`). General invariance, and the equivalence of
`NestedMarkov` with `NestedFactorizes`, are phase 3b. The phase stops before the freeze.

Phase 3b starts with its design note, `docs/design-phase3b.md` (v4.332), which waits for
the owner's approval. It plans four items:
* the general invariance theorem `thm:invariant` for every nested Markov law, through
  canonical district factors, with no augmented graph;
* the equivalence of `NestedMarkov` and `NestedFactorizes`, with a separator as a
  `Finset` closure, so that `NestedFactorizes` and `fixSet` can be frozen;
* A8, `exo_represent`, for the library's finite value types (the note shows that A8 fails
  for infinite types);
* the link from `KIndep ∅` to `CondIndep`.

It has twelve units. The owner approved it on 3 December 2026 (decisions in the note):
all four items in that order, A8 last and for finite value types, the separator proved
directly, unit 11 deferred. Unit 1 (v4.333) committed the checks C1–C8,
`verification/nested3b_checks.py`, and recorded the A8 counterexample in `docs/results.md`.
Unit 2 (v4.334, `Nested/CondIndep`, `Examples/Nested3b`) proved item 4: with nothing
fixed, `KIndep` is `Graphoid.CondIndep` for positive laws (`ADMG.kIndep_empty_iff`), and
for the kernel of a model `CausalModel.CondIndep` (`Nested.kIndep_obsK_iff`), with no
hypothesis on the latents; so the empty sequence of `NestedMarkov` is the ordinary global
Markov property (`Nested.condIndep_of_nestedMarkov`).
Unit 3 (v4.335, `Nested/KernelCalc`) is the calculus of kernels: positive kernels after
`W` (`PosKern`, kept by fixing, `posKern_fixK`), marginals modulo `W`, the cross-multiplied
form of either case of `KIndep` (`cross_of_kIndep`), conditionals that ignore more
conditioning (`cross_of_cross`), the marginals that fixing keeps (`margK_fixK`), the chain
rule along lists (`prod_chainK`) and telescoping sums (`sumOut_prod_suffix`).
Unit 4 (v4.336, `Nested/LocalSep`) proves the local m-separations by one ball argument:
from a random childless vertex of an ancestral set, the ball given a set that holds the
rest of a district and its parents stays in the district (`msep_of_district`); so the
ordered local separation (`local_msep`), the separation of a fixable vertex by its Markov
blanket (`nd_msep`) and the adjacent swap (`swap_msep`). No augmented graph is used. It
also has topological lists (`exists_topo`, `exists_friendly`) and the sets of
`lem:permute`.
Unit 5 (v4.337, `Nested/DistFactor`) defines the district factors along a topological list
(`distK`), proves that a Markov kernel is their product with each factor a kernel over its
district depending only on the district and its parents, and that they do not depend on the
list (`distK_order`, the source's Lemma 15): a childless last vertex is bubbled to the end
by adjacent swaps (`swap_msep` across districts, the chain rule within one). So a positive
nested Markov law nested-factorizes, with kernel factors
(`nestedFactorizesK_of_nestedMarkov`, `nestedFactorizes_of_nestedMarkov`).
Unit 6 (v4.338, `Nested/Permute`) proves the source's `lem:permute` (`fixK_comm`): two
fixable vertices can be fixed in either order, for a kernel that is globally Markov and
stays so after fixing either. Fixing divides by `q(x_r | x_{mb(r)})`, which is the
chain-rule factor of `r` along a list friendly to `r` (`chainK_friendly`). In one district
the two divisors multiply to a symmetric joint conditional (`divisor_same`, `condK_pair`);
in different districts each divisor is unchanged (`divisor_other`), since fixing keeps the
other chain-rule factors (`chainK_fixK`) and a divisor is its district factor over its sum
(`divisor_eq_distK`).
Unit 7 (v4.339, `Nested/Invariance`) proves the source's `thm:invariant` for every positive
nested Markov law (`fixSeqK_invariant`): the first vertex of one valid sequence is fixable
at every step of the other, so `fixK_comm` moves it to the front (`bubble_fix`). So
`fixSet R p` is the kernel of every valid sequence for `Rᶜ` (`fixSet_eq`), and the kernel of
a reachable set is the product of the kernels of its districts (`fixSet_factor`, the
source's `thm:global-reachable-factorization`; phase 3 had it for latent-DAG laws): fixing
the vertices outside a district in decreasing rank keeps its factor (`fixRest`).
Unit 8 (v4.340, `Nested/Separator`) proves the converse, so the source's
`prop:nested_global_factorization` for positive laws (`nestedMarkov_iff_nestedFactorizes`),
and the literal definition with kernel factors is equivalent (`nestedFactorizes_iff_K`).
Given an m-separation in `G^{|W}`, `augW_split` separates one side `X` from the fixed
vertices outside `Z` too. The margin on the ancestors `S` is the kernel of a valid sequence,
since fixing a childless vertex of a kernel that factorizes at the top sums it out
(`fixK_childless`, `margin_seq`); so it factorizes over the districts of the induced graph.
The closure of `X` under their hyperedges through vertices outside `Z` misses the other
side (`famClosure_disjoint`, the check C3, by a ball argument), so the margin splits and
gives case (a) of `KIndep` (`funOf_of_split`).
Unit 9 (v4.341, `ADMG/Represent`) proves A8 for the finite value types of the library
(`exo_represent`): a latent becomes the noise of a response function from its parents'
values, drawn independently for each parent configuration (`respLaw`), and evaluating the
response functions maps the joint of the representation on `exo G U` to the joint of `M`,
with and without interventions on observed sets (`fullJoint_represent`,
`fullJoint_do_represent`). The fibre condition factors over the vertices, so the sum over it
is a product (`map_evalAll_eq`). For infinite value types A8 is false (`docs/results.md`).
Unit 10 (v4.342, `Nested/General`) removes the hypothesis `hroot` from phase 3's
statements about laws: the observed law of every latent DAG is nested Markov
(`nestedMarkov_general`), the kernels of valid sequences are interventional laws
(`fixSeqK_eq_do_general`), and the ID check is the fixing check
(`idCheck_eq_idCheckF_general`, by A5). The representation of A8 has root latents and the
same projection; its observed kernel is that of `M` relabelled coordinatewise
(`obsK_represent`), and relabelling commutes with fixing (`fixSeqK_relab`) and keeps the
independences (`nestedMarkov_of_relab`). The hypothesis `[∀ v, Nonempty (α v)]` is not
needed, since a model's value types are nonempty (`nonempty_of_model`).
Unit 12 (v4.343) recorded the axioms of phase 3b in `verification/AxiomCheck.lean` (all
standard), updated the docs, and proposed the freeze in `docs/design-phase3b.md` (section
"Freeze proposal"): a `verification/StatementsPhase3b.lean` with 370 lines of output. Unit
11 (the PR box of C8 in Lean) is deferred. The freeze (v4.344), as the owner decided:
`verification/StatementsPhase3b.lean` and the `phase3b` line in `phases.txt`, with
`NestedFactorizes`, `NestedFactorizesK`, `fixSet` and the general theorems frozen; the owner
writes the reference `statements_phase3b.txt`.

Phase 4, counterfactuals, starts with its design note, `docs/design-phase4.md` (v4.345),
approved on 4 December 2026 with the owner's decisions recorded in the note. It plans:
* structural models in response-function form on the library's DAGs (kernels do not
  determine counterfactuals, so `CausalModel` is not enough), with the link to
  `CausalModel`, A8 and Causalean;
* the Galles–Pearl properties proved from the semantics;
* the counterfactual check of Correa, Lee and Bareinboim restricted to P\*, sound and
  complete, with ID\* and IDC\* proved equivalent to it after repairs;
* nested counterfactuals through the unnesting theorem.

The note records four problems in the published ID\* and IDC\*, with numerical checks in
`verification/phase4_checks.py` (committed with its output):
* line 8 needs minimized subscripts;
* the line-6 subscript can be ill-formed;
* line 6 versus line 7 is ambiguous;
* IDC\* line 4 appears to be printed without its conditioning set, and gives wrong values
  as the note reads it. This is a *suspected erratum* until its Lean witness exists and an
  adversarial review has been done (owner's decision); nothing about it goes into
  `docs/results.md` before then.

Unit M1 (v4.346, `Ctf/Model`, `Examples/Ctf`) defines the models and the semantics.
* An `SCM` gives each vertex, latents included, a law on its response functions.
* `eval` is the potential response under an intervention `Interv` (a partial assignment);
  `prob M γ` sums the weights of the units on which every event of `γ` holds, so the
  events may lie in several worlds.
* `SCM.toCM` reads off the kernels, `ofCM` is the independent coupling (A8's `respLaw` at
  every vertex), and `toCM_ofCM` says every `CausalModel` arises.
* `prob_world`: events in one world are the interventional law of
  `doModel (toCM M) X x`.
* `Examples.Ctf.kernels_not_determine` (check D1): two models on `X → Y` with the same
  kernels and different probabilities of necessity and sufficiency.

Unit M3 (v4.347, `Ctf/Axioms`) proves the Galles–Pearl properties from the semantics,
pointwise in the unit: `effectiveness`, `composition_single` and `composition` (from the
general `eval_eq_of_agrees`), `consistency`, `exclusion` (from `eval_local`) and
`reversibility`, which needs only `y ≠ w` and follows from exclusion and composition by a
split on the ranks. In probability: effectiveness drops or falsifies events
(`prob_cons_of_eq`, `prob_cons_of_ne`), `prob_consistency`, and the bound of a
counterfactual by each of its worlds (`prob_two_worlds_le`).

Unit M4 (v4.348, `Ctf/Ancestral`) has the first steps of the counterfactual check,
pointwise: interventional minimization (`minimize`, `eval_minimize`, CLB21 Lemma 2), with
the ancestors in `G_{X̄}` computed by `IdAlgo.ancIn` (`ancCut`); one event of the
ancestral factorization (`eval_eq_parVal`, `eval_doPa`: a ctf-factor event is a response
event); marginalization (`prob_eq_sum`).

Unit M5a (v4.349, `Ctf/Factor`) has the probability facts the check needs: independence
of events on disjoint sets of response functions (`pr_and_of_disjoint`,
`pr_forall_eq_prod`, CLB21 Theorem 2), and, with root latents, a consistent ctf-factor
as a single world with the interventional law of the kernels (`factor_iff_world`,
`pr_factor_eq_marginal`, CLB21 Theorem 3). The symbolic check of M5b was prototyped first
(`verification/phase4_symbolic.py`); it never passes where the concrete ctfID fails.

Unit M5b (v4.350, `Ctf/Query`, `Ctf/Check`) has symbolic queries (`SAtom`, `SQuery`,
labels interpreted injectively at each vertex by `Interp`), identifiability from P\*
(`AgreeStar`, `CtfIdentifiable`), the computable counterfactual check `ctfCheck` of
CLB21 restricted to P\* (minimize, take the ancestors, unify labels by key equality,
check Definition 6 per c-component), and its soundness `ctfCheck_sound`, for root
latents. The probability is a sum over consistent assignments of products of P\* terms
(`prob_eq_ctfVal`).

Unit M7a (v4.351, `Ctf/Names`) starts completeness on a new route, completeness by
success bits (`docs/design-phase4.md`, Progress, v4.351), prototyped in
`verification/phase4_complete.py`: the check's key equality is an equivalence when the
query is not `0`, and its classes get names, so that a failed Definition 6 pair has
different names.

Before M7b, `Examples/IdcStarG4` (v4.352) is the Lean witness of G4, the suspected
erratum in IDC\* line 4: on `Z ↔ C ↔ Y` the printed test for the evidence `z` holds
(`Y`, `Z` d-separated given `∅`), but in a positive model `P(y | z, c) = 9/16` and
`P(y | c) = 1/2` (`g4_witness`). It stays a suspected erratum until the adversarial
review.

Unit M7b (v4.353, `Ctf/SeedModel`, `Ctf/Inconsistent`) builds the countermodels from an
abstract chain (`Ctf.Chain`): elements `(W i, τ i)` linked by sources of randomness, whose
ends cannot both be read in one world (D1 or D2). The models with last edge bit
`c = true` and `c = false` agree on P\* for every noise level (`Chain.agree`, by flipping
every edge bit, or by the identity), their observed law is positive with noise
(`Chain.marginal_ne_zero`), and noise moves probabilities by at most `1 - (1 - δ)ⁿ`
(`Chain.pr_ge`, `Chain.pr_le`). All success bits are `1` only when `c = true`
(`Chain.c_eq_true_of_sg`).

Unit M8 (v4.354, `Ctf/ChainOf`, `Ctf/Complete`) proves **completeness**: if the check
fails, the chain of a failed Definition 6 pair (a shortest path in the c-component, or
the vertex's own randomness) gives two models that agree on P\*, the first with a positive
observed law, with different probabilities of the query (`Ctf.ctfCheck_complete`). With
soundness, `Ctf.ctfCheck_iff`: for root latents and an observed query, the check passes
exactly when the query is identifiable from P\* for every finite set of values. The
collapse and the all-success evaluation are `Ctf.named_of_holds` and `Ctf.named_of_sg`.

Unit M2 (v4.355, `Ctf/Transfer`, `Ctf/Exo`) lifts the decision theorem to every latent
DAG (`Ctf.ctfCheck_iff_exo`): the check run on `exo G U` decides identifiability from P\*
on `G`. Identifiability transfers back along any pointwise simulation
(`Ctf.ctfIdentifiable_of_sim`); A8\* (`Ctf.simA8`) and A4\* (`Ctf.simA4`) are two such
simulations, between `G` and `exo G U` in each direction.

Unit M6 (v4.356, `Ctf/Graph`) is SP08's make-cg on the check's copies: the variables of
the query with minimized subscripts (the repair G1), merged by the check's key equality
(SP08 Lemma 24), with known values and parents; INCONSISTENT exactly when the query is
`0`. Its soundness is pointwise (`Ctf.makeCg_merge`, `Ctf.makeCg_known`,
`Ctf.prob_eq_zero_of_inconsistent`). `Examples/CtfGraph` runs it on T22's form of SP08's
running example, with T22's merges and answers.

Unit M10 (v4.357, `Ctf/IdStar`) is SP08's ID\* on that graph, with the repairs G1–G3.
Line 8 is read as SP08 Thm 32 states the criterion, so a conflict between two subscript
values counts too. Line 8 is then CLB21's Definition 6 value by value
(`Ctf.line8_eq_def6`), so ID\* succeeds exactly when the check passes (`Ctf.idStar_eq`).
It is sound and complete (`Ctf.idStar_iff`, `Ctf.idStar_iff_exo`), and Thm 32's criterion
is the failure of line 8 (`Ctf.not_identifiable_iff_cgWitness`). `Examples/CtfIdStar`
holds the Lean witnesses of G1 (`g1_witness`) and G2 (`g2_witness`). It also shows that
line 8 as printed (`x ∈ sub(S)`, `x′ ∈ ev(S)`) passes the w-graph (`pns_lit8`).

Unit M9 (v4.358, `Ctf/Twin`) is the twin model. It is a causal model in the library's
sense, on a graph with:
* one node for each copy (a vertex under a minimized subscript);
* one response node for each vertex.

Every copy evaluates to its potential response, also under `do(Y_t = y)`, where the copies
below `Y_t` get `Y := y` in their subscripts (`Ctf.eval_twin`). So the library's rule 2
reads back as a statement about copies in `M` (`Ctf.twin_rule2`), which is IDC\* line 4,
repaired (G4). The model is built on the unmerged copies, not on the merged graph the
design note proposed: merges hold only on the query's event. Check D8
(`verification/phase4_twin_check.py`) compares the two readings of line 4 on 1 209
queries:
* they agree on 1 206;
* one query succeeds only with merges, two only without;
* neither reading gives a wrong value.

Unit M11 (v4.359, `Ctf/Idc`) is IDC\*, SP08's algorithm for conditional queries
`P(γ | δ)`, with line 4 repaired (G4), and its soundness (`Ctf.idcStar_sound`):
* **The test** (`test4`): an event of δ with copy `c` moves into the subscripts when `c`
  is not a copy of γ, and the copies of γ and `c` are d-separated by the other copies of
  δ in the twin graph without the edges out of `c` (`Computable.dsepSetB`).
* **The move** (`step4`): the event leaves δ, and every event of γ and δ below `c` gets
  `c`'s value in its subscript.
* **Line 5** asks the check for `γ ∧ δ` and for `δ`.
* **One step keeps `P(γ | δ)`** in every model where `δ` is possible, and keeps `δ`
  possible (`Ctf.ratio_step`). The proof is `twin_rule2` with composition.

Check D9 (v4.360, `verification/phase4_idc_reference.py`) tests conditional
identifiability against a reference built on CLB21 Lemma 3 (design note, Progress v4.360).
It records:
* **G6**, a suspected incompleteness of the repaired IDC\*, and an amendment that closes
  every certain gap D9 found;
* **a suspected gap in CLB21 Lemma 3, G7** (named by the owner after v4.363): its "if and
  only if" fails in one direction under each reading of "the factor is identifiable".

M12, conditional completeness, moved to a phase 4b by the owner's decision.

Unit M13 (v4.361, `Ctf/Nested`) is nested counterfactuals (CLB21):
* **Natural interventions** (`NInterv`): a tree of plain interventions, constants, and
  natural nodes `w := w_m`, which set `w` to its potential response under `m`. In a unit,
  the tree is a plain intervention (`NInterv.world`).
* **CUT, the equation** (`Ctf.cut`, CLB21 Thm 4): a natural node is a sum over the
  values `b` of `w_m`, with `w := b` and the event `w_m = b`. So every nested query is a
  finite sum of unnested ones, and agreement on every term gives agreement on the sum
  (`Ctf.cut_agree`). CUT's "iff" is not formalized.
* **The mediation formula** (`Ctf.mediation`): on `X → Z → Y`, `X → Y`,
  `P(Y_{x', Z_x} = y) = Σ_z P(Y_{x' z} = y) · P(Z_x = z)`.

Unit M14 (v4.362) closes phase 4 without M12:
* the axioms of the phase in `verification/AxiomCheck.lean`, all standard;
* a phase 4 section in `docs/results.md`, with the proved results only (no findings
  before the adversarial review);
* the proposed `verification/StatementsPhase4.lean` in the design note (section *Freeze
  proposal*), with the decisions left to the owner.

The freeze (v4.363), as the owner decided:
* `verification/StatementsPhase4.lean` and the `phase4` line in `phases.txt`; the owner
  writes the reference `statements_phase4.txt`;
* `idcStar` is frozen as it is, with G4 repaired, and `idcStar_sound`; phase 4b adds the
  amended algorithm under a new name;
* the witnesses of G1, G2 and G4 are frozen, still worded as suspected errata;
* the internal helpers are left out;
* IDC\*'s examples are checked by `#eval` only, so no frozen statement is about a run
  of `idcStar`.

v4.364 adds `docs/review-phase4.md`, the material for an adversarial review of the
suspected errata G1, G2 and G4 and the suspected findings G6 and G7. It is documents
only and is meant to be checkable without the repository. For each item it gives:
* the published text with pages, our reading, and the smallest example;
* what Lean proves and what is only computed;
* the strongest argument against the claim.

It ends with 16 questions for the reviewer.

Check D10 (v4.365, `verification/phase4_review_checks.py`) prints every number in the
review that no earlier check or Lean prints, so each number there comes from a committed
script.

v4.366 adds the design note of phase 4b, `docs/design-phase4b.md`, awaiting the owner's
approval (documents and a Python check only, no Lean).
* **The reading.** Identifiability of the value `P(γ | δ)`, as frozen; the conditional
  distribution is a corollary.
* **The procedure.** An exact decision procedure from steps that keep the conditional:
  minimization, the zero test, dropping events of γ implied by the rest, and line 4 as
  frozen. Line 5 is exact when `δ′` or `γ′ ∧ δ′` is identifiable (lemmas L1 and L2); the
  residual rests on a conjecture, R.
* **The plan.** An exact oracle first (D12), then the amended IDC\* as `idcStarA`. M12 only
  after D12 is clean and R has a proof on paper.

Check D11 (v4.366, `verification/phase4b_open_split.py`) splits D9's 83 open failures:
* 55 have an identifiable `δ′`, so the frozen `ctfCheck_iff` and L1 decide them;
* 2 fall to L2;
* 26 are residual, and one of them, (15, 3), is identifiable with binary values only.

v4.367 records the owner's answers to the note's questions (section 10): reading (V)
with (D) as a corollary; every value set; line 4 as T1; the name `Ctf.idcStarA`; D12
before any Lean, with a stop if a query stays open or a residual query is identifiable;
M12 only after D12 is clean and R has a paper proof that has passed an adversarial review,
with a stop at about 3 000 lines; G6 retired as a claim, with E2 and (198, 2) kept as
sanity examples; the CTFID trace on E1 kept out of the review document until the review
is done; positivity unchanged. No 4b code is started: phase V (verification) comes first.

v4.368, phase V, unit V1: the external kernel check.
* **The tools:** nanoda (`nanoda_lib` `7aa17cf`) on an export by `lean4export` `v4.33.0`.
* **What is exported:** the library's 6 860 safe constants, listed by
  `verification/ExportNames.lean`, and the 26 317 constants they depend on.
  `verification/export_coverage.py` checks that every listed constant is in the export.
* **Where it runs:** in GitHub Actions (`.github/workflows/external-kernel.yml`), on every
  tag and by hand.
* **On this server:** only a trial export of `PearlDoCalculus.Util.Finset`, streamed and
  never written to disk.
* **Where to read more:** `docs/results.md`, "External kernel check with nanoda".

v4.369 fixes V1's first run, which failed with nanoda's exit code 2 and no message.
* **The cause:** the list held 43 `partial` compiler helpers (`f._unsafe_rec`), which
  nanoda refuses. The step ran under `bash -e`, so it stopped before printing nanoda's
  error stream.
* **The fix:**
  * `ExportNames.lean` leaves `partial` definitions out and writes the dependency closure
    with its packages;
  * `export_coverage.py` checks that the whole closure is in the export (Mathlib 12 081,
    Init 7 261, Batteries 115, the library 6 860);
  * the nanoda step prints nanoda's output and errors whatever the exit code, and requires
    nanoda's count of checked declarations to equal the export's.
* **Tried on this server** with a tiny export of `PearlDoCalculus.Blocking`.

v4.370, phase V, unit V2: the cross-check of the computable procedures.
* **The script:** `verification/cross_check.py`, run by `.github/workflows/cross-check.yml`
  on every tag and by hand.
* **The references:** written from the papers. Its table in `docs/results.md` says which
  are independent.
* **On this server:** the small scale passes, 120 cases in 77 seconds.
* **The one mismatch found** while writing it was a reference's reading of SP08's
  C-forest, now fixed.

v4.371, phase V, unit V3: the definitions sheet, `docs/definitions.md`.
* **For each core definition:** a paragraph in plain words, the textbook formula with
  source and page, the Lean definition verbatim with file and line, the sanity theorems,
  and the choices that differ from the literature or could be questioned.
* **The pages** were checked against the text of Pearl (2009), SP08, SP06, RERS (2023)
  and CLB21. The book *Causality* is cited only as Pearl (2009) cites it.
* **Citation numbers corrected:** SP08's ID is Fig. 4 and its IDC Fig. 7; the C-forest
  and the hedge are Defs. 15–16; SP06's IDC is Fig. 3. Fixed in `docs/results.md`,
  `cross_check.py` and `docs/design-hedge-witness.md`. The doc comment of `Hedge.IsHedge`
  still says "Def. 5"; it is left for the next commit that touches `Hedge/Defs.lean`.

Phase V, unit V3b turns the equivalences that `docs/definitions.md` argued into theorems,
one commit and tag each.
* **v4.372, conditional identifiability as a quotient:** `Idc/Ratio`.
  `Idc.identifiableCond_iff_ratio` proves the cross-multiplied `IdentifiableCond`
  equivalent to `IdentifiableCondRatio`: the two conditionals agree wherever both models
  give the condition positive probability. The same commit corrects the sheet, which said
  in v4.371 that the counterfactual and nested results still assume root latents;
  `Ctf.ctfCheck_iff_exo` and `Nested.nestedMarkov_general` already remove it.
* **v4.373, models with noise:** `Ctf/Noise`. `NoiseSCM` has any finite noise per vertex
  and deterministic equations; `NoiseSCM.prob_eq` proves that it and its response-function
  form give every counterfactual query the same probability, and `NoiseSCM.prob_ofSCM`
  that every `SCM` is such a model.
* **v4.374, symbolic and fixed values:** `Ctf/Pattern`. `CtfIdentifiableVal` is SP08's
  identifiability of a query with fixed values. Permuting the values of each vertex changes
  no counterfactual probability (`prob_relabel`), so only the pattern of equal values
  matters (`ctfIdentifiableVal_relabel_iff`), and `ctfIdentifiable_symOf_iff` proves the
  symbolic pattern of a query identifiable exactly when the query is.
* **v4.375, SP08's hedge:** `Hedge/Literal`. `IsCForest` and `IsHedgeSP` are SP08 Defs.
  15–16 as written, with C-forests as subgraphs in which each observed vertex keeps at
  most one child (latents are the arcs). `isHedgeSP_iff`: with parentless latents and `X`
  observed, such a hedge exists exactly when an `IsHedge` exists for the same query.
* **v4.376, m-separation by paths:** `ADMG/MSepPath`. `MSepPath` asks that every path be
  blocked; `msepPath_iff_msep` proves it the same as `MSep`, by walks. Cutting out a loop
  keeps an open walk open (`not_blocked_shortcut`), so a shortest open walk is a path.
* **v4.377, RERS's latent projection:** `ADMG/ProjLiteral`. `LitDir` and `LitBi` are RERS
  Definition A.2 (i) and (ii) as written, with paths in the DAG; `projLit_eq` proves the
  ADMG they define equal to `proj G U`, for any latents (they may have parents).
* **v4.378, positivity stated up front:** the README says near the top that "identifiable"
  means among models with a positive observed law, with a pointer to section 17 of
  `docs/definitions.md`.

v4.379, phase V, unit V5: the design note of an independent formalization of the core in
Rocq, `docs/design-rocq.md`, awaiting the owner's approval; no Rocq code yet.
* **Toolchain:** Rocq 9.2 (or 9.1) with MathComp 2.5, probabilities in any ordered field,
  no axioms; run only in GitHub Actions with the official MathComp image, nothing installed
  on this server.
* **Independence:** written from Pearl (2009), SP08 and RERS in fresh sessions by a
  separate agent that cannot read the Lean files, in different formulations (paths,
  structural models, SP08's recursive ID). The note says plainly that the same model
  family writes both sides.
* **Scope:** the core definitions, the ID check as a function, and the textbook facts
  proved in Rocq; then a corpus exported from Lean, checked by `vm_compute` in CI, with
  negative controls. The completeness theorems are not reproved.
* **Units R0–R9,** about 4 000 to 5 000 lines of Rocq; four questions for the owner (Q1–Q4).

v4.380: the owner approved the Rocq note, with decisions recorded in its section 7:
MathComp only, over a general number field; SP08's structural model as the definition, with
the factorization proved in Rocq; CI first (a capped local Rocq only if the loop is clearly
too slow after R2); the review by Gemini and GPT is unit V4, needed before V5 is done but
not before the first corpus run. Stops for review after R3 and R5. Images: MathComp 2.6.0
on Rocq 9.3.

v4.381, unit V5, R0: the Rocq toolchain. `rocq/` (README, `_CoqProject`, the skeleton
`theories/Skeleton.v`), its gate `rocq/check.sh` (scan, build in the pinned image, audit of
the assumptions of the theorems in `rocq/audit.txt`, errors as annotations), `rocq/ci_wait.sh`,
the workflow `.github/workflows/rocq.yml`, and the writer agent
`.claude/agents/rocq-writer.md`. The image reports rocq-core 9.3.0, MathComp 2.6.0 and
rocq-stdlib 9.2.0. A CI run takes about 75 seconds, and errors are read back through the
public API as annotations. Details in `docs/design-rocq.md`, section 8.

v4.382, unit V5, R1: the source pack, written by the writer agent from the papers:
`rocq/SOURCES.md` (the quoted definitions with pages), `rocq/CORPUS.md` (the corpus format)
and `rocq/DEFINITIONS.md` (the reading sheet, 35 readings taken; some read printed
sentences of Pearl09 Def. 2 and SP08's front-door passage as apparent misprints, which are
readings for this formalization, not checked against published errata). No Rocq code.

v4.383, unit V5, R2: graphs and d-separation in Rocq (`rocq/theories/Graph.v`, `DSep.v`,
`DSepCheck.v`, `DSepExamples.v`; 585 lines): d-separation by simple paths (Pearl09 Def. 1),
a computable check proved to reflect it for every graph, adjacent vertices never separated,
and the chain, fork and collider as general theorems. Four CI rounds, about 7 minutes of
waiting: the CI-only loop stays.

v4.384, unit V5, R3: SP08's causal models in Rocq (`rocq/theories/DepFun.v`, `Model.v`,
`Factorization.v`; 653 lines): models with independent private backgrounds and mechanisms
that read only the parents, the law of the solution, `do` by replacing mechanisms, and
Pearl09 eq. (15) and (17) proved as theorems, with the factor equal to the conditional
`P(vᵢ | paᵢ)` wherever it is defined. Work stops here for the owner's review.

v4.385, unit V5, R4: identifiability in Rocq (`rocq/theories/Identifiable.v`, `Bow.v`;
367 lines): Pearl09 Def. 2 for P(y | do(x)) among models on an acyclic graph with
parentless latents and a positive observed law, the two models having the same observed
value sets; the effect in the bow is not identifiable, for every number field, by SP08's
two models of Theorem 10 made positive with a fair coin at Y. The owner reviewed R0–R3 and
asked that the apparent misprints in the papers stay readings, not findings, until checked
against published errata; `rocq/DEFINITIONS.md` says so. Four CI rounds.

v4.386, unit V5, R5: the back-door and front-door formulas in Rocq
(`rocq/theories/Criteria.v`, `Adjustment.v`, `BackDoor.v`, `FrontDoor.v`; 753 lines): the
back-door and front-door criteria as definitions with computable checks proved to reflect
them; on the back-door graph, P_x(y) = Σ_z P(y | x, z) P(z) (Pearl09 eq. (25)), and on the
front-door graph, P_x(y) = Σ_z P(z | x) Σ_{x'} P(y | z, x') P(x'), each in every model with
a positive observed law, for every number field and all finite value sets. The formulas
are proved on these two graphs only; a general "criterion implies formula" would need the
global Markov property. Four CI rounds. Work stops here for the owner's review.

v4.387, the README unit, as the owner asked after reviewing R4 and R5:
* **The Aanderaa Architecture:** the README names the project's verification standard
  (every lemma and theorem confirmed by at least three mutually independent checks, each
  with the best technology available at the time) and gives a table of its layers: Lean's
  kernel with the gate, leanchecker, nanoda, the cross-check, the definitions sheet, the
  Rocq formalization and the frozen statements, each with whether it is independent and
  what it does and does not check. It says that today every proof has two independent
  kernel checks, since leanchecker replays Lean's own kernel.
* **Badges** for the four workflows (Build, External kernel check, Cross-check, Rocq).
* **Contributions:** what is new (the tails-gap repair, the Verma converse for any latent
  type, A8 and its counterexample for infinite types, the conditioning set of IDC\* line 4,
  the positivity finding in Causalean, `ovG`), apart from the verification of known theory
  and from the tool.
* **`docs/auditing.md`:** a guide for a mathematician who wants to audit the library.
* The README's scope line "Interventions only. No counterfactuals" was out of date since
  phase 4 and is corrected.

v4.388, phase V, unit V1b: a third kernel check, by Lean4Lean.
* **The checker:** Lean4Lean, branch `arena-v4.33.0` (commit `f38a450`), the Lean 4 kernel
  written in Lean; its `--import` mode replays a `lean4export` file into an empty
  environment with its own type checker, as the Lean Kernel Arena runs it.
* **The workflow:** `.github/workflows/lean4lean.yml`, on every tag and by hand. It makes
  the same export as V1, requires exactly the three standard axioms in it, and requires
  Lean4Lean's count of checked declarations to equal the export's kernel additions, which
  `verification/export_coverage.py` now prints (one per inductive block, not per
  constructor and recursor).
* **The first run** (branch `v1b-wip`): 25 461 kernel additions checked, of an export of
  26 765 declarations, in 1 min 37 s, with 1.4 GB.
* **Independence:** Lean4Lean is derived from the C++ kernel, and says so, so it is a third
  kernel check but not a third independent one. A checker written from scratch (for
  example gruszka, Rust, normalization by evaluation) is left to the owner's decision.
* **Owner's review:** good. Keep Lean4Lean, described as derived from the C++ kernel; try
  Gruszka beside it (unit V1c).

v4.389, phase V, unit V1c: a third independent kernel check, by Gruszka.
* **The checker:** Gruszka 0.2.7 (commit `1eb4f7e`), a Lean 4 kernel written from scratch
  in Rust (normalization by evaluation), on the same export as V1, converted by `susz
  pack` (crate `susz` 0.5.0). Both built from source, `cargo --locked`.
* **The workflow:** `.github/workflows/gruszka.yml`, on every tag and by hand. It requires
  exactly the three standard axioms in the export, the last line `accepted` of a full
  check, and a negative control: `verification/tamper_export.py` replaces the proof of
  `Hedge.idCheck_iff` in a copy of the export by an earlier theorem's proof, and Gruszka
  must reject the copy at `Hedge.idCheck_iff`.
* **The first runs** (branch `v1c-wip`): the export (26 765 declarations) accepted in 3.4
  to 4.4 s, with at most 0.7 GB; the copy rejected, "value's type does not match the
  declared type". A first control swapped two proofs, which `susz pack` refused (an
  expression used before its definition).
* **So:** three independent kernel checks of every proof (Lean, nanoda, Gruszka), all
  three behind the same exporter; Lean4Lean a fourth, not counted as independent.

v4.390, unit V5, R5b: the front-door effect is identifiable in Rocq
(`rocq/theories/Transport.v`, `FrontDoorId.v`; 271 lines): general lemmas carrying sums,
marginals and conditionals of the observed law from one model to another along R4's
identification of observed value sets, and `frontdoor_identifiable`, R4's `Identifiable`
for the front-door graph, derived from R5's front-door formula, for every number field.
Reading 52. Three CI rounds.

v4.391, unit V5, R6: the ID check in Rocq (`rocq/theories/MixedGraph.v`,
`IdAlgorithm.v`, `IdExamples.v`; 679 lines): SP08 Fig. 4, lines 1–7, as a computable
check on vertices `nat` and sets `seq nat`, with the latent projection, ancestors and
c-components proved to reflect their definitions, and termination proved (the fuel
`|V|² + |V| + 1` suffices). By `vm_compute` it gives the answers SP08 states for its
Figs. 1, 2, 3 and 6 and for R5's back-door graph, and the run of the worked example on
Fig. 3 (a) through line 7. Reading 57: SP08's walk-through groups W2 and Y2 into one
c-component, which the drawn figure does not support (no arc W2 ↔ Y2, checked from the
PDF's vector paths); same final answer. A reading, not a claimed erratum. Work stops here
for the owner's review.
* **Owner's review:** good; reading 57 stays a reading.

v4.392, phase V: the negative control in the nanoda and Lean4Lean workflows, as in
Gruszka's. Each now also checks the copy of the export made by
`verification/tamper_export.py`, with the proof of `Hedge.idCheck_iff` replaced by an
earlier theorem's, and must reject it. Lean4Lean names the declaration: it must answer
`at Hedge.idCheck_iff: ...`. nanoda does not: a failed definitional equality is the panic
`assertion failed: self.def_eq(u, v)`, which is required, with a non-zero exit code; since
the copy differs from the export nanoda accepted in the same job in that one proof only, the
rejection is of that theorem. Trial run on branch `kc-wip`: Lean4Lean rejected with
"(kernel) declaration type mismatch" (exit code 1), nanoda with that panic (exit code 101).

v4.393, unit V5, R7: the corpus of d-separation and ID cases, exported from Lean
(`verification/RocqCorpus.lean`, 2 497 d-separation and 2 902 ID cases from a fixed seed,
with two negative controls) and checked by `vm_compute` in Rocq
(`rocq/theories/CorpusCheck.v` and the fast checks `DSepFast.v`, `IdFast.v`, proved equal to
R2's and R6's), in the new workflow `.github/workflows/rocq-corpus.yml` on every tag, with
the glue `rocq/corpus_check.sh` and `rocq/corpus/report.py`. First run: every case agrees,
and both controls disagree. Details in `docs/design-rocq.md`, section 8.

v4.394, unit V5, R8: the formula cases of the corpus. The exporter adds 100 formula cases,
each Lean's formula `Formula.idFormulaS` for an identifiable query with three random
positive models in SP08's form; the control is the front-door formula with a factor
dropped. Rocq evaluates each formula and `P_x(y)` exactly in `Q` (`rocq/theories/Formula*.v`,
`VTree.v`), by code proved equal, over every number field, to the probability under do of
R3's model (`px_def_Pdo`, `model_eval_spec`). First full run: all 5 499 cases (2 497
d-separation, 2 902 ID, 100 formula) agree except the three negative controls, which
disagree; no zero denominator. Details in `docs/design-rocq.md`, section 8.

v4.395, unit V5, R9: the documents. `rocq/DEFINITIONS.md` is final for R2–R8 (an index of
the concepts, every final name, and the status of the readings: none is provisional), and
`docs/results.md` has a section on the core restated in Rocq. `docs/review-rocq.md` is
the material for the owner's review of the Rocq definitions by other model families
(unit V4), which V5 needs before it is done.

v4.396, phase V, the first response to the V4 review (Gemini, Copilot and GPT; the review
is recorded in a later unit). The most serious finding, from Gemini: `Identifiable`, in
Lean and in Rocq, compares two models on one latent DAG, while SP08 Def. 2 compares all
models that induce the same causal diagram, which different latent DAGs can do.
`ADMG/Diagram` proves that the two readings agree for the ID check:
* **the check** (`ADMG.idCheck_eq_of_proj`): on two latent DAGs with the same latents whose
  projections have the same edges and arcs, it gives the same answer. Both are the fixing
  check of the projection, and that check does not read the rank (`ADMG.idCheckF_congr`);
* **the effect** (`ADMG.effect_eq_of_proj`): when each latent has edges in at most one of
  the two graphs and the check says yes, any model on `G₁` and any model on `G₂` with the
  same positive observed law give the same `P(Y = y | do(X = x))`. The proof merges the
  two graphs into one with the edges of both (`ADMG.mergeDAG`, with a rank that places
  each latent of `G₂` above the observed vertices that reach it). Paths through latents
  stay in one graph (`ADMG.latReach_merge`), so the merged graph has the same projection.
  The models become models on it whose kernels ignore the new parents, with the same laws
  (`ADMG.liftModel`, `fullJoint_liftModel`, `doModel_liftModel`), and
  `IdAlgo.idCheck_sound` on the merged graph compares them;
* **the sanity instance** (`Examples/Diagram`): two different latent DAGs with the
  front-door diagram, the hypotheses by `decide`, and `fd_effect_eq`.

`docs/definitions.md`, section 8, now says that `Identifiable` is per latent DAG and cites
the theorems. The step from two latent DAGs with different latent sets to one vertex type
(the disjoint union of the latents) is described there, not proved. The Rocq
`Identifiable` is per graph too; the theorem is in Lean only. Work stops here for the
owner's review.

v4.397, phase V, the second response to the V4 review: disjointness in the Rocq
definitions. d-separation of sets, d-connection, and the back-door and front-door
criteria require their three sets to be pairwise disjoint, as the sources use them
(RERS p. 344, SP06 Def. 2; for the two criteria the owner's decision, since no page states
it). Overlapping sets are neither d-separated nor d-connected. The corpus run on the same
tree agrees on all 5 499 cases. Details in `docs/design-rocq.md`, section 8.

v4.398, the third response: latents without parents are checked, not assumed. In Rocq,
`id_case_check` returns `None` when an edge ends in a latent vertex (`option bool`, so a
rejection is not "not identifiable"), and the corpus checker uses the same test. The
`idcheck` tool rejects such a graph, and every certificate proves `latents_roots` by
`decide` first. The corpus run on the same tree agrees on all 5 499 cases.

v4.399, the fourth response: reading 22 (the front-door criterion) justified against
Pearl09 p. 116, the derivation of eq. (26), conjunct by conjunct, since Pearl09 has no
named front-door definition. SP08's three conditions are compared with the definition;
`rocq/theories/FrontDoorReadings.v` shows by `vm_compute` where the literal wording gives
another answer (SP08's own Fig. 2 (e), and a graph with two treatments). No definition
changed.

v4.400, the fifth response: line 5's test `size (C G V) <= 1` against SP08's
C(G) = {G}. `rocq/theories/IdLine5.v` proves that a single c-component has all of V and
that on a nonempty V the test is `== 1`; reading 56 argues the invariant that keeps V
nonempty at every line 5, and why `<= 1` rather than `== 1` (the measure decreases on
every input).

v4.401, the sixth response: readings 1, 22, 23, 26, 33, 34 and 57 of
`rocq/DEFINITIONS.md` give their alternatives and an example where the choice matters,
some proved by `vm_compute` in `rocq/theories/IdReadings.v`. No reading taken changed.

v4.402, the seventh: the V4 review is recorded in `docs/roadmap.md` (unit V4) and in an
appendix to `docs/review-rocq.md`: the reviewers (Gemini; Copilot and GPT, one model
family), what each found, and the response and tag for each finding. Item 9 was cut off
when the file was split, so no reviewer saw it.

v4.403, unit (1b), asked by the owner after reviewing the first response: the
disjoint-union step is proved. `ADMG/DiagramUnion` states the theorem for two latent DAGs
with separate latent types, `G₁` on `O ⊕ L₁` and `G₂` on `O ⊕ L₂`, over the same observed
variables `O`, with no condition on the latents (`ADMG.effect_eq_of_proj_sum`): if the
projections have the same edges and arcs on `O` and the check says yes on `G₁`, any model
on `G₁` and any model on `G₂` with the same positive law of `O` give the same
`P(Y = y | do(X = x))`. The proof carries both graphs and models to `O ⊕ (L₁ ⊕ L₂)` along
injective maps (`ADMG.liftDAG`, `ADMG.liftModelF`, with the same projections and laws:
`ADMG.latReach_liftDAG`, `ADMG.marginal_do_liftModelF`), shows the ID check unchanged by
renaming the vertices of the projection (`ADMG.idCheckF_map`), and applies
`effect_eq_of_proj` there. `Examples/Diagram` has an instance with one latent on one side
and two on the other (`fdu_effect_eq`). A latent DAG on another vertex type is in this form
after renaming its vertices; that renaming is not a Lean theorem. Work stops here for the
owner's review.

v4.404 closes phase V (verification), after the owner's review of the V4 responses
(v4.396–v4.403). Every proof has three independent kernel checks and Lean4Lean; the
computable procedures are cross-checked against Python on every tag; the definitions have
a sheet, an independent Rocq restatement that agrees with Lean on 5 499 cases, and a review
by two model families. Deferred, as phase V6 in `docs/roadmap.md`: the general back-door
and front-door formulas and the soundness of ID, proved in Rocq. Phase 4b starts next, as
approved in `docs/design-phase4b.md`, with the oracle D12. The goal from here is new,
verified mathematics.

v4.405, phase 4b, unit B1: check D12, the oracle (`verification/phase4b_oracle.py`; the
design note's Progress has the numbers). The procedure `decide` (the amended IDC\* with
line 4 as T1) runs on D9's 1 209 queries and on 37 608 queries on three observed vertices.
Every NO has an explicit pair of models, checked in exact arithmetic (the same P\*,
positive observed laws, δ possible in both, different conditionals), the 8 219 residual
queries included. So conjecture R holds on the corpus and no query is open. Every YES
value agrees with the direct conditional in random models, and the order of the steps
never matters. The merged-graph test T2 is unsound: it says YES on 4 queries that have a
witness, and on 3 of them D9's implementation of it returns wrong values. The first run left 27 residual queries open; two generators closed them: value
sets two larger than the labels (W1+), and latent swaps (W4). No Lean yet. Work stops
here for the owner's review.

v4.406, check D13, the binary question (`verification/phase4b_binary.py`; asked by the
owner after the review of D12). Of the 57 queries whose witness needed a third value, 34
are identifiable when every value set has two values (a case split over a vertex whose
two values both occur as labels, each step sound for every set of values, every value
checked), 15 have a binary witness, and 8 are open for two values. This is recorded as a
suspected finding on the binary question: identifiability for every set of values and
with binary values differ, already for single queries. The smallest: `V0 → V1`,
`P(V1 = 0, V1_{v0=0} = 1, V1_{v0=1} = 1)` is 0 with binary `V0`, and not identifiable for
some sets of values by `ctfCheck_complete` (trivial by the rule of v4.411, and withdrawn
there with the claim about single queries). W4's construction (latent swaps) was not found
in the literature. Nothing contradicts conjecture R, which is about every set of values.

v4.407, phase 4b, unit B2: lemmas N and E in Lean (`Ctf/NoiseTransfer`). The noisy model
(every observed vertex, with probability `ε`, uses a uniformly random response function)
keeps agreement on P\* (`agree_noisy`, through the product form of the cells and an
expansion over the noisy vertices), has a positive observed law, gives every observed
event that holds on some unit a positive probability (root latents), and converges to the
model as `ε → 0` (along `1/(n + 1)`). A witness of non-identifiability with value sets `β`
gives one with any value sets into which `β` embeds (`not_idcCond_enlarge`). These are
the tools for L2 and the transfer lemma T in B3.

v4.408, phase 4b, unit B3: lemmas T, L1 and L2 in Lean (`Ctf/CondExact`). A query that is
not `zeroQ` holds on a named unit (M8's, without the chain). A witness for a smaller query
is moved to value sets `β ⊕ Fresh` where a part of the larger query holds on some unit,
and noise makes that part possible in both models. With this, a step that keeps the
conditional (line 4's, or S2, `dropImplied`) keeps identifiability for every set of values
in both directions (`idcCond_iff_of_step`); if the check passes on δ, the query is
identifiable exactly when it passes on `γ ∧ δ` (L1); if it passes on `γ ∧ δ` and fails on
δ, the query is not identifiable (L2).

v4.409, phase 4b, unit B4: the amended IDC\* in Lean (`Ctf/IdcAmended`). `idcStarA` is
`idcStar` with S2 in line 4's loop and with line 3's answers (δ impossible, the joint
impossible, γ empty). It is sound (`idcStarA_sound`) and exact outside the residual
(`idcStarA_exact`): a NO is a proof of non-identifiability for some sets of values unless
the check fails on both parts of the pair that line 5 receives (`line5Pair`, `Residual`).
Both have forms on every latent DAG. `Examples/IdcStar153` proves that D11's residual
query (15, 3) is not identifiable with every value set `Fin 3`, from two models driven by
one coin. The sanity table is `verification/SanityPhase4b.lean`. Work stops here for the
owner's review.

v4.410, check C1 (asked by the owner after B4's review; `verification/phase4b_cross.py`).
Lean's `idcStarA` is too slow under `#eval` for D12's whole corpus (about 15 s per query,
in the twin graph's d-separation). A Python port of it, with switches for its four
differences from the oracle, gives the oracle's answer and class on all 38 817 queries;
Lean agrees with the port on 63 of a stratified sample of 64 (one timeout). The check
runs in `cross-check.yml` with a Lean sample of 8.

v4.411, check C2 (`verification/phase4b_binary_sort.py`): D13's 34 binary-YES queries,
sorted by the owner's rule. 3 are trivial (0 in every binary model, by exhaustion of the
values); 31 are non-trivial (δ forces a vertex to one value with binary values, and the
conditional is then a positive value identified from P\*). The suspected finding on the
binary question now rests on the 31 only. The single-query example recorded at v4.406
(`V0 → V1`, `P(V1 = 0, V1_{v0=0} = 1, V1_{v0=1} = 1)`) is trivial, and the claim that the
two notions differ already for single queries is withdrawn.

v4.412, W4-A: lemma W4 on paper (`docs/design-phase4b.md`, section "W4-A"). The hypotheses
are an edge `w → v`, a uniform latent bit shared by `w` and `v`, an argument `x` of `v`, and
`w` with at least two values other than `x_w`. The two W4 models (`v`'s two laws at `x`
swapped) agree on P\*: for each term of P\*, flipping the bit, or leaving it, maps one
model's integrand to the other's and keeps the law of the latents. The last hypothesis is
shown necessary for the swap to change any counterfactual. No Lean; work stops here for
the owner's adversarial review.

v4.413, unit W4-B (after W4-A passed review by GPT and Gemini). `Ctf/W4.lean` builds the two
W4 models as `NoiseSCM`s. They are a base model with `w`'s and `v`'s equations replaced
(`W4.Data.model`), under the hypotheses `W4.Hyp`. The file proves that they agree on P\*
(`w4_pstar_eq`, with noise `w4_pstar_eq_noisy`), by an involution of the latent's value on
the cells of the observed law. `Examples/W4Smallest.lean` proves D12's smallest W4 query,
`P(V2 = 0 | V0 = 0, V1_{v0=1} = 0)` on `V0 → V1`, `V0 ↔ V1`, `V0 ↔ V2`, not identifiable
with value sets `Fin 4` (`not_idc_w4`): conditionals 1 and 0, computed exactly.
`verification/phase4b_w4_lean.py` checks that the Lean construction equals D12's
`w4_models` on all 18 W4 cases. Work stops here for the owner's review.

v4.414, check C3: `.github/workflows/lean-cross-full.yml` runs Lean's `idcStarA` on all 38 817
queries of D12 against the C1 port, in shards on GitHub Actions
(`verification/phase4b_cross_full.py`). It is started by hand only (`workflow_dispatch`);
by default the corpus is three runs (`part` 0, 1, 2) of 20 shards each. A final job merges
the shards and reports agree, disagree, timeout, skipped and error by class. It was tested
here on tiny shards only.

v4.415, unit B5: conjecture R on paper (`docs/design-phase4b.md`, section "B5"), not proved.
Lemma J proves a residual query not identifiable when a chain model of the joint, the one
of `ctfCheck_complete`'s proof with `c = false`, keeps δ′ possible. It is built from Lean
theorems, with a short glue and reduction 1's induction left to write. That covers 7 138
of D12's 8 219 residual queries (case J). For case D (942 D-chain, 139 D-open) the proof
lacks a separation lemma, although every such query of the corpus has an exact witness
(`verification/phase4b_r_cases.py`). Work stops here for the owner's review.

v4.416, unit B6: lemma J in Lean, `Ctf/LemmaJ.lean`. Reduction 1 is proved
(`line5PairN_spec`, the induction of `idcStarAN_exact`), and so is lemma J (`lemmaJ`). An
unread chain element keeps δ′ possible (`prob_delta_ne_zero`), and a computable case test
`caseJ` gives such a chain (`exists_chain_unread`). The final theorem,
`not_idcCond_of_caseJ` (and `_exo`), proves the original query not identifiable when
`idcStarA` says NO and `caseJ` holds for its line-5 pair. On D12, `caseJ` holds for all
7 138 case-J residual queries and for 20 of case D (`verification/phase4b_lemmaJ_cross.py`).

v4.417, unit B7 (paper only): case D-chain (`docs/design-phase4b.md`, section "B7"). With
lemma N's noise `ε`, the chain models of a case-D query separate exactly when the
polynomial `Δ = N_A R_B − N_B R_A` is not identically zero. When `ord R_B ≠ ord N_B + ord R_A`
that is certain, with a combinatorial certificate. On D12, 907 of the 942 D-chain queries are
certified so, 35 numerically, and the 139 D-open queries have `Δ ≡ 0`
(`verification/phase4b_dchain.py`). No structural proof covers case D. Work stops here for
the owner's review.

v4.418, unit X1: the exclusion restriction and the graph (`docs/design-exclusion.md`,
`Ctf/Exclusion`, `Examples/Exclusion`). For `Z ∉ A`, `Y_{z,a} = Y_{z',a}` holds in every unit
of every model on `G` exactly when every directed path from `Z` to `Y` passes through `A`.
Soundness is `eval_local_cut`; completeness is an OR model with lemma N's noise, for any value
sets with two values at each vertex. `exclusion_tfae` adds the probability-one version and
`P(y | do(z, a)) = P(y | do(a))`, in all models and in all positive ones. The path condition
is rule 3's side condition (`dsep_rule3_iff`). Galles and Pearl (1997, Theorem 11) have the
theorem on paper. `verification/exclusion_checks.py` found no disagreement on every graph with
at most 4 observed vertices, and runs in `cross-check.yml`. Work stops here for the owner's
review.

v4.419, unit C4: C3's full run is done, and its timeouts can be run again. Lean's `idcStarA`
agrees with the C1 port on 38 695 of D12's 38 817 queries, with no disagreement, error or
skip; 122 queries timed out at 600 s (runs #2, #3 and #4 of `lean-cross-full.yml`).
The workflow's new input `rerun` takes the ids of earlier runs and runs only their timeouts,
with a longer timeout (3 600 s by default). The owner starts it; the table and the ids are in
`docs/design-phase4b.md`, Progress v4.419.

v4.420, C4's result: the rerun at 3 600 s settled 119 of the 122 timeouts, all agreeing. In
total Lean's `idcStarA` agrees with the port on 38 814 of 38 817 queries, with no
disagreement and no error. `d9-48-3`, `d9-263-0` and `d9-163-0` are undecided, and are being
run again at 9 000 s (run #7).

v4.421, unit B8 (paper and computation): case D-open (`docs/design-phase4b.md`, section "B8").
Independent noise, whatever its rates and laws, separates none of the 139 D-open queries:
the noisy chain models live on the graph `H` with only the chain's latents, where `idcStarA`
says YES (lemma B8.1). Noise correlated through the other latents of `G` separates all 139.
Lemma B8.4 (the joint rescue) gives a combinatorial certificate for all of them, and for 926 of
the 942 D-chain queries. Nothing contradicts R. What is missing is conjecture R′: no theorem
says that a residual query always has such a rescue. Script:
`verification/phase4b_dopen.py`. Work stops here for the owner's review.

v4.422, unit B11: **a suspected counterexample to conjecture R, under verification**
(`docs/design-phase4b.md`, section "B11"). On the chain `V0 → V1 → V2 → V3`, without latents and
with `V0 ↔ V3`, the query `P(V3_{v1=0} = 1 | V1_{v0=0} = 0, V2_{v0=0} = 0, V2_{v0=1} = 1)`:
* `idcStarA` says NO, and the query is residual [proved in Lean, `Examples/RCounter.lean`];
* it is identifiable, for every set of values, since δ forces `V2_{v1=0} = 0` and so
  `P(γ | δ) = P(V3_{v2=0} = 1)` [proved in Lean, the same file];
* the published IDC\* can say YES on it, since its line 4 reads the graph after make-cg's merges;
  our test T1 does not merge [checked, `verification/phase4b_rcounter.py`];
* that d-separation is incomplete without the merges is well known; no source was found for IDC\*
  failing this way.

The theorems are unaffected (`idcStarA` sound, exact outside the residual; lemma J). If the owner
confirms it, R and R′ are false as stated. B10 (the search that met it) stopped:
`verification/phase4b_four.py` is committed as it was, with no workflow. B9 is not started. No
repair is designed. Work stops here for the owner.

v4.423, check C3 is complete: the rerun at 9 000 s (run #7) settled the last three queries.
Lean's `idcStarA` agrees with the C1 port on all 38 817 queries of D12, with 0 disagreement,
0 timeout and 0 error, in about 1 550 000 Lean seconds over runs #2 to #7.

v4.424, unit B10: the search on four vertices, ready to run (`docs/design-phase4b.md`, section
"B10"). `.github/workflows/four-vertices.yml`, by hand only, runs `verification/phase4b_four.py`
in at most 20 shards of under 6 hours: every query of two or three events on the 16 056 units
(the whole corpus), then four-event queries with gamma one event (a uniform sample of units,
as many as fit), then random samples. Every case-D query is tested against B11's mechanism (δ
forces values that, by make-cg's merges, rewrite gamma, and `decide` says YES); R suspects that
it does not explain, and clashes, are listed apart and fail the run. Tested here on a tiny
shard, and on D12's 8 219 residual queries (no clash). The owner starts it. No repair is
designed. Work stops here for the owner.

v4.425, B10's test extended. The owner's test run (2 shards of 2 units) had no error and no
clash; B11 explained 5 R suspects and 2 not. Both are identifiable when gamma's own events help
force the value (`docs/design-phase4b.md`, section "B10"). The second test `b11_gamma` rewrites
one event of gamma with the merges given δ and the rest of gamma, which it keeps; its rows are
"R, B11 with gamma". Neither test says YES on D12's 8 219 residual queries.

v4.426, B10's full run (reported by the owner; `docs/design-phase4b.md`, section "B10"). Part A
is complete: 16 056 units, 12 031 508 queries of two or three events, 398 438 in case D, and no R
suspect at all. Part A4 reached 7 897 of the 16 056 units (a uniform sample): 40 060 485 queries,
5 404 R suspects, all explained by B11's first test (merges given δ), none by B11 with gamma, none
unexplained. No clash, no error. Part B was not reached.

v4.427, unit B13: the general lemma behind B11, in Lean (`Ctf/Merge`, `Examples/MergeRewrite`;
`docs/design-phase4b.md`, section "B13"). (a) `Merged G E v s t` derives make-cg's merges
(SP08 Lemma 24) given evidence `E`: the same label set, a label observed by `E` and set, every
parent merged, symmetry and transitivity; `Rewrite G E γ γ'` moves each event of γ to a merged
subscript. The evidence is δ and events of γ that γ' keeps. (b) Merged copies are equal on
every unit where `E` holds (`Merged.eval_eq`, consistency and the recursion of `eval`), so
`γ ∧ δ` and `γ' ∧ δ` are one event (`Rewrite.holds_append_iff`). (c) An event reads the
response functions of the ancestors of its vertex in `G_{S̄}` outside `S` (`SQuery.reads`); if
γ' and δ read disjoint sets, `P(γ ∧ δ) = P(γ') P(δ)` (`prob_append_of_disjoint`), so
`P(γ | δ) = P(γ')`. (d) If `P(γ' | δ)` is identifiable (for instance `idcStarA` says YES), so
is `P(γ | δ)` (`idcAll_of_rewrite`, `idcAll_of_rewrite_idcStarA`); with (c), if the check says
YES on γ' (`idcAll_of_rewrite_check`). Corollaries: B11's query on any graph of its shape, and
B10's two suspects, identifiable for every set of values. No repair of IDC\* is designed.

v4.428, B10: inputs for a second run (`docs/design-phase4b.md`, section "B10"). In
`four-vertices.yml`, `part_a` = no skips part A; `a4_order` = reverse takes each shard's part A4
order from its end, so it reaches the units the first run did not; `b_share` keeps a percent of
the budget for part B; `previous`, the first run's id, makes the last job check that part A4 of
the two runs is disjoint in every shard. The defaults keep the first run's behaviour.

v4.429, B10's second run (reported by the owner; `docs/design-phase4b.md`, section "B10", "The
second run"). Part A skipped, part A4 in reverse order (4 458 units, 21.8 M queries), half the
budget for part B (16.6 M queries, 398 296 of five events). R suspects explained by B11: 3 787,
by B11 with gamma: 115; no clash, no error. **Two R suspects are not explained**, one query up to
swapping `V0`'s labels, `P(V0 = 0 | V1_{v0=0} = 0, V2_{v0=0} = 0, V3_{v0=1,v1=0} = 0)` on
`V0 → V1 → V2`, `V0, V1, V2 → V3`, `V0 ↔ V2`, `V1 ↔ V3`; unit B15 decides it. Shard 7's runner
was lost (354 minutes, no shard file), so the disjointness check has no line for it and its
second-run results are missing. Shards 15 and 19 share exactly `a + b − units` units with the
first run: no task was given up in either run, so the check's bound is exact; those units were
searched twice, with the same result.

v4.430, unit B15: **the suspect of B10's second run is identifiable, by a second mechanism**
(`Ctf/MergeDelta`, `Examples/DeltaSplit`, `verification/phase4b_b15.py`;
`docs/design-phase4b.md`, section "B15"). For `(a, b) = (0, 1)` and `(1, 0)`,
`P(V0 = a | V1_{v0=a} = 0, V2_{v0=a} = 0, V3_{v0=b,v1=0} = 0) = P(V0 = a | V2_{v1=0} = 0)`,
identified by back-door adjustment on `V0`. make-cg's merges given δ rewrite **δ**, not γ
(`V3_{v0=b,v1=0}` becomes `V3_{v0=b,v1=0,v2=0}`, `V2_{v0=a}` becomes `V2_{v1=0}`); the rewritten
δ splits into `δa = {V2_{v1=0} = 0}` and a part `δb` that reads no response function that γ or
`δa` reads, so `P(δb)` cancels. In Lean: (e) a rewrite of δ whose evidence it keeps is the same
event (`Rewrite.holds_iff_of_kept`), (f) `P(γ | δ) = P(γ | δa)` when `γ ∧ δa` and `δb` read
disjoint response functions (`cond_eq_of_split`), (g) identifiability through line 5
(`idcAll_of_split_check`); both label versions identifiable for every set of values
(`identifiable_01`, `identifiable_10`). B11's tests rewrite only γ, which here (`V0 = a`) has
nothing to rewrite. `decide` says YES once V3's event of δ is rewritten. Our port of the
published IDC\* FAILS on it under all eight readings of B11.3 (on B11's query some said YES);
only with fixed nodes read as constants, G4's repair and the fixed parent kept does one order
succeed. If the port reads Fig. 12 right, the published IDC\* is incomplete on this query.
Step (b) was not taken; no new test, no repair. Work stops here for the owner.

v4.431, unit B14: **the repair, `idcStarM`** (`Ctf/IdcMerged`, `verification/phase4b_b14.py`;
`docs/design-phase4b.md`, section "B14"). `idcStarM` is `idcStarA` with one step, M, before line
4 in every round: the events of δ are rewritten by make-cg's merges given the rest of δ, then
those of γ given the rewritten δ and the rest of γ (each event moved to the most-fixed merged
copy, every observed strict ancestor that the merges force set to its label), and δ keeps only
the events linked to γ by shared response functions; the rest cancels, as in B15. Line 4 is T1
as before. The merges (`mergedN`) are a congruence closure by recursion on the parents; a true
answer is a derivation of B13's `Merged` (`mergedN_sound`). M is a `RatioStep`
(`ratioStep_mergeStep`), so `idcStarM` is sound (`idcStarM_sound`, `idcStarM_sound_exo`; 491
lines, no new axiom). Tests [checked]: on D12's 38 817 queries `idcStarM` gives `idcStarA`'s
class every time (no YES lost, no new YES, no clash); B11's query, B10's two test-run suspects
and B15's suspect get YES, with the right value in random models; Lean's `#eval` agrees with the
port. B10's full suspect lists are in the runs' artifacts, which need a sign-in: the new
workflow `b14-recheck.yml` rechecks them. `phase4b_four.py` and `four-vertices.yml` can search
with `idcStarM` (`decider` = m) and cap each worker's memory (`mem_mb`, default 2 500 MiB).

v4.432, B10: **run #5 asked for `idcStarM` but searched with `idcStarA`** (`docs/design-phase4b.md`,
section "B10", "Run #5"). `ubuntu-latest` is now Ubuntu 26.04 with Python 3.14, whose pool workers
start by forkserver and do not inherit the global `DECIDER` that `shard()` sets in the parent; only
the report said `m`, while the memory cap (an argument of the pool's initializer) did reach the
workers. Run #5 is a correct run with `idcStarA` that repeats runs #3 and #4 (part A, part A4 forward,
part B by its seeds) except shard 7's part B; its "0 unexplained" is about `idcStarA`; nothing has
yet been searched with `idcStarM`. Fix in `verification/phase4b_four.py`: the pool's initializer sets
the decider in every worker, every task counts the decider it ran with, and the merge fails on a
task with another decider or a shard file without the count; tested under forkserver, spawn and fork.
The inputs for a run with `idcStarM` are in the same section.

v4.433, B10: **run #5's 8 queries out of memory are not identifiable** (`docs/design-phase4b.md`,
section "B10", "Run #5's 8 queries out of memory"; `verification/phase4b_run5_memory.py`). All eight
have five events (part B). `idcStarM` says NO on each (residual, case D), as `idcStarA` does, with M
changing nothing; both B11 tests say no; D12's witness search finds a verified W1 witness for each
in seconds and under 45 MiB. The memory went to the search's noise step (generic noise on the chain
models): alone at 2 500 MiB it runs out on seven of them, and separates the eighth just under the
cap. Query 1 also has a witness by hand (the joint response of `V2` to two values of `V1`),
checked exactly. None is a suspect for R.

v4.434, B10's run #6, **`idcStarM` exact outside its residual**, conjecture R_M, check C5
(`docs/design-phase4b.md`, section "B10", "Run #6", and B14.8, B14.9). Run #6 (reported by the
owner), the first search with `idcStarM` (all 45 962 tasks with decider m): part A complete
(12 031 508 queries, 398 438 in case D), part A4 forward on 5 370 units (27 155 380 queries),
part B 9 814 400 queries; **0 R suspects of any kind**, 0 clash, 0 error. Of its 6 queries out of
memory five were decided in v4.433; the new one (query 9 of `phase4b_run5_memory.py`) is not
identifiable (a verified W1 witness), so not a suspect. In Lean (`Ctf/IdcMerged`, 90 lines):
`line5PairM`, `idcStarM_exact`, `idcStarM_exact_exo`, as `idcStarA_exact`, with one more
hypothesis: the joint of the line-5 pair is not `zeroQ`. Line 3 runs before M, not after it, so an
L2 pair whose joint M made `zeroQ` would be a NO on an identifiable query; it does not occur on
D12 [checked], and the search does not look for it. Conjecture R_M (`idcStarM` is complete) is
stated, with what the searches support and what they do not. Check C5: `lean-cross-m.yml`, by
hand only and not run, compares Lean's `idcStarM` with its port on D12's whole corpus
(`phase4b_cross_full.py --decider m`); tested here on tiny shards.

v4.435, check C6: **C5's reruns chain themselves** (`docs/design-phase4b.md`, B14.10). C5's
first runs (owner, 15 December) did not settle everything; part 2 alone has 5 627 agree,
0 disagree, 1 068 timeouts and 6 242 skipped. Their ids: #2 49594782039 (part 0),
#3 49595033405 (part 1), #4 49595107877 (part 2); #1 49592011556 was the short test.
`lean-cross-m.yml` now has a job `chain`: a run that ends with queries timed out or skipped
starts the next rerun itself, with every earlier run id, at the next timeout of 3 600, 7 200,
9 000 s. It stops when nothing is left, when a round settles nothing, after `rounds` reruns
(default 8), or on any disagreement, error or failed job. Only one chain runs at a time, and
no round is started from a "Re-run jobs" attempt. The decision is
`phase4b_cross_full.py next`. Tested here and on GitHub with two tiny chains. The owner starts
the chain for C5 with one rerun of the three ids.

v4.436, check C7: **cfid, an independent implementation of IDC\*, says NO on B10's two test-run
suspects**, which Lean proves identifiable (`docs/design-phase4b.md`, section C7). cfid 0.2.0
(Tikka; CRAN), run here in Docker: YES on B11's query and on B15's (both label versions), its
formulas equal to `P(γ | δ)` exactly in random models; NO on suspects 1 and 2, robust to names,
orders and `data`. The owner's reading: evidence that IDC\* as cfid implements it is incomplete,
recorded as a finding under verification. The cause, traced in cfid's own code with R's
`trace()` (`verification/phase4b_cfid_trace.R`): its line 4 reads a graph merged given δ only (so
it has B11's merges but not those that need γ's values), and nothing cancels a part of δ; there
the merge needs γ's own event. Our port of the printed Fig. 12 (sixteen readings, line 4 on
make-cg of γ ∧ δ) says YES on suspect 1 under the 8 readings that keep the fixed parent, and on
suspect 2 under 4. **B15.4's conclusion is withdrawn**: cfid says YES on B15's query, and so does
one run of our port with fixed nodes as constants; what stands is that every run fails under
B11.3's eight readings, and no query of ours fails under every reading (C7.4). In Lean
(`Examples/IdcStarANo`, 419 lines): `idcStarA` says NO on both suspects and on B15's query in both
versions, and each is residual (`idcStarA_s1`, `idcStarA_s2`, `idcStarA_01`, `idcStarA_10`). The
workflow `cfid.yml` (by hand only) runs cfid on the six queries and on a sample of 20 of the 13 698
R rows of B10's runs #3, #4 and #5, and fails on a new disagreement, a wrong value or an error.
`lean-cross-m.yml` is unchanged. The owner starts `cfid.yml`.

v4.437, check C8: **cfid on the two classes of R suspects** (`docs/design-phase4b.md`, section C8).
C7's run (owner, 49901080814) was red as designed: 18 agree, 3 disagree, all three "B11 with
gamma" queries; all 18 "R, B11" rows of its sample agree, with exact values. The new
disagreement, sample-2 (chain; γ `V1_{v0=1} = 0`, `V3_{v0=1} = 1`; δ `V2_{v1=0} = 0`,
`V2_{v1=1} = 1`), is identifiable by hand, `P(V1 = 0 | V0 = 1) P(V3 = 1 | V2 = 0)`, the value of
the port's `idcStarM` [checked]; it is now a known case. The workflow `cfid-classes.yml` (by hand
only) runs cfid on every distinct "B11 with gamma" query of runs #3, #4 and #5, each also after
M's rewrite, and on 100 more "R, B11" queries; it checks the expected pattern (cfid NO on the
gamma class, YES on the B11 class), lists every exception, and checks cfid's formulas and, where
cfid says NO, our product formula exactly against `P(γ | δ)`. Tested here on made-up shards;
the owner starts it. Where cfid misses the merge (C8.4): line 4's graph is made from γ's
variables without their values (`R/algorithms.R`, lines 266 to 279, by design), so its test
fails; the merge is made only at line 5, which needs δ identified. Given M's rewrite of γ, cfid
says YES on sample-2 with our value. `lean-cross-m.yml` is unchanged.

v4.438, **check C8's result** (`docs/design-phase4b.md`, section C8.5): the owner's run
50088606463 of `cfid-classes.yml` (on `v4.437`) is green. B11 class: 100 queries, cfid YES on 100.
Gamma class: 114 distinct queries, cfid NO on 114, our value right on 114, and cfid YES on 114
after M's rewrite. So cfid 0.2.0 is sound but not complete on the gamma class: every formula it
returned is right, and it does not identify these 114 identifiable queries. The place is
`R/algorithms.R`, function `idc_star`, lines 266 to 279: line 4 uses γ's variables without their
values, a choice stated in the code's comment. Documents only; no Lean.

v4.439, unit B9.0: **no residual query of D12's corpus has `|δ′| = 1`**
(`docs/design-b9.md`, section 6; `verification/phase4b_b90.py`, 27 s, recorded output
`phase4b_b90_output.txt`). The script takes every residual query of the corpus, splits it by
case with `phase4b_r_cases.case_of`, and histograms the line-5 pair. Case D: 0 queries with
`|δ′| = 1`, 1 071 with 2, 10 with 3; case J: 0, 7 123, 15. `|γ′| = 1` in 1 080 of the 1 081
case-D queries, the cross-tab `(1,2)`: 1 070, `(1,3)`: 10, `(2,2)`: 1. So **B9.2, the
single-event case, is vacuous and is dropped**: the conjunction is not a later difficulty of
B9 but its whole content, and the minimal real case is `|γ′| = 1`, `|δ′| = 2`, two channels
into one bit under B8.4's single-`R` constraint (unit B9.2′). Side-result proposed as B9.5: a
residual line-5 pair has `|δ′| ≥ 2`, which would make B9.2's vacuity a theorem (8 219 of 8 219
in the corpus). `docs/design-b9.md` also argues that Lemma P absorbs path length and
colliders, so the obstacles B8.5 names are not where B9 fails. B9.1 (go/no-go: is line 4's
d-connecting path a `BPath`, and can `W` be kept disjoint from the query's subscripts?) is not
started, and **B9.4 (R_M.2: line 3 after M, or M preserves non-`zeroQ`) is the recommended
next unit**, being independent of all of B9 and the one part of R_M on which B10's searches
give no evidence. Measurement and documents only; no Lean.

v4.440, unit B9.4: **R_M.2 searched, and the gap is line 5 rather than the order of the
lines** (`docs/design-b9.md`, section 9; `verification/phase4b_b94.py`, about 5 minutes,
graph-class bounds so a run is reproducible, exit 1 on a counterexample; recorded output
`phase4b_b94_output.txt`). Line 3's rule is *joint `zeroQ` → YES* with no condition on δ,
δ's own `zeroQ` being line 1's; line 5 asks for `ctfCheck` of **both** the joint and δ, so a
pair whose joint is `zeroQ` while δ merely fails `ctfCheck` is answered NO although its
conditional is 0 wherever δ is possible. That configuration is common — 81 616 of 740 635
pairs over the first 150 graph classes, 11 % — and every one is caught at line 3, because
line 3's `zeroQ` test is **evidence-aware** rather than syntactic: the smallest example, on
the graph whose only edge is `V0 → V1`, needs γ's own `V0 = 0` to make `V1` and `V1_{v0=0}`
one copy. `idcStarM` never reaches one: 706 237 runs (D12's corpus, and part-A and part-A4
shapes on the chain graph classes of B10's corpus), 3 144 L2 NOs, M rewrote or dropped an
event in 146 128 of them, zero occurrences. **So the repair is a lemma, not a reordering**:
no change to the algorithm, only a statement discharging the extra hypothesis of
`idcStarM_exact`, whose sketch is given in section 9.3. Its one open step is that line 3's
`zeroQ` must be **complete** for evidence-forced contradictions and not merely sound; the
searches do not bear on that, since they show only that M never exposes a new one. If that
completeness fails, the fallback is to repeat line 3's test on `(γ″, δ″)` after M. Scope:
four observed vertices, binary labels, `|δ| ≤ 3`, γ of one event, the Python port throughout.
Measurement and documents only; no Lean.

v4.441, unit B9.5: **`ctfCheck` never fails on a conjunction of at most one event**
(`docs/design-b9.md`, section 10; `verification/phase4b_b95.py`, about 2 minutes, exit 1 on
a failure; recorded output `phase4b_b95_output.txt`). B9.0's observation that no residual
line-5 pair has `|δ′| = 1` is a corollary of a simpler statement about `ctfCheck` alone:
every L2 and every residual pair has `|δ′| ≥ 2`, because both classes ask for
`ctfCheck(δ′)` to fail, and L1 — the class that does not — has `|δ′|` of 0 and 1 in
abundance (609 and 14 384 on D12). Exhaustively over all 1 567 graph classes on four
vertices: 1 567 empty conjunctions and 62 744 single events, **no failure**, against 44 258
failures among the pairs sampled as a control. The reason is that `vars` is a bi-union over
the observed ancestors of each event's vertex, so one event gives many variables but all of
the form `(w, minimize G a.sub w)` for the one subscript `a.sub`; `def6`'s conditions, via
`slotW` and `slotVarW`, ask whether two subscripts agree where both are defined, and two
minimizations of one subscript cannot disagree. One event is one world. What remains is the
Lean lemma, which needs no graph theory and is the smallest open item in the phase.
Measurement and documents only; no Lean.

v4.442, unit B9.1: **the channel of B9 cannot be built in `G`** (`docs/design-b9.md`,
section 11; `verification/phase4b_b91.py`, about 30 seconds; recorded output
`phase4b_b91_output.txt`). `Idc.exists_bpath` needs `Disjoint Y X`, `Disjoint Y W` and
`Disjoint X W`, and `Idc.lemmaP` needs `Disjoint W X`; over the 1 081 case-D residual pairs
of D12's corpus, reading `X` as the vertices the pair intervenes on, `Y` as the vertices of
γ′ and `W` as those of δ′, all three hold for **237**, and `Disjoint Y X` alone fails for
685. The dominant failure is intrinsic rather than accidental: a counterfactual query asks
about a vertex that another of its events intervenes on (γ′ = `V0 = 1` against
δ′ = `V2_{v0=1,v1=0} = 1`, `V2_{v1=1} = 0`), and in `G` those are one vertex. The channel
therefore has to be built in the twin graph `Ctf.twinG G U K : DAG (TNode K)`, where the
two are different nodes; `exists_bpath`, `BPath` and `lemmaP` are generic in the vertex type
and apply there unchanged, and the twin graph is where ID\* and IDC\* already work. This
settles R1 of section 8 negatively for `G` and adds a unit **B9.1′** ahead of B9.2′: produce
the `X`, `Y`, `W` of the twin graph from a case-D residual pair and prove the three
disjointness facts there. Measurement and documents only; no Lean.

v4.443, check C9: **what C3 covers of the queries C5 has left** (`docs/design-phase4b.md`, section
C9; `verification/phase4b_c9.py`, 1 minute, recorded output `phase4b_c9_output.txt`). The chain has
stopped: runs #12 (50028594933) and #14 (50422153529) lost shards, and #14 settled only 364
queries in 6 hours; 25 065 agree, 0 disagree, 13 752 left. `lean-cross-m.yml` now tries the Mathlib
cache download three times. Of the 13 752 (reconstructed from the shards' order; the exact list is in
the artifacts, `--reports DIR`), M changes something on 1 942 (YES 457, L1 1 215, L2 5, residual 265) and
nothing on 11 810. C3 never ran `mergeStep`, so it covers those 11 810 only if Lean's `mergeStep`
changes nothing there either, which is unchecked. Without that premise: the answer NO of the 6 330 L1 and
L2 queries is covered, by C3 with `idcStarA_exact` and `idcStarM_sound`. On D12 line 4 moves no event
after M, so C5 never runs `idcStarM`'s second round. **Why C5 is slow**: M returns subscripts as
closures, and every lookup runs the merges again; with tables four queries ran 16 to 61 times as fast.
A targeted run with tables is proposed (about 1 to 2 hours), not built; restarting the present chain is
not recommended. The owner decides. No Lean.

v4.444, check C10: **`idcStarM` with its subscripts in tables, for the queries C5 has left**
(`docs/design-phase4b.md`, section C10; `Ctf/IdcTable`, `phase4b_cross_full.py --tabled 1`,
`lean-cross-m-tabled.yml`). `idcStarMT_eq`: the tabled function returns what `idcStarM` returns, for
every graph, latent set and query, with no hypothesis and the standard axioms only; `idcRunM_pair`: for a
NO it also gives `line5PairM`. Every shard first lets Lean check the theorem for the very function that
it evaluates (`answerT_eq`), and runs nothing if that fails. The copies in line 4's twin graph are
tabled too, which is where the time went: 66 of the left queries, two of each size, class and kind,
took 3 ms to 9.5 s, all with the port's answer, so all 13 752 are estimated at 2 to 3 processor-hours.
The shard files have C5's format; the merge reads them with the earlier reports. The targeted queries
run first. `lean-cross-m.yml` is unchanged. No workflow was started: the owner starts the short test and
then the run (inputs in C10.4).

v4.445, unit C11: **check C5 is complete** (`docs/design-phase4b.md`, C10.5). The owner's run
50541979145 (#2 of `lean-cross-m-tabled.yml`, 19 December, on v4.444) settled the last 13 742
queries, after the 10 of the short test 50540527553: Lean's `idcStarM` agrees with its port on all
38 817 queries of D12 (YES 13 656, L1 16 779, L2 163, residual 8 219), with 0 disagreement, 0 timeout,
0 skipped and 0 error. 13 752 were evaluated with tables (`idcStarMT_eq`), 2 392 of them targeted.
**Scope**: on D12 line 4 moves no event after M (C9.2, by the port), so C5 never exercises
`idcStarM`'s second round, and is no evidence that Lean and the port agree there; `idcStarM_sound`
covers that branch by proof. The C6 chain is **retired**, replaced by C10: do not start it again.
Recommended in C10.6, for the owner to decide: keep `lean-cross-m.yml` (the only way to run C5 from
the beginning; give `rounds` 0), and remove what is left of the temporary "C6 test starter" (two old
runs on GitHub; its file is in no branch). Documents only; no Lean, no workflow started.

v4.446, unit D1: **an entrance for reviewers, in the field's terms**. `docs/terminology.md` maps the
terms of Shpitser and Pearl (JMLR 2008) to the Lean names and files, each term looked up in the
paper, with its page. `docs/reviewers-guide.md` says in those terms what is proved, checked, searched,
conjectured (R_M) and false (R), with B11 and B15 as step-by-step derivations by rule 3 and
generalized consistency. Not confirmed in the paper, and marked so: "rule 3" of the potential-outcomes
calculus (its source is cited), "zero-probability query", and "generalized consistency", whose source
was not found under that name. If a result's status changes (R_M, the scope of C5 or of B10), change
the guide too. Documents only; no Lean, no workflow, nothing renamed.

v4.447, unit D2, part 1: **the term "consistency", and a freeze proposed**. `docs/terminology.md` and
`docs/reviewers-guide.md` say "consistency" where v4.446 said "generalized consistency", after Malinsky,
Shpitser and Richardson (2019), Proposition 1 (`B(a) = b` implies `V(a, b) = V(a)`), read in the paper.
`docs/design-phase4b.md`, section D2, proposes to freeze the guide's P9, P10 and P12 to P17 as `guide` in
`verification/phases.txt`, with the definitions they depend on, and gives the Lean file and the owner's
commands. **Not frozen yet**: no gate file is changed, and the owner writes the reference. Documents
only; no Lean in the library.

v4.448, unit D2, part 2: **the guide's statements on conditional queries are frozen**, as the owner
approved. `verification/StatementsGuide.lean` and the line `guide` in `phases.txt`; the owner wrote the
reference `statements_guide.txt` (769 lines). Frozen: P9, P10 and P12 to P17, the `_exo` forms of P9, P10,
P12 and P13, 76 definitions and the axioms. 26 of the definitions are core ones that no frozen file
printed before (`DAG`, `CausalModel`, `marginal`, `doModel`, ...), so a change to them now fails the gate
too. The gate is `scripts/check_phases.sh` (`PHASES FAILED`); `check.sh` is unchanged. The name
`phase4b` stays free for the end of that phase. Of the guide's items P1 to P17, P2 and P3's own form
(`Idc.idcCheck_iff`) were still not frozen, nor were the theorems of its sections 2.2 and 5; unit D3 takes
them (v4.449). No Lean in the library.

v4.449, unit D3: **the rest of the guide's theorems are frozen**, as `guide2` in `phases.txt`, as the
owner decided. `verification/StatementsGuide2.lean`; the owner wrote the reference `statements_guide2.txt`
(515 lines). Frozen: P2 (`DoCalc.docalc_triangle`), P3's own form (`Idc.idcCheck_iff`),
`Ctf.idcStarMT_eq`, the 25 theorems of the guide's section 5 (B11, s1, s2, B15), and `shape_chain`,
`facts_chain`, `shape_chain03`, `facts_chain03`, which show that B11's two diagrams satisfy the
hypotheses of `possible`, `holds_joint_iff`, `cond_eq` and `merged_b11`. With them 54 definitions that no
frozen file printed before, among them `IdAlgo.identifyN` (under `idCheck`, so under P1 too), the walks
and `SetSound.DSeparatedSet` (under `Derives`), and the axioms. In the guide, seven theorems got the mark
**[proved]** that they lacked, and every theorem so marked is now frozen; a new one there needs a new
phase. No Lean in the library.

v4.450, unit D4: **the last documents before v5.0**. `verification/Headline.lean` restates 15 main
results in full, each proved by the library theorem (the last, the refutation of conjecture R, by three),
with `#print axioms`. It is a library of its own in `lakefile.lean`, a default target, so the `lake build`
of `scripts/check.sh` builds it; the frozen gate is unchanged. Warnings are errors there, so a `sorry` in
it fails the gate. `docs/results.md` has a new section on ID\* and IDC\* (proved, checked, searched, R_M, the
counterexamples to R), and its Scope no longer says that counterfactuals are not covered.
`EXPLAINER.md` has a section on the IDC\* finding. `docs/release-v5.0.md` holds the release notes; they count
from v4.0, since no GitHub release exists. The tag `v5.0` and the release are the owner's.
Found here: step 1 of `scripts/check.sh` looked for `declaration uses 'sorry'`, but Lean 4.33 prints
the word in backticks, so it did not match (corrected in v5.0, unit D5). No Lean in the library, no
workflow.

v5.0, unit D5: **the gate's blind spot closed**. Step 1 of `scripts/check.sh` now counts the warning
with `sorry` in straight quotes or in backticks. Negative test, in a scratch Lake project outside the
library with Lean 4.33.0: on a theorem proved by `sorry` the old script counted 0, and the new one ends
with `FAIL: 1 sorry warnings`. Step 4 compared the script itself with `v4.85`, so it would have rejected
any correction: it now compares `AuditV480.lean`, `PublicStatements.lean` and `public_statements.txt`
with `v4.85` as before, and the script with the tag in `GATE`, `v5.0`, once that tag exists. If the owner
changes the script again, `GATE` must name the new tag. The owner approved and applied the change.
`docs/release-v5.0.md` is no longer a draft. The tag `v5.0` and the release are the owner's. No Lean in
the library, no workflow.

v5.1, unit E1: **an adversarial audit of the definitions**, `docs/audit-definitions.md`. For
`Hedge.idCheck_iff`, `ADMG.idCheck_iff_general` and `idcStarM_sound` it reads the statements and every
definition they use, quotes Tian and Pearl (AAAI 2002), Shpitser and Pearl (AAAI 2006, UAI 2006) and
SP08 with pages, and lists every difference with its direction for soundness and for completeness.
Main points: the positivity of `Identifiable` is TP02's and SP08's, but stronger than both 2006 papers,
which say they do not assume `P(v) > 0` (a non-positive front-door pair shows the assumption is
needed); SP06a assumes all domains finite, latents included, and no source treats continuous latents
(the soundness proof would extend by a Carathéodory reduction, not done); the completeness witness has
4-valued observed variables; for counterfactuals there is no counterpart of `effect_eq_of_proj`.
The papers were read in their PDF text (AAAI papers fetched from cdn.aaai.org). No Lean, no workflow,
nothing frozen changed.

v5.2, unit F1: **the search on five vertices for conjecture R_M, designed and piloted**
(`docs/design-phase4b.md`, section F1; `verification/phase4b_f1_count.py`, `phase4b_f1_calibrate.py`,
`phase4b_five.py`). Counted exactly: 256 190 graphs on five observed vertices, part A 11.2 billion
queries, part A4 140 billion (the method gives B10's 12 031 508 on four vertices). From run #6 (GitHub's
run number 7; number 6 was the short test) and 16 of its part-B tasks rerun here, a GitHub processor
takes about 0.82 times this server's time, and on five vertices part A alone would take about 25 500
processor-hours, 64 rounds of 400; A4 about 3.7 million. Proposed instead: only the irreducible queries
(an event at every sink; the rest are four-vertex queries), six strata sampled uniformly with stated
seeds, weighted towards the forms (1, 3) and (2, 2) on graphs with a directed path through all five
vertices, where every four-vertex suspect lay, and stratum E, exhaustive on the 56 chain graphs with at
most two bidirected edges; eight rounds, two in reserve. The pilot here (192 sampled graphs and 2 chain
graphs, 18 184 queries) found no suspect, clash, error or query out of memory; a first version of its
reduction check used about 100 further graphs, beyond the 200 asked, and was replaced. The workflow
`five-vertices.yml` is on the branch `f1-five-vertices-workflow`, not merged; no run was started. No Lean.

v5.3, unit B9.6: **case D-open on four vertices, counted (partial)** (`docs/design-b9.md`, section
12; `verification/phase4b_b96.py`, recorded output `phase4b_b96_output.txt`, raw lines
`phase4b_b96_partial.jsonl` and `phase4b_b96_settled.jsonl`). B5.5's definition, on B10's part A:
on 246 of the 1 567 graph classes (1 989 of 16 056 units, not a uniform sample), 1 239 D-open
queries. That is already more than the 768 another conversation reported from a scratch script
not in the repository, whose definition could not be checked. "Arc-free" D-open is not one shape.
No class without a bidirected edge has a D-open query. 679 have every chain without a latent, in
31 shapes. The 56 D-open queries for which D12's `find_witness` finds nothing at budget 4 are all
settled: `idcStarM` NO, residual, case D, and separated by a joint rescue at two vertices (lemma
B8.4). Run #6's part A covered them all, and none is a candidate. The rest of the count runs on
the server as one process into `phase4b_b96_count.jsonl` (with the log `phase4b_b96_count.log`),
not committed until done. No Lean. **[Done: the count finished on 23 December 2026 (with two
workers, not one) and is recorded in v5.7.]**

v5.4, unit F2: **round 1 of the search on five vertices, recorded as it stands**
(`docs/design-phase4b.md`, section F1.6). `five-vertices.yml` reached `main` with `eb17d59`; round 1 is
the owner's run 50850036332 (report artifact fetched with the server's git credentials, merged report
kept as `verification/phase4b_f1_round1_report.txt`). No R suspect, no clash, no error. The merge failed
only because stratum E has 828 of its 840 units (all 12 missing ones in shard 7: 9 never started and 3
were given up, both for lack of time; E cost about 182 processor-hours, twice the estimate) and 9 B14
items ran out of memory at 2 500 MiB (5 whole tasks, 4 queries in the separation search). 77 R′ suspects
(only W1 separates; B14 70, T13 7) are listed in `verification/phase4b_f1_round1_rprime.jsonl`, not
analysed; 6 913 queries were separated only by correlated noise. The 12 units and the 9 items run on
the server as one process, `verification/phase4b_f2.py rerun` in the scope `pdc-f2-rerun` (MemoryMax
3200M, 2 900 MiB a worker), into `phase4b_f2_rerun.jsonl` and `phase4b_f2_rerun.log`, uncommitted until
done; it first finds which 3 units were given up. Check it with `systemctl --user status
pdc-f2-rerun.scope`, the log, and `python3 -I verification/phase4b_f2.py verification report
verification/phase4b_f2_rerun.jsonl`. No Lean. **[Done: the rerun finished on 23 December 2026 and is
recorded in v5.7.]**

v5.5, unit G1: **the R′ suspects of the five-vertex search** (`docs/design-b9.md`, section 13;
`verification/phase4b_g1.py`, recorded output `phase4b_g1_output.txt`). Rounds 1 to 3 of
`five-vertices.yml` (runs 50850036332, 50977784212, 51070972452) gave 330 R′ suspects, collected in
`verification/phase4b_g1_rprime.jsonl`. All 330 W1 separations were replayed with the search's seed and
pass the exact certificate a second time, by an evaluator written for G1; D12's `verify_pair` agrees on
the 123 rows where it is fast. **No R suspect.** Four-vertex run #6 had no R′ suspect at all. In 320
rows δ′ asks both values of one vertex (mostly the sink) in two worlds, and recoupling a single vertex of
W1's model (candidate C1) changes the conditional in all 330, at γ′'s own vertex in 298. The joint
rescues of the search's shapes all fail, by leaving δ′ impossible or by making δ′ force γ′ (80 138
rescues on 23 rows). Whether the noise fails structurally (Δ ≡ 0) is open: the search's test is one
random point with weights up to 99, and a retest with large weights did not fit on the server. C1
covers only 241 of a 300-query four-vertex D-open sample, all of them W1 cases: it is the W1 mechanism
made local, not a general construction. Nothing proved; no Lean.

v5.6, unit G2: **round 4 and the stop of the five-vertex search; Δ on the R′ suspects**
(`docs/design-phase4b.md`, section F1.7; `docs/design-b9.md`, section 14; `verification/phase4b_g2.py`,
recorded output `phase4b_g2_output.txt`).
* **Round 4** (run 51151956080; its report downloaded by the owner and checked here to say round 4):
  no R suspect, no clash, no error, 122 R′ suspects (B14 98, T13 21, O13 3), 647 queries separated only
  by correlated noise, 13 items out of memory. **The owner stopped the search after four rounds.**
* **Bounds over rounds 1 to 4**, 3 / draws: T13 1.4e-7, T22 5.4e-8, O13 5.8e-7, O22 2.1e-7, A12 1.9e-7,
  B14 3.5e-6, over 113.7 million sampled queries.
* **Round 4's rows.** They were added to G1's list, 452 rows in all, and W1 checks exactly on all 122.
* **Δ on the 452.** Δ on B8.2's correlated-noise family, at random points modulo 2^61 − 1 (with 2^521 − 1
  in reserve), is **nonzero on every one of the 452 rows**. That is a proof that Δ ≢ 0, so the noise
  separates them. None of them is an R′ suspect.
* **Why they were tagged.** In all 80 shard files, the R′ count equals the count of the search's
  noise step running out of memory (2 500 MiB), after which the search went to W1. G1's statement that
  the search found Δ = 0 on them was wrong, and section 13 is marked where it said so.
* **What follows.** R′ (B8.5) holds on these rows; it is still a conjecture. R and R_M are not
  touched. No Lean.
* **Not recorded in this unit:** F2's rerun and B9.6's count, both finished on the server, are left to
  the next unit. [Recorded in v5.7.]

v5.7, unit H1: **F2's rerun and B9.6's count recorded; both server runs are done** (`docs/design-phase4b.md`,
section F1.8; `docs/design-b9.md`, section 12; recorded outputs `verification/phase4b_f2_output.txt` and
`phase4b_b96_output.txt`; raw lines `phase4b_f2_rerun.jsonl`, `phase4b_b96_count.jsonl`, with their logs).
No server run is left going.
* **F2** (round 1's 12 missing E units and 9 items out of memory). **No R suspect, no clash, no error, no
  R′ suspect.** The 3 given-up units of shard 7 are positions 29, 30 and 32, the only triple that matches
  shard 7's counts. **Stratum E is complete: 840 of 840 units**, 6 314 280 queries, every case-D query
  separated (the 12 units: 108 756 queries, 8 880 in case D, 80 separated only by correlated noise). Of the
  9 B14 memory items, 2 queries and 1 task were settled (all separated) and 1 task was done but for one
  query; **3 tasks and 2 queries ran out of memory again** at 2 900 MiB, and with the task's one query,
  1 200 queries in tasks and 3 single queries are left, not searched, like those of rounds 2 to 4.
  `phase4b_f2.py report` could not name the given-up units at v5.4 (a TypeError); fixed by one line.
* **B9.6** (case D-open on four vertices, all 1 567 classes). 12 031 508 queries, 3 887 697 residual,
  398 438 case D, **50 760 D-open** on 1 471 classes (the partial figures of v5.3 are replaced). None
  under reading (a); 26 381 under reading (b), in 618 shapes as written and 434 up to the order of events
  and subscript entries. The **1 401** D-open queries without a D12 witness at budget 4 (1 345 new) are
  all `idcStarM` NO, residual, case D, and separated by rescue 2 (lemma B8.4); in 374 step M rewrote γ′.
  **No candidate.** `phase4b_b96.py settle` got `--jobs` (default 1); the report prints every shape and
  the shapes up to order. The count itself ran with two workers (196 694 s of worker time in 99 073 s),
  not as one process as v5.3 said.
* No Lean.

The project now has 207 Lean files, 206 under `PearlDoCalculus/` and the root
`PearlDoCalculus.lean`: about 65 800 lines (v4.445). The largest file, `ADMG/MSep.lean`,
has 869 lines.

## 0. Start here

**What this is.** A Lean 4 formalisation of Pearl's causal calculus for finite
DAGs with finite value types (`PMF`-based, no measure theory): d-separation, the
three rules of the do-calculus, adjustment formulas, and an identification layer
with latent variables (Tian's c-factors, the ID algorithm, IDC, the hedge
criterion), up to the completeness of the do-calculus for identification. About 27 900
lines in 98 files (section 4). No `sorry`; every main result depends only on `propext`,
`Classical.choice` and `Quot.sound`.

**Use tag `v4.38` or later.** Tag `v4.37` does not build (section 9).

**Build.**
```
git clone https://github.com/Johaan70/PearlDoCalculus && cd PearlDoCalculus
lake exe cache get      # Mathlib cache
lake build              # must end in "Build completed", no "declaration uses 'sorry'"
lake env lean verification/AuditFinal.lean   # the audit (section 1, "Audits")
lake env lean verification/AxiomCheck.lean   # axioms of the other results of section 1
```
A clean build prints no warnings (since v4.207, and on Lean v4.33.0 since v4.281).
Since v4.285 every file of the library (`PearlDoCalculus.lean` and `PearlDoCalculus/`) is a
Lean `module`: the header `module`, `public import`s, and `@[expose] public section` after
the module docstring, the conversion used for Causalean's vendored packages; the lakefile sets
`requiresModuleSystem`. A module file, such as a Causalean file, cannot import a non-module
file; a non-module file can import modules, so `verification/`, `Tool/` and the files that
`lake exe idcheck` writes stay non-module. Two adjustments: in a module, `#guard` evaluates
code at compile time only through `meta import`s, so `Computable/Idc` and `Formula/Print`
`meta import` the modules their `#guard` runs use; and `Verma.verma_constraint` sets
`backward.proofsInPublic`, so that the `by decide` proofs in its statement stay inline and
the printed statement is the frozen one. `VermaConverse.verma_converse` and
`verma_converse_bool` set it too, with `in` (since v4.319; from v4.317 to v4.318 it was set
for the whole file). Without it Lean lifts the proofs `3 ∈ {0}ᶜ` and `4 ∈ {0}ᶜ` of their
statements into auxiliary lemmas and shares them with the earlier declarations that lifted
the same proofs, so `#check` prints the statements with `M'_not_vG._proof_1` and
`qd._proof_1`: the frozen output would depend on the order of the declarations.
`pp.proofs false` does not help, since it hides only compound proofs, not the names of
lifted ones. The option has no effect on definition bodies, whose closed proofs Lean always
lifts (`abstractNestedProofs`); so `statements_phase2.txt` prints `ovG._proof_1`,
`vG'._proof_1` and `vermaL._proof_1` to `_proof_4`, numbered within each definition. No statement changed; the audits print the same
output as at v4.284.
Toolchain `leanprover/lean4:v4.33.0` (`lean-toolchain`); Mathlib pinned in
`lake-manifest.json` (db584cd6, the revision Causalean uses). All Lean files are documented in English (step 5 of
`docs/history/CLEANUP.md`, v4.164–v4.169; the `justification` strings of
`EpistemicScope` followed in v4.170, the header of `verification/AxiomCheck.lean` in v4.172). Only the comments of the frozen
`verification/AuditV480.lean` are still in Norwegian; `verification/AuditFinal.lean` makes
the same checks with English comments. Declaration names and the documentation
(`README.md`, `EXPLAINER.md`, `docs/`, `notes/`, this file) are in English.

**Completeness of the ID algorithm is proved (v4.80).** `Hedge.idCheck_iff`: with
latent variables as roots, `X` and `Y` observed and `X ∩ Y = ∅`,
`idCheck G U X Y = true ↔ ∀ α, Identifiable G α Uᶜ X Y`. The steps H1–H5 are in
section 2. For the tails from the roots to `Y` (H4) the published argument needs repair;
the product construction used instead is described there, with numerical checks in
`verification/h4_checks.py`.

**The cleanup** (`v4.86`–`v4.214`, eight steps, all done) made the project simpler to read.
Changed: one topic per file, each documented in English; helpers collected; consistent names.
Also: no `first` fallbacks and no warnings, shorter proofs, superseded results deleted.
Not changed: the exact statements of the public results (`scripts/check.sh` gated each commit).
The plan and the step-by-step log are in [docs/history/CLEANUP.md](docs/history/CLEANUP.md).

It was done by an agent working directly on the server, one tagged commit per step. The
working rules for an agent are in `CLAUDE.md`; the agent itself is
`.claude/agents/pearl-cleanup.md`, and `scripts/check.sh` is the gate for every commit (full
build, no forbidden constructs, standard axioms only, unchanged public statements). What is
left is listed in section 8.

**Where things are.** Section 1 lists what is proved, section 2 the plan,
section 3 the scope limits, section 4 a map of the files, sections 5–6 how to
work, section 7 history worth keeping, section 8 technical debt, section 9 the release
and audit history. `docs/results.md` explains the results and their proofs topic by topic;
`docs/definitions.md` sets each core definition beside the literature's, with sources and
pages; `README.md` is the short overview. `docs/roadmap.md` is the plan for what comes next.

## 1. What is proved

Causal models are finite DAGs with finite value types. Latent vertices are a
set `U`; observed are `O = Uᶜ`. `Identifiable G α O X Y` means: any two models on
`G` with value types `α` whose observed distributions agree and are positive give
the same `P(Y | do(X))`.

| Result | Main declarations | File |
|---|---|---|
| d-separation soundness (walks, paths, sets) | `dsep_sound`, `dsep_sound_path`, `dsep_sound_set` | `Soundness/DSepSound`, `Soundness/WalkPath`, `Soundness/SetSound` |
| d-separation completeness | `dsep_complete` | `Completeness` |
| d-separation as an exact criterion (vertices, sets) | `dsep_iff`, `dsepPath_iff`, `dsepSet_iff` | `Completeness` |
| Do-calculus rules 1–3, Pearl's form, no positivity | `rule1`, `rule2`, `rule3_general` | `DoCalculus`, `Rule3Flag` |
| Back-door and front-door, Pearl's path criteria | `backdoor_adjustment_criterion`, `frontdoor_adjustment_criterion` | `Adjustment` |
| Rules 1 and 2 exact (vertices and sets) | `rule1_iff`, `rule1_iff_set`, `rule2_iff`, `rule2_iff_set` | `Completeness` |
| Rule 3 exact (vertices and sets) | `rule3_iff`, `rule3_iff_set` (cases: `rule3_iff_nonanc`, `rule3_complete_root`, `rule3_complete_chaincopy`, `rule3_complete_set`) | `Completeness` |
| Back-door, front-door and fully observed ⇒ identifiable | `backdoor_identifiable`, `frontdoor_identifiable`, `observed_identifiable` | `Identification` |
| Bow graph not identifiable, also inside any graph | `Bow.bow_not_identifiable`, `BowEmbedded.bow_not_identifiable_general` | `Identification/Bow` |
| Hedge families not identifiable (special shapes) | `HedgeChain.not_identifiable`, `HedgeTemplate.not_identifiable`, `PathTree.not_identifiable`, `LatentTree.not_identifiable`, `MultiRoot.not_identifiable`, `RootPath.not_identifiable`, `RootTree.not_identifiable`, `RootTree.embedded_not_identifiable` | `Identification/HedgeChain`, `Identification/HedgeTemplate`, `Identification` |
| Transfer: subsets of `Y`, supersets of `y` | `Identifiable.mono_Y`, `not_identifiable_of_mem` | `Identification/Basic` |
| C-component factorization (Tian's Lemma 1), many blocks | `CFactor.marginal_factor`, `CFactor.Q_split`, `CFactor.Q_prod`, `CFactor.marginal_prod` | `Identification/CFactor` (first part), `Identification` |
| Intervention in a block changes only that block's factor; each factor is a causal effect | `CFactor.do_marginal_factor`, `CFactor.Q_causal` | `Identification/CFactor` (first part), `Identification` |
| Tian's Lemma 2: factors determined by `P(O)` | `CFactor.Q_identifiable`, `CFactor.Q_step` | `Identification/CFactor` (first part), `Identification` |
| Tian's theorem, explicit formula; with the c-component; for sets | `CFactor.tian_identifiable`, `CFactor.tian_formula`, `CFactor.tian_identifiable_ccomp`, `CFactor.tian_identifiable_set_of_closed`, `CFactor.tian_identifiable_sets` | `Identification/CFactor` (first part), `Identification` |
| Single `x` (latents roots, `Bool`): identifiable iff no child of `x` in its c-component | `CFactor.tian_iff`, `CFactor.not_ident_of_child` | `Identification/TianIff` |
| Tian's lemmas: `Σ_{T∖S} Q[T] = Q[T ∩ S]`; lemma 11 | `CFactor.Q_marg`, `CFactor.Q_ident_within` | `Identification` |
| Tian's IDENTIFY is sound | `CFactor.IdentifyDerives`, `CFactor.identifyDerives_sound`, `CFactor.identifyDerives_ident` | `Identification` |
| ID soundness for sets, including line 2 | `CFactor.id_sound`, `CFactor.id_sound_anc`, `CFactor.fiber_eq` | `Identification` |
| Verma constraints; Verma's classic example | `CFactor.Q_local`, `CFactor.verma_sum`, `Verma.verma_constraint` | `Identification`, `Verma` |
| ID as a computable check: `idCheck G U X Y = true` ⇒ identifiable | `IdAlgo.idCheck_sound`, `IdAlgo.identifyTop_sound`, `IdAlgo.ccIn_eq` | `IdAlgo` |
| Test case where ID needs the recursion; `decide` on concrete graphs | `Examples.IdRecursion.idG_identifiable`, `Examples.IdRecursion.idG_not_tian_sets`, `IdAlgo.idG_identifiable_of_idCheck`, `IdAlgo.bow_idCheck` | `Examples/IdRecursion`, `IdAlgo` |
| IDC: conditional effects `P(Y | do(X), Z, W)` | `Idc.idc_sound`, `Idc.IdentifiableCond`, `Idc.doModel_doModel_marginal` | `Idc` |
| The IDC check: order of the moves, soundness, derivations | `Idc.idcCheck`, `Idc.reachable_movedSet`, `Idc.Reachable.subset_movedSet`, `Idc.idcCheck_sound`, `Idc.idcCheck_derives`, `Idc.identifiableCond_of_derives` | `Idc/Maximal`, `Idc/Sound`, `Idc/Derivation` |
| Completeness of IDC and the triangle for conditional effects | `Idc.idc_only_if`, `Idc.idcCheck_iff`, `Idc.idc_triangle`, `Idc.lemmaP`, `Hedge.PM.read_law_eq`, `Hedge.PM.switch_site` | `Idc/CaseOne`, `Idc/CaseTwo`, `Idc/Complete` |
| `idCheck = false` ⇒ IDENTIFY stuck, and the stuck set meets `X` | `Hedge.idCheck_false_meets`, `Hedge.stuck_meets_X`, `Hedge.identifyN_false` | `Hedge` |
| `idCheck = false` ⇒ a hedge exists (Shpitser–Pearl Def. 5, set form) | `Hedge.idCheck_false_hedge`, `Hedge.IsHedge`, `Hedge.bow_hedge` | `Hedge` |
| In a hedge: a forest into the roots (one chosen child per non-root) | `Hedge.nxt`, `Hedge.hedge_nxt`, `Hedge.hedge_reaches_root`, `Hedge.hedge_rootOf` | `Hedge` |
| Decomposition (semi-graphoid) | `condIndep_single` | `Completeness` |
| Graphoid axioms for any joint law (intersection under positivity, fails without) and for d-separation (with intersection and composition) | `Graphoid.condIndep_fullJoint`, `Graphoid.condIndep_weakUnion`, `Graphoid.condIndep_contraction`, `Graphoid.condIndep_intersection`, `Graphoid.intersection_fails_without_positivity`, `Graphoid.dsep_weakUnion`, `Graphoid.dsep_contraction`, `Graphoid.dsep_intersection` | `Graphoid/*` |
| Do-calculus complete for identification; the triangle check / identifiable / derivable | `DoCalc.docalc_complete`, `DoCalc.docalc_triangle`, `DoCalc.docalc_triangle_iff`, `DoCalc.derives_sound`, `DoCalc.identifiable_of_derives` | `DoCalc/Complete`, `DoCalc/Triangle`, `DoCalc/Soundness` |
| The identifying formula, computed: derivable from the effect when the check says yes | `Formula.idFormula`, `Formula.idFormula_derives`, `Formula.idcFormula`, `Formula.idcFormula_derives` | `Formula/*` |
| The formula simplified by proved steps, still derivable | `Formula.simplify_derives`, `Formula.idFormulaS_derives`, `Formula.idcFormulaS_derives` | `Formula/Simplify` |
| Fixing on ADMGs: monotone, greedy reachability, districts of reachable sets intrinsic | `ADMG.fixable_mono`, `ADMG.exists_fixable`, `ADMG.reachCheck_iff`, `ADMG.intrinsic_of_district` | `Nested/Fixing`, `Nested/Reach` |
| Fixing a latent-DAG law gives Tian's c-factors; order invariance for such laws; factorization over districts | `Nested.fixK_Q`, `Nested.fixSeqK_eq_Q`, `Nested.fixSeqK_invariant_lat`, `Nested.fixSeqK_eq_do`, `Nested.fixSet_factor_lat`, `Nested.nestedFactorizes_lat` | `Nested/Tian`, `Nested/TianSeq` |
| The ID check read through fixing: identifiable iff every district of `Y*` is reachable | `Nested.idCheck_eq_idCheckF`, `Nested.idCheckF_iff`, `ADMG.reachable_iff_goodF` | `Nested/IdCheck` |
| Laws of latent DAGs are globally nested Markov | `Nested.nestedMarkov_lat`, `ADMG.hub_connect`, `ADMG.augW_split` | `Nested/MarkovLat` |
| The Verma constraint as a nested independence; the nested model strictly smaller than the ordinary one | `Nested.Verma.fix_acb_vermaL`, `Nested.Verma.verma_nested_iff`, `Nested.Verma.verma_of_nestedMarkov`, `Nested.Verma.nested_converse`, `Nested.Verma.fix_order_matters` | `Nested/Verma` |
| With nothing fixed, a nested independence is an ordinary one; nested Markov laws have the independences of m-separation | `ADMG.kIndep_empty_iff`, `Nested.kIndep_obsK_iff`, `Nested.condIndep_of_nestedMarkov` | `Nested/CondIndep` |
| General invariance: for every positive nested Markov law the kernel of a valid sequence depends only on the set fixed; `fixSet` factorizes over districts | `ADMG.fixSeqK_invariant`, `ADMG.fixK_comm`, `ADMG.fixSet_eq`, `ADMG.fixSet_factor`, `ADMG.distK_order`, `ADMG.local_msep` | `Nested/Invariance`, `Nested/Permute`, `Nested/DistFactor`, `Nested/LocalSep` |
| Global nested Markov iff nested factorization (positive laws), with kernel factors | `ADMG.nestedMarkov_iff_nestedFactorizes`, `ADMG.nestedFactorizes_of_nestedMarkov`, `ADMG.nestedMarkov_of_nestedFactorizes`, `ADMG.nestedFactorizes_iff_K`, `ADMG.famClosure_disjoint` | `Nested/DistFactor`, `Nested/Separator` |
| A8: every model on `G` is represented on `exo G U` (finite value types) | `ADMG.exo_represent`, `ADMG.fullJoint_represent`, `ADMG.fullJoint_do_represent` | `ADMG/Represent` |
| Phase 3's law statements for every latent DAG | `Nested.nestedMarkov_general`, `Nested.fixSeqK_eq_do_general`, `Nested.idCheck_eq_idCheckF_general` | `Nested/General` |
| The ID check, and the effect when it says yes, depend only on the latent projection: models on different latent DAGs with the same diagram and the same positive observed law give the same effect | `ADMG.idCheck_eq_of_proj`, `ADMG.effect_eq_of_proj`, `Examples.DiagramExamples.fd_effect_eq` | `ADMG/Diagram`, `Examples/Diagram` |
| The same for latent DAGs with separate latent types `O ⊕ L₁` and `O ⊕ L₂` over the same observed variables, with no condition on the latents | `ADMG.effect_eq_of_proj_sum`, `Examples.DiagramExamples.fdu_effect_eq` | `ADMG/DiagramUnion`, `Examples/Diagram` |
| The exclusion restriction `Y(z, a) = Y(z', a)`: in every model on `G` iff every directed path from `Z` to `Y` passes through `A` | `Ctf.unitExcl_of_pathThrough`, `Ctf.exists_model_of_path`, `Ctf.exclusion_tfae`, `Ctf.dsep_rule3_iff` | `Ctf/Exclusion` |
| The Galles–Pearl properties: effectiveness, composition, consistency, exclusion, reversibility | `Ctf.effectiveness`, `Ctf.composition`, `Ctf.consistency`, `Ctf.exclusion`, `Ctf.reversibility`, `Ctf.prob_consistency` | `Ctf/Axioms` |
| Structural models and counterfactual probabilities; events in one world are interventional laws; every causal model is the kernel of a structural one; kernels do not determine counterfactuals | `Ctf.prob`, `Ctf.prob_world`, `Ctf.toCM_ofCM`, `Examples.Ctf.kernels_not_determine` | `Ctf/Model`, `Examples/Ctf` |

**Completeness of the do-calculus.** `DoCalc.Derives G U e₁ e₂` is a fixed equational
calculus on expressions `DoCalc.Expr` (terms `P(Y | Z, do(X))`, `one`, products, quotients,
sums over sets of variables): rules 1–3 under their graphical conditions in `G`, and
probability steps that use no graph (`docs/design-docalc-completeness.md`). Every step
holds in every model with a positive observed marginal (`derives_sound`), so a derivation
of `P(Y | do(X))` into an observed expression without `do` gives identifiability
(`identifiable_of_derives`). Conversely, under the hypotheses of `idCheck_iff`, an
effect that is identifiable for all value types has such a derivation
(`docalc_complete`): the proof turns a successful run of the ID check into a
derivation, step by step (outer frame, c-component factorization, and the `anc` and
`block` steps of IDENTIFY). With `idCheck_iff`, the three statements are equivalent
(`docalc_triangle`, a `List.TFAE`).

**Audits.** Fresh-clone audits (exact statements via `#check @`, axioms, grep for
`sorry`, `axiom`, `native_decide`, `implemented_by`) are archived in
`verification/` for tags `v1.0`, `v2.0`, `v2.2`, `v4.23`, `v4.33`, `v4.38` and `v4.80` (the last one
covers the completeness theorem `Hedge.idCheck_iff`, with a sanity check on the bow). Other tags
were checked by the regular build with `#print axioms` on their main results.
The outputs (`audit_v*_output.txt`) are kept in `verification/`; of the audit files only
`AuditV480.lean` is kept, the older ones (`AuditV1` … `AuditV438`) are at tag `v4.152`.
The completeness of the do-calculus was audited at tag `v4.241` from a fresh clone
(`verification/AuditDoCalc.lean`, output `verification/audit_docalc_output.txt`), and the
IDC check, Part A, at tag `v4.248`, and Parts A and B at tag `v4.262`
(`verification/AuditIdc.lean`, output `verification/audit_idc_output.txt`).

The final state was audited at tag `v4.213` from a fresh clone (output
`verification/audit_final_output.txt`, whose header records the procedure; a first
final audit, of `v4.208`, gave the same `AuditFinal.lean` output).
`verification/AuditFinal.lean` makes the same `#print` definitions, `#check` statements,
bow sanity check and 15 `#print axioms` lines as `AuditV480.lean`, under the same names
(no name used there was renamed). The modules print no axioms (since `v4.213`):
`verification/AxiomCheck.lean` checks every declaration of the results table above that
`AuditFinal.lean` does not, and the three public definitions (81 lines). The build had 0
warnings and no `sorry`; every one of the 15 audited results depends only on `propext`,
`Classical.choice` and `Quot.sound`, and so does every line of `AxiomCheck.lean`
(`CFactor.IdentifyDerives` on `propext` and `Quot.sound` only); no `sorryAx`; the printed
statements are line for line those of the `v4.80` audit. During the cleanup,
`scripts/check.sh` ran `AuditV480.lean` and compared the statements of the public
results with `verification/public_statements.txt` (frozen at `v4.85`) before every
commit.
`verification/rule3_*.py` are the exhaustive searches described in section 7.

## 2. Plan: completeness of the ID algorithm (the hedge criterion)

**Target theorem** (Shpitser & Pearl 2006, Thm 4; Huang & Valtorta 2006). For a
graph whose latents are roots, `X`, `Y` observed and disjoint:

  `P(Y | do(X))` identifiable  ⟺  `idCheck G U X Y = true`  ⟺  no hedge for `P_X(Y)`.

As far as we know nobody has formalised the negative direction in general
(CausalSmith/Causalean's `identifyMassRec_hedge` is the failing branch of the
recursion; it does not prove non-identifiability). Check this again before
claiming it.

**H0: scope (decided).**
- Latents are roots (`hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u`), as in `tian_iff`.
- Value types: binary. Read in Shpitser & Pearl, JMLR 9 (2008), appendix, proof
  of Thm 17: the construction is binary throughout, also on the tails; merging is
  handled by independent flip noise, not by tuples. An earlier version of this
  plan recommended `Fin (2 ^ |V|)`; that is withdrawn. See the caveat under H3
  for latents.
- Final statement (H5): `idCheck G U X Y = true ↔ ∀ α, Identifiable G α Uᶜ X Y`.
  For `←` one `α` is enough, so the witness may choose the latent value types.

**H1: ID as a decidable function. DONE (v4.32–v4.33, `IdAlgo`).**
`ancIn`, `ccIn` (computable closures), `identifyN` (with fuel),
`identifyTop` (fuel `Fintype.card V + 1`, shown sufficient), `idCheck`,
`idCheck_sound`. `decide` works on the test graphs.

**H2: ID failure gives a hedge. DONE (v4.35–v4.36, `Hedge`).**
`idCheck_false_hedge : idCheck G U X Y = false → ∃ F F', IsHedge G U X Y F F'`,
with `F = D` (the c-component block of some `y` in `G_{X̄}[An(Y)]`) and `F' = T`
(where IDENTIFY gets stuck). `IsHedge` has the fields
`sub : F ⊆ F'`, `ne : F ≠ F'`, `rootF`/`rootF'` (every vertex of `F` resp. `F'`
reaches `R := rootsIn G F` inside itself, stated as `ancIn … = …`),
`out : F ∩ X = ∅`, `meet : F' ∩ X ≠ ∅`, `anc : R ⊆ An(Y)` in `G_{X̄}`,
`conn`/`conn'` (`CConn`: c-connected inside itself). Note: `F`, `F'` may contain
latent vertices; a latent in a c-component always has a child there.
The key insight was that a C-forest in Shpitser–Pearl is a *subgraph* (each
vertex keeps at most one child edge), so the roots need not be childless in
`G[F']`; `R := rootsIn G F` works for both.

**H3: a hedge is not identifiable on its roots. DONE (v4.69).**
Done (v4.38): `nxt` chooses one child per non-root vertex of `F'` (inside `F`
for vertices of `F`); `hedge_reaches_root`: iterating `nxt` reaches `R`.
Done (v4.39): `nxt` fixes the roots (`nxt_root`) and stays in `F` and `F'`
(`hedge_iter_memF`, `hedge_iter_mem`); one number of steps brings every vertex of `F'`
to a root (`hedge_root_uniform`); `hedge_rootOf` gives the root map `r`, constant
along `nxt`. This is the bookkeeping the parity models need.
Done (v4.40), spanning tree step 1: `sib G U F a b` (`a`, `b` in `F` with a common
latent parent in `F`); `cconn_sib`: with latents as roots, `CConn G U F` gives a chain
of siblings between any two observed vertices of `F`.
Done (v4.41), spanning tree steps 2–3: `lay` (layers by number of sibling steps from a
chosen observed `ρ`), `lay_of_chain`, and `sib_tree`: every other observed vertex of a
c-connected `F` has a sibling `par v` with strictly smaller distance `d`.
Done (v4.42), spanning tree finished: `hedge_tree` gives, for an observed `ρ ∈ F`, a
parent `par v` (a sibling in `F'`, strictly smaller `d`) for every other observed vertex
of `F'`, and for `v ∈ F` the sibling relation holds inside `F`. So the tree of `F'`
contains a spanning tree of `F` (suggested-order step 1 below is done). Done (v4.43):
`hedge_obs` (with latents as roots, `F` has an observed vertex), `sib_obs` (siblings are
observed), `hedge_spanning` (every hedge has an observed `ρ ∈ F` and such a tree).
Done (v4.44): `Channel.not_ident_of_sub` holds only for `Bool` on every vertex, which
the bit-vector latents of the caveat below need beyond; `Hedge.not_ident_of_subα` is the
same result for any value types `α`. (`Identification/Channel`, with
`not_ident_of_sub`, was deleted in v4.158 and is kept at tag `v4.152`.)
Done (v4.45), step 2 set up: `keepDAG G K` (the subgraph with the edges satisfying `K`),
`not_ident_keep` (not identifiable there ⇒ not identifiable in `G`, any `α`), `hedgeKeep`
(the forest edges `v → nxt v` and the tree's latent edges `u → v`, `u → par v`), and
`hedge_red_nxt`, `hedge_red_lat` (those edges are in the reduced graph). Next: the parity
models on `keepDAG G (hedgeKeep …)`, step 3 below; the latent `u` behind each tree edge
comes from `sib` (pick it with `choose`). (In the end the parity models were built on
`G` itself, so no proof used `not_ident_of_subα` or the reduced graph; `Hedge/Reduce`
was deleted in v4.157 and is kept at tag `v4.152`.)

**Plan for step 3, worked out for this formalisation (v4.46).** Bits: one latent bit per
tree edge `(v, par v)`, plus one flip latent `f` on one root `r₀` with `P(f = 1) = 1/4`.
`M1`: every observed `v ∈ F'` is the xor of the bits of the tree edges at `v` and the
values of its `nxt`-children (and `f` at `r₀`). `M2`: the same for `v ∉ F`; a vertex of
`F` reads only the edges of the `F`-tree and its `nxt`-children in `F`.
(i) Tree-incidence lemma over `ZMod 2`: for a parent-pointer tree,
`c v = Σ_{w in the subtree of v} inc c w` for `v ≠ ρ` (the parent of `u` lies below `v`
iff `u` does and `u ≠ v`, so the other terms cancel in pairs). Hence incidence is
injective using only non-root rows, and every `τ` with `Σ τ = 0` is hit.
(ii) Both observed maps (bits ↦ observed values, without `f`) are injective and land in
`H = {o : parity of R is even}`; equal cardinality makes both bijections onto `H`, so with
`f` both give `P(o) = (3/4 or 1/4) / |H|` by the parity of `R`: equal and positive. For
`M2`: the `F`-tree bits come from the `F` part by (i); the other edges form a tree on
`(F' \ F) ∪ {F contracted}`, and (i) with the contracted vertex as root gives them.
(iii) Under `do(x)`: in `M2` the values in `F` do not depend on `X` (`F ∩ X = ∅`, and `F`
reads only `F`), so `P(parity of R odd) = 1/4`. In `M1` let `A` be the observed vertices
whose `nxt`-path to the root avoids `X`; `R ⊆ A`, `x ∉ A`, so some tree edge joins `A` and
its complement, and its bit enters the parity of `R` once: `P(odd) = 1/2`.
(iv) Different parity probabilities give some `t` with different `P(R = t | do x)`.
Done (v4.46): `ParTree` (parent-pointer tree), `desc` (subtree), `iter_mem`, `iter_d_le`,
`desc_par_iff` — the first part of (i). Estimate for all of step 3: 20–30 rounds.
(`desc`, `iter_mem`, `iter_d_le`, `desc_par_iff` and `inc_inj` below were never used by
the final proof and were deleted in v4.191; they are kept at tag `v4.190`.)
Done (v4.47): `inc` (incidence) and `ParTree.inc_inj`: equal incidence at every non-root
vertex gives equal bits, by induction from the leaves (children have larger `d`). This is
all of (i) that (ii) needs: injectivity, not the subtree-sum formula; (ii) then gets the
images from injectivity and cardinality.
Revised (v4.48): (ii) is easier without counting. In `M2` the values outside `F` depend
only on the bits `b_o` of the non-`F`-tree edges, the same function as in `M1`. In `M1` a
vertex `v ∈ F` reads in addition `δ(v)`: the `b_o` bits at `v` and its `nxt`-children
outside `F`; `δ` depends only on `b_o`, and `Σ_{v ∈ F} δ(v) = 0` (both sides count the
outside incidences twice). So shifting the `F`-tree bits by a solution `s(b_o)` of
`inc_F s = δ` turns `M1` into `M2` on every outcome; the shift preserves the uniform
bits, so `P(O)` agrees. Positivity: for any `o`, take `f` = parity of `o` on `R` and solve
for the bits. Both need only existence, `inc_surj`.
Done (v4.48): `inc_surj` — every `τ` with `Σ_S τ = 0` is the incidence of some bits, by
induction on `|S|` (remove a leaf, move its value to its parent).
Done (v4.49): `marginal_eq_of_invol` (an involution on full assignments that keeps `O`
and carries `M1`'s joint to `M2`'s gives equal marginals on `O`; the hedge families each
had their own copy, `full_map`/`obsEq`) and `exists_ne_of_sum_ne` (later
`Finset.exists_ne_of_sum_ne` in `Util/Finset`; unused, deleted in v4.155, kept at tag
`v4.152`). For (ii) the
involution shifts the `F`-tree bits by `s(u)`, chosen from the coordinates it does not
change, and is the identity where `Σ_{v ∈ F} δ ≠ 0` (there both joints are 0, since the
outside part, which is the same in both models, is then inconsistent). The models can
live on `G` itself (kernels may ignore parents); the noise for positivity can sit in the
kernel of one root (no extra latent vertex needed); latents get the value type
`Fin |V| → ZMod 2`, one bit per tree edge, indexed by the edge's lower vertex.
Done (v4.50), namespace `Hedge.PM`: every vertex has value type `Val U v = Fin (kk U v) →
ZMod 2` with `kk = |V|` for latents and `1` for observed vertices (no type-level `if`);
`rd x i` reads bit `i` (0 out of range), so kernels read parents without proof
obligations; `ix` indexes tree edges; `cst`, `rd_cst`, `obs_ext`, `eq_cst` (an observed
value is its bit); `noise` (`1` with probability `1/4`, from `Fin 4`). Final theorem then
uses `α = Val U`, which the H5 statement (`∀ α`) allows.
Done (v4.51): the models. `Data` (`ρ`, `par`, `lat c` = the latent behind tree edge
`(c, par c)`, `r0` = the root with noise); `CH v` (tree children), `NX v` (`nxt`-children,
observed non-roots), `scope` (in `M2` a vertex of `F` counts only children in `F`), `sb`
(own tree bit + children's tree bits + `nxt`-children's values), `rdp` (reads parents
through `if h : w ∈ G.parents v`, so no proof obligations), `kern`, `M G U F F' D two`
(`M1` = `two = false`, `M2` = `two = true`), and `kern_lat`, `kern_out`, `kern_obs`,
`kern_r0`. Next: the kernel factors of a full assignment (`kfac`) for each case, with
`rdp` turned into reading the assignment once the parent guards are shown to hold.
Done (v4.52): `rdS` (reads a full assignment, still guarded by parenthood),
`rdp_restrict`, and the kernel factors `kfac_lat`, `kfac_out` (`1/|Val U v|`), `kfac_obs`
(indicator that the bit is `sb … (rdS …)`), `kfac_r0` (`noise (bit + sb)`). Next: show the
parent guards hold for the parents `sb` reads (`lat v`, `lat c`, `nxt`-children), so
`rdS` reads the assignment directly; then the involution of (ii).
Done (v4.53): `Good` (the conditions on `Data`, all available from `hedge_spanning`:
`ρ` observed in `F`; `par v` observed in `F'`, in `F` when `v ∈ F`; `lat v` latent with
edges to `v` and `par v`; `r0` an observed root), `lb` (tree-edge bit), `ov` (observed
value), `sbV`, and `sb_read`: under `Good` and a hedge, `sb … (rdS …) = sbV …`.
Next, the involution of (ii): `δ v` = the terms `sbV` has in `M1` but not in `M2` (only
for `v ∈ F`: tree children and `nxt`-children outside `F`); shift the `F`-tree bits by a
solution of `inc t = δ` (`inc_surj`, on the observed vertices of `F` with root `ρ`); `δ`
reads only coordinates the shift leaves alone, so the map is an involution. The
telescoping identity `Σ_{v ∈ F} δ v = 0` holds when the vertices of `F' \ F` satisfy
their equations; otherwise both joints are 0 and the map is the identity.
Done (v4.54): `δ`, `sbV_split` (in `F`, `M1` bit = `M2` bit + `δ`), `sbV_out` (equal
outside `F`), `EF` (tree edges in `F`), `sh t` (shift the `F`-tree bits by `t`),
`sh_sh` (involution), `sh_obs` (observed values unchanged), `lb_sh` (tree bit grows by
`t c` exactly for `c ∈ EF`). Next: `δ` of `sh t s` equals `δ` of `s` (it reads only
non-`F` edges and observed values), then `M2` bit of `sh t s` = `M2` bit of `s` +
`inc (EF ∪ {ρ}) ρ par t` in `F`.
Done (v4.55): `incF` (incidence of `t` in the `F`-tree), `ov_sh`, `δ_sh` (the shift does
not change `δ`), `sbV2_sh` (in `F` the `M2` bit of `sh t s` is that of `s` plus
`incF t v`). Next: relate `incF` to `inc` on the observed vertices of `F` (root `ρ`), choose
`t` by `inc_surj` when `Σ_{v ∈ F obs} δ v = 0`, and assemble the involution.
Done (v4.56): `OF` (observed vertices of `F`), `incF_eq_inc`, `exists_shift` (needs the
`F`-tree as a `ParTree (OF U F) ρ par d`, so `Data.par` should fix `ρ`), `tsel`, `phiS`,
`phiS_invol`, `phiS_restrict`. Next: when `tsel (δ s)` solves `incF t = δ s`, every kernel
factor of `M2` at `phiS s` equals that of `M1` at `s`; when no solution exists,
`Σ_{OF} δ s ≠ 0`, and the telescoping identity gives a vertex of `F' \ F` whose factor
is 0 in both models (there `phiS s = s`, since `tsel = 0`).
Done (v4.57): `sbV1_sh_out` (outside `F` the `M1` bit reads nothing the shift changes)
and `kfac_phiS`: when `tsel (δ s)` solves `incF t = δ s` on `OF`, every kernel factor
of `M2` at `phiS s` equals that of `M1` at `s`. Next: the telescoping identity for the
case with no solution.
Done (v4.58), tools for telescoping: `Out` (observed vertices of `F' \ F`), `fiber_sum`,
`part_sum`, `CH_out`, `NX_out`, `CH_in_out`, `NX_in_out` (children sets moved onto
`Out`), `par_cover`, `nxt_cover`, `OF_Out_dis`. The identity, for the next round: if every
`w ∈ Out` has `ov w = sbV false w`, then `Σ_{OF} δ = Σ_{c ∈ Out, par c ∈ OF} lb c +
Σ_{w ∈ Out, nxt w ∈ OF} ov w`, and summing the equations over `Out` gives
`Σ_{w ∈ Out, nxt w ∈ OF} ov w = Σ_Out lb + Σ_{c ∈ Out, par c ∈ Out} lb c`; so
`Σ_{OF} δ = 2 Σ_Out lb = 0`.
Done (v4.59): `tele` — that identity, proved. Next: the joint equality
`M2.fullJoint (phiS s) = M1.fullJoint s` (if `tsel (δ s)` solves, `kfac_phiS`; if not,
`Σ_{OF} δ s ≠ 0` by `exists_shift`, so by `tele` some `w ∈ Out` breaks its equation, its
factor is 0 in both models, and `phiS s = s` since `tsel = 0`), then equal observed
marginals by `marginal_eq_of_invol`.
Done (v4.60): `joint_phiS` (the joint equality, both cases) and `marg_eq` (M1 and M2 have
the same marginal on every set of observed vertices). Next: positivity (the noise at `r0`
and `inc_surj`), the do-difference (M1 parity 1/2 vs M2 1/4), then the final assembly
with `Good` built from `hedge_spanning`.
Done (v4.61): `pos_M1` — every observed assignment has positive probability in `M1`
(needs the whole `F'`-tree as a `ParTree (OF U F') ρ par d`): start from `baseA a` (`a` on
`O`, 0 elsewhere), solve `inc b = tauP` by `inc_surj` (`tauP` = the right-hand sides, with
the value at `r0` chosen so the sum is 0), shift all `F'`-tree bits by `b`; every equation
holds except at `r0`, where the noise is positive (`noise_pos`). Next: the do-difference.
Plan for the do-difference (v4.62), fixing `x : X`. `M2`: the vertices of `F` are not in `X`
and read only `F`; summing their equations over `OF` cancels every tree bit and every
`nxt` value inside `F`, so the parity of `R` equals the noise `n` at `r0`. Nobody reads
`r0` (roots are not `nxt`-children, latents and `X` do not read it), so flipping `r0`'s
value changes only its own factor, by `noise 0 / noise 1 = 3`: `P(odd) = 1/4`. `M1`: let
`A` = the observed `s ∈ F'` whose `nxt`-path reaches a root without meeting `X`
(`R ⊆ A`, `X ∩ F' ⊄ A`), so some tree edge `(c, par c)` has exactly one end in `A`. The
map ψ flips the bit of that edge and the value of every `w` with
`φ w = nrI c w + nrI (par c) w = 1`; it does not depend on `s`. `nrI_rec` gives
`φ v = [v = c] + [v = par c] + Σ_{NX v} φ` for `v ∉ X`, which is exactly the change of
`v`'s equation, so every factor of `do(x)` is kept (also at `r0`, where the argument of
`noise` is unchanged); `X` is untouched. `sum_nrI_roots`: the parity of `R` flips by
`[c ∈ A] + [par c ∈ A] = 1`. So ψ is a weight-preserving involution swapping odd and
even: `P(odd) = 1/2`.
Done (v4.62): `hedge_rank_iter`, `hedge_cycle`, `iter_obs`, `nreach`, `nrI`, `nrI_rec`,
`nreach_root_unique`, `sum_nrI_roots`. Next: the map ψ and its effect on `lb`, `ov`, `sbV`.
Done (v4.63): `flipO`, `phiC`, `psiS` (ψ), `psiS_invol`, `lb_psi`, `ov_psi`, `sbV_psi` (the
`M1` bit changes by `[v = c] + [v = par c] + Σ_{NX v} phiC`), `phiC_rec` (outside `X` that is
exactly `phiC c v`), `nrI_X`. Next: every factor of `doModel M1 X x` is kept by ψ, the
joint is invariant, and the parity of `R` flips.
Done (v4.64): `map_flip_eq`, `kfac_psi_do`, `joint_psi`, `parR` (parity of the observed
roots), `nrI_lat`, `parR_psi`, `parR_half`: under `do(x)` in `M1`, `P(parR = 1) = P(parR = 0)`
whenever a tree edge `(c, par c)` has exactly one end reaching a root outside `X`
(assumes `X ∩ U = ∅`). Next: such an edge exists (some `x ∈ X ∩ F'` is observed and does not
reach a root; roots do; walk the tree), then `M2`: `P(parR = 0) = 3 · P(parR = 1)`.
Done (v4.65): `ParTree.iff_root`, `cross_edge` (that edge exists), and `map_ratio` (an
involution flipping `f` and multiplying the weight by `k` where `f = 1` gives
`P(f = 0) = k · P(f = 1)`). Next, `M2` under `do(x)`: on the support `parR` equals
`g s = ov r0 + sbV true s r0` (sum the equations of `OF`: tree bits and `nxt` values inside
`F` cancel); flipping `r0`'s value flips `g` and changes only `r0`'s factor, so
`map_ratio` with `k = noise 0 / noise 1` applies.
Done (v4.66): `noise_ratio` (`noise 0 = 3 · noise 1`), `sum_sbV2`, `parR_g` (on the support
of `do(x)` in `M2`, `parR s = ov r0 + sbV true r0`). Next: flip `r0`'s value; it changes only
`r0`'s factor, so `map_ratio` with `k = 3` gives `P(parR = 0) = 3 · P(parR = 1)` in `M2`.
Done (v4.67): `map_congr_supp`, `tauS` (flip `r0`), `sbV_tau`, `gS_tau`, `kfac_tau`,
`joint_tau`, `parR_three`: under `do(x)` in `M2`, `P(parR = 0) = 3 · P(parR = 1)`. Both halves
of (iii) are done. Next, the assembly: `Good` and the two `ParTree`s from `hedge_spanning`
(`par ρ := ρ`, `lat` from `sib`, `r0` an observed root of `F`); then from the parity gap to
some `t` with different `P(R = t | do x)`, and `¬ Identifiable G (Val U) Uᶜ X R`.
Done (v4.68): `not_ident_PM` — given `Good` and the two trees, `¬ Identifiable G (Val U) O X
(RO G U F)` for every observed `O` (`RO` = the observed roots of `F`). Via `pmf_two`,
`ennreal_contra`, `parY`, `parR_comp`. Next: build `Data`, `Good` and the two `ParTree`s
from `hedge_spanning`, which gives H3 for every hedge.
Done (v4.69), **H3 complete**: `mkData` (the construction data from `hedge_spanning`) and
`Hedge.PM.hedge_not_ident : IsHedge G U X Y F F' → (latents are roots) → (X observed) →
¬ Identifiable G (Val U) Uᶜ X (RO G U F)`, `RO` = the observed roots of `F`. Next: H4, from
the roots to `Y` (`RO ⊆ An(Y)` in `G_{X̄}`), then H5.

The construction, as read in JMLR 9 (2008), appendix, proof of Thm 17 (= Thm 4 of
the AAAI 2006 paper). Their hedge has `F' ⊆ F` with `X` only in `F`, so **the roles
are swapped relative to `IsHedge`: their `F` is our `F'`**. Both are `R`-rooted
C-forests.
1. Binary variables; each latent has exactly two observed children (in the
   forest). `M1`: every variable in the larger forest (our `F'`) is the parity of
   its parents. `M2`: the same, except the vertices of the smaller forest (our
   `F`) ignore their parents outside it. Latents are fair coins in both. Without
   intervention `R` has even parity in both models (each latent reaches `R` along
   two paths, and the bits cancel), and latents → observed is one-to-one in both,
   so the observational distributions agree. Some latent has one child among the
   ancestors of `X` in `F'` and one outside, so under `do(x)`
   `P(odd parity of R)` is 1/2 in `M1` and 0 in `M2`.
2. Positivity (`Identifiable` requires `P(O) > 0`): for each `r ∈ R` an
   independent latent flips `r` with small probability `p`. This changes the gap
   to `1/2` vs `p`-dependent, still different.
3. Larger graphs: extra edges are removed with `Channel.not_ident_of_sub` (in the end
   not needed: the models were built on `G` itself);
   vertices outside the hedge are independent uniform bits (`Completeness.liftSub`
   style, as in `BowEmbedded`).

**Caveat for this formalisation (decide first).** Our latents are vertices that
may have more than two children, and removing edges cannot split a latent into
several. A latent with `k` children contributes its bit `k` times to the parity
of `R`. Recommended: give latents a bit-vector value type (one independent bit
per edge of the chosen latent spanning tree) and let each tree edge's two
children read their own bit. Then every "virtual latent" has exactly two
children and the paper's argument applies unchanged; observed vertices stay
`Bool`. This is allowed because the H5 statement quantifies over `α`.
Alternative: keep `Bool` and count multiplicities mod 2 (messier).

Suggested order:
1. From `CConn G U F'` extract a spanning tree of latent edges (pairs of observed
   vertices of `F'` sharing a latent parent in `F'`), such that its restriction
   to `F` is a spanning tree of `F` (grow `F`'s tree first, then extend).
2. Reduce the graph with `not_ident_of_sub` to: the `nxt` edges, the latent tree
   edges, and nothing else. (Not needed in the end; see step 3 above.)
3. Define `M1`, `M2` on the reduced graph; prove `marginal O` equal via a
   bijection on latent assignments (the technique of `full_map` in the bow proof,
   no numerical sums).
4. Prove the `do(x)` difference on the parity of `R`.
5. Add the flip latents for positivity (or start with them).
Existing pieces that may be reused: `HedgeTemplate` (template with a set `X`),
`RootTree`, `pth`, `parZ_φ`; their parity bookkeeping is in `ZMod 2`.
Before writing Lean, write the proof out on paper for one small hedge (e.g. the
bow and `IdAlgo.idG` with an extra edge) and check it numerically if in doubt.

**H4: from the roots to `Y`. DONE (v4.79).** `RO ⊆ An(Y)` in `G_{X̄}`.

*The paper's argument has a gap here.* Shpitser–Pearl (r327 appendix, Lemma 12; thesis,
proof of Thm 5) take `I = An(Y) ∩ De(R)`, make each node of `I` the parity of its parents
(plus a flip), and claim the parity of `Y` equals that of `R`. A tail from a root may run
through `F' \ F` or back into `F`; then that fails. `verification/h4_checks.py` (exact,
with fractions) shows it on two small graphs: in example A (a tail re-enters `F`) the
paper's rule works only if `F` reads the tail in both models; in example C (`F` a full
c-component of `G_{X̄}[An(Y)]`, as from ID, and the only tail runs through `F' \ F`) the
paper's rule gives no difference in `P(z | do x)` in any variant tried. ID completeness
is still true (C has another hedge, a bow), but the formal proof must not rely on that rule.

*Construction that works (checked on A and C).* Keep the H3 models untouched in one
coordinate and carry the roots' values to `Y` in a second, so tails never interfere with
the kernels of `F` and `F'`:
- value type `α' v = Val U v × ZMod 2`; the first coordinate `a` follows `M G U F F' D two`
  (reading only the `a`-coordinates of the parents), the second is
  `b_v = [v ∈ RO] a_v + Σ_{w ∈ TC v} b_w + η_v`, with `η_v ~ noise` independently;
- `A = ancIn (cutIn G X) univ Y`; a tail pointer `tp w` for observed `w ∈ A \ Y`: a child
  of `w` in `A` and outside `X` (exists since `w ∈ An(Y)` in `G_{X̄}`); `TC v` = the
  observed `w ∈ A \ Y` with `tp w = v`. Iterating `tp` reaches `Y` (rank argument, as
  for `nxt`), and never enters `X`.
Steps, with an estimate of 14–18 rounds:
1. `tp`, its existence and reach lemmas; `tI s v` = `v` is on the `tp`-chain from `s`,
   with the recursion `tI s v = [v = s] + Σ_{TC v} tI s w` (as `nrI_rec`).
2. The models `M'` and the factorization `kfac' s v = kfac M (fst s) v · noise (η_v s)`,
   where `η_v s = b_v - [v ∈ RO] a_v - Σ_{TC v} b_w` (latents: `b` plain noise).
3. Equal observed marginals: `phiS` on `a`, `b` untouched; `η` reads only `b` and observed
   `a`, which `phiS` keeps, so `joint_phiS` lifts.
4. Positivity: take a positive `a` from `pos_M1`, put the target `b`; every `noise` factor
   is positive (`noise_pos`).
5. `M1'` under `do(x)`: ψ on `a`, and flip `b` along the chains of the roots `ψ` flips;
   every `η` is kept, `Yb = Σ_{y ∈ Y} b_y` flips (odd number of roots flip): `P(Yb = 1) =
   P(Yb = 0)` by `map_flip_eq`.
6. `M2'` under `do(x)`: for every `s`, `Yb = parR a + Σ_{v ∈ A, obs, ∉ X} η_v + Σ_{A ∩ X} b`
   (telescoping over the `tp`-forest); on the support `parR = gS` (`parR_g`). Involutions:
   `τ'` (flip `a_{r0}` and `b` along `r0`'s chain: flips `gS` and `Yb`, weight ×3 where
   `gS = 1`) and `σ_v` (flip `b` along `v`'s chain: flips `η_v` and `Yb`, weight ×3 where
   `η_v = 1`). Bias lemma by induction: with `ψ_j = Yb + Σ_{i ≥ j} e_i` (`e_0 = gS`,
   `e_i = η_{v_i}`), `ψ_0` is constant on the support, and `σ_j` keeps `ψ_j` and flips `e_j`,
   so `P(ψ_{j+1} = 0) = ¾ P(ψ_j = 0) + ¼ P(ψ_j = 1)`: never `½` if `ψ_j` is not. So
   `P(Yb = 1) ≠ ½` in `M2'`.
7. `¬ Identifiable G α' Uᶜ X Y` (as `not_ident_PM`, with `Yb` in place of `parR`).
Then H5.
Done (v4.71), step 1: `anc_child_in`, `AY`, `tp`, `tp_spec`, `iter_tpY`, `tp_iter_mem`,
`tp_iter_notX`, `tp_iter_obs`, `tp_rank_iter`, `tp_cycle`, `tp_reaches`, `tI`, `tI_rec`,
`sum_tI_Y`. Next: step 2, the product models.
Done (v4.72), step 2: `Val2`, `TC`, `tc_edge`, `bIn`, `kern2`, `MP`, `kern2_apply`, `fstA`,
`etaS`, `kfac2_eq` (factor of `MP` = factor of `M` on `fstA s` · `noise (etaS s v)`),
`joint2_eq`, `etaS_eq`. Next: step 3, equal observed marginals.
Done (v4.73), steps 3 and 4: `phiS_obs`, `phiS2`, `phiS2_invol`, `phiS2_restrict`,
`etaS_phiS2`, `joint2_phiS2`, `marg2_eq` (equal observed marginals) and `pos2`
(positivity of `MP false`). Next: step 5, `M1'` under `do(x)`.
Done (v4.74), step 5: `betaC` (where ψ flips `b`), `betaC_rec`, `betaC_X`, `psi2`,
`psi2_invol`, `psiS_X`, `etaS_psi2`, `kfac_psi2_do`, `joint_psi2`, `Yb`, `sum_phiC_RO`,
`Yb_psi2`, `Yb_half`: under `do(x)` in `MP false`, `P(Yb = 1) = P(Yb = 0)`. Next: step 6.
Done (v4.75), step 6a: `pair_ratio`, `map_fst0`, `map_fst1`, `map_add0`, `map_add1`,
`bias_step` (an involution keeping `f`, flipping `e`, tripling the weight where `e = 1`:
a bias of `f` gives a bias of `f + e`) and `bias_base` (`f` constant on the support).
Next, step 6b: the telescoping identity for `Yb`, the involutions `σ_v` and `τ'`, and the
induction over the observed vertices of `AY` outside `X`.
Done (v4.76), step 6b, part 1: `AO`, `AXo`, `Yb_tele` (for every `s`,
`Yb = parR a + Σ_{AO} η + Σ_{AXo} b`) and `fS_const` (on the support of `do(x)` in
`MP true`, `Yb + gS + Σ_{AO} η` is a constant depending only on `x`). Next: the involutions
`σ_v`, `τ'` and the induction.
Done (v4.77), step 6b, part 2: `tI_X`, `sig` (σ_v), `sig_invol`, `etaS_sig`, `Yb_sig`,
`kfac_sig_ne`, `joint_sig`, `tau2` (τ′), `tau2_invol`, `etaS_tau2`, `Yb_tau2`, `kfac_tau2_ne`,
`joint_tau2`. Next: the induction (`Yb_biased`).
Done (v4.78), step 6 complete: `fS`, `fS_sig`, `fS_tau2`, `Yb_biased`: under `do(x)` in
`MP true`, `P(Yb = 0) ≠ P(Yb = 1)`. Next: step 7, `¬ Identifiable G (Val2 U) Uᶜ X Y`.
Done (v4.79), step 7 and **H4 complete**: `YbY`, `Yb_comp`, `not_ident2`, `hedge_data`
(the construction data exist for every hedge) and
`Hedge.PM.hedge_not_ident_Y : IsHedge G U X Y F F' → (latents are roots) → (X, Y observed) →
X ∩ Y = ∅ → ¬ Identifiable G (Val2 U) Uᶜ X Y`. Next: H5.

**H5: put it together. DONE (v4.80).**
`id_iff : idCheck G U X Y = true ↔ ∀ α, Identifiable G α Uᶜ X Y` (with `hroot`,
`X ∩ U = ∅`, `X ∩ Y = ∅`). `→` is `idCheck_sound` (for every `α`). `←` is the
contrapositive: H2 gives a hedge, H3 and H4 give `¬ Identifiable` for the chosen
`α`.
Done (v4.80): `Hedge.idCheck_iff`, as stated (named `idCheck_iff`; `α : V → Type` with
`∀ v, Nonempty (α v)`; the witness type is `PM.Val2 U`).

**Estimate.** 8–12 rounds of the size of rounds 30–45. Highest risk: the latent
spanning tree (step 1 of H3) and merging tails (H4).

## 3. Scope and limits (what the results do not say)

- Finite DAGs, finite value types, `PMF`. No continuous variables.
- Identification results assume positivity of `P(O)` where stated; the negative
  results are for specific value types (`Bool` mostly), lifted to larger `α` only
  where stated.
- `tian_iff` and `idCheck_iff` assume latents are roots (semi-Markovian
  models). Latents with latent parents are not covered.
- Nested Markov models (phase 3): order invariance of the fixed kernels is proved only
  for laws of latent-DAG models (`fixSeqK_invariant_lat`), not for every nested Markov
  law; `NestedFactorizes` is not yet proved equivalent to `NestedMarkov`. Both are
  phase 3b.
- Counterfactuals: ID\* is proved complete, IDC\* only sound and exact outside stated cases (conjecture
  R_M is open; `docs/results.md`). Transportability and selection bias are not formalised.
- No external expert has reviewed the definitions. Lean guarantees the proofs
  follow from the definitions; that `Identifiable`, `IsHedge`, `doModel` etc.
  mean what the literature means rests on the audits (section 1) and the test
  graphs. An expert review of the definition `Identifiable` (`Identification/Basic`),
  `doModel` (`DoCalculus`) and `Hedge.IsHedge` (`Hedge/Defs`) would be the most
  valuable single check.

## 4. Map of the files (`PearlDoCalculus/`)

**Naming scheme** (step 6 of `docs/history/CLEANUP.md`). Names follow the Lean 4 and Mathlib
conventions: `UpperCamelCase` for types, structures and `Prop`-valued definitions,
`lowerCamelCase` for other definitions, `snake_case` for theorems (with `_of_`,
`notMem` and `_subset`). Namespaces come in two layers. Both hold names that are frozen
by `verification/public_statements.txt`, so they stay side by side:
- *The basic theory* lives under `PearlDoCalculus`: the graphs `PearlDoCalculus.DAG`
  with walks, blocking and d-separation (`DAG.DSeparated`), the models
  `DAG.CausalModel`, assignments (`Assignment`), the layers of the Lauritzen route
  (`Soundness/{Basic, AssignmentCasts, Factorizes, AncestralReduction, Separator}`), the
  small adjustment models (`SimpleConfounderModel`, `FrontDoorModel`, `MediatorModel`)
  and the helpers of `Util/Assignment` and `Util/Marginal`
  (`PearlDoCalculus.DAG.CausalModel`).
- *Every later topic* has one top-level namespace, named after its file or folder:
  `BayesBall`, `Lauritzen`, `DSepSound`, `WalkPath`, `SetSound`, `Counterexample` (files
  of `Soundness/`), `Completeness` (folder `Completeness/`), `DoCalculus`, `Rule3`,
  `Rule3Flag` (the flag model of rule 3), `Adjustment`, `Identification` (folder
  `Identification/`, with one sub-namespace per topic, such as `Identification.CFactor`
  and `Identification.Bow`), `Verma`, `VermaConverse`, `IdAlgo`, `Idc`, `Hedge` (folder `Hedge/`; the
  parity models and everything built on them are in `Hedge.PM`), the examples
  `Examples.DSeparation`, … (folder `Examples/`), `DoCalc` (folder `DoCalc/`),
  `Computable` (folder `Computable/`), `Graphoid` (folder `Graphoid/`) and `ZMod2`. Helpers about Mathlib
  types stay in Mathlib's namespaces (`PMF`, `ENNReal`, `Finset`), so dot notation works.
- *A structure is named as its namespace*, which holds its API, as in Mathlib: the hedge
  families `Identification.HedgeChain`, `HedgeTemplate`, `PathTree`, `LatentTree`,
  `MultiRoot`, `RootPath`, `RootTree` (each with its main theorem `not_identifiable`,
  so `P.not_identifiable`), `Hedge.ParTree`, `SimpleConfounderModel`.

The short notation of the hedge proof (`nxt`, `inc`, `Yb`, `parR`, … as in section 2)
and the per-model names of the hedge families (`gA`, `NA`, `mA`, `φ`, …) are kept; the
glossaries in the module docstrings of `Hedge.lean` and `Identification.lean` explain
them.

- Graph foundations: `DAG` (with the parent facts `DAG.mem_parents` and
  `DAG.parents_subset_of_closed`), `Reachability`, `Walks`, `Blocking`, `DSeparation`.
- Models and d-separation: `CausalModel`, `Soundness` (import-only; `Soundness/{Basic,
  AssignmentCasts, Factorizes, AncestralReduction, Separator}`: the layers of the
  Lauritzen route; `Soundness/{BayesBall, Lauritzen}`: the graph step;
  `Soundness/{DSepSound, WalkPath, SetSound}`: soundness for walks, paths and sets;
  `Soundness/Counterexample`: a false lemma, kept, and the collider tests of d-separation), `Completeness` (import-only; `Completeness/{Chain, SingleRules, SetRules, Rule3ChainCopy, Rule3Iff, Rule3SetIff}`: completeness of d-separation and of
  each rule). The kernel factor `kfac` and its unfolding lemmas `kfac_of_mem`, `kfac_univ`
  are in `Soundness/AncestralReduction`; the lift of a model from a subgraph,
  `Completeness.liftSub`, with `kfac_liftSub` and `kfac_doModel_liftSub`, is in
  `Completeness/SingleRules`.
- Do-calculus: `DoCalculus` (`cutIn`, `doModel`, rule 1), `Rule3`, `Rule3Flag`
  (rule 3 without positivity), `Examples/Rule2`.
- Adjustment: `SimpleConfounder*`, `MediatorAdjustment`, `BackdoorGeneral`,
  `FrontDoor*`, `Adjustment`, `Examples/Backdoor`.
- Identification: `Identification/Basic` (the definition `Identifiable`, back-door,
  front-door, fully observed, `mono_Y`), `Identification/Bow`
  (the bow graph, alone and inside any graph), `Identification/HedgeChain` (hedge chains of any length),
  `Identification/HedgeTemplate` (the hedge template, latent paths with a tree),
  `Identification/LatentTree` (the bottom-up solution of a forest system, `forestSolution`; latent trees, sets `Y`),
  `Identification/RootPathModels` (configurations and models for root paths, rounds 14 and 15 first part),
  `Identification/RootPath` (the proof that root-path configurations are not identifiable, rest of round 15),
  `Identification/RootTree` (the latent path always exists, embedded hedges, rounds 16 and 17),
  `Identification/LatentSplit` (full assignments from observed and latent parts, and how they split: `fill`, `joinBlocks`, `updX`), `Identification/CFactor` (rounds 20 to 23), `Identification/TianIff` (`tian_iff`, round 24), `Identification/CFactorSets` (rounds 25 to 29), `Identification/Identify` (rounds 30 to 32 and 36), `Identification/IdSound` (rounds 33 and 34),
  then `Identification` (import-only)
  `Verma`, `IdAlgo`, `Examples/IdRecursion`, `Idc`, `Hedge`.
- Completeness of ID: `Hedge/Defs` (the definitions `rootsIn`, `CConn`, `IsHedge`),
  `Hedge/FromID` (H2: a failing ID check gives a hedge, `idCheck_false_hedge`),
  `Hedge/Tree` (the forest `nxt` into the roots, the spanning tree `hedge_spanning`,
  incidence on trees `ParTree`, `inc_surj`),
  `Hedge/ParityModels` (the parity models `M1`, `M2` on a hedge: `PM.Data`, `PM.M`,
  their kernel factors, `PM.Good`, `PM.sb_read`),
  `Hedge/ObsEq` (`M1` and `M2` have the same observed distribution: `PM.phiS`,
  `PM.tele`, `PM.marg_eq`),
  `Hedge/Positivity` (the observed distribution of `M1` is positive, `PM.pos_M1`),
  `Hedge/DoGapM1` (under `do(x)` the root parity is a fair coin in `M1`: `nrI`, ψ,
  `PM.parR_half`),
  `Hedge/DoGapM2` (under `do(x)` the root parity is biased 3 : 1 in `M2`:
  `PM.cross_edge`, `PM.parR_three`),
  `Hedge/Roots` (H3: every hedge blocks identification at its observed roots,
  `PM.not_ident_PM`, the construction data `PM.hedge_data`, `PM.hedge_not_ident`),
  `Hedge/Tails` (H4, first part: the tail pointer `tp` from the roots to `Y` and the
  indicators `tI`),
  `Hedge/Product` (H4, second part: the product models `PM.MP`, equal positive observed
  distribution, a fair `Yb` in `MP false`, `PM.Yb_half`),
  `Hedge/ProductBias` (H4, third part: the bias lemma and the induction that `Yb` is
  biased in `MP true`, `PM.Yb_biased`),
  `Hedge/Complete` (H4 at `Y`, `PM.hedge_not_ident_Y`; H5, the completeness theorem
  `idCheck_iff`),
  and `Hedge` itself, which only imports all of these. `Hedge/Witness` is not part of the
  proof: it makes `IsHedge` decidable (`cconn_iff_ccIn`, `isHedge_iff`,
  `instDecidableIsHedge`) and computes the hedge witness of `idcheck`
  (`stuckAt`, `stuckTop`, `block`, `hedgeAt`, `hedgeFrom`, with `stuckAt_stuck`,
  `stuckAt_isSome`, `hedgeFrom_spec`, `hedgeFrom_isSome`; `docs/design-hedge-witness.md`).
  `Hedge/FromID` has the lemma `hedge_of_stuck` that both use. `Hedge/Literal` (phase V,
  unit V3b) is not part of the proof either: SP08's C-forests and hedge as written
  (`confStep`, `IsCForest`, `IsHedgeSP`), the forest of a library hedge (`forestE`, `ch`,
  `isCForest_forestE`, `rootsIn_not_mem_U`), the sets of SP08's forests (`vertsOf`,
  `IsCForest.cconn`), and `isHedgeSP_of_isHedge`, `isHedge_of_isHedgeSP`,
  `isHedgeSP_iff`.
- ADMGs (phase 1, `docs/design-admg.md`): `ADMG/Defs` (the structure `ADMG`, `ADMG.ext`),
  `ADMG/Projection` (`latReach`, the exogenous form `exo`, the latent projection `proj`,
  A1 `proj_exo`), `ADMG/ProjLiteral` (phase V, unit V3b: RERS Definition A.2 with paths,
  `ProjLit.AllFwd`, `StartsBwd`, `EndsFwd`, `LatNonColl`, `revApp`, `isPath_of_allFwd`,
  `exists_dirWalk`, `rtg_of_dirWalk`, `exists_source`, `support_revApp`,
  `latNonColl_revApp`; `LitDir`, `LitBi`, `litDir_iff`, `litBi_iff`, `projLit`,
  `projLit_eq`), `ADMG/Embed` (A4 `exo_embed`: the embedded model `embed` with the value
  types `embedTypes`, built from `needs` and `carry`; `fullJoint_embed`,
  `fullJoint_do_embed`, `marginal_embed`, `marginal_do_embed`,
  `identifiable_exo_of_embed`, `not_identifiable_of_exo`), `ADMG/Represent` (phase 3b,
  item 3, A8 `exo_represent`: response functions `RIn`, `respTypes`, `wrapV`, `wrapR`,
  `emptyArg`, their evaluation `PaClosed`, `evalL`, `evalAll`, `evalAll_eq_iff`, the law
  `respLaw`, `sum_respLaw`, the model `represent`, `kfac_represent_lat`,
  `kfac_represent_obs`, `map_evalAll_eq`, `fullJoint_represent`, `fullJoint_do_represent`,
  `marginal_represent`, `marginal_do_represent`), `ADMG/MSep` (m-separation
  `MSep` by walks, its ball `msep_iff_ball`, `ofDAG` and `dsep_iff_msep_ofDAG`, A3
  `dsep_iff_msep_proj`, `dsep_obs_exo`, `dsepSet_obs_exo`, the canonical DAG `canon`, A2
  `msep_iff_dsep`, `msep_map_iff`, the instance `decMSep`), `ADMG/MSepPath` (phase V,
  unit V3b: `MWalk.append`, `length`, `support`, `IsPath`, `endMark`, `exists_split`,
  `exists_loop`, `MSepPath`, `blockedAux_append`, `descend`, `pass_shortcut`,
  `pass_of_loop`, `not_blocked_shortcut`, `exists_open_path`, `msepPath_iff_msep`),
  `ADMG/Complete` (`dag_ext`,
  `cutIn_exo`, IDENTIFY without fuel `Good`, `identifyN_iff`, `identifyTop_iff`; the
  comparison of `G` with `exo G U` through `LatClosed` and `ObsBelow`,
  `good_exo_of_good`, `good_of_good_exo`, `identifyTop_exo`; A5 `idCheck_exo`, A6
  `idCheck_iff_general`; for IDC `cutOut_exo`, `movedSet_exo`, `idcCheck_exo`,
  `identifiableCond_exo_of_embed`, A7 `idcCheck_iff_general`), `ADMG/Overlap` (phase 2,
  overlapping queries: `marginal_doModel_sdiff`, `identifiable_sdiff_iff`,
  `idCheck_sdiff`, `idCheck_iff_overlap`; `CondOn`, `identifiableCond_congr`,
  `movable_of_mem_X`, `moveRound_sdiff`, `movedSet_sdiff`, `idcCheck_sdiff_X`, `idcCheckN`,
  `idcCheckN_iff`, `idcCheckN_eq`, `idcCheck_iff_overlapXW`), `ADMG/MSepComplete` (phase 2,
  completeness of m-separation: `obsSet_singleton`, `msepSet_proj_iff_dsepSet`,
  `msepSet_proj_iff`, `condIndep_of_msepSet_proj`, `msepSet_singleton`,
  `msepSet_iff_dsepSet`, `msepSet_iff`), `ADMG/Diagram` (phase V, after the V4 review:
  identification depends only on the latent projection; `idCheckF_congr`, the lift
  `liftModel` with `fullJoint_liftModel`, `marginal_liftModel`, `doModel_liftModel`;
  `Isolated`, the merged graph `mergeDAG` with its rank `mergeRank` (`mergeK`, `mergeM`,
  `UsedBy₂`, `mergeRank_mono`), `latReach_step`, `latReach_eq_empty`, `rtg_of_merge`,
  `latReach_merge`, `proj_merge_dir`, `proj_merge_bi`, `idCheck_eq_of_proj`,
  `effect_eq_of_proj`), `ADMG/DiagramUnion` (phase V, unit 1b after the V4 review: the
  same for separate latent types; the fixing check under a renaming of the vertices
  `reachSet_map`, `fixG_map_dir`, `fixG_map_bi`, `fixable_map`, `validSeq_map`,
  `reachable_map`, `idCheckF_map`; the graph along an injective map `liftDAG` with
  `edge_liftDAG`, `isolated_liftDAG`, `latReach_liftDAG`, `mem_latReach_liftDAG`,
  `bi_liftDAG`; the model `liftModelF` with `pushAt`, `pushA`, `pullA`,
  `fullJoint_eq_map_pushA`, `kerAt`, `fullJoint_liftModelF`, `fullJoint_do_liftModelF`,
  `map_pushA_marginal`, `marginal_liftModelF`, `marginal_do_liftModelF`; on `O ⊕ L`
  `latents`, `compl_latents`, `obsEquiv`, `asg`, `exists_asg`, `joinAt`, `eqv₁`, `eqv₂`,
  `sumPick`; `effect_eq_of_proj_sum`), `VermaConverse` (phase 2, the converse of the
  Verma constraint: `vG'`, `Implied`, `dsepB_pairs`, `implied_pair_iff`, `vG'_sep`,
  `implied_pair`, `implied_dsep`; `vermaL`, `vermaF_eq_vermaL`, `vG'_identify`,
  `vermaL_eq_Q`, the model `M'` with `coin`, `dKernel`, `qd`, `kfac_M'`, `M'_pos`, `Q_M'`,
  `bSet`, `vermaSum_M'`; the check `M0`, `vermaSum_M0`; `aF`, `aT`, `vermaSum_M'_ne`,
  `M'_condIndep`, `M'_not_vG`, `verma_converse_bool`; for a latent of any type `castE`,
  `castE_symm_apply`, `map_equiv_apply`, `map_restrict_castE`, `vermaL_castE`, `castE_updX`,
  `vermaSum_castE`, `vα`, `vα_obs`, `obsLaw`, and the main result `verma_converse`).
  Folder `Nested/` (phase 3, nested Markov models, `docs/design-phase3.md`): `Fixing`
  (fixing on graphs: `fixG`, `fixG_fixG`, `fixG_empty`, `fixG_self`; `desc`, `dis`,
  `paSet`, `mb` with `mem_desc`, `mem_dis`, `dis_eq_of_mem`, `eq_of_mem_desc_rank`;
  `Fixable`, `fixable_iff`, `fixable_mono`, `exists_fixable`, `fixable_of_noBi`;
  `ValidSeq`, `validSeq_nodup`, `validSeq_append`, `Reachable`, `Intrinsic`), `Reach`
  (greedy reachability: `validSeq_of_fixable`, `exists_validSeq_of_progress`, `fixRound`,
  `reachCheck`, `reachCheck_iff`, the instances deciding `Reachable` and `Intrinsic`;
  `dis_fixG_compl`, `intrinsic_of_district`; the ID check through fixing: `upOut`,
  `ystar`, `districtsIn`, `idCheckF`, `idCheckF_iff_reachable`), `Kernel` (kernels:
  `Kern`, `setOn`, `sumOut`, `margK`, `fixK`, `fixSeqK`, `fixSeqK_append`, `FunOf`,
  `KIndep`; `sumOut_setOn`, `sumOut_congr`, `sumOut_empty`, `sumOut_union`,
  `sumOut_mul_const`, `sumOut_div_const`, `sumOut_ne_zero`, `sumOut_le_of_subset`,
  `sumOut_setOn_of_invariant`, `sumOut_pmf_univ`,
  `sumOut_pmf_le_one`, `margK_of_compl_subset`, `margK_setOn`, `fixK_ne_zero`,
  `fixK_ne_top`, `funOf_empty_iff`), `Verma` (namespace `Nested.Verma`: the Verma ADMG `vA`
  with `va`…`vd`, `mb_a`, `mb_c`, `mb_b`, `kAC`, `fix_a`, `fix_ac`, `fix_acb`; the law
  `xorLaw` with `xorW`, `sumOut_xorLaw`, `fix_ac_x0`, `fix_ca_x0`, `fix_order_matters`;
  `sumOut_d_fix_acb`, `valid_acb`; `obsPMF`, `obsPMF_apply`, `coe_obsPMF`, `kAC_obsPMF`,
  `fix_acb_vermaL`, `verma_nested_iff`, `verma_nested`, `verma_of_nestedMarkov`,
  `nested_converse`),
  `Tian` (fixing and c-factors, root latents: `obsα`, `toObs`, `obsK`, `latClose` with
  `mem_latClose_obs`, `mem_latClose_lat`, `latClose_mono`, `isLatClosed_latClose`,
  `latClose_block`, `latClose_anc`, `latClose_inter_eq`, `latClose_inter_compl_eq`;
  `mem_latReach_of_root`, `proj_dir`, `proj_bi`; `obsEquiv`, `toObs_setOn`,
  `sumOut_toObs`; `Q_ne_zero`, `Q_toObs_setOn`, `sumOut_Q_marg`, `sumOut_Q_le_one`,
  `Q_latClose_split`, `obsK_eq_Q`; the step `fixK_Q`), `TianSeq` (along sequences:
  `fixSet`, `fixSet_of_reachable`, `DependsOn`, `NestedFactorizes`; `fixSeqK_Q`,
  `fixSeqK_eq_Q`, `fixSeqK_invariant_lat`; `mem_map_subtype`, `map_subtype_subset`,
  `do_eq_Q_aux`, `do_eq_Q`, `fixSeqK_eq_do`; `dis_eq_of_inter`, `dis_bi_closed`,
  `dis_subset_compl`, `Q_districts`; `fixSet_lat`, `fixSet_factor_lat`,
  `nestedFactorizes_lat`), `IdCheck` (the ID check through fixing: `GoodF`, `BiConn`,
  `notMem_of_mem_desc_fixG`, `first_fixable`, `reachable_iff_goodF`; `cutIn_edge`,
  `good_of_goodF`, `obsPart`, `mem_obsPart`, `goodF_of_good`, `identifyTop_latClose`;
  `notMem_of_mem_ystar`, `mem_ancIn_cut_iff`, `ccIn_cut_eq`, `biConn_dis`,
  `idCheck_eq_idCheckF`, `idCheckF_iff`), `Markov` (the global nested Markov property:
  `augW`, `augW_dir`, `augW_bi`, `KGlobalMarkov`, `NestedMarkov`; `sumOut_eq_of_dependsOn`,
  `funOf_of_dependsOn`, `kIndep_of_dependsOn`; laws read through `toObs`:
  `map_restrict_eq_tsum`, `margK_toObs`), `MarkovLat` (laws of latent DAGs are nested
  Markov: `msep_symm`, `ballFrom`, `pass_false`, `ballFrom_of_free`, `hub_source`,
  `hub_connect`, `augW_split`, `msep_of_augW`; `fixG_proj`, `obsSet_map`; `softDo`,
  `kfac_softDo`, `Q_softDo_self`, `softDo_marginal_aux`, `softDo_marginal`, `obsMarg`,
  `obsMarg_ne_zero`, `softDo_pos`, `map_restrict_eq_tsum'`, `marginal_softDo_eq`;
  `funOf_lat`, `nestedMarkov_lat`), `CondIndep` (phase 3b, `docs/design-phase3b.md`, item
  4: `KIndep ∅` is conditional independence: `mass_eq_margK`, `kIndep_empty_iff_cross`,
  `kIndep_empty_iff`, `augW_empty`; `margK_obsK`, `obsK_eq_pmf`, `kIndep_obsK_iff`,
  `condIndep_of_nestedMarkov`, `condIndep_of_msep_lat`), `KernelCalc` (phase 3b, item 1,
  step A: `PosKern`, `condK`; `DependsOn.setOn`, `margK_congr`, `dependsOn_margK`,
  `sumOut_margK`, `margK_ne_zero`, `margK_le_one`, `sumOut_condK`; `cross_of_funOf`,
  `cross_of_kIndep`, `cross_of_cross`, `dependsOn_condK_of_kIndep`; `notMem_mb_of_fixable`,
  `fixK_mul_condK`, `fixK_eq_div`, `sumOut_fixK`, `margK_fixK`, `posKern_fixK`; the chain
  rule along lists: `preL`, `chainK`, `prod_chainK`, `prod_chainK_eq`, `sumOut_chainK`,
  `sumOut_prod_suffix`), `LocalSep` (phase 3b, item 1, step B: `IsAncestral`, `IsTopo`,
  `mem_of_reaches`, `dir_irrefl'`, `not_dir_of_mem_desc`; the ball in a district
  `msepSet_of_inv`, `msep_of_district`; `local_msep`, `swap_msep`; `dis_fixG_eq`,
  `dis_fixG_insert`, `eq_of_mem_dis_desc`, `notMem_paSet_dis`, `disjoint_mb_desc`, `ndSet`,
  `isAncestral_ndSet`, `not_dir_ndSet`, `mb_compl_desc`, `nd_msep`, `insert_mb_erase`,
  `mb_insert_subset`; `exists_topo`, `exists_friendly`, `preL_subset_preL`,
  `mem_preL_of_dir`, `not_dir_preL`, `isAncestral_preL`), `DistFactor` (phase 3b, item 1,
  step C, and item 2's first direction: `distK`, `NestedFactorizesK`, `GoodL`,
  `posKern_fixSeqK`, `posKern_pmf`, `prod_districtsIn`, `prod_distK`, `chainK_eq_mb`,
  `dependsOn_distK`, `sumOut_distK`; order independence `prod_swap`, `GoodL.swap`,
  `bubble`, `prod_chainK_order`, `distK_order`; `exists_distFactors`,
  `nestedFactorizesK_of_nestedMarkov`, `nestedFactorizes_of_nestedMarkov`), `Permute`
  (phase 3b, item 1, steps D and E: `condK_eq_of_kIndep`, `notMem_of_mem_desc_fixG`,
  `chainK_friendly`, `divisor_eq_distK`, `sumOut_prod_chainK_sub`, `preL_mid`,
  `friendly_erase`, `chainK_fixK`, `divisor_other`, `divisor_same`, `condK_pair`,
  `div_div_of_ne`, `fixK_comm`), `Invariance` (phase 3b, item 1, step F:
  `NestedMarkovFrom`, `nestedMarkovFrom_empty`, `NestedMarkovFrom.markov`, `.fixK`,
  `.fixSeqK`; `swap_fix`, `bubble_fix`, `fixSeqK_invariant_from`, `fixSeqK_invariant`,
  `fixSet_eq`; `distK_fixK`, `fixRest`, `fixSet_factor`), `Separator` (phase 3b, item 2,
  second direction: `ballArr`, `MAdj`, `famClosure`, `mem_famClosure`, `ballFrom_desc`,
  `ballFrom_anc`, `no_ball`, `ballArr_anc`, `leave_any`, `leave_arrow`, `ballArr_hyper`,
  `famClosure_disjoint`, `famClosure_closed`, `subset_famClosure`; `dependsOn_sumOut`,
  `sumOut_const_mul`, `funOf_of_split`; `TopFactor`, `FactorFrom`,
  `factorFrom_of_nestedFactorizes`, `FactorFrom.top`, `.fixK`, `.fixSeqK`,
  `fixable_of_childless`, `fixK_childless`, `margin_seq`; `funOf_of_msep`,
  `nestedMarkov_of_nestedFactorizes`, `nestedMarkov_iff_nestedFactorizes`,
  `nestedFactorizes_iff_K`), `General` (phase 3b, item 3: relabelling `relab`,
  `relab_setOn`, `sumOut_relab`, `margK_relab`, `fixK_relab`, `fixSeqK_relab`,
  `funOf_of_relab`, `kIndep_of_relab`, `nestedMarkov_of_relab`; `nonempty_of_model`,
  `respObsEquiv`, `map_wrapR_apply`, `obsK_represent`, `marginal_represent_pos`;
  `nestedMarkov_general`, `fixSeqK_eq_do_general`, `idCheck_eq_idCheckF_general`).
- Completeness of the do-calculus (`docs/design-docalc-completeness.md`):
  `DoCalc/Expr` (the expressions `Expr` with `query`, `DoFree`, `vars`, `free`,
  `WellFormed`; their value `eval` in a causal model, with `doProb`, `valuesOn`,
  `updateOn`), `DoCalc/Positivity` (positive observed marginal gives positive
  interventional marginals, `doModel_marginal_ne_zero`; so every `prob` term over
  observed variables is positive and finite, `eval_prob_ne_zero`, `eval_prob_ne_top`;
  the safe divisors `Expr.Positive`, `eval_positive`),
  `DoCalc/Sum` (sums over the empty set, over a disjoint union, and swapped sums:
  `tsum_updateOn_union`, `tsum_updateOn_comm`, `eval_sum_union`, `eval_sum_comm`),
  `DoCalc/Derives` (the derivations `Derives G U e₁ e₂`: equality steps, rules 1–3, and
  the fixed probability steps of the design note), `DoCalc/Rules` (rules 1–3 for
  `prob` terms, `eval_rule1`, `eval_rule2`, `eval_rule3`, from `rule1`, `rule2`,
  `rule3_general` by dividing by positive denominators), `DoCalc/Soundness`
  (`derives_sound`; the consequence `identifiable_of_derives`), `DoCalc/NonAncestors`
  (small derived steps `Derives.of_eq`, `Derives.mul_one`, `Derives.marg_superset`; rule 3
  for non-ancestors, `Derives.rule3_nonanc`, `Derives.query_rule3_nonanc`, with the graph
  lemma `dsepSet_rule3_nonanc`), `DoCalc/OuterFrame` (the effect as a sum over an
  ancestral set, `Derives.query_ancestral`; for a set closed under parents in `G_{X̄}`,
  `Derives.query_ancestral_closed`, and for the set of the ID check, `Derives.query_ancIn`),
  `DoCalc/AncStep` (the c-factor `qExpr U T` as an expression, its base case `qExpr_univ`,
  and the `anc` step of IDENTIFY, `Derives.anc_step`; the latents must be roots),
  `DoCalc/MaxVertexGraph` (a vertex of maximal rank has no child, `exists_childless`; it is
  not an ancestor in `G_{X̄}`, `disjoint_ancestors_childless`; the d-separation for rule 2
  in the block step, `open_walk_block`, `dsepSet_rule2_block`), `DoCalc/MaxVertex`
  (`P(∅ | Z, do X) = 1`, `Derives.prob_empty`, `Derives.qExpr_of_empty`; the two splits of
  Tian's recursion, `Derives.qExpr_split`, `Derives.qExpr_inter_split`, and the factor as
  a ratio, `Derives.prob_split_ratio`), `DoCalc/Factorization` (c-component factorization
  as a derivation, `Derives.qExpr_factor`; into a list of blocks, with the product
  `prodExpr`, `Derives.qExpr_factor_list`), `DoCalc/Subst` (expressions over one term,
  `Expr.OnlyProb`; replacing every `prob` term, `Expr.substProb`; the substitution lemma
  `Derives.substProb`; what is kept: `Expr.onlyProb_substProb`,
  `Expr.vars_substProb_subset`, `Expr.OnlyProb.doFree`, `Expr.OnlyProb.positive`),
  `DoCalc/BlockStep` (removing a vertex without children is an `anc` step,
  `Derives.qExpr_erase`; the `block` step of IDENTIFY, `Derives.block_step`),
  `DoCalc/Components` (the c-components `C_y` of the ID check: `disjoint_ccIn_cutIn`,
  `ccIn_cutIn_eq`, `ccIn_cutIn_eq_ccomp`, `ccIn_closed_in`, `ccIn_eq_or_disjoint`,
  `qExpr_inter_ccIn`, `identifyDerives_of_idCheck`; the factorization of `Q[D]`,
  `Derives.qExpr_factor_ccIn`), `DoCalc/Identify` (a run of IDENTIFY as one derivation,
  `Derives.of_identifyDerives`; from `V`, without `do`, `Derives.of_identifyDerives_univ`),
  `DoCalc/Products` (products over a list: congruence `Derives.prodExpr_map`; what is kept,
  `doFree_prodExpr`, `vars_prodExpr_subset`, `Expr.vars_sum_subset`; one derivation per
  factor, `Derives.exists_prodExpr`), `DoCalc/Complete` (the completeness of the
  do-calculus for identification, `docalc_complete`), `DoCalc/Triangle` (the ID check,
  identifiability and derivability are equivalent, `docalc_triangle` as a `List.TFAE` and
  `docalc_triangle_iff` as two equivalences).
- Conditional effects, the IDC algorithm (`docs/design-idc.md`): `Idc` (the
  definition `IdentifiableCond` and one step of IDC, `idc_sound`), `Idc/Check` (the
  single moves `Movable`, `Move`, `Reachable`; one round `moveRound`, the moved set
  `movedSet` with `movedSet_subset` and `moveRound_movedSet`, and the check `idcCheck`),
  `Idc/Maximal` (the order of the moves does not matter: `Movable.after_move`,
  `movable_mono`, `Reachable.eq_sdiff`, `Reachable.subset_movedSet`,
  `reachable_movedSet`, `not_movable_movedSet`), `Idc/Sound` (the moves as one
  derivation, `derives_of_reachable`, `derives_moved`; a conditional as a ratio,
  `derives_ratio`, `derives_frame`; equal values give `IdentifiableCond`,
  `identifiableCond_of_eval`; the soundness of the check, `idcCheck_sound`),
  `Idc/Derivation` (the check gives a derivation, `idcCheck_derives`; a derivation gives
  conditional identifiability, `identifiableCond_of_derives`; both,
  `idcCheck_derives_identifiableCond`), `Idc/CaseOne` (completeness of IDC, case 1: back
  from `IdentifiableCond` to values, `eval_eq_of_identifiableCond`; the joint from the
  conditional and the condition, `identifiable_union`; `idc_only_if_case1`), `Idc/Brook`
  (Brook's lemma in block form, with no causal content: `cross_trans`, `cross_chain`,
  `fiberMass`, `eq_of_cross`), `Idc/ReadUniform` (Lemma U, in the namespace `Hedge.PM`:
  the general shift `gsh`, `gsh2` with `sbV_gsh`, `joint_gsh_do`, `betaΦ_rec`,
  `joint2_gsh_do`; the tree solve `incT`, `exists_incT`; the read values `readS`,
  `read_uniform`, `read_law_eq`), `Idc/SwitchSite` (the read nodes `RW` and read parts
  `rdW` of `W`, `fiberMass_marginal`, and the switch site `switch_site`), `Idc/BitNet`
  (independent bits `prodW`, independence `sum_prodW_mul`, sums of bits `psum`,
  `bias_psum`; 2×2 determinants `det2`, `det2_mul`, the trek `trek_sum`, `det2_trek`; bit
  networks `BitSpec`, `BN`, the noise map `nmap`, `joint_BN`, `nmap_bijective`,
  `tsum_nmap`, `joint_do_BN`), `Idc/BackdoorPath` (walks as positions `wv`, `wd`,
  `wv_inj`, openness by position `open_pos`, directed chains `exists_dpath`,
  `exists_chain`; the back-door path `BPath`, `exists_bpath`), `Idc/PathChannel` (the path
  channel `chanSpec` with its roles `πc`, `cc`; treks `srcL`, `left`, `fT`; the bits as
  sums of noise terms `bit_end`, `bit_left`, `bit_coll`, `bit_chain`; the forms `πs`,
  `chS`, `oη` and the coordinates they read), `Idc/LemmaP` (the observation of a collider
  `bit_obs`, the event on `W`, `W_event`; one trek at a time, `BPath.Me`,
  `BPath.det_Me`; Lemma P, `lemmaP`), `Idc/Switch` (the switched model `Msw`; its joint
  weight `joint_Msw`, `joint_do_Msw`; pairs `swE`, `tsum_swE`; events `event_Msw`; the
  observed law `marg_Msw`, `marg_Msw_eq`, positivity `marg_Msw_ne_zero`), `Idc/CaseTwo`
  (completeness of IDC, case 2: the switch is not noticed, `Hedge.PM.kfac_MP_shift`; the
  positive channel `joint_BN_ne_zero`; the Möbius map `mobius`; summing over `Y`,
  `tsum_doProb_Y`, `cross_event`; the event through the switch `event_split`; the value
  types `CVal`; `idc_only_if_case2`), `Idc/Complete` (case 1 for `CVal`, `trivSpec`,
  `idc_only_if_case1_CVal`; the moved set, `identifiableCond_moved`; completeness
  `idc_only_if`; `idcCheck_iff`; the triangle `idc_triangle`), `Idc/Ratio` (phase V, unit
  V3b: `cond_subset`, `marginal_le_restrict`, `mul_eq_mul_iff_div`,
  `IdentifiableCondRatio`, `identifiableCond_iff_ratio`).
- The checks, computed (`docs/design-computable.md`): `Computable/Reach` (the states a
  decidable relation reaches from a finite set, `reachSet`, `mem_reachSet`; the ancestors
  `ancSet`), `Computable/DSep` (the converse of Bayes-ball,
  `bbReachable_of_not_blockedAux`, `dSeparated_iff_not_bbReachable`; the search from the
  neighbours of `x`, `startSet`, `dSeparated_iff_ball`; the computed checks `dsepB`,
  `dsepSetB` with `dsepB_iff`, `dsepSetB_iff`, and the `Decidable` instances),
  `Computable/Idc` (the IDC check with the computed instance, `decMovable`, `moveRoundC`,
  `movedSetC`, `idcCheckC`; `idcCheckC_eq`, `idcCheckC_iff`, `idcCheckC_triangle`; `#guard`
  runs on `IdAlgo.idG` and the bow).
- Conditional independence as a graphoid (`docs/design-graphoid.md`): `Graphoid/CondIndep`
  (`CondIndep` for a joint law, `marg`, `condIndep_fullJoint`; the mass form `mass`,
  `Agree`, `upd`, `condIndep_iff_mass`, `mass_mono`, `mass_congr`, `mass_sum`),
  `Graphoid/Axioms` (`condIndep_symm`, `condIndep_decomp`, `condIndep_weakUnion`,
  `condIndep_contraction`), `Graphoid/Intersection` (`condIndep_intersection`; the three
  equal bits `equalBits`, `equalBits_not_positive`,
  `intersection_fails_without_positivity`), `Graphoid/DSep` (d-separation: `dsep_decomp`,
  `dsep_composition`; by transfer `dsep_symm`, `dsep_weakUnion`, `dsep_contraction`, with
  `condIndep_of_dsep`, `dsep_of_condIndep`; the cut at the first vertex in a set,
  `exists_first_open`, and `dsep_intersection`).
- The identifying formula (`docs/design-formula.md`): `Formula/Block` (the childless
  vertex `childless`, `childless_some`, `childless_none`; the block step `blockN`,
  `blockExpr`, `blockN_spec`, `blockExpr_spec`; a run of IDENTIFY `identN`, `identN_spec`;
  from `V`, `topExpr`, `topExpr_spec`, `topExpr_doFree`), `Formula/Effect` (the list of
  c-components `components`, `components_spec`; `effectSet`, `effectComponents`; the
  formula `idFormula`, `idFormula_derives`), `Formula/Conditional` (the formula for a
  conditional effect `idcFormula`, `idcFormula_derives`), `Formula/Simplify` (the
  simplification by proved steps, `docs/design-simplify.md`: the steps at one node
  `probNode`, `sumNode`, `divNode`, `mulNode`, `insertSum`, `pushSum`, `sumPush`,
  `cancelNode`, with their `_derives`, `_doFree` and `_vars` lemmas; `isPositive`,
  `positive_of_isPositive`; `simplify`, `simplify_derives`, `simplify_doFree`,
  `simplify_vars`; `idFormulaS`, `idFormulaS_derives`, `idcFormulaS`,
  `idcFormulaS_derives`; the derived step `DoCalc.Derives.div_one`; the Boolean equality
  `DoCalc.Expr.beq`, `DoCalc.Expr.beq_iff_eq`, and the instance
  `DecidableEq (DoCalc.Expr V)`), `Formula/Print` (display only,
  not verified: the text `render`, with `renderAux`, `setText`, `primes`, `parenAtom`;
  the Lean term `toLean`, with `setLit`; the equation `renderEquation`; the textbook
  style `renderTextbook`, `renderEquationTextbook`, with `textbookAux`, `setTextFirst`,
  `sumSign`, `parenDiv`; `#guard` checks).
- Examples: `Examples/*`, sanity checks on small graphs where the answer is known, so
  that a definition proved correct about the wrong thing is caught. `Examples/DSeparation`
  (the chain `0 → 1 → 2`; `CondIndep` can fail), `Examples/Rule2` (rule 2 needs its
  condition and is not vacuous), `Examples/Backdoor` (the back-door formula is not
  vacuous), `Examples/IdRecursion` (an effect that needs the recursion of IDENTIFY),
  `Examples/Computable` (the ID and IDC checks by `decide` on the bow, the front-door
  graph `fdG` and Example C `exC`, with the consequences for identifiability),
  `Examples/Formula` (namespace `Examples.FormulaExamples`: the computed formula on the
  front-door graph and the back-door graph `bdG` evaluates to the textbook formula, and
  simplified it is the textbook formula, `fd_simplified`, `bd_simplified`),
  `Examples/HedgeWitness` (hedges and witnesses checked by `decide`: the bow, the chain
  `chainG` with two latents, Example C, and none on the front-door graph),
  `Examples/ADMG` (namespace `Examples.ADMGExamples`: the exogenous form and the
  projection of a latent chain, what its vertices carry in the embedded model of A4,
  d-separation against m-separation on three graphs (S-3), the ID check on `G` and on
  `exo G U` (S-4) with A6 and A7 on the latent chain, `exo G U = G` on graphs with root
  latents, and the S-3 separations as independences and dependences of models through the
  completeness of m-separation, with the ADMGs `bowA` and `arcA`), `Examples/Overlap` (the IDC check on overlapping queries on `ovG`, and the ID
  check with `Y` and `Y \ X`, and `idcCheck_overlap_incomplete`), `Examples/Diagram`
  (namespace `Examples.DiagramExamples`: two latent DAGs `fd₁`, `fd₂` with the front-door
  diagram, the hypotheses of `ADMG.effect_eq_of_proj` by `decide`, and `fd_effect_eq`;
  `fdu₁` on `Fin 3 ⊕ Unit` and `fdu₂` on `Fin 3 ⊕ Fin 2` with the hypotheses of
  `ADMG.effect_eq_of_proj_sum` and `fdu_effect_eq`),
  `Examples/Nested`
  (fixing on the Verma ADMG, the bow, the front door, the source's `two_fix` and a chain,
  by `decide`), `Examples/Nested3b` (the sanity theorems of phase 3b: `verma_a_c_b`; the crossed graph
  `cross`, `cross_facts`, `cross_no_common_order`; `twoFix_invariant_nested`; the latent
  chain `chainLat_not_root`, `chainLat_exoParents_y`, `chainLat_nestedMarkov`),
  `Examples/Ctf` (the sanity theorems of phase 4: the models `mA`, `mB` on `twoG`,
  `toCM_mA_eq_mB`, `prob_mA_pns`, `prob_mB_pns_ne_zero`, `kernels_not_determine`; G1's
  graph `g1G` and `g1_ancCut`; `pns_check`, `ett_check`, `ett_identifiable`,
  `bowG`, `bow_ett_check`, `bow_eff_check`). No
  other module imports them, except that `Examples/Rule2` uses the graph
  `Examples.DSeparation.edgeG`.
- Counterfactuals (phase 4, `docs/design-phase4.md`): `Ctf/Model` (unit M1: the
  structural model `SCM` with response functions `PaVal`, `Resp`, units `Profile`,
  interventions `Interv`, the potential response `eval` with `eval_of_some` and
  `eval_of_none`, events `Atom`, `weight`, `Holds`, `prob`; the kernels `SCM.toCM` and
  `toCM_kernel`, the independent coupling `indepLaw`, `sum_indepLaw`, `ofCM`, `cm_ext`,
  `toCM_ofCM`; one world: `ofAssign`, `world`, `evalAll`, `argOf`, `evalAll_eq_iff`,
  `sum_evalAll`, `holds_world_iff`, `prob_world`), `Ctf/Axioms` (unit M3: `noInt`,
  `Interv.union`, `effectiveness`, `eval_eq_of_agrees`, `composition_single`,
  `composition`, `consistency`, `eval_local`, `exclusion`, `below_closed`,
  `reversibility`; `prob_congr`, `prob_cons_of_eq`, `prob_cons_of_ne`, `obs`,
  `holds_obs_iff`, `prob_consistency`, `prob_append_le`, `prob_append_comm`,
  `prob_two_worlds_le`), `Ctf/Ancestral` (unit M4: `eval_local_cut`, `Interv.dom`,
  `ancCut`, `mem_ancCut_self`, `ancCut_closed`, `minimize`, `eval_minimize`,
  `minimize_self`, `parVal`, `eval_eq_parVal`, `doPa`, `eval_doPa`, `eval_eq_doPa`,
  `prob_eq_sum`), `Ctf/Factor` (unit M5a: `pr`, `prob_eq_pr`, `pr_congr`, `pr_eq_sum`,
  `sum_weight`, `pr_eq_sum_fun`, `DependsOn`, `mixP`, `weight_mixP`, `pr_and_of_disjoint`,
  `pr_forall_eq_prod`, `eval_root`, `doObsPa`, `ofSet`, `eval_world_eq_factor`,
  `factor_iff_world`, `pr_factor_eq_marginal`, `latPa`, `dependsOn_factor`), `Ctf/Query`
  (unit M5b: `SInterv`, `SAtom`, `SQuery`, `Interp`, `instSub`, `SQuery.inst`,
  `SQuery.Observed`, `ObsSub`, `AgreeStar`, `CtfIdentifiable`, `holds_inst_iff`,
  `minimize_instSub`, `eval_instSub_minimize`, `ancCut_least`, `ancCut_inter`,
  `minimize_minimize`, `minimize_idem`, `SCM.nonempty`), `Ctf/Check` (unit M5b: `qvars`,
  `cstW`, `veqW`, `slotW`, `keyW`, `keyEqN`, `kTop`, `vars`, `verts`, `comp`, `comps`,
  `def6`, `zeroQ`, `ctfCheck`, `vars_closed`, `comps_disjoint`, `keyEqN_sound`, `Good`,
  `zOf`, `pstar`, `ctfVal`, `event_iff`, `prob_eq_ctfVal`, `prob_zero_of_zeroQ`,
  `ctfCheck_sound`), `Ctf/Noise` (phase V, unit V3b: `NoiseSCM`, `NoiseSCM.solve`,
  `NoiseSCM.prob`, `profileOf`, `toSCM`, `solve_eq_eval`, `sum_profileOf`, `prob_eq`,
  `ofSCM`, `prob_ofSCM`), `Ctf/Pattern` (phase V, unit V3b: relabelling `invR`,
  `relabelI`, `relabelAtom`, `relabelA`, `conjR`, `conjP`, `eval_conjP`, `SCM.relabel`,
  `prob_relabel`, `agreeStar_relabel`, `pos_relabel`; `CtfIdentifiableVal`,
  `ctfIdentifiable_iff_forall_val`, `ctfIdentifiableVal_relabel_iff`; `code`, `symOf`,
  `decode`, `interpBack`, `relabelOf`, `inst_eq_relabel`, `ctfIdentifiable_symOf_iff`),
  `Ctf/Names` (unit M7a: `KeyFn`, `KLe`, `cstW_iff`, `veqW_iff`,
  `keyW_congr`, `keyEqN_mono`, `ht`, `keyEqN_stable`, `keyW_kTop`, `le_kTop`, `kTop_refl`,
  `KSymm`, `keyEqN_symm`, `KTrans`, `cstW_transfer`, `cstW_unique`, `keyEqN_trans`, `labs`,
  `Name`, `nameOf`, `slotName`, `nameOf_congr`, `nameOf_eq_inl`, `nameOf_ne_none`,
  `slotW_of_slotName`, `slotVarW_of_slotName`, `nameOf_eq_of_slots`, `nameOf_qvars`,
  `slotName_ne_none`), `Ctf/SeedModel` (unit M7b: `seedSCM`, `unitOf`, `pr_seedSCM`,
  `le_pr_seedSCM`, `pr_ge_of_resp_ge`, `pr_le_of_resp_ge`, `argY`,
  `holds_world_iff_resp`, `marginal_eq_prob_world`, `marginal_eq_doModel_empty`),
  `Ctf/Inconsistent` (unit M7b: `Val`, `Chain`, `Chain.base`, `Chain.resp`, `Chain.mu`,
  `Chain.model`, `Chain.flipE`, `Chain.cond_flipS`, `Chain.cond_of_first`, `Chain.agree`,
  `Chain.marginal_ne_zero`, `Chain.pr_ge`, `Chain.pr_le`, `Chain.sg`, `Chain.sbit_eq_sg`,
  `Chain.c_eq_true_of_sg`, `Chain.sg_ones`), `Ctf/ChainOf` (unit M8: `PathN`,
  `exists_inj_path`, `LatAdj`, `reach_of_comp`, `sN`, `tab`, `tab_eq`, `tab_none`,
  `bad_of_def6`, `exists_chain`), `Ctf/Complete` (unit M8: `nameVal`, `iota`, `Named`,
  `named_or_junk`, `parents_named`, `sg_of_named`, `named_of_holds`, `sg_of_holds`,
  `named_of_sg`, `holds_of_sg`, `prob_model0_false`, `prob_model0_true_ge`,
  `exists_delta`, `ctfCheck_complete`, `ctfCheck_iff`), `Ctf/Transfer` (unit M2: `mapI`,
  `Sim`, `liftM`, `pr_liftM`, `holds_lift_inst`, `holds_lift_world`, `agree_liftM`,
  `marginal_liftM_ne_zero`, `ctfIdentifiable_of_sim`), `Ctf/Exo` (unit M2: `eA8`,
  `liftA8`, `evalL_eq_eval`, `simA8`, `eA4`, `liftA4`, `eval_liftA4`, `simA4`,
  `ctfIdentifiable_of_exo`, `ctfIdentifiable_exo_of`, `ctfCheck_iff_exo`), `Ctf/Graph`
  (unit M6, the counterfactual graph: `cgClass`, `cgNodes`, `cgKnown`, `cgPar`, `Cg`,
  `makeCg`, `makeCg_eq_none_iff`, `cgClass_eq_iff`, `makeCg_merge`, `makeCg_known`,
  `prob_eq_zero_of_inconsistent`), `Examples/CtfGraph` (make-cg on T22's running example,
  the w-graph and an INCONSISTENT query, by `decide`), `Ctf/IdStar` (unit M10, ID\*
  repaired: `CgVal`, `pval`, `cgEq`, `line8`, `IdStarOut`, `idStar`, `cgKnown_eq_some_iff`,
  `line8_eq_def6`, `idStar_eq`, `idStar_iff`, `idStar_iff_exo`, `prob_of_idStar_zero`,
  `prob_of_idStar_prod`, `CgWitness`, `not_identifiable_iff_cgWitness`, `lit8Fail`,
  `lit6IllFormed`), `Examples/CtfIdStar` (the witnesses of G1 and G2: `g1_witness`,
  `g2_witness`; the w-graph against the printed line 8: `pns_lit8`,
  `pns_not_identifiable`), `Ctf/Twin` (unit M9, the twin model: `TwinOK`, `TNode`, `twinG`,
  `tβ`, `twinSCM`, `twinUnit`, `pr_twin`, `Desc`, `xOf`, `tInt`, `eval_twin`,
  `marginal_twin`, `marginal_twin_copies`, `tSet`, `twin_rule2`), `Ctf/Idc` (unit M11, IDC\*
  repaired: `copyOf`, `SQuery.copies`, `moveAtom`, `dropC`, `step4`, `test4`, `idcStarN`,
  `idcStar`, `CtfIdentifiableCond`, `holds_iff_copies`, `holds_move_iff`, `twinOK_vars`,
  `ratio_step`, `idcStar_sound`), `Examples/IdcStarG4` (the witness of G4: `g4G`,
  `g4_line4_test`, `g4_line4_test_cond`, `g4M`, `marginal_eq_count`, `g4_positive`,
  `g4_values`, `g4_witness`), `Ctf/NoiseTransfer` (phase 4b, unit B2: `Fits`, `cell`,
  `fac`, `cell_eq_prod`, `pobs`, `agree_iff_pobs`, `noiseLaw`, `noisy`, `cell_noisy`,
  `pobs_noisy`, `agree_noisy`, `marginal_noisy_ne_zero`, `prob_noisy_ne_zero`, `epsN`,
  `noisyN`, `tendsto_prob_noisyN`, `eventually_div_ne`, `liftResp`, `liftE`,
  `eval_lift_none`, `holds_lift_map`, `prob_lift_instF`, `agree_lift`,
  `not_idcCond_enlarge`), `Ctf/CondExact` (phase 4b, unit B3: `instF_congr`, `nIota`,
  `nUnit`, `nUnit_named`, `holds_nUnit`, `Fresh`, `EnlT`, `enlI`, `enlInterp`, `enlE`,
  `holds_enl`, `prob_enl`, `RatioStep`, `idcCond_iff_of_step`, `ratioStep_step4`,
  `impliedB`, `ratioStep_drop`, `dropImplied`, `ratioStep_dropImplied`,
  `idcCond_iff_of_check_delta`, `not_idcCond_of_check_joint`,
  `ctfIdentifiableCond_of_sim`), `Ctf/IdcAmended` (phase 4b, unit B4: `line5A`,
  `idcStarAN`, `idcStarA`, `line5PairN`, `line5Pair`, `Residual`,
  `RatioStep.idcCond_back`, `not_idcCond_of_models`, `idcStarA_sound`, `IdcAll`,
  `not_idcAll_line5`, `idcStarA_exact`, `idcStarA_sound_exo`, `idcStarA_exact_exo`),
  `Examples/IdcStar153` (the residual query (15, 3), not identifiable: `coins`,
  `prob_coins`, `g153`, `γ153`, `δ153`, `ι153`, `fA`, `fB`, `MA`, `MB`, `toCM_eq`,
  `agree153`, `not_idc153`), `Ctf/W4` (phase 4b, unit W4-B, lemma W4: `ne_of_mem_parents`,
  `fac_toSCM`, `W4.rd`, `W4.Data`, `W4.Data.model`, `W4.Hyp`, `W4.flipIf`, `W4.fac_l`,
  `W4.fac_flip`, `W4.w4_pstar_eq`, `W4.w4_pstar_eq_noisy`), `Examples/W4Smallest` (D12's
  smallest W4 case, not identifiable: `gW`, `γW`, `δW`, `ιW`, `base`, `D`, `hyp`,
  `agreeW`, `holds_δ`, `holds_joint`, `not_idc_w4`), `Examples/RCounter` (unit B11, the
  suspected counterexample to R: `chain`, `chain03`, `setAt`, `gamma`, `delta`, `Shape`, `Facts`,
  `holds_joint_iff`, `prob_joint`, `cond_eq`, `identifiable`, `dsepSetB_false`, `test4_false`,
  `idcStarA_no`, `idcStar_no`, `residual`, `possible`, `idcStarA_chain`, `residual_chain`,
  `identifiable_chain`, and the same for `chain03`), `Ctf/Merge` (phase 4b, unit B13,
  make-cg's merges and the rewrite of γ: `Merged`, `Merged.refl`, `Merged.eval_eq`, `Rewrite`,
  `Rewrite.holds_iff`, `Rewrite.holds_append_iff`, `readsAt`, `SQuery.reads`,
  `eval_eq_of_agree`, `dependsOn_holds`, `prob_append_of_disjoint`, `cond_eq_of_rewrite`,
  `Rewrite.exists_mem`, `labelsAt_of_rewrite`, `idcCond_of_rewrite`, `idcAll_of_rewrite`,
  `idcAll_of_rewrite_idcStarA`, `idcCond_of_rewrite_indep`, `idcAll_of_rewrite_indep`,
  `idcAll_of_rewrite_check`), `Examples/MergeRewrite` (B11's query and B10's two suspects
  from the merges: `merged_b11`, `identifiable`, `identifiable_chain`, `identifiable_chain03`,
  `merged_s1`, `identifiable_s1`, `med3`, `merged_s2`, `identifiable_s2`), `Ctf/MergeDelta`
  (phase 4b, unit B15, the merges in δ and a part of δ that drops out:
  `Rewrite.holds_iff_of_kept`, `holds_instF_perm`, `SQuery.reads_append`, `cond_eq_of_split`,
  `idcCond_of_split`, `idcAll_of_split`, `idcAll_of_split_check`), `Examples/DeltaSplit` (the
  suspect of B10's second run, identifiable: `g15`, `U15`, `root15`, `gamma15`, `delta15`,
  `merged_latent`, `merged_v3`, `merged_v2`, `holds_delta15`, `labels15`, `observed15`,
  `identifiable`, `identifiable_01`, `identifiable_10`), `Examples/IdcStarANo` (check C7,
  `idcStarA` says NO on B10's two test-run suspects and on B15's query: `idcStarA_false_of_stuck`,
  `residual_of_stuck`, `dropImplied_one`, `dropImplied_two`, `edge_lat`, `test4_fork`, `test4_lat`,
  `test4_lat_copy`, `test4_collider`, `Facts1`, `facts1`, `test4_s1a`, `test4_s1b`, `test4_s1`, `idcStarA_s1`, `residual_s1`,
  `Facts2`, `facts2`, `test4_s2a`, `test4_s2b`, `test4_s2`, `idcStarA_s2`, `residual_s2`, `Facts15`,
  `facts15_01`, `facts15_10`, `test4_15_v1`, `test4_15_v2`, `test4_15_v3`, `test4_15`, `idcStarA_15`,
  `residual_15`, `idcStarA_01`, `idcStarA_10`, `residual_01`, `residual_10`), `Ctf/IdcMerged` (phase 4b, unit B14,
  the amended IDC\* with make-cg's merges: `nodeW`, `forcedW`, `mergedN`, `rwSub`, `rwAtom`,
  `rwSeq`, `readsClos`, `linkedA`, `mergeStep`, `idcStarMN`, `idcStarM`, `nodeW_sound`,
  `forcedW_sound`, `mergedN_sound`, `forcedW_label`, `rwAtom_spec`, `rwAtom_sub`,
  `rwAtom_obs`, `holds_rwAtom`, `holds_rwSeq`, `rwSeq_atoms`, `labelsAt_of_atoms`,
  `rwSeq_observed`, `ratioStep_rw`, `ratioStep_split`, `ratioStep_mergeStep`,
  `idcStarMN_sound`, `idcStarM_sound`, `idcStarM_sound_exo`, `line5PairMN`, `line5PairM`,
  `idcStarMN_exact`, `idcStarM_exact`, `idcStarM_exact_exo`), `Ctf/IdcTable` (check C10, `idcStarM`
  with its subscripts in tables: `tabGet`, `tabGet_ofFn`, `tabAtom`, `tabQ`, `tabQ_eq`, `tabCopy`,
  `rwAtomT`, `rwSeqT`, `mergeStepT`, `mergeStepT_eq`, `varsT`, `varsT_eq`, `test4K`, `test4K_eq`,
  `idcRunMN`, `idcRunM`, `idcStarMT`, `idcRunMN_spec`, `idcStarMT_eq`, `idcRunM_pair`), `Ctf/LemmaJ` (phase 4b, unit B6,
  lemma J: `line5PairN_spec`, `not_idcCond_of_line5`, `lemmaJ`, `cutSeed`, `sg_cutSeed`,
  `named_of_unread`, `holds_of_unread`, `prob_delta_ne_zero`, `chain_of_path`, `unreadB`,
  `badB`, `latAdjB`, `caseJ`, `UnreadChain`, `exists_chain_unread`, `not_idcCond_of_chain`,
  `not_idcCond_of_caseJ`, `not_idcCond_of_caseJ_exo`), `Ctf/Exclusion` (unit X1, the
  exclusion restriction: `PathThrough`, `pathThrough_iff`, `pathThrough_iff_ancSet`, `doZA`,
  `UnitExcl`, `unitExcl_of_pathThrough`, `UnitExcl.eval_eq`, `orUnit`, `orSCM`, `pr_orSCM_ne`,
  `pr_eval_eq`, `do_eq_of_unitExcl`, `exists_model_of_path`, `exclusion_tfae`,
  `dsep_rule3_iff`), `Examples/Exclusion` (IV graphs: `iv_unitExcl`, `direct_not_unitExcl`,
  `conf_unitExcl`), `Ctf/Nested` (unit M13, nested counterfactuals:
  `NInterv`, `NInterv.world`, `evalN`, `NInterv.Plain`, `world_of_plain`, `pr_split`,
  `cut`, `cut_agree`, `eval_dependsOn_self`, `oneI`, `mediation`).
- Shared helpers: `Util/ZMod2` (arithmetic in `ZMod 2` for the parity models: the Bool
  coding `ofBool`, `toBool`, solving and cancelling, distributions on `ZMod 2`, and the
  involution lemmas `map_ratio_of_invol`, `map_fair_of_invol`), `Util/PMF` (small
  facts about `PMF`: point masses, images under `some` and of a uniform distribution,
  maps that agree on the support), `Util/ENNReal` (cross-multiplication
  `ENNReal.cross_cancel`, used by rule 3 and IDC, and the sum over a split assignment
  `ENNReal.tsum_eq_tsum_tsum_of_iff`, with its variants for a fixed part and for
  summing fibre by fibre) and `Util/Finset` (iterates of a set operator
  that stay inside a set, `Finset.iterate_subset`; erasing a vertex outside the other
  side of an intersection), `Util/Assignment`
  (joining two assignments, `Assignment.join` with `restrict_join_left` and
  `restrict_join_right`; every assignment on a subset extends,
  `Assignment.restrict_surjective`; restriction between equal sets is injective) and
  `Util/Marginal` (marginals on a subset: equal marginals and positivity pass to
  subsets, `marginal_eq_of_subset`, `marginal_restrict_ne_zero`,
  `marginal_ne_zero_of_subset`; an injective restriction keeps the mass,
  `marginal_restrict_of_injective`, so a marginal on a set written in two ways is the
  same, `marginal_eq_restrict_of_subset_of_subset`).
- `EpistemicScope`: no proofs about causality; states what the project does not
  claim.
- `verification/`: `Headline.lean`, the 15 main results restated in one file for a reviewer, built by
  `lake build` (v4.450); the frozen audit `AuditV480.lean` (run by the gate), the final audit
  `AuditFinal.lean` (the same checks, English comments) with its fresh-clone output
  `audit_final_output.txt`, `PublicStatements.lean` with `public_statements.txt` (the
  gate's reference), `AxiomCheck.lean` (the axioms of every result in the table of
  section 1 not in `AuditFinal.lean`, of the public definitions, and since v4.307 of the
  main results since v4.285: the simplification, the hedge witness, A1 to A7, since
  v4.318 of phase 2, and since v4.330, v4.343 and v4.362 of phases 3, 3b and 4; output
  `axiom_check_output.txt`, 266 `#print axioms` lines since v4.362, all standard), the frozen statements of the
  finished phases (`phases.txt`, the manifest; `StatementsPhase1.lean` with
  `statements_phase1.txt`, phase 1 frozen at v4.309: the simplification, the hedge
  witness, A6 and A7, with the definitions they depend on and their axioms;
  `StatementsPhase2.lean` with `statements_phase2.txt`, phase 2 frozen at v4.319:
  overlapping queries, the completeness of m-separation, the Verma converse; likewise
  phases 3 and 3b (v4.331, v4.344), and `StatementsPhase4.lean` with
  `statements_phase4.txt`, phase 4 frozen at v4.363: counterfactuals, the check, ID\*,
  IDC\* with G4 repaired, and CUT; and `StatementsGuide.lean` with `statements_guide.txt`,
  the reviewers' guide's P9, P10 and P12 to P17 frozen as `guide` at v4.448, and
  `StatementsGuide2.lean` with `statements_guide2.txt`, the rest of the guide's theorems frozen as
  `guide2` at v4.449; compared by
  the second gate `scripts/check_phases.sh`, run after `scripts/check.sh` and in CI), the audit of the
  completeness of the do-calculus `AuditDoCalc.lean` with its fresh-clone output
  `audit_docalc_output.txt`, the audit of the IDC check `AuditIdc.lean` with its
  fresh-clone output `audit_idc_output.txt`, the kernel replay by `leanchecker` (`kernel_check.sh`,
  `KernelCheckCount.lean`, output `kernel_check_output.txt`), the external kernel check
  by nanoda (phase V, unit V1: `ExportNames.lean`, the list of library constants to export,
  and `export_coverage.py`, which checks that the export contains them; both run by
  `.github/workflows/external-kernel.yml`, by `.github/workflows/lean4lean.yml` for the
  kernel check by Lean4Lean, unit V1b, for which `export_coverage.py` also counts the
  kernel additions, and by `.github/workflows/gruszka.yml` for the kernel check by Gruszka,
  unit V1c, with the negative control `tamper_export.py`, which the nanoda and Lean4Lean
  workflows run too since v4.392), the cross-check of the computable procedures
  against references from the papers (phase V, unit V2: `cross_check.py`, run by
  `.github/workflows/cross-check.yml`), the exporter of the corpus for the Rocq check (phase V, unit V5, R7–R8:
  `RocqCorpus.lean`, run by `.github/workflows/rocq-corpus.yml`), the outputs of all earlier audits
  (`audit_v*_output.txt`), and the Python checks (`h4_checks.py` with
  `h4_checks_output.txt`, the rule 3 searches `rule3_*.py`, and the exhaustive search for
  the monotonicity of the IDC moves, `idc_monotone_check.py` with
  `idc_monotone_check_output.txt`, and the exact check of the construction in the proof of
  Theorem 6 of the IDC paper, `idc_checks.py` with `idc_checks_output.txt`, and the
  check of A5 of `docs/design-admg.md`, that the ID check gives the same answer on `G` and
  on `exo G U`, `exo_checks.py` with `exo_checks_output.txt`, and the checks of
  overlapping queries of `docs/design-phase2.md`, `overlap_checks.py` with
  `overlap_checks_output.txt`, and the checks of fixing and nested kernels of
  `docs/design-phase3.md`, `nested_checks.py` with `nested_checks_output.txt`; and of
  `docs/design-phase3b.md`, `nested3b_checks.py` with `nested3b_checks_output.txt`; and
  of phase 4: `phase4_checks.py` (D1–D7), `phase4_symbolic.py`, `phase4_complete.py`,
  `phase4_twin_check.py` (D8), `phase4_idc_reference.py` (D9, with the Lean cache
  `phase4_idc_reference_lean.txt`) and `phase4_review_checks.py` (D10, the numbers of
  `docs/review-phase4.md`); and of phase 4b: `phase4b_open_split.py` (D11) and
  `phase4b_oracle.py` (D12, the oracle of unit B1) and `phase4b_binary.py` (D13, the
  binary question) and `phase4b_binary_sort.py` (C2, D13's binary-YES queries sorted)
  and `phase4b_w4_lean.py` (W4-B, the Lean construction of lemma W4 against `w4_models`)
  and `phase4b_cross_full.py` (C3, Lean's `idcStarA` on the whole corpus in shards, run by
  `.github/workflows/lean-cross-full.yml`, by hand only; with `--decider m`, C5, Lean's
  `idcStarM`, run by `.github/workflows/lean-cross-m.yml`, by hand only, complete since v4.445,
  its chain of reruns, check C6, retired; with `--tabled 1`, C10, the queries that C5's runs left,
  run by `.github/workflows/lean-cross-m-tabled.yml`, by hand only) and `phase4b_r_cases.py` (B5,
  the residual queries sorted by lemma J into cases J, D-chain and D-open) and
  `phase4b_lemmaJ_cross.py` (B6, Lean's `caseJ` against that sorting) and
  `phase4b_dchain.py` (B7, the noisy chain models of case D as exact polynomials) and
  `phase4b_dopen.py` (B8, the same with independent and correlated noise, joint rescues) and
  `phase4b_rcounter.py` (B11, the published IDC\* on the suspected counterexample to R) and
  `phase4b_four.py` (B10's search on four vertices with B11's test, run by
  `.github/workflows/four-vertices.yml`, by hand only; since v4.432 every worker sets the decider
  itself, and the merge checks it) and
  `phase4b_run5_memory.py` (run #5's 8 queries out of memory, and run #6's new one as query 9:
  `idcStarM`, the B11 tests, D12's witness search, and the noise step under a memory cap) and
  `phase4b_b15.py` (B15, the suspect of B10's second run: `decide`, the merges in δ, the
  published IDC\* and the formula, exactly) and
  `phase4b_b14.py` (B14, the port of `idcStarM`: regression on D12, the known suspects, Lean's
  `#eval`, and `recheck` of B10's suspect lists, run by `.github/workflows/b14-recheck.yml`,
  by hand only) and
  `phase4b_cfid.py` (C7 and C8, the R package cfid on our IDC\* findings: the translation, our
  port's readings of Fig. 12, the sample of C7 run by `.github/workflows/cfid.yml` and the two
  classes of R suspects run by `.github/workflows/cfid-classes.yml`, both by hand only, with
  `phase4b_cfid.R` and the trace `phase4b_cfid_trace.R`) and
  `phase4b_c9.py` (C9, where the step M changes anything on D12, and on the queries C5 had left at v4.443) and
  `phase4b_f1_count.py` (F1, the exact size of B10's search on four and five vertices) and
  `phase4b_f1_calibrate.py` (F1, this server's speed against GitHub's, from run #6's part-B tasks;
  raw lines `phase4b_f1_calibrate_b.jsonl`) and
  `phase4b_five.py` (F1, the targeted search on five vertices and its local pilot, raw lines
  `phase4b_f1_pilot.jsonl`; its workflow `five-vertices.yml` reached `main` with `eb17d59`; round 1's
  merged report `phase4b_f1_round1_report.txt` and its 77 R′ suspects `phase4b_f1_round1_rprime.jsonl`) and
  `phase4b_f2.py` (F2, round 1's 12 missing E units and 9 items out of memory, run again on the server;
  raw lines `phase4b_f2_rerun.jsonl` and the log `phase4b_f2_rerun.log`, done and recorded in H1, v5.7,
  recorded output `phase4b_f2_output.txt`) and
  `phase4b_g1.py` (G1, the 330 R′ suspects of rounds 1 to 3: W1 replayed and checked again, their
  structure, the rescue tally, candidate C1; raw lines `phase4b_g1_rprime.jsonl`, `phase4b_g1_check.jsonl`,
  `phase4b_g1_cross.jsonl`, `phase4b_g1_implication.jsonl`, `phase4b_g1_rescue.jsonl`,
  `phase4b_g1_four_sample.jsonl`, `phase4b_g1_c1_four.jsonl`, `phase4b_g1_c1_four4.jsonl`; since G2,
  `phase4b_g1_rprime.jsonl` and `phase4b_g1_check.jsonl` hold round 4's 122 rows too, 452 in all) and
  `phase4b_g2.py` (G2, round 4's R′ rows added, and Δ on B8.2's noise family for all 452, modulo
  large primes; the counts of rounds 1 to 4 per stratum; recorded output `phase4b_g2_output.txt`,
  raw lines `phase4b_g2_delta.jsonl`) and
  `phase4b_b96.py` (B9.6, case D-open on B10's part A, counted and partly recorded, and its
  queries without a D12 witness settled with `idcStarM` and B10's search; raw lines
  `phase4b_b96_count.jsonl` (the whole count, complete since H1, v5.7; log `phase4b_b96_count.log`),
  `phase4b_b96_partial.jsonl` (v5.3's part of it), `phase4b_b96_settled.jsonl`) and
  `exclusion_checks.py` (X1, the path condition against exclusion, on every small graph) and `phase4b_cross.py` (C1, `idcStarA` against the oracle, with the
  Lean answers `phase4b_cross_lean.txt`), and the Lean sanity table of unit B4,
  `SanityPhase4b.lean` (run with
  `lake env lean`, `#guard` and `#eval`; output `sanity_phase4b_output.txt`); each with its
  `_output.txt`).
- Outside `PearlDoCalculus/`: `PearlDoCalculus.lean` (imports every module; `lake build`
  builds exactly what it imports, and the tool), `Tool/IdCheck.lean` (the command-line
  tool `lake exe idcheck`: parsing, the numbering of the vertices with latents first and a
  topological order, the generated Lean file, the certificate), `examples/` (its input
  files `frontdoor.txt` and `bow.txt`), `scripts/check.sh` (the commit gate), `docs/`
  (`results.md`, the results in detail: statements, proof ideas, checks of the definitions,
  scope, related work; `design-bridge.md`, the plan for a bridge to Causalean, v4.283; `roadmap.md`, the
  phases planned after the current work, v4.286; `design-simplify.md`, the design of the
  proved simplification of the formulas, v4.288; `design-hedge-witness.md`, the design of
  the hedge witness in `idcheck`, v4.295; `design-admg.md`, the design of phase 1 (ADMGs,
  latent projection, completeness without parentless latents), v4.299; `design-phase2.md`,
  the design of phase 2 (overlapping sets, completeness of m-separation, the Verma
  converse, a literature note on binary variables), v4.310; `design-phase3.md`, the
  design of phase 3 (fixing, reachable sets, invariance, the nested Markov property, the
  bridge to c-factors and the ID check, the Verma constraint as a nested independence),
  v4.320;
  `design-phase3b.md`, the design of phase 3b (general invariance, the nested
  factorization, A8, `KIndep` as conditional independence), v4.332;
  `design-phase4.md`, the design of phase 4 (structural models, the Galles–Pearl axioms,
  counterfactual graphs, ID\* and IDC\* with their repairs, nested counterfactuals),
  v4.345;
  `review-phase4.md`, the material for the adversarial review of G1, G2, G4, G6 and G7,
  v4.364;
  `design-phase4b.md`, the design of phase 4b (the reading of conditional
  identifiability, an exact decision procedure, line 4, the amended IDC\*, M12), v4.366;
  `definitions.md`, the definitions sheet: each core definition in plain words, beside
  the textbook formula with source and page and the Lean text, with the choices to check
  (phase V, unit V3), v4.371;
  `design-rocq.md`, the design of an independent formalization of the core in Rocq
  (phase V, unit V5), v4.379;
  `rocq/`, the independent formalization in Rocq (phase V, unit V5; its README lists the
  files and the gate `rocq/check.sh`), since v4.381;
  `auditing.md`, a guide for a mathematician who wants to audit the library, v4.387;
  `terminology.md`, the standard terms of Shpitser and Pearl (2008), with pages, beside the Lean
  names and files (unit D1), v4.446;
  `reviewers-guide.md`, what is proved, checked, searched, conjectured and false, in those terms
  (unit D1), v4.446;
  `release-v5.0.md`, the release notes prepared for v5.0 (unit D4), v4.450;
  `audit-definitions.md`, the adversarial audit of the definitions behind three headline results
  against the literature (unit E1), v5.1;
  `review-rocq.md`, the material for the outside review of the Rocq definitions (phase V,
  unit V4): each definition's source quote, its Rocq code and the readings taken,
  self-contained, v4.395;
  `docs/history/CLEANUP.md`, the finished cleanup plan with its progress log), `notes/` (`tails-gap.md`, the gap in the published hedge argument), `README.md` (the
  short overview), `EXPLAINER.md` (plain language), `CLAUDE.md` and this file.

## 5. Workflow that worked

- One branch per piece of work; fast-forward merge to `main`; tag milestones.
- **Paper first.** Write the argument out, split it into lemmas of a few dozen
  lines, and only then write Lean. For constructions from the literature, read
  the paper; do not work from memory (the value-type mistake in H0 came from
  that).
- **Statement before proof.** Check that the statement type-checks with
  `sorry`, then fill in the proof.
- Edits are made by small Python scripts that `assert` the exact old text occurs
  once, and skip if the change is already there.
- **Release gating, strictly:** `rm -f` the build logs first; build; tag and
  push only if the *fresh* log shows `Build completed`, no `error`, no
  `declaration uses 'sorry'`. Check that the log file exists before grepping it.
  `v4.37` broke because a stale log from the previous release passed the gate.
- If edit scripts are tested against a local copy, make that copy a fresh clone
  of the current `main`; a copy that drifts from the repo makes scripts fail.
- One error at a time. To see the first goal:
  `lake build X 2>&1 | sed -n '/X.lean:[0-9]*:[0-9]*: \(unsolved\|error\)/,/^info\|^warning\|^error: Lean/p' | head -50`
- Audit tags from a fresh clone: `#check @thm`, `#print axioms`, and grep for
  `sorry`, `axiom`, `native_decide`, `implemented_by`. On the server, do not build
  Mathlib from source: after `git clone`, link the built dependencies with
  `mkdir -p .lake && cp -al ~/PearlDoCalculus/.lake/packages .lake/` (no
  `lake exe cache get`), then `lake build` and the audit (as for `v4.213`).

## 6. Techniques and pitfalls

Techniques:
- Compare models on different graphs through their kernel factors
  (`marginal_eq_of_kfac`), never through equality of the models; this avoids
  transport between dependent types.
- Build assignments with membership proofs directly instead of `cast`.
- For zero/non-zero arguments, `marginal_eq_zero_of_kfac_eq_zero` and
  `marginal_ne_zero_of_kfac_ne_zero` (`Soundness/AncestralReduction`) reduce marginals
  to kernel factors.
- Observational equality by a bijection on latent assignments (`full_map`)
  rather than by computing sums.
- Fixed points of monotone set operators on a `Fintype`: `Finset.iterate_subset`,
  Mathlib's `Function.id_le_iterate_of_id_le` and `Function.monotone_iterate_of_id_le`,
  and `IdAlgo.iter_fix` (iterate `card` times).
- Proof-irrelevance: restrictions of restrictions are definitionally equal to
  direct restrictions; use `exact` or a `have` with a stated type when `rw`
  fails to see this.

Pitfalls that cost rounds:
- `Assignment` lives in `DAG.CausalModel`; `Incoming` in `PearlDoCalculus.DAG`.
- `decide` refuses goals with free variables; use named lemmas
  (`Bool.false_ne_true`). `Bool.true_ne_false` does not exist; in a closed goal
  `(by decide)` works.
- `push_neg` is deprecated in this Mathlib; use `push Not at h` (v4.205), or
  `simp only [not_forall, not_exists]`.
- Some Mathlib iff-lemmas take explicit arguments:
  `(PMF.mem_support_map_iff f p b).mp`, not `.mp` directly.
- `omit [Fintype V] in` fails ("cannot omit referenced section variable") when the
  statement uses a definition that includes the instance (e.g. `Hedge.nxt`). Omit
  only the instances the linter names; it works one layer at a time, so a second
  build can name more (v4.206).
- Names drift between Mathlib versions (`Finset.not_mem_empty` vs
  `notMem_empty`); prefer term proofs that avoid them.
- When a rewrite lemma has a set as an implicit argument and the goal has
  several marginals of the same model, give the sets explicitly
  (`(S := …) (T := …)`).
- Before `induction` on a copy of a hypothesis, `clear` the original.
- `tsum` carries a summation filter here; `rw [← tsum_fintype]` gets stuck on
  `SummationFilter.LeAtTop ?m`. Write the step as `calc` with the `tsum` stated.
- When a set such as `(T ∩ Sᶜ) \ U` occurs inside the goal, give general set
  lemmas their arguments, or `rw` may hit the inner set ("motive is not type
  correct").
- In Python heredocs with `'EOF'`, write `"\n"`, not `"\\n"`. Pasting a new block
  while `lake build` runs interrupts it.

## 7. History worth keeping

**Rule 3 (closed in v3.8 for vertices, v3.9 for sets).** `rule3_complete`
splits into: (1) `z` not an ancestor of `W` in `G_{X̄}` (`rule3_complete_nonanc`);
(2) `y`, `z` d-connected in `G_{X̄z̄}` (`rule3_complete_root`); (3) otherwise
(`rule3_complete_gap`): a chain from `y` to `z` in `G_{X̄}` with fewest colliders
(`Nat.find`), and the first `w₁ ∈ X ∪ W` that `z` reaches; minimality rules out
the bad cases via `Chain.take`, `Chain.snoc`, `Chain.cut` and `no_chain_of_dsep`,
so the chain-copy model applies (`rule3_complete_chaincopy`). Sets:
`rule3_complete_set_gap` via `set_gap_core`, one copy vertex suffices
(`rule3_complete_chaincopy_set`). Witnesses checked numerically:
`verification/rule3_chaincopy.py` (10 029 instances), `rule3_set.py` (7 312), 0
failures.

**ID algorithm line by line** (Shpitser–Pearl 2006, Fig. 3), all covered by
`id_sound_anc`: line 1 `marginal_restrict`; line 2 `S` ancestral in `G_{X̄}`;
line 3 is subsumed (vertices outside `S = An(Y)` are summed out in the intervened
model); lines 4, 6, 7 via `Q_prod`, `Q_causal`, `Q_identifiable`, `Q_marg`,
`Q_ident_within`, `IdentifyDerives`; line 5 (failure) is the hedge side, section 2.

**Superseded open items.** Earlier notes listed "merging tails" and "`X` meeting
the hedge in several vertices" as separate problems for the hand-built hedge
families. The paper's construction (section 2, H3–H4) handles both; the old
families remain as special cases and as reusable parity machinery.

**Relation to other work.** CausalSmith/Causalean (github.com/Jiyuan-Tan/CausalSmith)
is broader and measure-theoretic; as far as we found (commit `a7085d8`) it has
global Markov, rule 1, restricted rules 2–3 and soundness of the recursive ID
algorithm, but not completeness of d-separation or of individual rules, and no
non-identifiability results. Our `IdentifyDerives` follows the shape of its
`CFactorReachableRec`; the proofs are ours.

**Disclosure.** The proofs were developed with substantial help from Claude
(Anthropic). All proofs are checked by Lean. The author's Lean Zulip account is
deactivated, so the project has not been announced there; a draft announcement
is in the git history of this file (tag `v4.36`, section 5).

## 8. Technical debt

What the cleanup left, on purpose or for the owner to decide (the reasons are in the
progress log of `docs/history/CLEANUP.md`):

- **Two namespace layers.** The basic theory lives under `PearlDoCalculus`, every later
  topic in its own top-level namespace (section 4). Both hold names frozen by
  `verification/public_statements.txt`, so they stay side by side.
- **Two definitions of overwriting an assignment.** `Rule3Flag.setZ` and
  `Identification.CFactor.updX` have the same body; both occur in the public statements,
  so both stay, linked by `updX_eq_setZ`.
- **Parallel hedge families.** `HedgeChain`, `HedgeTemplate`, `PathTree`, `LatentTree`,
  `MultiRoot`, `RootPath` and `RootTree` each have their own small API (`gA`, `NA`,
  `mA`, `φ`, …). They are special cases of the hedge criterion, kept because
  `CFactor.tian_iff` uses the chain up to `RootTree`; they are parallel developments,
  not shared helpers, so they were not merged.
- **Short notation.** The hedge proof keeps short names (`nxt`, `inc`, `Yb`, `parR`, …);
  the glossaries in the module docstrings of `Hedge.lean` and `Identification.lean`
  explain them.
- **Many `omit … in`.** 59 declarations omit an unused section instance (v4.206). In
  `Soundness/AssignmentCasts` and `Soundness/Separator` about half the lemmas do;
  splitting their `variable` lines into two sections would be the alternative.
- **Cuts inside one layer.** The cuts between `Soundness/AssignmentCasts`, `Factorizes`
  and `AncestralReduction` fall inside one layer of the Lauritzen route, because the
  layer is about 1 100 lines.

## 9. Release and audit history

Moved here from `README.md` in v4.216: what was checked and added, by tag. The three latest
full audits come first, then the tags in order. Names are mostly those of the time, with
later renamings and deletions noted. The checks of the definitions, which hold for the
current state, are in `docs/results.md`.

The outputs of all audits are kept in `verification/`; the `.lean` files of the audits
before `v4.80` (`AuditV1`, `AuditV2`, `AuditV22`, `AuditV423`, `AuditV433`,
`AuditV438`) were removed in the cleanup (v4.154) and are kept at tag `v4.152`.

Checked:
- Kernel replay of tag `v4.286` by `leanchecker` of Lean `v4.33.0`
  (`verification/kernel_check.sh`, output `verification/kernel_check_output.txt`): every
  module of the library replayed on top of its imports (126 of 126), and every constant of
  the import closure of `PearlDoCalculus` replayed into an empty environment (`--fresh`,
  404 054 constants). Both OK, under a 2500 MB memory cap (v4.287).
- Clean build of tag `v4.262` from a fresh clone, with `verification/AuditIdc.lean` of
  `v4.263` copied in (output `verification/audit_idc_output.txt`, whose header records the
  procedure): everything of the Part A audit below, and for Part B the value types
  `Idc.CVal` (`#print`), the exact statements of `Idc.idc_only_if` with its two cases and
  `Idc.identifiableCond_moved`, of `Idc.idcCheck_iff` and `Idc.idc_triangle`, and of
  Lemma U, the switch site and Lemma P; a third sanity check (on the bow, `P(y | do(x))`
  is not identifiable with the value types `CVal`); and the axioms of 18 results: only
  `propext`, `Classical.choice` and `Quot.sound`. `scripts/check.sh` passes in the clone.
- Clean build of tag `v4.248` from a fresh clone, with `verification/AuditIdc.lean` of
  `v4.249` copied in (output `verification/audit_idc_output.txt`, whose header records the
  procedure): the definitions of `Idc.IdentifiableCond`, the single moves, the round, the
  moved set and `Idc.idcCheck` (`#print`), the exact statements of the moved-set results,
  `Idc.idcCheck_sound`, `Idc.idcCheck_derives`, `Idc.identifiableCond_of_derives`,
  `Idc.idcCheck_derives_identifiableCond` and `Idc.idc_sound`, two sanity checks (with
  `W = ∅` the IDC check is the ID check; on the bow it says no), and the axioms of nine
  results: only `propext`, `Classical.choice` and `Quot.sound`. `scripts/check.sh` passes
  in the clone.
- Clean build of tag `v4.241` from a fresh clone (`verification/AuditDoCalc.lean`, output
  `verification/audit_docalc_output.txt`, whose header records the tag, the commit and the
  procedure): the definitions of the expressions and of the derivations `DoCalc.Derives`
  with all their steps (`#print`), the exact statements of `DoCalc.derives_sound`,
  `DoCalc.identifiable_of_derives`, `DoCalc.docalc_complete`, `DoCalc.docalc_triangle`,
  `DoCalc.docalc_triangle_iff` and `Hedge.idCheck_iff`, a sanity check (by the triangle,
  the effect in the bow has no derivation), and the axioms of these six results: only
  `propext`, `Classical.choice` and `Quot.sound`. `scripts/check.sh` passes in the clone.
- Clean build of tag `v4.213`, the final state of the cleanup, from a fresh clone
  (`verification/AuditFinal.lean` and `verification/AxiomCheck.lean`, output
  `verification/audit_final_output.txt`, whose header records the procedure): the same
  checks as the `v4.80` audit below, under the same names, and the axioms of every other
  result named in the results table of `HANDOFF.md`. The build has 0 warnings and no
  `sorry`; the 15 audited results (the public results of
  `docs/history/CLEANUP.md`) and the 81 lines of `AxiomCheck.lean` depend only on `propext`, `Classical.choice` and `Quot.sound` (or
  fewer), no `sorryAx`; the bow sanity check is accepted; and the printed statements are
  line for line those of the `v4.80` audit (and of a first final audit of `v4.208`).
  During the cleanup, the gate `scripts/check.sh` checked
  before every commit that the statements of the public results stay exactly as in
  `verification/public_statements.txt` (frozen at `v4.85`).
- Clean build of tag `v4.80` from a fresh clone (`verification/AuditV480.lean`,
  `verification/audit_v480_output.txt`): the exact statement of the completeness theorem
  `Hedge.idCheck_iff` and of the steps behind it, the axioms of the main results (only
  `propext`, `Classical.choice`, `Quot.sound`), no kernel-bypassing constructs in the
  sources, and a sanity check: with `idCheck_iff`, the bow is not identifiable for all
  value types.
- Clean build of tag `v1.0` from a fresh clone; signature, definitions and axioms
  archived in `verification/audit_v1_output.txt`. No kernel-bypassing constructs
  (`axiom`, `unsafe`, `implemented_by`, `native_decide`, `skipKernelTC`) in the sources.
- Set version (`SetSound.dsep_sound_set`): five of the seven links in the proof
  chain were already stated for sets; Lauritzen's theorem (via Bayes-Ball from
  any `x ∈ X`) and the separator partition were generalised. Tag `v1.2`.
- Clean build of tag `v2.0` from a fresh clone; signatures, definitions and axioms
  archived in `verification/audit_v2_output.txt`. `cutIn` removes edges into `X`,
  `cutOut` removes edges out of `X`, and `Z2` is Pearl's `Z(W)`; no hidden
  hypotheses beyond disjointness, the graphical condition, and (rule 3) positivity.
- Back-door and front-door formulas for a general `CausalModel`, in product form
  and in Pearl's form (`Adjustment.lean`, tag `v2.2`).
- Clean build of tag `v2.2` from a fresh clone; signatures, the flag model and
  axioms archived in `verification/audit_v22_output.txt`. `rule3_general` has no
  positivity hypothesis; the adjustment formulas carry only the textbook one.
- Back-door criterion in path form (`BackdoorCriterion`,
  `cutOut_dsep_of_backdoor`, `backdoor_adjustment_criterion`, tag `v2.3`): a
  path in G_{X̲} is a path in G ending with an arrow into `X`, and blocking
  survives the removal of edges.
- Front-door criterion in path form (`FrontdoorCriterion`, `fd_h1`–`fd_h4`,
  `fd_hdesc`, `frontdoor_adjustment_criterion`, tag `v2.4`).
- Completeness of d-separation (`Completeness.dsep_complete`, tag `v3.0`): from
  an open walk to a chain of sources and vertices of `Z`, a chain of minimal
  length, and a model with one bit per source in which the product form of
  `CondIndep` fails.
- `dsep_iff` / `dsepPath_iff`, `collider_explaining_away`, and completeness of
  rule 1 (`rule1_complete`, tag `v3.1`).
- Completeness of rule 2 (`rule2_complete`, tag `v3.2`).
- Completeness of rule 3 when `z` is not an ancestor of `W`
  (`rule3_complete_nonanc`, tag `v3.3`).
- The rules as equivalences (`rule1_iff`, `rule2_iff`, `rule3_iff_nonanc`),
  decomposition (`condIndep_single`), and the set versions `dsepSet_iff` and
  `rule1_iff_set` (tag `v3.4`).
- Rules 2 and 3 with sets (`rule2_iff_set`, `rule3_iff_set_nonanc`, tag `v3.5`).
- Rule 3 fails whenever `Y` and `Z` are d-connected in G_{X̄Z̄}
  (`rule3_complete_root`, `rule3_complete_set_root`, tag `v3.6`).
- Rule 3 fails at a trek through `z` into `W` (`rule3_complete_copy`, tag `v3.7`;
  superseded, deleted in `v4.156`, kept at tag `v4.152`).
- Rule 3 exact for single vertices (`rule3_complete`, `rule3_iff`, tag `v3.8`).
- Rule 3 exact for sets (`rule3_complete_set`, `rule3_iff_set`, tag `v3.9`).
- Identification layer (`Identification.lean`, tag `v4.0`).
- Bow inside any graph (`bow_not_identifiable_general`, tag `v4.1`).
- Unconfounded treatment (`parents_identifiable`, tag `v4.2`; deleted in `v4.161`, kept
  at tag `v4.152`).
- Two-latent hedge (`hedge2_not_identifiable`, tag `v4.3`; deleted in `v4.159`, kept at
  tag `v4.152`).
- Hedge chains of any length (`chain_not_identifiable`, tag `v4.4`; now
  `HedgeChain.not_identifiable`).
- Hedge template and latent paths with a directed tree (`pathTree_not_identifiable`, tag `v4.5`;
  now `PathTree.not_identifiable`).
- Latent trees (`latentTree_not_identifiable`, tag `v4.6`; now
  `LatentTree.not_identifiable`).
- Latent trees where `x` need not be a leaf (tag `v4.7`).
- From one `y` to sets `Y` (`not_identifiable_of_mem`, tag `v4.8`).
- Sets `X` (`not_ident_X`, `latentTree_not_identifiable_XY`, tag `v4.9`; deleted in
  `v4.162`, kept at tag `v4.152`).
- Two-root c-forest (`twoRoot_not_identifiable`, tag `v4.10`; deleted in `v4.160`, kept
  at tag `v4.152`).
- Multi-root c-forests (`multiRoot_not_identifiable`, tag `v4.11`; now
  `MultiRoot.not_identifiable`).
- `x` into any root along a latent path (`rootPath_not_identifiable`, tag `v4.12`; now
  `RootPath.not_identifiable`).
- Path constructed, no hypothesis (`rootTree_not_identifiable`, tag `v4.13`; now
  `RootTree.not_identifiable`).
- Embedded hedges, any `Y ⊇` roots (`embedded_not_identifiable`); round 14 derived
  from round 15, about 880 lines removed; channel step for roots that are only
  ancestors of `Y` (`channel_step`, tag `v4.14`; deleted in `v4.158`, kept at tag
  `v4.152`).
- Whole paths (`path_not_identifiable`, `rootTree_tail`, `not_ident_of_sub`, tag `v4.15`;
  deleted in `v4.158`, kept at tag `v4.152`).
- C-component factorization and its do-version (`marginal_factor`,
  `do_marginal_factor`, tag `v4.16`).
- Tian's Lemma 2 and identification theorem (`Q_identifiable`, `Q_step`,
  `tian_formula`, `tian_identifiable`, tag `v4.17`).
- C-component as the least closed block (`ccomp_isLeast`, `tian_cond_iff`,
  `tian_identifiable_ccomp`, tag `v4.18`).
- The dividing line for a single `x` as one theorem (`tian_iff`,
  `not_ident_of_child`, tag `v4.19`).
- Tian's theorem for a set `X` (`tian_formulaX`, `tian_identifiable_set_of_closed`,
  `tian_identifiable_set_ccomp`, tag `v4.20`).
- Factorization over many blocks; Tian's theorem for sets with one sum per
  c-component (`marginal_prod`, `tian_identifiable_sets`, tag `v4.21`).
- Each factor is a causal effect (`Q_causal`, `lat_one`, tag `v4.22`).
- Cleanup: round 25 derived from round 27 as corollaries; `tian_formulaX` and
  `Q_doX` removed (covered by `tian_formula_blocks`, `Q_do_gen`); audit claims in
  HANDOFF corrected (tag `v4.23`).
- Clean build of tag `v4.23` from a fresh clone; the definitions, the statements of
  the identification results and their axioms archived in
  `verification/audit_v423_output.txt` (`verification/AuditV423.lean`, kept at tag `v4.152`). No
  kernel-bypassing constructs in the sources.
- Two unused variable names removed; the comparison with CausalSmith/Causalean
  updated to its commit `a7085d8`, and two further formalizations added under
  Related work (tag `v4.24`).
- Tian's lemma on marginalising factors (`Q_marg`, `Q_marg_eq`, tag `v4.25`).
- Tian's lemma 11 (`Q_ident_within`, `Q_split_rel`, `Q_le_one`, tag `v4.26`).
- Tian's IDENTIFY as `Reach` (`reach_sound`, `reach_ident`, `Reach.trans`, tag `v4.27`; now `IdentifyDerives`,
  `identifyDerives_sound`, `identifyDerives_ident`).
- ID soundness for sets (`id_sound`, `id_sound_blocks`, `Q_lat`, tag `v4.28`).
- ID soundness with line 2 (`id_sound_anc`, `Q_prod_rel`, `fiber_eq`, tag `v4.29`).
- Test case for the ID recursion (`Examples.IdRecursion.idG_identifiable`, `Examples.IdRecursion.idG_not_tian_sets`, tag `v4.30`).
- Verma constraints (`Q_local`, `verma_sum`, `Verma.verma_constraint`, tag `v4.31`).
- ID as a computable check (`IdAlgo.identifyTop_sound`, `IdAlgo.bow_check`, tag `v4.32`).
- The whole ID check (`IdAlgo.idCheck_sound`, `IdAlgo.ccIn_eq`, `IdAlgo.idG_identifiable_of_idCheck`, tag `v4.33`).
- Clean build of tag `v4.33` from a fresh clone (0 `sorry` warnings); the definitions
  and statements of the ID layer (rounds 30–38), the Verma constraint and the test
  cases, and the axioms behind 16 main results (all `propext`, `choice`, `Quot.sound`
  or fewer), archived in `verification/audit_v433_output.txt`
  (`verification/AuditV433.lean`, kept at tag `v4.152`). No kernel-bypassing constructs in the sources
  (`native_decide`, `implemented_by`, `extern`, `unsafe`, `csimp`, `axiom`, `admit`).
- IDC: conditional effects (`Idc.idc_sound`, `Idc.doModel_doModel_marginal`, tag `v4.34`).
- Where ID gets stuck, and that it meets `X` (`Hedge.idCheck_false_meets`, tag `v4.35`).
- ID failure gives a hedge (`Hedge.idCheck_false_hedge`, `Hedge.ancIn_roots`, tag `v4.36`).
- First step towards hedge ⇒ non-identifiable: a forest into the roots
  (`Hedge.hedge_nxt`, `Hedge.hedge_reaches_root`); HANDOFF rewritten as a self-contained
  handover, with the hedge construction read from Shpitser & Pearl, JMLR 2008 (tag `v4.38`).
  Tag `v4.37` does not build: an `omit` in `Hedge.lean` named an instance that `nxt`
  uses, and the release script committed on a stale build log. It is kept only because
  it was already pushed. Use `v4.38`.
- Clean build of tag `v4.38` from a fresh clone (0 `sorry` warnings); the definitions
  and statements of IDC and the hedge layer (rounds 39–45), the headline results of
  earlier layers, and the axioms behind 18 main results (all `propext`,
  `Classical.choice`, `Quot.sound` or fewer), archived in
  `verification/audit_v438_output.txt` (`verification/AuditV438.lean`, kept at tag `v4.152`). No
  kernel-bypassing constructs in the sources (`native_decide`, `implemented_by`,
  `extern`, `unsafe`, `csimp`, `axiom`, `admit`).
- Every vertex of a hedge has a root: `nxt` fixes the roots and one number of steps
  reaches them (`Hedge.hedge_root_uniform`, `Hedge.hedge_rootOf`, tag `v4.39`).
- Spanning tree, step 1: c-connectivity as chains of siblings with a common latent
  parent (`Hedge.sib`, `Hedge.cconn_sib`, tag `v4.40`).
- Spanning tree, steps 2–3: every observed vertex but a chosen root has a sibling
  strictly closer to the root (`Hedge.lay`, `Hedge.sib_tree`, tag `v4.41`).
- Spanning tree of latent edges for a whole hedge, containing one for the smaller
  forest (`Hedge.hedge_tree`, tag `v4.42`).
- Every hedge has an observed root vertex and such a tree, assuming only that latents
  are roots (`Hedge.hedge_obs`, `Hedge.hedge_spanning`, tag `v4.43`).
- More edges never help, for any value types (`Hedge.not_ident_of_subα`, tag `v4.44`;
  unused, deleted in `v4.157`, kept at tag `v4.152`).
- The reduced graph for the hedge construction: forest edges and the spanning tree's
  latent edges (`Hedge.keepDAG`, `Hedge.hedgeKeep`, `Hedge.not_ident_keep`, tag `v4.45`;
  unused, deleted in `v4.157`, kept at tag `v4.152`).
- Parent-pointer trees and subtrees, first part of the tree-incidence lemma for the
  parity models; the plan for them is in HANDOFF (`Hedge.ParTree`, `Hedge.ParTree.desc_par_iff`, tag `v4.46`;
  `desc_par_iff` unused, deleted in `v4.191`, kept at tag `v4.190`).
- Incidence in a tree is injective over `ZMod 2` (`Hedge.inc`, `Hedge.ParTree.inc_inj`, tag `v4.47`;
  unused, deleted in `v4.191`, kept at tag `v4.190`).
- Incidence in a tree hits every vector with sum zero (`Hedge.inc_surj`, tag `v4.48`).
- Equal marginals from an involution on full assignments, for any graphs and value types
  (`Hedge.marginal_eq_of_invol`, tag `v4.49`).
- Value types and bit reading for the parity models (`Hedge.PM.Val`, `Hedge.PM.rd`, tag `v4.50`).
- The parity models `M1`, `M2` for a hedge (`Hedge.PM.M`, `Hedge.PM.kern`, tag `v4.51`).
- Their kernel factors on a full assignment (`Hedge.PM.kfac_obs`, `Hedge.PM.kfac_r0`, tag `v4.52`).
- The conditions on the construction data, and the parity bit read directly
  (`Hedge.PM.Good`, `Hedge.PM.sb_read`, tag `v4.53`).
- The shift of the `F`-tree bits and the difference `δ` between the models
  (`Hedge.PM.sh`, `Hedge.PM.sbV_split`, tag `v4.54`).
- The shift leaves `δ` alone and adds the tree incidence to the `M2` bit
  (`Hedge.PM.δ_sh`, `Hedge.PM.sbV2_sh`, tag `v4.55`).
- The involution on full assignments (`Hedge.PM.phiS`, `Hedge.PM.phiS_invol`, tag `v4.56`).
- Equal kernel factors under the involution when the shift exists (`Hedge.PM.kfac_phiS`, tag `v4.57`).
- Tools for the telescoping identity (`Hedge.PM.fiber_sum`, `Hedge.PM.Out`, tag `v4.58`).
- The telescoping identity (`Hedge.PM.tele`, tag `v4.59`).
- The two parity models agree on all observed variables (`Hedge.PM.joint_phiS`, `Hedge.PM.marg_eq`, tag `v4.60`).
- Positivity of the first parity model (`Hedge.PM.pos_M1`, tag `v4.61`).
- Paths along `nxt` that avoid `X` (`Hedge.nrI_rec`, `Hedge.sum_nrI_roots`, tag `v4.62`).
- The flip map for the do-difference (`Hedge.PM.psiS`, `Hedge.PM.sbV_psi`, `Hedge.PM.phiC_rec`, tag `v4.63`).
- Even and odd root parity are equally likely under `do(x)` in the first model (`Hedge.PM.parR_half`, tag `v4.64`).
- The crossing tree edge and a ratio lemma (`Hedge.PM.cross_edge`, `Hedge.map_ratio`, tag `v4.65`).
- In the second model under `do(x)` the root parity is the noise term (`Hedge.PM.parR_g`, `Hedge.PM.noise_ratio`, tag `v4.66`).
- Even root parity is three times as likely as odd in the second model under `do(x)` (`Hedge.PM.parR_three`, tag `v4.67`).
- The parity models give non-identifiability on the observed roots, given the construction data (`Hedge.PM.not_ident_PM`, tag `v4.68`).
- **Every hedge is not identifiable on its observed roots** (`Hedge.PM.hedge_not_ident`, tag `v4.69`): step H3 of ID completeness.
- Plan for H4 with exact numerical checks (`verification/h4_checks.py`, tag `v4.70`): the published argument for tails needs repair; a product construction works.
- H4 step 1, the tail pointer to `Y` (`Hedge.tp`, `Hedge.tI_rec`, `Hedge.sum_tI_Y`, tag `v4.71`).
- H4 step 2, the product models and their factorization (`Hedge.PM.MP`, `Hedge.PM.kfac2_eq`, tag `v4.72`).
- H4 steps 3 and 4, equal observed marginals and positivity of the product models (`Hedge.PM.marg2_eq`, `Hedge.PM.pos2`, tag `v4.73`).
- H4 step 5, equal parity of `Y` under `do(x)` in the first product model (`Hedge.PM.Yb_half`, tag `v4.74`).
- H4 step 6a, a bias lemma for involutions (`Hedge.bias_step`, `Hedge.bias_base`, tag `v4.75`).
- H4 step 6b, part 1, the telescoping identity for the parity of `Y` (`Hedge.PM.Yb_tele`, `Hedge.PM.fS_const`, tag `v4.76`).
- H4 step 6b, part 2, the two weight-tripling involutions (`Hedge.PM.joint_sig`, `Hedge.PM.joint_tau2`, tag `v4.77`).
- H4 step 6, the parity of `Y` is biased under `do(x)` in the second product model (`Hedge.PM.Yb_biased`, tag `v4.78`).
- **Every hedge makes `P(Y | do X)` non-identifiable** (`Hedge.PM.hedge_not_ident_Y`, tag `v4.79`): step H4 of ID completeness.
- **The ID algorithm is complete** (`Hedge.idCheck_iff`, tag `v4.80`): `idCheck G U X Y = true ↔ ∀ α, Identifiable G α Uᶜ X Y`, with latents as roots, `X`, `Y` observed and `X ∩ Y = ∅`.
- Cleanup plan (`docs/history/CLEANUP.md`) and working rules for an agent (`CLAUDE.md`), tag `v4.83`.
- Note on a gap in the published hedge argument (tails through the hedge) and the repair used here (`notes/tails-gap.md`), tag `v4.84`.
- Cleanup agent (`.claude/agents/pearl-cleanup.md`) and a commit gate (`scripts/check.sh`) that freezes the statements of the public results (`verification/public_statements.txt`), tag `v4.85`.
- The cleanup of `docs/history/CLEANUP.md`, tags `v4.86` to `v4.214`: the large files split by topic into `Hedge/`, `Identification/`, `Completeness/` and `Soundness/` (`v4.86`–`v4.132`); the `first` fallbacks removed (`v4.133`–`v4.138`); shared helpers collected in `Util/*` and a few home files (`v4.139`–`v4.152`); superseded results and scratch files deleted, kept at tag `v4.152` (`v4.153`–`v4.163`, `v4.170`); every file documented in English (`v4.164`–`v4.169`); names made consistent (`v4.171`–`v4.190`); proofs shortened (`v4.191`–`v4.202`); zero warnings (`v4.203`–`v4.207`); the final audit (`v4.208`, `v4.209`); the owner's last items: no stray `#check` or `pp.proofs` (`v4.210`), the unused trek results deleted (`v4.211`), five unused hypotheses removed (`v4.212`), the axiom checks moved from the modules to `verification/AxiomCheck.lean` (`v4.213`); and the fresh-clone audit of `v4.213` (`v4.214`). The statements of the public results did not change.

Open:
- None within the scope of section 3; see also Scope in `docs/results.md` for what lies
  beyond it.
