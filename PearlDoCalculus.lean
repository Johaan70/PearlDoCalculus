/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
import PearlDoCalculus.Util.ZMod2
import PearlDoCalculus.Util.PMF
import PearlDoCalculus.Util.ENNReal
import PearlDoCalculus.Util.Finset
import PearlDoCalculus.Util.Assignment
import PearlDoCalculus.Util.Marginal
import PearlDoCalculus.SimpleConfounder
import PearlDoCalculus.SimpleConfounderObservable
import PearlDoCalculus.MediatorAdjustment
import PearlDoCalculus.BackdoorGeneral
import PearlDoCalculus.FrontDoor
import PearlDoCalculus.FrontDoorObservable
import PearlDoCalculus.DAG
import PearlDoCalculus.Reachability
import PearlDoCalculus.Walks
import PearlDoCalculus.Blocking
import PearlDoCalculus.DSeparation
import PearlDoCalculus.Soundness
import PearlDoCalculus.EpistemicScope
import PearlDoCalculus.Examples.DSeparation
import PearlDoCalculus.DoCalculus
import PearlDoCalculus.Examples.Rule2
import PearlDoCalculus.Rule3
import PearlDoCalculus.Rule3Flag
import PearlDoCalculus.Adjustment
import PearlDoCalculus.Examples.Backdoor
import PearlDoCalculus.Completeness
import PearlDoCalculus.Identification.Basic
import PearlDoCalculus.Identification.Bow
import PearlDoCalculus.Identification.HedgeChain
import PearlDoCalculus.Identification.HedgeTemplate
import PearlDoCalculus.Identification.LatentTree
import PearlDoCalculus.Identification.RootPathModels
import PearlDoCalculus.Identification.RootPath
import PearlDoCalculus.Identification.RootTree
import PearlDoCalculus.Identification.LatentSplit
import PearlDoCalculus.Identification.CFactor
import PearlDoCalculus.Identification.TianIff
import PearlDoCalculus.Identification.CFactorSets
import PearlDoCalculus.Identification.Identify
import PearlDoCalculus.Identification.IdSound
import PearlDoCalculus.Identification
import PearlDoCalculus.Verma
import PearlDoCalculus.IdAlgo
import PearlDoCalculus.Examples.IdRecursion
import PearlDoCalculus.Idc
import PearlDoCalculus.Hedge.Defs
import PearlDoCalculus.Hedge.FromID
import PearlDoCalculus.Hedge.Tree
import PearlDoCalculus.Hedge.ParityModels
import PearlDoCalculus.Hedge.ObsEq
import PearlDoCalculus.Hedge.Positivity
import PearlDoCalculus.Hedge.DoGapM1
import PearlDoCalculus.Hedge.DoGapM2
import PearlDoCalculus.Hedge.Roots
import PearlDoCalculus.Hedge.Tails
import PearlDoCalculus.Hedge.Product
import PearlDoCalculus.Hedge.ProductBias
import PearlDoCalculus.Hedge.Complete
import PearlDoCalculus.Hedge
import PearlDoCalculus.DoCalc.Expr
import PearlDoCalculus.DoCalc.Positivity
import PearlDoCalculus.DoCalc.Sum
import PearlDoCalculus.DoCalc.Derives
import PearlDoCalculus.DoCalc.Rules
import PearlDoCalculus.DoCalc.Soundness
import PearlDoCalculus.DoCalc.NonAncestors
import PearlDoCalculus.DoCalc.OuterFrame
import PearlDoCalculus.DoCalc.AncStep
import PearlDoCalculus.DoCalc.MaxVertexGraph
import PearlDoCalculus.DoCalc.MaxVertex
import PearlDoCalculus.DoCalc.Factorization
import PearlDoCalculus.DoCalc.Subst
import PearlDoCalculus.DoCalc.BlockStep
import PearlDoCalculus.DoCalc.Components
import PearlDoCalculus.DoCalc.Identify
import PearlDoCalculus.DoCalc.Products
import PearlDoCalculus.DoCalc.Complete
import PearlDoCalculus.DoCalc.Triangle
import PearlDoCalculus.Idc.Check
import PearlDoCalculus.Idc.Maximal
import PearlDoCalculus.Idc.Sound
import PearlDoCalculus.Idc.Derivation
import PearlDoCalculus.Idc.CaseOne
import PearlDoCalculus.Idc.Brook
import PearlDoCalculus.Idc.ReadUniform
import PearlDoCalculus.Idc.SwitchSite
import PearlDoCalculus.Idc.BitNet
import PearlDoCalculus.Idc.BackdoorPath
import PearlDoCalculus.Idc.PathChannel
import PearlDoCalculus.Idc.LemmaP
import PearlDoCalculus.Idc.Switch
import PearlDoCalculus.Idc.CaseTwo
import PearlDoCalculus.Idc.Complete
import PearlDoCalculus.Computable.Reach
import PearlDoCalculus.Computable.DSep
import PearlDoCalculus.Computable.Idc
import PearlDoCalculus.Examples.Computable
import PearlDoCalculus.Graphoid.CondIndep
import PearlDoCalculus.Graphoid.Axioms
import PearlDoCalculus.Graphoid.Intersection
import PearlDoCalculus.Graphoid.DSep
import PearlDoCalculus.Formula.Block
import PearlDoCalculus.Formula.Effect
import PearlDoCalculus.Formula.Conditional
import PearlDoCalculus.Formula.Print
import PearlDoCalculus.Examples.Formula

/-!
# PearlDoCalculus: Pearl's causal calculus in Lean 4

The root file. It imports every file of the project, so `import PearlDoCalculus` brings
in the whole library, and `lake build` checks all of it. The project formalises Pearl's
theory of causal identification for finite DAGs with finite value types (`PMF`-based, no
measure theory), from d-separation up to the completeness of the ID algorithm and of the
do-calculus for identification. Every main result depends only on the axioms `propext`,
`Classical.choice` and `Quot.sound` (`verification/AuditV480.lean`, and
`verification/AuditFinal.lean` and `verification/AxiomCheck.lean` for the final state, and
`verification/AuditDoCalc.lean` for the completeness of the do-calculus; the modules
themselves print no axioms).

## Layout, in the order of the imports

* `Util/*`: shared small facts (`ZMod 2`, `PMF`, `ENNReal` sums, `Finset`, assignments,
  marginals).
* Hand-built models on fixed small graphs, before the general theory:
  `SimpleConfounder`, `SimpleConfounderObservable`, `MediatorAdjustment` and
  `BackdoorGeneral` (back-door adjustment), `FrontDoor`, `FrontDoorObservable`
  (front-door adjustment).
* Graphs and d-separation: `DAG`, `Reachability`, `Walks`, `Blocking`, `DSeparation`;
  causal models on any DAG in `CausalModel` (imported through `Soundness`).
* Soundness of d-separation: `Soundness/*`, the layers of the Lauritzen route (with
  `Soundness/BayesBall` and `Soundness/Lauritzen`) and the assembly `Soundness/DSepSound`
  (`DSepSound.dsep_sound`); paths instead of walks in `Soundness/WalkPath`, sets in
  `Soundness/SetSound`. `Soundness/Counterexample` and `Examples/DSeparation` check the
  definitions on small graphs; `EpistemicScope` records what the library assumes rather
  than proves.
* The do-calculus: interventions and rules 1 and 2 in `DoCalculus`, rule 3 in `Rule3`
  (with positivity) and `Rule3Flag` (without), checked in `Examples/Rule2`.
* Adjustment formulas with Pearl's path criteria: `Adjustment`
  (`Adjustment.backdoor_adjustment_criterion`,
  `Adjustment.frontdoor_adjustment_criterion`), checked in `Examples/Backdoor`.
* Completeness of d-separation and of the three rules: `Completeness/*`
  (`Completeness.dsep_iff`, `Completeness.dsepSet_iff`, `Completeness.rule1_iff_set`,
  `Completeness.rule2_iff_set`, `Completeness.rule3_iff_set`).
* Identification with latent variables: `Identification/*` (the definition
  `Identification.Identifiable`, the bow and other hedge families, Tian's c-factors and
  `Identification.CFactor.tian_iff`, IDENTIFY and ID soundness), checked in `Examples/IdRecursion`;
  the Verma constraint in `Verma` (`Verma.verma_constraint`).
* The ID algorithm as a computable check: `IdAlgo` (`IdAlgo.idCheck`,
  `IdAlgo.idCheck_sound`); conditional effects in `Idc` (`Idc.idc_sound`).
* Completeness of the ID algorithm: `Hedge/*` (`Hedge.IsHedge`,
  `Hedge.idCheck_false_hedge`, `Hedge.PM.hedge_not_ident`, `Hedge.PM.hedge_not_ident_Y`,
  and the final theorem `Hedge.idCheck_iff`: with the latent variables as roots, the ID
  check says yes exactly when `P(Y | do(X))` is identifiable).
* Completeness of the do-calculus for identification
  (`docs/design-docalc-completeness.md`): `DoCalc/*`, starting with the expressions
  `DoCalc.Expr` and their value `DoCalc.eval` in a causal model (`DoCalc/Expr`), and the
  positivity of interventional marginals (`DoCalc/Positivity`), the laws of sums
  over sets of variables (`DoCalc/Sum`), the derivations `DoCalc.Derives`
  (`DoCalc/Derives`), the three rules for expressions (`DoCalc/Rules`), the
  soundness of derivations, `DoCalc.derives_sound` (`DoCalc/Soundness`), rule 3
  for non-ancestors as a derived step (`DoCalc/NonAncestors`), the marginalization of
  the effect over an ancestral set (`DoCalc/OuterFrame`), and the c-factors as
  expressions with the `anc` step of IDENTIFY (`DoCalc/AncStep`), and the graph lemmas of
  the block step for a vertex without children (`DoCalc/MaxVertexGraph`), and the two
  splits of Tian's recursion, `Q[T] = P_m · Q[T ∖ m]` and `Q[T ∩ S] = P_m · Q[(T ∖ m) ∩ S]`
  (`DoCalc/MaxVertex`), and c-component factorization as a derivation,
  `Q[T] = Q[T ∩ S] · Q[T ∖ S]` for a closed block `S` (`DoCalc/Factorization`), and
  expressions over one term with the substitution lemma (`DoCalc/Subst`), and the `block`
  step of IDENTIFY as a derivation (`DoCalc/BlockStep`), and the c-components of the ID
  check with the factorization of `Q[D]` into them (`DoCalc/Components`), and a run of
  IDENTIFY as one derivation (`DoCalc/Identify`), and derivations of products over a list
  (`DoCalc/Products`), and the completeness of the do-calculus for identification,
  `DoCalc.docalc_complete` (`DoCalc/Complete`), and the triangle: the ID check says yes,
  the effect is identifiable, and the effect is derivable are equivalent,
  `DoCalc.docalc_triangle` (`DoCalc/Triangle`).
* Identification of conditional effects, the IDC algorithm (`docs/design-idc.md`):
  `Idc/*`, starting with the IDC check `Idc.idcCheck` and its single moves `Idc.Movable`
  (`Idc/Check`), and the moved set as the largest set that single moves reach, in any
  order (`Idc/Maximal`, `Idc.Reachable.subset_movedSet`, `Idc.reachable_movedSet`), and
  the soundness of the check, `Idc.idcCheck_sound` (`Idc/Sound`), and a derivation in the
  do-calculus when the check says yes, `Idc.idcCheck_derives`, and conditional
  identifiability from such a derivation, `Idc.identifiableCond_of_derives`
  (`Idc/Derivation`); for the completeness of IDC, case 1, where the condition is
  identifiable, `Idc.idc_only_if_case1` (`Idc/CaseOne`), and Brook's lemma for case 2,
  `Idc.eq_of_cross` (`Idc/Brook`), and Lemma U, `Hedge.PM.read_law_eq`
  (`Idc/ReadUniform`), and the switch site `Hedge.PM.switch_site` (`Idc/SwitchSite`); the
  general tools for the path channel, independent bits and bit networks (`Idc/BitNet`);
  the back-door path of a node that cannot be moved, `Idc.exists_bpath`
  (`Idc/BackdoorPath`); the path channel (`Idc/PathChannel`) and Lemma P, `Idc.lemmaP`
  (`Idc/LemmaP`); the switch at one node, `Idc.Msw` (`Idc/Switch`); the completeness of
  IDC, case 2, `Idc.idc_only_if_case2` (`Idc/CaseTwo`); completeness,
  `Idc.idc_only_if`, and the triangle `Idc.idc_triangle` (`Idc/Complete`).
* The checks, computed (`docs/design-computable.md`): `Computable/*`, with a reachability
  search (`Computable/Reach`) and d-separation decided by the Bayes-ball search, with its
  converse (`Computable.dsepSetB_iff`, `Computable/DSep`), and the IDC check computed,
  `Computable.idcCheckC`, equal to `Idc.idcCheck` (`Computable.idcCheckC_eq`,
  `Computable/Idc`), checked by `decide` on the bow, the front-door graph and Example C of
  `notes/tails-gap.md` in `Examples/Computable`.
* Conditional independence as a graphoid (`docs/design-graphoid.md`): `Graphoid/*`, with
  `Graphoid.CondIndep` for an arbitrary joint law and the causal-model version as its
  special case (`Graphoid.condIndep_fullJoint`, `Graphoid/CondIndep`); the semi-graphoid
  axioms (`Graphoid/Axioms`), and intersection under positivity, with a counterexample
  without it (`Graphoid.condIndep_intersection`,
  `Graphoid.intersection_fails_without_positivity`, `Graphoid/Intersection`); the same
  axioms for d-separation of sets, with intersection and composition (`Graphoid.dsep_symm`,
  `Graphoid.dsep_weakUnion`, `Graphoid.dsep_contraction`, `Graphoid.dsep_intersection`,
  `Graphoid/DSep`).
* The identifying formula (`docs/design-formula.md`): `Formula/*`. The steps of IDENTIFY
  as computed expressions, with their derivations (`Formula.blockN_spec`,
  `Formula.identN_spec`, `Formula.topExpr_spec`, `Formula/Block`), and the formula for
  `P(Y | do(X))`, derivable when the ID check says yes (`Formula.idFormula`,
  `Formula.idFormula_derives`, `Formula/Effect`), and the formula for `P(Y | do(X), W)`,
  derivable when the IDC check says yes (`Formula.idcFormula`,
  `Formula.idcFormula_derives`, `Formula/Conditional`); a printer to text with the
  variable names, display only and not verified (`Formula.render`, `Formula/Print`); on
  the front-door and back-door graphs the computed expression evaluates to the textbook
  formula in every positive model (`Examples.FormulaExamples.fd_formula_eval`,
  `Examples.FormulaExamples.bd_formula_eval`, `Examples/Formula`).

`HANDOFF.md` describes the mathematics and the history and has the file map;
`docs/results.md` explains the results in detail.
-/
