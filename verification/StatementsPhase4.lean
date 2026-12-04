/-
The frozen statements of phase 4 (v4.346–v4.363): structural causal models in
response-function form and their counterfactuals, the Galles-Pearl axioms, the
counterfactual graph and the twin model, the counterfactual check (sound and complete for
identifiability from P*), ID* repaired and equivalent to it, IDC* repaired and sound, and
CLB21's unnesting theorem. `scripts/check_phases.sh` runs this file and compares its
output with `verification/statements_phase4.txt` (see `verification/phases.txt`). No later
step may change any line of that output; only the owner changes this file and the
reference.

The definitions printed are those the statements depend on and that
`verification/PublicStatements.lean` and the earlier phase files do not already freeze
(recursive ones by their defining equations, since `#print` shows their recursion as
`brecOn` and `WellFounded.fix`). The example definitions are those of the sanity
theorems. `Examples.CtfIdStar.g1_witness`, `Examples.CtfIdStar.g2_witness` and
`Examples.IdcStarG4.g4_witness` are witnesses of *suspected* errata (G1, G2 and G4) in the
printed ID* and IDC*, pending an adversarial review. Each is frozen as a statement about
one graph or model, not as a claim about the sources. `idcStar` is frozen as it is, with
G4 repaired (owner's decision of 4 December 2026); no statement here is about a run of
it, since its examples are checked by `#eval` only (`decide` does not reduce `dsepSetB` on
the twin graph). The `#print axioms` lines freeze the axioms as well.
-/
import PearlDoCalculus

set_option pp.fullNames true
set_option pp.proofs false

/-! ## Definitions -/

-- computed d-separation of sets, used by IDC* line 4
#print Computable.dsepSetB
-- the model and its semantics
#print PearlDoCalculus.Ctf.PaVal
#print PearlDoCalculus.Ctf.Resp
#print PearlDoCalculus.Ctf.Profile
#print PearlDoCalculus.Ctf.SCM
#print PearlDoCalculus.Ctf.Interv
#print PearlDoCalculus.Ctf.Atom
#check @PearlDoCalculus.Ctf.eval.eq_def
#print PearlDoCalculus.Ctf.weight
#print PearlDoCalculus.Ctf.Holds
#print PearlDoCalculus.Ctf.prob
#print PearlDoCalculus.Ctf.SCM.toCM
#print PearlDoCalculus.Ctf.indepLaw
#print PearlDoCalculus.Ctf.ofCM
#print PearlDoCalculus.Ctf.ofAssign
#print PearlDoCalculus.Ctf.world
#print PearlDoCalculus.Ctf.noInt
#print PearlDoCalculus.Ctf.Interv.union
-- subscripts
#print PearlDoCalculus.Ctf.Interv.dom
#print PearlDoCalculus.Ctf.ancCut
#print PearlDoCalculus.Ctf.minimize
-- symbolic queries and identifiability
#print PearlDoCalculus.Ctf.SInterv
#print PearlDoCalculus.Ctf.SAtom
#print PearlDoCalculus.Ctf.SQuery
#print PearlDoCalculus.Ctf.SQuery.labelsAt
#print PearlDoCalculus.Ctf.Interp
#print PearlDoCalculus.Ctf.instSub
#print PearlDoCalculus.Ctf.SAtom.inst
#print PearlDoCalculus.Ctf.SQuery.inst
#print PearlDoCalculus.Ctf.SQuery.instF
#print PearlDoCalculus.Ctf.SQuery.Observed
#print PearlDoCalculus.Ctf.ObsSub
#print PearlDoCalculus.Ctf.AgreeStar
#print PearlDoCalculus.Ctf.CtfIdentifiable
#print PearlDoCalculus.Ctf.CtfIdentifiableCond
-- the counterfactual check
#print PearlDoCalculus.Ctf.qvars
#print PearlDoCalculus.Ctf.cstW
#print PearlDoCalculus.Ctf.veqW
#print PearlDoCalculus.Ctf.slotW
#print PearlDoCalculus.Ctf.keyW
#check @PearlDoCalculus.Ctf.keyEqN.eq_def
#print PearlDoCalculus.Ctf.kTop
#print PearlDoCalculus.Ctf.vars
#print PearlDoCalculus.Ctf.verts
#print PearlDoCalculus.Ctf.comp
#print PearlDoCalculus.Ctf.comps
#print PearlDoCalculus.Ctf.slotVarW
#print PearlDoCalculus.Ctf.def6
#print PearlDoCalculus.Ctf.zeroQ
#print PearlDoCalculus.Ctf.ctfCheck
-- the value of an identified query
#print PearlDoCalculus.Ctf.pr
#print PearlDoCalculus.Ctf.doObsPa
#print PearlDoCalculus.Ctf.Asg
#print PearlDoCalculus.Ctf.aval
#print PearlDoCalculus.Ctf.slotVal
#print PearlDoCalculus.Ctf.Good
#print PearlDoCalculus.Ctf.zOf
#print PearlDoCalculus.Ctf.Zero1
#print PearlDoCalculus.Ctf.pstar
#print PearlDoCalculus.Ctf.ctfVal
-- the counterfactual graph (make-cg)
#print PearlDoCalculus.Ctf.cgClass
#print PearlDoCalculus.Ctf.cgNodes
#print PearlDoCalculus.Ctf.cgKnown
#print PearlDoCalculus.Ctf.cgPar
#print PearlDoCalculus.Ctf.Cg
#print PearlDoCalculus.Ctf.makeCg
-- ID*, repaired, and the printed lines it departs from
#print PearlDoCalculus.Ctf.CgVal
#print PearlDoCalculus.Ctf.pval
#print PearlDoCalculus.Ctf.cgEq
#print PearlDoCalculus.Ctf.line8
#print PearlDoCalculus.Ctf.IdStarOut
#print PearlDoCalculus.Ctf.idStar
#print PearlDoCalculus.Ctf.CgWitness
#print PearlDoCalculus.Ctf.lit8Fail
#print PearlDoCalculus.Ctf.nodeVal
#print PearlDoCalculus.Ctf.lit6IllFormed
-- the twin model
#print PearlDoCalculus.Ctf.TwinOK
#print PearlDoCalculus.Ctf.TNode
#print PearlDoCalculus.Ctf.tEdge
#print PearlDoCalculus.Ctf.tRank
#print PearlDoCalculus.Ctf.twinG
#print PearlDoCalculus.Ctf.tβ
#print PearlDoCalculus.Ctf.emptyPa
#print PearlDoCalculus.Ctf.copyArg
#print PearlDoCalculus.Ctf.copyResp
#print PearlDoCalculus.Ctf.twinSCM
#print PearlDoCalculus.Ctf.twinUnit
#print PearlDoCalculus.Ctf.Desc
#print PearlDoCalculus.Ctf.xOf
#print PearlDoCalculus.Ctf.tSet
-- IDC*, repaired
#print PearlDoCalculus.Ctf.copyOf
#print PearlDoCalculus.Ctf.SQuery.copies
#print PearlDoCalculus.Ctf.moveAtom
#print PearlDoCalculus.Ctf.dropC
#print PearlDoCalculus.Ctf.step4
#print PearlDoCalculus.Ctf.subSet
#print PearlDoCalculus.Ctf.test4
#check @PearlDoCalculus.Ctf.idcStarN.eq_def
#print PearlDoCalculus.Ctf.idcStar
-- nested counterfactuals
#print PearlDoCalculus.Ctf.NInterv
#check @PearlDoCalculus.Ctf.NInterv.world.eq_def
#print PearlDoCalculus.Ctf.evalN
#print PearlDoCalculus.Ctf.oneI
-- the example models and queries
#print Examples.Ctf.twoG
#print Examples.Ctf.B2
#print Examples.Ctf.doX
#print Examples.Ctf.pns
#print Examples.Ctf.sx
#print Examples.Ctf.snone
#print Examples.Ctf.pnsQ
#print Examples.Ctf.ettQ
#print Examples.Ctf.g1G
#print Examples.Ctf.bowG
#print Examples.CtfGraph.figG
#print Examples.CtfGraph.figG2
#print Examples.CtfGraph.s0
#print Examples.CtfGraph.s1
#print Examples.CtfGraph.figQ
#print Examples.CtfIdStar.sXZ
#print Examples.CtfIdStar.g1Q
#print Examples.CtfIdStar.g2G
#print Examples.CtfIdStar.g2Q
#print Examples.IdcStarG4.g4G
#print Examples.IdcStarG4.cnt
#print Examples.IdcStarG4.wt
#print Examples.IdcStarG4.quarter
#print Examples.IdcStarG4.getPa
#print Examples.IdcStarG4.g4M
#print Examples.IdcStarG4.asg

/-! ## Statements -/

#check @Computable.dsepSetB_iff
-- the model (item 1)
#check @PearlDoCalculus.Ctf.toCM_ofCM
#check @PearlDoCalculus.Ctf.prob_world
-- the Galles-Pearl axioms (item 2)
#check @PearlDoCalculus.Ctf.effectiveness
#check @PearlDoCalculus.Ctf.composition
#check @PearlDoCalculus.Ctf.consistency
#check @PearlDoCalculus.Ctf.exclusion
#check @PearlDoCalculus.Ctf.reversibility
-- make-cg and the twin model (item 3)
#check @PearlDoCalculus.Ctf.minimize_minimize
#check @PearlDoCalculus.Ctf.makeCg_merge
#check @PearlDoCalculus.Ctf.prob_eq_zero_of_inconsistent
#check @PearlDoCalculus.Ctf.marginal_twin
#check @PearlDoCalculus.Ctf.twin_rule2
-- the check, ID* and IDC* (item 4)
#check @PearlDoCalculus.Ctf.pr_factor_eq_marginal
#check @PearlDoCalculus.Ctf.prob_eq_ctfVal
#check @PearlDoCalculus.Ctf.ctfCheck_sound
#check @PearlDoCalculus.Ctf.ctfCheck_complete
#check @PearlDoCalculus.Ctf.ctfCheck_iff
#check @PearlDoCalculus.Ctf.ctfCheck_iff_exo
#check @PearlDoCalculus.Ctf.idStar_eq
#check @PearlDoCalculus.Ctf.idStar_iff
#check @PearlDoCalculus.Ctf.idStar_iff_exo
#check @PearlDoCalculus.Ctf.not_identifiable_iff_cgWitness
#check @PearlDoCalculus.Ctf.idcStar_sound
-- nested counterfactuals (item 5)
#check @PearlDoCalculus.Ctf.cut
#check @PearlDoCalculus.Ctf.cut_agree
#check @PearlDoCalculus.Ctf.mediation
-- sanity theorems, and the witnesses of the suspected errata G1, G2 and G4
#check @Examples.Ctf.kernels_not_determine
#check @Examples.Ctf.pns_check
#check @Examples.Ctf.ett_check
#check @Examples.Ctf.ett_identifiable
#check @Examples.Ctf.bow_ett_check
#check @Examples.Ctf.bow_eff_check
#check @Examples.CtfGraph.fig_check
#check @Examples.CtfGraph.fig2_check
#check @Examples.CtfGraph.incons_makeCg
#check @Examples.CtfIdStar.g1_witness
#check @Examples.CtfIdStar.g2_witness
#check @Examples.CtfIdStar.pns_not_identifiable
#check @Examples.IdcStarG4.g4_witness

/-! ## Axioms -/

#print axioms Computable.dsepSetB_iff
#print axioms PearlDoCalculus.Ctf.toCM_ofCM
#print axioms PearlDoCalculus.Ctf.prob_world
#print axioms PearlDoCalculus.Ctf.effectiveness
#print axioms PearlDoCalculus.Ctf.composition
#print axioms PearlDoCalculus.Ctf.consistency
#print axioms PearlDoCalculus.Ctf.exclusion
#print axioms PearlDoCalculus.Ctf.reversibility
#print axioms PearlDoCalculus.Ctf.minimize_minimize
#print axioms PearlDoCalculus.Ctf.makeCg_merge
#print axioms PearlDoCalculus.Ctf.prob_eq_zero_of_inconsistent
#print axioms PearlDoCalculus.Ctf.marginal_twin
#print axioms PearlDoCalculus.Ctf.twin_rule2
#print axioms PearlDoCalculus.Ctf.pr_factor_eq_marginal
#print axioms PearlDoCalculus.Ctf.prob_eq_ctfVal
#print axioms PearlDoCalculus.Ctf.ctfCheck_sound
#print axioms PearlDoCalculus.Ctf.ctfCheck_complete
#print axioms PearlDoCalculus.Ctf.ctfCheck_iff
#print axioms PearlDoCalculus.Ctf.ctfCheck_iff_exo
#print axioms PearlDoCalculus.Ctf.idStar_eq
#print axioms PearlDoCalculus.Ctf.idStar_iff
#print axioms PearlDoCalculus.Ctf.idStar_iff_exo
#print axioms PearlDoCalculus.Ctf.not_identifiable_iff_cgWitness
#print axioms PearlDoCalculus.Ctf.idcStar_sound
#print axioms PearlDoCalculus.Ctf.cut
#print axioms PearlDoCalculus.Ctf.cut_agree
#print axioms PearlDoCalculus.Ctf.mediation
#print axioms Examples.Ctf.kernels_not_determine
#print axioms Examples.Ctf.pns_check
#print axioms Examples.Ctf.ett_check
#print axioms Examples.Ctf.ett_identifiable
#print axioms Examples.Ctf.bow_ett_check
#print axioms Examples.Ctf.bow_eff_check
#print axioms Examples.CtfGraph.fig_check
#print axioms Examples.CtfGraph.fig2_check
#print axioms Examples.CtfGraph.incons_makeCg
#print axioms Examples.CtfIdStar.g1_witness
#print axioms Examples.CtfIdStar.g2_witness
#print axioms Examples.CtfIdStar.pns_not_identifiable
#print axioms Examples.IdcStarG4.g4_witness
