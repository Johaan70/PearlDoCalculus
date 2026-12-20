/-
The statements marked [proved] in `docs/reviewers-guide.md` that no earlier frozen file
prints: P2 (the do-calculus is complete for identification), P3 in its own form
(`Idc.idcCheck_iff`), the equality of the tabled IDC* with merging and the original
(section 2.2), and the theorems on the examples of section 5, which refute conjecture R.
`scripts/check_phases.sh` runs this file and compares its output with
`verification/statements_guide2.txt` (see `verification/phases.txt`). No later step may
change any line of that output; only the owner changes this file and the reference.

The definitions printed are those the 32 statements depend on and that
`verification/PublicStatements.lean`, the phase files and `verification/StatementsGuide.lean`
do not already print (recursive ones by their defining equations). Left out: decidability,
finiteness and equality instances, which cannot change what a statement says, and the
compiler's auxiliary definitions. The `#print axioms` lines freeze the axioms as well.
-/
import PearlDoCalculus

set_option pp.fullNames true
set_option pp.proofs false

/-! ## Definitions under P2 -/

-- IDENTIFY, which the ID check calls for each c-component
#check @IdAlgo.identifyN.eq_def
#print IdAlgo.identifyTop
-- d-separation, the side condition of the three rules
#print PearlDoCalculus.DAG.Walk
#check @PearlDoCalculus.DAG.Walk.support.eq_def
#print PearlDoCalculus.DAG.Walk.IsPath
#print PearlDoCalculus.DAG.Reaches
#print PearlDoCalculus.DAG.Incoming
#check @PearlDoCalculus.DAG.Walk.blockedAux.eq_def
#print PearlDoCalculus.DAG.Walk.Blocked
#print PearlDoCalculus.DAG.DSeparatedPath
#print SetSound.DSeparatedSet
-- the set `Z(W)` of rule 3
#print PearlDoCalculus.ancestors
#print Rule3.Z2
-- the query, and the side conditions of the probability steps
#print DoCalc.Expr.query
#check @DoCalc.Expr.free.eq_def
#check @DoCalc.Expr.Positive.eq_def

/-! ## Definitions of IDC* with merging, tabled -/

#print PearlDoCalculus.Ctf.tabGet
#print PearlDoCalculus.Ctf.tabAtom
#print PearlDoCalculus.Ctf.tabQ
#print PearlDoCalculus.Ctf.tabCopy
#print PearlDoCalculus.Ctf.rwAtomT
#check @PearlDoCalculus.Ctf.rwSeqT.eq_def
#print PearlDoCalculus.Ctf.mergeStepT
#print PearlDoCalculus.Ctf.varsT
#print PearlDoCalculus.Ctf.test4K
#check @PearlDoCalculus.Ctf.idcRunMN.eq_def
#print PearlDoCalculus.Ctf.idcRunM
#print PearlDoCalculus.Ctf.idcStarMT

/-! ## Diagrams and queries of the examples -/

-- B11 (section 5.2)
#print Examples.RCounter.chain
#print Examples.RCounter.chain03
#print Examples.RCounter.setAt
#print Examples.RCounter.gamma
#print Examples.RCounter.delta
#print Examples.RCounter.Shape
#print Examples.RCounter.Cop
#print Examples.RCounter.Facts
-- s1 and s2 (section 5.3)
#print Examples.MergeRewrite.emp
#print Examples.MergeRewrite.s01
#print Examples.MergeRewrite.med3
#print Examples.MergeRewrite.γ1
#print Examples.MergeRewrite.δ1
#print Examples.MergeRewrite.γ2
#print Examples.MergeRewrite.δ2
-- B15 (section 5.4)
#print Examples.DeltaSplit.g15
#print Examples.DeltaSplit.U15
#print Examples.DeltaSplit.emp
#print Examples.DeltaSplit.s3
#print Examples.DeltaSplit.s3'
#print Examples.DeltaSplit.gamma15
#print Examples.DeltaSplit.delta15
#print Examples.DeltaSplit.E1
#print Examples.DeltaSplit.E2
#print Examples.DeltaSplit.deltaA
#print Examples.DeltaSplit.deltaB

/-! ## Statements -/

-- P2
#check @DoCalc.docalc_triangle
-- P3, with latent variables that have no parents
#check @Idc.idcCheck_iff
-- section 2.2, K3
#check @PearlDoCalculus.Ctf.idcStarMT_eq
-- section 5.2, B11
#check @Examples.RCounter.idcStarA_chain
#check @Examples.RCounter.residual_chain
#check @Examples.RCounter.identifiable_chain
#check @Examples.RCounter.idcStarA_chain03
#check @Examples.RCounter.residual_chain03
#check @Examples.RCounter.identifiable_chain03
-- the two diagrams of B11 satisfy the hypotheses of the next four theorems
#check @Examples.RCounter.shape_chain
#check @Examples.RCounter.facts_chain
#check @Examples.RCounter.shape_chain03
#check @Examples.RCounter.facts_chain03
#check @Examples.RCounter.possible
#check @Examples.RCounter.holds_joint_iff
#check @Examples.RCounter.cond_eq
#check @Examples.MergeRewrite.merged_b11
-- section 5.3, s1 and s2
#check @Examples.IdcStarANo.idcStarA_s1
#check @Examples.IdcStarANo.residual_s1
#check @Examples.MergeRewrite.identifiable_s1
#check @Examples.IdcStarANo.idcStarA_s2
#check @Examples.IdcStarANo.residual_s2
#check @Examples.MergeRewrite.identifiable_s2
-- section 5.4, B15
#check @Examples.IdcStarANo.idcStarA_01
#check @Examples.IdcStarANo.residual_01
#check @Examples.DeltaSplit.identifiable_01
#check @Examples.IdcStarANo.idcStarA_10
#check @Examples.IdcStarANo.residual_10
#check @Examples.DeltaSplit.identifiable_10
#check @Examples.DeltaSplit.merged_v2
#check @Examples.DeltaSplit.merged_v3
#check @Examples.DeltaSplit.holds_delta15

/-! ## Axioms -/

#print axioms DoCalc.docalc_triangle
#print axioms Idc.idcCheck_iff
#print axioms PearlDoCalculus.Ctf.idcStarMT_eq
#print axioms Examples.RCounter.idcStarA_chain
#print axioms Examples.RCounter.residual_chain
#print axioms Examples.RCounter.identifiable_chain
#print axioms Examples.RCounter.idcStarA_chain03
#print axioms Examples.RCounter.residual_chain03
#print axioms Examples.RCounter.identifiable_chain03
#print axioms Examples.RCounter.shape_chain
#print axioms Examples.RCounter.facts_chain
#print axioms Examples.RCounter.shape_chain03
#print axioms Examples.RCounter.facts_chain03
#print axioms Examples.RCounter.possible
#print axioms Examples.RCounter.holds_joint_iff
#print axioms Examples.RCounter.cond_eq
#print axioms Examples.MergeRewrite.merged_b11
#print axioms Examples.IdcStarANo.idcStarA_s1
#print axioms Examples.IdcStarANo.residual_s1
#print axioms Examples.MergeRewrite.identifiable_s1
#print axioms Examples.IdcStarANo.idcStarA_s2
#print axioms Examples.IdcStarANo.residual_s2
#print axioms Examples.MergeRewrite.identifiable_s2
#print axioms Examples.IdcStarANo.idcStarA_01
#print axioms Examples.IdcStarANo.residual_01
#print axioms Examples.DeltaSplit.identifiable_01
#print axioms Examples.IdcStarANo.idcStarA_10
#print axioms Examples.IdcStarANo.residual_10
#print axioms Examples.DeltaSplit.identifiable_10
#print axioms Examples.DeltaSplit.merged_v2
#print axioms Examples.DeltaSplit.merged_v3
#print axioms Examples.DeltaSplit.holds_delta15
