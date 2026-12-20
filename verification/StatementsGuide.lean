/-
The frozen statements P9, P10 and P12 to P17 of `docs/reviewers-guide.md` (conditional
counterfactual queries): soundness and exactness of IDC* without and with merging, the
merges and the two rewriting theorems, and Lemma J; with the forms of P9, P10, P12 and P13 for
every latent DAG (`_exo`). `scripts/check_phases.sh` runs this file and compares its output
with `verification/statements_guide.txt` (see `verification/phases.txt`). No later step may
change any line of that output; only the owner changes this file and the reference.

The definitions printed are those the twelve statements depend on and that
`verification/PublicStatements.lean` and the phase files do not already print (recursive
ones by their defining equations). Left out: decidability, finiteness and equality
instances, which cannot change what a statement says, and the compiler's auxiliary
definitions. The `#print axioms` lines freeze the axioms as well.
-/
import PearlDoCalculus

set_option pp.fullNames true
set_option pp.proofs false

/-! ## Core definitions that no earlier frozen file prints -/

-- the graph and its ancestors
#print PearlDoCalculus.DAG
#print PearlDoCalculus.DAG.parents
#print IdAlgo.ancStep
#print IdAlgo.ancIn
#print IdAlgo.ccStep
#print IdAlgo.ccIn
#print DoCalculus.cutIn
#print DoCalculus.cutOut
-- the causal model, its joint law and `do`
#print PearlDoCalculus.DAG.CausalModel
#print PearlDoCalculus.DAG.CausalModel.Assignment
#print PearlDoCalculus.DAG.CausalModel.Assignment.restrict
#print PearlDoCalculus.DAG.CausalModel.Assignment.extend
#print PearlDoCalculus.DAG.maxRank
#print PearlDoCalculus.DAG.verticesUpTo
#print PearlDoCalculus.DAG.newAtRank
#check @PearlDoCalculus.DAG.CausalModel.extendOverList.eq_def
#check @PearlDoCalculus.DAG.CausalModel.jointUpTo.eq_def
#print PearlDoCalculus.DAG.CausalModel.fullJoint
#print PearlDoCalculus.DAG.CausalModel.marginal
#print DoCalculus.doModel
-- the computed d-separation of line 4
#print BayesBall.BallDir
#print BayesBall.BallState
#print BayesBall.bbNext
#print Computable.ancSet
#print Computable.startSet
#print Computable.dsepB

/-! ## Definitions of phase 4b -/

-- identifiability for every choice of finite value sets
#print PearlDoCalculus.Ctf.IdcAll
-- IDC* without merging
#print PearlDoCalculus.Ctf.impliedB
#check @PearlDoCalculus.Ctf.dropImpliedAux.eq_def
#print PearlDoCalculus.Ctf.dropImplied
#print PearlDoCalculus.Ctf.line5A
#check @PearlDoCalculus.Ctf.idcStarAN.eq_def
#print PearlDoCalculus.Ctf.idcStarA
#check @PearlDoCalculus.Ctf.line5PairN.eq_def
#print PearlDoCalculus.Ctf.line5Pair
#print PearlDoCalculus.Ctf.Residual
-- the merges and the rewriting
#print PearlDoCalculus.Ctf.Merged
#print PearlDoCalculus.Ctf.Rewrite
#print PearlDoCalculus.Ctf.readsAt
#print PearlDoCalculus.Ctf.SQuery.reads
-- IDC* with merging
#print PearlDoCalculus.Ctf.nodeW
#print PearlDoCalculus.Ctf.forcedW
#check @PearlDoCalculus.Ctf.mergedN.eq_def
#print PearlDoCalculus.Ctf.rwSub
#print PearlDoCalculus.Ctf.rwAtom
#check @PearlDoCalculus.Ctf.rwSeq.eq_def
#check @PearlDoCalculus.Ctf.readsClos.eq_def
#print PearlDoCalculus.Ctf.linkedA
#print PearlDoCalculus.Ctf.mergeStep
#check @PearlDoCalculus.Ctf.idcStarMN.eq_def
#print PearlDoCalculus.Ctf.idcStarM
#check @PearlDoCalculus.Ctf.line5PairMN.eq_def
#print PearlDoCalculus.Ctf.line5PairM
-- the pair of models of Lemma J
#print PearlDoCalculus.Ctf.labs
#print PearlDoCalculus.Ctf.Name
#print PearlDoCalculus.Ctf.nameOfP
#print PearlDoCalculus.Ctf.nameOf
#print PearlDoCalculus.Ctf.slotName
#print PearlDoCalculus.Ctf.sN
#print PearlDoCalculus.Ctf.tab
#print PearlDoCalculus.Ctf.Val
#print PearlDoCalculus.Ctf.nameVal
#print PearlDoCalculus.Ctf.iota
#print PearlDoCalculus.Ctf.Chain
#print PearlDoCalculus.Ctf.Chain.Vals
#print PearlDoCalculus.Ctf.Chain.argN
#print PearlDoCalculus.Ctf.Chain.ybit
#print PearlDoCalculus.Ctf.Chain.sbit
#print PearlDoCalculus.Ctf.Chain.base
#print PearlDoCalculus.Ctf.Chain.Seed
#print PearlDoCalculus.Ctf.Chain.resp
#print PearlDoCalculus.Ctf.Chain.bern
#print PearlDoCalculus.Ctf.Chain.muW
#print PearlDoCalculus.Ctf.Chain.mu
#print PearlDoCalculus.Ctf.seedSCM
#print PearlDoCalculus.Ctf.Chain.model

/-! ## Statements -/

-- P9, and for every latent DAG
#check @PearlDoCalculus.Ctf.idcStarA_sound
#check @PearlDoCalculus.Ctf.idcStarA_sound_exo
-- P10, and for every latent DAG
#check @PearlDoCalculus.Ctf.idcStarA_exact
#check @PearlDoCalculus.Ctf.idcStarA_exact_exo
-- P12, and for every latent DAG
#check @PearlDoCalculus.Ctf.idcStarM_sound
#check @PearlDoCalculus.Ctf.idcStarM_sound_exo
-- P13, and for every latent DAG
#check @PearlDoCalculus.Ctf.idcStarM_exact
#check @PearlDoCalculus.Ctf.idcStarM_exact_exo
-- P14
#check @PearlDoCalculus.Ctf.Merged.eval_eq
-- P15
#check @PearlDoCalculus.Ctf.idcAll_of_rewrite_check
-- P16
#check @PearlDoCalculus.Ctf.idcAll_of_split_check
-- P17
#check @PearlDoCalculus.Ctf.lemmaJ

/-! ## Axioms -/

#print axioms PearlDoCalculus.Ctf.idcStarA_sound
#print axioms PearlDoCalculus.Ctf.idcStarA_sound_exo
#print axioms PearlDoCalculus.Ctf.idcStarA_exact
#print axioms PearlDoCalculus.Ctf.idcStarA_exact_exo
#print axioms PearlDoCalculus.Ctf.idcStarM_sound
#print axioms PearlDoCalculus.Ctf.idcStarM_sound_exo
#print axioms PearlDoCalculus.Ctf.idcStarM_exact
#print axioms PearlDoCalculus.Ctf.idcStarM_exact_exo
#print axioms PearlDoCalculus.Ctf.Merged.eval_eq
#print axioms PearlDoCalculus.Ctf.idcAll_of_rewrite_check
#print axioms PearlDoCalculus.Ctf.idcAll_of_split_check
#print axioms PearlDoCalculus.Ctf.lemmaJ
