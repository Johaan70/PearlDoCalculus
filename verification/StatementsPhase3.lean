/-
The frozen statements of phase 3 (v4.321–v4.330): fixing, the nested Markov property, and
its bridge to Tian's c-factors and the ID check, for laws of DAGs whose latents are roots.
`scripts/check_phases.sh` runs this file and compares its output with
`verification/statements_phase3.txt` (see `verification/phases.txt`). No later step may
change any line of that output; only the owner changes this file and the reference.

The definitions printed are those the statements depend on and that
`verification/PublicStatements.lean`, `StatementsPhase1.lean` and `StatementsPhase2.lean`
do not already freeze (`ValidSeq` and `fixSeqK` by their defining equations, since
`#print` shows their structural recursion as `brecOn`). `NestedFactorizes` is not frozen
(the owner's decision 5): phase 3b is to prove it equivalent to `NestedMarkov` first.
`fixSet` and `fixSet_factor_lat` are not frozen either (the owner's decision at the
freeze): the statements about laws are frozen in the `fixSeqK` form. The `#print axioms`
lines freeze the axioms as well.

The bodies of `Nested.Verma.va` to `vd` print their lifted proofs by name
(`Nested.Verma.va._proof_1`, …), as `VermaConverse.vG'` does in phase 2; no statement
prints one.

Order invariance of the fixed kernels is frozen only for laws of latent-DAG models
(`fixSeqK_invariant_lat`); `fix_order_matters` shows that it fails for other laws.
-/
import PearlDoCalculus

set_option pp.fullNames true
set_option pp.proofs false

/-! ## Definitions -/

-- reachability, by rounds
#print Computable.reachStep
#print Computable.reachSet
-- fixing on graphs
#print PearlDoCalculus.ADMG.fixG
#print PearlDoCalculus.ADMG.desc
#print PearlDoCalculus.ADMG.dis
#print PearlDoCalculus.ADMG.paSet
#print PearlDoCalculus.ADMG.mb
#print PearlDoCalculus.ADMG.Fixable
#check @PearlDoCalculus.ADMG.ValidSeq.eq_def
#print PearlDoCalculus.ADMG.Reachable
#print PearlDoCalculus.ADMG.Intrinsic
#print PearlDoCalculus.ADMG.fixRound
#print PearlDoCalculus.ADMG.reachCheck
#print PearlDoCalculus.ADMG.upOut
#print PearlDoCalculus.ADMG.ystar
#print PearlDoCalculus.ADMG.districtsIn
#print PearlDoCalculus.ADMG.idCheckF
-- fixing on kernels
#print PearlDoCalculus.ADMG.Kern
#print PearlDoCalculus.ADMG.setOn
#print PearlDoCalculus.ADMG.sumOut
#print PearlDoCalculus.ADMG.margK
#print PearlDoCalculus.ADMG.fixK
#check @PearlDoCalculus.ADMG.fixSeqK.eq_def
-- the nested Markov property
#print PearlDoCalculus.ADMG.FunOf
#print PearlDoCalculus.ADMG.KIndep
#print PearlDoCalculus.ADMG.augW
#print PearlDoCalculus.ADMG.KGlobalMarkov
#print PearlDoCalculus.ADMG.NestedMarkov
-- the bridge to latent DAGs
#print PearlDoCalculus.Nested.obsα
#print PearlDoCalculus.Nested.toObs
#print PearlDoCalculus.Nested.obsK
#print PearlDoCalculus.Nested.latClose
-- the Verma ADMG
#print Nested.Verma.Ob
#print Nested.Verma.vA
#print Nested.Verma.va
#print Nested.Verma.vb
#print Nested.Verma.vc
#print Nested.Verma.vd

/-! ## Statements -/

-- fixing on graphs
#check @PearlDoCalculus.ADMG.fixable_mono
#check @PearlDoCalculus.ADMG.exists_fixable
#check @PearlDoCalculus.ADMG.reachCheck_iff
#check @PearlDoCalculus.ADMG.intrinsic_of_district
#check @PearlDoCalculus.ADMG.idCheckF_iff_reachable
-- fixing a latent-DAG law gives Tian's c-factors
#check @PearlDoCalculus.Nested.fixSeqK_eq_Q
#check @PearlDoCalculus.Nested.fixSeqK_invariant_lat
#check @PearlDoCalculus.Nested.fixSeqK_eq_do
-- the ID check read through fixing
#check @PearlDoCalculus.Nested.idCheck_eq_idCheckF
#check @PearlDoCalculus.Nested.idCheckF_iff
-- laws of latent DAGs are nested Markov
#check @PearlDoCalculus.Nested.nestedMarkov_lat
-- the Verma constraint as a nested independence
#check @Nested.Verma.fix_acb
#check @Nested.Verma.fix_acb_vermaL
#check @Nested.Verma.fix_order_matters
#check @Nested.Verma.verma_nested
#check @Nested.Verma.verma_nested_iff
#check @Nested.Verma.verma_of_nestedMarkov
#check @Nested.Verma.nested_converse

/-! ## Axioms -/

#print axioms PearlDoCalculus.ADMG.fixable_mono
#print axioms PearlDoCalculus.ADMG.exists_fixable
#print axioms PearlDoCalculus.ADMG.reachCheck_iff
#print axioms PearlDoCalculus.ADMG.intrinsic_of_district
#print axioms PearlDoCalculus.ADMG.idCheckF_iff_reachable
#print axioms PearlDoCalculus.Nested.fixSeqK_eq_Q
#print axioms PearlDoCalculus.Nested.fixSeqK_invariant_lat
#print axioms PearlDoCalculus.Nested.fixSeqK_eq_do
#print axioms PearlDoCalculus.Nested.idCheck_eq_idCheckF
#print axioms PearlDoCalculus.Nested.idCheckF_iff
#print axioms PearlDoCalculus.Nested.nestedMarkov_lat
#print axioms Nested.Verma.fix_acb
#print axioms Nested.Verma.fix_acb_vermaL
#print axioms Nested.Verma.fix_order_matters
#print axioms Nested.Verma.verma_nested
#print axioms Nested.Verma.verma_nested_iff
#print axioms Nested.Verma.verma_of_nestedMarkov
#print axioms Nested.Verma.nested_converse
