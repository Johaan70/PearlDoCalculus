/-
The frozen statements of phase 2 (v4.311–v4.317): queries whose sets overlap, the
completeness of m-separation, and the converse of the Verma constraint.
`scripts/check_phases.sh` runs this file and compares its output with
`verification/statements_phase2.txt` (see `verification/phases.txt`). No later step may
change any line of that output; only the owner changes this file and the reference.

The definitions printed are those the statements depend on and that
`verification/PublicStatements.lean` and `verification/StatementsPhase1.lean` do not
already freeze (`blockedAux` by its defining equation, since `#print` shows its structural
recursion as `brecOn`). The `#print axioms` lines freeze the axioms as well.

`pp.proofs false` (Lean's default, set here explicitly) prints compound proofs as `⋯`. Proofs
that Lean lifts out of a definition body into auxiliary lemmas print by name:
`Examples.Overlap.ovG._proof_1`, `VermaConverse.vG'._proof_1` and `VermaConverse.vermaL._proof_1`
to `_proof_4`. They are numbered within their declaration, and no option turns the lifting
off for definitions.
-/
import PearlDoCalculus

set_option pp.fullNames true
set_option pp.proofs false

/-! ## Definitions -/

-- ADMGs, m-separation, the latent projection and the canonical DAG (phase 1, used here)
#print PearlDoCalculus.ADMG
#print PearlDoCalculus.ADMG.Reaches
#print PearlDoCalculus.ADMG.MWalk
#print PearlDoCalculus.ADMG.pass
#print PearlDoCalculus.ADMG.blocksAt
#check @PearlDoCalculus.ADMG.blockedAux.eq_def
#print PearlDoCalculus.ADMG.MSep
#print PearlDoCalculus.ADMG.MSepSet
#print PearlDoCalculus.ADMG.latEdge
#print PearlDoCalculus.ADMG.latReach
#print PearlDoCalculus.ADMG.proj
#print PearlDoCalculus.ADMG.obsSet
#print PearlDoCalculus.ADMG.canonEdge
#print PearlDoCalculus.ADMG.canon
-- the computed IDC check (in `idcCheck_overlap_incomplete`)
#print Computable.moveRoundC
#print Computable.movedSetC
#print Computable.idcCheckC
-- new in phase 2
#print PearlDoCalculus.ADMG.idcCheckN
#print Examples.Overlap.ovG
#print VermaConverse.vG'
#print VermaConverse.Implied
#print VermaConverse.vermaL
#print VermaConverse.vα
#print VermaConverse.castE
#print VermaConverse.obsLaw

/-! ## Statements -/

-- overlapping queries (v4.311–v4.313)
#check @Computable.idcCheckC_eq
#check @PearlDoCalculus.ADMG.marginal_doModel_sdiff
#check @PearlDoCalculus.ADMG.identifiable_sdiff_iff
#check @PearlDoCalculus.ADMG.idCheck_sdiff
#check @PearlDoCalculus.ADMG.idCheck_iff_overlap
#check @PearlDoCalculus.ADMG.identifiableCond_congr
#check @PearlDoCalculus.ADMG.idcCheck_sdiff_X
#check @PearlDoCalculus.ADMG.idcCheckN_iff
#check @PearlDoCalculus.ADMG.idcCheckN_eq
#check @PearlDoCalculus.ADMG.idcCheck_iff_overlapXW
#check @Examples.Overlap.idcCheck_overlap_incomplete

-- the completeness of m-separation (v4.314)
#check @PearlDoCalculus.ADMG.msepSet_proj_iff_dsepSet
#check @PearlDoCalculus.ADMG.msepSet_proj_iff
#check @PearlDoCalculus.ADMG.condIndep_of_msepSet_proj
#check @PearlDoCalculus.ADMG.msepSet_iff_dsepSet
#check @PearlDoCalculus.ADMG.msepSet_iff

-- the Verma converse (v4.315–v4.317)
#check @VermaConverse.implied_pair_iff
#check @VermaConverse.implied_dsep
#check @VermaConverse.vermaF_eq_vermaL
#check @VermaConverse.vermaL_eq_Q
#check @VermaConverse.verma_converse_bool
#check @VermaConverse.verma_converse

/-! ## Axioms -/

#print axioms Computable.idcCheckC_eq
#print axioms PearlDoCalculus.ADMG.marginal_doModel_sdiff
#print axioms PearlDoCalculus.ADMG.identifiable_sdiff_iff
#print axioms PearlDoCalculus.ADMG.idCheck_sdiff
#print axioms PearlDoCalculus.ADMG.idCheck_iff_overlap
#print axioms PearlDoCalculus.ADMG.identifiableCond_congr
#print axioms PearlDoCalculus.ADMG.idcCheck_sdiff_X
#print axioms PearlDoCalculus.ADMG.idcCheckN_iff
#print axioms PearlDoCalculus.ADMG.idcCheckN_eq
#print axioms PearlDoCalculus.ADMG.idcCheck_iff_overlapXW
#print axioms Examples.Overlap.idcCheck_overlap_incomplete
#print axioms PearlDoCalculus.ADMG.msepSet_proj_iff_dsepSet
#print axioms PearlDoCalculus.ADMG.msepSet_proj_iff
#print axioms PearlDoCalculus.ADMG.condIndep_of_msepSet_proj
#print axioms PearlDoCalculus.ADMG.msepSet_iff_dsepSet
#print axioms PearlDoCalculus.ADMG.msepSet_iff
#print axioms VermaConverse.implied_pair_iff
#print axioms VermaConverse.implied_dsep
#print axioms VermaConverse.vermaF_eq_vermaL
#print axioms VermaConverse.vermaL_eq_Q
#print axioms VermaConverse.verma_converse_bool
#print axioms VermaConverse.verma_converse
