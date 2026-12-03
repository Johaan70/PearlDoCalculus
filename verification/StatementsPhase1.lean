/-
The frozen statements of phase 1 (v4.290–v4.306): the simplification of the identifying
formula, the hedge witness, and the completeness of the ID and IDC checks without root
latents (A6, A7). `scripts/check_phases.sh` runs this file and compares its output with
`verification/statements_phase1.txt`, frozen at v4.309 (see `verification/phases.txt`).
No later step may change any line of that output; only the owner changes this file and the
reference.

The definitions printed (for `DoFree` and `vars`, their defining equations) are those the
statements depend on and that `verification/PublicStatements.lean` does not already
freeze. The `#print axioms` lines freeze the axioms as well: a change from the three
standard axioms shows as a difference.
-/
import PearlDoCalculus

set_option pp.fullNames true

/-! ## Definitions -/

#print Idc.IdentifiableCond
#print Idc.Movable
#print Idc.moveRound
#print Idc.movedSet
#print Idc.idcCheck
#print DoCalc.Expr
#check @DoCalc.Expr.DoFree.eq_def
#check @DoCalc.Expr.vars.eq_def
#print DoCalc.Derives

/-! ## Statements -/

-- the simplification of the identifying formula (v4.290–v4.294)
#check @Formula.simplify_derives
#check @Formula.idFormulaS_derives
#check @Formula.idcFormulaS_derives
#check @Examples.FormulaExamples.fd_simplified
#check @Examples.FormulaExamples.bd_simplified

-- the hedge witness (v4.296–v4.298)
#check @Hedge.cconn_iff_ccIn
#check @Hedge.isHedge_iff
#check @Hedge.hedge_of_stuck
#check @Hedge.hedgeFrom_spec
#check @Hedge.hedgeFrom_isSome_iff
#check @Hedge.hedgeFrom_isSome
#check @Examples.HedgeWitness.bow_hedges

-- A6 and A7 (v4.305, v4.306)
#check @PearlDoCalculus.ADMG.idCheck_iff_general
#check @PearlDoCalculus.ADMG.idcCheck_iff_general

/-! ## Axioms -/

#print axioms Formula.simplify_derives
#print axioms Formula.idFormulaS_derives
#print axioms Formula.idcFormulaS_derives
#print axioms Examples.FormulaExamples.fd_simplified
#print axioms Examples.FormulaExamples.bd_simplified
#print axioms Hedge.cconn_iff_ccIn
#print axioms Hedge.isHedge_iff
#print axioms Hedge.hedge_of_stuck
#print axioms Hedge.hedgeFrom_spec
#print axioms Hedge.hedgeFrom_isSome_iff
#print axioms Hedge.hedgeFrom_isSome
#print axioms Examples.HedgeWitness.bow_hedges
#print axioms PearlDoCalculus.ADMG.idCheck_iff_general
#print axioms PearlDoCalculus.ADMG.idcCheck_iff_general
