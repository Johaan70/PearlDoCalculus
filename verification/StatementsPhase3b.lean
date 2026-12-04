/-
The frozen statements of phase 3b (v4.332–v4.344): the general invariance theorem for every
positive nested Markov law, the equivalence of the global nested Markov property with the
nested factorization, the representation of latents with parents (A8), and the law
statements of phase 3 for every latent DAG. `scripts/check_phases.sh` runs this file and
compares its output with `verification/statements_phase3b.txt` (see
`verification/phases.txt`). No later step may change any line of that output; only the
owner changes this file and the reference.

The definitions printed are those the statements depend on and that
`verification/PublicStatements.lean` and `StatementsPhase1.lean` to `StatementsPhase3.lean`
do not already freeze (`preL` and `evalL` by their defining equations, since `#print`
shows their recursion as `brecOn` and `WellFounded.fix`). `NestedFactorizes` and `fixSet`,
defined in phase 3 but not frozen there, are frozen now with the theorems that test them.
The `#print axioms` lines freeze the axioms as well.
-/
import PearlDoCalculus

set_option pp.fullNames true
set_option pp.proofs false

/-! ## Definitions -/

-- the nested factorization
#print PearlDoCalculus.ADMG.DependsOn
#print PearlDoCalculus.ADMG.NestedFactorizes
#print PearlDoCalculus.ADMG.NestedFactorizesK
-- fixing by sets
#print PearlDoCalculus.ADMG.fixSet
-- the factor calculus
#print PearlDoCalculus.ADMG.PosKern
#print PearlDoCalculus.ADMG.condK
#check @PearlDoCalculus.ADMG.preL.eq_def
#print PearlDoCalculus.ADMG.chainK
#print PearlDoCalculus.ADMG.distK
#print PearlDoCalculus.ADMG.IsAncestral
#print PearlDoCalculus.ADMG.IsTopo
-- the separator
#print PearlDoCalculus.ADMG.MAdj
#print PearlDoCalculus.ADMG.famClosure
-- conditional independence of a joint law
#print Graphoid.marg
#print Graphoid.CondIndep
-- A8: response functions on the exogenous form
#print PearlDoCalculus.ADMG.exo
#print PearlDoCalculus.ADMG.RIn
#print PearlDoCalculus.ADMG.respTypes
#print PearlDoCalculus.ADMG.wrapV
#print PearlDoCalculus.ADMG.wrapR
#print PearlDoCalculus.ADMG.PaClosed
#check @PearlDoCalculus.ADMG.evalL.eq_def
#print PearlDoCalculus.ADMG.toPa
#print PearlDoCalculus.ADMG.respLaw
#print PearlDoCalculus.ADMG.represent
-- the example graphs
#print Examples.Nested3b.cross
#print Examples.Nested.twoFix
#print Verma.vG
#print Examples.ADMGExamples.chainLatG
#print Examples.ADMGExamples.chainLatU

/-! ## Statements -/

-- item 4: with nothing fixed, a nested independence is an ordinary one
#check @PearlDoCalculus.ADMG.kIndep_empty_iff
#check @PearlDoCalculus.Nested.kIndep_obsK_iff
#check @PearlDoCalculus.Nested.condIndep_of_nestedMarkov
-- item 1: the general invariance theorem
#check @PearlDoCalculus.ADMG.local_msep
#check @PearlDoCalculus.ADMG.prod_distK
#check @PearlDoCalculus.ADMG.distK_order
#check @PearlDoCalculus.ADMG.fixK_comm
#check @PearlDoCalculus.ADMG.fixSeqK_invariant
#check @PearlDoCalculus.ADMG.fixSet_eq
#check @PearlDoCalculus.ADMG.fixSet_factor
-- item 2: nested Markov iff nested factorization
#check @PearlDoCalculus.ADMG.nestedFactorizes_of_nestedMarkov
#check @PearlDoCalculus.ADMG.famClosure_disjoint
#check @PearlDoCalculus.ADMG.nestedMarkov_of_nestedFactorizes
#check @PearlDoCalculus.ADMG.nestedMarkov_iff_nestedFactorizes
#check @PearlDoCalculus.ADMG.nestedFactorizes_iff_K
-- item 3: A8 and the law statements for every latent DAG
#check @PearlDoCalculus.ADMG.exo_represent
#check @PearlDoCalculus.Nested.nestedMarkov_general
#check @PearlDoCalculus.Nested.fixSeqK_eq_do_general
#check @PearlDoCalculus.Nested.idCheck_eq_idCheckF_general
-- sanity
#check @Examples.Nested3b.verma_a_c_b
#check @Examples.Nested3b.cross_facts
#check @Examples.Nested3b.cross_no_common_order
#check @Examples.Nested3b.twoFix_invariant_nested
#check @Examples.Nested3b.chainLat_not_root
#check @Examples.Nested3b.chainLat_exoParents_y
#check @Examples.Nested3b.chainLat_nestedMarkov

/-! ## Axioms -/

#print axioms PearlDoCalculus.ADMG.kIndep_empty_iff
#print axioms PearlDoCalculus.Nested.kIndep_obsK_iff
#print axioms PearlDoCalculus.Nested.condIndep_of_nestedMarkov
#print axioms PearlDoCalculus.ADMG.local_msep
#print axioms PearlDoCalculus.ADMG.prod_distK
#print axioms PearlDoCalculus.ADMG.distK_order
#print axioms PearlDoCalculus.ADMG.fixK_comm
#print axioms PearlDoCalculus.ADMG.fixSeqK_invariant
#print axioms PearlDoCalculus.ADMG.fixSet_eq
#print axioms PearlDoCalculus.ADMG.fixSet_factor
#print axioms PearlDoCalculus.ADMG.nestedFactorizes_of_nestedMarkov
#print axioms PearlDoCalculus.ADMG.famClosure_disjoint
#print axioms PearlDoCalculus.ADMG.nestedMarkov_of_nestedFactorizes
#print axioms PearlDoCalculus.ADMG.nestedMarkov_iff_nestedFactorizes
#print axioms PearlDoCalculus.ADMG.nestedFactorizes_iff_K
#print axioms PearlDoCalculus.ADMG.exo_represent
#print axioms PearlDoCalculus.Nested.nestedMarkov_general
#print axioms PearlDoCalculus.Nested.fixSeqK_eq_do_general
#print axioms PearlDoCalculus.Nested.idCheck_eq_idCheckF_general
#print axioms Examples.Nested3b.verma_a_c_b
#print axioms Examples.Nested3b.cross_facts
#print axioms Examples.Nested3b.cross_no_common_order
#print axioms Examples.Nested3b.twoFix_invariant_nested
#print axioms Examples.Nested3b.chainLat_not_root
#print axioms Examples.Nested3b.chainLat_exoParents_y
#print axioms Examples.Nested3b.chainLat_nestedMarkov
