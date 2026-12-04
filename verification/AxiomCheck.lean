/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude

Axiom check: verifies that the main results rest only on Mathlib's three standard
axioms (`propext`, `Classical.choice`, `Quot.sound`), without `sorryAx`.

Together with `verification/AuditFinal.lean` (the public results of `docs/history/CLEANUP.md`) it
covers every declaration named in the results table of `HANDOFF.md`, section 1, and the
three public definitions. Since v4.213 the modules themselves contain no `#print axioms`
lines; these two files are where the axioms are checked. Since v4.307 the last section
covers the main results since v4.285 (the simplification of the identifying formula, the
hedge witness, and A1 to A7 of the ADMG phase); since v4.318 a section covers phase 2
(overlapping queries, the completeness of m-separation, the Verma converse), and since
v4.330 one covers phase 3 (fixing, the nested Markov property, the bridge to c-factors
and the ID check, the Verma constraint as a nested independence), and since v4.343 one
covers phase 3b (the general invariance theorem, the nested factorization, A8 and the law
statements for every latent DAG). The output
is recorded in `verification/axiom_check_output.txt`.

Run with: lake env lean verification/AxiomCheck.lean
-/
import PearlDoCalculus

/-! ## Lemmas of the soundness and adjustment layers -/

#print axioms PearlDoCalculus.backdoor_general
#print axioms PearlDoCalculus.FrontDoorModel.frontdoor_structural
#print axioms PearlDoCalculus.FrontDoorModel.frontdoor_X_cancellation
#print axioms PearlDoCalculus.FrontDoorModel.frontdoor_adjustment_observable
#print axioms PearlDoCalculus.condIndep_of_product_form
#print axioms PearlDoCalculus.jointUpTo_factorizes
#print axioms PearlDoCalculus.joint_splits

/-! ## The public definitions (their statements are checked by `AuditFinal.lean`) -/

#print axioms Identification.Identifiable
#print axioms IdAlgo.idCheck
#print axioms Hedge.IsHedge

/-! ## The results table of `HANDOFF.md`, section 1, in its order

The entries that `AuditFinal.lean` already checks are not repeated. -/

#print axioms DSepSound.dsep_sound
#print axioms WalkPath.dsep_sound_path
#print axioms SetSound.dsep_sound_set
#print axioms Completeness.dsep_complete
#print axioms Completeness.dsepPath_iff
#print axioms DoCalculus.rule1
#print axioms DoCalculus.rule2
#print axioms Rule3Flag.rule3_general
#print axioms Completeness.rule1_iff
#print axioms Completeness.rule2_iff
#print axioms Completeness.rule3_iff
#print axioms Completeness.rule3_iff_nonanc
#print axioms Completeness.rule3_complete_root
#print axioms Completeness.rule3_complete_chaincopy
#print axioms Completeness.rule3_complete_set
#print axioms Identification.backdoor_identifiable
#print axioms Identification.frontdoor_identifiable
#print axioms Identification.observed_identifiable
#print axioms Identification.Bow.bow_not_identifiable
#print axioms Identification.BowEmbedded.bow_not_identifiable_general
#print axioms Identification.HedgeChain.not_identifiable
#print axioms Identification.HedgeTemplate.not_identifiable
#print axioms Identification.PathTree.not_identifiable
#print axioms Identification.LatentTree.not_identifiable
#print axioms Identification.MultiRoot.not_identifiable
#print axioms Identification.RootPath.not_identifiable
#print axioms Identification.RootTree.not_identifiable
#print axioms Identification.RootTree.embedded_not_identifiable
#print axioms Identification.Identifiable.mono_Y
#print axioms Identification.not_identifiable_of_mem
#print axioms Identification.CFactor.marginal_factor
#print axioms Identification.CFactor.Q_split
#print axioms Identification.CFactor.Q_prod
#print axioms Identification.CFactor.marginal_prod
#print axioms Identification.CFactor.do_marginal_factor
#print axioms Identification.CFactor.Q_causal
#print axioms Identification.CFactor.Q_identifiable
#print axioms Identification.CFactor.Q_step
#print axioms Identification.CFactor.tian_identifiable
#print axioms Identification.CFactor.tian_formula
#print axioms Identification.CFactor.tian_identifiable_ccomp
#print axioms Identification.CFactor.tian_identifiable_set_of_closed
#print axioms Identification.CFactor.tian_identifiable_sets
#print axioms Identification.CFactor.not_ident_of_child
#print axioms Identification.CFactor.Q_marg
#print axioms Identification.CFactor.Q_ident_within
#print axioms Identification.CFactor.IdentifyDerives
#print axioms Identification.CFactor.identifyDerives_sound
#print axioms Identification.CFactor.identifyDerives_ident
#print axioms Identification.CFactor.id_sound
#print axioms Identification.CFactor.id_sound_anc
#print axioms Identification.CFactor.fiber_eq
#print axioms Identification.CFactor.Q_local
#print axioms Identification.CFactor.verma_sum
#print axioms IdAlgo.identifyTop_sound
#print axioms IdAlgo.ccIn_eq
#print axioms Examples.IdRecursion.idG_identifiable
#print axioms Examples.IdRecursion.idG_not_tian_sets
#print axioms IdAlgo.idG_identifiable_of_idCheck
#print axioms IdAlgo.bow_idCheck
#print axioms Idc.IdentifiableCond
#print axioms Idc.doModel_doModel_marginal
#print axioms Hedge.idCheck_false_meets
#print axioms Hedge.stuck_meets_X
#print axioms Hedge.identifyN_false
#print axioms Hedge.bow_hedge
#print axioms Hedge.nxt
#print axioms Hedge.hedge_nxt
#print axioms Hedge.hedge_reaches_root
#print axioms Hedge.hedge_rootOf
#print axioms Completeness.condIndep_single

/-! ## The main results since v4.285

The simplification of the identifying formula (v4.290–v4.294), the hedge witness
(v4.296–v4.298), and the ADMG phase, A1 to A7 (v4.301–v4.306). -/

-- simplification by proved steps
#print axioms Formula.simplify_derives
#print axioms Formula.idFormulaS_derives
#print axioms Formula.idcFormulaS_derives
-- T1, T2: the simplified front-door and back-door formulas are the textbook ones
#print axioms Examples.FormulaExamples.fd_simplified
#print axioms Examples.FormulaExamples.bd_simplified

-- the hedge witness
#print axioms Hedge.cconn_iff_ccIn
#print axioms Hedge.isHedge_iff
#print axioms Hedge.instDecidableIsHedge
#print axioms Hedge.hedge_of_stuck
#print axioms Hedge.hedgeFrom_spec
#print axioms Hedge.hedgeFrom_isSome_iff
#print axioms Hedge.hedgeFrom_isSome
#print axioms Examples.HedgeWitness.bow_hedges

-- ADMGs: A1, the projection of the exogenous form
#print axioms PearlDoCalculus.ADMG.proj_exo
-- A2, m-separation is d-separation in the canonical DAG
#print axioms PearlDoCalculus.ADMG.msep_iff_ball
#print axioms PearlDoCalculus.ADMG.dsep_iff_msep_ofDAG
#print axioms PearlDoCalculus.ADMG.msep_iff_dsep
-- A3, d-separation of observed sets in G, in the projection and in exo G U
#print axioms PearlDoCalculus.ADMG.dsep_iff_msep_proj
#print axioms PearlDoCalculus.ADMG.dsep_obs_exo
#print axioms PearlDoCalculus.ADMG.dsepSet_obs_exo
-- A4, the backward embedding
#print axioms PearlDoCalculus.ADMG.exo_embed
#print axioms PearlDoCalculus.ADMG.identifiable_exo_of_embed
#print axioms PearlDoCalculus.ADMG.not_identifiable_of_exo
-- A5, the ID check on G and on exo G U
#print axioms PearlDoCalculus.ADMG.identifyTop_iff
#print axioms PearlDoCalculus.ADMG.identifyTop_exo
#print axioms PearlDoCalculus.ADMG.idCheck_exo
-- A6, completeness of ID without root latents
#print axioms PearlDoCalculus.ADMG.idCheck_iff_general
-- A7, completeness of IDC without root latents
#print axioms PearlDoCalculus.ADMG.movedSet_exo
#print axioms PearlDoCalculus.ADMG.idcCheck_exo
#print axioms PearlDoCalculus.ADMG.identifiableCond_exo_of_embed
#print axioms PearlDoCalculus.ADMG.idcCheck_iff_general

/-! ## Phase 2 (v4.311–v4.317) -/

-- overlapping queries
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
-- the completeness of m-separation
#print axioms PearlDoCalculus.ADMG.msepSet_proj_iff_dsepSet
#print axioms PearlDoCalculus.ADMG.msepSet_proj_iff
#print axioms PearlDoCalculus.ADMG.condIndep_of_msepSet_proj
#print axioms PearlDoCalculus.ADMG.msepSet_iff_dsepSet
#print axioms PearlDoCalculus.ADMG.msepSet_iff
-- the Verma converse
#print axioms VermaConverse.implied_pair_iff
#print axioms VermaConverse.implied_dsep
#print axioms VermaConverse.vermaF_eq_vermaL
#print axioms VermaConverse.vermaL_eq_Q
#print axioms VermaConverse.Q_M'
#print axioms VermaConverse.vermaSum_M'
#print axioms VermaConverse.vermaSum_M0
#print axioms VermaConverse.verma_converse_bool
#print axioms VermaConverse.verma_converse

/-! ## Phase 3 (v4.321–v4.329) -/

-- fixing on graphs
#print axioms PearlDoCalculus.ADMG.fixable_mono
#print axioms PearlDoCalculus.ADMG.exists_fixable
#print axioms PearlDoCalculus.ADMG.reachCheck_iff
#print axioms PearlDoCalculus.ADMG.intrinsic_of_district
#print axioms PearlDoCalculus.ADMG.idCheckF_iff_reachable
-- fixing a latent-DAG law gives Tian's c-factors
#print axioms PearlDoCalculus.Nested.fixK_Q
#print axioms PearlDoCalculus.Nested.fixSeqK_eq_Q
#print axioms PearlDoCalculus.Nested.fixSeqK_invariant_lat
#print axioms PearlDoCalculus.Nested.fixSeqK_eq_do
#print axioms PearlDoCalculus.Nested.fixSet_factor_lat
#print axioms PearlDoCalculus.Nested.nestedFactorizes_lat
#print axioms Examples.Nested.twoFix_invariant
-- the ID check read through fixing
#print axioms PearlDoCalculus.ADMG.reachable_iff_goodF
#print axioms PearlDoCalculus.Nested.identifyTop_latClose
#print axioms PearlDoCalculus.Nested.idCheck_eq_idCheckF
#print axioms PearlDoCalculus.Nested.idCheckF_iff
-- laws of latent DAGs are globally nested Markov
#print axioms PearlDoCalculus.ADMG.hub_connect
#print axioms PearlDoCalculus.ADMG.augW_split
#print axioms PearlDoCalculus.Nested.fixG_proj
#print axioms PearlDoCalculus.Nested.funOf_lat
#print axioms PearlDoCalculus.Nested.nestedMarkov_lat
-- the Verma constraint as a nested independence
#print axioms Nested.Verma.fix_acb
#print axioms Nested.Verma.fix_acb_vermaL
#print axioms Nested.Verma.fix_order_matters
#print axioms Nested.Verma.verma_nested
#print axioms Nested.Verma.verma_nested_iff
#print axioms Nested.Verma.verma_of_nestedMarkov
#print axioms Nested.Verma.nested_converse

/-! ## Phase 3b (v4.334–v4.342) -/

-- with nothing fixed, a nested independence is an ordinary one
#print axioms PearlDoCalculus.ADMG.kIndep_empty_iff
#print axioms PearlDoCalculus.Nested.kIndep_obsK_iff
#print axioms PearlDoCalculus.Nested.condIndep_of_nestedMarkov
#print axioms PearlDoCalculus.Nested.condIndep_of_msep_lat
-- the kernel calculus and local separations
#print axioms PearlDoCalculus.ADMG.posKern_fixK
#print axioms PearlDoCalculus.ADMG.cross_of_kIndep
#print axioms PearlDoCalculus.ADMG.local_msep
#print axioms PearlDoCalculus.ADMG.swap_msep
-- district factors and their order independence
#print axioms PearlDoCalculus.ADMG.prod_distK
#print axioms PearlDoCalculus.ADMG.distK_order
#print axioms PearlDoCalculus.ADMG.nestedFactorizesK_of_nestedMarkov
#print axioms PearlDoCalculus.ADMG.nestedFactorizes_of_nestedMarkov
-- fixing two vertices in either order
#print axioms PearlDoCalculus.ADMG.chainK_friendly
#print axioms PearlDoCalculus.ADMG.chainK_fixK
#print axioms PearlDoCalculus.ADMG.divisor_eq_distK
#print axioms PearlDoCalculus.ADMG.fixK_comm
-- the general invariance theorem
#print axioms PearlDoCalculus.ADMG.fixSeqK_invariant
#print axioms PearlDoCalculus.ADMG.fixSet_eq
#print axioms PearlDoCalculus.ADMG.fixSet_factor
#print axioms Examples.Nested3b.twoFix_invariant_nested
-- a nested factorization is nested Markov
#print axioms PearlDoCalculus.ADMG.famClosure_disjoint
#print axioms PearlDoCalculus.ADMG.funOf_of_split
#print axioms PearlDoCalculus.ADMG.fixK_childless
#print axioms PearlDoCalculus.ADMG.margin_seq
#print axioms PearlDoCalculus.ADMG.nestedMarkov_of_nestedFactorizes
#print axioms PearlDoCalculus.ADMG.nestedMarkov_iff_nestedFactorizes
#print axioms PearlDoCalculus.ADMG.nestedFactorizes_iff_K
-- A8, the representation on the exogenous form
#print axioms PearlDoCalculus.ADMG.sum_respLaw
#print axioms PearlDoCalculus.ADMG.fullJoint_represent
#print axioms PearlDoCalculus.ADMG.fullJoint_do_represent
#print axioms PearlDoCalculus.ADMG.exo_represent
-- the law statements for every latent DAG
#print axioms PearlDoCalculus.ADMG.nestedMarkov_of_relab
#print axioms PearlDoCalculus.Nested.obsK_represent
#print axioms PearlDoCalculus.Nested.nestedMarkov_general
#print axioms PearlDoCalculus.Nested.fixSeqK_eq_do_general
#print axioms PearlDoCalculus.Nested.idCheck_eq_idCheckF_general
-- sanity
#print axioms Examples.Nested3b.verma_a_c_b
#print axioms Examples.Nested3b.cross_no_common_order
#print axioms Examples.Nested3b.chainLat_nestedMarkov
