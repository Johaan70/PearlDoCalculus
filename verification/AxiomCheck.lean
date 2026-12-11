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
statements for every latent DAG), and since v4.362 one covers phase 4 (counterfactuals:
the models, the Galles-Pearl axioms, the counterfactual check, make-cg, ID*, the twin
model, IDC* and nested counterfactuals), and since v4.396 one covers phase V's theorem
that identification depends only on the latent projection, and its form on separate
latent types, and since v4.407 one covers phase 4b. The output is recorded in `verification/axiom_check_output.txt`.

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

/-! ## Phase 4 (v4.346–v4.361) -/

-- the model and the link with kernels
#print axioms PearlDoCalculus.Ctf.toCM_ofCM
#print axioms PearlDoCalculus.Ctf.evalAll_eq_iff
#print axioms PearlDoCalculus.Ctf.sum_evalAll
#print axioms PearlDoCalculus.Ctf.prob_world
-- the Galles-Pearl axioms
#print axioms PearlDoCalculus.Ctf.effectiveness
#print axioms PearlDoCalculus.Ctf.eval_eq_of_agrees
#print axioms PearlDoCalculus.Ctf.composition
#print axioms PearlDoCalculus.Ctf.consistency
#print axioms PearlDoCalculus.Ctf.exclusion
#print axioms PearlDoCalculus.Ctf.reversibility
#print axioms PearlDoCalculus.Ctf.prob_consistency
-- subscripts and symbolic queries
#print axioms PearlDoCalculus.Ctf.eval_local_cut
#print axioms PearlDoCalculus.Ctf.ancCut_closed
#print axioms PearlDoCalculus.Ctf.eval_minimize
#print axioms PearlDoCalculus.Ctf.prob_eq_sum
#print axioms PearlDoCalculus.Ctf.minimize_minimize
#print axioms PearlDoCalculus.Ctf.eval_instSub_minimize
-- the counterfactual check, sound
#print axioms PearlDoCalculus.Ctf.keyEqN_sound
#print axioms PearlDoCalculus.Ctf.prob_zero_of_zeroQ
#print axioms PearlDoCalculus.Ctf.prob_eq_ctfVal
#print axioms PearlDoCalculus.Ctf.ctfCheck_sound
#print axioms PearlDoCalculus.Ctf.pr_and_of_disjoint
#print axioms PearlDoCalculus.Ctf.pr_forall_eq_prod
#print axioms PearlDoCalculus.Ctf.pr_factor_eq_marginal
-- the counterfactual check, complete
#print axioms PearlDoCalculus.Ctf.nameOf_eq_of_slots
#print axioms PearlDoCalculus.Ctf.exists_chain
#print axioms PearlDoCalculus.Ctf.Chain.agree
#print axioms PearlDoCalculus.Ctf.Chain.marginal_ne_zero
#print axioms PearlDoCalculus.Ctf.Chain.pr_ge
#print axioms PearlDoCalculus.Ctf.Chain.pr_le
#print axioms PearlDoCalculus.Ctf.ctfCheck_complete
#print axioms PearlDoCalculus.Ctf.ctfCheck_iff
-- latents with parents
#print axioms PearlDoCalculus.Ctf.ctfIdentifiable_of_sim
#print axioms PearlDoCalculus.Ctf.ctfIdentifiable_of_exo
#print axioms PearlDoCalculus.Ctf.ctfIdentifiable_exo_of
#print axioms PearlDoCalculus.Ctf.ctfCheck_iff_exo
-- make-cg and ID*
#print axioms PearlDoCalculus.Ctf.makeCg_merge
#print axioms PearlDoCalculus.Ctf.prob_eq_zero_of_inconsistent
#print axioms PearlDoCalculus.Ctf.line8_eq_def6
#print axioms PearlDoCalculus.Ctf.idStar_eq
#print axioms PearlDoCalculus.Ctf.idStar_iff
#print axioms PearlDoCalculus.Ctf.idStar_iff_exo
#print axioms PearlDoCalculus.Ctf.not_identifiable_iff_cgWitness
-- the twin model and IDC*
#print axioms PearlDoCalculus.Ctf.pr_twin
#print axioms PearlDoCalculus.Ctf.eval_twin
#print axioms PearlDoCalculus.Ctf.marginal_twin
#print axioms PearlDoCalculus.Ctf.marginal_twin_copies
#print axioms PearlDoCalculus.Ctf.twin_rule2
#print axioms PearlDoCalculus.Ctf.holds_iff_copies
#print axioms PearlDoCalculus.Ctf.holds_move_iff
#print axioms PearlDoCalculus.Ctf.ratio_step
#print axioms PearlDoCalculus.Ctf.idcStar_sound
-- nested counterfactuals
#print axioms PearlDoCalculus.Ctf.world_of_plain
#print axioms PearlDoCalculus.Ctf.pr_split
#print axioms PearlDoCalculus.Ctf.cut
#print axioms PearlDoCalculus.Ctf.cut_agree
#print axioms PearlDoCalculus.Ctf.mediation
-- sanity, and the witnesses G1, G2 and G4 (G4: a suspected erratum)
#print axioms Examples.Ctf.kernels_not_determine
#print axioms Examples.Ctf.ett_identifiable
#print axioms Examples.CtfIdStar.g1_witness
#print axioms Examples.CtfIdStar.g2_witness
#print axioms Examples.CtfIdStar.pns_not_identifiable
#print axioms Examples.IdcStarG4.g4_witness

/-! ## Phase V: identification depends only on the latent projection (v4.396) -/

#print axioms PearlDoCalculus.ADMG.idCheckF_congr
#print axioms PearlDoCalculus.ADMG.fullJoint_liftModel
#print axioms PearlDoCalculus.ADMG.doModel_liftModel
#print axioms PearlDoCalculus.ADMG.latReach_merge
#print axioms PearlDoCalculus.ADMG.proj_merge_dir
#print axioms PearlDoCalculus.ADMG.proj_merge_bi
#print axioms PearlDoCalculus.ADMG.idCheck_eq_of_proj
#print axioms PearlDoCalculus.ADMG.effect_eq_of_proj
#print axioms Examples.DiagramExamples.fd_effect_eq

/-! ## Phase V: the same on separate latent types (V4, unit 1b) -/

#print axioms PearlDoCalculus.ADMG.reachSet_map
#print axioms PearlDoCalculus.ADMG.idCheckF_map
#print axioms PearlDoCalculus.ADMG.latReach_liftDAG
#print axioms PearlDoCalculus.ADMG.bi_liftDAG
#print axioms PearlDoCalculus.ADMG.fullJoint_eq_map_pushA
#print axioms PearlDoCalculus.ADMG.marginal_liftModelF
#print axioms PearlDoCalculus.ADMG.marginal_do_liftModelF
#print axioms PearlDoCalculus.ADMG.effect_eq_of_proj_sum
#print axioms Examples.DiagramExamples.fdu_effect_eq

/-! ## Phase 4b, unit B2: noise and larger value sets (v4.407) -/

#print axioms PearlDoCalculus.Ctf.cell_eq_prod
#print axioms PearlDoCalculus.Ctf.agree_iff_pobs
#print axioms PearlDoCalculus.Ctf.pobs_noisy
#print axioms PearlDoCalculus.Ctf.agree_noisy
#print axioms PearlDoCalculus.Ctf.marginal_noisy_ne_zero
#print axioms PearlDoCalculus.Ctf.prob_noisy_ne_zero
#print axioms PearlDoCalculus.Ctf.tendsto_prob_noisyN
#print axioms PearlDoCalculus.Ctf.eventually_div_ne
#print axioms PearlDoCalculus.Ctf.agree_lift
#print axioms PearlDoCalculus.Ctf.prob_lift_instF
#print axioms PearlDoCalculus.Ctf.not_idcCond_enlarge

/-! ## Phase 4b, unit B3: steps that keep the conditional, L1 and L2 (v4.408) -/

#print axioms PearlDoCalculus.Ctf.holds_nUnit
#print axioms PearlDoCalculus.Ctf.holds_enl
#print axioms PearlDoCalculus.Ctf.prob_enl
#print axioms PearlDoCalculus.Ctf.idcCond_iff_of_step
#print axioms PearlDoCalculus.Ctf.ratioStep_step4
#print axioms PearlDoCalculus.Ctf.ratioStep_dropImplied
#print axioms PearlDoCalculus.Ctf.idcCond_iff_of_check_delta
#print axioms PearlDoCalculus.Ctf.not_idcCond_of_check_joint
#print axioms PearlDoCalculus.Ctf.ctfIdentifiableCond_of_sim

/-! ## Phase 4b, unit B4: the amended IDC\* (v4.409) -/

#print axioms PearlDoCalculus.Ctf.not_idcCond_of_models
#print axioms PearlDoCalculus.Ctf.idcStarA_sound
#print axioms PearlDoCalculus.Ctf.idcStarA_exact
#print axioms PearlDoCalculus.Ctf.idcStarA_sound_exo
#print axioms PearlDoCalculus.Ctf.idcStarA_exact_exo
#print axioms Examples.IdcStar153.prob_coins
#print axioms Examples.IdcStar153.agree153
#print axioms Examples.IdcStar153.not_idc153

/-! ## Phase 4b, unit W4-B: lemma W4 (v4.413) -/

#print axioms PearlDoCalculus.Ctf.fac_toSCM
#print axioms PearlDoCalculus.Ctf.W4.w4_pstar_eq
#print axioms PearlDoCalculus.Ctf.W4.w4_pstar_eq_noisy
#print axioms Examples.W4Smallest.hyp
#print axioms Examples.W4Smallest.agreeW
#print axioms Examples.W4Smallest.not_idc_w4

/-! ## Phase 4b, unit B6: lemma J (v4.416) -/

#print axioms PearlDoCalculus.Ctf.line5PairN_spec
#print axioms PearlDoCalculus.Ctf.not_idcCond_of_line5
#print axioms PearlDoCalculus.Ctf.lemmaJ
#print axioms PearlDoCalculus.Ctf.prob_delta_ne_zero
#print axioms PearlDoCalculus.Ctf.chain_of_path
#print axioms PearlDoCalculus.Ctf.exists_chain_unread
#print axioms PearlDoCalculus.Ctf.not_idcCond_of_chain
#print axioms PearlDoCalculus.Ctf.not_idcCond_of_caseJ
#print axioms PearlDoCalculus.Ctf.not_idcCond_of_caseJ_exo

/-! ## Unit X1: the exclusion restriction (v4.418) -/

#print axioms PearlDoCalculus.Ctf.pathThrough_iff
#print axioms PearlDoCalculus.Ctf.pathThrough_iff_ancSet
#print axioms PearlDoCalculus.Ctf.unitExcl_of_pathThrough
#print axioms PearlDoCalculus.Ctf.pr_orSCM_ne
#print axioms PearlDoCalculus.Ctf.pr_eq_one_of_unitExcl
#print axioms PearlDoCalculus.Ctf.do_eq_of_unitExcl
#print axioms PearlDoCalculus.Ctf.exists_model_of_path
#print axioms PearlDoCalculus.Ctf.exclusion_tfae
#print axioms PearlDoCalculus.Ctf.dsep_rule3_iff
#print axioms Examples.Exclusion.iv_unitExcl
#print axioms Examples.Exclusion.direct_not_unitExcl
#print axioms Examples.Exclusion.conf_unitExcl

/-! ## Unit B11: a suspected counterexample to conjecture R (v4.422) -/

#print axioms Examples.RCounter.holds_joint_iff
#print axioms Examples.RCounter.prob_joint
#print axioms Examples.RCounter.cond_eq
#print axioms Examples.RCounter.identifiable
#print axioms Examples.RCounter.idcStarA_no
#print axioms Examples.RCounter.idcStar_no
#print axioms Examples.RCounter.residual
#print axioms Examples.RCounter.possible
#print axioms Examples.RCounter.idcStarA_chain
#print axioms Examples.RCounter.residual_chain
#print axioms Examples.RCounter.identifiable_chain
#print axioms Examples.RCounter.idcStarA_chain03
#print axioms Examples.RCounter.residual_chain03
#print axioms Examples.RCounter.identifiable_chain03
