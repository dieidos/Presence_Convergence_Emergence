/- Axioms of the declarations of `Proof/5_The_P_cycle/`, among the 1 715 declarations listed in
`CheckAllAxioms.names.txt`, next to this file. Expected: each depends on a part of `propext`,
`Classical.choice` and `Quot.sound` only, or on no axiom. -/
import Proof.«5_The_P_cycle».Alicia_02_CohomologyPCE
import Proof.«5_The_P_cycle».Alicia_03_HandGesturesPCE
import Proof.«5_The_P_cycle».«50_First_Hand».T07_26_PrimeReference
import Proof.«5_The_P_cycle».«51_Barrier_for_upper_bounds».A03_01_BoundedCertificate
import Proof.«5_The_P_cycle».«51_Barrier_for_upper_bounds».T04_02_PrimeAlignment
import Proof.«5_The_P_cycle».«51_Barrier_for_upper_bounds».T04_03_CountAndUniformBounds
import Proof.«5_The_P_cycle».«51_Barrier_for_upper_bounds».T04_04_ClassicalCounts
import Proof.«5_The_P_cycle».«51_Barrier_for_upper_bounds».T04_05_WidthMonotonicity
import Proof.«5_The_P_cycle».«51_Barrier_for_upper_bounds».T04_06_MonotonicityDomain
import Proof.«5_The_P_cycle».«51_Barrier_for_upper_bounds».T04_07_SmallWidthDomain
import Proof.«5_The_P_cycle».«51_Barrier_for_upper_bounds».T04_08_WidthSign
import Proof.«5_The_P_cycle».«51_Barrier_for_upper_bounds».T04_09_ExactNotch
import Proof.«5_The_P_cycle».«51_Barrier_for_upper_bounds».T04_11_IndexBelowThreshold
import Proof.«5_The_P_cycle».«51_Barrier_for_upper_bounds».T04_12_LowerEdgePositive
import Proof.«5_The_P_cycle».«51_Barrier_for_upper_bounds».T04_13_AsymptoticIndexBarrier
import Proof.«5_The_P_cycle».«51_Barrier_for_upper_bounds».T04_14_IndexDecreasing
import Proof.«5_The_P_cycle».«51_Barrier_for_upper_bounds».T04_15_SignCertificateWitness
import Proof.«5_The_P_cycle».«52_Certified_window».T05_01_VerifiedCohomology
import Proof.«5_The_P_cycle».«52_Certified_window».T05_03_TrudgianCounts
import Proof.«5_The_P_cycle».«52_Certified_window».T05_04_AdmissibilityBounds
import Proof.«5_The_P_cycle».«52_Certified_window».T05_05_AllLargerWidths
import Proof.«5_The_P_cycle».«52_Certified_window».T05_06_PublishedHypotheses
import Proof.«5_The_P_cycle».«52_Certified_window».T05_07_PublishedSources
import Proof.«5_The_P_cycle».«52_Certified_window».T05_09_GramConverse
import Proof.«5_The_P_cycle».«52_Certified_window».T05_10_TheoremVFewerHypotheses
import Proof.«5_The_P_cycle».«52_Certified_window».T05_11_Wheels385Gram
import Proof.«5_The_P_cycle».«53_Returning_readings».T07_01_PrimeZeroIdentity
import Proof.«5_The_P_cycle».«53_Returning_readings».T07_02_PrimePositivityCriterion
import Proof.«5_The_P_cycle».«53_Returning_readings».T07_03_PowerClosure
import Proof.«5_The_P_cycle».«53_Returning_readings».T07_04_ConePinch
import Proof.«5_The_P_cycle».«53_Returning_readings».T07_05_ApproxPinchZeta
import Proof.«5_The_P_cycle».«53_Returning_readings».T07_06_ConePinchZeta
import Proof.«5_The_P_cycle».«53_Returning_readings».T07_07_TightRotation
import Proof.«5_The_P_cycle».«53_Returning_readings».T07_08_PrimeTruncation
import Proof.«5_The_P_cycle».«53_Returning_readings».T07_09_TranslateCombination
import Proof.«5_The_P_cycle».«53_Returning_readings».T07_10_TightStatement
import Proof.«5_The_P_cycle».«53_Returning_readings».T07_11_TightCharge
import Proof.«5_The_P_cycle».«53_Returning_readings».T07_12_TightCoincident
import Proof.«5_The_P_cycle».«53_Returning_readings».T07_13_ArchTight
import Proof.«5_The_P_cycle».«53_Returning_readings».T07_14_IntermediatePackets
import Proof.«5_The_P_cycle».«53_Returning_readings».T07_16_ConeCross
import Proof.«5_The_P_cycle».«53_Returning_readings».T07_17_SmoothPart
import Proof.«5_The_P_cycle».«53_Returning_readings».T07_18_TightAssembly
import Proof.«5_The_P_cycle».«53_Returning_readings».T07_19_IntermediateSmooth
import Proof.«5_The_P_cycle».«53_Returning_readings».T07_20_IntermediateAssembly
import Proof.«5_The_P_cycle».«53_Returning_readings».T07_21_IntermediateMany
import Proof.«5_The_P_cycle».«53_Returning_readings».T07_22_IntermediateAnyBlock
import Proof.«5_The_P_cycle».«53_Returning_readings».T07_23_IntermediateCrossTerm
import Proof.«5_The_P_cycle».«53_Returning_readings».T07_24_VerdictSoundness
import Proof.«5_The_P_cycle».«54_Almost_all_centres».A04_01_AnalyticBounds
import Proof.«5_The_P_cycle».«54_Almost_all_centres».T06_01_ExceptionalMeasure
import Proof.«5_The_P_cycle».«54_Almost_all_centres».T06_02_KContinuity
import Proof.«5_The_P_cycle».«54_Almost_all_centres».T06_03_LipschitzK

#print axioms Topimatic.ProofEntries.FullCohomology.rh_iff
#print axioms Topimatic.ProofEntries.ClosedHand.rh_iff
#print axioms Topimatic.PrimeReference.form_eq
#print axioms Topimatic.PrimeReference.form_nonneg
#print axioms Topimatic.WindowAlign.W_signed_at_height
#print axioms Topimatic.WindowAlign.window_of_certificate_at_H
#print axioms Topimatic.WindowAlign.window_at_H_unbounded_empty
#print axioms Topimatic.WindowAlign.void_exists
#print axioms Topimatic.DirichletN.dirichlet_simultaneous
#print axioms Topimatic.DirichletN.primeSum_sup_dirichlet
#print axioms Topimatic.DirichletN.propN_dirichlet
#print axioms Topimatic.NPrime.countData_falseWorld
#print axioms Topimatic.NPrime.pure_world_closed
#print axioms Topimatic.NPrime.quarter_pair_opens
#print axioms Topimatic.NPrime.classA_blind
#print axioms Topimatic.NPrime.classB_floor
#print axioms Topimatic.NPrime.classB_contra
#print axioms Topimatic.ClassicalCounts.kronecker_theorem
#print axioms Topimatic.ClassicalCounts.trudgianCount_of_S
#print axioms Topimatic.ClassicalCounts.slabCount_of_windows
#print axioms Topimatic.EmergenceWPrime.gain_ge
#print axioms Topimatic.EmergenceWPrime.loss_lt
#print axioms Topimatic.EmergenceWPrime.Phi_strictMono
#print axioms Topimatic.EmergenceWPrime.k_pos_of_Phi
#print axioms Topimatic.EmergenceWPrime.k_pos_above
#print axioms Topimatic.EmergenceWPrime.S0_enclosure
#print axioms Topimatic.EmergenceWDomain.W_prime_of_dom
#print axioms Topimatic.EmergenceWDomain.dom_mono_c
#print axioms Topimatic.EmergenceWDomain.not_dom_zero
#print axioms Topimatic.EmergenceWDomain.dom_witness
#print axioms Topimatic.EmergenceWDomain.dom_rect
#print axioms Topimatic.EmergenceWDomain.poles_le_gen
#print axioms Topimatic.EmergenceWDomain.k_pos_above_dom
#print axioms Topimatic.EmergenceWDomain.Phi_strictMono_derived
#print axioms Topimatic.EmergenceWSmall.mertens_lower
#print axioms Topimatic.EmergenceWSmall.primeB_ge
#print axioms Topimatic.EmergenceWSmall.Phi_neg_small
#print axioms Topimatic.EmergenceWSmall.dom_of_inv_log
#print axioms Topimatic.EmergenceWSmall.dom_above_root
#print axioms Topimatic.EmergenceWSmall.k_pos_above_cran_small
#print axioms Topimatic.EmergenceWSmall.index_W_small
#print axioms Topimatic.SignW.etaW_lt_half
#print axioms Topimatic.SignW.Phi_six_gt_half
#print axioms Topimatic.SignW.S0W_existsUnique
#print axioms Topimatic.SignW.signCertificate_W
#print axioms Topimatic.SignW.index_W_root
#print axioms Topimatic.SignW.Hhalf_six_le
#print axioms Topimatic.SignW.index_W_zeta
#print axioms Topimatic.SignW.Hhalf_six_le_exp
#print axioms Topimatic.SignW.index_W_zeta_exp
#print axioms Topimatic.NPrimeExact.S0W_upper
#print axioms Topimatic.NPrimeExact.S0W_floor_hyp
#print axioms Topimatic.NPrimeExact.classB_floor_S0W
#print axioms Topimatic.NPrimeExact.classB_contra_S0W
#print axioms Topimatic.NPrimeExact.nPrime_S0W
#print axioms Topimatic.NPrimeExact.S0W_lower
#print axioms Topimatic.NPrimeExact.S0W_index
#print axioms Topimatic.SignW.S0zero_lt_S0W
#print axioms Topimatic.SignW.four_one_sub_erfc
#print axioms Topimatic.EmergenceWDomain.lower_edge_pos
#print axioms Topimatic.NPrimeExact.classB_floor_asymB
#print axioms Topimatic.SignW.etaW_antitone
#print axioms Topimatic.SignW.S0W_strictAntiOn
#print axioms Topimatic.HalfNotchThreshold.signCertificate_constant_six
#print axioms Topimatic.MirrorHeight.plattTrudgian_iff_tate_full
#print axioms Topimatic.TrudgianWindow.window_pos
#print axioms Topimatic.TrudgianWindow.window_neg_ncard
#print axioms Topimatic.TrudgianWindow.trudgianWindowCount_rs
#print axioms Topimatic.TrudgianWindow.thmQV_theoremV_rs
#print axioms Topimatic.TrudgianWindow.lambdaR_le_S_W_rs
#print axioms Topimatic.TrudgianWindow.lambdaR_le_S_N_rs
#print axioms Topimatic.TrudgianWindow.thmQV_theoremQ_rs
#print axioms Topimatic.TrudgianWindow.thmQV_corollaryQ1_rs
#print axioms Topimatic.LambdaHyp.count_le
#print axioms Topimatic.LambdaHyp.zero_near
#print axioms Topimatic.LambdaHyp.k_pos_low
#print axioms Topimatic.LambdaHyp.k_pos_high
#print axioms Topimatic.LambdaHyp.lambdaR_le_nine
#print axioms Topimatic.LambdaHyp.lowZeros_of_gap
#print axioms Topimatic.LambdaHyp.lambdaR_le_S_W_noLow
#print axioms Topimatic.LambdaHyp.R_lt_one
#print axioms Topimatic.LambdaHyp.trudG_le_four
#print axioms Topimatic.LambdaHyp.lambdaR_le_S_W_pub
#print axioms Topimatic.LambdaHyp.lambdaR_le_S_W_cert
#print axioms Topimatic.LambdaHyp.lambdaR_le_S_N_pub
#print axioms Topimatic.WindowFull.pos_at_SW
#print axioms Topimatic.WindowFull.SW_le_Stop
#print axioms Topimatic.WindowHyp.pos_at_SW_noLow
#print axioms Topimatic.WindowHyp.pos_at_SW_cert
#print axioms Topimatic.WindowHyp.pos_above_SW_cert
#print axioms Topimatic.WindowHyp.window_full_cert
#print axioms Topimatic.WindowHyp.window_full_published_cert
#print axioms Topimatic.PublishedHypotheses.zeta_ne_zero_low
#print axioms Topimatic.PublishedHypotheses.plattTrudgian_low
#print axioms Topimatic.PublishedHypotheses.plattTrudgian_iff_published
#print axioms Topimatic.PublishedHypotheses.trudgianS_of_offOrdinates
#print axioms Topimatic.PublishedHypotheses.trudgianS_28_of_offOrdinates
#print axioms Topimatic.TrudgianWindow.corollaryQ1_converse_rs
#print axioms Topimatic.WindowHyp.theoremV_noLow
#print axioms Topimatic.CertifiedWindow385.wheels385_margin
#print axioms Topimatic.CertifiedWindow385.wheels385_weil
#print axioms Topimatic.MirrorPrimes.fixed_card_sCj
#print axioms Topimatic.MirrorPrimes.fixed_eq_count_minus_index
#print axioms Topimatic.MirrorPrimes.count_eq_round
#print axioms Topimatic.MirrorPrimes.trace_by_primes
#print axioms Topimatic.MirrorPrimes.count_by_primes
#print axioms Topimatic.MirrorPrimes.not_RH_of_negative_by_primes
#print axioms Topimatic.PrimeConjecture.rh_iff_primeSmoothedDensity_nonneg
#print axioms Topimatic.PrimeConjecture.rh_iff_primeSmoothedDensity_nonneg_zeta
#print axioms Topimatic.ClosureK.rh_iff_stable_k
#print axioms Topimatic.ClosureK.nonneg_iff_contraction_all
#print axioms Topimatic.ClosureK.rh_iff_contraction_all
#print axioms Topimatic.ClosureK.rh_iff_contraction_all_zeta
#print axioms Topimatic.ClosureK.rh_iff_notches_le_half_free
#print axioms Topimatic.ConePinch.signed_iff_cone_pinch
#print axioms Topimatic.ConePinch.sum_pinched
#print axioms Topimatic.ConePinch.approx_pinch
#print axioms Topimatic.ApproxPinchZeta.geo_psd
#print axioms Topimatic.ApproxPinchZeta.approx_pinch_zeta
#print axioms Topimatic.ConePinchZeta.rh_iff_cone_pinch
#print axioms Topimatic.XorTight.rotation_point
#print axioms Topimatic.XorTight.tw_eq
#print axioms Topimatic.XorTight.quad_eq
#print axioms Topimatic.XorTight.quad_ge_charge
#print axioms Topimatic.XorTight.quad_ge_ratio
#print axioms Topimatic.PrimeTruncation.trunc_error
#print axioms Topimatic.PrimeTruncation.tailB_tendsto
#print axioms Topimatic.PrimeTruncation.tailB_le_explicit
#print axioms Topimatic.PrimeTruncation.prime_certificate
#print axioms Topimatic.TranslateCombination.qf_geo
#print axioms Topimatic.TranslateCombination.GG_sq
#print axioms Topimatic.XorTight.tightCase_two_iff
#print axioms Topimatic.TightCharge.tight_charge_le
#print axioms Topimatic.TightCharge.quad_ge_tight
#print axioms Topimatic.XorTight.summable_muTerm
#print axioms Topimatic.XorTight.Q_jet
#print axioms Topimatic.ArchTight.arch_weight_high
#print axioms Topimatic.ArchTight.GG_point_sq_le
#print axioms Topimatic.ArchTight.arch_tight
#print axioms Topimatic.IntermediateBlocks.norm_sum
#print axioms Topimatic.IntermediateBlocks.charge_sum
#print axioms Topimatic.IntermediateBlocks.cross_le
#print axioms Topimatic.IntermediateBlocks.cross_eps
#print axioms Topimatic.IntermediateBlocks.norm_ge
#print axioms Topimatic.IntermediateBlocks.norm_le
#print axioms Topimatic.IntermediateBlocks.Charge_two_le
#print axioms Topimatic.IntermediateBlocks.Charge_tight_le
#print axioms Topimatic.ConeCross.crossTerm_zeta
#print axioms Topimatic.ConeCross.xor_zeta_iff_RH
#print axioms Topimatic.SmoothPart.pole_tight
#print axioms Topimatic.SmoothPart.smooth_ge
#print axioms Topimatic.SmoothPart.tight_form_ge
#print axioms Topimatic.SmoothPart.xor_tight
#print axioms Topimatic.XorTight.coef_nonneg
#print axioms Topimatic.XorTight.tightCase_high
#print axioms Topimatic.IntermediateBlocks.arch_weight_left
#print axioms Topimatic.IntermediateBlocks.GG_far_le
#print axioms Topimatic.IntermediateBlocks.arch_two
#print axioms Topimatic.IntermediateBlocks.pole_point_le
#print axioms Topimatic.IntermediateBlocks.pole_two
#print axioms Topimatic.IntermediateBlocks.smooth_split
#print axioms Topimatic.IntermediateBlocks.eps_le_half
#print axioms Topimatic.IntermediateBlocks.tail_le
#print axioms Topimatic.IntermediateBlocks.form_two_ge
#print axioms Topimatic.IntermediateBlocks.two_packets
#print axioms Topimatic.IntermediateBlocks.arch_weight_fam
#print axioms Topimatic.IntermediateBlocks.norm_packets
#print axioms Topimatic.IntermediateBlocks.Charge_packets_le
#print axioms Topimatic.IntermediateBlocks.pole_packets
#print axioms Topimatic.IntermediateBlocks.arch_packets
#print axioms Topimatic.IntermediateBlocks.form_packets_ge
#print axioms Topimatic.IntermediateBlocks.packets_margin
#print axioms Topimatic.IntermediateBlocks.covered_margin
#print axioms Topimatic.IntermediateBlocks.xor_high_margin
#print axioms Topimatic.IntermediateBlocks.xor_high
#print axioms Topimatic.IntermediateBlocks.xor_high_exists
#print axioms Topimatic.IntermediateBlocks.covered
#print axioms Topimatic.IntermediateBlocks.smoothedDensity_high
#print axioms Topimatic.IntermediateBlocks.crossTerm_high_margin
#print axioms Topimatic.IntermediateBlocks.crossTerm_held
#print axioms Topimatic.PracticeBridge.positive_sound
#print axioms Topimatic.PracticeBridge.positive_survives_refinement
#print axioms Topimatic.PracticeBridge.positive_verdict_sound
#print axioms Topimatic.ClauseC.almost_all_centres_fine
#print axioms Topimatic.ClauseC.primeSum_difference
#print axioms Topimatic.ClauseC.pole_variation
#print axioms Topimatic.ClauseC.arch_variation
#print axioms Topimatic.ClauseC.clause_c
#print axioms Topimatic.ClauseC.bad_centres_rate
#print axioms Topimatic.ClauseC.tendsto_digamma_series
#print axioms Topimatic.ClauseC.digamma_slope
#print axioms Topimatic.ClauseC.binetBound
#print axioms Topimatic.ClauseC.almost_all_centres_final
#print axioms Topimatic.ClauseC.mean_square_primeSum_L
#print axioms Topimatic.ClauseC.almost_all_centres_L
#print axioms Topimatic.ClauseC.weightedHilbert_of_quadratic
#print axioms Topimatic.AlmostAllAlign.one_le_of_weightedHilbert
#print axioms Topimatic.AlmostAllAlign.almost_all_centres_text
#print axioms Topimatic.AlmostAllAlign.almost_all_centres_L_text
#print axioms Topimatic.AlmostAllAlign.almost_all_centres_publishedQ
#print axioms Topimatic.AlmostAllAlign.bad_centres_density_zero_text
#print axioms Topimatic.AlmostAllAlign.bad_centres_rate_text
#print axioms Topimatic.AlmostAllAlign.Dgap_fine_ge
#print axioms Topimatic.AlmostAllAlign.inclusion_text
#print axioms Topimatic.AlmostAllAlign.k_pos_eventually
#print axioms Topimatic.AlmostAllAlign.pair_weighs_zero
#print axioms Topimatic.AlmostAllAlign.single_zero_weight
#print axioms Topimatic.KContinuity.continuous_k
#print axioms Topimatic.LipschitzK.lipschitz_k
