/- Axioms of the declarations of `Proof/7_The_E_cycle/`, among the 1 715 declarations listed in
`CheckAllAxioms.names.txt`, next to this file. Expected: each depends on a part of `propext`,
`Classical.choice` and `Quot.sound` only, or on no axiom. -/
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_13_PivotCertificate
import Proof.«7_The_E_cycle».Alicia_06_PositiveExtensionPCE
import Proof.«7_The_E_cycle».Alicia_07_ResumptionPCE
import Proof.«7_The_E_cycle».«70_Third_Hand».T12_13_SeparatedBlocksUniform
import Proof.«7_The_E_cycle».«71_Presence».A07_01_LatticeEstimate
import Proof.«7_The_E_cycle».«71_Presence».A07_03_ZeroCount
import Proof.«7_The_E_cycle».«71_Presence».A07_05_StepBracket
import Proof.«7_The_E_cycle».«71_Presence».A07_06_RestBound
import Proof.«7_The_E_cycle».«71_Presence».A13_01_MirrorGap
import Proof.«7_The_E_cycle».«71_Presence».A13_02_Precision
import Proof.«7_The_E_cycle».«71_Presence».T13_01_PlaceValuation
import Proof.«7_The_E_cycle».«71_Presence».T13_02_PairMoments
import Proof.«7_The_E_cycle».«71_Presence».T13_03_WindowCounts
import Proof.«7_The_E_cycle».«71_Presence».T13_04_DoubleCellMoments
import Proof.«7_The_E_cycle».«71_Presence».T13_05_TightMoments
import Proof.«7_The_E_cycle».«71_Presence».T13_06_IntermediateCross
import Proof.«7_The_E_cycle».«71_Presence».T13_07_TightLimit
import Proof.«7_The_E_cycle».«71_Presence».T13_11_AliciaPrimeJet
import Proof.«7_The_E_cycle».«71_Presence».T13_12_AliciaPrimeJetGeneric
import Proof.«7_The_E_cycle».«71_Presence».T13_13_JetLargeCircle
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_01_TwoReadings
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_25_AliciaContourPanels
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_26_AliciaContourPiece
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_27_AliciaPalindromeReceipt
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_28_AliciaContourCount
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_29_AliciaPanelQuotient
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_30_AliciaPanelSound
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_31_AliciaCheckedContours
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_32_AliciaJetPanels
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_33_QuantitativeDetection
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_34_PracticeWitnessSigned
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_35_HandClauseMultiple
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_36_HandLowerBound
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_37_EulerMaclaurin
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_02_MirrorReflection
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_03_NeutralPhase
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_04_NeighborWeight
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_05_ExclusionAndVoid
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_06_MiddleFinger
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_07_CenterUniqueness
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_08_CenterSign
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_09_MiddleFingerBounds
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_10_HeightMargin
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_11_PositiveTransmission
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_12_AllHeights
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_15_Cell
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_17_IndexPoints
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_18_Leads
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_19_Press
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_20_CentreConvexity
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_21_Open
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_22_TwoLevelsTheorem
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_23_DescentClosure
import Proof.«7_The_E_cycle».«73_Convergence».T14_01_PairReflection
import Proof.«7_The_E_cycle».«73_Convergence».T14_02_NegativeWitness
import Proof.«7_The_E_cycle».«73_Convergence».T14_03_MultiplicityAndCenter
import Proof.«7_The_E_cycle».«73_Convergence».T14_04_PrecisionConvexity
import Proof.«7_The_E_cycle».«73_Convergence».T14_05_PrecisionClosure
import Proof.«7_The_E_cycle».«73_Convergence».T14_06_CellSeparation
import Proof.«7_The_E_cycle».«73_Convergence».T14_08_HeatFlowSmallWidths
import Proof.«7_The_E_cycle».«73_Convergence».T14_09_OneTranslateWitness
import Proof.«7_The_E_cycle».«74_Band_squares».T12_01_SquareDecomposition
import Proof.«7_The_E_cycle».«74_Band_squares».T12_27_BandStretch360T1000
import Proof.«7_The_E_cycle».«74_Band_squares».T12_28_BandStretch360T5000
import Proof.«7_The_E_cycle».«74_Band_squares».T12_29_Margin74U_S051953125_X1e5
import Proof.«7_The_E_cycle».«74_Band_squares».T12_30_Margin74U_S047265625_X1e6
import Proof.«7_The_E_cycle».«74_Band_squares».T12_31_Margin74U_S04375_X1e7
import Proof.«7_The_E_cycle».«74_Band_squares».T12_32_Margin74U_S041015625_X1e8
import Proof.«7_The_E_cycle».«74_Band_squares».T12_33_Margin74_S04375_X1e6
import Proof.«7_The_E_cycle».«74_Band_squares».T12_34_Margin74_S042578125_X1e6
import Proof.«7_The_E_cycle».«74_Band_squares».T12_35_Margin74_S040625_X1e7
import Proof.«7_The_E_cycle».«74_Band_squares».T12_36_Margin74_S039453125_X1e7
import Proof.«7_The_E_cycle».«74_Band_squares».T12_37_Margin74_S037109375_X1e7
import Proof.«7_The_E_cycle».«74_Band_squares».T12_38_Margin74_S037890625_X1e8
import Proof.«7_The_E_cycle».«74_Band_squares».T12_39_Margin74_S0375_X1e8
import Proof.«7_The_E_cycle».«74_Band_squares».T12_40_Margin74_S034765625_X1e8
import Proof.«7_The_E_cycle».«74_Band_squares».T12_02_SchurBounds
import Proof.«7_The_E_cycle».«74_Band_squares».T12_03_GraspDominates
import Proof.«7_The_E_cycle».«74_Band_squares».T12_04_TauMuBounds
import Proof.«7_The_E_cycle».«74_Band_squares».T12_05_DenseBlocks
import Proof.«7_The_E_cycle».«74_Band_squares».T12_06_SeparatedMargin
import Proof.«7_The_E_cycle».«74_Band_squares».T12_07_VandermondeMargin
import Proof.«7_The_E_cycle».«74_Band_squares».T12_08_ConcreteBlock
import Proof.«7_The_E_cycle».«74_Band_squares».T12_09_TenBlock
import Proof.«7_The_E_cycle».«74_Band_squares».T12_10_SeparatedBlocks
import Proof.«7_The_E_cycle».«74_Band_squares».T12_11_SeparatedBlocksFinal
import Proof.«7_The_E_cycle».«74_Band_squares».T12_14_TenBlockPositive
import Proof.«7_The_E_cycle».«74_Band_squares».T12_15_WindowsByMargin
import Proof.«7_The_E_cycle».«74_Band_squares».T12_16_GramCheck
import Proof.«7_The_E_cycle».«74_Band_squares».T12_17_GramBlocks
import Proof.«7_The_E_cycle».«74_Band_squares».T12_18_GramWindows
import Proof.«7_The_E_cycle».«74_Band_squares».T12_19_GramBand
import Proof.«7_The_E_cycle».«74_Band_squares».T12_20_GramScaled
import Proof.«7_The_E_cycle».«74_Band_squares».T12_21_GramBandScaled
import Proof.«7_The_E_cycle».«74_Band_squares».T12_22_GramMargin
import Proof.«7_The_E_cycle».«74_Band_squares».T12_23_BandStretch120T1000
import Proof.«7_The_E_cycle».«74_Band_squares».T12_24_Margin74_S040234375_X1e6
import Proof.«7_The_E_cycle».«74_Band_squares».T12_25_BandWindows24
import Proof.«7_The_E_cycle».«74_Band_squares».T12_26_BandStretch120T5000
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_38_HandFromPrimes
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_39_BandPositivity
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_40_PairWeight

#print axioms Topimatic.AliciaHandPivot.finger_certificate_iff
#print axioms Topimatic.ProofEntries.StrictPrimePositivity.rh_iff
#print axioms Topimatic.ProofEntries.VanishingGauge.rh_iff
#print axioms Topimatic.SeparatedBlocksUniform.right_sum_le
#print axioms Topimatic.SeparatedBlocksUniform.separated_block_all_widths_uniform
#print axioms Topimatic.PresenceLattice.presence_free
#print axioms Topimatic.PresenceCount.spectrum_symmetric
#print axioms Topimatic.PresenceCount.spectrum_conj_symmetric
#print axioms Topimatic.PresenceCount.interior_free
#print axioms Topimatic.PresenceCount.border_free
#print axioms Topimatic.PresenceCount.count_free
#print axioms Topimatic.PresenceLattice.step_bracket
#print axioms Topimatic.PresenceCount.rest_bound
#print axioms Topimatic.MirrorGap.mirror_gap_beyond
#print axioms Topimatic.Precision.far_grasp_le
#print axioms Topimatic.Precision.precision
#print axioms Topimatic.PlaceZariskiSite.smoothedDensityOn_valuation
#print axioms Topimatic.PlaceZariskiSite.smoothedDensityOn_bot
#print axioms Topimatic.PlaceZariskiSite.smoothedDensityOn_sieve_tendsto
#print axioms Topimatic.PlaceZariskiSite.formOn_sieve_tendsto
#print axioms Topimatic.PlaceZariskiSite.smoothedDensityOn_bot_zeta
#print axioms Topimatic.PlaceZariskiSite.formOn_sieve_tendsto_zeta
#print axioms Topimatic.PlaceZariskiSite.gaugeOn_sieve_tendsto
#print axioms Topimatic.PlaceZariskiSite.gauge_limit_le_defect
#print axioms Topimatic.PlaceZariskiSite.rh_iff_gauge_tendsto_zero
#print axioms Topimatic.PlaceZariskiSite.rh_iff_gauge_tendsto_zero_zeta
#print axioms Topimatic.PlaceZariskiSite.gaugeMin_antitone
#print axioms Topimatic.PlaceZariskiSite.gaugeOn_bot_le_gaugeMin
#print axioms Topimatic.PlaceZariskiSite.gaugeMin_tendsto
#print axioms Topimatic.PlaceZariskiSite.nonneg_of_gaugeMin_eq_zero
#print axioms Topimatic.PlaceZariskiSite.rh_iff_gaugeMin_tendsto_zero
#print axioms Topimatic.PlaceZariskiSite.rh_iff_gaugeMin_tendsto_zero_zeta
#print axioms Topimatic.PlaceZariskiSite.contraction_iff_of_antitone
#print axioms Topimatic.PlaceZariskiSite.nonneg_iff_contraction
#print axioms Topimatic.PlaceZariskiSite.rh_iff_contraction
#print axioms Topimatic.PlaceZariskiSite.rh_iff_contraction_zeta
#print axioms Topimatic.Moments.pair_mass
#print axioms Topimatic.Moments.pair_second
#print axioms Topimatic.Moments.pair_ne_double
#print axioms Topimatic.CountsFree.trudgianCount_rs
#print axioms Topimatic.AliciaHeart.pair_in_disk_of_prime_moments
#print axioms Topimatic.AliciaHeart.pair_formed_by_moments
#print axioms Topimatic.TightMoments.point_sq_le
#print axioms Topimatic.TightMoments.twisted_form_le
#print axioms Topimatic.TightMoments.mom_recurrence
#print axioms Topimatic.TightMoments.mom_le
#print axioms Topimatic.TightMoments.hasSum_form
#print axioms Topimatic.TightMoments.A_sq_le
#print axioms Topimatic.IntermediateBlocks.mom_exp_le
#print axioms Topimatic.IntermediateBlocks.hasSum_cross
#print axioms Topimatic.IntermediateBlocks.cross_moments_le
#print axioms Topimatic.XorTight.Gv_block
#print axioms Topimatic.XorTight.expSlope_tendsto
#print axioms Topimatic.XorTight.Q_block_tendsto
#print axioms Topimatic.XorTight.hank_nonneg_high
#print axioms Topimatic.AliciaPrimeJet.log_tail_bound
#print axioms Topimatic.AliciaPrimeJet.exp_log_series
#print axioms Topimatic.AliciaPrimeJet.norm_zeta_sub_exp_head
#print axioms Topimatic.AliciaPrimeJet.prime_coefficient_error
#print axioms Topimatic.AliciaPrimeJet.panel_derivative_error
#print axioms Topimatic.AliciaPrimeJet.jet_value_error
#print axioms Topimatic.AliciaPrimeJet.Generic.jet_value_error
#print axioms Topimatic.AliciaPrimeJet.Generic.jet_value_error_engine
#print axioms Topimatic.BoxCheck.large_circle_bound
#print axioms Topimatic.BoxCheck.large_at_anchor
#print axioms Topimatic.BoxCheck.jet_value_error_explicit
#print axioms Topimatic.AliciaPrimeJet.sample_of_jet_explicit
#print axioms Topimatic.AliciaPrimeJet.received_from_prime_jet_explicit
#print axioms Topimatic.TwoLevels.finset_identities
#print axioms Topimatic.TwoLevels.squares_on_pair
#print axioms Topimatic.TwoLevels.cross_vanishes_on_pair
#print axioms Topimatic.TwoLevels.stationary_at_void
#print axioms Topimatic.TwoLevels.void_unique
#print axioms Topimatic.TwoLevels.void_between
#print axioms Topimatic.TwoLevels.prime_side_difference
#print axioms Topimatic.TwoLevels.pair_integral
#print axioms Topimatic.AliciaContourPanels.boundary_covered
#print axioms Topimatic.AliciaContourPanels.winding_as_panels
#print axioms Topimatic.AliciaContourPanels.panel_integral_real
#print axioms Topimatic.AliciaContourPanels.Segment.sum_parts
#print axioms Topimatic.AliciaContourPiece.CheckedContour.count_eq_of_enclosure
#print axioms Topimatic.AliciaPalindromeReceipt.checked_cut
#print axioms Topimatic.AliciaPalindromeReceipt.checked_parent_cut
#print axioms Topimatic.AliciaPalindromeReceipt.winding_eq_card
#print axioms Topimatic.AliciaPalindromeReceipt.checked_from_windings
#print axioms Topimatic.AliciaContourPiece.qBound_sound
#print axioms Topimatic.AliciaContourPiece.sumQBound_sound
#print axioms Topimatic.AliciaContourPanels.checked_winding
#print axioms Topimatic.AliciaPalindromeReceipt.received_cut
#print axioms Topimatic.AliciaPrimeJet.sample_of_jet
#print axioms Topimatic.AliciaPrimeJet.received_from_prime_jet
#print axioms Topimatic.quantitative_detection
#print axioms Topimatic.PracticeWitness.positive_verdict_of_RH
#print axioms Topimatic.PracticeWitness.witness_value
#print axioms Topimatic.PracticeWitness.certificate_near_axis_zeta
#print axioms Topimatic.PracticeWitness.symmetric_pair_smoothedDensity_zeta
#print axioms Topimatic.HandClauses.clause_a_multiple
#print axioms Topimatic.HandClauses.hand_max_lower
#print axioms Topimatic.BoxCheck.EulerMaclaurin.zeta_eq_em
#print axioms Topimatic.BoxCheck.EulerMaclaurin.norm_emRem_le
#print axioms Topimatic.BoxCheck.EulerMaclaurin.abs_bernoulliFun_le
#print axioms Topimatic.PairBridge.g_even
#print axioms Topimatic.PairBridge.reflect_is_mirror
#print axioms Topimatic.PairBridge.Gp_even
#print axioms Topimatic.PairBridge.Gm_odd
#print axioms Topimatic.PairBridge.heart_Gp
#print axioms Topimatic.PairBridge.heart_Gm
#print axioms Topimatic.PairBridge.depth_even
#print axioms Topimatic.PairBridge.hasDerivAt_depth
#print axioms Topimatic.PairBridge.sin_sq_at_critical
#print axioms Topimatic.PairBridge.critical_at_chi
#print axioms Topimatic.PairBridge.exists_atChi
#print axioms Topimatic.PairBridge.atChi_unique
#print axioms Topimatic.PairBridge.atChi_under_thumb
#print axioms Topimatic.PairBridge.critical_beyond_chi
#print axioms Topimatic.PairBridge.pair_min_at_chi
#print axioms Topimatic.PairBridge.g_shift
#print axioms Topimatic.PairBridge.sideIm_zero
#print axioms Topimatic.PairBridge.hasDerivAt_sideIm
#print axioms Topimatic.PairBridge.side_slope_zero_iff
#print axioms Topimatic.PairBridge.norm_g_shift
#print axioms Topimatic.PairBridge.centre_unique
#print axioms Topimatic.PairBridge.Gm_sq
#print axioms Topimatic.PairBridge.Gm_sq_family
#print axioms Topimatic.Pinch.neutral_pair
#print axioms Topimatic.ExactWeight.cos_le_exp_neg_sq
#print axioms Topimatic.ExactWeight.first_lobe
#print axioms Topimatic.ExactWeight.weight_le_line
#print axioms Topimatic.ExactWeight.weight_le_paper
#print axioms Topimatic.HandClauses.void_width_unique
#print axioms Topimatic.HandClauses.W_signed
#print axioms Topimatic.HandClauses.window_of_certificate
#print axioms Topimatic.HandClauses.chain_link
#print axioms Topimatic.HandClauses.void_global_max
#print axioms Topimatic.HandClauses.lobe_max_left
#print axioms Topimatic.HandClauses.lobe_max_right
#print axioms Topimatic.HandClauses.lobe_value
#print axioms Topimatic.HandClauses.clause_a
#print axioms Topimatic.HandClauses.clause_a_hat
#print axioms Topimatic.HandClauses.wHat_le_paper
#print axioms Topimatic.HandClauses.sup_at_line
#print axioms Topimatic.HandClauses.void_gap
#print axioms Topimatic.HandClauses.phiHat_le_phi
#print axioms Topimatic.HandClauses.margin_mono
#print axioms Topimatic.IndexFine.propN_fine
#print axioms Topimatic.IndexFine.index_fine
#print axioms Topimatic.IndexFine.index_limit
#print axioms Topimatic.IndexFine.weight_half
#print axioms Topimatic.IndexFine.middle_rest_weight
#print axioms Topimatic.IndexFine.middle_exclusion
#print axioms Topimatic.IndexFine.middle_sep
#print axioms Topimatic.IndexFine.middle_gap
#print axioms Topimatic.IndexFine.threshold_numeric
#print axioms Topimatic.IndexFine.phase_one_wheel
#print axioms Topimatic.CentreSide.centre_iff
#print axioms Topimatic.CentreSide.side_invisible_Gp
#print axioms Topimatic.CentreSide.side_invisible_Gm
#print axioms Topimatic.CentreSign.sideIm_eq
#print axioms Topimatic.CentreSign.centre_sign
#print axioms Topimatic.CentreSign.centre_sign_fails
#print axioms Topimatic.IndexAlign.propN_fine_major
#print axioms Topimatic.IndexAlign.index_limit_S0
#print axioms Topimatic.IndexAlign.no_root_above
#print axioms Topimatic.IndexAlign.root_lt
#print axioms Topimatic.IndexAlign.index_limit_root
#print axioms Topimatic.IndexAlign.root_tendsto_zero
#print axioms Topimatic.IndexAlign.domain_le_ten
#print axioms Topimatic.IndexAlign.spurious_root
#print axioms Topimatic.IndexAlign.root_exists
#print axioms Topimatic.HandSlope.margin_mono
#print axioms Topimatic.HandTransmission.rotation_difference_volume
#print axioms Topimatic.HandTransmission.rotation_sum_volume
#print axioms Topimatic.HandTransmission.exchanged_probe
#print axioms Topimatic.HandTransmission.fixed_of_lower_gap
#print axioms Topimatic.HandTransmission.fixed_of_approximation
#print axioms Topimatic.HandTransmission.fixed_of_approximate_budget
#print axioms Topimatic.HandTransmission.void_remainder_threshold
#print axioms Topimatic.HandTransmission.rh_of_finite_approximate_certificates
#print axioms Topimatic.HbelowFree.hand_corollary_free
#print axioms Topimatic.HbelowFree.chain_free
#print axioms Topimatic.HbelowFree.rh_of_hand_free
#print axioms Topimatic.HbelowFree.eight_forms_free
#print axioms Topimatic.HbelowFree.hand_corollary_nonpos
#print axioms Topimatic.HbelowFree.chain_nonpos
#print axioms Topimatic.HbelowFree.rh_of_hand_nonpos
#print axioms Topimatic.HbelowFree.eight_forms_nonpos
#print axioms Topimatic.HbelowFree.hand_corollary_verified
#print axioms Topimatic.HbelowFree.chain_verified
#print axioms Topimatic.HbelowFree.rh_of_hand_verified
#print axioms Topimatic.HbelowFree.eight_forms_verified
#print axioms Topimatic.HbelowFree.rh_iff_below_half'
#print axioms Topimatic.HbelowFree.rh_iff_below_half_free
#print axioms Topimatic.AliciaHandPivot.prime_hand_residual
#print axioms Topimatic.AliciaHandPivot.finger_certificate_returns
#print axioms Topimatic.AliciaHandPivot.checked_fingers_return
#print axioms Topimatic.AliciaHandPivot.primeCut_uniform_error
#print axioms Topimatic.AliciaHandPivot.primeCut_emergence_success
#print axioms Topimatic.AliciaHandPivot.primeCut_returns
#print axioms Topimatic.AliciaHandPivot.primeCut_uniform_accuracy
#print axioms Topimatic.AliciaHandPivot.primeCutMargin_valid
#print axioms Topimatic.AliciaHandPivot.primeCutMargin_tendsto
#print axioms Topimatic.AliciaHandPivot.primeCutMargin_success_iff
#print axioms Topimatic.AliciaHandPivot.primeCut_arbitrary_singleton_height
#print axioms Topimatic.AliciaHandPivot.primeCutClosedMargin_valid
#print axioms Topimatic.HandCell.grasp_Gm
#print axioms Topimatic.HandCell.grasp_Gp
#print axioms Topimatic.HandCell.grasp_Gm_le
#print axioms Topimatic.IndexPoints.idx_single
#print axioms Topimatic.IndexPoints.idx_mono_iff
#print axioms Topimatic.IndexPoints.pair_vanishes_at_index
#print axioms Topimatic.Leads.emergence_of_contraction
#print axioms Topimatic.HandPress.press
#print axioms Topimatic.CentreConvexity.rh_iff_centreConvex
#print axioms Topimatic.HandOpen.two_zero_far
#print axioms Topimatic.Registry.hand_two_levels
#print axioms Topimatic.Closure.rh_iff_descent_nonneg
#print axioms Topimatic.Closure.admissible_descent_iff
#print axioms Topimatic.Closure.rh_iff_halving_stable
#print axioms Topimatic.PairReflect.pair_part_reflect
#print axioms Topimatic.PairReflect.quad_part_reflect
#print axioms Topimatic.PairReflect.quad_part_eq_pairPart
#print axioms Topimatic.ConvergenceFull.pure_of_pointwise_eventual_floor
#print axioms Topimatic.ConvergenceFull.kernel_at_thumb
#print axioms Topimatic.ConvergenceFull.norm_K_le_far
#print axioms Topimatic.ConvergenceFull.kterm_thumb
#print axioms Topimatic.ConvergenceFull.cos_frequently
#print axioms Topimatic.ConvergenceFull.exists_k_neg_frequently
#print axioms Topimatic.ConvergenceFull.convergence_seq
#print axioms Topimatic.ConvergenceFull.convergence_tendsto
#print axioms Topimatic.ConvergenceFull.card_fib_neg
#print axioms Topimatic.ConvergenceFull.card_fib_conj
#print axioms Topimatic.ConvergenceFull.witness_multiplicity_asymptotic
#print axioms Topimatic.ConvergenceFull.D_neg
#print axioms Topimatic.ConvergenceFull.D_conj
#print axioms Topimatic.ConvergenceFull.quadruplet_term
#print axioms Topimatic.ConvergenceFull.quadruplet_sum
#print axioms Topimatic.ConvergenceAlign.thumb_pair_fibres
#print axioms Topimatic.ConvergenceAlign.quadruplet_fibres
#print axioms Topimatic.ConvergenceAlign.tsum_im_zero_of_conj
#print axioms Topimatic.ConvergenceAlign.k_tsum_complex
#print axioms Topimatic.ConvergenceAlign.dominant_any
#print axioms Topimatic.ConvergenceAlign.k_neg_frequently_at
#print axioms Topimatic.ConvergenceAlign.k_pos_of_phase
#print axioms Topimatic.ConvergenceAlign.no_uniform_centre
#print axioms Topimatic.ConvergenceAlign.Q_tsum_complex
#print axioms Topimatic.ConvergenceAlign.Q_tsum_transl
#print axioms Topimatic.ConvergenceAlign.Q_tsum_comb
#print axioms Topimatic.ConvergenceAlign.Q_tsum_D
#print axioms Topimatic.PrecisionConvexity.two_width_gram
#print axioms Topimatic.PrecisionConvexity.precision_midconvex
#print axioms Topimatic.PrecisionClosure.rh_iff_precisionConvex
#print axioms Topimatic.AliciaHeart.common_height_recenter_identity
#print axioms Topimatic.ConvergenceFull.implication_II_flow
#print axioms Topimatic.ConvergenceFull.convergence_small_widths
#print axioms Topimatic.ConvergenceFull.one_translate_witness
#print axioms Topimatic.squares_of_band
#print axioms Topimatic.best_squares_of_band
#print axioms Topimatic.best_tau_of_band
#print axioms Topimatic.exists_rayleigh_min
#print axioms Topimatic.BandSquaresLong1000.long_weil
#print axioms Topimatic.BandSquaresLong5000.long_weil
#print axioms Topimatic.WindowsByMargin_U_0_51953125_100000.margin_weil
#print axioms Topimatic.WindowsByMargin_U_0_47265625_1000000.margin_weil
#print axioms Topimatic.WindowsByMargin_U_0_4375_10000000.margin_weil
#print axioms Topimatic.WindowsByMargin_U_0_41015625_100000000.margin_weil
#print axioms Topimatic.WindowsByMargin_n1_0_4375_1000000.margin_weil
#print axioms Topimatic.WindowsByMargin_n1_0_42578125_1000000.margin_weil
#print axioms Topimatic.WindowsByMargin_n1_0_40625_10000000.margin_weil
#print axioms Topimatic.WindowsByMargin_n1_0_39453125_10000000.margin_weil
#print axioms Topimatic.WindowsByMargin_n1_0_37109375_10000000.margin_weil
#print axioms Topimatic.WindowsByMargin_n1_0_37890625_100000000.margin_weil
#print axioms Topimatic.WindowsByMargin_n1_0_375_100000000.margin_weil
#print axioms Topimatic.WindowsByMargin_n1_0_34765625_100000000.margin_weil
#print axioms Topimatic.BandSchur.best_tau_eigenvalue
#print axioms Topimatic.BandSchur.article_form_eigen
#print axioms Topimatic.BandSchur.rayleigh_lower
#print axioms Topimatic.BandSchur.rayleigh_attained
#print axioms Topimatic.BandSchur.le_lamMin
#print axioms Topimatic.BandSchur.ldlt_explicit
#print axioms Topimatic.BandSchur.ldlt_blocks
#print axioms Topimatic.BandSchur.schur_any_order
#print axioms Topimatic.BandSchur.schur_bound
#print axioms Topimatic.BandSchur.schur_bound_false
#print axioms Topimatic.BandSchur.elim_order
#print axioms Topimatic.BandSchur.pd_any_order
#print axioms Topimatic.BandSchur.pd_of_pivots
#print axioms Topimatic.BandSchur.lastSchurComplement
#print axioms Topimatic.BandSchur.share_le
#print axioms Topimatic.BandSchur.certificate_rowsum
#print axioms Topimatic.BandSchur.certificate_frobenius
#print axioms Topimatic.BandSchur.rest_rowsum
#print axioms Topimatic.BandSchur.rest_frobenius
#print axioms Topimatic.GraspDominates.grasp_dominates
#print axioms Topimatic.TauMuBounds.tail_le
#print axioms Topimatic.DenseBlocks.near_sub_far_le
#print axioms Topimatic.DenseBlocks.blessed_of_sigma
#print axioms Topimatic.SeparatedMargin.separated_margin
#print axioms Topimatic.SeparatedMargin.separated_block_blessed
#print axioms Topimatic.VandermondeMargin.regular_block_gap
#print axioms Topimatic.VandermondeMargin.vandermonde_margin
#print axioms Topimatic.VandermondeMargin.regular_margin
#print axioms Topimatic.ConcreteBlock.eps_le
#print axioms Topimatic.TenBlock.block_ten_zeros_quarter
#print axioms Topimatic.TenBlock.dense_block_ten
#print axioms Topimatic.SeparatedBlocks.separated_block_S2adm
#print axioms Topimatic.SeparatedBlocks.n_separated_rays
#print axioms Topimatic.SeparatedBlocks.separated_block_abstract
#print axioms Topimatic.SeparatedBlocks.k_ge_bracket
#print axioms Topimatic.SeparatedBlocksFinal.abs_archTerm_le_log
#print axioms Topimatic.SeparatedBlocksFinal.bracket_wins
#print axioms Topimatic.SeparatedBlocksFinal.separated_block_all_widths
#print axioms Topimatic.TenBlock.dense_block_ten_pos
#print axioms Topimatic.BlockGershgorin.windows_by_margin
#print axioms Topimatic.GramCertificate.resid_comm
#print axioms Topimatic.GramCertificate.gramCheck_blocks
#print axioms Topimatic.GramCertificate.gram_windows_posDef
#print axioms Topimatic.GramCertificate.gram_windows_margin
#print axioms Topimatic.GramCertificate.gramBand_blocks
#print axioms Topimatic.GramCertificate.gramCheck_scaled
#print axioms Topimatic.GramCertificate.gramBand_scaled
#print axioms Topimatic.GramCertificate.gram_windows_by_margin
#print axioms Topimatic.BandSquaresLong1000N120.long_weil
#print axioms Topimatic.WindowsByMargin_n1_0_40234375_1000000.margin_weil
#print axioms Topimatic.BandSquaresWin.band0_weil
#print axioms Topimatic.BandSquaresWin.band1_weil
#print axioms Topimatic.BandSquaresWin.band2_weil
#print axioms Topimatic.BandSquaresWin.band3_weil
#print axioms Topimatic.BandSquaresWin.band4_weil
#print axioms Topimatic.BandSquaresWin.band5_weil
#print axioms Topimatic.BandSquaresWin.band6_weil
#print axioms Topimatic.BandSquaresWin.band7_weil
#print axioms Topimatic.BandSquaresWin.band8_weil
#print axioms Topimatic.BandSquaresWin.band9_weil
#print axioms Topimatic.BandSquaresWin.band10_weil
#print axioms Topimatic.BandSquaresWin.band11_weil
#print axioms Topimatic.BandSquaresWin.band12_weil
#print axioms Topimatic.BandSquaresLong5000N120.long_weil
#print axioms Topimatic.HandFromPrimes.phase_in_band
#print axioms Topimatic.HandFromPrimes.hollow_in_band
#print axioms Topimatic.HandFromPrimes.before_index_in_band
#print axioms Topimatic.HandFromPrimes.void_beyond_one_wheel
#print axioms Topimatic.HandFromPrimes.log_c_pos
#print axioms Topimatic.HandFromPrimes.wheelRadius_pos
#print axioms Topimatic.HandFromPrimes.S0W_pos'
#print axioms Topimatic.HandFromPrimes.log_gt_two_primeB
#print axioms Topimatic.HandFromPrimes.deltaN_eq
#print axioms Topimatic.HandFromPrimes.S0W_le_of_cert
#print axioms Topimatic.HandFromPrimes.delta_n_gt_half
#print axioms Topimatic.HandFromPrimes.band_nonempty
#print axioms Topimatic.HandFromPrimes.four_R_le_sq
#print axioms Topimatic.HandFromPrimes.zeta_band_hollow
#print axioms Topimatic.HandFromPrimes.defect_seen_in_band
#print axioms Topimatic.HandFromPrimes.aliasing_below_band
#print axioms Topimatic.HandFromPrimes.phase_blind_to_defect
#print axioms Topimatic.HandFromPrimes.T16_to_T15
#print axioms Topimatic.HandFromPrimes.T16_to_T15_zeta_half
#print axioms Topimatic.HandFromPrimes.T16_to_T1_zeta
#print axioms Topimatic.HandFromPrimes.T15_to_T16
#print axioms Topimatic.HandFromPrimes.AF_both_ways
#print axioms Topimatic.BandFromPrimes.band_floor_below_notch
#print axioms Topimatic.BandFromPrimes.hand_closed_of_band
#print axioms Topimatic.BandFromPrimes.band_of_implIII
#print axioms Topimatic.BandFromPrimes.log_c_pos
#print axioms Topimatic.BandFromPrimes.S0W_pos'
#print axioms Topimatic.BandFromPrimes.log_gt_two_primeB
#print axioms Topimatic.BandFromPrimes.golden_sq_mul
#print axioms Topimatic.BandFromPrimes.golden_pos
#print axioms Topimatic.BandFromPrimes.S0W_le_of_cert
#print axioms Topimatic.BandFromPrimes.sqrtR_lt_golden_mul_S0W
#print axioms Topimatic.BandFromPrimes.golden_notch_of_certs
#print axioms Topimatic.PairWeight.abs_pairWeight_le
#print axioms Topimatic.PairWeight.margin_hides_pair
#print axioms Topimatic.PairWeight.pair_excluded
#print axioms Topimatic.PairWeight.exclusion_reach
#print axioms Topimatic.PairWeight.no_exclusion_beyond
#print axioms Topimatic.PairWeight.reach_tendsto
#print axioms Topimatic.PairWeight.pairWeight_zero
#print axioms Topimatic.PairWeight.pairWeight_tendsto_double
#print axioms Topimatic.PairWeight.small_defect_not_excluded
#print axioms Topimatic.PairWeight.near_pair_nonneg
#print axioms Topimatic.PairWeight.index_zone_nonneg
#print axioms Topimatic.PairWeight.index_reaches_delta_iff
#print axioms Topimatic.PairWeight.beyond_delta_le_two
#print axioms Topimatic.PairWeight.small_defect_floor
#print axioms Topimatic.PairWeight.defect_R_over_eight
#print axioms Topimatic.PairWeight.blessed_part_not_lowered
#print axioms Topimatic.PairWeight.blessed_part_with_cross
#print axioms Topimatic.PairWeight.gap_thumb
#print axioms Topimatic.PairWeight.far_damped
#print axioms Topimatic.PairWeight.pairWeight_cycloid
#print axioms Topimatic.PairWeight.cos_nonpos_iff_first_arch
#print axioms Topimatic.PairWeight.thumb_side_one_spacing_iff
#print axioms Topimatic.PairWeight.neutral_one_spacing
#print axioms Topimatic.PairWeight.thumb_one_spacing
#print axioms Topimatic.PairWeight.thumb_cost_le
#print axioms Topimatic.PairWeight.thumb_contact_cost_grows
#print axioms Topimatic.PairWeight.schur_add_diagonal
#print axioms Topimatic.PairWeight.pivot_survives_thumb
