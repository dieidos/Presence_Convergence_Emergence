/- Axioms of the declarations of `Proof/2_Emergence/`, among the 1 715 declarations listed in
`CheckAllAxioms.names.txt`, next to this file. Expected: each depends on a part of `propext`,
`Classical.choice` and `Quot.sound` only, or on no axiom. -/
import Proof.«2_Emergence».T16_01_FineBracket
import Proof.«2_Emergence».T16_27_ArchUpper
import Proof.«2_Emergence».T16_28_SmoothApplied
import Proof.«2_Emergence».T16_29_PoleForm
import Proof.«2_Emergence».T16_30_ZeroTension
import Proof.«2_Emergence».T16_31_TwoTranslates
import Proof.«2_Emergence».T16_32_ConeTension
import Proof.«2_Emergence».T16_33_TwoRays
import Proof.«2_Emergence».T16_34_LowRangeAssembly
import Proof.«2_Emergence».T16_35_LambdaTwo
import Proof.«2_Emergence».T16_36_HighRangeOne
import Proof.«2_Emergence».T16_37_FarZeros
import Proof.«2_Emergence».T16_38_LowNearField
import Proof.«2_Emergence».T16_39_LowCentres
import Proof.«2_Emergence».T16_40_Straddle
import Proof.«2_Emergence».T16_41_LambdaTwoSynthesis
import Proof.«2_Emergence».T16_42_HighRangeWidthOne
import Proof.«2_Emergence».T16_43_NumericsLowRange
import Proof.«2_Emergence».T16_44_NumericsStraddle
import Proof.«2_Emergence».T16_45_NumericsWidthOne
import Proof.«2_Emergence».T16_46_TensionLink
import Proof.«2_Emergence».T16_48_PCEMorphisms
import Proof.«2_Emergence».T16_49_EmergencePositivity
import Proof.«2_Emergence».T16_50_ArchimedeanConstantBound
import Proof.«2_Emergence».T16_02_HalfNotchBound
import Proof.«2_Emergence».T16_03_CertifiedBounds
import Proof.«2_Emergence».T16_04_StrictPropagation
import Proof.«2_Emergence».T16_05_VariableNotch
import Proof.«2_Emergence».T16_06_HalfNotchCriteria
import Proof.«2_Emergence».T16_07_ArchimedeanConstant
import Proof.«2_Emergence».T16_08_ZeroGap
import Proof.«2_Emergence».T16_09_ThetaSlope
import Proof.«2_Emergence».T16_10_CollectiveDichotomy
import Proof.«2_Emergence».T16_11_WidthRoot
import Proof.«2_Emergence».T16_12_SignedCoverageAudit
import Proof.«2_Emergence».T16_13_RootCertificates
import Proof.«2_Emergence».T16_14_AllLargeWidths
import Proof.«2_Emergence».T16_15_HeightBound
import Proof.«2_Emergence».T16_16_WidthOneBound
import Proof.«2_Emergence».T16_17_CollectiveUpward
import Proof.«2_Emergence».T16_18_Zones
import Proof.«2_Emergence».T16_19_ArchSecond
import Proof.«2_Emergence».T16_20_LowRange
import Proof.«2_Emergence».T16_21_OrderTwo
import Proof.«2_Emergence».T16_22_SmoothForm
import Proof.«2_Emergence».T16_23_NumericsPrimeB
import Proof.«2_Emergence».T16_24_LambdaPractised
import Proof.«2_Emergence».T16_25_HighRangePrimeB2
import Proof.«2_Emergence».T16_26_ArchHomogeneous

#print axioms Topimatic.Fine.fine_strict_mono
#print axioms Topimatic.Fine.theorem_W_fine
#print axioms Topimatic.ArchUpper.abs_archTerm_le
#print axioms Topimatic.SmoothApplied.arch_two_translates
#print axioms Topimatic.PoleForm.pole_two_translates
#print axioms Topimatic.ZeroTension.k_nonneg_of_taut
#print axioms Topimatic.ZeroTension.taut_iff_two
#print axioms Topimatic.ZeroTension.taut_upward
#print axioms Topimatic.ZeroTension.lambdaR_le_lambdaT
#print axioms Topimatic.ZeroTension.taut_of_lambdaT_lt
#print axioms Topimatic.ZeroTension.lambdaT_eq_zero_iff_RH
#print axioms Topimatic.ZeroTension.taut_of_kform
#print axioms Topimatic.ZeroTension.lambdaT_le_of_kform
#print axioms Topimatic.TwoTranslates.two_translates_margin
#print axioms Topimatic.ConeTension.two_rays_iff_minors
#print axioms Topimatic.ConeTension.two_rays_of_cone
#print axioms Topimatic.ConeTension.taut_zeta_iff_minors
#print axioms Topimatic.ConeTension.taut_Sadm_iff_two_rays
#print axioms Topimatic.TwoRays.comb_sq_le
#print axioms Topimatic.TwoRays.arch_two_all
#print axioms Topimatic.TwoRays.pole_two_all
#print axioms Topimatic.TwoRays.two_translates_margin
#print axioms Topimatic.TwoRays.two_translates_free
#print axioms Topimatic.TwoRays.taut_of_S2adm_le
#print axioms Topimatic.TwoRays.taut_nonempty
#print axioms Topimatic.TwoRays.lambdaT_le_S2adm
#print axioms Topimatic.TwoRays.lambdaT_eq_zero_iff_RH
#print axioms Topimatic.LowRangeAssembly.low_range_margin
#print axioms Topimatic.LowRangeAssembly.low_range_two
#print axioms Topimatic.LowRangeAssembly.low_range_two_near
#print axioms Topimatic.LowRangeAssembly.pair_form_nonneg
#print axioms Topimatic.LambdaTwo.straddle_of_bounds
#print axioms Topimatic.LambdaTwo.two_translates_of_half_certificate
#print axioms Topimatic.HighRange.margin_one_nonneg
#print axioms Topimatic.HighRange.high_one
#print axioms Topimatic.HighRange.hhigh_one
#print axioms Topimatic.FarZeros.profile_le
#print axioms Topimatic.FarZeros.far_sum_trudgian
#print axioms Topimatic.LowNearField.lowNear_of_two_zeros
#print axioms Topimatic.LowNearField.lowFar_of_two_zeros
#print axioms Topimatic.LowNearField.two_zeros_of_gap
#print axioms Topimatic.LowCentres.far_zeros
#print axioms Topimatic.LowCentres.low_far_margin
#print axioms Topimatic.LowCentres.low_certificate
#print axioms Topimatic.Straddle.abs_k_le
#print axioms Topimatic.Straddle.straddle_of_formula
#print axioms Topimatic.Straddle.straddle_explicit
#print axioms Topimatic.Straddle.k_low_lower
#print axioms Topimatic.Straddle.straddle_numeric
#print axioms Topimatic.Straddle.two_translates_assembled
#print axioms Topimatic.LambdaTwoSynthesis.straddle_both_high
#print axioms Topimatic.LambdaTwoSynthesis.two_translates_reduced
#print axioms Topimatic.LambdaTwoSynthesis.summable_far
#print axioms Topimatic.LambdaTwoSynthesis.two_translates_published
#print axioms Topimatic.HighRange.two_translates_one
#print axioms Topimatic.LambdaTwoNumerics.sNu_le
#print axioms Topimatic.LambdaTwoNumerics.hnear_S0
#print axioms Topimatic.LambdaTwoNumerics.hfar_S0
#print axioms Topimatic.LambdaTwoNumerics.kbLow_S0_ge
#print axioms Topimatic.LambdaTwoNumerics.wLow_ge
#print axioms Topimatic.LambdaTwoNumerics.K0_le
#print axioms Topimatic.LambdaTwoNumerics.mid_sq_le
#print axioms Topimatic.LambdaTwoNumerics.hstr_S0
#print axioms Topimatic.LambdaTwoNumerics.lambda2_published
#print axioms Topimatic.LambdaTwoNumerics.hnear_one
#print axioms Topimatic.LambdaTwoNumerics.hfar_one
#print axioms Topimatic.LambdaTwoNumerics.kbLow_one_ge
#print axioms Topimatic.LambdaTwoNumerics.wLow_one_ge
#print axioms Topimatic.LambdaTwoNumerics.mid_sq_one_le
#print axioms Topimatic.LambdaTwoNumerics.hstr_one
#print axioms Topimatic.LambdaTwoNumerics.two_translates_width_one
#print axioms Topimatic.TensionLink.taut_width_one
#print axioms Topimatic.TensionLink.lambdaT_le_one
#print axioms Topimatic.TensionLink.tension_zero_iff_RH_published
#print axioms Topimatic.PCEMorphisms.Dans.map_emergent
#print axioms Topimatic.PCEMorphisms.Dans.map_topi
#print axioms Topimatic.EmergencePositivity.emergence_transl
#print axioms Topimatic.EmergencePositivity.all_or_nothing_RH
#print axioms Topimatic.EmergenceLink.aPsi_le_bound
#print axioms Topimatic.HalfNotchBound.half_notch_index
#print axioms Topimatic.EmergenceBound.k_even
#print axioms Topimatic.EmergenceBound.theorem_W_signed
#print axioms Topimatic.EmergenceBound.bracket_mono
#print axioms Topimatic.EmergenceBound.k_pos_of_bracket
#print axioms Topimatic.EmergenceBound.lambdaR_eq_zero_iff_RH
#print axioms Topimatic.EmergenceBound.lambdaR_le_of_certificate
#print axioms Topimatic.EmergenceBound.lambdaR_le_of_slices
#print axioms Topimatic.EmergenceBound.digamma_quarter
#print axioms Topimatic.EmergenceBound.aPsi_eq_closeA
#print axioms Topimatic.EmergenceBound.lambdaR_eq_zero_iff_RH_of_certificate
#print axioms Topimatic.EmergenceBound.verified_of_theoremV
#print axioms Topimatic.EmergenceBound.trudG_antitone
#print axioms Topimatic.EmergenceBound.lemma_W_prime
#print axioms Topimatic.EmergenceBound.lambdaR_le_S_W
#print axioms Topimatic.EmergenceBound.lambdaR_le_S_N
#print axioms Topimatic.EmergenceBound.defect_mono
#print axioms Topimatic.EmergenceStrict.integrable_k_gauss
#print axioms Topimatic.EmergenceStrict.exists_k_pos
#print axioms Topimatic.EmergenceStrict.propagation_strict
#print axioms Topimatic.HalfNotchThreshold.half_notch_var_index
#print axioms Topimatic.HalfNotchThreshold.half_notch_var
#print axioms Topimatic.HalfNotchThreshold.half_notch_pos
#print axioms Topimatic.HalfNotchThreshold.k_pos_above_cran
#print axioms Topimatic.HalfNotchThreshold.index_W_cran
#print axioms Topimatic.HalfNotch.handClosed_mono
#print axioms Topimatic.HalfNotch.rh_iff_notches_le_half
#print axioms Topimatic.HalfNotch.rh_iff_below_half
#print axioms Topimatic.HalfNotch.empty_palm
#print axioms Topimatic.HalfNotch.collapse_is_W
#print axioms Topimatic.HalfNotch.uniform_bound_ge_W
#print axioms Topimatic.HalfNotch.count_blind
#print axioms Topimatic.HalfNotch.uniform_bound_floor
#print axioms Topimatic.HalfNotch.hand_iff_tate_full
#print axioms Topimatic.HalfNotch.palm_empty
#print axioms Topimatic.EmergenceLink.binetG_mono
#print axioms Topimatic.EmergenceLink.aPsi_closed
#print axioms Topimatic.EmergenceLink.lambdaR_le_S_W'
#print axioms Topimatic.EmergenceLink.lambdaR_le_S_N'
#print axioms Topimatic.ThetaGap.binetG_lower_fine
#print axioms Topimatic.ThetaGap.key_V
#print axioms Topimatic.ThetaGap.theta_increment_core
#print axioms Topimatic.ThetaGap.thetaIncrement_rs
#print axioms Topimatic.ThetaGap.lambdaR_le_S_W_noTheta
#print axioms Topimatic.ThetaSlope.rsTheta_slope
#print axioms Topimatic.ThetaSlope.slopeD_nonneg
#print axioms Topimatic.AllOrNothing.all_or_nothing
#print axioms Topimatic.EmergenceAlign.primeB_continuousOn
#print axioms Topimatic.EmergenceAlign.primeB_six_le
#print axioms Topimatic.EmergenceAlign.primeB_le_Bbar
#print axioms Topimatic.EmergenceAlign.psi_le_thetaX
#print axioms Topimatic.EmergenceAlign.primeB_le_Bbar_thetaX
#print axioms Topimatic.EmergenceAlign.Phi_continuousOn
#print axioms Topimatic.EmergenceAlign.S0_existsUnique
#print axioms Topimatic.EmergenceAlign.Phibar_strictMono
#print axioms Topimatic.PCEClosureAudit.emergence_pointwise
#print axioms Topimatic.PCEClosureAudit.emergence_entries_pos
#print axioms Topimatic.PCEClosureAudit.emergence_same_sign
#print axioms Topimatic.PCEClosureAudit.negative_requires_mixed_signs
#print axioms Topimatic.PCEClosureAudit.emergence_with_negative_collective_if_not_RH
#print axioms Topimatic.PCEClosureAudit.returned_positive_iff_RH
#print axioms Topimatic.PCEClosureAudit.emergence_cone_separation
#print axioms Topimatic.WSeams.lambdaR_le_S_W_Bbar
#print axioms Topimatic.WSeams.S0_existsUnique_paper
#print axioms Topimatic.WRange.primeB_le_of_six
#print axioms Topimatic.WRange.Phi_gt_two
#print axioms Topimatic.WRange.k_pos_window
#print axioms Topimatic.WRange.binetG_ge_bump
#print axioms Topimatic.WRange.arch_ge_bump
#print axioms Topimatic.WRange.k_pos_fold
#print axioms Topimatic.WRange.k_pos_W_all
#print axioms Topimatic.WRange.index_W_all
#print axioms Topimatic.WRange.index_W_all_c
#print axioms Topimatic.WRange.index_W_zeta_1000
#print axioms Topimatic.WRange.hand_W_zeta_1000
#print axioms Topimatic.HeightOne.log_le_of_pow
#print axioms Topimatic.HeightOne.log_ge_of_pow
#print axioms Topimatic.HeightOne.exp_ge
#print axioms Topimatic.HeightOne.term_le
#print axioms Topimatic.HeightOne.head_le
#print axioms Topimatic.HeightOne.tail_bound
#print axioms Topimatic.HeightOne.primeB_one_le
#print axioms Topimatic.HeightOne.Ahalf_one_le
#print axioms Topimatic.HeightOne.Hhalf_one_le
#print axioms Topimatic.HeightOne.empty_palm_1e18
#print axioms Topimatic.WidthOne.bracket_one_pos
#print axioms Topimatic.WidthOne.lambdaR_le_one
#print axioms Topimatic.EmergenceCollective.KForm_upward
#print axioms Topimatic.ZoneT16.zone_compact
#print axioms Topimatic.ZoneT16.rh_iff_zones
#print axioms Topimatic.ZoneT16.rh_iff_signed_W
#print axioms Topimatic.ArchSecond.digamma_second_difference
#print axioms Topimatic.LowRange.two_zero_margin_near
#print axioms Topimatic.LowRange.gram_weighted
#print axioms Topimatic.LowRange.two_zero_lower
#print axioms Topimatic.OrderTwo.summable_primeTerm2
#print axioms Topimatic.OrderTwo.prime_two_translates
#print axioms Topimatic.OrderTwo.two_translates_lower
#print axioms Topimatic.OrderTwo.Q_pair
#print axioms Topimatic.SmoothForm.smooth_form_near
#print axioms Topimatic.SmoothForm.smooth_form_far
#print axioms Topimatic.LambdaTwoNumerics.headS_le
#print axioms Topimatic.LambdaTwoNumerics.primeB_S0_le
#print axioms Topimatic.LambdaPractised.finite_certificate
#print axioms Topimatic.LambdaPractised.margin_of_gt
#print axioms Topimatic.LambdaPractised.neg_rational_of_lt
#print axioms Topimatic.LambdaPractised.rh_iff_margins
#print axioms Topimatic.HighRange.head2_le
#print axioms Topimatic.HighRange.tail2_le
#print axioms Topimatic.HighRange.primeB2_one_le
#print axioms Topimatic.ArchHomogeneous.binetG_lipschitz
#print axioms Topimatic.ArchHomogeneous.binetG_second_global
#print axioms Topimatic.ArchHomogeneous.arch_first_hom
#print axioms Topimatic.ArchHomogeneous.arch_second_hom
#print axioms Topimatic.ArchHomogeneous.arch_mono_hom
