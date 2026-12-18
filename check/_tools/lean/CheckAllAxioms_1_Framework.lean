/- Axioms of the declarations of `Proof/1_Framework/`, among the 1 715 declarations listed in
`CheckAllAxioms.names.txt`, next to this file. Expected: each depends on a part of `propext`,
`Classical.choice` and `Quot.sound` only, or on no axiom. -/
import Proof.«1_Framework».T01_02_ZetaSpectrum
import Proof.«1_Framework».T01_03_GenusOneModel
import Proof.«1_Framework».T01_04_UnboundedZeros
import Proof.«1_Framework».T01_05_NormBound
import Proof.«1_Framework».T01_06_UniformGap
import Proof.«1_Framework».T01_07_NewPivots
import Proof.«1_Framework».T01_09_ZetaFormulaTransfer
import Proof.«1_Framework».T01_10_Equivalences
import Proof.«1_Framework».T01_11_EightForms
import Proof.«1_Framework».T01_12_PalindromeReturn
import Proof.«1_Framework».T01_13_OffLineCountermodel
import Proof.«1_Framework».T01_14_EmptyPalm
import Proof.«1_Framework».T01_15_MirrorRealization
import Proof.«1_Framework».T01_17_CommonMapOrthogonality
import Proof.«1_Framework».T01_18_BarrierBlindMultiset
import Proof.«1_Framework».T01_19_BlockGershgorin

#print axioms Topimatic.ZetaSpectrum.ratio_neg_one_zeta
#print axioms Topimatic.ZetaSpectrum.spectrum
#print axioms Topimatic.ZetaSpectrum.rh_iff_pure
#print axioms Topimatic.GenusOne.Q_nonneg_iff
#print axioms Topimatic.GenusOne.roots_on_circle
#print axioms Topimatic.GenusOne.not_on_circle
#print axioms Topimatic.GenusOne.positivity_iff_closed
#print axioms Topimatic.ZeroHeights.zerosUnbounded
#print axioms Topimatic.ZeroHeights.Gam_posDef_free
#print axioms Topimatic.FormBound.re_sq_le_normsq
#print axioms Topimatic.FormBound.form_le_normsq
#print axioms Topimatic.FormBound.form_eq_iff_RH
#print axioms Topimatic.FormBound.mirror_le_iff_RH
#print axioms Topimatic.AliciaAudit.rh_of_uniform_lower_gap
#print axioms Topimatic.AliciaAudit.rh_iff_uniform_lower_gap
#print axioms Topimatic.NewPivots.rh_iff_new_pivots
#print axioms Topimatic.NewPivots.qf_Bw
#print axioms Topimatic.ZetaUnconditional.half_notch_var_zeta
#print axioms Topimatic.ZetaUnconditional.empty_palm_zeta
#print axioms Topimatic.HandChain.void_exists
#print axioms Topimatic.HandChain.no_void_of_nonpos
#print axioms Topimatic.HandChain.void_iff
#print axioms Topimatic.HandChain.void_unique
#print axioms Topimatic.HandChain.thumb_in_gap
#print axioms Topimatic.HandChain.exists_reindex
#print axioms Topimatic.HandChain.spectrum_tsum_eq
#print axioms Topimatic.HandChain.k_eq_of_spectrum
#print axioms Topimatic.HandChain.explicitFormula_transfer
#print axioms Topimatic.HandChain.explicitFormula_all
#print axioms Topimatic.HandChain.empty_palm_all
#print axioms Topimatic.HandChain.noVoid_iff_pure
#print axioms Topimatic.HandChain.translates_nonneg_of_pure
#print axioms Topimatic.HandChain.chain
#print axioms Topimatic.HandChain.falseWorld_not_pure
#print axioms Topimatic.HandChain.falseWorld_k
#print axioms Topimatic.HandChain.falseWorld_count_blind
#print axioms Topimatic.HandChain.falseWorld_thumb
#print axioms Topimatic.HandChain.false_world
#print axioms Topimatic.EightForms.rh_iff_primeSmoothedDensity_pos
#print axioms Topimatic.EightForms.eight_forms
#print axioms Topimatic.Palindrome.palindrome_closure
#print axioms Topimatic.Palindrome.closure_of_uniform_model
#print axioms Topimatic.FalseWorldBand.false_world_delta
#print axioms Topimatic.AliciaDirections.cohomology_deficit_iff_negative
#print axioms Topimatic.AliciaDirections.empty_palm_alignment_iff
#print axioms Topimatic.AliciaDirections.empty_palm_with_both_directions
#print axioms Topimatic.AliciaDirections.empty_palm_lifts_direction
#print axioms Topimatic.AliciaDirections.signed_hand_form
#print axioms Topimatic.AliciaDirections.signed_hand_nonnegative_iff
#print axioms Topimatic.AliciaDirections.empty_palm_lift_form
#print axioms Topimatic.AliciaDirections.nonzero_empty_palm_lift_negative
#print axioms Topimatic.AliciaDirections.all_signed_hand_nonnegative_iff_full_H0
#print axioms Topimatic.Topimatics.extension_iff_fixed
#print axioms Topimatic.Topimatics.fixed_of_budget
#print axioms Topimatic.Topimatics.extension_iff_maximal_growth
#print axioms Topimatic.CommonMap.phase_modulus_orthogonal
#print axioms Topimatic.barrier_blind_multiset
#print axioms Topimatic.BlockGershgorin.block_gershgorin
