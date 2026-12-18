/- Axioms of the declarations of `Proof/8_AF/`, among the 1 715 declarations listed in
`CheckAllAxioms.names.txt`, next to this file. Expected: each depends on a part of `propext`,
`Classical.choice` and `Quot.sound` only, or on no axiom. -/
import Proof.«8_AF».AF_01_UniversalClosure
import Proof.«8_AF».AF_02_UniversalReplay
import Proof.«8_AF».AF_03_ExternalReturn
import Proof.«8_AF».AF_04_ExternalClosure
import Proof.«8_AF».AF_06_ReturnAF
import Proof.«8_AF».AF_07_TightLink
import Proof.«8_AF».AF_08_IntermediateReplay
import Proof.«8_AF».AF_09_HilbertRealization
import Proof.«8_AF».AF_10_Mirror
import Proof.«8_AF».AF_11_AdmissibleWidth
import Proof.«8_AF».AF_12_Loop4816
import Proof.«8_AF».AF_13_DiskReceipts
import Proof.«8_AF».AF_14_CellReceipt
import Proof.«8_AF».AF_15_PairMomentCertificate
import Proof.«8_AF».AF_16_CellReturn
import Proof.«8_AF».AF_17_Topimatics
import Proof.«8_AF».AF_18_EighteenForms
import Proof.«8_AF».AF_19_CellAF
import Proof.«8_AF».AF_20_ReplaySucceeds
import Proof.«8_AF».AF_24_EngineReceipts
import Proof.«8_AF».AF_25_MirrorCover

#print axioms Topimatic.TopimaticsClosure.response_exists_iff
#print axioms Topimatic.TopimaticsClosure.respond_union
#print axioms Topimatic.TopimaticsClosure.preserve_old_energy
#print axioms Topimatic.TopimaticsClosure.heart_eq_heart_iff_RH
#print axioms Topimatic.TopimaticsClosure.closure_iff_full_cohomology
#print axioms Topimatic.TopimaticsClosure.closure_iff_hand_no_void
#print axioms Topimatic.TopimaticsClosure.closure_iff_grasp_equals_bless
#print axioms Topimatic.TopimaticsClosure.canonicalProposal
#print axioms Topimatic.TopimaticsClosure.margin_nonpos_of_obstruction
#print axioms Topimatic.TopimaticsClosure.gluing_loss_necessary
#print axioms Topimatic.TopimaticsClosure.obstruction_blocks_request
#print axioms Topimatic.TopimaticsFinal.universal_replay_iff
#print axioms Topimatic.RHIntegration.external_prover_iff_RH
#print axioms Topimatic.RHIntegration.integrated_closure
#print axioms Topimatic.RHIntegration.zeta_prover_iff_RH
#print axioms Topimatic.RHIntegration.heightBlock_stable
#print axioms Topimatic.RHIntegration.finite_request_covered
#print axioms Topimatic.RHIntegration.closure_iff_cofinal_blessing
#print axioms Topimatic.ReturnAF.two_translates_pos
#print axioms Topimatic.ReturnAF.quad_two_pos
#print axioms Topimatic.ReturnAF.AF_two_terms
#print axioms Topimatic.XorTight.taut_iff_tightCase
#print axioms Topimatic.XorTight.tightCase_two_S2adm
#print axioms Topimatic.XorTight.tightCase_two_above_lambdaT
#print axioms Topimatic.XorTight.AF_two_charge
#print axioms Topimatic.IntermediateBlocks.weights_eq_zero_of_mom
#print axioms Topimatic.IntermediateBlocks.norm_pos
#print axioms Topimatic.IntermediateBlocks.xor_high_pos
#print axioms Topimatic.IntermediateBlocks.replay_high
#print axioms Topimatic.IntermediateBlocks.replay_translate
#print axioms Topimatic.RigidityAlign.form_neg_one_of_density
#print axioms Topimatic.RigidityAlign.exists_mirror_equiv
#print axioms Topimatic.MirrorTate.tate_H1_trivial
#print axioms Topimatic.MirrorTate.tate_H0_card
#print axioms Topimatic.MirrorTate.tate_H0_full_iff
#print axioms Topimatic.MirrorTate.rh_iff_tate_full
#print axioms Topimatic.MirrorTate.values_count
#print axioms Topimatic.MirrorTate.values_H0_card
#print axioms Topimatic.MirrorTate.pairs_sup_eq_neg_index
#print axioms Topimatic.MirrorTate.pairs_unbounded
#print axioms Topimatic.AdmissibleWidth.exists_admissible_width
#print axioms Topimatic.AdmissibleWidth.lambdaR_eq_zero_iff_RH
#print axioms Topimatic.AdmissibleWidth.admissible_descent_iff
#print axioms Topimatic.AdmissibleWidth.rh_iff_halving_stable
#print axioms Topimatic.Loop4816.implIII_of_M4
#print axioms Topimatic.Loop4816.M4_of_implIII
#print axioms Topimatic.Loop4816.M16_of_implIII
#print axioms Topimatic.Loop4816.implIII_of_M16
#print axioms Topimatic.Loop4816.M8_iff_pure
#print axioms Topimatic.Loop4816.side_4_8
#print axioms Topimatic.Loop4816.side_8_16
#print axioms Topimatic.Loop4816.side_16_4
#print axioms Topimatic.Loop4816.triangle
#print axioms Topimatic.Loop4816.vertices_iff_RH
#print axioms Topimatic.AliciaHeart.transverse_bound_of_two_disks
#print axioms Topimatic.AliciaHeart.receipt_of_full_disk
#print axioms Topimatic.AliciaHeart.receipt_radius_budget
#print axioms Topimatic.AliciaHeart.small_receipts_iff_on_line
#print axioms Topimatic.AliciaHeart.rh_of_arbitrarily_small_pair_receipts
#print axioms Topimatic.AliciaHeart.rh_iff_small_receipts_on_double_cells
#print axioms Topimatic.AliciaHeart.DiskReceipt.height_gap_bound
#print axioms Topimatic.AliciaHeart.heart_transmits_disk_receipt
#print axioms Topimatic.AliciaHeart.heart_of_pair_moment_budget
#print axioms Topimatic.AliciaHeart.stable_pair_real_moments
#print axioms Topimatic.AliciaHeart.DiskReceipt.moment_gap_lower
#print axioms Topimatic.AliciaHeart.same_height_recenter_alternative
#print axioms Topimatic.TopimaticsDiagram.primes_to_zeros
#print axioms Topimatic.TopimaticsDiagram.zeros_to_primes
#print axioms Topimatic.TopimaticsDiagram.T01
#print axioms Topimatic.TopimaticsDiagram.T02
#print axioms Topimatic.TopimaticsDiagram.T03
#print axioms Topimatic.TopimaticsDiagram.T04
#print axioms Topimatic.TopimaticsDiagram.T05
#print axioms Topimatic.TopimaticsDiagram.T06
#print axioms Topimatic.TopimaticsDiagram.T07
#print axioms Topimatic.TopimaticsDiagram.T08
#print axioms Topimatic.TopimaticsDiagram.T09
#print axioms Topimatic.TopimaticsDiagram.T10
#print axioms Topimatic.TopimaticsDiagram.T11
#print axioms Topimatic.TopimaticsDiagram.T12
#print axioms Topimatic.TopimaticsDiagram.T13
#print axioms Topimatic.TopimaticsDiagram.T14
#print axioms Topimatic.TopimaticsDiagram.T15
#print axioms Topimatic.TopimaticsDiagram.T16
#print axioms Topimatic.TopimaticsDiagram.A01
#print axioms Topimatic.TopimaticsDiagram.A02
#print axioms Topimatic.TopimaticsDiagram.A03
#print axioms Topimatic.TopimaticsDiagram.A04
#print axioms Topimatic.TopimaticsDiagram.A05
#print axioms Topimatic.TopimaticsDiagram.A06
#print axioms Topimatic.TopimaticsDiagram.A07
#print axioms Topimatic.TopimaticsDiagram.A08
#print axioms Topimatic.TopimaticsDiagram.A09
#print axioms Topimatic.TopimaticsDiagram.A10
#print axioms Topimatic.TopimaticsDiagram.A11
#print axioms Topimatic.TopimaticsDiagram.A12
#print axioms Topimatic.TopimaticsDiagram.A13
#print axioms Topimatic.TopimaticsDiagram.A14
#print axioms Topimatic.TopimaticsDiagram.A15
#print axioms Topimatic.TopimaticsDiagram.A16
#print axioms Topimatic.TopimaticsDiagram.AF_cone
#print axioms Topimatic.TopimaticsDiagram.AF_residual
#print axioms Topimatic.TopimaticsDiagram.AF_obstruction
#print axioms Topimatic.TopimaticsDiagram.AF_universal_iff
#print axioms Topimatic.TopimaticsDiagram.AF_moment_return
#print axioms Topimatic.EighteenForms.T5
#print axioms Topimatic.EighteenForms.T6
#print axioms Topimatic.EighteenForms.intro
#print axioms Topimatic.EighteenForms.T1
#print axioms Topimatic.EighteenForms.T2
#print axioms Topimatic.EighteenForms.T3
#print axioms Topimatic.EighteenForms.T4
#print axioms Topimatic.EighteenForms.T7
#print axioms Topimatic.EighteenForms.T8
#print axioms Topimatic.EighteenForms.T9
#print axioms Topimatic.EighteenForms.T10
#print axioms Topimatic.EighteenForms.T11
#print axioms Topimatic.EighteenForms.T12
#print axioms Topimatic.EighteenForms.T13
#print axioms Topimatic.EighteenForms.T14
#print axioms Topimatic.EighteenForms.T15
#print axioms Topimatic.EighteenForms.T16
#print axioms Topimatic.EighteenForms.conclusion
#print axioms Topimatic.EighteenForms.T14_precision
#print axioms Topimatic.EighteenForms.T15_centre
#print axioms Topimatic.CellAF.cellTerm_real
#print axioms Topimatic.CellAF.cellTerm_conj
#print axioms Topimatic.CellAF.cell_in_tension
#print axioms Topimatic.ReplaySucceeds.replay_always_iff_RH
#print axioms Topimatic.RiemannHypothesisPractice.rh_of_engine_receipts
#print axioms Topimatic.MirrorCover.polarization
#print axioms Topimatic.MirrorCover.pivot_identity
#print axioms Topimatic.MirrorCover.mirror_gram_coupling
#print axioms Topimatic.MirrorCover.mirror_pivot_split
#print axioms Topimatic.MirrorCover.mirror_pivot_pos_iff
#print axioms Topimatic.MirrorCover.mirror_golden
#print axioms Topimatic.MirrorCover.mirror_chain_two
#print axioms Topimatic.MirrorCover.designated_kernel
#print axioms Topimatic.MirrorCover.pair_mirror
#print axioms Topimatic.MirrorCover.pair_fingers
#print axioms Topimatic.MirrorCover.pair_weight_polarized
#print axioms Topimatic.MirrorCover.pair_norm_sq
#print axioms Topimatic.MirrorCover.pair_coupling_cos
#print axioms Topimatic.MirrorCover.hand_pivot
#print axioms Topimatic.MirrorCover.floor_wheel_radius
#print axioms Topimatic.MirrorCover.floor_wheel_notches
#print axioms Topimatic.MirrorCover.cover_half
#print axioms Topimatic.MirrorCover.fill_iff_fixed
#print axioms Topimatic.MirrorCover.cover_of_fixed
#print axioms Topimatic.MirrorCover.cover_surjective
#print axioms Topimatic.MirrorCover.zeros_cover
#print axioms Topimatic.MirrorCover.zero_fills_iff_fixed
#print axioms Topimatic.MirrorCover.zeros_fill_iff_RH
#print axioms Topimatic.MirrorCover.cover_blind_to_defect
#print axioms Topimatic.MirrorCover.cover_cannot_decide_fill
#print axioms Topimatic.MirrorCover.fill_is_pointwise
#print axioms Topimatic.MirrorCover.sub_cover
#print axioms Topimatic.MirrorCover.half_norm_sq
#print axioms Topimatic.MirrorCover.lag_eq
#print axioms Topimatic.MirrorCover.lag_zero_iff_fill
#print axioms Topimatic.MirrorCover.pivot_eq_cover_times_lag
#print axioms Topimatic.MirrorCover.golden_root
#print axioms Topimatic.MirrorCover.golden_lag
#print axioms Topimatic.MirrorCover.conjM_apply
#print axioms Topimatic.MirrorCover.pairX_ne
#print axioms Topimatic.MirrorCover.pair_coupling
#print axioms Topimatic.MirrorCover.pair_lag_cycloid
#print axioms Topimatic.MirrorCover.pair_fixed_iff
#print axioms Topimatic.MirrorCover.cos_still_iff
#print axioms Topimatic.MirrorCover.wheel_still_iff_filled
#print axioms Topimatic.MirrorCover.lag_contact_isolated
#print axioms Topimatic.MirrorCover.floor_contact_spacing
#print axioms Topimatic.MirrorCover.wheel_re
#print axioms Topimatic.MirrorCover.wheel_locus_dichotomy
#print axioms Topimatic.MirrorCover.point_iff_filled
#print axioms Topimatic.MirrorCover.cover_blind_point_circle
#print axioms Topimatic.MirrorCover.pair_circle_radius
#print axioms Topimatic.MirrorCover.rolling_radius_tendsto
#print axioms Topimatic.MirrorCover.radius_product
#print axioms Topimatic.MirrorCover.height_is_wheel_time
#print axioms Topimatic.MirrorCover.cos_eq_half
#print axioms Topimatic.MirrorCover.cycloid_speed
#print axioms Topimatic.MirrorCover.integral_sin_half
#print axioms Topimatic.MirrorCover.cycloid_arch_length
#print axioms Topimatic.MirrorCover.contact_spacing_tendsto
#print axioms Topimatic.MirrorCover.arch_of_pair_circle
#print axioms Topimatic.MirrorCover.contact_speed_zero
#print axioms Topimatic.MirrorCover.speed_sq_eq_two_height
#print axioms Topimatic.MirrorCover.golden_height
#print axioms Topimatic.MirrorCover.circle_radius_eq
#print axioms Topimatic.MirrorCover.circle_point_iff_fixed
#print axioms Topimatic.MirrorCover.cohomology_full_iff_circles_points
#print axioms Topimatic.MirrorCover.pair_stable
#print axioms Topimatic.MirrorCover.pair_cohomology_full_iff
#print axioms Topimatic.MirrorCover.passage_crossing
#print axioms Topimatic.MirrorCover.xor_one_eq
#print axioms Topimatic.MirrorCover.mand_eq_one_sub_xor
#print axioms Topimatic.MirrorCover.mand_eq_one_iff_fixed
#print axioms Topimatic.MirrorCover.mand_zero_eq_one_iff_fills
#print axioms Topimatic.MirrorCover.cover_cannot_decide_mand
#print axioms Topimatic.MirrorCover.cover_blind_to_lag
#print axioms Topimatic.MirrorCover.Coord.xorPair_eq_xor
#print axioms Topimatic.MirrorCover.Coord.xorPair_expand
#print axioms Topimatic.MirrorCover.Coord.sqNorm_ne_zero
#print axioms Topimatic.MirrorCover.Coord.two_lag_eq_xor
#print axioms Topimatic.MirrorCover.Coord.norm_split_cover_xor
#print axioms Topimatic.MirrorCover.Coord.xorPair_eq_zero_iff
#print axioms Topimatic.MirrorCover.Coord.xor_cover_fill
