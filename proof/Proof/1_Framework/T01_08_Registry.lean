/- Principal attachment: T1; location: Proof.
Used by the 33 anchors: none (registry of the results: rows, anchors, resources used).
The T15 anchor `Registry.hand_two_levels` is in T15_22_TwoLevelsTheorem.lean. -/
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_01_TwoReadings
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_03_NeutralPhase
import Proof.«7_The_E_cycle».«74_Band_squares».T12_01_SquareDecomposition
import Proof.«1_Framework».T01_02_ZetaSpectrum
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_04_NeighborWeight
import Proof.«7_The_E_cycle».«71_Presence».A07_01_LatticeEstimate
import Proof.«2_Emergence».T16_01_FineBracket
import Proof.«7_The_E_cycle».«71_Presence».A07_03_ZeroCount
import Proof.«7_The_E_cycle».«74_Band_squares».T12_02_SchurBounds
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_05_ExclusionAndVoid
import Proof.«5_The_P_cycle».«54_Almost_all_centres».A04_01_AnalyticBounds
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_06_MiddleFinger
import Proof.«2_Emergence».T16_07_ArchimedeanConstant
import Proof.«2_Emergence».T16_04_StrictPropagation
import Proof.«5_The_P_cycle».«51_Barrier_for_upper_bounds».T04_05_WidthMonotonicity
import Proof.«9_Conclusion».A15_01_Certificates
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_02_MirrorReflection
import Proof.«1_Framework».T01_07_NewPivots
import Proof.«7_The_E_cycle».«71_Presence».T13_02_PairMoments
import Proof.«6_The_C_cycle».«61_Alicias_classes».T08_01_Closure
import Proof.«7_The_E_cycle».«73_Convergence».T14_01_PairReflection
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_07_CenterUniqueness
import Proof.«5_The_P_cycle».«52_Certified_window».T05_01_VerifiedCohomology
import Proof.«1_Framework».T01_03_GenusOneModel
import Proof.«5_The_P_cycle».«53_Returning_readings».T07_01_PrimeZeroIdentity
import Proof.«8_AF».AF_10_Mirror
import Proof.«5_The_P_cycle».«54_Almost_all_centres».T06_01_ExceptionalMeasure
import Proof.«7_The_E_cycle».«71_Presence».T13_03_WindowCounts
import Proof.«2_Emergence».T16_09_ThetaSlope
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_08_CenterSign
import Proof.«5_The_P_cycle».«51_Barrier_for_upper_bounds».T04_04_ClassicalCounts
import Proof.«9_Conclusion».A08_02_Signature
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_09_MiddleFingerBounds
import Proof.«2_Emergence».T16_10_CollectiveDichotomy
import Proof.«2_Emergence».T16_11_WidthRoot
import Proof.«2_Emergence».T16_08_ZeroGap
import Proof.«5_The_P_cycle».«51_Barrier_for_upper_bounds».A03_01_BoundedCertificate
import Proof.«1_Framework».T01_04_UnboundedZeros
import Proof.«8_AF».AF_09_HilbertRealization
import Proof.«7_The_E_cycle».«73_Convergence».T14_03_MultiplicityAndCenter
import Proof.«4_Entry_before_P».«42_Density_and_rigidity».T03_02_Density
import Proof.«7_The_E_cycle».«73_Convergence».T14_02_NegativeWitness
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_10_HeightMargin
import Proof.«2_Emergence».T16_02_HalfNotchBound
import Proof.«2_Emergence».T16_05_VariableNotch
import Proof.«5_The_P_cycle».«51_Barrier_for_upper_bounds».T04_06_MonotonicityDomain

/-!
# The registry: the 8 results and the Hand, their anchors and the resources they use

This file states what ties the article together, and what Lean does and does not cover.

* One constant is defined here: the verified height. The other resources stay parameters:
  they are declared at each result.
* `Lives` says where a law lives. The computational values live in ball certificates, not in Lean.
* The 8 results and the Hand, each with its Lean anchor and the indices of the variables and
  constants it uses (an internal numbering, not cited by the article); anchors checked by `#check`.
* The head theorem of the Hand, `hand_two_levels`, is in `T15_22_TwoLevelsTheorem`.

No `sorry`, no `axiom`. This file does not prove the Riemann hypothesis.
-/

open Complex Topimatic

noncomputable section

namespace Topimatic.Registry

/-! ## The constant: the verified height -/

/-- The verified height (Platt–Trudgian). -/
def verifiedHeight : ℕ := 3000175332800





/-! ## Where a law lives -/

/-- Where a law lives. -/
inductive Lives
  /-- A formula or an identity stated in Lean. -/
  | lean
  /-- Proved on paper; the value is certified in balls, outside Lean. -/
  | certificate
  /-- Measured or partial. -/
  | measured
  /-- Computed in floating point only. -/
  | pilot
  /-- Open: not proved. -/
  | open
  /-- Kept in the registry; not used by the proof. -/
  | retired
  deriving DecidableEq, Repr

/-! ## The 8 results and the Hand -/

/-- A result: its name, its Lean anchor, the variables and the constants it uses. -/
structure Result where
  name : String
  /-- Main Lean declarations; `none` if the statement is not in Lean. -/
  anchor : Option String
  usesVariables : List ℕ
  usesConstants : List ℕ

/-- The eight results and the Hand, with the resources they use. Theorem P uses the unit roundoff as a constant when it is chosen as the lattice error target. -/
def results : List Result :=
  [ ⟨"Theorem P", some "count_free", [38], [11]⟩,
    ⟨"Theorem C", some "witness_multiplicity_asymptotic", [], []⟩,
    ⟨"Theorem E", some "theorem_W_fine",
      [1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 32, 33, 34], [1, 2, 3, 4, 5, 8, 9, 10, 11, 12]⟩,
    ⟨"Proposition N", some "nPrime_S0W", [1, 2], [7]⟩,
    ⟨"Best squares", some "article_form_eigen", [], []⟩,
    ⟨"Almost all centres", some "almost_all_centres_text", [1, 2, 3], [6]⟩,
    ⟨"Window", some "window_of_certificate_at_H", [1, 2, 3, 4, 5, 10, 18, 19, 20, 21, 22, 23], [1, 2, 3, 4, 5, 8, 9, 10, 11, 12]⟩,
    ⟨"Rigidity and density", some "density_fixJ", [], []⟩,
    ⟨"The Hand", some "hand_two_levels",
      [1, 2, 3, 4, 5, 18, 20, 24, 25, 26, 27, 28, 29, 30, 31], [1, 2, 3, 4, 5, 7, 8, 10, 11, 12]⟩ ]


/-! The return introduces quantified algebraic objects, not additional resource
slots. These rows document operational use; they do not prove numerical bounds.
The final Topimatics module checks the anchors to avoid an import cycle. -/
def returnResults : List Result :=
  [ ⟨"5.3.a Readings", some "MirrorPrimes.count_by_primes", [], []⟩,
    ⟨"6.1.a Increment", some "CohomologyTransmission.increment_with_defect", [], []⟩,
    ⟨"6.2.b Positive mirror", some "CohomologyTransmission.maximal_increment_iff_positive_transmission", [], []⟩,
    ⟨"6.4.a Received collective", some "ReversibleTransmission.received_maximal_growth", [5, 33, 37], [8, 9, 10]⟩,
    ⟨"6.3.a Convex transport", some "ReversibleTransmission.blend_margin", [5], [10, 11]⟩,
    ⟨"4.1.a Emergence of return", some "ReversibleTransmission.resumption_success", [5], [9, 10]⟩,
    ⟨"8'.2 Topimatics", some "RHIntegration.integrated_closure", [5, 33, 37], [8, 9, 10]⟩ ]


end Topimatic.Registry


/-! The anchors of `results` exist: a missing or renamed declaration stops the build here.
The anchor strings of `results` and `returnResults` name the targets of the `abbrev`s T01–T16 of
`Proof/8_AF/AF_17_Topimatics.lean`. Two of them cannot be checked from this file (their modules are
not imported here): `NPrimeExact.nPrime_S0W` (T04) and `RHIntegration.integrated_closure` (T01)
are checked by the anchors of `AF_17_Topimatics.lean`. -/
#check @Topimatic.MirrorPrimes.count_by_primes
#check @Topimatic.WindowAlign.window_of_certificate_at_H
#check @Topimatic.AlmostAllAlign.almost_all_centres_text
#check @Topimatic.PresenceCount.count_free
#check @Topimatic.ConvergenceFull.witness_multiplicity_asymptotic
#check @Topimatic.Fine.theorem_W_fine
#check @Topimatic.propN
#check @Topimatic.BandSchur.article_form_eigen
#check @Topimatic.HandClauses.window_of_certificate
#check @Topimatic.HandClauses.clause_a
#check @Topimatic.ClauseC.almost_all_centres_final
#check @Topimatic.ClauseC.clause_c
#check @Topimatic.ClauseC.binetBound
#check @Topimatic.IndexFine.propN_fine
#check @Topimatic.RigidityFull.density_fixJ
#check @Topimatic.ratio_isGLB_neg_one
#check @Topimatic.EmergenceBound.theorem_W_signed
#check @Topimatic.EmergenceStrict.propagation_strict
#check @Topimatic.EmergenceWPrime.Phi_strictMono
#check @Topimatic.EmergenceWPrime.k_pos_above
#check @Topimatic.BandAlign.pd_iff_pivots
#check @Topimatic.PairBridge.reflect_is_mirror
#check @Topimatic.PairBridge.Gp_even
#check @Topimatic.PairBridge.Gm_odd
#check @Topimatic.PairBridge.heart_Gp
#check @Topimatic.PairBridge.heart_Gm
#check @Topimatic.PairBridge.exists_atChi
#check @Topimatic.PairBridge.atChi_unique
#check @Topimatic.PairBridge.pair_min_at_chi
#check @Topimatic.ExactWeight.weight_le_line

#check @Topimatic.ConvergenceAlign.thumb_pair_fibres
#check @Topimatic.ConvergenceAlign.k_tsum_complex
#check @Topimatic.ZeroHeights.zerosUnbounded
#check @Topimatic.ZeroHeights.Gam_posDef_free
#check @Topimatic.WindowAlign.W_signed_at_height
#check @Topimatic.WindowAlign.window_of_certificate_at_H
#check @Topimatic.WindowAlign.void_exists
#check @Topimatic.ThetaGap.theta_increment_core
#check @Topimatic.ThetaGap.thetaIncrement_rs
#check @Topimatic.ThetaGap.lambdaR_le_S_W_noTheta
#check @Topimatic.EmergenceAlign.primeB_le_Bbar
#check @Topimatic.EmergenceAlign.psi_le_thetaX
#check @Topimatic.AllOrNothing.all_or_nothing
#check @Topimatic.PairBridge.centre_unique
#check @Topimatic.PairBridge.side_slope_zero_iff
#check @Topimatic.IndexAlign.propN_fine_major
#check @Topimatic.IndexAlign.index_limit_root
#check @Topimatic.IndexAlign.root_tendsto_zero
#check @Topimatic.IndexAlign.root_exists
#check @Topimatic.IndexAlign.spurious_root
#check @Topimatic.PresenceAlign.smoothedDensity_by_primes_transl
#check @Topimatic.PresenceAlign.mirror_polarisation
#check @Topimatic.PresenceAlign.exclusive_zero_iff_RH
#check @Topimatic.PresenceAlign.form_eq_iff_pure
#check @Topimatic.PresenceAlign.independent_iff_onto_fix
#check @Topimatic.PresenceAlign.theoremS_translates
#check @Topimatic.ClassicalCounts.kronecker_theorem
#check @Topimatic.ClassicalCounts.trudgianCount_of_S
#check @Topimatic.ClassicalCounts.slabCount_of_windows
#check @Topimatic.CentreSign.sideIm_pos
#check @Topimatic.CentreSign.centre_sign
#check @Topimatic.CentreSign.centre_sign_fails
#check @Topimatic.ThetaSlope.rsTheta_slope
#check @Topimatic.ThetaSlope.slopeD_nonneg
#check @Topimatic.CountsFree.trudgianCount_rs

/-! Notch ½ belongs to Theorem E (W): it uses κ, a_ψ and log 4 (through Chebyshev's bound),
  all already in the row of Theorem E. -/
#check @Topimatic.HalfNotchBound.half_notch_index
#check @Topimatic.HalfNotchThreshold.half_notch_var_index
#check @Topimatic.HalfNotchThreshold.index_W_cran

/-! Lemma W′ by its law (Theorem E): the domain where the gain beats the loss. Its lower edge is
  S_min(c); κ = 6; `[0.03, 6] × [10³, ∞)` is a certified witness, not a constant. -/
#check @Topimatic.EmergenceWDomain.W_prime_of_dom
#check @Topimatic.EmergenceWDomain.dom_mono_c
#check @Topimatic.EmergenceWDomain.not_dom_zero
#check @Topimatic.EmergenceWDomain.dom_witness
#check @Topimatic.EmergenceWDomain.k_pos_above_dom
#check @Topimatic.AlmostAllAlign.almost_all_centres_text
#check @Topimatic.AlmostAllAlign.almost_all_centres_publishedQ
#check @Topimatic.AlmostAllAlign.bad_centres_density_zero_text
#check @Topimatic.AlmostAllAlign.inclusion_text
#check @Topimatic.AlmostAllAlign.k_pos_eventually
#check @Topimatic.MirrorTate.tate_H1_trivial
#check @Topimatic.MirrorTate.tate_H0_card
#check @Topimatic.MirrorTate.tate_H0_full_iff
#check @Topimatic.MirrorTate.rh_iff_tate_full
#check @Topimatic.MirrorTate.values_H0_card
#check @Topimatic.MirrorTate.pairs_sup_eq_neg_index
#check @Topimatic.MirrorTate.pairs_unbounded
#check @Topimatic.MirrorPrimes.fixed_eq_count_minus_index
#check @Topimatic.MirrorPrimes.count_by_primes
#check @Topimatic.MirrorPrimes.not_RH_of_negative_by_primes
#check @Topimatic.GenusOne.Q_nonneg_iff
#check @Topimatic.GenusOne.roots_on_circle
#check @Topimatic.GenusOne.positivity_iff_closed
#check @Topimatic.MirrorHeight.plattTrudgian_iff_tate_full
#check @Topimatic.CentreSide.side_invisible_Gp
#check @Topimatic.CentreSide.side_invisible_Gm
#check @Topimatic.CentreSide.centre_iff
#check @Topimatic.PairReflect.pair_part_reflect
#check @Topimatic.PairReflect.quad_part_reflect
#check @Topimatic.PairReflect.quad_part_eq_pairPart
#check @Topimatic.MainTate.mainOpen_iff_tate_full
#check @Topimatic.Moments.pair_mass
#check @Topimatic.Moments.pair_second
#check @Topimatic.Moments.double_second
#check @Topimatic.Moments.pair_ne_double
#check @Topimatic.NewPivots.rh_iff_new_pivots
#check @Topimatic.NewPivots.qf_Bw
