/- Principal attachment: AF; location: Proof.
Used by the 33 anchors: none (outside the closure of the 33 anchors).
Role: support of AF, attached to its link of the schema path; not a proved step of the path. -/
import Proof.«2_Emergence».T16_35_LambdaTwo
import Proof.«8_AF».AF_15_PairMomentCertificate
import Proof.«8_AF».AF_01_UniversalClosure
import Proof.«1_Framework».T01_11_EightForms
import Proof.«8_AF».AF_17_Topimatics
import Proof.«6_The_C_cycle».«61_Alicias_classes».T08_03_Orbits
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_14_SignedFamilies
import Proof.«7_The_E_cycle».«71_Presence».T13_02_PairMoments
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_13_PivotCertificate
import Proof.«1_Framework».T01_14_EmptyPalm
import Proof.«1_Framework».T01_02_ZetaSpectrum
import Proof.«8_AF».AF_02_UniversalReplay

/-! "The replay always succeeds": what is proved of it, and why the rest is the hypothesis itself.

The replay (`SiteHandReturn.replay`) is the procedure through the primes. For ζ, it succeeds on
a request `(c, v)` if and only if its form is strictly positive
(`TopimaticsContracts.replay_success_iff`).

  * `replay_always_iff_RH`: it succeeds on EVERY nonzero finite request if and only if RH.
    This is `universal_replay_iff` chained with the closure. Neither direction is proved alone.

The domain already proved in `A12_14_SiteReturn` (`adaptive_emergence_success`) is the cone of
coefficients of equal sign, at width `S_adm`, for any number of terms. -/

noncomputable section

open Matrix Classical Complex

namespace Topimatic.ReplaySucceeds

open RigidityFull EmergenceReturn SiteHandReturn LowRangeAssembly LambdaTwo






/-- **The replay always succeeds if and only if RH.** -/
theorem replay_always_iff_RH (S : ℝ) (hS : 0 < S) :
    (∀ (F : Finset ℝ) (a : ℝ → ℝ), (∃ c ∈ F, a c ≠ 0) →
      ∃ r : ℕ, 0 < lower S (fun c : F => (c : ℝ)) (fun c => a c)
        (replay S (fun c : F => (c : ℝ)) (fun c => a c) r)) ↔ RiemannHypothesis := by
  rw [TopimaticsFinal.universal_replay_iff S hS, ← AliciaHeart.closure_iff_cofinal_Sadm,
    AliciaHeart.zeta_closure_iff_RH]

end Topimatic.ReplaySucceeds

