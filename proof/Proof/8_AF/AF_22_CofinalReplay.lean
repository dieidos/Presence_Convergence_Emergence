/- Principal attachment: AF; location: Proof.
Used by the 33 anchors: none; support of AF, imported by its link AF_23_FinalLink (not a proved step of the path).
A real prime pairing would bless the fixed trajectory cofinally (a research question, not
asserted). Full names in `Topimatic.TopimaticsFinal` unchanged. -/
import Proof.«8_AF».AF_02_UniversalReplay
import Proof.«6_The_C_cycle».«61_Alicias_classes».T08_07_HeartReturns
import Proof.«8_AF».AF_17_Topimatics
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_13_PivotCertificate
import Proof.«6_The_C_cycle».«64_Collective_reception».A12_13_RationalBudget
import Proof.«7_The_E_cycle».«71_Presence».T13_01_PlaceValuation

open Classical Topimatic
noncomputable section
namespace Topimatic.TopimaticsFinal

/-! T16: Topimatics, dynamics of topoi. The diagram resumes a test at T1
after reading its smoothed density at T16. The arithmetic construction of a compatible
positive pairing on the classes of all centres is a research question. -/
open scoped InnerProductSpace

/-- A single real realization of the prime kernel on pairs, at one width,
would bless the fixed trajectory cofinally. The pair identity is the input
to construct arithmetically. No sign assumption is made on the prime form. -/
theorem cofinal_Sadm_of_prime_pairing {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (v : ℝ → V) (S : ℝ) (hS : 0 < S)
    (hpair : ∀ c d : ℝ, ⟪v c, v d⟫_ℝ =
      Real.exp (-((c-d)^2)/(4*S^2)) * EmergenceReturn.primeSmoothedDensity S ((c+d)/2)) :
    ∀ N : ℕ, ∃ n ≥ N, ∀ c : ℝ, 0 ≤ k ZetaSpectrum.spectrum.γ (AdmissibleWidth.dyadicWidth n) c := by
  apply AliciaHeart.closure_iff_cofinal_Sadm.mp
  apply AliciaHeart.zeta_closure_iff_RH.mpr
  apply (PrimeConjecture.rh_iff_primeSmoothedDensity_nonneg_zeta S hS).mpr
  intro F a
  let x : V := ∑ c ∈ F, a c • v c
  have he : ⟪x, x⟫_ℝ = MirrorPrimes.primeSmoothedDensity S F a := by
    unfold x MirrorPrimes.primeSmoothedDensity
    simp_rw [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, hpair]
    exact Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun d _ => by
      unfold EmergenceReturn.primeSmoothedDensity
      ring))
  rw [← he]
  exact real_inner_self_nonneg

end Topimatic.TopimaticsFinal
