/- Principal attachment: T16; location: Proof.
Used by the 33 anchors: none (outside the closure of the 33 anchors).
Role: support of T16, attached to its link of the schema path; not a proved step of the path. -/
import Proof.«2_Emergence».T16_30_ZeroTension
import Proof.«2_Emergence».T16_45_NumericsWidthOne

/-! The link between the tension (`Proof/2_Emergence/T16_30_ZeroTension.lean`) and the two-translate form at
width 1 (`Proof/2_Emergence/T16_45_NumericsWidthOne.lean`).

  * `taut_width_one`: under `PlattTrudgian` at the published height and `TrudgianS`, the hand
    is taut at width 1.
  * `lambdaT_le_one`: under the same two hypotheses, a taut width exists, and
    `Λ_R ≤ Λ_T ≤ 1`.
  * `tension_zero_iff_RH_published`: under the same two hypotheses, `Λ_T = 0 ⇔ RH`.
    Neither side is proved.

This file does not prove the Riemann hypothesis. For ζ, it discharges the hypothesis "a taut
width exists" of `ZeroTension` by reducing it to the two published results. -/

noncomputable section

namespace Topimatic.TensionLink

open Topimatic.ZeroTension

variable {ι : Type*}

private lemma kform_one (Z : Spectrum ι)
    (hPT : PlattTrudgian Z Published.H) (hTS : TrudgianS Z ThetaGap.rsTheta EmergenceBound.trudE 28)
    (m h : ℝ) (hh : 0 < h) (x y : ℝ) :
    0 ≤ x ^ 2 * k Z.γ 1 (m + h) + y ^ 2 * k Z.γ 1 (m - h)
      + 2 * x * y * Real.exp (-(h ^ 2 / (1 : ℝ) ^ 2)) * k Z.γ 1 m := by
  have := LambdaTwoNumerics.two_translates_width_one Z hPT hTS m h x y hh
  unfold LambdaTwo.kform at this
  exact this

/-- **The hand is taut at width 1**, under the two published results. -/
theorem taut_width_one (Z : Spectrum ι)
    (hPT : PlattTrudgian Z Published.H) (hTS : TrudgianS Z ThetaGap.rsTheta EmergenceBound.trudE 28) :
    Taut Z 1 :=
  taut_of_kform Z fun m h hh x y => kform_one Z hPT hTS m h hh x y

/-- **`Λ_R ≤ Λ_T ≤ 1`**, under the two published results. -/
theorem lambdaT_le_one (Z : Spectrum ι)
    (hPT : PlattTrudgian Z Published.H) (hTS : TrudgianS Z ThetaGap.rsTheta EmergenceBound.trudE 28) :
    ({S : ℝ | 0 < S ∧ Taut Z S}).Nonempty ∧ LambdaR Z.γ ≤ LambdaT Z ∧ LambdaT Z ≤ 1 :=
  lambdaT_le_of_kform Z one_pos fun m h hh x y => kform_one Z hPT hTS m h hh x y

/-- **Zero tension, for ζ**, under the two published results: `Λ_T = 0 ⇔ RH`. Neither side is
proved. -/
theorem tension_zero_iff_RH_published (Z : Spectrum ι)
    (hPT : PlattTrudgian Z Published.H) (hTS : TrudgianS Z ThetaGap.rsTheta EmergenceBound.trudE 28) :
    LambdaT Z = 0 ↔ RiemannHypothesis :=
  lambdaT_eq_zero_iff_RH Z (lambdaT_le_one Z hPT hTS).1

end Topimatic.TensionLink

