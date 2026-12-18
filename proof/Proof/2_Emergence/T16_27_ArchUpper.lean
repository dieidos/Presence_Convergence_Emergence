/- Principal attachment: T16; location: Proof.
Used by the 33 anchors: none (outside the closure of the 33 anchors).
Role: support of T16, attached to its link of the schema path; not a proved step of the path. -/
import Proof.«6_The_C_cycle».«64_Collective_reception».A12_11_ZetaExplicitFormula
import Proof.«5_The_P_cycle».«54_Almost_all_centres».T06_03_LipschitzK

/-! An upper bound on the archimedean term, at every centre and every width.

  * `abs_archTerm_le`: `|arch_S(c)| ≤ (1/2π) · (((2 + K₀) + K₀|c|) · √(π S²) + K₀ S · √(2π S²))`,
    where `K₀` is the growth constant of `ψ` (`EF7.norm_digamma_le`).

Proof. On the line `Re z = ¼`, `|ψ(¼ + ir/2)| ≤ (2 + K₀) + K₀|r|` (`EF8.norm_digamma_quarter`).
With `|r| ≤ |c| + |r − c|` and `|u| e^{−u²/S²} ≤ S e^{−u²/2S²}`, the integrand is dominated by two
Gaussians with known integrals.

Use: this is the upper bound at the midpoint of the straddling regime of `Λ₂`
(`Straddle.straddle_explicit`); it removes the hypothesis on the archimedean place. -/

noncomputable section

open MeasureTheory Complex

namespace Topimatic.ArchUpper

open Topimatic.EF7 Topimatic.EF8

/-- The integral of a translated Gaussian. -/
lemma gauss_integral {b : ℝ} (c : ℝ) :
    ∫ r : ℝ, Real.exp (-b * (r - c) ^ 2) = Real.sqrt (Real.pi / b) := by
  rw [integral_sub_right_eq_self (fun x : ℝ => Real.exp (-b * x ^ 2)) c]
  exact integral_gaussian b

lemma gauss_integrable {b : ℝ} (hb : 0 < b) (c : ℝ) :
    Integrable (fun r : ℝ => Real.exp (-b * (r - c) ^ 2)) :=
  (integrable_exp_neg_mul_sq hb).comp_sub_right c

/-- The pointwise upper bound on the integrand. -/
lemma integrand_le {S : ℝ} (hS : 0 < S) (c r : ℝ) :
    ‖Real.exp (-((r - c) / S) ^ 2) * (digammaC (1 / 4 + I * ((r : ℂ) / 2))).re‖
      ≤ ((2 + K0) + K0 * |c|) * Real.exp (-(1 / S ^ 2) * (r - c) ^ 2)
        + K0 * S * Real.exp (-(1 / (2 * S ^ 2)) * (r - c) ^ 2) := by
  have hK := K0_nonneg
  set u : ℝ := r - c with hu
  have e1 : -((r - c) / S) ^ 2 = -(1 / S ^ 2) * u ^ 2 := by rw [hu]; field_simp
  have harg : (1 / 4 + I * ((r : ℂ) / 2)) = (1 / 4 + I * (((r / 2 : ℝ)) : ℂ)) := by push_cast; ring
  have hψ : |(digammaC (1 / 4 + I * ((r : ℂ) / 2))).re| ≤ (2 + K0) + K0 * |r| := by
    rw [harg]
    exact (Complex.abs_re_le_norm _).trans (norm_digamma_quarter r)
  have hr : |r| ≤ |c| + |u| := by
    have : r = c + u := by rw [hu]; ring
    rw [this]; exact abs_add_le c u
  have hE0 : 0 < Real.exp (-(1 / S ^ 2) * u ^ 2) := Real.exp_pos _
  -- |u| e^{−u²/S²} ≤ S e^{−u²/2S²}
  have hmom : |u| * Real.exp (-(1 / S ^ 2) * u ^ 2) ≤ S * Real.exp (-(1 / (2 * S ^ 2)) * u ^ 2) := by
    have h1 := LipschitzK.abs_le_exp_half_sq (u / S)
    have e2 : (u / S) ^ 2 / 2 = u ^ 2 / (2 * S ^ 2) := by field_simp
    rw [e2, abs_div, abs_of_pos hS, div_le_iff₀ hS] at h1
    have e3 : Real.exp (u ^ 2 / (2 * S ^ 2)) * Real.exp (-(1 / S ^ 2) * u ^ 2)
        = Real.exp (-(1 / (2 * S ^ 2)) * u ^ 2) := by
      rw [← Real.exp_add]; congr 1; field_simp; ring
    calc |u| * Real.exp (-(1 / S ^ 2) * u ^ 2)
        ≤ (Real.exp (u ^ 2 / (2 * S ^ 2)) * S) * Real.exp (-(1 / S ^ 2) * u ^ 2) :=
          mul_le_mul_of_nonneg_right h1 hE0.le
      _ = S * (Real.exp (u ^ 2 / (2 * S ^ 2)) * Real.exp (-(1 / S ^ 2) * u ^ 2)) := by ring
      _ = S * Real.exp (-(1 / (2 * S ^ 2)) * u ^ 2) := by rw [e3]
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), e1]
  calc Real.exp (-(1 / S ^ 2) * u ^ 2) * |(digammaC (1 / 4 + I * ((r : ℂ) / 2))).re|
      ≤ Real.exp (-(1 / S ^ 2) * u ^ 2) * ((2 + K0) + K0 * (|c| + |u|)) := by
        apply mul_le_mul_of_nonneg_left _ hE0.le
        exact hψ.trans (by nlinarith [mul_le_mul_of_nonneg_left hr hK])
    _ = ((2 + K0) + K0 * |c|) * Real.exp (-(1 / S ^ 2) * u ^ 2)
          + K0 * (|u| * Real.exp (-(1 / S ^ 2) * u ^ 2)) := by ring
    _ ≤ ((2 + K0) + K0 * |c|) * Real.exp (-(1 / S ^ 2) * u ^ 2)
          + K0 * (S * Real.exp (-(1 / (2 * S ^ 2)) * u ^ 2)) := by
        have := mul_le_mul_of_nonneg_left hmom hK
        linarith
    _ = _ := by ring

/-- **The archimedean term is bounded at every centre.** -/
theorem abs_archTerm_le {S : ℝ} (hS : 0 < S) (c : ℝ) :
    |archTerm S c| ≤ 1 / (2 * Real.pi)
      * (((2 + K0) + K0 * |c|) * Real.sqrt (Real.pi / (1 / S ^ 2))
        + K0 * S * Real.sqrt (Real.pi / (1 / (2 * S ^ 2)))) := by
  have hb1 : (0 : ℝ) < 1 / S ^ 2 := by positivity
  have hb2 : (0 : ℝ) < 1 / (2 * S ^ 2) := by positivity
  have hg : Integrable (fun r : ℝ =>
      ((2 + K0) + K0 * |c|) * Real.exp (-(1 / S ^ 2) * (r - c) ^ 2)
        + K0 * S * Real.exp (-(1 / (2 * S ^ 2)) * (r - c) ^ 2)) :=
    ((gauss_integrable hb1 c).const_mul _).add ((gauss_integrable hb2 c).const_mul _)
  have hle := norm_integral_le_of_norm_le hg
    (Filter.Eventually.of_forall fun r => integrand_le hS c r)
  rw [integral_add ((gauss_integrable hb1 c).const_mul _) ((gauss_integrable hb2 c).const_mul _),
    integral_const_mul, integral_const_mul, gauss_integral, gauss_integral] at hle
  have hpi : 0 < 1 / (2 * Real.pi) := by positivity
  unfold archTerm
  rw [abs_mul, abs_of_pos hpi]
  exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hle) hpi.le

end Topimatic.ArchUpper

