/- Principal attachment: T15; location: Proof.
Used by the 33 anchors: none (outside the closure of the 33 anchors).
Role: support of T15, attached to its link of the schema path; not a proved step of the path. -/
import Proof.«2_Emergence».T16_31_TwoTranslates
import Proof.«2_Emergence».T16_20_LowRange

/-! The low range with distant centres, with no hypothesis on the zeros.

`two_zero_far`. Two real zeros `γ₁, γ₂` read by two translates with centres `m ± h`, for every
`h`: with `α₁ = g(γ₁ − (m−h))`, `α₂ = g(γ₂ − (m+h))`,
  `(α₁ α₂ (1 − e^{−2h(γ₂−γ₁)/S²}))² · N ≤ 8 (G(γ₁)² + G(γ₂)²)`.
The factor does not decrease as `h` grows: each zero is read by the centre it is close to.
Complements `LowRange.two_zero_margin_near`, which required `h ≤ S`. -/

open Topimatic

noncomputable section

namespace Topimatic.HandOpen

open TwoTranslates

variable {ι : Type*}


/-- **Two real zeros, arbitrary centres.** -/
theorem two_zero_far {S : ℝ} (hS : 0 < S) (m h γ₁ γ₂ x y : ℝ) :
    (Real.exp (-((γ₁ - (m - h)) ^ 2) / (2 * S ^ 2)) * Real.exp (-((γ₂ - (m + h)) ^ 2) / (2 * S ^ 2))
        * (1 - Real.exp (-(2 * h * (γ₂ - γ₁) / S ^ 2)))) ^ 2
        * (x ^ 2 + y ^ 2 + 2 * x * y * Real.exp (-(h ^ 2 / S ^ 2)))
      ≤ 8 * ((x * Real.exp (-((γ₁ - (m + h)) ^ 2) / (2 * S ^ 2))
              + y * Real.exp (-((γ₁ - (m - h)) ^ 2) / (2 * S ^ 2))) ^ 2
            + (x * Real.exp (-((γ₂ - (m + h)) ^ 2) / (2 * S ^ 2))
              + y * Real.exp (-((γ₂ - (m - h)) ^ 2) / (2 * S ^ 2))) ^ 2) := by
  have hS2 : (0 : ℝ) < 2 * S ^ 2 := by positivity
  have le1 : ∀ w : ℝ, Real.exp (-(w ^ 2) / (2 * S ^ 2)) ≤ 1 := fun w =>
    Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg w)) hS2.le)
  have sq1 : ∀ w : ℝ, Real.exp (-(w ^ 2) / (2 * S ^ 2)) ^ 2 ≤ 1 := fun w =>
    pow_le_one₀ (Real.exp_pos _).le (le1 w)
  have hprod : Real.exp (-((γ₁ - (m + h)) ^ 2) / (2 * S ^ 2))
        * Real.exp (-((γ₂ - (m - h)) ^ 2) / (2 * S ^ 2))
      = Real.exp (-((γ₁ - (m - h)) ^ 2) / (2 * S ^ 2))
        * Real.exp (-((γ₂ - (m + h)) ^ 2) / (2 * S ^ 2))
        * Real.exp (-(2 * h * (γ₂ - γ₁) / S ^ 2)) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    field_simp
    ring
  set a₁ : ℝ := Real.exp (-((γ₁ - (m - h)) ^ 2) / (2 * S ^ 2)) with ha₁
  set a₂ : ℝ := Real.exp (-((γ₂ - (m + h)) ^ 2) / (2 * S ^ 2)) with ha₂
  set b₁ : ℝ := Real.exp (-((γ₁ - (m + h)) ^ 2) / (2 * S ^ 2)) with hb₁
  set b₂ : ℝ := Real.exp (-((γ₂ - (m - h)) ^ 2) / (2 * S ^ 2)) with hb₂
  set e : ℝ := Real.exp (-(2 * h * (γ₂ - γ₁) / S ^ 2)) with he
  set E : ℝ := Real.exp (-(h ^ 2 / S ^ 2)) with hE
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hE1 : E ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    have : 0 ≤ h ^ 2 / S ^ 2 := by positivity
    linarith
  have hg := LowRange.gram_weighted b₁ a₁ a₂ b₂ x y 1 zero_le_one
  have e1 : (a₁ * a₂ * (1 - e)) ^ 2 = (b₁ * b₂ - a₂ * a₁) ^ 2 := by
    rw [hprod]; ring
  have hN : x ^ 2 + y ^ 2 + 2 * x * y * E ≤ 2 * (x ^ 2 + y ^ 2) := by
    nlinarith [mul_nonneg (sq_nonneg (x - y)) hE0,
      mul_nonneg (add_nonneg (sq_nonneg x) (sq_nonneg y)) (sub_nonneg.mpr hE1)]
  have hF : 1 * (b₁ ^ 2 + a₂ ^ 2) + (a₁ ^ 2 + b₂ ^ 2) ≤ 4 := by
    have := sq1 (γ₁ - (m - h)); have := sq1 (γ₂ - (m + h))
    have := sq1 (γ₁ - (m + h)); have := sq1 (γ₂ - (m - h))
    linarith
  have hR : 0 ≤ (b₁ * x + a₁ * y) ^ 2 + (a₂ * x + b₂ * y) ^ 2 := by positivity
  have h1 := mul_le_mul_of_nonneg_left hN (sq_nonneg (b₁ * b₂ - a₂ * a₁))
  have h2 := mul_le_mul_of_nonneg_right hF hR
  rw [e1]
  nlinarith [h1, h2, hg]

end Topimatic.HandOpen

