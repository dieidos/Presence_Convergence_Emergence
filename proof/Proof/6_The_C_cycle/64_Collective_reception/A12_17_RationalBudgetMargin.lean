/- Principal attachment: A12; location: Proof.
Used by the 33 anchors: none (the rational budget with its explicit margin). -/
import Proof.«6_The_C_cycle».«64_Collective_reception».A12_13_RationalBudget

/-! # The rational budget, with its margin

With `δ_num = ℓ − coupling − 2 err > 0` (`budget_positive`), every binary form whose diagonal
coefficients are at least `ℓ − err` and whose cross coefficient is at most `coupling + err` in absolute
value satisfies `δ_num (x² + y²) ≤ a x² + 2 b x y + d y²`. Only the final rational inequality is checked
here; the link between `a, b, d` and the arithmetic matrix is certified outside Lean.
No `sorry`, no `axiom`. -/

namespace Topimatic.SignedGluingCases

/-- **The rational budget, with its margin `δ_num = ℓ − coupling − 2 err`.** -/
theorem finite_smoothedDensity_margin (a b d : ℝ)
    (ha : ell - err ≤ a) (hd : ell - err ≤ d) (hb : |b| ≤ coupling + err) (x y : ℝ) :
    (ell - coupling - 2 * err) * (x ^ 2 + y ^ 2) ≤ a * x ^ 2 + 2 * b * x * y + d * y ^ 2 := by
  have hx : (ell - err) * x ^ 2 ≤ a * x ^ 2 := mul_le_mul_of_nonneg_right ha (sq_nonneg x)
  have hy : (ell - err) * y ^ 2 ≤ d * y ^ 2 := mul_le_mul_of_nonneg_right hd (sq_nonneg y)
  have hxy : |2 * b * x * y| ≤ (coupling + err) * (x ^ 2 + y ^ 2) := by
    have h1 : |x * y| ≤ (x ^ 2 + y ^ 2) / 2 := by
      rw [abs_mul]
      nlinarith [sq_nonneg (|x| - |y|), sq_abs x, sq_abs y]
    rw [show 2 * b * x * y = 2 * b * (x * y) by ring, abs_mul, abs_mul, abs_two]
    have h2 : |b| * |x * y| ≤ (coupling + err) * ((x ^ 2 + y ^ 2) / 2) :=
      mul_le_mul hb h1 (abs_nonneg _) ((abs_nonneg b).trans hb)
    linarith
  have := neg_abs_le (2 * b * x * y)
  nlinarith


end Topimatic.SignedGluingCases
