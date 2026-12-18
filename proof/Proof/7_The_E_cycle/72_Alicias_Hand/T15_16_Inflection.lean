/- Principal attachment: T15; location: Proof.
Used by the 33 anchors: none (outside the closure of the 33 anchors).
Role: support of T15, attached to its link of the schema path; not a proved step of the path. -/
import Mathlib

/-! "Concavity is the hollow of the palm; convexity is the open hand; between the two is a centre
that points with the index." (The author.)
Read on `F_S(c) = e^{c²/S²} k_S(c)`, the function computed by the primes. A zero of the line
contributes `Fz S γ c = e^{−γ²/S²} e^{2γc/S²}`. The convexity gap at step `h` is
`F(m+h) F(m−h) − F(m)²`.
  * a single zero: zero gap. The logarithm is affine, of slope `2γ/S²`: the centre points;
  * two zeros of the line: gap `4 w₁ w₂ e^{2(γ₁+γ₂)m/S²} sinh²((γ₁−γ₂)h/S²) ≥ 0`: the open hand;
  * a pair `x ± iδ`: gap `−4 e^{2(δ²−x²)/S²} e^{4xm/S²} sin²(2δh/S²) ≤ 0`: the hollow of the palm.
This is a single formula in `Δ = (γ₁ − γ₂)²`, with the sign of `Δ`. -/

noncomputable section

namespace Topimatic.Inflection

/-- The part of a zero of the line in `F_S(c) = e^{c²/S²} k_S(c)`. -/
def Fz (S γ c : ℝ) : ℝ := Real.exp (-(γ ^ 2) / S ^ 2) * Real.exp (2 * γ * c / S ^ 2)


lemma Fz_shift {S : ℝ} (_hS : S ≠ 0) (γ m h : ℝ) :
    Fz S γ (m + h) = Fz S γ m * Real.exp (2 * γ * h / S ^ 2) := by
  have e : Real.exp (2 * γ * (m + h) / S ^ 2)
      = Real.exp (2 * γ * m / S ^ 2) * Real.exp (2 * γ * h / S ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  unfold Fz
  rw [e]; ring


/-- The part of a pair `x ± iδ` in `F_S(c)`. -/
def Fp (S x δ c : ℝ) : ℝ :=
  2 * Real.exp ((δ ^ 2 - x ^ 2) / S ^ 2) * Real.exp (2 * x * c / S ^ 2)
    * Real.cos (2 * δ * (c - x) / S ^ 2)


end Topimatic.Inflection

