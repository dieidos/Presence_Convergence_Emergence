/- Principal attachment: T16; location: Proof.
Used by the 33 anchors: none (outside the closure of the 33 anchors).
Role: support of T16, attached to its link of the schema path; not a proved step of the path. -/
import Proof.«2_Emergence».T16_21_OrderTwo
import Proof.«2_Emergence».T16_29_PoleForm

/-! Order-2 assembly, high range. Under the explicit formula, for two centres `m ± h` beyond the
window (`m − h > κS`) and all real coefficients `x`, `y`:
  `x² k(m+h) + y² k(m−h) + 2xyE k(m) ≥ margin · (x² + y² + 2xyE)`,
  `margin = F − archimedean loss − pole loss − (S/2√π) log π − (S/√π)(B + (S²/2) B₂)`,
where `F` bounds the archimedean term from below at `m − h` and at `m`. None of the losses
depends on `h`: the bound holds as the centres merge. -/

open Topimatic

noncomputable section

namespace Topimatic.TwoTranslates

open OrderTwo SmoothApplied PoleForm

variable {ι : Type*}

/-- The margin of the two-translate form. -/
def margin (S κ b F : ℝ) : ℝ :=
  F - archLoss S κ (b - κ * S) - poleLoss S b - S / (2 * Real.sqrt Real.pi) * Real.log Real.pi
    - S / Real.sqrt Real.pi * (primeB S + S ^ 2 / 2 * primeB2 S)

/-- **Two-translate form, high range.** -/
theorem two_translates_margin (Z : Spectrum ι) (hEF : ExplicitFormula Z) {S m h κ : ℝ}
    (hS : 0 < S) (hh : 0 < h) (hκ : 0 < κ) (hx : 0 < m - h - κ * S) (x y F : ℝ)
    (hFb : F ≤ archTerm S (m - h)) (hFm : F ≤ archTerm S m) :
    margin S κ (m - h) F * (x ^ 2 + y ^ 2 + 2 * x * y * Real.exp (-(h ^ 2 / S ^ 2)))
      ≤ x ^ 2 * k Z.γ S (m + h) + y ^ 2 * k Z.γ S (m - h)
        + 2 * x * y * Real.exp (-(h ^ 2 / S ^ 2)) * k Z.γ S m := by
  have hκS : 0 < κ * S := by positivity
  have hlow := two_translates_lower Z hEF hS x y m h
  have harch := arch_two_translates hS hh hκ hx x y F hFb hFm
  have hpole := pole_two_translates hS hh (by linarith : 0 ≤ m - h) x y
  unfold smoothPart at hlow
  unfold margin
  linarith


end Topimatic.TwoTranslates

