/- Principal attachment: T15; location: Proof.
Used by the 33 anchors: none (outside the closure of the 33 anchors).
Role: support of T15, attached to its link of the schema path; not a proved step of the path. -/
import Proof.«7_The_E_cycle».«73_Convergence».T14_05_PrecisionClosure
import Proof.«5_The_P_cycle».«54_Almost_all_centres».T06_01_ExceptionalMeasure

/-! The mixed case of `Proof/7_The_E_cycle/72_Alicias_Hand/T15_16_Inflection.lean`, and convexity in the centre as a form of RH.

A. General identity (algebra only). For a finite family of parts `W i e^{a i c}` with complex
   weights and slopes, the convexity gap at step `h` is the sum over pairs of `sinh²` terms:
     `F(m+h) F(m−h) − F(m)² = Σ_{i,j} 2 W_i W_j sinh²((a_i − a_j) h / 2)`.
   Cross terms between a zero on the line and a pair off the line are included.

B. For ζ. With `D_S(m,h) = k_S(m+h) k_S(m−h) − (e^{−h²/S²} k_S(m))²`:
     `RH ⇔ D_S(m,h) ≥ 0` for every width, every centre, every step.
   (⇒) `PrecisionConvexity.two_width_gram` at two equal widths: the 2×2 minor of the
       arithmetic matrix, the two-term interface of the Hand.
   (⇐) The inequality forces `k_S` to keep one sign; `k_S(c) > 0` at large height
       (`AlmostAllAlign.k_pos_eventually`); hence `k_S ≥ 0` everywhere, and theorem R concludes.
This is an equivalence: it proves neither side. -/

noncomputable section

namespace Topimatic.CentreConvexity

open Topimatic.PrecisionConvexity

/-! ## A. The general identity -/

section General

variable {κ : Type*} [Fintype κ]

lemma cell (w₁ w₂ a₁ a₂ h : ℂ) :
    2 * (w₁ * w₂) * Complex.sinh ((a₁ - a₂) * h / 2) ^ 2
      = (w₁ * Complex.exp (a₁ * h)) * (w₂ * Complex.exp (-(a₂ * h))) / 2
        + (w₂ * Complex.exp (a₂ * h)) * (w₁ * Complex.exp (-(a₁ * h))) / 2 - w₁ * w₂ := by
  have hx : Complex.exp ((a₁ - a₂) * h / 2) ^ 2
      = Complex.exp (a₁ * h) * Complex.exp (-(a₂ * h)) := by
    rw [pow_two, ← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
  have hy : Complex.exp (-((a₁ - a₂) * h / 2)) ^ 2
      = Complex.exp (a₂ * h) * Complex.exp (-(a₁ * h)) := by
    rw [pow_two, ← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
  have hz : Complex.exp ((a₁ - a₂) * h / 2) * Complex.exp (-((a₁ - a₂) * h / 2)) = 1 := by
    rw [← Complex.exp_add]; simp
  rw [Complex.sinh]
  linear_combination (w₁ * w₂ / 2) * hx + (w₁ * w₂ / 2) * hy - (w₁ * w₂) * hz


end General

/-! ## B. Convexity in the centre, for ζ -/

variable {ι : Type*}

/-- Convexity in the centre: the 2×2 minor of the arithmetic matrix, at every width. -/
def CentreConvex (Z : Spectrum ι) : Prop :=
  ∀ S : ℝ, 0 < S → ∀ m h : ℝ,
    (Real.exp (-(h ^ 2) / S ^ 2) * k Z.γ S m) ^ 2 ≤ k Z.γ S (m + h) * k Z.γ S (m - h)

/-- Under purity, the smoothed density is convex in the centre. -/
theorem centreConvex_of_pure (Z : Spectrum ι) (hp : Pure Z.γ) : CentreConvex Z := by
  intro S hS m h
  have hS2 : (0 : ℝ) < S ^ 2 := by positivity
  have hg := two_width_gram Z hp hS.ne' hS.ne' hS.ne' (by ring) (m + h) (m - h)
  have e1 : -((m + h - (m - h)) ^ 2) / (2 * (S ^ 2 + S ^ 2)) = -(h ^ 2) / S ^ 2 := by
    rw [div_eq_div_iff (by positivity) hS2.ne']; ring
  have e2 : ((m + h) * S ^ 2 + (m - h) * S ^ 2) / (S ^ 2 + S ^ 2) = m := by
    rw [div_eq_iff (by positivity)]; ring
  rw [e1, e2] at hg
  exact hg

/-- Convexity in the centre implies nonnegativity of every translate. -/
theorem k_nonneg_of_centreConvex (Z : Spectrum ι) (hc : CentreConvex Z) {S : ℝ} (hS : 0 < S)
    (c : ℝ) : 0 ≤ k Z.γ S c := by
  obtain ⟨c₀, h₀⟩ := (AlmostAllAlign.k_pos_eventually Z (HandChain.explicitFormula_all Z)
    (κ := 1) le_rfl hS).exists
  have key := hc S hS ((c + c₀) / 2) ((c - c₀) / 2)
  rw [show (c + c₀) / 2 + (c - c₀) / 2 = c by ring,
    show (c + c₀) / 2 - (c - c₀) / 2 = c₀ by ring] at key
  have h0 : 0 ≤ k Z.γ S c * k Z.γ S c₀ := (sq_nonneg _).trans key
  exact nonneg_of_mul_nonneg_left h0 h₀

/-- **RH is equivalent to convexity in the centre.** -/
theorem rh_iff_centreConvex (Z : Spectrum ι) : RiemannHypothesis ↔ CentreConvex Z := by
  constructor
  · intro hRH
    exact centreConvex_of_pure Z (pure_of_RH Z hRH)
  · intro h
    exact RH_of_pure Z (pure_of_k_nonneg Z fun S hS c => k_nonneg_of_centreConvex Z h hS c)

end Topimatic.CentreConvexity

