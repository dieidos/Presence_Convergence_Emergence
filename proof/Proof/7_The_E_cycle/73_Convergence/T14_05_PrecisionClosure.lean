/- Principal attachment: T14; location: Proof.
Used by the 33 anchors: none (outside the closure of the 33 anchors).
Role: support of T14, attached to its link of the schema path; not a proved step of the path. -/
import Proof.«7_The_E_cycle».«73_Convergence».T14_04_PrecisionConvexity
import Proof.«8_AF».AF_11_AdmissibleWidth

/-! Convexity in the precision as an equivalent form of the Riemann hypothesis.
  RH  ⇔  for all widths S₁, S₂ > 0 and every centre c,
          k_{S′}(c)² ≤ k_{S₁}(c) · k_{S₂}(c),   1/S′² = ½ (1/S₁² + 1/S₂²).
(⇒) `PrecisionConvexity.precision_midconvex`, under purity.
(⇐) The inequality forces `k_S(c)` to keep the sign of `k_{S_adm}(c)`, which is strictly positive
    (`AdmissibleWidth.k_pos_of_Sadm_le`); hence `k_S(c) ≥ 0` everywhere, and theorem R concludes.
This is an equivalence: it proves neither side. -/

noncomputable section

namespace Topimatic.PrecisionClosure

open Topimatic.PrecisionConvexity Topimatic.AdmissibleWidth

variable {ι : Type*}

/-- The two-width form at the same centre: positivity for every pair of widths. -/
def PrecisionConvex (Z : Spectrum ι) : Prop :=
  ∀ S₁ S₂ S' : ℝ, 0 < S₁ → 0 < S₂ → 0 < S' →
    S' ^ 2 * (S₁ ^ 2 + S₂ ^ 2) = 2 * S₁ ^ 2 * S₂ ^ 2 →
    ∀ c : ℝ, k Z.γ S' c ^ 2 ≤ k Z.γ S₁ c * k Z.γ S₂ c

/-- Convexity in the precision implies nonnegativity of every translate. -/
theorem k_nonneg_of_precisionConvex (Z : Spectrum ι) (h : PrecisionConvex Z) {S : ℝ} (hS : 0 < S)
    (c : ℝ) : 0 ≤ k Z.γ S c := by
  have hA := Sadm_pos
  have hpos := k_pos_of_Sadm_le Z (HandChain.explicitFormula_all Z) le_rfl c
  have hsum : 0 < S ^ 2 + Sadm ^ 2 := by positivity
  have hq : 0 < 2 * S ^ 2 * Sadm ^ 2 / (S ^ 2 + Sadm ^ 2) := by positivity
  have hS' : Real.sqrt (2 * S ^ 2 * Sadm ^ 2 / (S ^ 2 + Sadm ^ 2)) ^ 2 * (S ^ 2 + Sadm ^ 2)
      = 2 * S ^ 2 * Sadm ^ 2 := by
    rw [Real.sq_sqrt hq.le]
    field_simp
  have key := h S Sadm _ hS hA (Real.sqrt_pos.mpr hq) hS' c
  have h0 : 0 ≤ k Z.γ S c * k Z.γ Sadm c := (sq_nonneg _).trans key
  exact nonneg_of_mul_nonneg_left h0 hpos

/-- **RH is equivalent to convexity in the precision.** -/
theorem rh_iff_precisionConvex (Z : Spectrum ι) : RiemannHypothesis ↔ PrecisionConvex Z := by
  constructor
  · intro hRH S₁ S₂ S' h₁ h₂ h' hS' c
    exact precision_midconvex Z (pure_of_RH Z hRH) h₁.ne' h₂.ne' h'.ne' hS' c
  · intro h
    exact RH_of_pure Z (pure_of_k_nonneg Z fun S hS c => k_nonneg_of_precisionConvex Z h hS c)

end Topimatic.PrecisionClosure

