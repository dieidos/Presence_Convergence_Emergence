/- Principal attachment: A12; location: Proof.
Used by the 33 anchors: A12, A13, AF, T1. -/
import Proof.«1_Framework».T01_01_Foundation

/-!
# Towards `ExplicitFormula`, step E0: the prime side on a vertical line

For `σ > 1`, the Gaussian times `-ζ'/ζ` integrates over `Re s = σ` to the prime sum. Nothing here
concerns the zeros. No `sorry`, no `axiom`.
-/

open Topimatic MeasureTheory Filter Topology Complex
open scoped ArithmeticFunction.vonMangoldt LSeries.notation

namespace Topimatic.EF

/-- The Gaussian `h(s)` on the line `Re s = σ`, as a function of the ordinate `t`. -/
noncomputable def hLine (S c σ t : ℝ) : ℂ :=
  cexp (-((((t : ℂ) + I * ((1 / 2 - σ : ℝ) : ℂ) - (c : ℂ)) / (S : ℂ)) ^ 2))

/-- **The Gaussian integral on a line:** the value does not depend on `σ`. -/
theorem gauss_line {S : ℝ} (hS : 0 < S) (c σ Lg : ℝ) :
    ∫ t : ℝ, hLine S c σ t * cexp (-(((σ : ℂ) + I * (t : ℂ)) * (Lg : ℂ)))
      = ((S * Real.sqrt Real.pi : ℝ) : ℂ)
        * cexp (-((Lg / 2 + S ^ 2 * Lg ^ 2 / 4 : ℝ) : ℂ) - I * (c : ℂ) * (Lg : ℂ)) := by
  have hS' : (S : ℂ) ≠ 0 := by exact_mod_cast hS.ne'
  set y : ℂ := ((1 / 2 - σ : ℝ) : ℂ) with hy
  set w : ℂ := I * y - (c : ℂ) with hw
  set b : ℂ := -(1 / (S : ℂ) ^ 2) with hb
  set e : ℂ := -(2 * w / (S : ℂ) ^ 2) - I * (Lg : ℂ) with he
  set d : ℂ := -(w ^ 2 / (S : ℂ) ^ 2) - (σ : ℂ) * (Lg : ℂ) with hd
  have hbre : b.re < 0 := by
    have : b = ((-(1 / S ^ 2) : ℝ) : ℂ) := by rw [hb]; push_cast; ring
    rw [this, Complex.ofReal_re]
    have : 0 < 1 / S ^ 2 := by positivity
    linarith
  have key : ∀ t : ℝ, hLine S c σ t * cexp (-(((σ : ℂ) + I * (t : ℂ)) * (Lg : ℂ)))
      = cexp (b * (t : ℂ) ^ 2 + e * (t : ℂ) + d) := by
    intro t
    unfold hLine
    rw [← Complex.exp_add]
    congr 1
    rw [hb, he, hd, hw, hy]
    field_simp
    ring
  simp_rw [key]
  rw [integral_cexp_quadratic hbre]
  have hsq : (Real.pi : ℂ) / -b = ((Real.pi * S ^ 2 : ℝ) : ℂ) := by
    rw [hb]; push_cast; field_simp
  have hroot : ((Real.pi : ℂ) / -b) ^ (1 / 2 : ℂ) = ((S * Real.sqrt Real.pi : ℝ) : ℂ) := by
    rw [hsq, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow,
      Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq hS.le, mul_comm]
  rw [hroot]
  congr 2
  have hquot : e ^ 2 / (4 * b) = -((S : ℂ) ^ 2 / 4 * e ^ 2) := by
    rw [hb]; field_simp
  have hexpand : (S : ℂ) ^ 2 / 4 * e ^ 2
      = w ^ 2 / (S : ℂ) ^ 2 + I * (Lg : ℂ) * w + (S : ℂ) ^ 2 / 4 * (I * I * (Lg : ℂ) ^ 2) := by
    rw [he]; field_simp; ring
  rw [hquot, sub_neg_eq_add, hexpand, hd, hw, hy]
  push_cast
  linear_combination ((1 / 2 - (σ : ℂ)) * (Lg : ℂ) + (S : ℂ) ^ 2 * (Lg : ℂ) ^ 2 / 4) * Complex.I_sq

lemma norm_hLine (S c σ t : ℝ) (hS : S ≠ 0) :
    ‖hLine S c σ t‖ = Real.exp (((1 / 2 - σ) ^ 2 - (t - c) ^ 2) / S ^ 2) := by
  unfold hLine
  rw [Complex.norm_exp]
  congr 1
  have hS' : (S : ℂ) ≠ 0 := by exact_mod_cast hS
  have e : -((((t : ℂ) + I * ((1 / 2 - σ : ℝ) : ℂ) - (c : ℂ)) / (S : ℂ)) ^ 2)
      = -(((t : ℂ) + I * ((1 / 2 - σ : ℝ) : ℂ) - (c : ℂ)) ^ 2) / ((S ^ 2 : ℝ) : ℂ) := by
    push_cast; field_simp
  rw [e, Complex.div_ofReal_re]
  congr 1
  simp [sq, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im]
  try ring

lemma continuous_hLine (S c σ : ℝ) : Continuous (hLine S c σ) := by
  unfold hLine
  fun_prop

lemma integrable_norm_hLine {S : ℝ} (hS : 0 < S) (c σ : ℝ) :
    Integrable (fun t : ℝ => ‖hLine S c σ t‖) := by
  have hb : 0 < (S ^ 2)⁻¹ := by positivity
  have h := ((integrable_exp_neg_mul_sq hb).comp_sub_right c).const_mul
    (Real.exp ((1 / 2 - σ) ^ 2 / S ^ 2))
  refine h.congr (Eventually.of_forall fun t => ?_)
  simp only
  rw [norm_hLine S c σ t hS.ne', ← Real.exp_add]
  congr 1
  field_simp
  ring

/-- The term of the L-series on the line, as an exponential. -/
lemma term_eq {n : ℕ} (hn : n ≠ 0) (σ t : ℝ) :
    LSeries.term (fun m => (Λ m : ℂ)) ((σ : ℂ) + I * (t : ℂ)) n
      = (Λ n : ℂ) * cexp (-(((σ : ℂ) + I * (t : ℂ)) * ((Real.log n : ℝ) : ℂ))) := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [LSeries.term_of_ne_zero hn, Complex.cpow_def_of_ne_zero hn0, Complex.natCast_log,
    div_eq_mul_inv, ← Complex.exp_neg]
  congr 2
  ring

/-- **E0: the prime side on a vertical line.** For `σ > 1`. -/
theorem prime_line {S : ℝ} (hS : 0 < S) (c : ℝ) {σ : ℝ} (hσ : 1 < σ) :
    ∫ t : ℝ, hLine S c σ t
        * (-(deriv riemannZeta ((σ : ℂ) + I * (t : ℂ)) / riemannZeta ((σ : ℂ) + I * (t : ℂ))))
      = ∑' n : ℕ, ∫ t : ℝ, hLine S c σ t
          * LSeries.term (fun m => (Λ m : ℂ)) ((σ : ℂ) + I * (t : ℂ)) n := by
  have hre : ∀ t : ℝ, 1 < ((σ : ℂ) + I * (t : ℂ)).re := fun t => by simpa using hσ
  have hL : ∀ t : ℝ, -(deriv riemannZeta ((σ : ℂ) + I * (t : ℂ))
        / riemannZeta ((σ : ℂ) + I * (t : ℂ)))
      = ∑' n : ℕ, LSeries.term (fun m => (Λ m : ℂ)) ((σ : ℂ) + I * (t : ℂ)) n := fun t =>
    by rw [← neg_div]; exact (ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div (hre t)).symm
  simp_rw [hL, ← tsum_mul_left]
  have hnorm : ∀ (n : ℕ) (t : ℝ),
      ‖LSeries.term (fun m => (Λ m : ℂ)) ((σ : ℂ) + I * (t : ℂ)) n‖
        = ‖LSeries.term (fun m => (Λ m : ℂ)) (σ : ℂ) n‖ := by
    intro n t
    simp [LSeries.norm_term_eq]
  have hcont : ∀ n : ℕ, Continuous (fun t : ℝ =>
      hLine S c σ t * LSeries.term (fun m => (Λ m : ℂ)) ((σ : ℂ) + I * (t : ℂ)) n) := by
    intro n
    by_cases hn : n = 0
    · subst hn; simpa [LSeries.term_zero] using continuous_const
    · simp_rw [term_eq hn]
      exact (continuous_hLine S c σ).mul (by fun_prop)
  have hint : ∀ n : ℕ, Integrable (fun t : ℝ =>
      hLine S c σ t * LSeries.term (fun m => (Λ m : ℂ)) ((σ : ℂ) + I * (t : ℂ)) n) := by
    intro n
    refine Integrable.mono' ((integrable_norm_hLine hS c σ).mul_const
      ‖LSeries.term (fun m => (Λ m : ℂ)) (σ : ℂ) n‖) (hcont n).aestronglyMeasurable
      (Eventually.of_forall fun t => ?_)
    rw [norm_mul, hnorm]
  have hsum : Summable (fun n : ℕ => ∫ t : ℝ,
      ‖hLine S c σ t * LSeries.term (fun m => (Λ m : ℂ)) ((σ : ℂ) + I * (t : ℂ)) n‖) := by
    have hs : Summable (fun n : ℕ => ‖LSeries.term (fun m => (Λ m : ℂ)) (σ : ℂ) n‖) :=
      (ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (σ : ℂ)) (by simpa using hσ)).norm
    have he : ∀ n : ℕ, (∫ t : ℝ,
        ‖hLine S c σ t * LSeries.term (fun m => (Λ m : ℂ)) ((σ : ℂ) + I * (t : ℂ)) n‖)
        = (∫ t : ℝ, ‖hLine S c σ t‖) * ‖LSeries.term (fun m => (Λ m : ℂ)) (σ : ℂ) n‖ := by
      intro n
      simp_rw [norm_mul, hnorm]
      rw [integral_mul_const]
    simp_rw [he]
    exact hs.mul_left _
  exact (hasSum_integral_of_summable_integral_norm hint hsum).tsum_eq.symm

/-- Each term, in closed form. -/
theorem prime_line_term {S : ℝ} (hS : 0 < S) (c σ : ℝ) {n : ℕ} (hn : n ≠ 0) :
    ∫ t : ℝ, hLine S c σ t * LSeries.term (fun m => (Λ m : ℂ)) ((σ : ℂ) + I * (t : ℂ)) n
      = ((S * Real.sqrt Real.pi : ℝ) : ℂ) * (Λ n : ℂ)
        * cexp (-((Real.log n / 2 + S ^ 2 * Real.log n ^ 2 / 4 : ℝ) : ℂ)
            - I * (c : ℂ) * ((Real.log n : ℝ) : ℂ)) := by
  simp_rw [term_eq hn]
  have e : ∀ t : ℝ, hLine S c σ t * ((Λ n : ℂ)
        * cexp (-(((σ : ℂ) + I * (t : ℂ)) * ((Real.log n : ℝ) : ℂ))))
      = (Λ n : ℂ) * (hLine S c σ t * cexp (-(((σ : ℂ) + I * (t : ℂ)) * ((Real.log n : ℝ) : ℂ)))) := by
    intro t; ring
  simp_rw [e]
  have m : ∫ t : ℝ, (Λ n : ℂ) * (hLine S c σ t * cexp (-(((σ : ℂ) + I * (t : ℂ)) * ((Real.log n : ℝ) : ℂ))))
      = (Λ n : ℂ) * ∫ t : ℝ, hLine S c σ t * cexp (-(((σ : ℂ) + I * (t : ℂ)) * ((Real.log n : ℝ) : ℂ))) :=
    MeasureTheory.integral_const_mul _ _
  rw [m, gauss_line hS c σ (Real.log n)]
  ring

end Topimatic.EF

