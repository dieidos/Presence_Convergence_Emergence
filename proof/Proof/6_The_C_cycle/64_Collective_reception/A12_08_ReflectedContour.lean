/- Principal attachment: A12; location: Proof.
Used by the 33 anchors: A12, A13, AF, T1. -/
import Proof.«6_The_C_cycle».«64_Collective_reception».A12_07_ZeroSumLimit
import Proof.«4_Entry_before_P».«42_Density_and_rigidity».T03_01_OneWidthDensity

/-!
# Towards `ExplicitFormula`, step E6: the line `Re s = −1` brought back to `Re s = 2`

By E2, `ξ'/ξ(−1 + iy) = −ξ'/ξ(2 − iy)`, and `h_c(−1 + iy) = h_{−c}(2 − iy)`. The left side of the
rectangle is therefore minus the integral of `h_{−c} ξ'/ξ` on `Re s = 2` (`left_side`), and E5
becomes (`line_two_limit`, **E6**):
`∫_{−T_k}^{T_k} (h_c + h_{−c})(2 + iy) ξ'/ξ(2 + iy) dy → 2π Σ_{i : Idx} h_c(ρ_i)`.
No `sorry`, no `axiom`.
-/

open Topimatic MeasureTheory Filter Topology Complex
open scoped Interval

noncomputable section

namespace Topimatic.EF6

open EF5

/-- The integrand on `Re s = 2`, both centres `c` and `−c`. -/
def V (S c : ℝ) (y : ℝ) : ℂ :=
  (hC S c (((2 : ℝ) : ℂ) + (y : ℂ) * I) + hC S (-c) (((2 : ℝ) : ℂ) + (y : ℂ) * I))
    * logDeriv xi (((2 : ℝ) : ℂ) + (y : ℂ) * I)

lemma hC_reflect (S c y : ℝ) :
    hC S c (((-1 : ℝ) : ℂ) + (y : ℂ) * I) = hC S (-c) (((2 : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I) := by
  unfold hC
  have e : -I * (((2 : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I - 1 / 2) - ((-c : ℝ) : ℂ)
      = -(-I * (((-1 : ℝ) : ℂ) + (y : ℂ) * I - 1 / 2) - (c : ℂ)) := by
    push_cast; ring
  rw [e, neg_div, neg_sq]

lemma logDeriv_reflect (y : ℝ) :
    logDeriv xi (((-1 : ℝ) : ℂ) + (y : ℂ) * I)
      = -logDeriv xi (((2 : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I) := by
  have e : ((-1 : ℝ) : ℂ) + (y : ℂ) * I = 1 - (((2 : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I) := by
    push_cast; ring
  rw [logDeriv_apply, logDeriv_apply, e, EF.xi_logDeriv_one_sub]

lemma xi_ne_zero_two (y : ℝ) : xi (((2 : ℝ) : ℂ) + (y : ℂ) * I) ≠ 0 := fun h => by
  have := (isNT_of_xi h).2.2
  norm_num at this

lemma continuousAt_logDeriv_xi {s : ℂ} (hs : xi s ≠ 0) : ContinuousAt (logDeriv xi) s := by
  have h1 : ContinuousAt (deriv xi) s := (EF3.xi_analytic s).deriv.continuousAt
  have h2 : ContinuousAt xi s := differentiable_xi.continuous.continuousAt
  have e : logDeriv xi = fun u => deriv xi u / xi u := funext fun u => by rw [logDeriv_apply]
  rw [e]
  exact h1.div h2 hs

lemma continuous_logDeriv_two : Continuous (fun y : ℝ => logDeriv xi (((2 : ℝ) : ℂ) + (y : ℂ) * I)) :=
  continuous_iff_continuousAt.mpr fun y =>
    ContinuousAt.comp (g := logDeriv xi) (continuousAt_logDeriv_xi (xi_ne_zero_two y))
      (by fun_prop)

lemma continuous_line_two (S c : ℝ) :
    Continuous (fun y : ℝ => hC S c (((2 : ℝ) : ℂ) + (y : ℂ) * I)
      * logDeriv xi (((2 : ℝ) : ℂ) + (y : ℂ) * I)) :=
  ((differentiable_hC S c).continuous.comp (by fun_prop)).mul continuous_logDeriv_two

/-- **The left side.** -/
theorem left_side (S c T : ℝ) :
    ∫ y : ℝ in -T..T, fC S c (((-1 : ℝ) : ℂ) + (y : ℂ) * I)
      = -∫ y : ℝ in -T..T, hC S (-c) (((2 : ℝ) : ℂ) + (y : ℂ) * I)
          * logDeriv xi (((2 : ℝ) : ℂ) + (y : ℂ) * I) := by
  set G : ℝ → ℂ := fun u => hC S (-c) (((2 : ℝ) : ℂ) + (u : ℂ) * I)
    * logDeriv xi (((2 : ℝ) : ℂ) + (u : ℂ) * I) with hG
  have e : ∀ y : ℝ, fC S c (((-1 : ℝ) : ℂ) + (y : ℂ) * I) = -G (-y) := by
    intro y
    rw [hG]
    unfold fC
    rw [hC_reflect, logDeriv_reflect]
    ring
  calc ∫ y : ℝ in -T..T, fC S c (((-1 : ℝ) : ℂ) + (y : ℂ) * I)
      = ∫ y : ℝ in -T..T, -G (-y) := intervalIntegral.integral_congr (fun y _ => e y)
    _ = -∫ y : ℝ in -T..T, G (-y) := intervalIntegral.integral_neg
    _ = -∫ y : ℝ in -T..T, G y := by rw [intervalIntegral.integral_comp_neg G, neg_neg]

/-- **E6.** -/
theorem line_two_limit {S : ℝ} (hS : 0 < S) (c : ℝ) :
    Tendsto (fun k => ∫ y : ℝ in -Tk k..Tk k, V S c y) atTop
      (𝓝 (2 * (Real.pi : ℂ) * ∑' i : ZetaSpectrum.Idx, hC S c i.1.1)) := by
  have h := (vertical_limit hS c).const_mul (-I)
  have e1 : -I * (2 * (Real.pi : ℂ) * I * ∑' i : ZetaSpectrum.Idx, hC S c i.1.1)
      = 2 * (Real.pi : ℂ) * ∑' i : ZetaSpectrum.Idx, hC S c i.1.1 := by
    linear_combination (-(2 * (Real.pi : ℂ) * ∑' i : ZetaSpectrum.Idx, hC S c i.1.1)) * I_sq
  rw [e1] at h
  refine h.congr (fun k => ?_)
  rw [left_side, smul_eq_mul, smul_eq_mul]
  have hV : ∫ y : ℝ in -Tk k..Tk k, V S c y
      = (∫ y : ℝ in -Tk k..Tk k, fC S c (((2 : ℝ) : ℂ) + (y : ℂ) * I))
        + ∫ y : ℝ in -Tk k..Tk k, hC S (-c) (((2 : ℝ) : ℂ) + (y : ℂ) * I)
            * logDeriv xi (((2 : ℝ) : ℂ) + (y : ℂ) * I) := by
    unfold V fC
    simp_rw [add_mul]
    exact intervalIntegral.integral_add ((continuous_line_two S c).intervalIntegrable _ _)
      ((continuous_line_two S (-c)).intervalIntegrable _ _)
  rw [hV]
  linear_combination (-((∫ y : ℝ in -Tk k..Tk k, fC S c (((2 : ℝ) : ℂ) + (y : ℂ) * I))
    + ∫ y : ℝ in -Tk k..Tk k, hC S (-c) (((2 : ℝ) : ℂ) + (y : ℂ) * I)
        * logDeriv xi (((2 : ℝ) : ℂ) + (y : ℂ) * I))) * I_sq

end Topimatic.EF6

