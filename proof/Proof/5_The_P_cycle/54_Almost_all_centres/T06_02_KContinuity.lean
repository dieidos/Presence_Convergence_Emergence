/- Principal attachment: T6; location: Proof.
Used by the 33 anchors: none (outside the closure of the 33 anchors).
Role: support of T6, attached to its link of the schema path; not a proved step of the path. -/
import Proof.«1_Framework».T01_01_Foundation

/-! Continuity of the smoothed density `k_S` in the centre, used by the form of T6 (`EighteenForms.T6`) and by
`LambdaPractised`; kept apart so that these files do not import `Proof`. -/

noncomputable section

open Topimatic MeasureTheory

namespace Topimatic.KContinuity

variable {ι : Type*}

/-! ## Continuity of the smoothed density in the centre (for T6) -/

/-- `c ↦ k_S(c)` is continuous. -/
theorem continuous_k (Z : Spectrum ι) {S : ℝ} (hS : 0 < S) :
    Continuous (fun c : ℝ => k Z.γ S c) := by
  refine continuous_iff_continuousAt.mpr fun c₀ => ?_
  set R : ℝ := |c₀| + 1 with hR
  have hsum : Summable (fun i => Real.exp ((1 / 4 + R ^ 2) / S ^ 2)
      * Real.exp (-(1 / (2 * S ^ 2)) * (Z.γ i).re ^ 2)) :=
    (Z.density (1 / (2 * S ^ 2)) (by positivity)).mul_left _
  have hcont : ∀ i, ContinuousOn (fun c : ℝ => kterm Z.γ S c i) (Set.Icc (c₀ - 1) (c₀ + 1)) := by
    intro i
    apply Continuous.continuousOn
    unfold kterm
    fun_prop
  have hbound : ∀ i (c : ℝ), c ∈ Set.Icc (c₀ - 1) (c₀ + 1) →
      ‖kterm Z.γ S c i‖ ≤ Real.exp ((1 / 4 + R ^ 2) / S ^ 2)
        * Real.exp (-(1 / (2 * S ^ 2)) * (Z.γ i).re ^ 2) := by
    intro i c hc
    rw [Real.norm_eq_abs]
    refine (kterm_le_hcPhi Z S c hS.ne' i).trans ?_
    unfold hcPhi
    rw [← Real.exp_add, Real.exp_le_exp, sq_abs]
    have hcR : c ^ 2 ≤ R ^ 2 := by
      have h1 : |c| ≤ R := by
        rw [hR, abs_le]
        constructor
        · have := neg_abs_le c₀; linarith [hc.1]
        · have := le_abs_self c₀; linarith [hc.2]
      calc c ^ 2 = |c| ^ 2 := (sq_abs c).symm
        _ ≤ R ^ 2 := pow_le_pow_left₀ (abs_nonneg c) h1 2
    have hx : (Z.γ i).re ^ 2 / 2 - c ^ 2 ≤ ((Z.γ i).re - c) ^ 2 := by
      nlinarith [sq_nonneg ((Z.γ i).re - 2 * c)]
    have hS2 : 0 < S ^ 2 := by positivity
    have e : (1 / 4 + R ^ 2) / S ^ 2 + -(1 / (2 * S ^ 2)) * (Z.γ i).re ^ 2
        = (1 / 4 + R ^ 2 - (Z.γ i).re ^ 2 / 2) / S ^ 2 := by
      field_simp
      ring
    rw [e]
    apply div_le_div_of_nonneg_right _ hS2.le
    linarith
  have hon : ContinuousOn (fun c : ℝ => ∑' i, kterm Z.γ S c i) (Set.Icc (c₀ - 1) (c₀ + 1)) :=
    continuousOn_tsum hcont hsum hbound
  exact hon.continuousAt (Icc_mem_nhds (by linarith) (by linarith))

end Topimatic.KContinuity

