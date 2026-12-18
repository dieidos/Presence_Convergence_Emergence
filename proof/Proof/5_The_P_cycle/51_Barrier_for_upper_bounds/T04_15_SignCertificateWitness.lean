/- Principal attachment: T4; location: Proof.
Used by the 33 anchors: none (a witness that the named hypothesis `SignCertificate` is not vacuous). -/
import Proof.«2_Emergence».T16_05_VariableNotch
import Proof.«5_The_P_cycle».«51_Barrier_for_upper_bounds».T04_08_WidthSign

/-! # `SignCertificate` is satisfiable

The constant index `S₀ ≡ 6` satisfies `SignCertificate` above `10³`: `0.03 ≤ 6 ≤ 6`, the bracket
`Φ(6, c)` exceeds `½` (`Phi_six_gt_half`), and the pole term `4√π/0.03 · e^{(1/4 − c²)/36}` is below
`½`, since `(1/4 − c²)/36 ≤ −1000` and `e^{−1000} ≤ 1/1001`. So the statements that assume
`SignCertificate` are not vacuous. This says nothing about the index `S₀(c)` of Theorem W. No `sorry`,
no `axiom`. -/

open Topimatic Topimatic.Fine Topimatic.EmergenceBound Topimatic.EmergenceWPrime

namespace Topimatic.HalfNotchThreshold

/-- **`SignCertificate` holds for the constant index `6` above `10³`.** -/
theorem signCertificate_constant_six : SignCertificate (fun _ => 6) 1000 := by
  intro c hc
  refine ⟨by norm_num, le_rfl, ?_⟩
  have hΦ := SignW.Phi_six_gt_half hc
  have hpi : Real.sqrt Real.pi ≤ 2 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith [Real.pi_lt_four])
  have hexp : Real.exp ((1 / 4 - c ^ 2) / 36) ≤ 1 / 1001 := by
    have h1 : (1 / 4 - c ^ 2) / 36 ≤ -1000 := by nlinarith
    have h2 : Real.exp ((1 / 4 - c ^ 2) / 36) ≤ Real.exp (-1000) := Real.exp_le_exp.mpr h1
    have h3 : Real.exp (-1000) ≤ 1 / 1001 := by
      rw [Real.exp_neg, ← one_div]
      apply one_div_le_one_div_of_le (by norm_num)
      linarith [Real.add_one_le_exp (1000 : ℝ)]
    linarith
  have hpos : 0 ≤ 4 * Real.sqrt Real.pi / 0.03 := by positivity
  have : 4 * Real.sqrt Real.pi / 0.03 * Real.exp ((1 / 4 - c ^ 2) / 36)
      ≤ 4 * 2 / 0.03 * (1 / 1001) := by
    apply mul_le_mul _ hexp (Real.exp_pos _).le (by norm_num)
    exact div_le_div_of_nonneg_right (by linarith) (by norm_num)
  norm_num at this ⊢
  linarith


end Topimatic.HalfNotchThreshold
