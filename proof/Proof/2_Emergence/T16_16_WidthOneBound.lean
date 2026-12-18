/- Principal attachment: T16; location: Proof.
Used by the 33 anchors: none; support of T16, imported by its link T16_47_Link (not a proved step of the path). -/
import Proof.«5_The_P_cycle».«52_Certified_window».T05_04_AdmissibilityBounds
import Proof.«2_Emergence».T16_15_HeightBound

/-!
# `Λ_R ≤ 1` under the published results only, with no number in balls

`LambdaHyp.lambdaR_le_S_W_pub` proves every numerical argument of Theorem V at the published height
for `0 < S ≤ 1` (`d₁ = μ* = 100`, `G₁ = 4`, `γ₁ = 62`); it leaves `PlattTrudgian`, `TrudgianS` and the
sign of the bracket at `H − 100`. At `S = 1` that sign follows from `HeightOne.primeB_one_le`
(`B(1) ≤ 3.1752`, from `B ≤ B̄` and a head to `64`), with a wide margin. Hence:

* `bracket_one_pos`: `0 < bracket 1 6 c − 2 B(1)` for every `c ≥ 10⁶`.
* `lambdaR_le_one`: `Λ_R ≤ 1` under `PlattTrudgian` at `3 000 175 332 800` and `TrudgianS`; no
  certified number, no `ExplicitFormula` (proved, `HandChain.explicitFormula_all`).

Between `Λ_R ≤ 9` (`TrudgianS` only) and `Λ_R ≤ S_W` (three certified numbers).

Checked by `lake build`. No `sorry`, no `axiom`.
-/

open Topimatic Topimatic.Fine Topimatic.EmergenceBound Topimatic.EmergenceAlign

noncomputable section

namespace Topimatic.WidthOne

variable {ι : Type*}

/-- **The bracket at `S = 1`, `κ = 6`, beats `2 B(1)` from `c = 10⁶` on.** -/
theorem bracket_one_pos {c : ℝ} (hc : 1000000 ≤ c) : 0 < bracket 1 6 c - 2 * primeB 1 := by
  have hB := HeightOne.primeB_one_le
  have hx : (0 : ℝ) < c - 6 * 1 := by linarith
  have he0 := erfcB_nonneg 6
  have he := erfcB_six_le
  have ha := WSeams.aPsi_le
  have hpi3 := Real.pi_gt_three
  have hpi4 := Real.pi_lt_d2
  unfold bracket
  rw [fine_eq aPsi (erfcB 6) hx]
  -- `log((c − 6)/2) ≥ 13`
  have hlog : (13 : ℝ) ≤ Real.log ((c - 6 * 1) / 2) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have h := Real.exp_one_lt_d9
    have hp := Real.exp_one_pow 13
    have h4 : Real.exp 1 ^ 13 ≤ (2.7183 : ℝ) ^ 13 :=
      pow_le_pow_left₀ (Real.exp_pos _).le (by linarith) 13
    rw [hp] at h4
    norm_num at h4 ⊢
    linarith
  have hinv : 1 / (c - 6 * 1) ≤ 1 / 1000 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hlogpi : Real.log Real.pi ≤ 1.39 := by
    have h1 : Real.log Real.pi ≤ Real.log 4 := Real.log_le_log (by positivity) (by linarith)
    have h2 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_lt_d9
    norm_num at this
    linarith
  -- the poles: `4√π · e^{1/4 − c²} ≤ 8/e`
  have hsp := SignW.sqrt_pi_le_two
  have hexp : Real.exp ((1 / 4 - c ^ 2) / 1 ^ 2) ≤ Real.exp (-1) := by
    apply Real.exp_le_exp.mpr
    have : (1000000 : ℝ) ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ (by norm_num) hc 2
    norm_num
    nlinarith
  have he1 := Real.exp_neg_one_lt_d9
  have hpole : 4 * Real.sqrt Real.pi / 1 * Real.exp ((1 / 4 - c ^ 2) / 1 ^ 2) ≤ 8 * 0.3678794412 := by
    have h8 : 4 * Real.sqrt Real.pi / 1 ≤ 8 := by linarith
    exact mul_le_mul h8 (hexp.trans he1.le) (Real.exp_pos _).le (by norm_num)
  have hL : (12.9 : ℝ) ≤ Real.log ((c - 6 * 1) / 2) - 1 / (c - 6 * 1) := by
    norm_num at hinv ⊢; linarith
  have hm1 : (0.95 : ℝ) * 12.9 ≤ (1 - erfcB 6) * (Real.log ((c - 6 * 1) / 2) - 1 / (c - 6 * 1)) :=
    mul_le_mul (by norm_num at he ⊢; linarith) hL (by norm_num) (by norm_num at he ⊢; linarith)
  have hm2 : (aPsi + 1) * erfcB 6 ≤ 5.5 * (1 / 20) :=
    (mul_le_mul_of_nonneg_right (by linarith) he0).trans
      (mul_le_mul_of_nonneg_left he (by norm_num))
  norm_num at hm1 hm2 hpole hlogpi hB ⊢
  linarith

/-- **`Λ_R ≤ 1`, under the published results only**: `PlattTrudgian` at `3 000 175 332 800` and
`TrudgianS`. No number certified in balls. -/
theorem lambdaR_le_one (Z : Spectrum ι)
    (hPT : PlattTrudgian Z Published.H) (hTS : TrudgianS Z ThetaGap.rsTheta trudE 28) :
    LambdaR Z.γ ≤ 1 :=
  LambdaHyp.lambdaR_le_S_W_pub Z hPT hTS (S := 1) (κ := 6) one_pos le_rfl (by norm_num) (by norm_num)
    (bracket_one_pos (by rw [LambdaHyp.H_eq]; norm_num))

/-! ## Control -/

/-- The threshold `c ≥ 10⁶` is used: at `c = 10³`, `log((c − 6)/2) < 13`, and the bound on the
logarithm in `bracket_one_pos` fails. -/
example : Real.log ((1000 - 6 * 1) / 2) < 13 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h := Real.exp_one_gt_d9
  have hp := Real.exp_one_pow 13
  have h4 : (2.7182818283 : ℝ) ^ 13 ≤ Real.exp 1 ^ 13 := pow_le_pow_left₀ (by norm_num) h.le 13
  rw [hp] at h4
  norm_num at h4 ⊢
  linarith

end Topimatic.WidthOne

