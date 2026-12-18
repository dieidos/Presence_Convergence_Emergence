/- Principal attachment: T16; location: Proof.
Used by the 33 anchors: none (the bound a_ψ ≤ 4.2283). -/
import Proof.«2_Emergence».T16_07_ArchimedeanConstant

/-! # The archimedean constant: `a_ψ ≤ 4.2283`

`a_ψ = max_{0 ≤ y ≤ 1} |Re ψ(¼ + iy)| = γ + π/2 + 3 log 2` (`EmergenceLink.aPsi_closed`, proved). The
bound needs `γ` to five decimals: `n ↦ H_n − log(n + ½)` decreases strictly to `γ`, since
`log((1 + x)/(1 − x)) ≥ 2x`, so `γ < H₁₀ − log(21/2)`; then `log(21/2) = 3 log 2 + log(1 + 5/16)`,
bounded below by three terms of its series, and `π < 3.141593`, `log 2 < 0.6931471808`.
No `sorry`, no `axiom`. -/

open Real Filter Topology Topimatic.EmergenceBound

namespace Topimatic.EmergenceLink

/-- `H_n − log(n + ½)`. -/
noncomputable def harmonicHalf (n : ℕ) : ℝ := harmonic n - Real.log (n + 1 / 2)

/-- `log((1 + x)/(1 − x)) ≥ 2x` for `0 ≤ x < 1`. -/
lemma two_mul_le_log_ratio {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    2 * x ≤ Real.log (1 + x) - Real.log (1 - x) := by
  have h := hasSum_log_sub_log_of_abs_lt_one (show |x| < 1 by rw [abs_of_nonneg hx0]; exact hx1)
  have := sum_le_hasSum (Finset.range 1)
    (fun k _ => mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (pow_nonneg hx0 _)) h
  simpa using this

/-- `n ↦ H_n − log(n + ½)` decreases strictly. -/
lemma harmonicHalf_succ_lt (n : ℕ) : harmonicHalf (n + 1) < harmonicHalf n := by
  unfold harmonicHalf
  rw [harmonic_succ]
  push_cast
  set x : ℝ := 1 / (2 * ((n : ℝ) + 1)) with hx
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hx0 : 0 < x := by rw [hx]; positivity
  have hx1 : x < 1 := by rw [hx, div_lt_one (by positivity)]; linarith
  have h1 : (n : ℝ) + 1 + 1 / 2 = ((n : ℝ) + 1) * (1 + x) := by rw [hx]; field_simp
  have h2 : (n : ℝ) + 1 / 2 = ((n : ℝ) + 1) * (1 - x) := by rw [hx]; field_simp; ring
  have hpos : 0 < (n : ℝ) + 1 := by linarith
  rw [h1, h2, Real.log_mul hpos.ne' (by linarith), Real.log_mul hpos.ne' (by linarith)]
  have hk := two_mul_le_log_ratio hx0.le hx1
  have hinv : ((n : ℝ) + 1)⁻¹ = 2 * x := by rw [hx]; field_simp
  have hstrict : 2 * x < Real.log (1 + x) - Real.log (1 - x) := by
    -- strict: the term `k = 1` of the series is positive
    have h := hasSum_log_sub_log_of_abs_lt_one (show |x| < 1 by rw [abs_of_pos hx0]; exact hx1)
    have := sum_le_hasSum (Finset.range 2)
      (fun k _ => mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (pow_nonneg hx0.le _)) h
    simp [Finset.sum_range_succ] at this
    have : 0 < 2 * (1 / 3) * x ^ 3 := by positivity
    nlinarith
  linarith

lemma harmonicHalf_strictAnti : StrictAnti harmonicHalf :=
  strictAnti_nat_of_succ_lt harmonicHalf_succ_lt

lemma tendsto_harmonicHalf : Tendsto harmonicHalf atTop (𝓝 eulerMascheroniConstant) := by
  have h1 := tendsto_harmonic_sub_log
  have h2 : Tendsto (fun n : ℕ => Real.log (n + 1 / 2) - Real.log n) atTop (𝓝 0) := by
    have h3 : Tendsto (fun n : ℕ => Real.log (1 + 1 / (2 * (n : ℝ)))) atTop (𝓝 0) := by
      have h4 : Tendsto (fun n : ℕ => 1 + 1 / (2 * (n : ℝ))) atTop (𝓝 1) := by
        have := (tendsto_const_div_atTop_nhds_zero_nat (1 / 2 : ℝ)).const_add 1
        rw [add_zero] at this
        refine this.congr fun n => ?_
        rw [div_div]
      simpa using (Real.continuousAt_log one_ne_zero).tendsto.comp h4
    refine h3.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [← Real.log_div (by positivity) hn'.ne']
    congr 1; field_simp
  have := h1.sub h2
  simp only [sub_zero] at this
  refine this.congr' ?_
  filter_upwards with n
  unfold harmonicHalf; ring

lemma eulerMascheroni_lt_harmonicHalf (n : ℕ) : eulerMascheroniConstant < harmonicHalf n :=
  lt_of_le_of_lt (harmonicHalf_strictAnti.antitone.le_of_tendsto tendsto_harmonicHalf (n + 1))
    (harmonicHalf_succ_lt n)

/-- `log(21/2) > 2.35137`. -/
lemma log_twentyone_half_gt : (2.35137 : ℝ) < Real.log (21 / 2) := by
  have h := hasSum_log_one_add_inv (show (0 : ℝ) < 16 / 5 by norm_num)
  have hs := sum_le_hasSum (Finset.range 3) (fun k _ => by positivity) h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hs
  norm_num at hs
  have h2 := log_two_gt_d9
  have e : Real.log (21 / 2) = 3 * Real.log 2 + Real.log (1 + (16 / 5)⁻¹) := by
    rw [show (21 / 2 : ℝ) = 2 ^ 3 * (1 + (16 / 5)⁻¹) by norm_num, Real.log_mul (by norm_num)
      (by norm_num), Real.log_pow]
    push_cast; ring
  rw [e]
  norm_num at h2 ⊢
  linarith

/-- `γ < 0.5776`. -/
lemma eulerMascheroni_lt : eulerMascheroniConstant < 0.5776 := by
  have h := eulerMascheroni_lt_harmonicHalf 10
  unfold harmonicHalf at h
  have hl := log_twentyone_half_gt
  have hH : (harmonic 10 : ℝ) = 7381 / 2520 := by
    simp [harmonic, Finset.sum_range_succ]; norm_num
  rw [hH, show ((10 : ℕ) : ℝ) + 1 / 2 = 21 / 2 by norm_num] at h
  norm_num at h hl ⊢
  linarith

/-- **`a_ψ ≤ 4.2283`.** -/
theorem aPsi_le_bound : aPsi ≤ 4.2283 := by
  rw [aPsi_closed]
  unfold EmergenceBound.closeA
  have h1 := eulerMascheroni_lt
  have h2 := pi_lt_d6
  have h3 := log_two_lt_d9
  norm_num at h1 h2 h3 ⊢
  linarith


end Topimatic.EmergenceLink
