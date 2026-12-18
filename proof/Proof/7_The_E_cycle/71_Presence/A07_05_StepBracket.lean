/- Principal attachment: A7; location: Proof.
Used by the 33 anchors: none (Theorem A: the bracket of the step ϖ(S)). -/
import Proof.«7_The_E_cycle».«71_Presence».A07_01_LatticeEstimate

/-! # Theorem A: the bracket of the step `ϖ(S)`

With `ε_S(ϖ) = Σ_{k≠0} e^{−π²k²S²/ϖ² + π|k|/ϖ}` (`eps`), the step `ϖ(S)` is the largest `ϖ` such that
`ε_S(ϖ) ≤ η` (here the supremum of these `ϖ > 0`), with `0 < η < 2`. With
`C(ℓ) = 2πS²/(1 + √(1 + 4S²ℓ))`:
* `C(arsinh(1/η)) ≤ ϖ(S)`: for `ϖ ≤ C(arsinh(1/η))`, each term is at most `q^{2|k|−1}`, `q` the term
  `k = 1`, and `2 Σ_{m≥1} q^{2m−1} = 2q/(1 − q²) ≤ 1/sinh(arsinh(1/η)) = η`;
* `ϖ(S) ≤ C(log(2/η))`: for `ϖ > C(log(2/η))`, the two terms `k = ±1` alone exceed `η`;
* `ϖ(S) < πS²`, since `log(2/η) > 0`.
No `sorry`, no `axiom`. -/

open Topimatic

noncomputable section

namespace Topimatic.PresenceLattice

/-- `C(ℓ) = 2πS²/(1 + √(1 + 4S²ℓ))`: the step at which the term `k = 1` equals `e^{−ℓ}`. -/
def stepC (S ℓ : ℝ) : ℝ := 2 * Real.pi * S ^ 2 / (1 + Real.sqrt (1 + 4 * S ^ 2 * ℓ))

/-- The step `ϖ(S)`: the supremum of the `ϖ > 0` such that `ε_S(ϖ) ≤ η`. -/
def step (S η : ℝ) : ℝ := sSup {h : ℝ | 0 < h ∧ eps S h ≤ η}

/-- The exponent of the term `k = 1`. -/
def firstExponent (S h : ℝ) : ℝ := -(Real.pi ^ 2 * S ^ 2 / h ^ 2) + Real.pi / h

lemma stepC_pos {S : ℝ} (hS : 0 < S) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) : 0 < stepC S ℓ := by
  unfold stepC; positivity

/-- The factorisation `S²t² − t − ℓ = S²(t − t₊)(t − t₋)`, read at `t = π/h`. -/
lemma first_exponent_factor {S h ℓ : ℝ} (hS : 0 < S) (hh : 0 < h) (hℓ : 0 ≤ ℓ) :
    -firstExponent S h - ℓ
      = S ^ 2 * (Real.pi / h - (1 + Real.sqrt (1 + 4 * S ^ 2 * ℓ)) / (2 * S ^ 2))
          * (Real.pi / h - (1 - Real.sqrt (1 + 4 * S ^ 2 * ℓ)) / (2 * S ^ 2)) := by
  have hr := Real.sq_sqrt (show 0 ≤ 1 + 4 * S ^ 2 * ℓ by positivity)
  set r := Real.sqrt (1 + 4 * S ^ 2 * ℓ) with hrdef
  have hS2 : S ^ 2 ≠ 0 := by positivity
  have hab1 : S ^ 2 * ((1 + r) / (2 * S ^ 2) + (1 - r) / (2 * S ^ 2)) = 1 := by
    field_simp; ring
  have hab2 : S ^ 2 * ((1 + r) / (2 * S ^ 2) * ((1 - r) / (2 * S ^ 2))) = -ℓ := by
    rw [show S ^ 2 * ((1 + r) / (2 * S ^ 2) * ((1 - r) / (2 * S ^ 2)))
        = (1 - r ^ 2) / (4 * S ^ 2) by field_simp; ring, hr]
    field_simp; ring
  have ht : Real.pi ^ 2 * S ^ 2 / h ^ 2 = S ^ 2 * (Real.pi / h) ^ 2 := by field_simp
  unfold firstExponent
  rw [ht]
  set t := Real.pi / h
  linear_combination t * hab1 - hab2

/-- `t₊ = π/C(ℓ)`. -/
lemma pi_div_stepC {S ℓ : ℝ} (hS : 0 < S) (hℓ : 0 ≤ ℓ) :
    Real.pi / stepC S ℓ = (1 + Real.sqrt (1 + 4 * S ^ 2 * ℓ)) / (2 * S ^ 2) := by
  unfold stepC
  have hpi := Real.pi_pos
  have : 0 < 1 + Real.sqrt (1 + 4 * S ^ 2 * ℓ) := by positivity
  field_simp

/-- For `ϖ ≤ C(ℓ)`, the term `k = 1` is at most `e^{−ℓ}`. -/
lemma firstExponent_le_of_le_stepC {S h ℓ : ℝ} (hS : 0 < S) (hh : 0 < h) (hℓ : 0 ≤ ℓ)
    (hle : h ≤ stepC S ℓ) : firstExponent S h ≤ -ℓ := by
  have hC := stepC_pos hS hℓ
  have ht : (1 + Real.sqrt (1 + 4 * S ^ 2 * ℓ)) / (2 * S ^ 2) ≤ Real.pi / h := by
    rw [← pi_div_stepC hS hℓ]
    exact div_le_div_of_nonneg_left Real.pi_pos.le hh hle
  have hs := Real.sqrt_nonneg (1 + 4 * S ^ 2 * ℓ)
  have ht2 : (1 - Real.sqrt (1 + 4 * S ^ 2 * ℓ)) / (2 * S ^ 2)
      ≤ (1 + Real.sqrt (1 + 4 * S ^ 2 * ℓ)) / (2 * S ^ 2) :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hf := first_exponent_factor hS hh hℓ
  have : 0 ≤ S ^ 2 * (Real.pi / h - (1 + Real.sqrt (1 + 4 * S ^ 2 * ℓ)) / (2 * S ^ 2))
      * (Real.pi / h - (1 - Real.sqrt (1 + 4 * S ^ 2 * ℓ)) / (2 * S ^ 2)) := by
    apply mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)
  linarith

/-- For `ϖ > C(ℓ)`, the term `k = 1` exceeds `e^{−ℓ}`. -/
lemma lt_firstExponent_of_stepC_lt {S h ℓ : ℝ} (hS : 0 < S) (hℓ : 0 ≤ ℓ)
    (hlt : stepC S ℓ < h) : -ℓ < firstExponent S h := by
  have hC := stepC_pos hS hℓ
  have hh : 0 < h := hC.trans hlt
  have ht : Real.pi / h < (1 + Real.sqrt (1 + 4 * S ^ 2 * ℓ)) / (2 * S ^ 2) := by
    rw [← pi_div_stepC hS hℓ]
    exact div_lt_div_of_pos_left Real.pi_pos hC hlt
  have hs : 1 ≤ Real.sqrt (1 + 4 * S ^ 2 * ℓ) := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + 4 * S ^ 2 * ℓ by nlinarith [mul_nonneg (sq_nonneg S) hℓ])
    rwa [Real.sqrt_one] at this
  have ht2 : (1 - Real.sqrt (1 + 4 * S ^ 2 * ℓ)) / (2 * S ^ 2) < Real.pi / h := by
    have : (1 - Real.sqrt (1 + 4 * S ^ 2 * ℓ)) / (2 * S ^ 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    linarith [div_pos Real.pi_pos hh]
  have hf := first_exponent_factor hS hh hℓ
  have : S ^ 2 * (Real.pi / h - (1 + Real.sqrt (1 + 4 * S ^ 2 * ℓ)) / (2 * S ^ 2))
      * (Real.pi / h - (1 - Real.sqrt (1 + 4 * S ^ 2 * ℓ)) / (2 * S ^ 2)) < 0 := by
    apply mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) (by linarith)) (by linarith)
  linarith

/-- The two terms `k = ±1` bound `ε_S(ϖ)` from below. -/
lemma two_exp_first_le_eps {S h : ℝ} (hS : 0 < S) (hh : 0 < h) :
    2 * Real.exp (firstExponent S h) ≤ eps S h := by
  have hs := summable_dualBound S h hS hh
  have h1 : dualBound S h 1 = Real.exp (firstExponent S h) := by
    unfold dualBound firstExponent; simp
  have h2 : dualBound S h (-1) = Real.exp (firstExponent S h) := by
    unfold dualBound firstExponent; simp
  have := hs.sum_le_tsum ({1, -1} : Finset ℤ) (fun k _ => dualBound_nonneg S h k)
  rw [Finset.sum_pair (by decide), h1, h2] at this
  unfold eps; linarith

/-- Each term is at most `q^{2|k|−1}`, `q` the term `k = 1`. -/
lemma dualBound_le_odd_power {S h : ℝ} (hh : 0 < h) (k : ℤ) (hk : k ≠ 0) :
    dualBound S h k ≤ Real.exp ((2 * (k.natAbs : ℝ) - 1) * firstExponent S h) := by
  unfold dualBound firstExponent
  rw [if_neg hk, Real.exp_le_exp]
  set m : ℝ := (k.natAbs : ℝ) with hm
  have habs : |(k : ℝ)| = m := by simp only [hm, Nat.cast_natAbs, Int.cast_abs]
  have hk2 : (k : ℝ) ^ 2 = m ^ 2 := by rw [← habs, sq_abs]
  have hm1 : 1 ≤ m := by
    rw [hm]; exact_mod_cast Int.natAbs_pos.mpr hk
  rw [habs, hk2]
  set t := Real.pi / h with ht
  have ht0 : 0 < t := div_pos Real.pi_pos hh
  have e1 : Real.pi ^ 2 * m ^ 2 * S ^ 2 / h ^ 2 = S ^ 2 * m ^ 2 * t ^ 2 := by rw [ht]; field_simp
  have e2 : Real.pi * m / h = m * t := by rw [ht]; field_simp
  have e3 : Real.pi ^ 2 * S ^ 2 / h ^ 2 = S ^ 2 * t ^ 2 := by rw [ht]; field_simp
  rw [e1, e2, e3]
  have : 0 ≤ S ^ 2 * t ^ 2 * (m - 1) ^ 2 + t * (m - 1) := by
    have := sq_nonneg (S * t * (m - 1))
    nlinarith [mul_nonneg ht0.le (show 0 ≤ m - 1 by linarith)]
  nlinarith [this]

/-- The odd powers `q^{2|k|−1}` (`k ≠ 0`), with `q = e^e`. -/
def oddPow (e : ℝ) (k : ℤ) : ℝ := if k = 0 then 0 else Real.exp ((2 * (k.natAbs : ℝ) - 1) * e)

lemma oddPow_succ (e : ℝ) (n : ℕ) :
    oddPow e ((n + 1 : ℕ) : ℤ) = Real.exp e * Real.exp (2 * e) ^ n := by
  unfold oddPow
  rw [if_neg (Int.natCast_ne_zero.mpr (Nat.succ_ne_zero n)), Int.natAbs_natCast,
    ← Real.exp_nat_mul, ← Real.exp_add]
  congr 1; push_cast; ring

lemma oddPow_neg_succ (e : ℝ) (n : ℕ) :
    oddPow e (-((n : ℤ) + 1)) = Real.exp e * Real.exp (2 * e) ^ n := by
  have h : -((n : ℤ) + 1) = -(((n + 1 : ℕ) : ℤ)) := by push_cast; ring
  rw [h, ← oddPow_succ]
  unfold oddPow
  simp only [Int.natAbs_neg, neg_eq_zero]

/-- The odd powers sum to `2q/(1 − q²)`. -/
lemma tsum_odd_powers {e : ℝ} (he : e < 0) :
    HasSum (oddPow e) (2 * (Real.exp e / (1 - Real.exp (2 * e)))) := by
  have hq2lt : Real.exp (2 * e) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeo : HasSum (fun n : ℕ => Real.exp e * Real.exp (2 * e) ^ n)
      (Real.exp e * (1 - Real.exp (2 * e))⁻¹) :=
    (hasSum_geometric_of_lt_one (Real.exp_pos _).le hq2lt).mul_left _
  have h1 : HasSum (fun n : ℕ => oddPow e ((n + 1 : ℕ) : ℤ))
      (Real.exp e * (1 - Real.exp (2 * e))⁻¹ - ∑ i ∈ Finset.range 1, oddPow e (i : ℤ)) := by
    rw [Finset.sum_range_one, show oddPow e ((0 : ℕ) : ℤ) = 0 by simp [oddPow], sub_zero]
    rw [show (fun n : ℕ => oddPow e ((n + 1 : ℕ) : ℤ))
        = fun n => Real.exp e * Real.exp (2 * e) ^ n from funext (oddPow_succ e)]
    exact hgeo
  have hpos : HasSum (fun n : ℕ => oddPow e (n : ℤ)) (Real.exp e * (1 - Real.exp (2 * e))⁻¹) :=
    (hasSum_nat_add_iff' (f := fun n : ℕ => oddPow e (n : ℤ)) 1).mp h1
  have hneg : HasSum (fun n : ℕ => oddPow e (-((n : ℤ) + 1)))
      (Real.exp e * (1 - Real.exp (2 * e))⁻¹) := by
    rw [show (fun n : ℕ => oddPow e (-((n : ℤ) + 1)))
        = fun n => Real.exp e * Real.exp (2 * e) ^ n from funext (oddPow_neg_succ e)]
    exact hgeo
  have := hpos.of_nat_of_neg_add_one hneg
  rw [show 2 * (Real.exp e / (1 - Real.exp (2 * e)))
      = Real.exp e * (1 - Real.exp (2 * e))⁻¹ + Real.exp e * (1 - Real.exp (2 * e))⁻¹ by
    rw [div_eq_mul_inv]; ring]
  exact this

/-- **For `ϖ ≤ C(arsinh(1/η))`, `ε_S(ϖ) ≤ η`.** -/
theorem eps_le_of_le_stepC_arsinh {S h η : ℝ} (hS : 0 < S) (hh : 0 < h) (hη : 0 < η)
    (hle : h ≤ stepC S (Real.arsinh (1 / η))) : eps S h ≤ η := by
  set ℓ := Real.arsinh (1 / η) with hℓ
  have hℓ0 : 0 < ℓ := Real.arsinh_pos_iff.mpr (by positivity)
  set e := firstExponent S h with he
  have he1 : e ≤ -ℓ := firstExponent_le_of_le_stepC hS hh hℓ0.le hle
  have he0 : e < 0 := by linarith
  have hsum := tsum_odd_powers he0
  have hle' : eps S h ≤ 2 * (Real.exp e / (1 - Real.exp (2 * e))) := by
    unfold eps
    refine hasSum_le (fun k => ?_) (summable_dualBound S h hS hh).hasSum hsum
    unfold oddPow
    by_cases hk : k = 0
    · rw [if_pos hk]; unfold dualBound; rw [if_pos hk]
    · rw [if_neg hk]; exact dualBound_le_odd_power hh k hk
  -- `2q/(1 − q²)` increases with `q = e^e ≤ e^{−ℓ}`, and equals `1/sinh ℓ = η` at `q = e^{−ℓ}`
  set q := Real.exp e with hq
  set p := Real.exp (-ℓ) with hp
  have hq0 : 0 < q := Real.exp_pos _
  have hqp : q ≤ p := Real.exp_le_exp.mpr he1
  have hp1 : p < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hq2 : Real.exp (2 * e) = q ^ 2 := by rw [hq, ← Real.exp_nat_mul]; push_cast; ring_nf
  rw [hq2] at hle'
  have hsinh : Real.sinh ℓ = 1 / η := by rw [hℓ, Real.sinh_arsinh]
  have hsinh' : Real.sinh ℓ = (1 / p - p) / 2 := by
    rw [Real.sinh_eq, hp, Real.exp_neg, one_div, inv_inv]
  have hpη : 2 * p = η * (1 - p ^ 2) := by
    have hp0 : 0 < p := Real.exp_pos _
    have h0 := hsinh.symm.trans hsinh'
    have h1 : η * ((1 / p - p) / 2) = 1 := by rw [← h0]; field_simp
    have h2 : η * (1 - p ^ 2) = η * (1 / p - p) * p := by field_simp
    nlinarith [h1, h2]
  have hmono : 2 * (q / (1 - q ^ 2)) ≤ 2 * (p / (1 - p ^ 2)) := by
    have hq1 : q ^ 2 < 1 := by nlinarith
    have hp1' : p ^ 2 < 1 := by nlinarith [Real.exp_pos (-ℓ)]
    rw [mul_le_mul_iff_of_pos_left (by norm_num : (0 : ℝ) < 2),
      div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith [mul_le_mul hqp hqp hq0.le (by linarith)]
  have hval : 2 * (p / (1 - p ^ 2)) = η := by
    have hp1' : p ^ 2 < 1 := by nlinarith [Real.exp_pos (-ℓ)]
    have : p / (1 - p ^ 2) = η / 2 := by
      rw [div_eq_iff (by linarith)]; linarith [hpη]
    rw [this]; ring
  linarith

/-- **For `ϖ > C(log(2/η))`, `ε_S(ϖ) > η`.** -/
theorem lt_eps_of_stepC_log_lt {S h η : ℝ} (hS : 0 < S) (hη : 0 < η) (hη2 : η < 2)
    (hlt : stepC S (Real.log (2 / η)) < h) : η < eps S h := by
  have hℓ0 : 0 ≤ Real.log (2 / η) := Real.log_nonneg (by rw [le_div_iff₀ hη]; linarith)
  have hh : 0 < h := (stepC_pos hS hℓ0).trans hlt
  have he := lt_firstExponent_of_stepC_lt hS hℓ0 hlt
  have h2 := two_exp_first_le_eps hS hh
  have h3 : Real.exp (-Real.log (2 / η)) < Real.exp (firstExponent S h) := Real.exp_lt_exp.mpr he
  rw [Real.exp_neg, Real.exp_log (by positivity), inv_div] at h3
  linarith

/-- **Theorem A: the bracket of the step.** For `S > 0` and `0 < η < 2`,
`C(arsinh(1/η)) ≤ ϖ(S) ≤ C(log(2/η))`, and `ϖ(S) < πS²`. -/
theorem step_bracket {S η : ℝ} (hS : 0 < S) (hη : 0 < η) (hη2 : η < 2) :
    stepC S (Real.arsinh (1 / η)) ≤ step S η ∧ step S η ≤ stepC S (Real.log (2 / η)) ∧
      step S η < Real.pi * S ^ 2 := by
  have hℓ0 : 0 < Real.arsinh (1 / η) := Real.arsinh_pos_iff.mpr (by positivity)
  have hL0 : 0 < Real.log (2 / η) := Real.log_pos (by rw [lt_div_iff₀ hη]; linarith)
  set A := {h : ℝ | 0 < h ∧ eps S h ≤ η} with hA
  have hupper : ∀ h ∈ A, h ≤ stepC S (Real.log (2 / η)) := fun h hh => by
    by_contra hc
    exact absurd hh.2 (not_le.mpr (lt_eps_of_stepC_log_lt hS hη hη2 (not_le.mp hc)))
  have hmem : stepC S (Real.arsinh (1 / η)) ∈ A :=
    ⟨stepC_pos hS hℓ0.le, eps_le_of_le_stepC_arsinh hS (stepC_pos hS hℓ0.le) hη le_rfl⟩
  have hbdd : BddAbove A := ⟨_, hupper⟩
  refine ⟨le_csSup hbdd hmem, csSup_le ⟨_, hmem⟩ hupper, ?_⟩
  refine lt_of_le_of_lt (csSup_le ⟨_, hmem⟩ hupper) ?_
  unfold stepC
  have hs : 1 < Real.sqrt (1 + 4 * S ^ 2 * Real.log (2 / η)) := by
    have := Real.sqrt_lt_sqrt (by norm_num)
      (show (1 : ℝ) < 1 + 4 * S ^ 2 * Real.log (2 / η) by nlinarith [sq_pos_of_pos hS])
    rwa [Real.sqrt_one] at this
  rw [div_lt_iff₀ (by linarith)]
  nlinarith [mul_pos (mul_pos Real.pi_pos (sq_pos_of_pos hS)) (sub_pos.mpr hs)]


end Topimatic.PresenceLattice
