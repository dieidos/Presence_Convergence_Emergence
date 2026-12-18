/- Principal attachment: T16; location: Proof.
Used by the 33 anchors: none; support of T16, imported by its link T16_47_Link (not a proved step of the path). -/
import Proof.«2_Emergence».T16_11_WidthRoot
import Proof.«2_Emergence».T16_07_ArchimedeanConstant
import Proof.«2_Emergence».T16_02_HalfNotchBound
import Proof.«1_Framework».T01_10_Equivalences

/-!
# The height of the notch ½ at `S₁ = 1`: `H(1) ≤ 10¹⁸`

`HalfNotchBound.Hhalf 1 = exp(2·A(1))`, `A(1) = C_ψ + log π + 2B(1) + 4√π`, is the height above which the notch ½
holds with the variable index (`HalfNotch.empty_palm`, `HandChain.empty_palm_all`). This file proves
`Hhalf 1 ≤ 10¹⁸` in Lean, with no hypothesis.

* `primeB_one_le`: `B(1) ≤ 3.1752` (the true value is `2.8098`). Route: `B(1) ≤ B̄(64)` with `ψ̲ = 0`
  (`EmergenceAlign.primeB_le_Bbar`, `θ_64 = (7/4) log 4` from `psi_le_thetaX`); the head
  `Σ_{n ≤ 64} Λ(n) n^{-1/2} e^{-log² n/4}` bounded term by term (`head_le`: the 27 prime powers, `log p`
  enclosed by `p^a ≤ 2^b`, `e^x` from below by `e^j · Σ_{i ≤ 5} r^i/i!`); the tail `∫_{log 64}^∞ e^{u/2 − u²/4}`
  bounded by the tangent of `u/2 − u²/4` (`tail_bound`).
* `Ahalf_one_le`: `A(1) ≤ 20.13`, with `a_ψ = γ + π/2 + 3 log 2` (`EmergenceLink.aPsi_closed`).
* `Hhalf_one_le`: `H(1) ≤ 10¹⁸` (in fact `log₁₀ H(1) ≤ 17.49` by this route; an interval certificate
  computed outside Lean gives `16.742`).
* `empty_palm_1e18`: the notch ½ above `10¹⁸`, for every `Spectrum`, with no hypothesis.

No `sorry`, no `axiom`, no `native_decide`.
-/

open Topimatic Real MeasureTheory

noncomputable section

namespace Topimatic.HeightOne

/-! ## Elementary bounds -/

lemma log_two_lo : (0.6931471803 : ℝ) ≤ Real.log ((2 : ℕ) : ℝ) := by
  rw [Nat.cast_ofNat]; exact Real.log_two_gt_d9.le

lemma log_two_hi : Real.log ((2 : ℕ) : ℝ) ≤ 0.6931471808 := by
  rw [Nat.cast_ofNat]; exact Real.log_two_lt_d9.le

/-- `p^a ≤ 2^b` gives `log p ≤ (b/a) log 2`. -/
lemma log_le_of_pow {p a b : ℕ} (ha : 0 < a) (h : p ^ a ≤ 2 ^ b) :
    Real.log (p : ℝ) ≤ (b : ℝ) / a * 0.6931471808 := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp only [Nat.cast_zero, Real.log_zero]; positivity
  have h1 : (a : ℝ) * Real.log p ≤ b * Real.log 2 := by
    rw [← Real.log_pow, ← Real.log_pow]
    apply Real.log_le_log (by positivity)
    exact_mod_cast h
  have h2 := Real.log_two_lt_d9
  have h3 : (b : ℝ) * Real.log 2 ≤ b * 0.6931471808 :=
    mul_le_mul_of_nonneg_left h2.le (Nat.cast_nonneg b)
  rw [div_mul_eq_mul_div, le_div_iff₀ ha']
  linarith

/-- `2^b ≤ p^a` gives `(b/a) log 2 ≤ log p`. -/
lemma log_ge_of_pow {p a b : ℕ} (ha : 0 < a) (h : 2 ^ b ≤ p ^ a) :
    (b : ℝ) / a * 0.6931471803 ≤ Real.log (p : ℝ) := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have h1 : (b : ℝ) * Real.log 2 ≤ a * Real.log p := by
    rw [← Real.log_pow, ← Real.log_pow]
    apply Real.log_le_log (by positivity)
    exact_mod_cast h
  have h2 := Real.log_two_gt_d9
  have h3 : (b : ℝ) * 0.6931471803 ≤ b * Real.log 2 :=
    mul_le_mul_of_nonneg_left h2.le (Nat.cast_nonneg b)
  rw [div_mul_eq_mul_div, div_le_iff₀ ha']
  linarith

/-- `e^x` from below: `e^j · Σ_{i ≤ 5} r^i/i! ≤ e^x` for `j + r ≤ x`, `r ≥ 0`. -/
lemma exp_ge {j : ℕ} {r R x : ℝ} (hr : 0 ≤ r) (hx : (j : ℝ) + r ≤ x)
    (hR : R ≤ 2.7182818283 ^ j * (1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24 + r ^ 5 / 120)) :
    R ≤ Real.exp x := by
  have hpoly : 1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24 + r ^ 5 / 120 ≤ Real.exp r := by
    have := Real.sum_le_exp_of_nonneg hr 6
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at this
    norm_num at this
    linarith
  have he : (2.7182818283 : ℝ) ^ j ≤ Real.exp 1 ^ j :=
    pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le j
  have hej : Real.exp ((j : ℝ) + r) = Real.exp 1 ^ j * Real.exp r := by
    rw [Real.exp_add, ← Real.exp_nat_mul, mul_one]
  have hp0 : 0 ≤ 1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24 + r ^ 5 / 120 := by positivity
  calc R ≤ 2.7182818283 ^ j * (1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24 + r ^ 5 / 120) := hR
    _ ≤ Real.exp 1 ^ j * Real.exp r := mul_le_mul he hpoly hp0 (by positivity)
    _ = Real.exp ((j : ℝ) + r) := hej.symm
    _ ≤ Real.exp x := Real.exp_le_exp.mpr hx

/-- Two distinct primes dividing `n`: `n` is not a prime power. -/
lemma not_ppow {n p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hpn : p ∣ n) (hqn : q ∣ n) :
    ¬ IsPrimePow n := by
  rw [isPrimePow_iff_unique_prime_dvd]
  rintro ⟨r, -, huniq⟩
  exact hpq ((huniq p ⟨hp, hpn⟩).trans (huniq q ⟨hq, hqn⟩).symm)

/-- A term with `Λ(n) = 0` vanishes. -/
lemma term_zero {n : ℕ} (h : ¬ IsPrimePow n) : primeTerm 1 0 n = 0 := by
  unfold primeTerm
  rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr h]
  simp

/-- **One term of `B(1)`, from above.** For `n = p^k`: `Λ(n) n^{-1/2} e^{-log² n/4} ≤ ℓ⁺/(s·R)`, from
`ℓ⁻ ≤ log p ≤ ℓ⁺`, `s ≤ √n` and `R ≤ e^{(kℓ⁻)²/4}`. -/
lemma term_le {n p k j : ℕ} {llo lhi s r R : ℝ} (hn : n = p ^ k) (hp : p.Prime) (hk : k ≠ 0)
    (hlo : llo ≤ Real.log p) (hhi : Real.log p ≤ lhi) (hllo : 0 ≤ llo) (hs0 : 0 < s)
    (hs : s ^ 2 ≤ (p : ℝ) ^ k) (hr : 0 ≤ r) (hx : (j : ℝ) + r ≤ ((k : ℝ) * llo) ^ 2 / 4)
    (hR0 : 0 < R) (hR : R ≤ 2.7182818283 ^ j * (1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24 + r ^ 5 / 120)) :
    primeTerm 1 0 n ≤ lhi / (s * R) := by
  subst hn
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hlogp : 0 ≤ Real.log p := (Real.log_pos hp1).le
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  unfold primeTerm
  rw [ArithmeticFunction.vonMangoldt_apply_pow hk, ArithmeticFunction.vonMangoldt_apply_prime hp]
  push_cast
  rw [Real.log_pow, zero_mul, Real.cos_zero, mul_one, one_pow, one_mul]
  have hsq : s ≤ Real.sqrt ((p : ℝ) ^ k) := (Real.le_sqrt hs0.le (by positivity)).mpr hs
  have hX : ((k : ℝ) * llo) ^ 2 / 4 ≤ ((k : ℝ) * Real.log p) ^ 2 / 4 := by
    have := pow_le_pow_left₀ (mul_nonneg hk0 hllo) (mul_le_mul_of_nonneg_left hlo hk0) 2
    linarith
  have hRe : R ≤ Real.exp (((k : ℝ) * Real.log p) ^ 2 / 4) := exp_ge hr (hx.trans hX) hR
  have hE : Real.exp (-(((k : ℝ) * Real.log p) ^ 2) / 4) ≤ R⁻¹ := by
    rw [neg_div, Real.exp_neg]
    exact inv_anti₀ hR0 hRe
  have hlhi : 0 ≤ lhi := hlogp.trans hhi
  calc Real.log p / Real.sqrt ((p : ℝ) ^ k) * Real.exp (-(((k : ℝ) * Real.log p) ^ 2) / 4)
      ≤ lhi / s * R⁻¹ :=
        mul_le_mul (div_le_div₀ hlhi hhi hs0 hsq) hE (Real.exp_pos _).le (by positivity)
    _ = lhi / (s * R) := by field_simp

/-! ## The head of `B(1)` -/

/-- **The head**: `Σ_{n ≤ 64} Λ(n) n^{-1/2} e^{-log² n/4} ≤ 2.755169` (true value `2.7520`). -/
theorem head_le : ∑ n ∈ Finset.range (64 + 1), primeTerm 1 0 n ≤ 2.755169 := by
  have h0 : primeTerm 1 0 0 ≤ 0 := (term_zero not_isPrimePow_zero).le
  have h1 : primeTerm 1 0 1 ≤ 0 := (term_zero not_isPrimePow_one).le
  have h2 : primeTerm 1 0 2 ≤ 0.43467 :=
    (term_le (n := 2) (p := 2) (k := 1) (j := 0) (s := 1.4142) (r := 0.1201) (R := 1.1276)
      (by norm_num) (by norm_num) (by norm_num) log_two_lo
      log_two_hi
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans
      (by norm_num)
  have h3 : primeTerm 1 0 3 ≤ 0.469757 :=
    (term_le (n := 3) (p := 3) (k := 1) (j := 0) (s := 1.732) (r := 0.3011) (R := 1.35134)
      (by norm_num) (by norm_num) (by norm_num) (log_ge_of_pow (p := 3) (a := 12) (b := 19) (by norm_num) (by norm_num))
      (log_le_of_pow (p := 3) (a := 29) (b := 46) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans
      (by norm_num)
  have h4 : primeTerm 1 0 4 ≤ 0.214371 :=
    (term_le (n := 4) (p := 2) (k := 2) (j := 0) (s := 2) (r := 0.4804) (R := 1.6167)
      (by norm_num) (by norm_num) (by norm_num) log_two_lo
      log_two_hi
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans
      (by norm_num)
  have h5 : primeTerm 1 0 5 ≤ 0.376943 :=
    (term_le (n := 5) (p := 5) (k := 1) (j := 0) (s := 2.236) (r := 0.6472) (R := 1.91007)
      (by norm_num) (by norm_num) (by norm_num) (log_ge_of_pow (p := 5) (a := 28) (b := 65) (by norm_num) (by norm_num))
      (log_le_of_pow (p := 5) (a := 31) (b := 72) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans
      (by norm_num)
  have h6 : primeTerm 1 0 6 ≤ 0 := (term_zero (not_ppow (p := 2) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h7 : primeTerm 1 0 7 ≤ 0.285751 :=
    (term_le (n := 7) (p := 7) (k := 1) (j := 0) (s := 2.6457) (r := 0.946) (R := 2.57423)
      (by norm_num) (by norm_num) (by norm_num) (log_ge_of_pow (p := 7) (a := 31) (b := 87) (by norm_num) (by norm_num))
      (log_le_of_pow (p := 7) (a := 26) (b := 73) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans
      (by norm_num)
  have h8 : primeTerm 1 0 8 ≤ 0.083141 :=
    (term_le (n := 8) (p := 2) (k := 3) (j := 1) (s := 2.8284) (r := 0.081) (R := 2.94762)
      (by norm_num) (by norm_num) (by norm_num) log_two_lo
      log_two_hi
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans
      (by norm_num)
  have h9 : primeTerm 1 0 9 ≤ 0.109901 :=
    (term_le (n := 9) (p := 3) (k := 2) (j := 1) (s := 3) (r := 0.2044) (R := 3.33475)
      (by norm_num) (by norm_num) (by norm_num) (log_ge_of_pow (p := 3) (a := 12) (b := 19) (by norm_num) (by norm_num))
      (log_le_of_pow (p := 3) (a := 29) (b := 46) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans
      (by norm_num)
  have h10 : primeTerm 1 0 10 ≤ 0 := (term_zero (not_ppow (p := 2) (q := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h11 : primeTerm 1 0 11 ≤ 0.171902 :=
    (term_le (n := 11) (p := 11) (k := 1) (j := 1) (s := 3.3166) (r := 0.4365) (R := 4.20592)
      (by norm_num) (by norm_num) (by norm_num) (log_ge_of_pow (p := 11) (a := 24) (b := 83) (by norm_num) (by norm_num))
      (log_le_of_pow (p := 11) (a := 37) (b := 128) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans
      (by norm_num)
  have h12 : primeTerm 1 0 12 ≤ 0 := (term_zero (not_ppow (p := 2) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h13 : primeTerm 1 0 13 ≤ 0.137498 :=
    (term_le (n := 13) (p := 13) (k := 1) (j := 1) (s := 3.6055) (r := 0.6443) (R := 5.17708)
      (by norm_num) (by norm_num) (by norm_num) (log_ge_of_pow (p := 13) (a := 10) (b := 37) (by norm_num) (by norm_num))
      (log_le_of_pow (p := 13) (a := 37) (b := 137) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans
      (by norm_num)
  have h14 : primeTerm 1 0 14 ≤ 0 := (term_zero (not_ppow (p := 2) (q := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h15 : primeTerm 1 0 15 ≤ 0 := (term_zero (not_ppow (p := 3) (q := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h16 : primeTerm 1 0 16 ≤ 0.02537 :=
    (term_le (n := 16) (p := 2) (k := 4) (j := 1) (s := 4) (r := 0.9218) (R := 6.83058)
      (by norm_num) (by norm_num) (by norm_num) log_two_lo
      log_two_hi
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans
      (by norm_num)
  have h17 : primeTerm 1 0 17 ≤ 0.09244 :=
    (term_le (n := 17) (p := 17) (k := 1) (j := 2) (s := 4.1231) (r := 0.0062) (R := 7.43501)
      (by norm_num) (by norm_num) (by norm_num) (log_ge_of_pow (p := 17) (a := 23) (b := 94) (by norm_num) (by norm_num))
      (log_le_of_pow (p := 17) (a := 34) (b := 139) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans
      (by norm_num)
  have h18 : primeTerm 1 0 18 ≤ 0 := (term_zero (not_ppow (p := 2) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h19 : primeTerm 1 0 19 ≤ 0.07774 :=
    (term_le (n := 19) (p := 19) (k := 1) (j := 2) (s := 4.3588) (r := 0.1626) (R := 8.69371)
      (by norm_num) (by norm_num) (by norm_num) (log_ge_of_pow (p := 19) (a := 37) (b := 157) (by norm_num) (by norm_num))
      (log_le_of_pow (p := 19) (a := 4) (b := 17) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans
      (by norm_num)
  have h20 : primeTerm 1 0 20 ≤ 0 := (term_zero (not_ppow (p := 2) (q := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h21 : primeTerm 1 0 21 ≤ 0 := (term_zero (not_ppow (p := 3) (q := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h22 : primeTerm 1 0 22 ≤ 0 := (term_zero (not_ppow (p := 2) (q := 11) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h23 : primeTerm 1 0 23 ≤ 0.056097 :=
    (term_le (n := 23) (p := 23) (k := 1) (j := 2) (s := 4.7958) (r := 0.4558) (R := 11.65565)
      (by norm_num) (by norm_num) (by norm_num) (log_ge_of_pow (p := 23) (a := 23) (b := 104) (by norm_num) (by norm_num))
      (log_le_of_pow (p := 23) (a := 21) (b := 95) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans
      (by norm_num)
  have h24 : primeTerm 1 0 24 ≤ 0 := (term_zero (not_ppow (p := 2) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h25 : primeTerm 1 0 25 ≤ 0.024178 :=
    (term_le (n := 25) (p := 5) (k := 2) (j := 2) (s := 5) (r := 0.5891) (R := 13.31731)
      (by norm_num) (by norm_num) (by norm_num) (log_ge_of_pow (p := 5) (a := 28) (b := 65) (by norm_num) (by norm_num))
      (log_le_of_pow (p := 5) (a := 31) (b := 72) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans
      (by norm_num)
  have h26 : primeTerm 1 0 26 ≤ 0 := (term_zero (not_ppow (p := 2) (q := 13) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h27 : primeTerm 1 0 27 ≤ 0.014081 :=
    (term_le (n := 27) (p := 3) (k := 3) (j := 2) (s := 5.1961) (r := 0.71) (R := 15.02781)
      (by norm_num) (by norm_num) (by norm_num) (log_ge_of_pow (p := 3) (a := 12) (b := 19) (by norm_num) (by norm_num))
      (log_le_of_pow (p := 3) (a := 29) (b := 46) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans
      (by norm_num)
  have h28 : primeTerm 1 0 28 ≤ 0 := (term_zero (not_ppow (p := 2) (q := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h29 : primeTerm 1 0 29 ≤ 0.036801 :=
    (term_le (n := 29) (p := 29) (k := 1) (j := 2) (s := 5.3851) (r := 0.8336) (R := 17.00267)
      (by norm_num) (by norm_num) (by norm_num) (log_ge_of_pow (p := 29) (a := 7) (b := 34) (by norm_num) (by norm_num))
      (log_le_of_pow (p := 29) (a := 36) (b := 175) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans
      (by norm_num)
  have h30 : primeTerm 1 0 30 ≤ 0 := (term_zero (not_ppow (p := 2) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h31 : primeTerm 1 0 31 ≤ 0.032431 :=
    (term_le (n := 31) (p := 31) (k := 1) (j := 2) (s := 5.5677) (r := 0.9459) (R := 19.0193)
      (by norm_num) (by norm_num) (by norm_num) (log_ge_of_pow (p := 31) (a := 21) (b := 104) (by norm_num) (by norm_num))
      (log_le_of_pow (p := 31) (a := 22) (b := 109) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans
      (by norm_num)
  have h32 : primeTerm 1 0 32 ≤ 0.006084 :=
    (term_le (n := 32) (p := 2) (k := 5) (j := 3) (s := 5.6568) (r := 0.0028) (R := 20.14185)
      (by norm_num) (by norm_num) (by norm_num) log_two_lo
      log_two_hi
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans
      (by norm_num)
  have h33 : primeTerm 1 0 33 ≤ 0 := (term_zero (not_ppow (p := 3) (q := 11) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h34 : primeTerm 1 0 34 ≤ 0 := (term_zero (not_ppow (p := 2) (q := 17) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h35 : primeTerm 1 0 35 ≤ 0 := (term_zero (not_ppow (p := 5) (q := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h36 : primeTerm 1 0 36 ≤ 0 := (term_zero (not_ppow (p := 2) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h37 : primeTerm 1 0 37 ≤ 0.022835 :=
    (term_le (n := 37) (p := 37) (k := 1) (j := 3) (s := 6.0827) (r := 0.2582) (R := 26.00268)
      (by norm_num) (by norm_num) (by norm_num) (log_ge_of_pow (p := 37) (a := 24) (b := 125) (by norm_num) (by norm_num))
      (log_le_of_pow (p := 37) (a := 19) (b := 99) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans
      (by norm_num)
  have h38 : primeTerm 1 0 38 ≤ 0 := (term_zero (not_ppow (p := 2) (q := 19) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h39 : primeTerm 1 0 39 ≤ 0 := (term_zero (not_ppow (p := 3) (q := 13) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h40 : primeTerm 1 0 40 ≤ 0 := (term_zero (not_ppow (p := 2) (q := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h41 : primeTerm 1 0 41 ≤ 0.01847 :=
    (term_le (n := 41) (p := 41) (k := 1) (j := 3) (s := 6.4031) (r := 0.4471) (R := 31.40893)
      (by norm_num) (by norm_num) (by norm_num) (log_ge_of_pow (p := 41) (a := 14) (b := 75) (by norm_num) (by norm_num))
      (log_le_of_pow (p := 41) (a := 39) (b := 209) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans
      (by norm_num)
  have h42 : primeTerm 1 0 42 ≤ 0 := (term_zero (not_ppow (p := 2) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h43 : primeTerm 1 0 43 ≤ 0.016733 :=
    (term_le (n := 43) (p := 43) (k := 1) (j := 3) (s := 6.5574) (r := 0.535) (R := 34.2943)
      (by norm_num) (by norm_num) (by norm_num) (log_ge_of_pow (p := 43) (a := 40) (b := 217) (by norm_num) (by norm_num))
      (log_le_of_pow (p := 43) (a := 7) (b := 38) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans
      (by norm_num)
  have h44 : primeTerm 1 0 44 ≤ 0 := (term_zero (not_ppow (p := 2) (q := 11) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h45 : primeTerm 1 0 45 ≤ 0 := (term_zero (not_ppow (p := 3) (q := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h46 : primeTerm 1 0 46 ≤ 0 := (term_zero (not_ppow (p := 2) (q := 23) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h47 : primeTerm 1 0 47 ≤ 0.013845 :=
    (term_le (n := 47) (p := 47) (k := 1) (j := 3) (s := 6.8556) (r := 0.7032) (R := 40.57319)
      (by norm_num) (by norm_num) (by norm_num) (log_ge_of_pow (p := 47) (a := 38) (b := 211) (by norm_num) (by norm_num))
      (log_le_of_pow (p := 47) (a := 9) (b := 50) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans
      (by norm_num)
  have h48 : primeTerm 1 0 48 ≤ 0 := (term_zero (not_ppow (p := 2) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h49 : primeTerm 1 0 49 ≤ 0.006321 :=
    (term_le (n := 49) (p := 7) (k := 2) (j := 3) (s := 7) (r := 0.7841) (R := 43.98876)
      (by norm_num) (by norm_num) (by norm_num) (log_ge_of_pow (p := 7) (a := 31) (b := 87) (by norm_num) (by norm_num))
      (log_le_of_pow (p := 7) (a := 26) (b := 73) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans
      (by norm_num)
  have h50 : primeTerm 1 0 50 ≤ 0 := (term_zero (not_ppow (p := 2) (q := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h51 : primeTerm 1 0 51 ≤ 0 := (term_zero (not_ppow (p := 3) (q := 17) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h52 : primeTerm 1 0 52 ≤ 0 := (term_zero (not_ppow (p := 2) (q := 13) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h53 : primeTerm 1 0 53 ≤ 0.010616 :=
    (term_le (n := 53) (p := 53) (k := 1) (j := 3) (s := 7.2801) (r := 0.9399) (R := 51.3913)
      (by norm_num) (by norm_num) (by norm_num) (log_ge_of_pow (p := 53) (a := 11) (b := 63) (by norm_num) (by norm_num))
      (log_le_of_pow (p := 53) (a := 37) (b := 212) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans
      (by norm_num)
  have h54 : primeTerm 1 0 54 ≤ 0 := (term_zero (not_ppow (p := 2) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h55 : primeTerm 1 0 55 ≤ 0 := (term_zero (not_ppow (p := 5) (q := 11) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h56 : primeTerm 1 0 56 ≤ 0 := (term_zero (not_ppow (p := 2) (q := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h57 : primeTerm 1 0 57 ≤ 0 := (term_zero (not_ppow (p := 3) (q := 19) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h58 : primeTerm 1 0 58 ≤ 0 := (term_zero (not_ppow (p := 2) (q := 29) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h59 : primeTerm 1 0 59 ≤ 0.008321 :=
    (term_le (n := 59) (p := 59) (k := 1) (j := 4) (s := 7.6811) (r := 0.1561) (R := 63.82212)
      (by norm_num) (by norm_num) (by norm_num) (log_ge_of_pow (p := 59) (a := 17) (b := 100) (by norm_num) (by norm_num))
      (log_le_of_pow (p := 59) (a := 26) (b := 153) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans
      (by norm_num)
  have h60 : primeTerm 1 0 60 ≤ 0 := (term_zero (not_ppow (p := 2) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h61 : primeTerm 1 0 61 ≤ 0.007724 :=
    (term_le (n := 61) (p := 61) (k := 1) (j := 4) (s := 7.8102) (r := 0.2217) (R := 68.14923)
      (by norm_num) (by norm_num) (by norm_num) (log_ge_of_pow (p := 61) (a := 14) (b := 83) (by norm_num) (by norm_num))
      (log_le_of_pow (p := 61) (a := 29) (b := 172) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans
      (by norm_num)
  have h62 : primeTerm 1 0 62 ≤ 0 := (term_zero (not_ppow (p := 2) (q := 31) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h63 : primeTerm 1 0 63 ≤ 0 := (term_zero (not_ppow (p := 3) (q := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h64 : primeTerm 1 0 64 ≤ 0.001148 :=
    (term_le (n := 64) (p := 2) (k := 6) (j := 4) (s := 8) (r := 0.324) (R := 75.48989)
      (by norm_num) (by norm_num) (by norm_num) log_two_lo
      log_two_hi
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans
      (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  linarith [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54, h55, h56, h57, h58, h59, h60, h61, h62, h63, h64]

/-! ## The tail and the assembly -/

/-- **The tail**, by the tangent of `u/2 − u²/4` at `a`: `∫_a^∞ e^{u/2 − u²/4} du ≤ 2e^{a/2 − a²/4}/(a − 1)`. -/
lemma tail_bound {a : ℝ} (ha : 1 < a)
    (hint : IntegrableOn (fun u : ℝ => Real.exp (u / 2 - 1 ^ 2 * u ^ 2 / 4)) (Set.Ioi a)) :
    ∫ u in Set.Ioi a, Real.exp (u / 2 - 1 ^ 2 * u ^ 2 / 4)
      ≤ 2 * Real.exp (a / 2 - a ^ 2 / 4) / (a - 1) := by
  have hm : -(a - 1) / 2 < 0 := by linarith
  have hg := (integrableOn_exp_mul_Ioi hm a).const_mul (Real.exp (a ^ 2 / 4))
  have hle : ∫ u in Set.Ioi a, Real.exp (u / 2 - 1 ^ 2 * u ^ 2 / 4)
      ≤ ∫ u in Set.Ioi a, Real.exp (a ^ 2 / 4) * Real.exp (-(a - 1) / 2 * u) :=
    setIntegral_mono_on hint hg measurableSet_Ioi (fun u _ => by
      rw [← Real.exp_add, Real.exp_le_exp]
      nlinarith [sq_nonneg (u - a)])
  rw [integral_const_mul, integral_exp_mul_Ioi hm a] at hle
  refine hle.trans (le_of_eq ?_)
  have e : a ^ 2 / 4 + -(a - 1) / 2 * a = a / 2 - a ^ 2 / 4 := by ring
  have ha1 : a - 1 ≠ 0 := by linarith
  rw [← e, Real.exp_add]
  field_simp

lemma log64 : Real.log ((64 : ℕ) : ℝ) = 6 * Real.log 2 := by
  rw [show ((64 : ℕ) : ℝ) = 2 ^ 6 by norm_num, Real.log_pow]; norm_num

lemma sqrt64 : Real.sqrt ((64 : ℕ) : ℝ) = 8 := by
  rw [show ((64 : ℕ) : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- `e^{−9 log² 2} ≤ 1/75.48` (`9 log² 2 ≥ 4.324`). -/
lemma E_le : Real.exp (-(9 * Real.log 2 ^ 2)) ≤ 1 / 75.48 := by
  have hL := Real.log_two_gt_d9
  have hx : ((4 : ℕ) : ℝ) + 0.324 ≤ 9 * Real.log 2 ^ 2 := by
    have : (0.6931471803 : ℝ) ^ 2 ≤ Real.log 2 ^ 2 := pow_le_pow_left₀ (by norm_num) hL.le 2
    norm_num at this ⊢; linarith
  have hR := exp_ge (j := 4) (r := 0.324) (R := 75.48) (by norm_num) hx (by norm_num)
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by norm_num) hR

/-- **`B(1) ≤ 3.1752`**, unconditionally (true value `2.8098`). -/
theorem primeB_one_le : primeB 1 ≤ 3.1752 := by
  have hL := Real.log_two_gt_d9
  have hL' := Real.log_two_lt_d9
  have hexp2 : Real.exp 2 ≤ ((64 : ℕ) : ℝ) := by
    have h := Real.exp_one_lt_d9
    have : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]; norm_num
    nlinarith [Real.exp_pos 1]
  have hB := EmergenceAlign.primeB_le_Bbar (S := 1) (θ := EmergenceAlign.thetaXe 64) (ψ := 0)
    (N := 64) one_pos (by norm_num)
    (fun t ht => EmergenceAlign.psi_le_thetaX hexp2 ht) (Chebyshev.psi_nonneg _)
  unfold EmergenceAlign.Bbar at hB
  have hθ : EmergenceAlign.thetaXe ((64 : ℕ) : ℝ) = 3.5 * Real.log 2 := by
    unfold EmergenceAlign.thetaXe Real.logb
    rw [log64, sqrt64, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    field_simp
    norm_num
  have hf : EmergenceAlign.fX 64 1 = Real.exp (-(9 * Real.log 2 ^ 2)) / 8 := by
    unfold EmergenceAlign.fX
    rw [sqrt64, log64]
    have : -(1 ^ 2 * (6 * Real.log 2) ^ 2) / 4 = -(9 * Real.log 2 ^ 2) := by ring
    rw [this]; ring
  have hT : EmergenceAlign.tailI 64 1 ≤ 16 * Real.exp (-(9 * Real.log 2 ^ 2)) / (6 * Real.log 2 - 1) := by
    unfold EmergenceAlign.tailI
    have h1 : (1 : ℝ) < Real.log ((64 : ℕ) : ℝ) := by rw [log64]; linarith
    refine (tail_bound h1 (EmergenceAlign.tail_integrable 64 one_pos)).trans (le_of_eq ?_)
    rw [log64]
    have e : 6 * Real.log 2 / 2 - (6 * Real.log 2) ^ 2 / 4 = 3 * Real.log 2 + -(9 * Real.log 2 ^ 2) := by
      ring
    rw [e, Real.exp_add, show 3 * Real.log 2 = Real.log (2 ^ 3) by rw [Real.log_pow]; norm_num,
      Real.exp_log (by norm_num)]
    ring
  have hE := E_le
  have hE0 := Real.exp_pos (-(9 * Real.log 2 ^ 2))
  have hden : 3.1588 ≤ 6 * Real.log 2 - 1 := by linarith
  have hT' : EmergenceAlign.tailI 64 1 ≤ 16 * (1 / 75.48) / 3.1588 :=
    hT.trans (div_le_div₀ (by norm_num) (by linarith) (by norm_num) hden)
  have hin : (64 : ℝ) * EmergenceAlign.fX 64 1 + EmergenceAlign.tailI 64 1
      ≤ 8 * (1 / 75.48) + 16 * (1 / 75.48) / 3.1588 := by
    rw [hf]; linarith
  have hθle : EmergenceAlign.thetaXe ((64 : ℕ) : ℝ) ≤ 3.5 * 0.6931471808 := by rw [hθ]; linarith
  have hθ0 : 0 ≤ EmergenceAlign.thetaXe ((64 : ℕ) : ℝ) := by rw [hθ]; linarith
  have hT0 : 0 ≤ EmergenceAlign.tailI 64 1 := by
    unfold EmergenceAlign.tailI
    exact setIntegral_nonneg measurableSet_Ioi (fun u _ => (Real.exp_pos _).le)
  have hprod := mul_le_mul hθle hin (by rw [hf]; positivity) (by norm_num)
  have hhead := head_le
  push_cast at hB hprod
  norm_num at hB hprod hhead ⊢
  linarith

/-- **`A(1) ≤ 20.13`.** -/
theorem Ahalf_one_le : HalfNotchBound.Ahalf 1 ≤ 20.13 := by
  unfold HalfNotchBound.Ahalf HalfNotchBound.Cpsi
  rw [EmergenceLink.aPsi_closed]
  unfold EmergenceBound.closeA
  have hγ := Real.eulerMascheroniConstant_lt_two_thirds
  have hpi := Real.pi_lt_d4
  have hpi0 := Real.pi_pos
  have hL' := Real.log_two_lt_d9
  have hlogpi : Real.log Real.pi ≤ 2 * Real.log 2 + (Real.pi / 4 - 1) := by
    have h4 : Real.log Real.pi = Real.log 4 + Real.log (Real.pi / 4) := by
      rw [← Real.log_mul (by norm_num) (by positivity)]; congr 1; ring
    rw [h4, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    have := Real.log_le_sub_one_of_pos (show 0 < Real.pi / 2 ^ 2 by positivity)
    push_cast; norm_num at this ⊢; linarith
  have hsqrt : Real.sqrt Real.pi ≤ 1.7725 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith⟩
  have hB := primeB_one_le
  rw [div_one]
  linarith

/-- **`H(1) ≤ 10¹⁸`**, in Lean, with no hypothesis: the height of the notch ½ with the variable index. -/
theorem Hhalf_one_le : HalfNotchBound.Hhalf 1 ≤ 10 ^ 18 := by
  unfold HalfNotchBound.Hhalf
  have hA := Ahalf_one_le
  have h10 := log_ge_of_pow (p := 10) (a := 28) (b := 93) (by norm_num) (by norm_num)
  have hpow : (10 : ℝ) ^ 18 = Real.exp (18 * Real.log 10) := by
    rw [show (18 : ℝ) * Real.log 10 = Real.log (10 ^ 18) by rw [Real.log_pow]; norm_num,
      Real.exp_log (by norm_num)]
  rw [hpow, Real.exp_le_exp]
  push_cast at h10
  norm_num at h10
  linarith

/-- **The notch ½ at the height `10¹⁸`, for every `Spectrum`, with no hypothesis**
(`HandChain.empty_palm_all` and `Hhalf_one_le`). -/
theorem empty_palm_1e18 {ι : Type*} (Z : Spectrum ι) :
    HandClosedAt Z.γ HalfNotchThreshold.S0var (10 ^ 18) (1 / 2) := fun c hc S hS =>
  HandChain.empty_palm_all Z c (Hhalf_one_le.trans hc) S hS

end Topimatic.HeightOne

