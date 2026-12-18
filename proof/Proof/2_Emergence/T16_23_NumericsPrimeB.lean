/- Principal attachment: T16; location: Proof.
Used by the 33 anchors: none (outside the closure of the 33 anchors).
Role: support of T16, attached to its link of the schema path; not a proved step of the path. -/
import Proof.«2_Emergence».T16_15_HeightBound

/-! No `sorry`, no `axiom`, no
`native_decide`.

# `B(217/256) ≤ 5.6`, in Lean, with no hypothesis

`B(S) = Σ_n Λ(n) n^{−1/2} e^{−S² log² n/4}` at width `S₀ = 217/256` (value certified with ball
arithmetic outside Lean: `4.0658…`). The route is that of
`HeightOne.primeB_one_le` (T16_15), carried from `S = 1` to `S₀`:

* `B(S₀) ≤ B̄(64)` with `θ = θ_64 = (7/2) log 2` and `ψ̲ = 0` (`EmergenceAlign.primeB_le_Bbar`);
* the head `Σ_{n ≤ 64}` bounded term by term (`termS_le`: `log p` bracketed by `p^a ≤ 2^b`, `√n`
  by a decimal, `e^x` bounded below by its order-5 expansion): `≤ 3.807347`;
* the tail `∫_{log 64}^∞ e^{u/2 − S₀²u²/4} du` bounded by the tangent (`tail_boundS`). -/

open Topimatic Real MeasureTheory

noncomputable section

namespace Topimatic.LambdaTwoNumerics

/-- The width of `Λ₂`, `217/256`. -/
abbrev S₀ : ℝ := 217 / 256

/-- A term with `Λ(n) = 0` vanishes, at every width. -/
lemma termS_zero {S : ℝ} {n : ℕ} (h : ¬ IsPrimePow n) : primeTerm S 0 n = 0 := by
  unfold primeTerm
  rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr h]
  simp

/-- `1 + r + … + r⁵/120 ≤ e^x` for `0 ≤ r ≤ x`. -/
lemma t5_le_exp {r x : ℝ} (hr : 0 ≤ r) (hx : r ≤ x) :
    1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24 + r ^ 5 / 120 ≤ Real.exp x := by
  have hpoly : 1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24 + r ^ 5 / 120 ≤ Real.exp r := by
    have := Real.sum_le_exp_of_nonneg hr 6
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at this
    norm_num at this
    linarith
  exact hpoly.trans (Real.exp_le_exp.mpr hx)

/-- **A term of `B(S₀)`, bounded.** For `n = p^k`: `Λ(n) n^{−1/2} e^{−S₀² log² n/4} ≤ ℓ⁺/(s·T₅(r))`. -/
lemma termS_le {n p k : ℕ} {llo lhi s r : ℝ} (hn : n = p ^ k) (hp : p.Prime) (hk : k ≠ 0)
    (hlo : llo ≤ Real.log p) (hhi : Real.log p ≤ lhi) (hllo : 0 ≤ llo) (hs0 : 0 < s)
    (hs : s ^ 2 ≤ (p : ℝ) ^ k) (hr : 0 ≤ r) (hx : r ≤ (217 / 256 : ℝ) ^ 2 * ((k : ℝ) * llo) ^ 2 / 4) :
    primeTerm S₀ 0 n ≤ lhi / (s * (1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24 + r ^ 5 / 120)) := by
  subst hn
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hlogp : 0 ≤ Real.log p := (Real.log_pos hp1).le
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  unfold primeTerm
  rw [ArithmeticFunction.vonMangoldt_apply_pow hk, ArithmeticFunction.vonMangoldt_apply_prime hp]
  push_cast
  rw [Real.log_pow, zero_mul, Real.cos_zero, mul_one]
  have hsq : s ≤ Real.sqrt ((p : ℝ) ^ k) := (Real.le_sqrt hs0.le (by positivity)).mpr hs
  have hX : (217 / 256 : ℝ) ^ 2 * ((k : ℝ) * llo) ^ 2 / 4
      ≤ S₀ ^ 2 * ((k : ℝ) * Real.log p) ^ 2 / 4 := by
    have := pow_le_pow_left₀ (mul_nonneg hk0 hllo) (mul_le_mul_of_nonneg_left hlo hk0) 2
    have h2 : (0 : ℝ) ≤ (217 / 256 : ℝ) ^ 2 := by positivity
    show (217 / 256 : ℝ) ^ 2 * ((k : ℝ) * llo) ^ 2 / 4
      ≤ (217 / 256 : ℝ) ^ 2 * ((k : ℝ) * Real.log p) ^ 2 / 4
    nlinarith
  set R := 1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24 + r ^ 5 / 120 with hRdef
  have hR0 : 0 < R := by positivity
  have hRe : R ≤ Real.exp (S₀ ^ 2 * ((k : ℝ) * Real.log p) ^ 2 / 4) := t5_le_exp hr (hx.trans hX)
  have hE : Real.exp (-(S₀ ^ 2 * ((k : ℝ) * Real.log p) ^ 2) / 4) ≤ R⁻¹ := by
    rw [neg_div, Real.exp_neg]
    exact inv_anti₀ hR0 hRe
  have hlhi : 0 ≤ lhi := hlogp.trans hhi
  calc Real.log p / Real.sqrt ((p : ℝ) ^ k) * Real.exp (-(S₀ ^ 2 * ((k : ℝ) * Real.log p) ^ 2) / 4)
      ≤ lhi / s * R⁻¹ :=
        mul_le_mul (div_le_div₀ hlhi hhi hs0 hsq) hE (Real.exp_pos _).le (by positivity)
    _ = lhi / (s * R) := by field_simp

/-- **The head**: `Σ_{n ≤ 64} Λ(n) n^{−1/2} e^{−S₀² log² n/4} ≤ 3.807347`. -/
theorem headS_le : ∑ n ∈ Finset.range (64 + 1), primeTerm S₀ 0 n ≤ 3.807347 := by
  have h0 : primeTerm S₀ 0 0 ≤ 0 := (termS_zero not_isPrimePow_zero).le
  have h1 : primeTerm S₀ 0 1 ≤ 0 := (termS_zero not_isPrimePow_one).le
  have h2 : primeTerm S₀ 0 2 ≤ 0.449611 :=
    (termS_le (n := 2) (p := 2) (k := 1) (s := 1.4142) (r := 0.0863)
      (by norm_num) (by norm_num) (by norm_num) HeightOne.log_two_lo
      HeightOne.log_two_hi
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num)
  have h3 : primeTerm S₀ 0 3 ≤ 0.511329 :=
    (termS_le (n := 3) (p := 3) (k := 1) (s := 1.732) (r := 0.2163)
      (by norm_num) (by norm_num) (by norm_num) (HeightOne.log_ge_of_pow (p := 3) (a := 12) (b := 19) (by norm_num) (by norm_num))
      (HeightOne.log_le_of_pow (p := 3) (a := 29) (b := 46) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num)
  have h4 : primeTerm S₀ 0 4 ≤ 0.245403 :=
    (termS_le (n := 4) (p := 2) (k := 2) (s := 2.0) (r := 0.3452)
      (by norm_num) (by norm_num) (by norm_num) HeightOne.log_two_lo
      HeightOne.log_two_hi
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num)
  have h5 : primeTerm S₀ 0 5 ≤ 0.452255 :=
    (termS_le (n := 5) (p := 5) (k := 1) (s := 2.236) (r := 0.465)
      (by norm_num) (by norm_num) (by norm_num) (HeightOne.log_ge_of_pow (p := 5) (a := 28) (b := 65) (by norm_num) (by norm_num))
      (HeightOne.log_le_of_pow (p := 5) (a := 31) (b := 72) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num)
  have h6 : primeTerm S₀ 0 6 ≤ 0 := (termS_zero (HeightOne.not_ppow (p := 2) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h7 : primeTerm S₀ 0 7 ≤ 0.372803 :=
    (termS_le (n := 7) (p := 7) (k := 1) (s := 2.6457) (r := 0.6797)
      (by norm_num) (by norm_num) (by norm_num) (HeightOne.log_ge_of_pow (p := 7) (a := 31) (b := 87) (by norm_num) (by norm_num))
      (HeightOne.log_le_of_pow (p := 7) (a := 26) (b := 73) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num)
  have h8 : primeTerm S₀ 0 8 ≤ 0.112731 :=
    (termS_le (n := 8) (p := 2) (k := 3) (s := 2.8284) (r := 0.7767)
      (by norm_num) (by norm_num) (by norm_num) HeightOne.log_two_lo
      HeightOne.log_two_hi
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num)
  have h9 : primeTerm S₀ 0 9 ≤ 0.154295 :=
    (termS_le (n := 9) (p := 3) (k := 2) (s := 3.0) (r := 0.8654)
      (by norm_num) (by norm_num) (by norm_num) (HeightOne.log_ge_of_pow (p := 3) (a := 12) (b := 19) (by norm_num) (by norm_num))
      (HeightOne.log_le_of_pow (p := 3) (a := 29) (b := 46) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num)
  have h10 : primeTerm S₀ 0 10 ≤ 0 := (termS_zero (HeightOne.not_ppow (p := 2) (q := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h11 : primeTerm S₀ 0 11 ≤ 0.257732 :=
    (termS_le (n := 11) (p := 11) (k := 1) (s := 3.3166) (r := 1.0322)
      (by norm_num) (by norm_num) (by norm_num) (HeightOne.log_ge_of_pow (p := 11) (a := 24) (b := 83) (by norm_num) (by norm_num))
      (HeightOne.log_le_of_pow (p := 11) (a := 37) (b := 128) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num)
  have h12 : primeTerm S₀ 0 12 ≤ 0 := (termS_zero (HeightOne.not_ppow (p := 2) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h13 : primeTerm S₀ 0 13 ≤ 0.218709 :=
    (termS_le (n := 13) (p := 13) (k := 1) (s := 3.6055) (r := 1.1815)
      (by norm_num) (by norm_num) (by norm_num) (HeightOne.log_ge_of_pow (p := 13) (a := 10) (b := 37) (by norm_num) (by norm_num))
      (HeightOne.log_le_of_pow (p := 13) (a := 37) (b := 137) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num)
  have h14 : primeTerm S₀ 0 14 ≤ 0 := (termS_zero (HeightOne.not_ppow (p := 2) (q := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h15 : primeTerm S₀ 0 15 ≤ 0 := (termS_zero (HeightOne.not_ppow (p := 3) (q := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h16 : primeTerm S₀ 0 16 ≤ 0.043693 :=
    (termS_le (n := 16) (p := 2) (k := 4) (s := 4.0) (r := 1.3808)
      (by norm_num) (by norm_num) (by norm_num) HeightOne.log_two_lo
      HeightOne.log_two_hi
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num)
  have h17 : primeTerm S₀ 0 17 ≤ 0.163196 :=
    (termS_le (n := 17) (p := 17) (k := 1) (s := 4.1231) (r := 1.4415)
      (by norm_num) (by norm_num) (by norm_num) (HeightOne.log_ge_of_pow (p := 17) (a := 23) (b := 94) (by norm_num) (by norm_num))
      (HeightOne.log_le_of_pow (p := 17) (a := 34) (b := 139) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num)
  have h18 : primeTerm S₀ 0 18 ≤ 0 := (termS_zero (HeightOne.not_ppow (p := 2) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h19 : primeTerm S₀ 0 19 ≤ 0.143646 :=
    (termS_le (n := 19) (p := 19) (k := 1) (s := 4.3588) (r := 1.5539)
      (by norm_num) (by norm_num) (by norm_num) (HeightOne.log_ge_of_pow (p := 19) (a := 37) (b := 157) (by norm_num) (by norm_num))
      (HeightOne.log_le_of_pow (p := 19) (a := 4) (b := 17) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num)
  have h20 : primeTerm S₀ 0 20 ≤ 0 := (termS_zero (HeightOne.not_ppow (p := 2) (q := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h21 : primeTerm S₀ 0 21 ≤ 0 := (termS_zero (HeightOne.not_ppow (p := 3) (q := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h22 : primeTerm S₀ 0 22 ≤ 0 := (termS_zero (HeightOne.not_ppow (p := 2) (q := 11) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h23 : primeTerm S₀ 0 23 ≤ 0.113058 :=
    (termS_le (n := 23) (p := 23) (k := 1) (s := 4.7958) (r := 1.7645)
      (by norm_num) (by norm_num) (by norm_num) (HeightOne.log_ge_of_pow (p := 23) (a := 23) (b := 104) (by norm_num) (by norm_num))
      (HeightOne.log_le_of_pow (p := 23) (a := 21) (b := 95) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num)
  have h24 : primeTerm S₀ 0 24 ≤ 0 := (termS_zero (HeightOne.not_ppow (p := 2) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h25 : primeTerm S₀ 0 25 ≤ 0.050720 :=
    (termS_le (n := 25) (p := 5) (k := 2) (s := 5.0) (r := 1.8603)
      (by norm_num) (by norm_num) (by norm_num) (HeightOne.log_ge_of_pow (p := 5) (a := 28) (b := 65) (by norm_num) (by norm_num))
      (HeightOne.log_le_of_pow (p := 5) (a := 31) (b := 72) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num)
  have h26 : primeTerm S₀ 0 26 ≤ 0 := (termS_zero (HeightOne.not_ppow (p := 2) (q := 13) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h27 : primeTerm S₀ 0 27 ≤ 0.030642 :=
    (termS_le (n := 27) (p := 3) (k := 3) (s := 5.1961) (r := 1.9472)
      (by norm_num) (by norm_num) (by norm_num) (HeightOne.log_ge_of_pow (p := 3) (a := 12) (b := 19) (by norm_num) (by norm_num))
      (HeightOne.log_le_of_pow (p := 3) (a := 29) (b := 46) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num)
  have h28 : primeTerm S₀ 0 28 ≤ 0 := (termS_zero (HeightOne.not_ppow (p := 2) (q := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h29 : primeTerm S₀ 0 29 ≤ 0.083175 :=
    (termS_le (n := 29) (p := 29) (k := 1) (s := 5.3851) (r := 2.036)
      (by norm_num) (by norm_num) (by norm_num) (HeightOne.log_ge_of_pow (p := 29) (a := 7) (b := 34) (by norm_num) (by norm_num))
      (HeightOne.log_le_of_pow (p := 29) (a := 36) (b := 175) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num)
  have h30 : primeTerm S₀ 0 30 ≤ 0 := (termS_zero (HeightOne.not_ppow (p := 2) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h31 : primeTerm S₀ 0 31 ≤ 0.075896 :=
    (termS_le (n := 31) (p := 31) (k := 1) (s := 5.5677) (r := 2.1166)
      (by norm_num) (by norm_num) (by norm_num) (HeightOne.log_ge_of_pow (p := 31) (a := 21) (b := 104) (by norm_num) (by norm_num))
      (HeightOne.log_le_of_pow (p := 31) (a := 22) (b := 109) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num)
  have h32 : primeTerm S₀ 0 32 ≤ 0.014501 :=
    (termS_le (n := 32) (p := 2) (k := 5) (s := 5.6568) (r := 2.1575)
      (by norm_num) (by norm_num) (by norm_num) HeightOne.log_two_lo
      HeightOne.log_two_hi
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num)
  have h33 : primeTerm S₀ 0 33 ≤ 0 := (termS_zero (HeightOne.not_ppow (p := 3) (q := 11) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h34 : primeTerm S₀ 0 34 ≤ 0 := (termS_zero (HeightOne.not_ppow (p := 2) (q := 17) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h35 : primeTerm S₀ 0 35 ≤ 0 := (termS_zero (HeightOne.not_ppow (p := 5) (q := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h36 : primeTerm S₀ 0 36 ≤ 0 := (termS_zero (HeightOne.not_ppow (p := 2) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h37 : primeTerm S₀ 0 37 ≤ 0.059037 :=
    (termS_le (n := 37) (p := 37) (k := 1) (s := 6.0827) (r := 2.3411)
      (by norm_num) (by norm_num) (by norm_num) (HeightOne.log_ge_of_pow (p := 37) (a := 24) (b := 125) (by norm_num) (by norm_num))
      (HeightOne.log_le_of_pow (p := 37) (a := 19) (b := 99) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num)
  have h38 : primeTerm S₀ 0 38 ≤ 0 := (termS_zero (HeightOne.not_ppow (p := 2) (q := 19) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h39 : primeTerm S₀ 0 39 ≤ 0 := (termS_zero (HeightOne.not_ppow (p := 3) (q := 13) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h40 : primeTerm S₀ 0 40 ≤ 0 := (termS_zero (HeightOne.not_ppow (p := 2) (q := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h41 : primeTerm S₀ 0 41 ≤ 0.050795 :=
    (termS_le (n := 41) (p := 41) (k := 1) (s := 6.4031) (r := 2.4768)
      (by norm_num) (by norm_num) (by norm_num) (HeightOne.log_ge_of_pow (p := 41) (a := 14) (b := 75) (by norm_num) (by norm_num))
      (HeightOne.log_le_of_pow (p := 41) (a := 39) (b := 209) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num)
  have h42 : primeTerm S₀ 0 42 ≤ 0 := (termS_zero (HeightOne.not_ppow (p := 2) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h43 : primeTerm S₀ 0 43 ≤ 0.047381 :=
    (termS_le (n := 43) (p := 43) (k := 1) (s := 6.5574) (r := 2.5399)
      (by norm_num) (by norm_num) (by norm_num) (HeightOne.log_ge_of_pow (p := 43) (a := 40) (b := 217) (by norm_num) (by norm_num))
      (HeightOne.log_le_of_pow (p := 43) (a := 7) (b := 38) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num)
  have h44 : primeTerm S₀ 0 44 ≤ 0 := (termS_zero (HeightOne.not_ppow (p := 2) (q := 11) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h45 : primeTerm S₀ 0 45 ≤ 0 := (termS_zero (HeightOne.not_ppow (p := 3) (q := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h46 : primeTerm S₀ 0 46 ≤ 0 := (termS_zero (HeightOne.not_ppow (p := 2) (q := 23) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h47 : primeTerm S₀ 0 47 ≤ 0.041485 :=
    (termS_le (n := 47) (p := 47) (k := 1) (s := 6.8556) (r := 2.6608)
      (by norm_num) (by norm_num) (by norm_num) (HeightOne.log_ge_of_pow (p := 47) (a := 38) (b := 211) (by norm_num) (by norm_num))
      (HeightOne.log_le_of_pow (p := 47) (a := 9) (b := 50) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num)
  have h48 : primeTerm S₀ 0 48 ≤ 0 := (termS_zero (HeightOne.not_ppow (p := 2) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h49 : primeTerm S₀ 0 49 ≤ 0.019471 :=
    (termS_le (n := 49) (p := 7) (k := 2) (s := 7.0) (r := 2.7189)
      (by norm_num) (by norm_num) (by norm_num) (HeightOne.log_ge_of_pow (p := 7) (a := 31) (b := 87) (by norm_num) (by norm_num))
      (HeightOne.log_le_of_pow (p := 7) (a := 26) (b := 73) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num)
  have h50 : primeTerm S₀ 0 50 ≤ 0 := (termS_zero (HeightOne.not_ppow (p := 2) (q := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h51 : primeTerm S₀ 0 51 ≤ 0 := (termS_zero (HeightOne.not_ppow (p := 3) (q := 17) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h52 : primeTerm S₀ 0 52 ≤ 0 := (termS_zero (HeightOne.not_ppow (p := 2) (q := 13) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h53 : primeTerm S₀ 0 53 ≤ 0.034507 :=
    (termS_le (n := 53) (p := 53) (k := 1) (s := 7.2801) (r := 2.8309)
      (by norm_num) (by norm_num) (by norm_num) (HeightOne.log_ge_of_pow (p := 53) (a := 11) (b := 63) (by norm_num) (by norm_num))
      (HeightOne.log_le_of_pow (p := 53) (a := 37) (b := 212) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num)
  have h54 : primeTerm S₀ 0 54 ≤ 0 := (termS_zero (HeightOne.not_ppow (p := 2) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h55 : primeTerm S₀ 0 55 ≤ 0 := (termS_zero (HeightOne.not_ppow (p := 5) (q := 11) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h56 : primeTerm S₀ 0 56 ≤ 0 := (termS_zero (HeightOne.not_ppow (p := 2) (q := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h57 : primeTerm S₀ 0 57 ≤ 0 := (termS_zero (HeightOne.not_ppow (p := 3) (q := 19) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h58 : primeTerm S₀ 0 58 ≤ 0 := (termS_zero (HeightOne.not_ppow (p := 2) (q := 29) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h59 : primeTerm S₀ 0 59 ≤ 0.029219 :=
    (termS_le (n := 59) (p := 59) (k := 1) (s := 7.6811) (r := 2.9862)
      (by norm_num) (by norm_num) (by norm_num) (HeightOne.log_ge_of_pow (p := 59) (a := 17) (b := 100) (by norm_num) (by norm_num))
      (HeightOne.log_le_of_pow (p := 59) (a := 26) (b := 153) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num)
  have h60 : primeTerm S₀ 0 60 ≤ 0 := (termS_zero (HeightOne.not_ppow (p := 2) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h61 : primeTerm S₀ 0 61 ≤ 0.027772 :=
    (termS_le (n := 61) (p := 61) (k := 1) (s := 7.8102) (r := 3.0334)
      (by norm_num) (by norm_num) (by norm_num) (HeightOne.log_ge_of_pow (p := 61) (a := 14) (b := 83) (by norm_num) (by norm_num))
      (HeightOne.log_le_of_pow (p := 61) (a := 29) (b := 172) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num)
  have h62 : primeTerm S₀ 0 62 ≤ 0 := (termS_zero (HeightOne.not_ppow (p := 2) (q := 31) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h63 : primeTerm S₀ 0 63 ≤ 0 := (termS_zero (HeightOne.not_ppow (p := 3) (q := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h64 : primeTerm S₀ 0 64 ≤ 0.004285 :=
    (termS_le (n := 64) (p := 2) (k := 6) (s := 8.0) (r := 3.1069)
      (by norm_num) (by norm_num) (by norm_num) HeightOne.log_two_lo
      HeightOne.log_two_hi
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  linarith [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54, h55, h56, h57, h58, h59, h60, h61, h62, h63, h64]

/-! ## The tail and the assembly -/

/-- **The tail**, by the tangent of `u/2 − S²u²/4` at `a` (concave): for `S²a > 1`,
`∫_a^∞ e^{u/2 − S²u²/4} du ≤ e^{a/2 − S²a²/4} / ((S²a − 1)/2)`. -/
lemma tail_boundS {S a : ℝ} (ha : 1 < S ^ 2 * a)
    (hint : IntegrableOn (fun u : ℝ => Real.exp (u / 2 - S ^ 2 * u ^ 2 / 4)) (Set.Ioi a)) :
    ∫ u in Set.Ioi a, Real.exp (u / 2 - S ^ 2 * u ^ 2 / 4)
      ≤ Real.exp (a / 2 - S ^ 2 * a ^ 2 / 4) / ((S ^ 2 * a - 1) / 2) := by
  have hm : -(S ^ 2 * a - 1) / 2 < 0 := by linarith
  have hg := (integrableOn_exp_mul_Ioi hm a).const_mul (Real.exp (S ^ 2 * a ^ 2 / 4))
  have hS2 : 0 ≤ S ^ 2 := sq_nonneg S
  have hle : ∫ u in Set.Ioi a, Real.exp (u / 2 - S ^ 2 * u ^ 2 / 4)
      ≤ ∫ u in Set.Ioi a, Real.exp (S ^ 2 * a ^ 2 / 4) * Real.exp (-(S ^ 2 * a - 1) / 2 * u) :=
    setIntegral_mono_on hint hg measurableSet_Ioi (fun u _ => by
      rw [← Real.exp_add, Real.exp_le_exp]
      nlinarith [mul_nonneg hS2 (sq_nonneg (u - a))])
  rw [integral_const_mul, integral_exp_mul_Ioi hm a] at hle
  refine hle.trans (le_of_eq ?_)
  have e : S ^ 2 * a ^ 2 / 4 + -(S ^ 2 * a - 1) / 2 * a = a / 2 - S ^ 2 * a ^ 2 / 4 := by ring
  have ha1 : S ^ 2 * a - 1 ≠ 0 := by linarith
  rw [← e, Real.exp_add]
  field_simp

/-- `e^{−9 S₀² log² 2} ≤ 1/22.3` (`9 S₀² log² 2 ≥ 3.1068`). -/
lemma ES_le : Real.exp (-(9 * S₀ ^ 2 * Real.log 2 ^ 2)) ≤ 1 / 22.3 := by
  have hL := Real.log_two_gt_d9
  have hx : ((3 : ℕ) : ℝ) + 0.1068 ≤ 9 * S₀ ^ 2 * Real.log 2 ^ 2 := by
    have : (0.6931471803 : ℝ) ^ 2 ≤ Real.log 2 ^ 2 := pow_le_pow_left₀ (by norm_num) hL.le 2
    show ((3 : ℕ) : ℝ) + 0.1068 ≤ 9 * (217 / 256 : ℝ) ^ 2 * Real.log 2 ^ 2
    norm_num at this ⊢; linarith
  have hR := HeightOne.exp_ge (j := 3) (r := 0.1068) (R := 22.3) (by norm_num) hx (by norm_num)
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by norm_num) hR

/-- **`B(217/256) ≤ 5.6`**, with no hypothesis (value certified with ball arithmetic: `4.0658…`). -/
theorem primeB_S0_le : primeB S₀ ≤ 5.6 := by
  have hL := Real.log_two_gt_d9
  have hL' := Real.log_two_lt_d9
  have hexp2 : Real.exp 2 ≤ ((64 : ℕ) : ℝ) := by
    have h := Real.exp_one_lt_d9
    have : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]; norm_num
    nlinarith [Real.exp_pos 1]
  have hS : (0 : ℝ) < S₀ := by norm_num
  have hB := EmergenceAlign.primeB_le_Bbar (S := S₀) (θ := EmergenceAlign.thetaXe 64) (ψ := 0)
    (N := 64) hS (by norm_num)
    (fun t ht => EmergenceAlign.psi_le_thetaX hexp2 ht) (Chebyshev.psi_nonneg _)
  unfold EmergenceAlign.Bbar at hB
  have hθ : EmergenceAlign.thetaXe ((64 : ℕ) : ℝ) = 3.5 * Real.log 2 := by
    unfold EmergenceAlign.thetaXe Real.logb
    rw [HeightOne.log64, HeightOne.sqrt64, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    field_simp
    norm_num
  have hf : EmergenceAlign.fX 64 S₀ = Real.exp (-(9 * S₀ ^ 2 * Real.log 2 ^ 2)) / 8 := by
    unfold EmergenceAlign.fX
    rw [HeightOne.sqrt64, HeightOne.log64]
    have : -(S₀ ^ 2 * (6 * Real.log 2) ^ 2) / 4 = -(9 * S₀ ^ 2 * Real.log 2 ^ 2) := by ring
    rw [this]; ring
  have hden : (0.994 : ℝ) ≤ (S₀ ^ 2 * (6 * Real.log 2) - 1) / 2 := by
    show (0.994 : ℝ) ≤ ((217 / 256 : ℝ) ^ 2 * (6 * Real.log 2) - 1) / 2
    norm_num; linarith
  have hT : EmergenceAlign.tailI 64 S₀
      ≤ 8 * Real.exp (-(9 * S₀ ^ 2 * Real.log 2 ^ 2)) / ((S₀ ^ 2 * (6 * Real.log 2) - 1) / 2) := by
    unfold EmergenceAlign.tailI
    have h1 : (1 : ℝ) < S₀ ^ 2 * Real.log ((64 : ℕ) : ℝ) := by
      rw [HeightOne.log64]
      show (1 : ℝ) < (217 / 256 : ℝ) ^ 2 * (6 * Real.log 2)
      norm_num; linarith
    refine (tail_boundS h1 (EmergenceAlign.tail_integrable 64 hS)).trans (le_of_eq ?_)
    rw [HeightOne.log64]
    have e : 6 * Real.log 2 / 2 - S₀ ^ 2 * (6 * Real.log 2) ^ 2 / 4
        = 3 * Real.log 2 + -(9 * S₀ ^ 2 * Real.log 2 ^ 2) := by ring
    rw [e, Real.exp_add, show 3 * Real.log 2 = Real.log (2 ^ 3) by rw [Real.log_pow]; norm_num,
      Real.exp_log (by norm_num)]
    ring
  have hE := ES_le
  have hE0 := Real.exp_pos (-(9 * S₀ ^ 2 * Real.log 2 ^ 2))
  have hT' : EmergenceAlign.tailI 64 S₀ ≤ 8 * (1 / 22.3) / 0.994 :=
    hT.trans (div_le_div₀ (by norm_num) (by linarith) (by norm_num) hden)
  have hin : (64 : ℝ) * EmergenceAlign.fX 64 S₀ + EmergenceAlign.tailI 64 S₀
      ≤ 8 * (1 / 22.3) + 8 * (1 / 22.3) / 0.994 := by
    rw [hf]; linarith
  have hθle : EmergenceAlign.thetaXe ((64 : ℕ) : ℝ) ≤ 3.5 * 0.6931471808 := by rw [hθ]; linarith
  have hT0 : 0 ≤ EmergenceAlign.tailI 64 S₀ := by
    unfold EmergenceAlign.tailI
    exact setIntegral_nonneg measurableSet_Ioi (fun u _ => (Real.exp_pos _).le)
  have hprod := mul_le_mul hθle hin (by rw [hf]; positivity) (by norm_num)
  have hhead := headS_le
  push_cast at hB hprod
  norm_num at hB hprod hhead ⊢
  linarith

end Topimatic.LambdaTwoNumerics

