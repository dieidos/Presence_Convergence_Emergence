/- Principal attachment: T4; location: Proof.
Used by the 33 anchors: T4. -/
import Proof.«2_Emergence».T16_05_VariableNotch
import Proof.«5_The_P_cycle».«51_Barrier_for_upper_bounds».T04_06_MonotonicityDomain
import Proof.«5_The_P_cycle».«51_Barrier_for_upper_bounds».T04_01_PropositionN

/-!
# Lemma W″: the root `S₀(c)` lies in the domain of Lemma W′, for every `c ≥ 10³`

No `sorry`, no `axiom`.

`EmergenceWPrime` and `HalfNotchThreshold.SignCertificate` ask `0.03 ≤ S₀(c)`. Since `S₀(c) → 0`, that
fails for astronomical `c`. This file removes the condition:

* `mertens_lower`: `log N − 1 ≤ Σ_{n ≤ N} Λ(n)/n` (from `log N! ≥ N log N − N`);
* `primeB_ge`: `B(S) ≥ e^{−S² log² N/4} (log N − 1)` for every `N`;
* `Phi_neg_small`: `Φ(S, c) < 0` for `c ≥ 10³` and `0 < S ≤ 1/log c`;
* `dom_of_inv_log`: `WDom 6 e c S` for `c ≥ 10³` and `1/log c ≤ S ≤ 6`, i.e. `S_min(c) ≤ 1/log c`;
* `inv_log_lt_of_Phi_pos`, `dom_above_root`: a width where `Φ > 0` exceeds `1/log c`, and every
  larger width up to `6` lies in the domain (Lemma W″);
* `k_pos_above_cran_small`: `k_pos_above_cran` for any
  `S ∈ (0, 6]`;
* `SignCertificate'`, `index_W_small`: `index_W_cran` with `0 < S₀(c) ≤ 6` in place of
  `0.03 ≤ S₀(c) ≤ 6`.
-/

open Topimatic Topimatic.Fine Topimatic.EmergenceBound Topimatic.EmergenceWPrime
  Topimatic.EmergenceWDomain Topimatic.HalfNotchBound Topimatic.HalfNotchThreshold

namespace Topimatic.EmergenceWSmall

variable {ι : Type*}

/-! ## An elementary lower bound for `B(S)` -/

/-- `Σ_{m ≤ N} log m ≤ N · Σ_{d ≤ N} Λ(d)/d`: `log m = Σ_{d ∣ m} Λ(d)`, and `d` divides
`⌊N/d⌋ ≤ N/d` integers `m ≤ N`. -/
lemma sum_log_le (N : ℕ) :
    ∑ m ∈ Finset.Ioc 0 N, Real.log m
      ≤ N * ∑ d ∈ Finset.Ioc 0 N, ArithmeticFunction.vonMangoldt d / d := by
  have h1 : ∑ m ∈ Finset.Ioc 0 N, Real.log m
      = ∑ m ∈ Finset.Ioc 0 N, ∑ d ∈ m.divisors, ArithmeticFunction.vonMangoldt d :=
    Finset.sum_congr rfl (fun m _ => ArithmeticFunction.vonMangoldt_sum.symm)
  have h2 : ∑ m ∈ Finset.Ioc 0 N, ∑ d ∈ m.divisors, ArithmeticFunction.vonMangoldt d
      = ∑ d ∈ Finset.Ioc 0 N, ∑ m ∈ (Finset.Ioc 0 N).filter (fun m => d ∣ m),
          ArithmeticFunction.vonMangoldt d := by
    refine Finset.sum_comm' (fun m d => ?_)
    simp only [Finset.mem_Ioc, Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hm0, hmN⟩, hdm, -⟩
      have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdm hm0
      exact ⟨⟨⟨hm0, hmN⟩, hdm⟩, hd0, (Nat.le_of_dvd hm0 hdm).trans hmN⟩
    · rintro ⟨⟨⟨hm0, hmN⟩, hdm⟩, -, -⟩
      exact ⟨⟨hm0, hmN⟩, hdm, hm0.ne'⟩
  rw [h1, h2, Finset.mul_sum]
  refine Finset.sum_le_sum (fun d hd => ?_)
  rw [Finset.sum_const, Nat.Ioc_filter_dvd_card_eq_div, nsmul_eq_mul]
  have hΛ := (ArithmeticFunction.vonMangoldt_nonneg : 0 ≤ ArithmeticFunction.vonMangoldt d)
  have hdiv : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / d := Nat.cast_div_le
  calc ((N / d : ℕ) : ℝ) * ArithmeticFunction.vonMangoldt d
      ≤ (N : ℝ) / d * ArithmeticFunction.vonMangoldt d := mul_le_mul_of_nonneg_right hdiv hΛ
    _ = N * (ArithmeticFunction.vonMangoldt d / d) := by ring

/-- `log N! ≥ N log N − N`, from `N^N/N! ≤ e^N`. -/
lemma sum_log_ge (N : ℕ) : N * Real.log N - N ≤ ∑ m ∈ Finset.Ioc 0 N, Real.log m := by
  have hfac : ∑ m ∈ Finset.Ioc 0 N, Real.log m = Real.log (N.factorial) := by
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_Ioc_succ_top (Nat.zero_le n), ih, Nat.factorial_succ, Nat.cast_mul,
        Real.log_mul (by positivity) (by positivity), add_comm]
  rw [hfac]
  rcases Nat.eq_zero_or_pos N with h | h
  · subst h; simp
  have hN : (0 : ℝ) < N := by exact_mod_cast h
  have hF : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  have hexp := Real.pow_div_factorial_le_exp (N : ℝ) hN.le N
  have hl := Real.log_le_log (by positivity) hexp
  rw [Real.log_exp, Real.log_div (by positivity) hF.ne', Real.log_pow] at hl
  linarith

/-- **Chebyshev–Mertens, elementary.** `log N − 1 ≤ Σ_{n ≤ N} Λ(n)/n`. -/
theorem mertens_lower (N : ℕ) :
    Real.log N - 1 ≤ ∑ n ∈ Finset.Ioc 0 N, ArithmeticFunction.vonMangoldt n / n := by
  rcases Nat.eq_zero_or_pos N with h | h
  · subst h; simp
  have hN : (0 : ℝ) < N := by exact_mod_cast h
  have := (sum_log_ge N).trans (sum_log_le N)
  have h' : (N : ℝ) * (Real.log N - 1) ≤ N * ∑ n ∈ Finset.Ioc 0 N,
      ArithmeticFunction.vonMangoldt n / n := by linarith
  exact le_of_mul_le_mul_left h' hN

/-- **`B(S)` from below.** For every `N`, `B(S) ≥ e^{−S² log² N/4} (log N − 1)`. -/
theorem primeB_ge {S : ℝ} (hS : 0 < S) (N : ℕ) :
    Real.exp (-(S ^ 2 * Real.log N ^ 2) / 4) * (Real.log N - 1) ≤ primeB S := by
  set E := Real.exp (-(S ^ 2 * Real.log N ^ 2) / 4)
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hsum : ∑ n ∈ Finset.Ioc 0 N, primeTerm S 0 n ≤ primeB S :=
    (summable_primeTerm_zero hS).sum_le_tsum _ (fun n _ => primeTerm_zero_nonneg S n)
  refine le_trans ?_ hsum
  calc E * (Real.log N - 1)
      ≤ E * ∑ n ∈ Finset.Ioc 0 N, ArithmeticFunction.vonMangoldt n / n :=
        mul_le_mul_of_nonneg_left (mertens_lower N) hE
    _ = ∑ n ∈ Finset.Ioc 0 N, E * (ArithmeticFunction.vonMangoldt n / n) := Finset.mul_sum _ _ _
    _ ≤ ∑ n ∈ Finset.Ioc 0 N, primeTerm S 0 n := by
        refine Finset.sum_le_sum (fun n hn => ?_)
        rw [Finset.mem_Ioc] at hn
        rw [primeTerm_zero_eq]
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn.1
        have hnN : (n : ℝ) ≤ N := by exact_mod_cast hn.2
        have hΛ := (ArithmeticFunction.vonMangoldt_nonneg :
          0 ≤ ArithmeticFunction.vonMangoldt n)
        have hsq : Real.sqrt n ≤ n := by
          rw [Real.sqrt_le_left (by linarith)]
          nlinarith
        have hsq0 : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by linarith)
        have h1 : ArithmeticFunction.vonMangoldt n / n
            ≤ ArithmeticFunction.vonMangoldt n / Real.sqrt n :=
          div_le_div_of_nonneg_left hΛ hsq0 hsq
        have hl0 : 0 ≤ Real.log n := Real.log_nonneg hn1
        have hlN : Real.log n ≤ Real.log N := Real.log_le_log (by linarith) hnN
        have hl2 : Real.log n ^ 2 ≤ Real.log N ^ 2 := pow_le_pow_left₀ hl0 hlN 2
        have h2 : E ≤ Real.exp (-(S ^ 2 * Real.log n ^ 2) / 4) := by
          apply Real.exp_le_exp.mpr
          have := mul_le_mul_of_nonneg_left hl2 (sq_nonneg S)
          linarith
        rw [mul_comm]
        exact mul_le_mul h1 h2 hE (div_nonneg hΛ hsq0.le)

/-! ## Numbers -/

lemma six_lt_log {c : ℝ} (hc : 1000 ≤ c) : 6 < Real.log c := by
  rw [Real.lt_log_iff_exp_lt (by linarith)]
  have h := Real.exp_one_lt_d9
  have h6 : Real.exp 6 = Real.exp 1 ^ 6 := by rw [Real.exp_one_pow]; norm_num
  have : Real.exp 1 ^ 6 < (2.7182818286 : ℝ) ^ 6 :=
    pow_lt_pow_left₀ h (Real.exp_pos _).le (by norm_num)
  rw [h6]
  have : (2.7182818286 : ℝ) ^ 6 < 1000 := by norm_num
  linarith

lemma log_le_lin {c : ℝ} (hc : 1000 ≤ c) : Real.log c ≤ c / 1000 + 6 := by
  have h7 : Real.log 1000 < 7 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have h := Real.exp_one_gt_d9
    have h7 : Real.exp 7 = Real.exp 1 ^ 7 := by rw [Real.exp_one_pow]; norm_num
    have : (2.7182818283 : ℝ) ^ 7 < Real.exp 1 ^ 7 := pow_lt_pow_left₀ h (by norm_num) (by norm_num)
    rw [h7]
    have : (1000 : ℝ) < 2.7182818283 ^ 7 := by norm_num
    linarith
  have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < c / 1000)
  rw [Real.log_div (by linarith) (by norm_num)] at h1
  linarith

/-! ## Lemma W″ -/

/-- **Below `1/log c`, the bracket is negative.** For `c ≥ 10³`, `a, e ≥ 0` and `0 < S ≤ 1/log c`,
`Φ(S, c) < 0`: `A_κ ≤ log c`, and `2B(S) ≥ 2e^{−1/4}(log ⌊c⌋ − 1) > log c`. -/
theorem Phi_neg_small {a e c S : ℝ} (ha : 0 ≤ a) (he0 : 0 ≤ e) (hc : 1000 ≤ c) (hS0 : 0 < S)
    (hS : S * Real.log c ≤ 1) : Phi a e c S < 0 := by
  have hL := six_lt_log hc
  have hS6 : S < 1 / 6 := by
    rw [lt_div_iff₀ (by norm_num)]
    nlinarith
  set x := c - 6 * S with hx
  have hx1 : 999 ≤ x := by rw [hx]; linarith
  have hxp : 0 < x := by linarith
  -- the archimedean side: `fine ≤ log c`
  have hfine : fine a e x < Real.log c := by
    unfold fine
    have hinv : 1 / x ≤ 1 := by rw [div_le_one hxp]; linarith
    have hl2 : 0 ≤ Real.log (x / 2) := Real.log_nonneg (by linarith)
    have hbr : 0 ≤ (Real.log (x / 2) - 1 / x + a + 1) * e := mul_nonneg (by linarith) he0
    have hinv0 : 0 < 1 / x := by positivity
    have hpi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    have hle : x / (2 * Real.pi) ≤ c := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have := Real.log_le_log (by positivity) hle
    linarith
  -- the prime side: `B(S) ≥ (3/4)(log c − log 2 − 1)`
  set N := ⌊c⌋₊ with hN
  have hc0 : 0 ≤ c := by linarith
  have hNc : (N : ℝ) ≤ c := Nat.floor_le hc0
  have hNc' : c < N + 1 := Nat.lt_floor_add_one c
  have hN2 : c / 2 ≤ N := by linarith
  have hNpos : (0 : ℝ) < N := by linarith
  have hlogN : Real.log N ≤ Real.log c := Real.log_le_log hNpos hNc
  have hlogN' : Real.log c - Real.log 2 ≤ Real.log N := by
    have := Real.log_le_log (by positivity) hN2
    rwa [Real.log_div (by linarith) (by norm_num)] at this
  have hl2 := log2_hi
  have hlN0 : 0 ≤ Real.log N := by linarith
  have hSN : S * Real.log N ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hlogN hS0.le
    linarith
  have hSN0 : 0 ≤ S * Real.log N := mul_nonneg hS0.le hlN0
  have hsq : S ^ 2 * Real.log N ^ 2 ≤ 1 := by
    have : (S * Real.log N) ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have hexp : (3 / 4 : ℝ) ≤ Real.exp (-(S ^ 2 * Real.log N ^ 2) / 4) := by
    have := Real.add_one_le_exp (-(S ^ 2 * Real.log N ^ 2) / 4)
    linarith
  have hB := primeB_ge hS0 N
  have hB' : (3 / 4 : ℝ) * (Real.log N - 1) ≤ primeB S :=
    le_trans (mul_le_mul_of_nonneg_right hexp (by linarith)) hB
  unfold Phi
  rw [← hx]
  linarith

/-- **The domain contains `[1/log c, 6]`.** For `c ≥ 10³`, `0 ≤ e < 1` and `1/log c ≤ S ≤ 6`, the
gain of `n = 2` beats the loss: `S_min(c) ≤ 1/log c`. -/
theorem dom_of_inv_log {e c S : ℝ} (he0 : 0 ≤ e) (he1 : e < 1) (hc : 1000 ≤ c)
    (hS1 : 1 ≤ S * Real.log c) (hS6 : S ≤ 6) : WDom 6 e c S := by
  by_cases h3 : 0.03 ≤ S
  · exact dom_rect he0 he1 hc h3 hS6
  push Not at h3
  have hL := six_lt_log hc
  have hLl := log_le_lin hc
  have hS0 : 0 < S := by
    by_contra h
    push Not at h
    nlinarith
  set x := c - 6 * S with hx
  have hx1 : 999 ≤ x := by rw [hx]; linarith
  have hxp : 0 < x := by linarith
  refine ⟨hxp, ?_⟩
  -- the gain: `≥ 0.2349 S`
  have hg : 0.2349 * S ≤ gain S := by
    unfold gain
    have hc' := coef_ge
    have hl2 := log2_hi
    have hl0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hL2 : Real.log 2 ^ 2 ≤ 0.4806 := by nlinarith
    have ht : S ^ 2 * Real.log 2 ^ 2 / 4 ≤ 0.0002 := by
      have : S ^ 2 ≤ 0.0009 := by nlinarith
      have := mul_le_mul this hL2 (by positivity) (by norm_num)
      linarith
    have hexp : (0.9998 : ℝ) ≤ Real.exp (-(S ^ 2 * Real.log 2 ^ 2) / 4) := by
      have := Real.add_one_le_exp (-(S ^ 2 * Real.log 2 ^ 2) / 4)
      have e : -(S ^ 2 * Real.log 2 ^ 2) / 4 = -(S ^ 2 * Real.log 2 ^ 2 / 4) := by ring
      rw [e] at this ⊢
      linarith
    have a1 : S * 0.235 ≤ S * (Real.log 2 ^ 3 / Real.sqrt 2) := mul_le_mul_of_nonneg_left hc' hS0.le
    have a2 := mul_le_mul a1 hexp (by norm_num) (by positivity)
    nlinarith
  -- the loss, times `log c`: `< 0.2349`
  set y := 1 / x with hy
  have hy0 : 0 < y := by positivity
  have hxy : x * y = 1 := by rw [hy]; field_simp
  have hy1 : y ≤ 1 / 999 := one_div_le_one_div_of_le (by norm_num) hx1
  have hloss : loss 6 e c S ≤ 6 * (y + y ^ 2) := by
    unfold loss
    rw [← hx, ← hy, show 1 / x ^ 2 = y ^ 2 by rw [hy]; field_simp]
    have : 0 ≤ y + y ^ 2 := by positivity
    nlinarith
  have hcx : c ≤ x + 0.18 := by rw [hx]; linarith
  have hprod : 6 * (y + y ^ 2) * Real.log c < 0.2349 := by
    have hLx : Real.log c ≤ (x + 0.18) / 1000 + 6 := by linarith
    have hpos : 0 ≤ 6 * (y + y ^ 2) := by positivity
    have h1 := mul_le_mul_of_nonneg_left hLx hpos
    have h2 : 6 * (y + y ^ 2) * ((x + 0.18) / 1000 + 6)
        = 6 * ((1 + y) / 1000 + (y + y ^ 2) * 6.00018) := by
      have : (y + y ^ 2) * x = 1 + y := by nlinarith
      nlinarith
    have h3 : 6 * ((1 + y) / 1000 + (y + y ^ 2) * 6.00018) < 0.2349 := by nlinarith
    linarith
  -- conclude: `loss · log c < 0.2349 ≤ 0.2349 S log c ≤ gain · log c`
  have hLpos : 0 < Real.log c := by linarith
  have key : loss 6 e c S * Real.log c < gain S * Real.log c := by
    have := mul_le_mul_of_nonneg_right hloss hLpos.le
    have h4 : 0.2349 ≤ 0.2349 * S * Real.log c := by nlinarith
    have h5 := mul_le_mul_of_nonneg_right hg hLpos.le
    nlinarith
  exact lt_of_mul_lt_mul_right key hLpos.le

/-- **A positive bracket lies above `1/log c`.** -/
theorem inv_log_lt_of_Phi_pos {a e c S : ℝ} (ha : 0 ≤ a) (he0 : 0 ≤ e) (hc : 1000 ≤ c)
    (hS0 : 0 < S) (hpos : 0 < Phi a e c S) : 1 < S * Real.log c := by
  by_contra h
  push Not at h
  linarith [Phi_neg_small ha he0 hc hS0 h]

/-- **Lemma W″.** For `c ≥ 10³`, `a ≥ 0`, `0 ≤ e < 1`, a width `S₁ > 0` where `Φ(S₁, c) > 0`:
every width of `[S₁, 6]` lies in the domain of Lemma W′ (`1/log c < S₁`: `inv_log_lt_of_Phi_pos`). -/
theorem dom_above_root {a e c S₁ : ℝ} (ha : 0 ≤ a) (he0 : 0 ≤ e) (he1 : e < 1) (hc : 1000 ≤ c)
    (hS₁ : 0 < S₁) (hpos : 0 < Phi a e c S₁) : ∀ S ∈ Set.Icc S₁ 6, WDom 6 e c S := by
  have h := inv_log_lt_of_Phi_pos ha he0 hc hS₁ hpos
  have hL : 0 < Real.log c := by linarith [six_lt_log hc]
  intro S hS
  have : S₁ * Real.log c ≤ S * Real.log c := mul_le_mul_of_nonneg_right hS.1 hL.le
  exact dom_of_inv_log he0 he1 hc (by linarith) hS.2

/-! ## Consequences: positivity above any certified width -/

lemma erfcB6_lt_one : erfcB 6 < 1 := by
  linarith [asymB_erfcB_lt_half (by norm_num : (1 : ℝ) ≤ 6)]


/-- **`k_pos_above_cran` for any `S ∈ (0, 6]`**, above `max(10³, H(6))`, under the explicit formula
only. -/
theorem k_pos_above_cran_small (Z : Spectrum ι) (hEF : ExplicitFormula Z)
    {c S : ℝ} (hc : 1000 ≤ c) (hcH : Hhalf 6 ≤ c) (h1 : 0 < S) (h2 : S ≤ 6)
    (hcert : 4 * Real.sqrt Real.pi / S * Real.exp ((1 / 4 - c ^ 2) / 36)
      < Phi aPsi (erfcB 6) c S) :
    ∀ S', S ≤ S' → 0 < k Z.γ S' c := by
  intro S' hS'
  by_cases h6 : S' ≤ 6
  · have hpos : 0 < Phi aPsi (erfcB 6) c S := lt_trans (by positivity) hcert
    have hdom := dom_above_root binet_aPsi_nonneg (erfcB_nonneg 6) erfcB6_lt_one hc h1 hpos
    have hm := (Phi_strictMono_of_dom (a := aPsi) erfcB6_lt_one h1 hdom).monotoneOn
      ⟨le_rfl, h2⟩ ⟨hS', h6⟩ hS'
    have hpl := poles_le_gen (c := c) (by nlinarith) h1 hS' h6
    rw [show (6 : ℝ) ^ 2 = 36 by norm_num] at hpl
    exact k_pos_of_Phi Z hEF ClauseC.binetBound (by linarith) (by linarith)
      (lt_of_le_of_lt hpl (lt_of_lt_of_le hcert hm))
  · push Not at h6
    have hc0 : 0 ≤ c := by linarith
    exact half_notch_pos Z hEF (by norm_num) (by rwa [abs_of_nonneg hc0]) h6.le

/-- **The signs, without the floor `0.03`.** `S₀(c) ∈ (0, 6]` and the bracket beats the poles there. -/
def SignCertificate' (S₀ : ℝ → ℝ) (H : ℝ) : Prop :=
  ∀ c : ℝ, H ≤ c → 0 < S₀ c ∧ S₀ c ≤ 6 ∧
    4 * Real.sqrt Real.pi / S₀ c * Real.exp ((1 / 4 - c ^ 2) / 36) < Phi aPsi (erfcB 6) c (S₀ c)


/-- **`index_W_cran` without the floor `0.03`.** For `H ≥ max(10³, H(6))`, any `S₀` with
`SignCertificate' S₀ H` is an index above `H`, under `ExplicitFormula` only. -/
theorem index_W_small (Z : Spectrum ι) (hEF : ExplicitFormula Z) {S₀ : ℝ → ℝ} {H : ℝ}
    (hH : 1000 ≤ H) (hH6 : Hhalf 6 ≤ H) (hcert : SignCertificate' S₀ H) :
    IsIndex Z.γ S₀ H := by
  intro c hc S hS
  obtain ⟨h1, h2, h3⟩ := hcert |c| hc
  have hpos := k_pos_above_cran_small Z hEF (hH.trans hc) (hH6.trans hc) h1 h2 h3 S hS
  have hS0 : 0 < S := by linarith
  rcases le_total 0 c with h | h
  · rw [abs_of_nonneg h] at hpos
    exact hpos.le
  · rw [abs_of_nonpos h, k_even Z hEF hS0] at hpos
    exact hpos.le

end Topimatic.EmergenceWSmall

