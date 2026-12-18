/- Principal attachment: T16; location: Proof.
Used by the 33 anchors: T4. -/
import Proof.«5_The_P_cycle».«51_Barrier_for_upper_bounds».T04_05_WidthMonotonicity
import Proof.«2_Emergence».T16_07_ArchimedeanConstant
import Proof.«5_The_P_cycle».«51_Barrier_for_upper_bounds».T04_01_PropositionN

/-!
# Theorem E: existence of `S₀(c)`, positivity on `[6, 10]`, Lemma W′ with the majorant

No `sorry`, no `axiom`.
The only sign still computed in balls is `Φ(S_lo, c) ≤ 0`, the hypothesis of `S0_existsUnique`.
-/

open Topimatic Topimatic.Fine Topimatic.EmergenceBound Topimatic.EmergenceWPrime

namespace Topimatic.EmergenceAlign

/-! ## 1. Continuity of `B(S)` and existence of the root -/

lemma primeTerm_anti {S₁ S₂ : ℝ} (h1 : 0 < S₁) (h12 : S₁ ≤ S₂) (n : ℕ) :
    primeTerm S₂ 0 n ≤ primeTerm S₁ 0 n := by
  rw [primeTerm_zero_eq, primeTerm_zero_eq]
  apply mul_le_mul_of_nonneg_left _
    (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _))
  apply Real.exp_le_exp.mpr
  have : S₁ ^ 2 ≤ S₂ ^ 2 := pow_le_pow_left₀ h1.le h12 2
  have := mul_le_mul_of_nonneg_right this (sq_nonneg (Real.log n))
  linarith

lemma primeTerm_continuous (n : ℕ) : Continuous fun S : ℝ => primeTerm S 0 n := by
  have : (fun S : ℝ => primeTerm S 0 n) = fun S : ℝ =>
      ArithmeticFunction.vonMangoldt n / Real.sqrt n * Real.exp (-(S ^ 2 * Real.log n ^ 2) / 4) := by
    funext S
    exact primeTerm_zero_eq S n
  rw [this]
  fun_prop

/-- **`B(S)` is continuous on `[S₀, ∞)`, `S₀ > 0`.** -/
theorem primeB_continuousOn {S₀ : ℝ} (h : 0 < S₀) : ContinuousOn primeB (Set.Ici S₀) := by
  have := continuousOn_tsum (s := Set.Ici S₀) (f := fun (n : ℕ) (S : ℝ) => primeTerm S 0 n)
    (fun n => (primeTerm_continuous n).continuousOn) (summable_primeTerm_zero h)
    (fun n S hS => by
      rw [Real.norm_of_nonneg (primeTerm_zero_nonneg S n)]
      exact primeTerm_anti h hS n)
  exact this

/-- `Φ(·, c)` is continuous on `[0.03, 10]`. -/
theorem Phi_continuousOn {a e c : ℝ} (hc : 1000 ≤ c) :
    ContinuousOn (Phi a e c) (Set.Icc 0.03 10) := by
  have hpi := Real.pi_pos
  have hxp : ∀ S ∈ Set.Icc (0.03 : ℝ) 10, 0 < c - 6 * S := fun S hS => by linarith [hS.2]
  have hX : ContinuousOn (fun S : ℝ => c - 6 * S) (Set.Icc 0.03 10) := by fun_prop
  have hL1 : ContinuousOn (fun S : ℝ => Real.log ((c - 6 * S) / (2 * Real.pi))) (Set.Icc 0.03 10) :=
    (hX.div_const _).log fun S hS => (div_pos (hxp S hS) (by positivity)).ne'
  have hL2 : ContinuousOn (fun S : ℝ => Real.log ((c - 6 * S) / 2)) (Set.Icc 0.03 10) :=
    (hX.div_const _).log fun S hS => (div_pos (hxp S hS) (by positivity)).ne'
  have hI : ContinuousOn (fun S : ℝ => 1 / (c - 6 * S)) (Set.Icc 0.03 10) :=
    continuousOn_const.div hX fun S hS => (hxp S hS).ne'
  have hB : ContinuousOn primeB (Set.Icc 0.03 10) :=
    (primeB_continuousOn (by norm_num : (0 : ℝ) < 0.03)).mono fun S hS => hS.1
  unfold Phi fine
  exact ((hL1.sub hI).sub (((((hL2.sub hI).add continuousOn_const).add continuousOn_const)).mul
    continuousOn_const)).sub (continuousOn_const.mul hB)

/-! ## 2. `Φ > 0` on `[6, 10]` -/

/-- `erfc 6 ≤ 1/20`. -/
lemma erfcB_six_le : erfcB 6 ≤ 1 / 20 := by
  have hκ : (1 : ℝ) ≤ 6 := by norm_num
  have hint1 : MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp (-t ^ 2)) (Set.Ioi 6) := by
    have := (integrable_exp_neg_mul_sq (b := 1) one_pos).integrableOn (s := Set.Ioi 6)
    simpa using this
  have hint2 : MeasureTheory.IntegrableOn (fun t : ℝ => t * Real.exp (-t ^ 2)) (Set.Ioi 6) := by
    have := (integrable_mul_exp_neg_mul_sq (b := 1) one_pos).integrableOn (s := Set.Ioi 6)
    simpa using this
  have hmono : ∫ t in Set.Ioi (6 : ℝ), Real.exp (-t ^ 2) ≤ ∫ t in Set.Ioi (6 : ℝ), t * Real.exp (-t ^ 2) :=
    MeasureTheory.setIntegral_mono_on hint1 hint2 measurableSet_Ioi (fun t ht => by
      have h1 : 1 ≤ t := hκ.trans (le_of_lt ht)
      have := Real.exp_pos (-t ^ 2)
      nlinarith)
  rw [integral_Ioi_mul_exp_neg_sq] at hmono
  have hsp : 1 ≤ Real.sqrt Real.pi := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
  have he : Real.exp (-(6 : ℝ) ^ 2) ≤ 1 / 20 := by
    have h1 : Real.exp (-(6 : ℝ) ^ 2) ≤ Real.exp (-3) := Real.exp_le_exp.mpr (by norm_num)
    have h3 : (20 : ℝ) ≤ Real.exp 3 := by
      have h := Real.exp_one_gt_d9
      have hp := Real.exp_one_pow 3
      have h4 : (2.7182 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
      rw [hp] at h4
      norm_num at h4 ⊢
      linarith
    have h2 : Real.exp (-3) ≤ 1 / 20 := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num) h3
    exact h1.trans h2
  unfold erfcB
  have hp0 : 0 < Real.sqrt Real.pi := by linarith
  calc 2 / Real.sqrt Real.pi * ∫ t in Set.Ioi (6 : ℝ), Real.exp (-t ^ 2)
      ≤ 2 / Real.sqrt Real.pi * (Real.exp (-(6 : ℝ) ^ 2) / 2) :=
        mul_le_mul_of_nonneg_left hmono (by positivity)
    _ = Real.exp (-(6 : ℝ) ^ 2) / Real.sqrt Real.pi := by field_simp
    _ ≤ Real.exp (-(6 : ℝ) ^ 2) := div_le_self (Real.exp_pos _).le hsp
    _ ≤ 1 / 20 := he

/-- Termwise: `a_n(6) ≤ 1/n²`. -/
lemma primeTerm_six_le (n : ℕ) : primeTerm 6 0 n ≤ 1 / (n : ℝ) ^ 2 := by
  by_cases hn : n ≤ 1
  · interval_cases n
    · simp [primeTerm_zero_eq]
    · simp [primeTerm_zero_eq]
  push Not at hn
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set L := Real.log n with hL
  have hL2 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) hn2
  have hL0 : (1 / 3 : ℝ) ≤ L := by linarith [log2_lo]
  have hLn : L ≤ n := Real.log_le_self hn0.le
  have hΛ : ArithmeticFunction.vonMangoldt n ≤ L := ArithmeticFunction.vonMangoldt_le_log
  have hs1 : 1 ≤ Real.sqrt n := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by linarith)
  have hE : Real.exp (-((6 : ℝ) ^ 2 * L ^ 2) / 4) ≤ Real.exp (-(3 * L)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hE3 : Real.exp (-(3 * L)) = 1 / (n : ℝ) ^ 3 := by
    rw [Real.exp_neg, ← one_div]
    congr 1
    rw [show 3 * L = L + L + L by ring, Real.exp_add, Real.exp_add, hL, Real.exp_log hn0]
    ring
  rw [primeTerm_zero_eq]
  have hd : ArithmeticFunction.vonMangoldt n / Real.sqrt n ≤ (n : ℝ) :=
    (div_le_self ArithmeticFunction.vonMangoldt_nonneg hs1).trans (hΛ.trans hLn)
  calc ArithmeticFunction.vonMangoldt n / Real.sqrt n * Real.exp (-((6 : ℝ) ^ 2 * L ^ 2) / 4)
      ≤ (n : ℝ) * (1 / (n : ℝ) ^ 3) :=
        mul_le_mul hd (hE.trans_eq hE3) (Real.exp_pos _).le hn0.le
    _ = 1 / (n : ℝ) ^ 2 := by field_simp

/-- **`B(6) ≤ π²/6`.** -/
theorem primeB_six_le : primeB 6 ≤ Real.pi ^ 2 / 6 :=
  hasSum_le primeTerm_six_le (summable_primeTerm_zero (by norm_num)).hasSum hasSum_zeta_two

/-- **`Φ > 0` on `[6, 10]`, for `c ≥ 10³`.** -/
theorem Phi_pos_of_ge_six {a e c S : ℝ} (he0 : 0 ≤ e) (he : e ≤ 1 / 20) (ha : a ≤ 9 / 2)
    (hc : 1000 ≤ c) (h6 : 6 ≤ S) (h10 : S ≤ 10) : 0 < Phi a e c S := by
  have hpi3 := Real.pi_gt_three
  have hpi4 := Real.pi_lt_d4
  set x := c - 6 * S with hx
  have hx940 : (940 : ℝ) ≤ x := by rw [hx]; linarith
  have hxp : 0 < x := by linarith
  have hB : primeB S ≤ Real.pi ^ 2 / 6 :=
    (asymB_primeB_anti (by norm_num) h6).trans primeB_six_le
  have hpisq : Real.pi ^ 2 / 6 ≤ 1.65 := by nlinarith [Real.pi_pos]
  have hlog : (6 : ℝ) ≤ Real.log (x / 2) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have h := Real.exp_one_lt_d9
    have hp := Real.exp_one_pow 6
    have h4 : Real.exp 1 ^ 6 ≤ (2.7183 : ℝ) ^ 6 := pow_le_pow_left₀ (Real.exp_pos _).le (by linarith) 6
    rw [hp] at h4
    norm_num at h4 ⊢
    linarith
  have hinv : 1 / x ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hlogpi : Real.log Real.pi ≤ 1.39 := by
    have h1 : Real.log Real.pi ≤ Real.log 4 := Real.log_le_log (by positivity) (by linarith)
    have h2 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have := log2_hi
    linarith
  unfold Phi
  rw [← hx, fine_eq a e hxp]
  have hL : (5.99 : ℝ) ≤ Real.log (x / 2) - 1 / x := by norm_num at hinv ⊢; linarith
  have hm1 : (0.95 : ℝ) * 5.99 ≤ (1 - e) * (Real.log (x / 2) - 1 / x) :=
    mul_le_mul (by norm_num at he ⊢; linarith) hL (by norm_num) (by norm_num at he ⊢; linarith)
  have hm2 : (a + 1) * e ≤ 5.5 * (1 / 20) :=
    (mul_le_mul_of_nonneg_right (by linarith) he0).trans
      (mul_le_mul_of_nonneg_left he (by norm_num))
  norm_num at hm1 hm2 hpisq hlogpi ⊢
  linarith

/-- **`S₀(c)` exists and is the only root on `[0.03, 10]`.** The one sign computed in balls is
`Φ(S_lo, c) ≤ 0`; the sign above is proved. -/
theorem S0_existsUnique {a e c S_lo : ℝ} (he0 : 0 ≤ e) (he : e ≤ 1 / 20) (ha : a ≤ 9 / 2)
    (hc : 1000 ≤ c) (hlo : S_lo ∈ Set.Icc (0.03 : ℝ) 6) (hneg : Phi a e c S_lo ≤ 0) :
    ∃! S, S ∈ Set.Icc (0.03 : ℝ) 10 ∧ Phi a e c S = 0 := by
  have he1 : e < 1 := by linarith
  have hsix := Phi_pos_of_ge_six (a := a) he0 he ha hc le_rfl (by norm_num)
  have hcont : ContinuousOn (Phi a e c) (Set.Icc S_lo 6) :=
    (Phi_continuousOn hc).mono fun S hS => ⟨hlo.1.trans hS.1, hS.2.trans (by norm_num)⟩
  obtain ⟨S, hS, hS0⟩ := intermediate_value_Icc hlo.2 hcont ⟨hneg, hsix.le⟩
  refine ⟨S, ⟨⟨hlo.1.trans hS.1, hS.2.trans (by norm_num)⟩, hS0⟩, ?_⟩
  rintro S' ⟨hS', hS'0⟩
  have hle6 : S' ≤ 6 := by
    by_contra h
    push Not at h
    have := Phi_pos_of_ge_six (a := a) he0 he ha hc h.le hS'.2
    linarith
  exact (Phi_strictMono he0 he1 hc).injOn ⟨hS'.1, hle6⟩ ⟨hlo.1.trans hS.1, hS.2⟩ (hS'0.trans hS0.symm)

/-! ## 3. Lemma W′ with the majorant `B̄` -/

/-- `f(X) = X^{−1/2} e^{−S² log² X/4}`. -/
noncomputable def fX (N : ℕ) (S : ℝ) : ℝ :=
  (Real.sqrt N)⁻¹ * Real.exp (-(S ^ 2 * Real.log N ^ 2) / 4)

/-- `∫_{log X}^∞ e^{u/2 − S²u²/4} du`. -/
noncomputable def tailI (N : ℕ) (S : ℝ) : ℝ :=
  ∫ u in Set.Ioi (Real.log N), Real.exp (u / 2 - S ^ 2 * u ^ 2 / 4)

/-- **The majorant of Theorem W**, without any certificate: head to `X = N`, closed tail. -/
noncomputable def Bbar (N : ℕ) (θ ψ S : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (N + 1), primeTerm S 0 n + (-ψ * fX N S + θ * (N * fX N S + tailI N S))

lemma tail_integrable (N : ℕ) {S : ℝ} (hS : 0 < S) :
    MeasureTheory.IntegrableOn (fun u : ℝ => Real.exp (u / 2 - S ^ 2 * u ^ 2 / 4))
      (Set.Ioi (Real.log N)) := by
  have hb : 0 < S ^ 2 / 4 := by positivity
  have h := ((integrable_exp_neg_mul_sq hb).comp_sub_right (1 / S ^ 2)).const_mul
    (Real.exp (1 / (4 * S ^ 2)))
  refine (h.congr (Filter.Eventually.of_forall fun u => ?_)).integrableOn
  simp only
  rw [← Real.exp_add]
  congr 1
  field_simp
  ring

lemma fX_anti (N : ℕ) {S₁ S₂ : ℝ} (h1 : 0 < S₁) (h12 : S₁ ≤ S₂) : fX N S₂ ≤ fX N S₁ := by
  unfold fX
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  have : S₁ ^ 2 ≤ S₂ ^ 2 := pow_le_pow_left₀ h1.le h12 2
  have := mul_le_mul_of_nonneg_right this (sq_nonneg (Real.log N))
  linarith

lemma tailI_anti (N : ℕ) {S₁ S₂ : ℝ} (h1 : 0 < S₁) (h12 : S₁ ≤ S₂) : tailI N S₂ ≤ tailI N S₁ := by
  unfold tailI
  refine MeasureTheory.setIntegral_mono_on (tail_integrable N (h1.trans_le h12))
    (tail_integrable N h1) measurableSet_Ioi fun u _ => Real.exp_le_exp.mpr ?_
  have : S₁ ^ 2 ≤ S₂ ^ 2 := pow_le_pow_left₀ h1.le h12 2
  have := mul_le_mul_of_nonneg_right this (sq_nonneg u)
  linarith

/-- `B̄(S₁) − B̄(S₂)` is at least the same difference on `n = 2`: the tail decreases in `S`. -/
lemma Bbar_diff_ge {N : ℕ} {θ ψ S₁ S₂ : ℝ} (hN : 2 ≤ N) (hθ : 0 ≤ θ) (hψ : ψ ≤ θ * N)
    (h1 : 0 < S₁) (h12 : S₁ ≤ S₂) :
    primeTerm S₁ 0 2 - primeTerm S₂ 0 2 ≤ Bbar N θ ψ S₁ - Bbar N θ ψ S₂ := by
  have hsum : primeTerm S₁ 0 2 - primeTerm S₂ 0 2
      ≤ ∑ n ∈ Finset.range (N + 1), primeTerm S₁ 0 n - ∑ n ∈ Finset.range (N + 1), primeTerm S₂ 0 n := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.single_le_sum (f := fun n => primeTerm S₁ 0 n - primeTerm S₂ 0 n)
      (fun n _ => sub_nonneg.mpr (primeTerm_anti h1 h12 n)) (Finset.mem_range.mpr (by omega))
  have hf := fX_anti N h1 h12
  have hI := tailI_anti N h1 h12
  have hc : 0 ≤ θ * N - ψ := by linarith
  have h3 := mul_le_mul_of_nonneg_left hf hc
  have h4 := mul_le_mul_of_nonneg_left hI hθ
  unfold Bbar
  nlinarith

/-- The derivative argument of Lemma W′, for any `B′` that loses at least the term `n = 2`. -/
theorem fine_sub_lt_of_gain {a e κ c S₁ S₂ : ℝ} {B' : ℝ → ℝ} (h12 : S₁ < S₂)
    (hx : ∀ S ∈ Set.Icc S₁ S₂, 0 < c - κ * S)
    (hgain : ∀ S ∈ Set.Icc S₁ S₂,
      (1 - e) * κ * (1 / (c - κ * S) + 1 / (c - κ * S) ^ 2)
        < S * (Real.log 2 ^ 3 / Real.sqrt 2) * Real.exp (-(S ^ 2 * Real.log 2 ^ 2) / 4))
    (hb : primeTerm S₁ 0 2 - primeTerm S₂ 0 2 ≤ B' S₁ - B' S₂) :
    fine a e (c - κ * S₁) - 2 * B' S₁ < fine a e (c - κ * S₂) - 2 * B' S₂ := by
  let h : ℝ → ℝ := fun S => fine a e (c - κ * S) - 2 * primeTerm S 0 2
  have hder : ∀ S ∈ Set.Icc S₁ S₂, HasDerivAt h
      (-((1 - e) * κ * (1 / (c - κ * S) + 1 / (c - κ * S) ^ 2))
        + S * (Real.log 2 ^ 3 / Real.sqrt 2) * Real.exp (-(S ^ 2 * Real.log 2 ^ 2) / 4)) S := by
    intro S hS
    have hxp := hx S hS
    have hxd : HasDerivAt (fun s : ℝ => c - κ * s) (-κ) S := by
      simpa using ((hasDerivAt_id S).const_mul κ).const_sub c
    have hinv : HasDerivAt (fun s : ℝ => 1 / (c - κ * s)) (κ / (c - κ * S) ^ 2) S := by
      have := (hasDerivAt_const S (1 : ℝ)).fun_div hxd hxp.ne'
      convert this using 1
      ring
    have hexpd : HasDerivAt (fun s : ℝ => Real.exp (-(s ^ 2 * Real.log 2 ^ 2) / 4))
        (Real.exp (-(S ^ 2 * Real.log 2 ^ 2) / 4) * (-(2 * S * Real.log 2 ^ 2) / 4)) S := by
      have hq : HasDerivAt (fun s : ℝ => -(s ^ 2 * Real.log 2 ^ 2) / 4)
          (-(2 * S * Real.log 2 ^ 2) / 4) S := by
        have := ((hasDerivAt_pow 2 S).mul_const (Real.log 2 ^ 2)).neg.div_const 4
        convert this using 1
        simp
      exact hq.exp
    have hpi := Real.pi_pos
    have hl1 : HasDerivAt (fun s : ℝ => Real.log ((c - κ * s) / (2 * Real.pi)))
        ((-κ / (2 * Real.pi)) / ((c - κ * S) / (2 * Real.pi))) S :=
      (hxd.div_const _).log (by positivity)
    have hl2 : HasDerivAt (fun s : ℝ => Real.log ((c - κ * s) / 2))
        ((-κ / 2) / ((c - κ * S) / 2)) S :=
      (hxd.div_const _).log (by positivity)
    have hfun : h = fun s => Real.log ((c - κ * s) / (2 * Real.pi)) - 1 / (c - κ * s)
        - (Real.log ((c - κ * s) / 2) - 1 / (c - κ * s) + a + 1) * e
        - 2 * (Real.log 2 / Real.sqrt 2 * Real.exp (-(s ^ 2 * Real.log 2 ^ 2) / 4)) := by
      funext s
      simp only [h, fine, primeTerm_two]
    have hall := ((hl1.fun_sub hinv).fun_sub (((hl2.fun_sub hinv).add_const a).add_const 1
      |>.mul_const e)).fun_sub ((hexpd.const_mul (Real.log 2 / Real.sqrt 2)).const_mul 2)
    rw [hfun]
    convert hall using 1
    have hs2 : Real.sqrt 2 ≠ 0 := by positivity
    have hxne := hxp.ne'
    field_simp
    ring
  have hmono : StrictMonoOn h (Set.Icc S₁ S₂) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc S₁ S₂) ?_ ?_
    · intro S hS
      exact (hder S hS).continuousAt.continuousWithinAt
    · intro S hS
      have hS' := interior_subset hS
      rw [(hder S hS').deriv]
      linarith [hgain S hS']
  have hlt := hmono (Set.left_mem_Icc.mpr h12.le) (Set.right_mem_Icc.mpr h12.le) h12
  simp only [h] at hlt
  linarith

/-- **Lemma W′ with the majorant `B̄`.** `hψ`, `ψ̲(X) ≤ θX`, holds since `ψ̲(X) ≤ ψ(X) ≤ θX`. -/
theorem Phibar_strictMono {a e c θ ψ : ℝ} {N : ℕ} (he0 : 0 ≤ e) (he1 : e < 1) (hc : 1000 ≤ c)
    (hN : 2 ≤ N) (hθ : 0 ≤ θ) (hψ : ψ ≤ θ * N) :
    StrictMonoOn (fun S => fine a e (c - 6 * S) - 2 * Bbar N θ ψ S) (Set.Icc 0.03 6) := by
  intro S₁ h1 S₂ h2 h12
  have hS₁ : 0 < S₁ := by linarith [h1.1]
  refine fine_sub_lt_of_gain (κ := 6) (B' := Bbar N θ ψ) h12 (fun S hS => ?_) (fun S hS => ?_)
    (Bbar_diff_ge hN hθ hψ hS₁ h12.le)
  · have := hS.2.trans h2.2
    linarith
  · have hS0 : (0.03 : ℝ) ≤ S := h1.1.trans hS.1
    have hS6 : S ≤ 6 := hS.2.trans h2.2
    exact (loss_lt he0 he1 hc hS6).trans (gain_ge hS0 hS6)

/-! ## 4. `B ≤ B̄`, by summation by parts -/

lemma fX_eq_w (N : ℕ) (hN : 1 ≤ N) (S : ℝ) : fX N S = asymB_w S N := by
  have hn' : (0 : ℝ) < N := by exact_mod_cast hN
  unfold fX asymB_w
  have hsq : Real.sqrt N = Real.exp (Real.log N / 2) := by
    rw [Real.exp_half, Real.exp_log hn']
  rw [hsq, ← Real.exp_neg, ← Real.exp_add]
  congr 1
  ring

lemma sum_range_eq_Ioc (S : ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), primeTerm S 0 i = ∑ i ∈ Finset.Ioc 1 n, primeTerm S 0 i := by
  symm
  apply Finset.sum_subset (fun i hi => by simp at hi ⊢; omega)
  intro i hi hi'
  have : i ≤ 1 := by simp at hi hi'; omega
  interval_cases i <;> simp [primeTerm]

/-- **The tail above `N`**, from `ψ(t) ≤ θt` for `t ≥ N`. -/
lemma tail_le {S θ : ℝ} {N M : ℕ} (hS : 0 < S) (hN : 1 ≤ N) (hNM : N ≤ M)
    (hθ : ∀ t : ℝ, (N : ℝ) ≤ t → Chebyshev.psi t ≤ θ * t) :
    ∑ k ∈ Finset.Ioc N M, primeTerm S 0 k
      ≤ -(Chebyshev.psi N) * fX N S + θ * (N * fX N S + tailI N S) := by
  set a : ℝ := (N : ℝ) with hadef
  set b : ℝ := (M : ℝ) with hbdef
  have ha : (1 : ℝ) ≤ a := by rw [hadef]; exact_mod_cast hN
  have hab : a ≤ b := by rw [hadef, hbdef]; exact_mod_cast hNM
  have hb : (1 : ℝ) ≤ b := ha.trans hab
  have hθ0 : 0 ≤ θ := by
    by_contra h
    push Not at h
    have h1 := hθ a le_rfl
    have h2 := Chebyshev.psi_nonneg a
    nlinarith
  have hA := asymB_abel S b hb
  have hB := asymB_abel S a ha
  rw [hbdef, Nat.floor_natCast] at hA
  rw [hadef, Nat.floor_natCast] at hB
  rw [← hbdef] at hA
  rw [← hadef] at hB
  have hsplit := Finset.sum_Ioc_consecutive (fun k => primeTerm S 0 k) hN hNM
  have hsub : Set.uIcc a b ⊆ Set.uIcc 1 b := by
    rw [Set.uIcc_of_le hab, Set.uIcc_of_le hb]
    exact Set.Icc_subset_Icc ha le_rfl
  have hmab : IntervalIntegrable (fun t => asymB_m S t * Chebyshev.psi t) MeasureTheory.volume a b :=
    (asymB_int_mpsi S b hb).mono_set hsub
  have hadd := intervalIntegral.integral_add_adjacent_intervals (asymB_int_mpsi S a ha) hmab
  -- the integral above `a`
  have hcont : ContinuousOn (fun t => t * asymB_m S t) (Set.Icc 1 b) :=
    continuousOn_id.mul (asymB_m_contOn S b)
  have htm_b : IntervalIntegrable (fun t => t * asymB_m S t) MeasureTheory.volume 1 b :=
    hcont.intervalIntegrable_of_Icc hb
  have htm_a : IntervalIntegrable (fun t => t * asymB_m S t) MeasureTheory.volume 1 a :=
    (hcont.mono (Set.Icc_subset_Icc le_rfl hab)).intervalIntegrable_of_Icc ha
  have htm_ab : IntervalIntegrable (fun t => θ * (t * asymB_m S t)) MeasureTheory.volume a b :=
    ((hcont.mono (Set.Icc_subset_Icc ha le_rfl)).intervalIntegrable_of_Icc hab).const_mul θ
  have hmono : ∫ t in a..b, asymB_m S t * Chebyshev.psi t ≤ ∫ t in a..b, θ * (t * asymB_m S t) := by
    refine intervalIntegral.integral_mono_on hab hmab htm_ab fun t ht => ?_
    have hm := asymB_m_nonneg S t (ha.trans ht.1)
    have := mul_le_mul_of_nonneg_left (hθ t ht.1) hm
    nlinarith
  rw [intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_interval_sub_left htm_b htm_a,
    asymB_int_tm S b hb, asymB_int_tm S a ha] at hmono
  -- `∫_a^b w ≤ tailI`
  have hw_b := asymB_subst S b hb
  have hw_a := asymB_subst S a ha
  have hφ := asymB_phi_integrable S hS
  have hlog : Real.log a ≤ Real.log b := Real.log_le_log (by linarith) hab
  have hφab : (∫ u in (0 : ℝ)..Real.log b, asymB_phi S u) - ∫ u in (0 : ℝ)..Real.log a, asymB_phi S u
      = ∫ u in Real.log a..Real.log b, asymB_phi S u :=
    intervalIntegral.integral_interval_sub_left hφ.intervalIntegrable hφ.intervalIntegrable
  have htail : ∫ u in Real.log a..Real.log b, asymB_phi S u ≤ tailI N S := by
    rw [intervalIntegral.integral_of_le hlog]
    have e : tailI N S = ∫ u in Set.Ioi (Real.log a), asymB_phi S u := by
      unfold tailI asymB_phi
      rfl
    rw [e]
    exact MeasureTheory.setIntegral_mono_set hφ.integrableOn
      (Filter.Eventually.of_forall fun u => by simp only [Pi.zero_apply, asymB_phi]; positivity)
      Set.Ioc_subset_Ioi_self.eventuallyLE
  have hwb := asymB_w_pos S b
  have hψb := mul_le_mul_of_nonneg_left (hθ b (by rw [hadef, hbdef]; exact_mod_cast hNM)) hwb.le
  have hfa : fX N S = asymB_w S a := by rw [hadef]; exact fX_eq_w N hN S
  rw [hfa]
  have hI := mul_le_mul_of_nonneg_left htail hθ0
  have key : ∑ k ∈ Finset.Ioc N M, primeTerm S 0 k
      = asymB_w S b * Chebyshev.psi b - asymB_w S a * Chebyshev.psi a
        + ∫ t in a..b, asymB_m S t * Chebyshev.psi t := by
    simp only at hsplit
    linarith
  rw [key]
  nlinarith

/-- **`B(S) ≤ B̄(S)`**, the majorant of Theorem W: head to `N`, closed tail, as soon as
`ψ(t) ≤ θt` for `t ≥ N` and `ψ̲ ≤ ψ(N)`. -/
theorem primeB_le_Bbar {S θ ψ : ℝ} {N : ℕ} (hS : 0 < S) (hN : 1 ≤ N)
    (hθ : ∀ t : ℝ, (N : ℝ) ≤ t → Chebyshev.psi t ≤ θ * t) (hψ : ψ ≤ Chebyshev.psi N) :
    primeB S ≤ Bbar N θ ψ S := by
  apply Real.tsum_le_of_sum_range_le (primeTerm_zero_nonneg S)
  intro n
  have hM : N ≤ max n N := le_max_right n N
  have h1 : ∑ i ∈ Finset.range n, primeTerm S 0 i ≤ ∑ i ∈ Finset.range (max n N + 1), primeTerm S 0 i :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => by simp at hi ⊢; omega)
      (fun i _ _ => primeTerm_zero_nonneg S i)
  rw [sum_range_eq_Ioc] at h1
  have h2 := Finset.sum_Ioc_consecutive (fun k => primeTerm S 0 k) hN hM
  have h3 := tail_le (S := S) hS hN hM hθ
  have hf : 0 ≤ fX N S := by unfold fX; positivity
  have h4 : -(Chebyshev.psi N) * fX N S ≤ -ψ * fX N S := by nlinarith
  unfold Bbar
  rw [sum_range_eq_Ioc S N]
  simp only at h2
  linarith

/-- `θ_X = log 4 · (1 + log₂ X/√X)`. -/
noncomputable def thetaXe (X : ℝ) : ℝ := Real.log 4 * (1 + Real.logb 2 X / Real.sqrt X)

/-- **`ψ(t) ≤ θ_X t` for `t ≥ X ≥ e²`**, from Mathlib's `Chebyshev.psi_le`. -/
theorem psi_le_thetaX {X t : ℝ} (hX : Real.exp 2 ≤ X) (ht : X ≤ t) :
    Chebyshev.psi t ≤ thetaXe X * t := by
  have he : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
  have hX1 : 1 ≤ X := he.trans hX
  have ht1 : 1 ≤ t := hX1.trans ht
  have ht0 : 0 < t := by linarith
  have hX0 : 0 < Real.sqrt X := Real.sqrt_pos.mpr (by linarith)
  have hs0 : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
  have hψ := Chebyshev.psi_le ht1
  have hanti := Real.log_div_sqrt_antitoneOn (show X ∈ {x : ℝ | Real.exp 2 ≤ x} from hX)
    (show t ∈ {x : ℝ | Real.exp 2 ≤ x} from hX.trans ht) ht
  simp only at hanti
  have hss : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht0.le
  have hkey : Real.sqrt t * Real.log t ≤ t * (Real.log X / Real.sqrt X) := by
    have h1 := mul_le_mul_of_nonneg_left hanti ht0.le
    have e : t * (Real.log t / Real.sqrt t) = Real.sqrt t * Real.log t := by
      calc t * (Real.log t / Real.sqrt t) = (Real.sqrt t * Real.sqrt t) * (Real.log t / Real.sqrt t) := by
            rw [hss]
        _ = Real.sqrt t * Real.log t := by field_simp
    linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have e4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have eθ : thetaXe X * t = Real.log 4 * t + 2 * (t * (Real.log X / Real.sqrt X)) := by
    unfold thetaXe Real.logb
    rw [e4]
    field_simp
  rw [eθ]
  have : Real.sqrt t * Real.log t = t.sqrt * t.log := rfl
  linarith

lemma exp_two_le_eight : Real.exp 2 ≤ 8 := by
  have h := Real.exp_one_lt_d9
  have hp := Real.exp_one_pow 2
  have h4 : Real.exp 1 ^ 2 ≤ (2.7183 : ℝ) ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le (by linarith) 2
  rw [hp] at h4
  norm_num at h4 ⊢
  linarith

/-- **`B(S) ≤ B̄(S)` with `θ = θ_N` and `ψ̲ = ψ(N)`, `N ≥ 8`: no hypothesis.** -/
theorem primeB_le_Bbar_thetaX {S : ℝ} {N : ℕ} (hS : 0 < S) (hN : 8 ≤ N) :
    primeB S ≤ Bbar N (thetaXe N) (Chebyshev.psi N) S := by
  have hN8 : (8 : ℝ) ≤ N := by exact_mod_cast hN
  exact primeB_le_Bbar hS (by omega)
    (fun t ht => psi_le_thetaX (exp_two_le_eight.trans hN8) ht) le_rfl

/-! ## Controls: what fails without a hypothesis -/

/-- `Phi_pos_of_ge_six` needs `c` large in `fine`: at `x = 1`, with `e = 0` and `B ≥ 0`, the bracket
without `B` is negative. -/
example : fine 0 0 1 < 0 := by
  unfold fine
  have hpi := Real.pi_gt_three
  have : Real.log (1 / (2 * Real.pi)) < 0 :=
    Real.log_neg (by positivity) (by rw [div_lt_one (by positivity)]; linarith)
  norm_num at this ⊢
  linarith

end Topimatic.EmergenceAlign

