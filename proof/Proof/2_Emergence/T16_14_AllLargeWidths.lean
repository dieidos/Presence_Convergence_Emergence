/- Principal attachment: T16; location: Proof.
Used by the 33 anchors: none; support of T16, imported by its link T16_47_Link (not a proved step of the path). -/
import Proof.«5_The_P_cycle».«51_Barrier_for_upper_bounds».T04_08_WidthSign
import Proof.«5_The_P_cycle».«51_Barrier_for_upper_bounds».T04_01_PropositionN

/-!
# Theorem E (iv) from `c = 10³`, with no hypothesis

No `sorry`, no `axiom`, no `native_decide`, no ball computation.

`SignW.index_W_zeta_exp` gives `k_S(c) > 0` for `S ≥ S₀(c)` only above `H(6) ≤ e²⁴`: above `S = 6`
it uses the notch ½ at the constant index `6` (`HalfNotchThreshold.half_notch_pos`), whose height is
`H(6)`. Between `10³` and `H(6)`, a width `S_a ≤ 6` admissible at every
centre is required. This file removes both: for every `c ≥ 10³` and every `S ≥ S₀(c)`, under `ExplicitFormula`
only, `k_S(c) > 0`. Three ranges of widths:

* `[S₀(c), 6]`: Lemmas W′ and W″ (as in `k_pos_above_cran_small`), from the sign fact
  `signCertificate_W`;
* `[6, 100]`: Theorem W itself at `κ = 6`: the window `c − 6S ≥ 400`, and `Φ(S, c) > 2`
  (`Phi_gt_two`), with `B(S) ≤ π²/48` for `S ≥ 6` (`primeB_le_of_six`);
* `[100, ∞)`: the fold of `HalfNotchBound`, with a sharper Binet bound. `Re ψ(¼ + iy)` is at least
  `log(1 + |y|) − ½ − (C_ψ − ½)·e·e^{−y²/9}` for every `y` (`binetG_ge_bump`): Binet for `|y| ≥ 3`,
  the crude bound `−C_ψ` below, paid by a Gaussian bump of integral `6√π`. Hence
  `archTerm S c ≥ (S/2√π)(½ log(1 + |c|) − ½) − 3(C_ψ − ½)e/√π` (`arch_ge_bump`), and for
  `S ≥ 100`, `|c| ≥ 10³` the bracket wins (`k_pos_fold`).

Results: `k_pos_W_all` (any spectrum with the explicit formula), `index_W_all`, and for ζ,
with no hypothesis: `index_W_all_c`, `index_W_zeta_1000`, `hand_W_zeta_1000`.
-/

open Topimatic Topimatic.Fine Topimatic.EmergenceBound Topimatic.EmergenceWPrime
  Topimatic.EmergenceWDomain Topimatic.EmergenceAlign Topimatic.HalfNotchBound Topimatic.HalfNotchThreshold
  Topimatic.EmergenceWSmall Topimatic.SignW MeasureTheory

noncomputable section

namespace Topimatic.WRange

variable {ι : Type*}

/-! ## Numbers -/

lemma log_thousand_ge : (6.9 : ℝ) ≤ Real.log 1000 := by
  have h1 : Real.log (1024 / 1000) ≤ 1024 / 1000 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num)] at h1
  have h2 : Real.log 1024 = 10 * Real.log 2 := by
    rw [show (1024 : ℝ) = 2 ^ 10 by norm_num, Real.log_pow]; norm_num
  have := log2_lo
  linarith

lemma log_pi_le : Real.log Real.pi ≤ 1.39 := by
  have hpi4 := Real.pi_lt_d4
  have h1 : Real.log Real.pi ≤ Real.log 4 := Real.log_le_log Real.pi_pos (by linarith)
  have h2 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have := log2_hi
  linarith

/-! ## `B(S) ≤ π²/48` for `S ≥ 6` -/

/-- Termwise: `a_n(S) ≤ 1/(8n²)` for `S ≥ 6`. -/
lemma primeTerm_le_of_six {S : ℝ} (hS : 6 ≤ S) (n : ℕ) :
    primeTerm S 0 n ≤ 1 / 8 * (1 / (n : ℝ) ^ 2) := by
  by_cases hn : n ≤ 1
  · interval_cases n
    · simp [primeTerm_zero_eq]
    · simp [primeTerm_zero_eq]
  push Not at hn
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hL2 : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) hn2
  have hL0 : (2 / 3 : ℝ) ≤ Real.log n := by linarith [log2_lo]
  have hLn : Real.log n ≤ n := Real.log_le_self hn0.le
  have hΛ : ArithmeticFunction.vonMangoldt n ≤ Real.log n := ArithmeticFunction.vonMangoldt_le_log
  have hs1 : 1 ≤ Real.sqrt n := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by linarith)
  have hS2 : 36 ≤ S ^ 2 := by nlinarith
  have hE : Real.exp (-(S ^ 2 * Real.log n ^ 2) / 4) ≤ Real.exp (-(6 * Real.log n)) := by
    apply Real.exp_le_exp.mpr
    have h1 : 36 * Real.log n ^ 2 ≤ S ^ 2 * Real.log n ^ 2 :=
      mul_le_mul_of_nonneg_right hS2 (sq_nonneg _)
    have h2 : 6 * Real.log n ≤ 9 * Real.log n ^ 2 := by nlinarith
    linarith
  have hE6 : Real.exp (-(6 * Real.log n)) = 1 / (n : ℝ) ^ 6 := by
    rw [Real.exp_neg, ← one_div,
      show 6 * Real.log n = Real.log ((n : ℝ) ^ 6) by rw [Real.log_pow]; norm_num,
      Real.exp_log (by positivity)]
  rw [primeTerm_zero_eq]
  have hd : ArithmeticFunction.vonMangoldt n / Real.sqrt n ≤ (n : ℝ) :=
    (div_le_self ArithmeticFunction.vonMangoldt_nonneg hs1).trans (hΛ.trans hLn)
  have key : (n : ℝ) * (1 / (n : ℝ) ^ 6) ≤ 1 / 8 * (1 / (n : ℝ) ^ 2) := by
    have e1 : (n : ℝ) * (1 / (n : ℝ) ^ 6) = 1 / (n : ℝ) ^ 5 := by
      rw [mul_one_div, div_eq_div_iff (by positivity) (by positivity)]
      ring
    have e2 : (1 : ℝ) / 8 * (1 / (n : ℝ) ^ 2) = 1 / (8 * (n : ℝ) ^ 2) := by ring
    rw [e1, e2, div_le_div_iff₀ (by positivity) (by positivity)]
    have h8 : (8 : ℝ) ≤ (n : ℝ) ^ 3 := by nlinarith
    have h3 : (8 : ℝ) * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 * (n : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right h8 (sq_nonneg _)
    calc 1 * (8 * (n : ℝ) ^ 2) = 8 * (n : ℝ) ^ 2 := by ring
      _ ≤ (n : ℝ) ^ 3 * (n : ℝ) ^ 2 := h3
      _ = 1 * (n : ℝ) ^ 5 := by ring
  calc ArithmeticFunction.vonMangoldt n / Real.sqrt n * Real.exp (-(S ^ 2 * Real.log n ^ 2) / 4)
      ≤ (n : ℝ) * (1 / (n : ℝ) ^ 6) :=
        mul_le_mul hd (hE.trans_eq hE6) (Real.exp_pos _).le hn0.le
    _ ≤ 1 / 8 * (1 / (n : ℝ) ^ 2) := key

/-- **`B(S) ≤ π²/48`** for `S ≥ 6`. -/
theorem primeB_le_of_six {S : ℝ} (hS : 6 ≤ S) : primeB S ≤ Real.pi ^ 2 / 48 := by
  have h := hasSum_le (primeTerm_le_of_six hS) (summable_primeTerm_zero (by linarith)).hasSum
    (hasSum_zeta_two.mul_left (1 / 8))
  unfold primeB
  calc _ ≤ 1 / 8 * (Real.pi ^ 2 / 6) := h
    _ = Real.pi ^ 2 / 48 := by ring

lemma two_primeB_le {S : ℝ} (hS : 6 ≤ S) : 2 * primeB S ≤ 0.42 := by
  have h := primeB_le_of_six hS
  have hpi4 := Real.pi_lt_d4
  have : Real.pi ^ 2 / 48 ≤ 0.21 := by nlinarith [Real.pi_pos]
  linarith

/-! ## Widths `[6, 100]`: Theorem W in its window -/

/-- **`Φ(S, c) > 2`** for `c ≥ 10³` and `6 ≤ S ≤ 100`: the window `c − 6S ≥ 400`. -/
theorem Phi_gt_two {c S : ℝ} (hc : 1000 ≤ c) (h6 : 6 ≤ S) (h100 : S ≤ 100) :
    2 < Phi aPsi (erfcB 6) c S := by
  have he0 := erfcB_nonneg 6
  have he := erfcB_six_le
  have ha := WSeams.aPsi_le
  have hB := two_primeB_le h6
  have hlogpi := log_pi_le
  set x := c - 6 * S with hx
  have hx400 : (400 : ℝ) ≤ x := by rw [hx]; linarith
  have hxp : 0 < x := by linarith
  have hlog : (5 : ℝ) ≤ Real.log (x / 2) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have h := Real.exp_one_lt_d9
    have hp := Real.exp_one_pow 5
    have h4 : Real.exp 1 ^ 5 ≤ (2.7183 : ℝ) ^ 5 :=
      pow_le_pow_left₀ (Real.exp_pos _).le (by linarith) 5
    rw [hp] at h4
    norm_num at h4 ⊢
    linarith
  have hinv : 1 / x ≤ 1 / 400 := one_div_le_one_div_of_le (by norm_num) hx400
  unfold Phi
  rw [← hx, fine_eq _ _ hxp]
  have hL : (4.99 : ℝ) ≤ Real.log (x / 2) - 1 / x := by norm_num at hinv ⊢; linarith
  have hm1 : (0.95 : ℝ) * 4.99 ≤ (1 - erfcB 6) * (Real.log (x / 2) - 1 / x) :=
    mul_le_mul (by norm_num at he ⊢; linarith) hL (by norm_num) (by norm_num at he ⊢; linarith)
  have hm2 : (aPsi + 1) * erfcB 6 ≤ 5.5 * (1 / 20) :=
    (mul_le_mul_of_nonneg_right (by linarith) he0).trans
      (mul_le_mul_of_nonneg_left he (by norm_num))
  norm_num at hm1 hm2 hB hlogpi ⊢
  linarith

lemma exp_poles_le_one {c S : ℝ} (hc : 1000 ≤ c) :
    Real.exp ((1 / 4 - c ^ 2) / S ^ 2) ≤ 1 :=
  Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (sq_nonneg _))

/-- **Widths `[6, 100]`.** -/
theorem k_pos_window (Z : Spectrum ι) (hEF : ExplicitFormula Z) {c S : ℝ} (hc : 1000 ≤ c)
    (h6 : 6 ≤ S) (h100 : S ≤ 100) : 0 < k Z.γ S c := by
  have hΦ := Phi_gt_two hc h6 h100
  have hS0 : 0 < S := by linarith
  refine k_pos_of_Phi Z hEF ClauseC.binetBound hS0 (by linarith) ?_
  have hE := exp_poles_le_one (S := S) hc
  have hs := sqrt_pi_le_two
  have hf : 4 * Real.sqrt Real.pi / S ≤ 4 / 3 := by
    rw [div_le_iff₀ hS0]; linarith
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have h1 : 4 * Real.sqrt Real.pi / S * Real.exp ((1 / 4 - c ^ 2) / S ^ 2)
      ≤ 4 * Real.sqrt Real.pi / S * 1 := mul_le_mul_of_nonneg_left hE (by positivity)
  linarith

/-! ## Widths `[100, ∞)`: the fold, with Binet above `|y| = 3` -/

lemma Cpsi_ge_half : 1 / 2 ≤ Cpsi := by
  unfold Cpsi
  have := binet_aPsi_nonneg
  have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  linarith

/-- **Binet with a Gaussian bump.** For every real `y`,
`Re ψ(¼ + iy) ≥ log(1 + |y|) − ½ − (C_ψ − ½)·e·e^{−(y/3)²}`. -/
lemma binetG_ge_bump (y : ℝ) :
    Real.log (1 + |y|) - 1 / 2 - (Cpsi - 1 / 2) * Real.exp 1 * Real.exp (-(y / 3) ^ 2)
      ≤ binetG y := by
  have hC := Cpsi_ge_half
  have hD0 : 0 ≤ Cpsi - 1 / 2 := by linarith
  have hb0 : 0 ≤ (Cpsi - 1 / 2) * Real.exp 1 * Real.exp (-(y / 3) ^ 2) :=
    mul_nonneg (mul_nonneg hD0 (Real.exp_pos _).le) (Real.exp_pos _).le
  rcases le_total |y| 3 with h | h
  · have h1 := binetG_ge_log ClauseC.binetBound y
    have h2 : 1 ≤ Real.exp 1 * Real.exp (-(y / 3) ^ 2) := by
      rw [← Real.exp_add]
      apply Real.one_le_exp
      have hy2 : y ^ 2 ≤ 9 := by
        have := sq_abs y
        nlinarith [abs_nonneg y]
      have : (y / 3) ^ 2 = y ^ 2 / 9 := by ring
      rw [this]
      linarith
    have h3 : Cpsi - 1 / 2 ≤ (Cpsi - 1 / 2) * Real.exp 1 * Real.exp (-(y / 3) ^ 2) := by
      calc Cpsi - 1 / 2 = (Cpsi - 1 / 2) * 1 := by ring
        _ ≤ (Cpsi - 1 / 2) * (Real.exp 1 * Real.exp (-(y / 3) ^ 2)) :=
          mul_le_mul_of_nonneg_left h2 hD0
        _ = _ := by ring
    linarith
  · have h1 : 1 ≤ |y| := by linarith
    have hl := ClauseC.binetBound.lower |y| h1
    have hl' : Real.log |y| - 1 / (2 * |y|) ≤ binetG |y| := hl
    rw [binetG_abs] at hl'
    have hy0 : 0 < |y| := by linarith
    have hlog : Real.log (1 + |y|) ≤ Real.log |y| + 1 / |y| := by
      have := Real.log_le_sub_one_of_pos (show 0 < (1 + |y|) / |y| by positivity)
      rw [Real.log_div (by linarith) hy0.ne'] at this
      have e : (1 + |y|) / |y| - 1 = 1 / |y| := by
        rw [add_div, div_self hy0.ne']; ring
      linarith
    have hinv : 1 / |y| ≤ 1 / 3 := by
      rw [div_le_div_iff₀ hy0 (by norm_num)]; linarith
    have hinv2 : 1 / (2 * |y|) = (1 / |y|) / 2 := by ring
    linarith

lemma bump_integrable {S : ℝ} (_hS : 0 < S) (c : ℝ) :
    Integrable (fun r : ℝ => Real.exp (-((r - c) / S) ^ 2) * Real.exp (-((r - 0) / 6) ^ 2)) := by
  refine Integrable.mono' (gauss_integrable' (by norm_num : (0 : ℝ) < 6) 0)
    ((by fun_prop : Continuous fun r : ℝ =>
      Real.exp (-((r - c) / S) ^ 2) * Real.exp (-((r - 0) / 6) ^ 2)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun r => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
  exact mul_le_of_le_one_left (Real.exp_pos _).le
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _)))

lemma bump_int_le {S : ℝ} (_hS : 0 < S) (c : ℝ) :
    ∫ r : ℝ, Real.exp (-((r - c) / S) ^ 2) * Real.exp (-((r - 0) / 6) ^ 2)
      ≤ 6 * Real.sqrt Real.pi := by
  rw [← binet_int_h (by norm_num : (0 : ℝ) < 6) 0]
  refine integral_mono (bump_integrable _hS c) (gauss_integrable' (by norm_num) 0) (fun r => ?_)
  exact mul_le_of_le_one_left (Real.exp_pos _).le
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _)))

/-- **The archimedean term, folded, with Binet above `|y| = 3`:**
`archTerm S c ≥ (S/2√π)(½ log(1 + |c|) − ½) − 3(C_ψ − ½)e/√π`. -/
theorem arch_ge_bump {S : ℝ} (hS : 0 < S) (c : ℝ) :
    S / (2 * Real.sqrt Real.pi) * (Real.log (1 + |c|) / 2 - 1 / 2)
      - 3 * (Cpsi - 1 / 2) * Real.exp 1 / Real.sqrt Real.pi ≤ archTerm S c := by
  have hG := gauss_integrable' hS c
  have hbump := bump_integrable hS c
  have hf := integrable_hf hS c
  have hpt : ∀ r : ℝ, Real.exp (-((r - c) / S) ^ 2) * Real.log (1 + |r / 2|)
      - 1 / 2 * Real.exp (-((r - c) / S) ^ 2)
      - (Cpsi - 1 / 2) * Real.exp 1
        * (Real.exp (-((r - c) / S) ^ 2) * Real.exp (-((r - 0) / 6) ^ 2))
      ≤ Real.exp (-((r - c) / S) ^ 2) * binetG (r / 2) := by
    intro r
    have h := binetG_ge_bump (r / 2)
    have heq : (r / 2 / 3) ^ 2 = ((r - 0) / 6) ^ 2 := by ring
    rw [heq] at h
    have hp := Real.exp_pos (-((r - c) / S) ^ 2)
    calc _ = Real.exp (-((r - c) / S) ^ 2) * (Real.log (1 + |r / 2|) - 1 / 2
          - (Cpsi - 1 / 2) * Real.exp 1 * Real.exp (-((r - 0) / 6) ^ 2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h hp.le
  have int0 : Integrable (fun r : ℝ => Real.exp (-((r - c) / S) ^ 2) * Real.log (1 + |r / 2|)
      - 1 / 2 * Real.exp (-((r - c) / S) ^ 2)) := hf.sub (hG.const_mul (1 / 2))
  have int1 : Integrable (fun r : ℝ => Real.exp (-((r - c) / S) ^ 2) * Real.log (1 + |r / 2|)
      - 1 / 2 * Real.exp (-((r - c) / S) ^ 2)
      - (Cpsi - 1 / 2) * Real.exp 1
        * (Real.exp (-((r - c) / S) ^ 2) * Real.exp (-((r - 0) / 6) ^ 2))) :=
    int0.sub (hbump.const_mul ((Cpsi - 1 / 2) * Real.exp 1))
  have hlow := integral_mono int1 (integrable_hG ClauseC.binetBound hS c) hpt
  rw [integral_sub int0 (hbump.const_mul _),
    integral_sub hf (hG.const_mul (1 / 2)), integral_const_mul, integral_const_mul,
    binet_int_h hS c] at hlow
  have hfold := int_hf_ge hS c
  have hb := bump_int_le hS c
  have hD0 : 0 ≤ (Cpsi - 1 / 2) * Real.exp 1 :=
    mul_nonneg (by linarith [Cpsi_ge_half]) (Real.exp_pos _).le
  have hbD := mul_le_mul_of_nonneg_left hb hD0
  unfold archTerm
  simp_rw [binet_integrand]
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hpi2 : Real.pi = Real.sqrt Real.pi ^ 2 := (Real.sq_sqrt Real.pi_pos.le).symm
  have e : S / (2 * Real.sqrt Real.pi) * (Real.log (1 + |c|) / 2 - 1 / 2)
      - 3 * (Cpsi - 1 / 2) * Real.exp 1 / Real.sqrt Real.pi
      = 1 / (2 * Real.pi) * (Real.log (1 + |c|) * (S * Real.sqrt Real.pi) / 2
        - 1 / 2 * (S * Real.sqrt Real.pi)
        - (Cpsi - 1 / 2) * Real.exp 1 * (6 * Real.sqrt Real.pi)) := by
    rw [show (2 * Real.pi) = 2 * Real.sqrt Real.pi ^ 2 by rw [← hpi2]]
    field_simp
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- **Widths `[100, ∞)`**, at every centre `|c| ≥ 10³`. -/
theorem k_pos_fold (Z : Spectrum ι) (hEF : ExplicitFormula Z) {c S : ℝ} (hc : 1000 ≤ |c|)
    (h100 : 100 ≤ S) : 0 < k Z.γ S c := by
  have hS0 : 0 < S := by linarith
  have hk := k_ge_explicit Z hEF S hS0 c
  have harch := arch_ge_bump hS0 c
  have hpole := binet_pole_ge S c
  have hE : Real.exp ((1 / 4 - c ^ 2) / S ^ 2) ≤ 1 := by
    have : (1000 : ℝ) ≤ |c| := hc
    exact Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (by rw [← sq_abs]; nlinarith) (sq_nonneg _))
  have hB := two_primeB_le (show (6 : ℝ) ≤ S by linarith)
  have hL : (6.9 : ℝ) ≤ Real.log (1 + |c|) :=
    log_thousand_ge.trans (Real.log_le_log (by norm_num) (by linarith))
  have hlogpi := log_pi_le
  have ha := WSeams.aPsi_le
  have hl2 := log2_hi
  have he1 := Real.exp_one_lt_d9
  have hs := sqrt_pi_le_two
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hD : Cpsi - 1 / 2 ≤ 5.1933 := by unfold Cpsi; linarith
  have hD0 : 0 ≤ Cpsi - 1 / 2 := by linarith [Cpsi_ge_half]
  have hDe : (Cpsi - 1 / 2) * Real.exp 1 ≤ 5.1933 * 2.7183 :=
    mul_le_mul hD (by norm_num at he1 ⊢; linarith) (Real.exp_pos _).le (by norm_num)
  set X := Real.log (1 + |c|) / 2 - 1 / 2 - Real.log Real.pi - 2 * primeB S with hXdef
  have hX : (1.14 : ℝ) ≤ X := by rw [hXdef]; norm_num at hB hlogpi ⊢; linarith
  have hSX : (100 : ℝ) * 1.14 ≤ S * X := mul_le_mul h100 hX (by norm_num) (by linarith)
  have hin : (29 : ℝ) ≤ S * X - 6 * ((Cpsi - 1 / 2) * Real.exp 1) := by
    norm_num at hDe hSX ⊢; linarith
  have hq : (1 : ℝ) / 4 ≤ 1 / (2 * Real.sqrt Real.pi) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
  have hqin : (1 : ℝ) / 4 * 29 ≤ 1 / (2 * Real.sqrt Real.pi)
      * (S * X - 6 * ((Cpsi - 1 / 2) * Real.exp 1)) :=
    mul_le_mul hq hin (by norm_num) (by positivity)
  have hid : 1 / (2 * Real.sqrt Real.pi) * (S * X - 6 * ((Cpsi - 1 / 2) * Real.exp 1))
      = S / (2 * Real.sqrt Real.pi) * (Real.log (1 + |c|) / 2 - 1 / 2)
        - 3 * (Cpsi - 1 / 2) * Real.exp 1 / Real.sqrt Real.pi
        - S / (2 * Real.sqrt Real.pi) * Real.log Real.pi
        - S / Real.sqrt Real.pi * primeB S := by
    rw [hXdef]
    field_simp
    ring
  linarith

/-! ## Theorem E (iv) from `c = 10³` -/

/-- **`k_S(c) > 0` for every `c ≥ 10³` and every `S ≥ S₀(c)`**, under `ExplicitFormula` only. -/
theorem k_pos_W_all (Z : Spectrum ι) (hEF : ExplicitFormula Z) {c : ℝ} (hc : 1000 ≤ c)
    {S : ℝ} (hS : S0W c ≤ S) : 0 < k Z.γ S c := by
  obtain ⟨hSI, hΦ⟩ := S0W_spec hc
  have h1 : 0 < S0W c := lt_of_lt_of_le (inv_log_pos hc) hSI.1
  have h2 := hSI.2
  have hcert := sign_of_ge_eta hc h1 hΦ.symm.le
  by_cases h6 : S ≤ 6
  · have hpos : 0 < Phi aPsi (erfcB 6) c (S0W c) := lt_trans (by positivity) hcert
    have hdom := dom_above_root binet_aPsi_nonneg (erfcB_nonneg 6) erfcB6_lt_one hc h1 hpos
    have hm := (Phi_strictMono_of_dom (a := aPsi) erfcB6_lt_one h1 hdom).monotoneOn
      ⟨le_rfl, h2⟩ ⟨hS, h6⟩ hS
    have hpl := poles_le_gen (c := c) (by nlinarith) h1 hS h6
    rw [show (6 : ℝ) ^ 2 = 36 by norm_num] at hpl
    exact k_pos_of_Phi Z hEF ClauseC.binetBound (by linarith) (by linarith)
      (lt_of_le_of_lt hpl (lt_of_lt_of_le hcert hm))
  push Not at h6
  by_cases h100 : S ≤ 100
  · exact k_pos_window Z hEF hc h6.le h100
  push Not at h100
  have hc' : (1000 : ℝ) ≤ |c| := by rw [abs_of_nonneg (by linarith)]; exact hc
  exact k_pos_fold Z hEF hc' h100.le

/-- **The index of Theorem W is an index above `10³`**, under `ExplicitFormula` only. -/
theorem index_W_all (Z : Spectrum ι) (hEF : ExplicitFormula Z) : IsIndex Z.γ S0W 1000 := by
  intro c hc S hS
  have hpos := k_pos_W_all Z hEF hc hS
  have hS0 : 0 < S :=
    lt_of_lt_of_le (lt_of_lt_of_le (inv_log_pos hc) (S0W_spec hc).1.1) hS
  rcases le_total 0 c with h | h
  · rw [abs_of_nonneg h] at hpos
    exact hpos.le
  · rw [abs_of_nonpos h, k_even Z hEF hS0] at hpos
    exact hpos.le

/-! ## For ζ, with no hypothesis -/

/-- **Theorem E (iv), for ζ, with no hypothesis**: `k_S(c) > 0` for `c ≥ 10³` and `S ≥ S₀(c)`. -/
theorem index_W_all_c {c : ℝ} (hc : 1000 ≤ c) {S : ℝ} (hS : S0W c ≤ S) :
    0 < k ZetaSpectrum.spectrum.γ S c :=
  k_pos_W_all ZetaSpectrum.spectrum ZetaUnconditional.explicitFormula_zeta hc hS

/-- The index of Theorem W is an index for ζ above `10³`, with no hypothesis. -/
theorem index_W_zeta_1000 : IsIndex ZetaSpectrum.spectrum.γ S0W 1000 :=
  index_W_all ZetaSpectrum.spectrum ZetaUnconditional.explicitFormula_zeta

/-- The Hand closed at notch ½ with the index of Theorem W, for ζ, above `10³`. -/
theorem hand_W_zeta_1000 : HandClosedAt ZetaSpectrum.spectrum.γ S0W 1000 (1 / 2) :=
  (pincer_half_iff_index _ _ _).mpr index_W_zeta_1000

end Topimatic.WRange

