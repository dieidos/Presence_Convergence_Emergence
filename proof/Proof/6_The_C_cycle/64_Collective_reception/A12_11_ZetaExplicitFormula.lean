/- Principal attachment: A12; location: Proof.
Used by the 33 anchors: A12, A13, AF, T1. -/
import Proof.«6_The_C_cycle».«64_Collective_reception».A12_10_CriticalLineShift
import Proof.«4_Entry_before_P».«42_Density_and_rigidity».T03_01_OneWidthDensity
import Proof.«5_The_P_cycle».«51_Barrier_for_upper_bounds».T04_01_PropositionN

/-!
# `ExplicitFormula` for the zeros of `ζ`, step E8: assembly

* `two_pi_sum`: `2π Σ_{i : Idx} h(ρ_i) = ∫ V` (E6 and E7: both are the limit of `∫_{−T_k}^{T_k} V`);
* real parts: `Re Σ h(ρ_i) = k` (`k_eq_re`), `Re H(1) = poleTerm` (`re_HH_one`),
  `Re ∫ H Q(½ + iy) dy = 2π archTerm` (`re_integral_gQ_half`),
  `Re Σ_n (I_c(n) + I_{−c}(n)) = 2S√π Σ_n primeTerm` (`re_prime_sum`);
* `explicitFormula_zeta` (**E8**): `ExplicitFormula ZetaSpectrum.spectrum`.
No `sorry`, no `axiom`. For a `Spectrum` other than the zeros of `ζ` with their orders, the statement is
false.
-/

open Topimatic MeasureTheory Filter Topology Complex
open scoped Interval

noncomputable section

namespace Topimatic.EF8

open EF5 EF6 EF7

/-! ## `∫ V` -/

lemma integrable_V {S : ℝ} (hS : 0 < S) (c : ℝ) : Integrable (V S c) := by
  set L : ℂ := ((Real.log Real.pi : ℝ) : ℂ) with hL
  have iA := integrable_gQ_line hS c (σ := 2) (by norm_num) le_rfl (by norm_num)
  have iB : Integrable (fun y : ℝ => (EF.hLine S c 2 y + EF.hLine S (-c) 2 y) * (-L / 2)) :=
    ((integrable_hLine hS c 2).add (integrable_hLine hS (-c) 2)).mul_const _
  have hZb : ∀ y, ‖Zd y‖ ≤ Kz + 0 * |y| := fun y => by simpa using norm_Zd_le y
  have iC1 := integrable_hLine_mul hS c 2 Kz 0 le_rfl continuous_Zd hZb
  have iC2 := integrable_hLine_mul hS (-c) 2 Kz 0 le_rfl continuous_Zd hZb
  have hV : V S c = fun y : ℝ => (gQ S c (((2 : ℝ) : ℂ) + (y : ℂ) * I)
      + (EF.hLine S c 2 y + EF.hLine S (-c) 2 y) * (-L / 2))
      + (EF.hLine S c 2 y * Zd y + EF.hLine S (-c) 2 y * Zd y) := by
    funext y
    unfold V gQ HH
    rw [logDeriv_two, hC_line, hC_line]
    ring
  rw [hV]
  exact (iA.add iB).add (iC1.add iC2)

/-- `2π Σ_{i : Idx} h(ρ_i) = ∫ V`. -/
theorem two_pi_sum {S : ℝ} (hS : 0 < S) (c : ℝ) :
    2 * (Real.pi : ℂ) * ∑' i : ZetaSpectrum.Idx, hC S c i.1.1 = ∫ y : ℝ, V S c y :=
  tendsto_nhds_unique (line_two_limit hS c)
    (intervalIntegral_tendsto_integral (integrable_V hS c)
      (tendsto_neg_atTop_atBot.comp tendsto_Tk) tendsto_Tk)

/-! ## The zeros: `k` -/

lemma hC_gam (S c : ℝ) (i : ZetaSpectrum.Idx) :
    hC S c i.1.1 = Complex.exp (-((ZetaSpectrum.spectrum.γ i - c) ^ 2) / (S : ℂ) ^ 2) := by
  unfold hC
  show cexp (-(((ZetaSpectrum.gam i - (c : ℂ)) / (S : ℂ)) ^ 2)) = _
  rw [div_pow, neg_div]
  rfl

theorem k_eq_re {S : ℝ} (hS : 0 < S) (c : ℝ) :
    Topimatic.k ZetaSpectrum.spectrum.γ S c = (∑' i : ZetaSpectrum.Idx, hC S c i.1.1).re := by
  rw [Complex.re_tsum (summable_norm_hC hS c).of_norm]
  unfold Topimatic.k
  exact tsum_congr fun i => by rw [hC_gam]

/-! ## The pole -/

theorem re_HH_one (S c : ℝ) : (HH S c 1).re = poleTerm S c := by
  unfold HH hC poleTerm
  have e1 : (-I * (1 - 1 / 2) - ((-c : ℝ) : ℂ)) / (S : ℂ) = -((I / 2 - (c : ℂ)) / (S : ℂ)) := by
    push_cast; ring
  have e2 : (-I * (1 - 1 / 2) - (c : ℂ)) / (S : ℂ) = (starRingEnd ℂ) ((I / 2 - (c : ℂ)) / (S : ℂ)) := by
    simp only [map_div₀, map_sub, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
    ring
  rw [e1, e2, neg_sq, ← map_pow, ← map_neg, Complex.exp_conj, Complex.add_re, Complex.conj_re]
  ring

/-! ## The archimedean place -/

lemma hLine_half (S c y : ℝ) :
    EF.hLine S c (1 / 2) y = ((Real.exp (-((y - c) / S) ^ 2) : ℝ) : ℂ) := by
  unfold EF.hLine
  rw [Complex.ofReal_exp]
  congr 1
  push_cast
  ring

lemma re_Q_half (y : ℝ) : (EF7.Q (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)).re = binetG (y / 2) / 2 := by
  set s : ℂ := ((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I with hs
  have hn : normSq (s - 1) = normSq s := by
    rw [normSq_apply, normSq_apply, hs]
    simp
    ring
  have hr : s.re + (s - 1).re = 0 := by
    rw [hs]
    simp
    norm_num
  have e : s / 2 = 1 / 4 + I * ((y / 2 : ℝ) : ℂ) := by
    rw [hs]; push_cast; ring
  unfold EF7.Q binetG
  rw [e, Complex.add_re, Complex.add_re, one_div, one_div, Complex.inv_re, Complex.inv_re, hn,
    ← add_div, hr, zero_div, zero_add, Complex.div_ofNat_re]

lemma continuous_digamma_quarter :
    Continuous (fun y : ℝ => digammaC (1 / 4 + I * ((y / 2 : ℝ) : ℂ))) := by
  refine continuous_iff_continuousAt.mpr fun y => ?_
  have hre : 0 < (1 / 4 + I * ((y / 2 : ℝ) : ℂ)).re := by simp
  exact ContinuousAt.comp (g := digammaC) (differentiableAt_digamma hre).continuousAt
    (by fun_prop)

lemma norm_digamma_quarter (y : ℝ) :
    ‖digammaC (1 / 4 + I * ((y / 2 : ℝ) : ℂ))‖ ≤ (2 + K0) + K0 * |y| := by
  have hre : 1 / 4 ≤ (1 / 4 + I * ((y / 2 : ℝ) : ℂ)).re := by simp
  refine (norm_digamma_le hre).trans ?_
  have hK := K0_nonneg
  have hn : ‖1 / 4 + I * ((y / 2 : ℝ) : ℂ) - 1‖ ≤ 1 + |y| := by
    calc ‖1 / 4 + I * ((y / 2 : ℝ) : ℂ) - 1‖
        ≤ |(1 / 4 + I * ((y / 2 : ℝ) : ℂ) - 1).re| + |(1 / 4 + I * ((y / 2 : ℝ) : ℂ) - 1).im| :=
          Complex.norm_le_abs_re_add_abs_im _
      _ ≤ 1 + |y| := by
          have e1 : (1 / 4 + I * ((y / 2 : ℝ) : ℂ) - 1).re = -3 / 4 := by simp; norm_num
          have e2 : (1 / 4 + I * ((y / 2 : ℝ) : ℂ) - 1).im = y / 2 := by simp
          rw [e1, e2, show |(-3 / 4 : ℝ)| = 3 / 4 by norm_num, abs_div, abs_two]
          linarith [abs_nonneg y]
  nlinarith [mul_le_mul_of_nonneg_left hn hK]

lemma integrable_arch {S : ℝ} (hS : 0 < S) (c : ℝ) :
    Integrable (fun y : ℝ => Real.exp (-((y - c) / S) ^ 2) * binetG (y / 2)) := by
  have h := (integrable_hLine_mul hS c (1 / 2) (2 + K0) K0 K0_nonneg continuous_digamma_quarter
    norm_digamma_quarter).re
  refine h.congr (Eventually.of_forall fun y => ?_)
  simp only
  rw [hLine_half, RCLike.re_to_complex, Complex.re_ofReal_mul]
  rfl

lemma binetG_neg (x : ℝ) : binetG (-x) = binetG x := binet_re_neg x

theorem re_integral_gQ_half {S : ℝ} (hS : 0 < S) (c : ℝ) :
    (∫ y : ℝ, gQ S c (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)).re = 2 * Real.pi * archTerm S c := by
  have i12 := integrable_gQ_line hS c (σ := 1 / 2) le_rfl (by norm_num) (by norm_num)
  have hre := integral_re i12
  simp only [RCLike.re_to_complex] at hre
  have hre' : (∫ y : ℝ, gQ S c (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)).re
      = ∫ y : ℝ, (gQ S c (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)).re := hre.symm
  rw [hre']
  have hpt : ∀ y : ℝ, (gQ S c (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)).re
      = (1 / 2) * (Real.exp (-((y - c) / S) ^ 2) * binetG (y / 2))
        + (1 / 2) * (Real.exp (-((y - -c) / S) ^ 2) * binetG (y / 2)) := by
    intro y
    rw [gQ_line, hLine_half, hLine_half, Complex.add_re, Complex.re_ofReal_mul,
      Complex.re_ofReal_mul, re_Q_half]
    ring
  simp_rw [hpt]
  rw [integral_add ((integrable_arch hS c).const_mul _) ((integrable_arch hS (-c)).const_mul _),
    integral_const_mul, integral_const_mul]
  have hsym : ∫ y : ℝ, Real.exp (-((y - -c) / S) ^ 2) * binetG (y / 2)
      = ∫ y : ℝ, Real.exp (-((y - c) / S) ^ 2) * binetG (y / 2) := by
    rw [← integral_neg_eq_self (fun y : ℝ => Real.exp (-((y - -c) / S) ^ 2) * binetG (y / 2))]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only
    rw [neg_div, binetG_neg]
    congr 2
    ring
  rw [hsym]
  have harch : 2 * Real.pi * archTerm S c
      = ∫ y : ℝ, Real.exp (-((y - c) / S) ^ 2) * binetG (y / 2) := by
    unfold archTerm binetG
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    rw [← mul_assoc, mul_one_div_cancel hpi, one_mul]
    refine integral_congr_ae (Eventually.of_forall fun r => ?_)
    simp only
    push_cast
    rfl
  rw [harch]
  ring

/-! ## The primes -/

lemma norm_Ic_le (S c : ℝ) (n : ℕ) :
    ‖Ic S c n‖ ≤ (∫ t : ℝ, ‖EF.hLine S c 2 t‖)
      * ‖LSeries.term (fun m => (ArithmeticFunction.vonMangoldt m : ℂ)) 2 n‖ := by
  unfold Ic
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  have e : ∀ t : ℝ, ‖EF.hLine S c 2 t
      * LSeries.term (fun m => (ArithmeticFunction.vonMangoldt m : ℂ)) (((2 : ℝ) : ℂ) + I * (t : ℂ)) n‖
      = ‖EF.hLine S c 2 t‖
        * ‖LSeries.term (fun m => (ArithmeticFunction.vonMangoldt m : ℂ)) 2 n‖ := by
    intro t
    rw [norm_mul]
    congr 1
    simp [LSeries.norm_term_eq]
  simp_rw [e]
  exact integral_mul_const _ _

lemma summable_Ic {S : ℝ} (_hS : 0 < S) (c : ℝ) : Summable (Ic S c) := by
  have hs := (ArithmeticFunction.LSeriesSummable_vonMangoldt (s := 2) (by norm_num)).norm
  refine Summable.of_norm ?_
  exact (hs.mul_left _).of_nonneg_of_le (fun n => norm_nonneg _) (norm_Ic_le S c)

lemma sqrt_nat (n : ℕ) (hn : n ≠ 0) :
    Real.sqrt n = Real.exp (Real.log n / 2) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hn0]
  congr 1
  ring

lemma re_Ic (S c : ℝ) (hS : 0 < S) (n : ℕ) (hn : n ≠ 0) :
    (Ic S c n).re = S * Real.sqrt Real.pi * ArithmeticFunction.vonMangoldt n
      * Real.exp (-(Real.log n / 2 + S ^ 2 * Real.log n ^ 2 / 4)) * Real.cos (c * Real.log n) := by
  unfold Ic
  rw [EF.prime_line_term hS c 2 hn]
  have e : ((S * Real.sqrt Real.pi : ℝ) : ℂ) * (ArithmeticFunction.vonMangoldt n : ℂ)
      = (((S * Real.sqrt Real.pi) * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) := by push_cast; ring
  have hI : I * (c : ℂ) * ((Real.log n : ℝ) : ℂ) = ((c * Real.log n : ℝ) : ℂ) * I := by
    push_cast; ring
  have hw_re : (-((Real.log n / 2 + S ^ 2 * Real.log n ^ 2 / 4 : ℝ) : ℂ)
      - I * (c : ℂ) * ((Real.log n : ℝ) : ℂ)).re = -(Real.log n / 2 + S ^ 2 * Real.log n ^ 2 / 4) := by
    rw [hI, Complex.sub_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im]
    ring
  have hw_im : (-((Real.log n / 2 + S ^ 2 * Real.log n ^ 2 / 4 : ℝ) : ℂ)
      - I * (c : ℂ) * ((Real.log n : ℝ) : ℂ)).im = -(c * Real.log n) := by
    rw [hI, Complex.sub_im, Complex.neg_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re]
    ring
  rw [e, Complex.re_ofReal_mul, Complex.exp_re, hw_re, hw_im, Real.cos_neg]
  ring

lemma re_Ic_add {S : ℝ} (hS : 0 < S) (c : ℝ) (n : ℕ) :
    (Ic S c n).re + (Ic S (-c) n).re = 2 * (S * Real.sqrt Real.pi) * primeTerm S c n := by
  by_cases hn : n = 0
  · subst hn
    simp [Ic, primeTerm]
  rw [re_Ic S c hS n hn, re_Ic S (-c) hS n hn]
  unfold primeTerm
  rw [sqrt_nat n hn, neg_mul, Real.cos_neg]
  have h1 : Real.exp (-(Real.log n / 2 + S ^ 2 * Real.log n ^ 2 / 4))
      = (Real.exp (Real.log n / 2))⁻¹ * Real.exp (-(S ^ 2 * Real.log n ^ 2) / 4) := by
    rw [← Real.exp_neg, ← Real.exp_add]
    congr 1
    ring
  rw [h1]
  field_simp
  ring

theorem re_prime_sum {S : ℝ} (hS : 0 < S) (c : ℝ) :
    (∑' n : ℕ, Ic S c n + ∑' n : ℕ, Ic S (-c) n).re
      = 2 * (S * Real.sqrt Real.pi) * ∑' n : ℕ, primeTerm S c n := by
  have h1 := Complex.hasSum_re (summable_Ic hS c).hasSum
  have h2 := Complex.hasSum_re (summable_Ic hS (-c)).hasSum
  have h3 := ((summable_primeTerm hS c).hasSum).mul_left (2 * (S * Real.sqrt Real.pi))
  have h4 := h1.add h2
  simp_rw [re_Ic_add hS c] at h4
  rw [Complex.add_re]
  exact h4.unique h3

/-! ## E8 -/

/-- **E8. The explicit formula for the zeros of `ζ`**, each repeated as often as its order. -/
theorem explicitFormula_zeta : ExplicitFormula ZetaSpectrum.spectrum := by
  refine ⟨fun S hS c => ⟨∑' n : ℕ, primeTerm S c n, (summable_primeTerm hS c).hasSum, ?_⟩⟩
  set Z := ∑' i : ZetaSpectrum.Idx, hC S c i.1.1 with hZ
  have hmain := two_pi_sum hS c
  rw [integral_V hS c] at hmain
  have hre := congrArg Complex.re hmain
  have e0 : (2 * (Real.pi : ℂ) * Z).re = 2 * Real.pi * Z.re := by
    rw [show (2 : ℂ) * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
      Complex.re_ofReal_mul]
  have e1 : (2 * (Real.pi : ℂ) * HH S c 1).re = 2 * Real.pi * poleTerm S c := by
    rw [show (2 : ℂ) * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
      Complex.re_ofReal_mul, re_HH_one]
  rw [e0, Complex.sub_re, Complex.sub_re, Complex.add_re, e1, re_integral_gQ_half hS c,
    Complex.ofReal_re, re_prime_sum hS c] at hre
  rw [k_eq_re hS c]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr hpi
  have hss : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt hpi.le
  have e2 : S / (2 * Real.sqrt Real.pi) = S * Real.sqrt Real.pi / (2 * Real.pi) := by
    rw [div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (-2 * S) * hss
  have e3 : S / Real.sqrt Real.pi = S * Real.sqrt Real.pi / Real.pi := by
    rw [div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (-S) * hss
  rw [e2, e3]
  have hZre : Z.re = (2 * Real.pi * Z.re) / (2 * Real.pi) := by field_simp
  rw [hZre, hre]
  field_simp

end Topimatic.EF8

