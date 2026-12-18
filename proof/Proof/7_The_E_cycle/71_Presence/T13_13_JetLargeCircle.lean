/- Third Hand (cycle E, Presence); edge served: T13 (the jet of the prime powers), with T15 for
Euler–Maclaurin.
Principal attachment: T13; location: Proof.
Used by the 33 anchors: none.
The bound of `(s-1)ζ(s)` on the large circle of the jet, as a theorem: on the circle of radius
`32` around an anchor of real part `20`, the modulus is at most the explicit bound with which
the pieces were computed (Euler–Maclaurin of order `16` with cut `16`, valid for `Re s ≥ -12`). The
hypothesis `large` of `jet_value_error`, `sample_of_jet` and `received_from_prime_jet` is thereby
discharged (`jet_value_error_explicit`, `sample_of_jet_explicit`, `received_from_prime_jet_explicit`). -/
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_37_EulerMaclaurin
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_32_AliciaJetPanels

open Set Filter Topology

namespace Topimatic.BoxCheck
open EulerMaclaurin Topimatic.PublishedHypotheses

/-- The bound of the pieces on the circle of radius `32` around an anchor of modulus `x`:
`16^13 + (x+33)·(Σ_{n<16} n^12 + 16^12/2 + Σ_{k=1}^{8} 4 (x+48)^(2k-1) 16^(13-2k)/6^(2k) +
4 (x+48)^16 16^(-3)/(3·6^16))`. -/
noncomputable def largeBound (x : ℝ) : ℝ :=
  16 ^ 13 + (x + 33) * ((∑ n ∈ Finset.Ico (1 : ℕ) 16, ((n : ℕ) : ℝ) ^ 12) + 16 ^ 12 / 2 +
    (∑ k ∈ Finset.range 8,
      4 * (x + 48) ^ (2 * k + 1) * 16 ^ 13 / (16 ^ (2 * k + 2) * 6 ^ (2 * k + 2))) +
    4 * (x + 48) ^ 16 / (16 ^ 3 * (6 ^ 16 * 3)))

theorem zetaReg_eq_zr : zetaReg = zr := by
  funext s
  rfl

theorem rpow_le_pow {x : ℝ} (hx : 1 ≤ x) {y : ℝ} {e : ℕ} (hy : y ≤ e) : x ^ y ≤ x ^ e := by
  calc x ^ y ≤ x ^ ((e : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le hx hy
    _ = x ^ e := Real.rpow_natCast x e

theorem norm_natCast_cpow_le {n : ℕ} (hn : 1 ≤ n) {w : ℂ} {e : ℕ} (hw : w.re ≤ e) :
    ‖(n : ℂ) ^ w‖ ≤ (n : ℝ) ^ e := by
  rw [Complex.norm_natCast_cpow_of_pos (by omega : 0 < n)]
  exact rpow_le_pow (by exact_mod_cast hn) hw

theorem norm_pw_le_pow {s : ℂ} {R : ℝ} {j : ℕ} (hj : j ≤ 16) (hR : ‖s‖ + 16 ≤ R) :
    ‖pw s j‖ ≤ R ^ j := by
  refine (norm_pw_le s j).trans ?_
  calc ∏ i ∈ Finset.range j, (‖s‖ + i) ≤ ∏ _i ∈ Finset.range j, R :=
        Finset.prod_le_prod (fun i _ => by positivity) fun i hi => by
          have h1 : i ≤ 16 := by have := Finset.mem_range.mp hi; omega
          have h2 : (i : ℝ) ≤ 16 := by exact_mod_cast h1
          linarith
    _ = R ^ j := by rw [Finset.prod_const, Finset.card_range]

theorem norm_fam_le {s : ℂ} {R : ℝ} {j : ℕ} (hj : j ≤ 16) (hR : ‖s‖ + 16 ≤ R)
    (hσ : -12 ≤ s.re) : ‖fam s j ((16 : ℕ) : ℝ)‖ ≤ R ^ j * (16 ^ 12 / 16 ^ j) := by
  have hR0 : 0 ≤ R := le_trans (by positivity) hR
  have h16 : ((16 : ℕ) : ℝ) = 16 := by norm_num
  rw [norm_fam s j (by norm_num), h16]
  have hx : (16 : ℝ) ^ (-(s.re + j)) ≤ 16 ^ 12 / 16 ^ j := by
    have e : -(s.re + j) = -s.re + -(j : ℝ) := by ring
    have e2 : (16 : ℝ) ^ (-(j : ℝ)) = ((16 : ℝ) ^ j)⁻¹ := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
    rw [e, Real.rpow_add (by norm_num), e2, div_eq_mul_inv]
    have h1 : (16 : ℝ) ^ (-s.re) ≤ 16 ^ 12 :=
      rpow_le_pow (by norm_num) (by push_cast; linarith)
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  exact mul_le_mul (norm_pw_le_pow hj hR) hx (by positivity) (by positivity)

theorem coef_even_zero {j : ℕ} (hj : 2 ≤ j) (he : j % 2 = 0) : coef j 0 = 0 := by
  unfold coef
  rw [bernoulliFun_eval_zero]
  have hodd : Odd (j + 1) := by rw [Nat.odd_iff]; omega
  rw [bernoulli_eq_zero_of_odd hodd (by omega)]
  simp

theorem norm_coef_odd {k : ℕ} (hk : k ≠ 0) : ‖coef (2 * k - 1) 0‖ ≤ 4 / 6 ^ (2 * k) := by
  have e : 2 * k - 1 + 1 = 2 * k := by omega
  unfold coef
  rw [e, Complex.norm_real, Real.norm_eq_abs, abs_div]
  have hB := abs_bernoulliFun_le hk (x := 0) ⟨le_rfl, zero_le_one⟩
  have hf : (0 : ℝ) < ((2 * k).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  rw [abs_of_pos hf, div_le_iff₀ hf]
  refine hB.trans ?_
  have hpi : (6 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hpow : (6 : ℝ) ^ (2 * k) ≤ (2 * Real.pi) ^ (2 * k) := pow_le_pow_left₀ (by norm_num) hpi _
  have hpi2 : Real.pi ^ 2 / 6 ≤ 2 := by nlinarith [Real.pi_lt_d2, Real.pi_gt_three]
  have h6 : (0 : ℝ) < 6 ^ (2 * k) := by positivity
  have h2p : (0 : ℝ) < (2 * Real.pi) ^ (2 * k) := by positivity
  calc 2 * ((2 * k).factorial : ℝ) / (2 * Real.pi) ^ (2 * k) * (Real.pi ^ 2 / 6)
      ≤ 2 * ((2 * k).factorial : ℝ) / (2 * Real.pi) ^ (2 * k) * 2 :=
        mul_le_mul_of_nonneg_left hpi2 (by positivity)
    _ = 4 * ((2 * k).factorial : ℝ) / (2 * Real.pi) ^ (2 * k) := by ring
    _ ≤ 4 * ((2 * k).factorial : ℝ) / 6 ^ (2 * k) :=
        div_le_div_of_nonneg_left (by positivity) h6 hpow
    _ = 4 / 6 ^ (2 * k) * ((2 * k).factorial : ℝ) := by ring

/-- The bound of one correction term, zero at the even indices. -/
noncomputable def corrBound (R : ℝ) (j : ℕ) : ℝ :=
  if j % 2 = 1 then 4 / 6 ^ (j + 1) * (R ^ j * (16 ^ 12 / 16 ^ j)) else 0

theorem norm_corr_le {s : ℂ} {R : ℝ} {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ 16) (hR : ‖s‖ + 16 ≤ R)
    (hσ : -12 ≤ s.re) :
    ‖(-1 : ℂ) ^ j * coef j 0 * fam s j ((16 : ℕ) : ℝ)‖ ≤ corrBound R j := by
  have hR0 : 0 ≤ R := le_trans (by positivity) hR
  unfold corrBound
  by_cases h : j % 2 = 1
  · rw [if_pos h, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    have e1 : 2 * ((j + 1) / 2) - 1 = j := by omega
    have e2 : 2 * ((j + 1) / 2) = j + 1 := by omega
    have hc := norm_coef_odd (k := (j + 1) / 2) (by omega)
    rw [e1, e2] at hc
    exact mul_le_mul hc (norm_fam_le hj hR hσ) (norm_nonneg _) (by positivity)
  · rw [if_neg h, coef_even_zero (by omega) (by omega)]
    simp

/-- **The bound on the large circle.** For an anchor of real part `20`, `(s-1)ζ(s)` is at most
`largeBound ‖a‖` on the circle of radius `32`. -/
theorem large_circle_bound {a : ℂ} (ha : a.re = 20) {z : ℂ} (hz : z ∈ Metric.sphere a 32) :
    ‖zetaReg z‖ ≤ largeBound ‖a‖ := by
  rw [Metric.mem_sphere, dist_eq_norm] at hz
  have hre : -12 ≤ z.re := by
    have := (abs_le.mp ((Complex.abs_re_le_norm (z - a)).trans hz.le)).1
    rw [Complex.sub_re, ha] at this
    linarith
  have hzn : ‖z‖ ≤ ‖a‖ + 32 := by
    calc ‖z‖ = ‖(z - a) + a‖ := by ring_nf
      _ ≤ ‖z - a‖ + ‖a‖ := norm_add_le _ _
      _ = ‖a‖ + 32 := by rw [hz]; ring
  have hz1 : ‖z - 1‖ ≤ ‖a‖ + 33 := by
    calc ‖z - 1‖ ≤ ‖z‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ ≤ ‖a‖ + 33 := by rw [norm_one]; linarith
  have hR : ‖z‖ + 16 ≤ ‖a‖ + 48 := by linarith
  have hR0 : (0 : ℝ) ≤ ‖a‖ + 48 := by positivity
  have hs : 1 - ((16 : ℕ) : ℝ) < z.re := by push_cast; linarith
  rw [zetaReg_eq_zr, zr_eq_emReg 16 (by norm_num) (by norm_num : 1 ≤ 16) hs]
  unfold emReg
  have tri : ∀ (u A B C D X : ℂ),
      ‖u * (A + B + C - D) + X‖ ≤ ‖u‖ * (‖A‖ + ‖B‖ + ‖C‖ + ‖D‖) + ‖X‖ := by
    intro u A B C D X
    have h1 : ‖A + B + C - D‖ ≤ ‖A‖ + ‖B‖ + ‖C‖ + ‖D‖ := by
      calc ‖A + B + C - D‖ ≤ ‖A + B + C‖ + ‖D‖ := norm_sub_le _ _
        _ ≤ ‖A + B‖ + ‖C‖ + ‖D‖ := by linarith [norm_add_le (A + B) C]
        _ ≤ ‖A‖ + ‖B‖ + ‖C‖ + ‖D‖ := by linarith [norm_add_le A B]
    calc ‖u * (A + B + C - D) + X‖ ≤ ‖u * (A + B + C - D)‖ + ‖X‖ := norm_add_le _ _
      _ = ‖u‖ * ‖A + B + C - D‖ + ‖X‖ := by rw [norm_mul]
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left h1 (norm_nonneg u)]
  refine (tri _ _ _ _ _ _).trans ?_
  -- the heads
  have b1 : ‖∑ n ∈ Finset.Ico (1 : ℕ) 16, ((n : ℕ) : ℂ) ^ (-z)‖ ≤ ∑ n ∈ Finset.Ico (1 : ℕ) 16, ((n : ℕ) : ℝ) ^ 12 := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
    exact norm_natCast_cpow_le (Finset.mem_Ico.mp hn).1 (by simp; linarith)
  -- the half term
  have b2 : ‖fam z 0 ((16 : ℕ) : ℝ) / 2‖ ≤ 16 ^ 12 / 2 := by
    have := norm_fam_le (j := 0) (by norm_num) hR hre
    rw [norm_div]
    have h2 : ‖(2 : ℂ)‖ = 2 := by simp
    rw [h2]
    simp only [pow_zero, one_mul, div_one] at this
    exact div_le_div_of_nonneg_right this (by norm_num)
  -- the corrections
  have b3 : ‖∑ j ∈ Finset.Ico (1 : ℕ) 16, (-1 : ℂ) ^ j * coef j 0 * fam z j ((16 : ℕ) : ℝ)‖ ≤
      ∑ k ∈ Finset.range 8,
        4 * (‖a‖ + 48) ^ (2 * k + 1) * 16 ^ 13 / (16 ^ (2 * k + 2) * 6 ^ (2 * k + 2)) := by
    have h1 : ‖∑ j ∈ Finset.Ico (1 : ℕ) 16, (-1 : ℂ) ^ j * coef j 0 * fam z j ((16 : ℕ) : ℝ)‖ ≤
        ∑ j ∈ Finset.Ico (1 : ℕ) 16, corrBound (‖a‖ + 48) j := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
      obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.mp hj
      exact norm_corr_le hj1 (by omega) hR hre
    refine h1.trans (le_of_eq ?_)
    simp only [corrBound, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    ring
  -- the remainder
  have b4 : ‖emRem 16 16 z‖ ≤ 4 * (‖a‖ + 48) ^ 16 / (16 ^ 3 * (6 ^ 16 * 3)) := by
    have h := norm_emRem_le (k := 8) (by norm_num) (N := 16) (by norm_num) (s := z)
      (by push_cast; linarith)
    have hpw : ‖pw z (2 * 8)‖ ≤ (‖a‖ + 48) ^ 16 := norm_pw_le_pow (by norm_num) hR
    have h16 : ((16 : ℕ) : ℝ) = 16 := by norm_num
    have hk8 : (2 : ℝ) * ((8 : ℕ) : ℝ) = 16 := by norm_num
    rw [h16, hk8] at h
    have t1 : (16 : ℝ) ^ (-(z.re + 16)) ≤ 1 / 16 ^ 4 := by
      have : (16 : ℝ) ^ (-(z.re + 16)) ≤ (16 : ℝ) ^ (-(4 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      refine this.trans (le_of_eq ?_)
      rw [Real.rpow_neg (by norm_num), show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        one_div]
    have t2 : (16 : ℝ) ^ (1 - (z.re + 16)) / (z.re + 16 - 1) ≤ 1 / 16 ^ 3 / 3 := by
      have h3 : (16 : ℝ) ^ (1 - (z.re + 16)) ≤ 1 / 16 ^ 3 := by
        have : (16 : ℝ) ^ (1 - (z.re + 16)) ≤ (16 : ℝ) ^ (-(3 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        refine this.trans (le_of_eq ?_)
        rw [Real.rpow_neg (by norm_num), show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast, one_div]
      exact div_le_div₀ (by positivity) h3 (by norm_num) (by linarith)
    have hpi : (6 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    have hpow : (6 : ℝ) ^ 16 ≤ (2 * Real.pi) ^ 16 := pow_le_pow_left₀ (by norm_num) hpi _
    have hpi2 : Real.pi ^ 2 ≤ 9.9225 := by nlinarith [Real.pi_lt_d2, Real.pi_gt_three]
    have c1 : 2 / (2 * Real.pi) ^ 16 * (Real.pi ^ 2 / 6) ≤ 2 / 6 ^ 16 * (9.9225 / 6) :=
      mul_le_mul (div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow)
        (by linarith) (by positivity) (by positivity)
    have c2 : (16 : ℝ) ^ (-(z.re + 16)) + (16 : ℝ) ^ (1 - (z.re + 16)) / (z.re + 16 - 1) ≤
        1 / 16 ^ 4 + 1 / 16 ^ 3 / 3 := add_le_add t1 t2
    have c0 : (0 : ℝ) ≤ (16 : ℝ) ^ (-(z.re + 16)) +
        (16 : ℝ) ^ (1 - (z.re + 16)) / (z.re + 16 - 1) :=
      add_nonneg (by positivity) (div_nonneg (by positivity) (by linarith))
    have num : (2 / 6 ^ 16 * (9.9225 / 6) : ℝ) * (1 / 16 ^ 4 + 1 / 16 ^ 3 / 3) ≤
        4 / (16 ^ 3 * (6 ^ 16 * 3)) := by norm_num
    calc ‖emRem 16 16 z‖ ≤ ‖pw z (2 * 8)‖ * (2 / (2 * Real.pi) ^ (2 * 8) * (Real.pi ^ 2 / 6)) *
          ((16 : ℝ) ^ (-(z.re + 16)) + (16 : ℝ) ^ (1 - (z.re + 16)) / (z.re + 16 - 1)) := h
      _ ≤ (‖a‖ + 48) ^ 16 * (2 / 6 ^ 16 * (9.9225 / 6)) * (1 / 16 ^ 4 + 1 / 16 ^ 3 / 3) :=
          mul_le_mul (mul_le_mul hpw c1 (by positivity) (by positivity)) c2 c0 (by positivity)
      _ = (‖a‖ + 48) ^ 16 * ((2 / 6 ^ 16 * (9.9225 / 6)) * (1 / 16 ^ 4 + 1 / 16 ^ 3 / 3)) := by ring
      _ ≤ (‖a‖ + 48) ^ 16 * (4 / (16 ^ 3 * (6 ^ 16 * 3))) :=
          mul_le_mul_of_nonneg_left num (by positivity)
      _ = _ := by ring
  -- the pole term
  have b5 : ‖((16 : ℕ) : ℂ) ^ (1 - z)‖ ≤ 16 ^ 13 := by
    have := norm_natCast_cpow_le (n := 16) (by norm_num) (w := 1 - z) (e := 13) (by simp; linarith)
    simpa using this
  have hinner : ‖∑ n ∈ Finset.Ico (1 : ℕ) 16, ((n : ℕ) : ℂ) ^ (-z)‖ + ‖fam z 0 ((16 : ℕ) : ℝ) / 2‖ +
      ‖∑ j ∈ Finset.Ico (1 : ℕ) 16, (-1 : ℂ) ^ j * coef j 0 * fam z j ((16 : ℕ) : ℝ)‖ +
      ‖emRem 16 16 z‖ ≤ (∑ n ∈ Finset.Ico (1 : ℕ) 16, ((n : ℕ) : ℝ) ^ 12) + 16 ^ 12 / 2 +
      (∑ k ∈ Finset.range 8,
        4 * (‖a‖ + 48) ^ (2 * k + 1) * 16 ^ 13 / (16 ^ (2 * k + 2) * 6 ^ (2 * k + 2))) +
      4 * (‖a‖ + 48) ^ 16 / (16 ^ 3 * (6 ^ 16 * 3)) := by linarith
  have prod := mul_le_mul hz1 hinner (by positivity) (by positivity)
  unfold largeBound
  refine (add_le_add prod b5).trans (le_of_eq ?_)
  ring

theorem largeBound_nonneg {a : ℂ} (ha : a.re = 20) : 0 ≤ largeBound ‖a‖ :=
  (norm_nonneg _).trans (large_circle_bound ha (z := a + 32) (by simp))

open Topimatic.AliciaPrimeJet Finset in
/-- **The error of the jet, without the hypothesis on the large circle.** -/
theorem jet_value_error_explicit {a z : ℂ} (ha : a.re = 20) {N : ℕ} (hN : 8 ≤ N) (degree : ℕ)
    {L : ℝ} (hz : ‖z - a‖ ≤ L) (hL : L < 32) :
    ‖zetaReg z - jet (regularHead N) a degree z‖ ≤
      largeBound ‖a‖ * (L / 32) ^ (degree + 1) / (1 - L / 32) +
      smallCircleError a N * ∑ j ∈ range (degree + 1), (L / 9) ^ j :=
  jet_value_error ha hN degree (largeBound_nonneg ha) hz hL fun _ hw => large_circle_bound ha hw

/-- The hypothesis `large` of `sample_of_jet` and `received_from_prime_jet`, at their anchor
`20 + 23i`, with the explicit bound. -/
theorem large_at_anchor : ∀ z ∈ Metric.sphere Topimatic.AliciaPrimeJet.anchor 32,
    ‖zetaReg z‖ ≤ largeBound ‖Topimatic.AliciaPrimeJet.anchor‖ :=
  fun _ hz => large_circle_bound rfl hz

end Topimatic.BoxCheck

namespace Topimatic.AliciaPrimeJet
open Metric AliciaContourPiece AliciaContourPanels Topimatic.BoxCheck

/-- **`sample_of_jet` without the hypothesis on the large circle.** The bound `M` is the explicit
`largeBound ‖anchor‖`, proved on the circle of radius `32` (`large_at_anchor`). -/
theorem sample_of_jet_explicit (p : Panel) (g : Segment) {L : ℝ} (radius : L < 32)
    (covers : ∀ t ∈ Set.Icc (0:ℝ) 1, ‖g.point t-anchor‖ + 1/4 ≤ L)
    (away : ∀ t ∈ Set.Icc (0:ℝ) 1, g.point t ≠ 1)
    (polynomial : ∀ t ∈ Set.Icc (0:ℝ) 1,
      Margins p.value (archivePoly (g.point t)) (padding (largeBound ‖anchor‖) L) ∧
      Margins p.derivative (deriv archivePoly (g.point t)) (padding (largeBound ‖anchor‖) L / (1/4))) :
    Sampled p g :=
  sample_of_jet p g (largeBound_nonneg rfl) large_at_anchor radius covers away polynomial

open AliciaPalindromeReceipt in
/-- **`received_from_prime_jet` without the hypothesis on the large circle**, with the explicit
bound `largeBound ‖anchor‖` (`large_at_anchor`). -/
theorem received_from_prime_jet_explicit {raw supplement : String} {e : CheckedEvidence}
    (received : receiveContours raw supplement = some e)
    (parent : List.Forall₂ (JetFit (largeBound ‖anchor‖)) e.piece.parent.panels
      (contourParts cornerLo (cornerHi 26) 128))
    (lower : List.Forall₂ (JetFit (largeBound ‖anchor‖)) e.piece.lower.panels
      (contourParts cornerLo (cornerHi 23) 32)) :
    TopimaticsClosure.Blessed (MirrorTate.mirrorInv ZetaSpectrum.spectrum) parentCell ∧
    ∃! i : ZetaSpectrum.Idx, i ∈ parentCell ∧ (ZetaSpectrum.gam i).re < 23 :=
  received_from_prime_jet received (largeBound_nonneg rfl) large_at_anchor parent lower

end Topimatic.AliciaPrimeJet

