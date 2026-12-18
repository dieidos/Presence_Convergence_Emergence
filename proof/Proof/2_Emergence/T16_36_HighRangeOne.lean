/- Principal attachment: T16; location: Proof.
Used by the 33 anchors: none (outside the closure of the 33 anchors).
Role: support of T16, attached to its link of the schema path; not a proved step of the path. -/
import Proof.«2_Emergence».T16_25_HighRangePrimeB2
import Proof.«2_Emergence».T16_35_LambdaTwo
import Proof.«2_Emergence».T16_16_WidthOneBound
import Proof.«5_The_P_cycle».«51_Barrier_for_upper_bounds».T04_01_PropositionN

/-! High range of `Λ₂`, step 2: the `TwoTranslates` margin is nonnegative at width `S = 1` for every
lower centre `m − h ≥ c₀ = 10¹¹`, with `κ = 6`.

`F` is the Binet lower bound on the archimedean term at the lower centre (`binet_arch_ge`, with
`BinetBound` proved as `ClauseC.binetBound`); since `L` is increasing, it also bounds the term at the
midpoint. The margin equals
`(1/2√π) · [(1 − e) L − (a_ψ + 1) e − L₁ − L₂ − log π − 2 B(1) − B₂(1)] − (10/π) e^{−36} − poles`,
`L = log((m − h − 6)/2) − 1/(m − h − 6) ≥ 24 − 10⁻¹⁰`, `e = erfc 6 ≤ 10⁻¹⁵`; with `B(1) ≤ 3.1752`
(`HeightOne.primeB_one_le`) and `B₂(1) ≤ 14.7` (`HighRange.primeB2_one_le`), the bracket is at
least `1.5`. The threshold of this route is `m − h ≈ 8.7 · 10⁹` with these bounds (`3.7 · 10⁸`
with the true values of `B(1)` and `B₂(1)`); `c₀ = 10¹¹ ≤ H/2 = 1.5 · 10¹²`.

  * `high_one`: `LambdaTwo.High 1 m h` for `m − h ≥ 10¹¹`; this proves the hypothesis `hhigh` of
    `LambdaTwoSynthesis.two_translates_published` at `S = 1`, `c₀ = 10¹¹`. -/

open Topimatic MeasureTheory

noncomputable section

namespace Topimatic.HighRange

open ArchHomogeneous SmoothApplied PoleForm TwoTranslates

/-- `erfc 6 ≤ e^{−36} ≤ 10⁻¹⁵`. -/
lemma erfc_six_tiny : erfcB 6 ≤ 1 / 10 ^ 15 := by
  have hint1 : IntegrableOn (fun t : ℝ => Real.exp (-t ^ 2)) (Set.Ioi 6) := by
    have := (integrable_exp_neg_mul_sq (b := 1) one_pos).integrableOn (s := Set.Ioi 6)
    simpa using this
  have hint2 : IntegrableOn (fun t : ℝ => t * Real.exp (-t ^ 2)) (Set.Ioi 6) := by
    have := (integrable_mul_exp_neg_mul_sq (b := 1) one_pos).integrableOn (s := Set.Ioi 6)
    simpa using this
  have hmono : ∫ t in Set.Ioi (6 : ℝ), Real.exp (-t ^ 2)
      ≤ ∫ t in Set.Ioi (6 : ℝ), t * Real.exp (-t ^ 2) :=
    setIntegral_mono_on hint1 hint2 measurableSet_Ioi (fun t ht => by
      have h1 : (1 : ℝ) ≤ t := by have := Set.mem_Ioi.mp ht; linarith
      have := Real.exp_pos (-t ^ 2)
      nlinarith)
  rw [integral_Ioi_mul_exp_neg_sq] at hmono
  have hsp : 1 ≤ Real.sqrt Real.pi := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
  have he : Real.exp (-(6 : ℝ) ^ 2) ≤ 1 / 10 ^ 15 := by
    have h36 : (10 : ℝ) ^ 15 ≤ Real.exp 36 := by
      have h := Real.exp_one_gt_d9
      have hp := Real.exp_one_pow 36
      have h4 : (2.7182 : ℝ) ^ 36 ≤ Real.exp 1 ^ 36 := pow_le_pow_left₀ (by norm_num) (by linarith) 36
      rw [hp] at h4
      norm_num at h4 ⊢
      linarith
    rw [show -(6 : ℝ) ^ 2 = -36 by norm_num, Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) h36
  unfold erfcB
  have hp0 : 0 < Real.sqrt Real.pi := by linarith
  calc 2 / Real.sqrt Real.pi * ∫ t in Set.Ioi (6 : ℝ), Real.exp (-t ^ 2)
      ≤ 2 / Real.sqrt Real.pi * (Real.exp (-(6 : ℝ) ^ 2) / 2) :=
        mul_le_mul_of_nonneg_left hmono (by positivity)
    _ = Real.exp (-(6 : ℝ) ^ 2) / Real.sqrt Real.pi := by field_simp
    _ ≤ Real.exp (-(6 : ℝ) ^ 2) := div_le_self (Real.exp_pos _).le hsp
    _ ≤ 1 / 10 ^ 15 := he

/-- `e^{−36} ≤ 10⁻¹⁵`. -/
lemma exp_neg36 : Real.exp (-(6 : ℝ) ^ 2) ≤ 1 / 10 ^ 15 := by
  have h36 : (10 : ℝ) ^ 15 ≤ Real.exp 36 := by
    have h := Real.exp_one_gt_d9
    have hp := Real.exp_one_pow 36
    have h4 : (2.7182 : ℝ) ^ 36 ≤ Real.exp 1 ^ 36 := pow_le_pow_left₀ (by norm_num) (by linarith) 36
    rw [hp] at h4
    norm_num at h4 ⊢
    linarith
  rw [show -(6 : ℝ) ^ 2 = -36 by norm_num, Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by positivity) h36

/-- The window losses `L₁ + L₂` far from zero. -/
lemma L_small {X e : ℝ} (hX : 10 ^ 10 ≤ X) (_he0 : 0 ≤ e) (he : e ≤ 1 / 10 ^ 15) :
    L1 X e + L2 X e ≤ 1 / 10 ^ 8 := by
  have hX0 : 0 < X := lt_of_lt_of_le (by norm_num) hX
  set u : ℝ := 1 / X with hu
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ 1 / 10 ^ 10 := one_div_le_one_div_of_le (by norm_num) hX
  have h3 : Real.sqrt 3 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have h30 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have e : L1 X e + L2 X e = 2 * u + 3 * Real.sqrt 3 / 2 * u ^ 2 + 3 * u ^ 2
      + 9 * Real.sqrt 3 / 4 * u ^ 3 + 122 * e := by
    unfold L1 L2; rw [hu]; field_simp; ring
  rw [e]
  have hu2 : u ^ 2 ≤ u := by nlinarith
  have hu3 : u ^ 3 ≤ u := by nlinarith
  have a1 : 3 * Real.sqrt 3 / 2 * u ^ 2 ≤ 3 * u := by nlinarith
  have a2 : 9 * Real.sqrt 3 / 4 * u ^ 3 ≤ 5 * u := by nlinarith
  norm_num at hu1 he ⊢
  nlinarith

/-- The pole loss far from zero: `e^{1/4 − b²}(12 + 16(b + 1)² + 1) ≤ 10⁻³`. -/
lemma poleLoss_small {b : ℝ} (hb : 10 ^ 10 ≤ b) : poleLoss 1 b ≤ 1 / 10 ^ 3 := by
  have hb0 : 0 < b := lt_of_lt_of_le (by norm_num) hb
  set y : ℝ := b ^ 2 - 1 / 4 with hy
  have hb1 : 1 ≤ b := le_trans (by norm_num) hb
  have hyb : b ^ 2 / 2 ≤ y := by rw [hy]; nlinarith
  have hy0 : 0 < y := lt_of_lt_of_le (by positivity) hyb
  have hq := Real.quadratic_le_exp_of_nonneg hy0.le
  have hE : Real.exp ((1 / 4 - b ^ 2) / 1 ^ 2) ≤ 2 / y ^ 2 := by
    rw [show (1 / 4 - b ^ 2) / 1 ^ 2 = -y by rw [hy]; ring, Real.exp_neg]
    rw [show 2 / y ^ 2 = (y ^ 2 / 2)⁻¹ by field_simp]
    exact inv_anti₀ (by positivity) (by nlinarith)
  have hy2 : b ^ 4 / 4 ≤ y ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hyb 2
    nlinarith
  have hE' : 2 / y ^ 2 ≤ 8 / b ^ 4 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hP : 12 + (16 * (b + 1) ^ 2 + 1) / 1 ^ 2 ≤ 65 * b ^ 2 := by
    rw [one_pow, div_one]; nlinarith
  have hP0 : 0 ≤ 12 + (16 * (b + 1) ^ 2 + 1) / 1 ^ 2 := by positivity
  unfold poleLoss
  have h1 : 2 * Real.exp ((1 / 4 - b ^ 2) / 1 ^ 2) * (12 + (16 * (b + 1) ^ 2 + 1) / 1 ^ 2)
      ≤ 2 * (8 / b ^ 4) * (65 * b ^ 2) := by
    apply mul_le_mul _ hP hP0 (by positivity)
    linarith [hE.trans hE']
  refine h1.trans ?_
  have e : 2 * (8 / b ^ 4) * (65 * b ^ 2) = 1040 / b ^ 2 := by field_simp; ring
  rw [e, div_le_div_iff₀ (by positivity) (by norm_num)]
  have : (10 : ℝ) ^ 20 ≤ b ^ 2 := by
    have := pow_le_pow_left₀ (by norm_num) hb 2; norm_num at this ⊢; linarith
  nlinarith

/-- The Binet lower bound at centre `c`, `S = 1`, `κ = 6`. -/
def Fone (c : ℝ) : ℝ :=
  1 / (2 * Real.sqrt Real.pi) * ((Real.log ((c - 6 * 1) / 2) - 1 / (c - 6 * 1))
    - (Real.log ((c - 6 * 1) / 2) - 1 / (c - 6 * 1) + aPsi + 1) * erfcB 6)

/-- `F` increases with the centre. -/
lemma Fone_mono {b c : ℝ} (hb : 8 ≤ b) (hbc : b ≤ c) : Fone b ≤ Fone c := by
  have he := erfc_six_tiny
  have hx : 0 < b - 6 * 1 := by linarith
  have hlog : Real.log ((b - 6 * 1) / 2) ≤ Real.log ((c - 6 * 1) / 2) :=
    Real.log_le_log (by positivity) (by linarith)
  have hinv : 1 / (c - 6 * 1) ≤ 1 / (b - 6 * 1) := one_div_le_one_div_of_le hx (by linarith)
  have hq : 0 ≤ 1 / (2 * Real.sqrt Real.pi) := by positivity
  unfold Fone
  apply mul_le_mul_of_nonneg_left _ hq
  have h1e : 0 ≤ 1 - erfcB 6 := by norm_num at he; linarith
  nlinarith [mul_le_mul_of_nonneg_left (show Real.log ((b - 6 * 1) / 2) - 1 / (b - 6 * 1)
    ≤ Real.log ((c - 6 * 1) / 2) - 1 / (c - 6 * 1) by linarith) h1e]

/-- **The high-range margin is nonnegative at `S = 1`** once the lower centre exceeds `10¹¹`. -/
theorem margin_one_nonneg {b : ℝ} (hb : 10 ^ 11 ≤ b) :
    0 ≤ margin 1 6 b (Fone b) := by
  have hpi3 := Real.pi_gt_three
  have hpi4 := Real.pi_lt_d4
  have hsp0 : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hsp : Real.sqrt Real.pi ≤ 1.7725 := Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith⟩
  set σ : ℝ := 1 / (2 * Real.sqrt Real.pi) with hσ
  have hσ0 : 0.28 ≤ σ := by
    rw [hσ, le_div_iff₀ (by positivity)]; nlinarith
  have h2σ : 1 / Real.sqrt Real.pi = 2 * σ := by rw [hσ]; field_simp
  have he := erfc_six_tiny
  have he0 := erfcB_nonneg 6
  have ha := WSeams.aPsi_le
  have ha0 := binet_aPsi_nonneg
  have hB := HeightOne.primeB_one_le
  have hB2 := primeB2_one_le
  have hB0 : 0 ≤ primeB 1 := tsum_nonneg (primeTerm_zero_nonneg 1)
  have hB20 : 0 ≤ OrderTwo.primeB2 1 := tsum_nonneg (OrderTwo.primeTerm2_nonneg 1)
  -- `L ≥ 24 − 10⁻¹⁰`
  have hlog : (24 : ℝ) ≤ Real.log ((b - 6 * 1) / 2) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have h := Real.exp_one_lt_d9
    have hp := Real.exp_one_pow 24
    have h4 : Real.exp 1 ^ 24 ≤ (2.7183 : ℝ) ^ 24 :=
      pow_le_pow_left₀ (Real.exp_pos _).le (by linarith) 24
    rw [hp] at h4
    norm_num at h4 ⊢
    linarith
  have hinv : 1 / (b - 6 * 1) ≤ 1 / 10 ^ 10 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hinv0 : 0 ≤ 1 / (b - 6 * 1) := by
    have : 0 < b - 6 * 1 := by linarith
    positivity
  have hlogpi : Real.log Real.pi ≤ 1.39 := by
    have h1 : Real.log Real.pi ≤ Real.log 4 := Real.log_le_log (by positivity) (by linarith)
    have h2 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_lt_d9
    norm_num at this
    linarith
  have heR : erfcR 6 = erfcB 6 := rfl
  have hL := L_small (X := b - 6 * 1) (e := erfcR 6) (by linarith) (by rw [heR]; exact he0)
    (by rw [heR]; exact he)
  have hP := poleLoss_small (b := b) (by linarith)
  have hV : 2 * (5 / Real.pi * (1 ^ 2 * Real.exp (-(6 : ℝ) ^ 2))) ≤ 4 / 10 ^ 15 := by
    have h := exp_neg36
    have hpi : 5 / Real.pi ≤ 2 := by rw [div_le_iff₀ Real.pi_pos]; linarith
    have := mul_le_mul hpi h (Real.exp_pos _).le (by norm_num)
    rw [one_pow, one_mul]
    norm_num at this ⊢
    linarith
  -- the bracket
  set Lb : ℝ := Real.log ((b - 6 * 1) / 2) - 1 / (b - 6 * 1) with hLbdef
  have hLb : 24 - 1 / 10 ^ 10 ≤ Lb := by rw [hLbdef]; linarith
  have h1e : 0 ≤ 1 - erfcB 6 := by norm_num at he; linarith
  have hm1 := mul_le_mul_of_nonneg_left hLb h1e
  have hm2 : (aPsi + 1) * erfcB 6 ≤ 5.5 * (1 / 10 ^ 15) :=
    mul_le_mul (by linarith) he he0 (by norm_num)
  set bracket : ℝ := (Lb - (Lb + aPsi + 1) * erfcB 6)
      - (L2 (b - 6 * 1) (erfcR 6) + L1 (b - 6 * 1) (erfcR 6))
      - Real.log Real.pi - 2 * (primeB 1 + 1 ^ 2 / 2 * OrderTwo.primeB2 1) with hbrdef
  have hbr : 1.5 ≤ bracket := by
    have e : Lb - (Lb + aPsi + 1) * erfcB 6 = (1 - erfcB 6) * Lb - (aPsi + 1) * erfcB 6 := by ring
    rw [hbrdef, e]
    norm_num at hm1 hm2 hL he ⊢
    nlinarith
  have key : margin 1 6 b (Fone b)
      = σ * bracket - 2 * (5 / Real.pi * (1 ^ 2 * Real.exp (-(6 : ℝ) ^ 2))) - poleLoss 1 b := by
    rw [hbrdef, hσ]
    unfold margin archLoss Fone
    rw [← hLbdef, h2σ, hσ]
    ring
  rw [key]
  have := mul_le_mul hσ0 hbr (by norm_num) (by linarith)
  norm_num at hV hP this ⊢
  linarith

/-- **The high range at `S = 1`**: every pair of centres whose lower centre is at least `10¹¹` is
in the `High` regime, with `κ = 6` and `F` the Binet lower bound at the lower centre. -/
theorem high_one {m h : ℝ} (hh : 0 < h) (hc : 10 ^ 11 ≤ m - h) : LambdaTwo.High 1 m h := by
  have hb : 2 ≤ m - h - 6 * 1 := by linarith
  have hm : 2 ≤ m - 6 * 1 := by linarith
  refine ⟨6, Fone (m - h), by norm_num, by linarith, ?_, ?_, margin_one_nonneg hc⟩
  · exact binet_arch_ge ClauseC.binetBound (S := 1) (κ := 6) one_pos (by norm_num) hb
  · exact (Fone_mono (by linarith) (by linarith)).trans
      (binet_arch_ge ClauseC.binetBound (S := 1) (κ := 6) one_pos (by norm_num) hm)

/-- **The hypothesis `hhigh` at `S = 1`, `c₀ = 10¹¹`**, in the form used by
`two_translates_published`. -/
theorem hhigh_one : ∀ m h : ℝ, 0 ≤ m → 0 < h → 10 ^ 11 ≤ m - h → LambdaTwo.High 1 m h :=
  fun _ _ _ hh hc => high_one hh hc

end Topimatic.HighRange

