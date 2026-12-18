/- Principal attachment: T16; location: Proof.
Used by the 33 anchors: none (outside the closure of the 33 anchors).
Role: support of T16, attached to its link of the schema path; not a proved step of the path. -/
import Proof.«2_Emergence».T16_44_NumericsStraddle
import Proof.«2_Emergence».T16_42_HighRangeWidthOne
import Proof.«5_The_P_cycle».«51_Barrier_for_upper_bounds».T04_01_PropositionN

/-! No `sorry`, no `axiom`.

# Width `S = 1`: `hnear`, `hfar`, `hstr`, and the two-translate form

At the constants of `HighRange.two_translates_one`: `S = 1`, `d = 131`, `t_G = 28`, `G₀ = 33`,
`κ = 6`, `H = Published.H = 3 000 175 332 800`, `ν = nuTrudgian`, `c₀ = 10¹¹`. The lemmas of
`T16_43_NumericsLowRange` and `T16_44_NumericsStraddle` (written at `S = 217/256`) are carried over to `S = 1`; `sNu_le`,
`exp_le_div_two_pow`, `chain`, `K0_le`, `M_le` are reused as is.

* `hnear_one`, `hfar_one`: the two low-range hypotheses, verbatim. In logarithms:
  `−131² = −17 161` against `−(61² + 95²) = −12 746` (`hnear`) and `−(89² + 95²) = −16 946`
  (`hfar`, gap `215`, of which `2²⁰⁰` is kept).
* `kbLow_one_ge`: `kbLow ≥ e^{−16 946}/15`.
* `wLow_one_ge`: `wLow 1 6 c ≥ 1` for `c ≥ H − 133`, with `B(1) ≤ 3.1752`
  (`HeightOne.primeB_one_le`).
* `mid_sq_one_le`: `midBound(1, m, h)² ≤ e^{−16 946}/15` for `h ≥ 10¹⁰`, `0 ≤ m ≤ 10¹¹ + h`.
* `hstr_one`: the hypothesis `hstr`, verbatim; every straddling pair has
  `h > (H − 131 − 10¹¹)/2 > 10¹⁰`.
* `two_translates_width_one`: **`0 ≤ kform Z 1 m h x y`** for all `m`, `h > 0`, `x`, `y`, under
  `PlattTrudgian Z Published.H` and `TrudgianS Z ThetaGap.rsTheta EmergenceBound.trudE 28` only.

This statement asserts positivity of the Weil form on two Gaussian translates of width 1, under
two named hypotheses (published results, not formalised). It says nothing more. -/

open Topimatic Topimatic.Fine Topimatic.EmergenceBound Topimatic.EmergenceAlign Real

noncomputable section

namespace Topimatic.LambdaTwoNumerics

open Topimatic.LambdaTwoSynthesis Topimatic.LambdaTwo

variable {ι : Type*}

/-! ## The low range at `S = 1` -/

/-- `8 e^{−2·131} ≤ 1/2`. -/
lemma q_one : 8 * Real.exp (-(2 * 131 / (1 : ℝ) ^ 2)) ≤ 1 / 2 := by
  have h := exp_le_div_two_pow (a := -(2 * 131 / (1 : ℝ) ^ 2)) (b := 0) 4 (by norm_num)
  rw [Real.exp_zero] at h
  linarith

/-- `sNu` at `S = 1`, `d = 131`. -/
lemma sNu_one : sNu nuTrudgian 3000175332800 1 131
    ≤ 2 * (7 * (3000175332800 + 1) * (1 + 2 * 131 ^ 2 / (1 : ℝ) ^ 2)
      * Real.exp (-(131 ^ 2) / (1 : ℝ) ^ 2)) :=
  sNu_le H_ge (by norm_num) (by norm_num) q_one

/-- `e^{1/4} ≤ 3`. -/
lemma X_one : Real.exp (1 / (4 * (1 : ℝ) ^ 2)) ≤ 3 := by
  have h1 : Real.exp (1 / (4 * (1 : ℝ) ^ 2)) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by norm_num)
  linarith [Real.exp_one_lt_d9]

/-- `e^{−2} ≤ 1/4`, hence `(1 − e^{−2})² ≥ 9/16`. -/
lemma Y_one : 9 / 16 ≤ (1 - Real.exp (-(2 / (1 : ℝ)))) ^ 2 := by
  have h := exp_le_div_two_pow (a := -(2 / (1 : ℝ))) (b := 0) 2 (by norm_num)
  rw [Real.exp_zero] at h
  have h0 := Real.exp_pos (-(2 / (1 : ℝ)))
  set e := Real.exp (-(2 / (1 : ℝ)))
  norm_num at h
  nlinarith

/-- **`hnear` at `S = 1`, `d = 131`.** -/
theorem hnear_one :
    4 * (8 * Real.exp (1 / (4 * 1 ^ 2)) * (1 + (2 * 1 ^ 2 + 1 / 4) / 1 ^ 2)
          * sNu nuTrudgian Published.H 1 131)
        ≤ Real.exp (-1) * Real.exp (-((28 + 33) ^ 2 + (28 + 2 * 33 + 1) ^ 2) / 1 ^ 2)
            / (2 * 1 ^ 2 + ((28 + 33) ^ 2 + (28 + 2 * 33 + 1) ^ 2)) := by
  rw [LambdaHyp.H_eq]
  have hE := exp_le_div_two_pow (a := -(131 ^ 2) / (1 : ℝ) ^ 2)
    (b := -((28 + 33) ^ 2 + (28 + 2 * 33 + 1) ^ 2) / (1 : ℝ) ^ 2) 100 (by norm_num)
  have hc := chain 100 X_one (sNu_nonneg H_ge)
    (show (0 : ℝ) ≤ 1 + (2 * (1 : ℝ) ^ 2 + 1 / 4) / (1 : ℝ) ^ 2 by norm_num)
    (by norm_num) sNu_one hE
  have hF0 := Real.exp_pos (-((28 + 33) ^ 2 + (28 + 2 * 33 + 1) ^ 2) / (1 : ℝ) ^ 2)
  have hprod := mul_le_mul_of_nonneg_right Real.exp_neg_one_gt_d9.le hF0.le
  refine hc.trans ?_
  refine le_trans ?_ (div_le_div_of_nonneg_right hprod (by norm_num))
  set F := Real.exp (-((28 + 33) ^ 2 + (28 + 2 * 33 + 1) ^ 2) / (1 : ℝ) ^ 2)
  norm_num
  linarith

/-- **`hfar` at `S = 1`, `d = 131`.** -/
theorem hfar_one :
    4 * (8 * Real.exp (1 / (4 * 1 ^ 2)) * (1 + (2 * Published.H ^ 2 + 1 / 4) / 1 ^ 2)
          * sNu nuTrudgian Published.H 1 131)
        ≤ Real.exp (-((2 * 28 + 33) ^ 2 + (28 + 2 * 33 + 1) ^ 2) / 1 ^ 2)
            * (1 - Real.exp (-(2 / 1))) ^ 2 / 8 := by
  rw [LambdaHyp.H_eq]
  have hE := exp_le_div_two_pow (a := -(131 ^ 2) / (1 : ℝ) ^ 2)
    (b := -((2 * 28 + 33) ^ 2 + (28 + 2 * 33 + 1) ^ 2) / (1 : ℝ) ^ 2) 200 (by norm_num)
  have hc := chain 200 X_one (sNu_nonneg H_ge)
    (show (0 : ℝ) ≤ 1 + (2 * (3000175332800 : ℝ) ^ 2 + 1 / 4) / (1 : ℝ) ^ 2 by norm_num)
    (by norm_num) sNu_one hE
  have hF0 := Real.exp_pos (-((2 * 28 + 33) ^ 2 + (28 + 2 * 33 + 1) ^ 2) / (1 : ℝ) ^ 2)
  have hprod := mul_le_mul_of_nonneg_left Y_one hF0.le
  refine hc.trans ?_
  refine le_trans ?_ (div_le_div_of_nonneg_right hprod (by norm_num))
  set F := Real.exp (-((2 * 28 + 33) ^ 2 + (28 + 2 * 33 + 1) ^ 2) / (1 : ℝ) ^ 2)
  norm_num
  linarith

/-- The lower bound of `kbLow` at `S = 1`: `e^{−(89² + 95²)}/15`. -/
def kb1 : ℝ := Real.exp (-((2 * 28 + 33) ^ 2 + (28 + 2 * 33 + 1) ^ 2) / (1 : ℝ) ^ 2) / 15

lemma kb1_pos : 0 < kb1 := by unfold kb1; positivity

/-- **`kbLow ≥ e^{−R_f}/15`** at `S = 1`, `d = 131`. -/
theorem kbLow_one_ge : kb1 ≤ kbLow nuTrudgian 28 Published.H 33 1 131 := by
  unfold kbLow kb1
  rw [LambdaHyp.H_eq]
  have hE := exp_le_div_two_pow (a := -(131 ^ 2) / (1 : ℝ) ^ 2)
    (b := -((2 * 28 + 33) ^ 2 + (28 + 2 * 33 + 1) ^ 2) / (1 : ℝ) ^ 2) 200 (by norm_num)
  have hc := chain 200 X_one (sNu_nonneg H_ge)
    (show (0 : ℝ) ≤ 1 + (2 * (1 : ℝ) ^ 2 + 1 / 4) / (1 : ℝ) ^ 2 by norm_num)
    (by norm_num) sNu_one hE
  have hF0 := Real.exp_pos (-((2 * 28 + 33) ^ 2 + (28 + 2 * 33 + 1) ^ 2) / (1 : ℝ) ^ 2)
  have hprod := mul_le_mul_of_nonneg_left Y_one hF0.le
  set F := Real.exp (-((2 * 28 + 33) ^ 2 + (28 + 2 * 33 + 1) ^ 2) / (1 : ℝ) ^ 2)
  set G := F * (1 - Real.exp (-(2 / (1 : ℝ)))) ^ 2
  set L := 4 * (8 * Real.exp (1 / (4 * (1 : ℝ) ^ 2))
      * (1 + (2 * (1 : ℝ) ^ 2 + 1 / 4) / (1 : ℝ) ^ 2)
      * sNu nuTrudgian 3000175332800 1 131)
  norm_num at hc hprod ⊢
  linarith

/-! ## The lower bound of theorem W at `S = 1` -/

/-- **`wLow 1 6 c ≥ 1` for `c ≥ H − d − 2`.** -/
theorem wLow_one_ge {c : ℝ} (hc : 3000175332800 - 131 - 2 * 1 ≤ c) : 1 ≤ wLow 1 6 c := by
  have hB : primeB 1 ≤ 3.1752 := HeightOne.primeB_one_le
  have hx : (0 : ℝ) < c - 6 * 1 := by linarith
  have he0 := erfcB_nonneg 6
  have he := erfcB_six_le
  have ha := WSeams.aPsi_le
  unfold wLow
  rw [fine_eq aPsi (erfcB 6) hx]
  have hlog : (27 : ℝ) ≤ Real.log ((c - 6 * 1) / 2) := by
    rw [Real.le_log_iff_exp_le (div_pos hx (by norm_num))]
    have h := Real.exp_one_lt_d9
    have hp := Real.exp_one_pow 27
    have h4 : Real.exp 1 ^ 27 ≤ (2.7183 : ℝ) ^ 27 :=
      pow_le_pow_left₀ (Real.exp_pos _).le (by linarith) 27
    rw [hp] at h4
    norm_num at h4 ⊢
    linarith
  have hinv : 1 / (c - 6 * 1) ≤ 1 / 1000 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hL : (26.9 : ℝ) ≤ Real.log ((c - 6 * 1) / 2) - 1 / (c - 6 * 1) := by
    linarith
  have hm1 : (0.95 : ℝ) * 26.9
      ≤ (1 - erfcB 6) * (Real.log ((c - 6 * 1) / 2) - 1 / (c - 6 * 1)) :=
    mul_le_mul (by norm_num at he ⊢; linarith) hL (by norm_num) (by norm_num at he ⊢; linarith)
  have hm2 : (aPsi + 1) * erfcB 6 ≤ 5.5 * (1 / 20) :=
    (mul_le_mul_of_nonneg_right (by linarith) he0).trans
      (mul_le_mul_of_nonneg_left he (by norm_num))
  have hlp := log_pi_le
  have hs : (0.239 : ℝ) ≤ 1 / (2 * Real.sqrt Real.pi) := by
    have := sqrt_pi_hi
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hpole : Real.exp ((1 / 4 - c ^ 2) / (1 : ℝ) ^ 2) ≤ Real.exp (-1) := by
    apply Real.exp_le_exp.mpr
    rw [div_le_iff₀ (by norm_num)]
    have h1 : (1 : ℝ) ≤ c := by linarith
    nlinarith
  refine wLow_aux hs ?_ hpole
  linarith

/-! ## The bound at the middle at `S = 1` -/

/-- The cross factor crushes the bound: `(e^{−h²} M)² ≤ e^{−R_f}/15`. -/
lemma mid_aux_one {M a h : ℝ} (hM0 : 0 ≤ M) (hM : M ≤ 21 + 3 * a) (ha : a ≤ 10 ^ 11 + h)
    (hh : 10 ^ 10 ≤ h) : (Real.exp (-(h ^ 2 / (1 : ℝ) ^ 2)) * M) ^ 2 ≤ kb1 := by
  have h1 : (1 : ℝ) ≤ h := by linarith
  have hU : M ≤ 10 ^ 13 * h := by linarith
  have hE : Real.exp (-(h ^ 2 / (1 : ℝ) ^ 2)) ≤ Real.exp (-(h ^ 2)) :=
    Real.exp_le_exp.mpr (le_of_eq (by ring))
  have hhe : h ≤ Real.exp h := by linarith [Real.add_one_le_exp h]
  have hEh : Real.exp (-(h ^ 2)) * h ≤ Real.exp (-h) := by
    calc Real.exp (-(h ^ 2)) * h ≤ Real.exp (-(h ^ 2)) * Real.exp h :=
          mul_le_mul_of_nonneg_left hhe (Real.exp_pos _).le
      _ = Real.exp (-(h ^ 2) + h) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-h) := Real.exp_le_exp.mpr (by nlinarith)
  have hP0 : 0 ≤ Real.exp (-(h ^ 2 / (1 : ℝ) ^ 2)) * M := mul_nonneg (Real.exp_pos _).le hM0
  have hPV : Real.exp (-(h ^ 2 / (1 : ℝ) ^ 2)) * M ≤ 10 ^ 13 * Real.exp (-h) := by
    calc Real.exp (-(h ^ 2 / (1 : ℝ) ^ 2)) * M
        ≤ Real.exp (-(h ^ 2)) * (10 ^ 13 * h) := mul_le_mul hE hU hM0 (Real.exp_pos _).le
      _ = 10 ^ 13 * (Real.exp (-(h ^ 2)) * h) := by ring
      _ ≤ 10 ^ 13 * Real.exp (-h) := mul_le_mul_of_nonneg_left hEh (by norm_num)
  have hsq := pow_le_pow_left₀ hP0 hPV 2
  have he2 : (10 ^ 13 * Real.exp (-h)) ^ 2 = 10 ^ 26 * Real.exp (-(2 * h)) := by
    rw [mul_pow, sq (Real.exp (-h)), ← Real.exp_add]; ring_nf
  have hF := exp_le_div_two_pow (a := -(2 * h))
    (b := -((2 * 28 + 33) ^ 2 + (28 + 2 * 33 + 1) ^ 2) / (1 : ℝ) ^ 2) 100
    (by norm_num; linarith)
  rw [he2] at hsq
  unfold kb1
  have hF0 := Real.exp_pos (-((2 * 28 + 33) ^ 2 + (28 + 2 * 33 + 1) ^ 2) / (1 : ℝ) ^ 2)
  set F := Real.exp (-((2 * 28 + 33) ^ 2 + (28 + 2 * 33 + 1) ^ 2) / (1 : ℝ) ^ 2)
  set P := (Real.exp (-(h ^ 2 / (1 : ℝ) ^ 2)) * M) ^ 2
  set Q := Real.exp (-(2 * h))
  norm_num at hF hsq ⊢
  linarith

/-- **The middle at `S = 1`**: `midBound(1, m, h)² ≤ e^{−R_f}/15` for `h ≥ 10¹⁰`, `0 ≤ m ≤ 10¹¹ + h`. -/
theorem mid_sq_one_le {m h : ℝ} (hm : 0 ≤ m) (hmh : m ≤ 10 ^ 11 + h) (hh : 10 ^ 10 ≤ h) :
    midBound 1 m h ^ 2 ≤ kb1 := by
  have hpi3 := Real.pi_gt_three
  have hpi4 := Real.pi_lt_d2
  have hsp1 := sqrt_pi_one
  have hE1 : Real.exp ((1 / 4 - m ^ 2) / (1 : ℝ) ^ 2) ≤ 3 := by
    have : Real.exp ((1 / 4 - m ^ 2) / (1 : ℝ) ^ 2) ≤ Real.exp 1 := by
      apply Real.exp_le_exp.mpr
      rw [div_le_iff₀ (by norm_num)]
      nlinarith
    linarith [Real.exp_one_lt_d9]
  have hq1 : Real.sqrt (Real.pi / (1 / (1 : ℝ) ^ 2)) ≤ 2 := by
    apply Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    rw [div_le_iff₀ (by norm_num)]; norm_num; linarith
  have hq2 : Real.sqrt (Real.pi / (1 / (2 * (1 : ℝ) ^ 2))) ≤ 3 := by
    apply Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    rw [div_le_iff₀ (by norm_num)]; norm_num; linarith
  have hip : 1 / (2 * Real.pi) ≤ 1 / 6 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hs1 : (1 : ℝ) / (2 * Real.sqrt Real.pi) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hs2 : (1 : ℝ) / Real.sqrt Real.pi ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hB : primeB 1 ≤ 3.1752 := HeightOne.primeB_one_le
  have hB0 : 0 ≤ primeB 1 := tsum_nonneg (primeTerm_zero_nonneg _)
  have hlabs : |Real.log Real.pi| ≤ 1.39 := by
    rw [abs_of_nonneg log_pi_nonneg]; exact log_pi_le
  have hs1L : (1 : ℝ) / (2 * Real.sqrt Real.pi) * |Real.log Real.pi| ≤ 1 := by
    have := mul_le_mul hs1 hlabs (abs_nonneg _) (by norm_num)
    linarith
  have hs2B : (1 : ℝ) / Real.sqrt Real.pi * primeB 1 ≤ 5.6 := by
    have := mul_le_mul hs2 hB hB0 (by norm_num)
    linarith
  have hM := M_le (abs_nonneg m) EF7.K0_nonneg K0_le (Real.sqrt_nonneg _) hq1 (Real.sqrt_nonneg _) hq2
    hip hE1 hs1L hs2B (S := 1) (by norm_num) (by norm_num)
  have hM0 := M_nonneg (q1 := Real.sqrt (Real.pi / (1 / (1 : ℝ) ^ 2)))
    (q2 := Real.sqrt (Real.pi / (1 / (2 * (1 : ℝ) ^ 2))))
    (abs_nonneg m) EF7.K0_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (show 0 ≤ 1 / (2 * Real.pi) by positivity)
    (Real.exp_pos ((1 / 4 - m ^ 2) / (1 : ℝ) ^ 2)).le
    (show 0 ≤ (1 : ℝ) / (2 * Real.sqrt Real.pi) by positivity) (abs_nonneg (Real.log Real.pi))
    (show 0 ≤ (1 : ℝ) / Real.sqrt Real.pi by positivity) hB0 (S := 1) (by norm_num)
  unfold midBound
  exact mid_aux_one hM0 hM (by rw [abs_of_nonneg hm]; exact hmh) hh

/-! ## `hstr` and the two-translate form at `S = 1` -/

/-- **`hstr` at `S = 1`** (`κ = 6`, `d = 131`, `c₀ = 10¹¹`), verbatim the hypothesis of
`HighRange.two_translates_one`. -/
theorem hstr_one : ∀ m h : ℝ, 0 ≤ m → 0 < h → m - h < 10 ^ 11 → Published.H - 131 < m + h →
    2 ≤ m + h - 6 * 1 ∧ 0 ≤ wLow 1 6 (m + h) ∧
    ((|m - h| + 2 * 1 ≤ Published.H - 131 ∧ 0 ≤ kbLow nuTrudgian 28 Published.H 33 1 131
        ∧ midBound 1 m h ^ 2 ≤ wLow 1 6 (m + h) * kbLow nuTrudgian 28 Published.H 33 1 131)
      ∨ (2 ≤ |m - h| - 6 * 1 ∧ 0 ≤ wLow 1 6 |m - h|
        ∧ midBound 1 m h ^ 2 ≤ wLow 1 6 (m + h) * wLow 1 6 |m - h|)) := by
  intro m h hm hh hmh hH
  have hHe := LambdaHyp.H_eq
  have hh10 : 10 ^ 10 ≤ h := by linarith
  have hmc : m ≤ 10 ^ 11 + h := by linarith
  have hmid := mid_sq_one_le hm hmc hh10
  have hkb := kbLow_one_ge
  have hkb0 := kb1_pos
  have hkb1 : kb1 ≤ 1 := by
    unfold kb1
    have : Real.exp (-((2 * 28 + 33) ^ 2 + (28 + 2 * 33 + 1) ^ 2) / (1 : ℝ) ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by norm_num)
    linarith
  have hwa : 1 ≤ wLow 1 6 (m + h) := wLow_one_ge (by linarith)
  refine ⟨by linarith, by linarith, ?_⟩
  by_cases hc : |m - h| + 2 * 1 ≤ Published.H - 131
  · left
    refine ⟨hc, by linarith, ?_⟩
    calc midBound 1 m h ^ 2 ≤ kb1 := hmid
      _ = 1 * kb1 := by ring
      _ ≤ wLow 1 6 (m + h) * kbLow nuTrudgian 28 Published.H 33 1 131 :=
          mul_le_mul hwa hkb hkb0.le (by linarith)
  · right
    push Not at hc
    have hwb : 1 ≤ wLow 1 6 |m - h| := wLow_one_ge (by linarith)
    refine ⟨by linarith, by linarith, ?_⟩
    calc midBound 1 m h ^ 2 ≤ kb1 := hmid
      _ ≤ 1 * 1 := by linarith
      _ ≤ wLow 1 6 (m + h) * wLow 1 6 |m - h| :=
          mul_le_mul hwa hwb (by norm_num) (by linarith)

/-- **Two translates at width 1, under `PlattTrudgian` and `TrudgianS` only.** The Weil form on
two Gaussian translates of width 1 is nonnegative at all centres `m ± h` (`h > 0`) and for all
coefficients `x, y`. The four families of numerical inequalities are proved: `hhigh`
(`HighRange.hhigh_one`), `hnear`, `hfar`, `hstr` (this file). -/
theorem two_translates_width_one (Z : Spectrum ι)
    (hPT : PlattTrudgian Z Published.H) (hTS : TrudgianS Z ThetaGap.rsTheta EmergenceBound.trudE 28)
    (m h x y : ℝ) (hh : 0 < h) : 0 ≤ kform Z 1 m h x y :=
  HighRange.two_translates_one Z hPT hTS (d := 131) (by norm_num) hnear_one hfar_one (κ := 6)
    (by norm_num) hstr_one m h x y hh


end Topimatic.LambdaTwoNumerics

