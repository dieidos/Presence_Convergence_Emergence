/- Principal attachment: T16; location: Proof.
Used by the 33 anchors: none (outside the closure of the 33 anchors).
Role: support of T16, attached to its link of the schema path; not a proved step of the path. -/
import Proof.«2_Emergence».T16_43_NumericsLowRange
import Proof.«2_Emergence».T16_23_NumericsPrimeB
import Proof.«2_Emergence».T16_13_RootCertificates
import Proof.«5_The_P_cycle».«51_Barrier_for_upper_bounds».T04_08_WidthSign
import Proof.«5_The_P_cycle».«51_Barrier_for_upper_bounds».T04_01_PropositionN

/-! No `sorry`, no `axiom`.

# The straddling regime (`hstr`) and `Λ₂` under `PlattTrudgian`, `TrudgianS` and `hhigh`

At the constants of `LambdaTwoSynthesis.two_translates_published`: `S = 217/256`, `κ = 6`, `d = 131`,
`H = 3 000 175 332 800`, and `c₀ = 0.96 H = 2 880 168 319 488`.

* `wLow_ge`: `wLow(c) ≥ 1` for every centre `c ≥ H − d − 2S` (the fine bracket of Theorem W,
  with `erfc 6 ≤ 1/20`, `a_ψ ≤ 9/2`, `log((c − 6S)/2) ≥ 27` and `B(217/256) ≤ 5.6`,
  `LambdaTwoNumerics.primeB_S0_le`).
* `K0_le`: `K₀ ≤ 8` (by telescoping, `1/((j+1)(j+1/4)) ≤ 8/(j+1) − 8/(j+2)`).
* `mid_sq_le`: at the middle, `midBound(m, h)² ≤ e^{−R_f/S²}/15` whenever `h ≥ 10¹⁰`,
  `0 ≤ m ≤ c₀ + h`; the bracketed bound is `≤ 21 + 3|m| ≤ 10¹³ h`, and `h e^{−h²/S²} ≤ e^{−h}`.
* `hstr_S0`: the hypothesis `hstr`, verbatim; every straddling pair has
  `h > (H − d − c₀)/2 > 10¹⁰`.
* `lambda2_published`: **`0 ≤ kform Z (217/256) m h x y`** for all `m`, `h > 0`, `x`, `y`, under
  `PlattTrudgian Z H`, `TrudgianS` and the single numerical inequality `hhigh` (high range,
  `m − h ≥ c₀`). -/

open Topimatic Topimatic.Fine Topimatic.EmergenceBound Topimatic.EmergenceAlign Real

noncomputable section

namespace Topimatic.LambdaTwoNumerics

open Topimatic.LambdaTwoSynthesis Topimatic.LambdaTwo

variable {ι : Type*}

/-- `c₀ = 0.96 H`. -/
def c0 : ℝ := 2880168319488


lemma sqrt_pi_hi : Real.sqrt Real.pi ≤ 1.7725 :=
  Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith [Real.pi_lt_d4]⟩

lemma sqrt_pi_one : 1 ≤ Real.sqrt Real.pi := by
  rw [show (1 : ℝ) = Real.sqrt 1 by simp]
  exact Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])

lemma log_pi_le : Real.log Real.pi ≤ 1.39 := by
  have h1 : Real.log Real.pi ≤ Real.log 4 :=
    Real.log_le_log (by positivity) (by linarith [Real.pi_lt_d2])
  have h2 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have := Real.log_two_lt_d9
  norm_num at this
  linarith

lemma log_pi_nonneg : 0 ≤ Real.log Real.pi := Real.log_nonneg (by linarith [Real.pi_gt_three])

/-! ## The lower bound of theorem W above `H − d − 2S` -/

lemma wLow_aux {s Br P : ℝ} (hs : 0.239 ≤ s) (hBr : 12.6 ≤ Br) (hP : P ≤ Real.exp (-1)) :
    1 ≤ s * Br - 2 * P := by
  have h := mul_le_mul hs hBr (by norm_num) (by linarith)
  have he1 := Real.exp_neg_one_lt_d9
  linarith

/-- **`wLow(c) ≥ 1` for `c ≥ H − d − 2S`.** -/
theorem wLow_ge {c : ℝ} (hc : 3000175332800 - 131 - 2 * (217 / 256) ≤ c) :
    1 ≤ wLow (217 / 256) 6 c := by
  have hB : primeB (217 / 256) ≤ 5.6 := primeB_S0_le
  have hx : (0 : ℝ) < c - 6 * (217 / 256) := by linarith
  have he0 := erfcB_nonneg 6
  have he := erfcB_six_le
  have ha := WSeams.aPsi_le
  unfold wLow
  rw [fine_eq aPsi (erfcB 6) hx]
  have hlog : (27 : ℝ) ≤ Real.log ((c - 6 * (217 / 256)) / 2) := by
    rw [Real.le_log_iff_exp_le (div_pos hx (by norm_num))]
    have h := Real.exp_one_lt_d9
    have hp := Real.exp_one_pow 27
    have h4 : Real.exp 1 ^ 27 ≤ (2.7183 : ℝ) ^ 27 :=
      pow_le_pow_left₀ (Real.exp_pos _).le (by linarith) 27
    rw [hp] at h4
    norm_num at h4 ⊢
    linarith
  have hinv : 1 / (c - 6 * (217 / 256)) ≤ 1 / 1000 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hL : (26.9 : ℝ) ≤ Real.log ((c - 6 * (217 / 256)) / 2) - 1 / (c - 6 * (217 / 256)) := by
    linarith
  have hm1 : (0.95 : ℝ) * 26.9
      ≤ (1 - erfcB 6) * (Real.log ((c - 6 * (217 / 256)) / 2) - 1 / (c - 6 * (217 / 256))) :=
    mul_le_mul (by norm_num at he ⊢; linarith) hL (by norm_num) (by norm_num at he ⊢; linarith)
  have hm2 : (aPsi + 1) * erfcB 6 ≤ 5.5 * (1 / 20) :=
    (mul_le_mul_of_nonneg_right (by linarith) he0).trans
      (mul_le_mul_of_nonneg_left he (by norm_num))
  have hlp := log_pi_le
  have hs : (0.239 : ℝ) ≤ (217 / 256) / (2 * Real.sqrt Real.pi) := by
    have := sqrt_pi_hi
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hpole : Real.exp ((1 / 4 - c ^ 2) / (217 / 256 : ℝ) ^ 2) ≤ Real.exp (-1) := by
    apply Real.exp_le_exp.mpr
    rw [div_le_iff₀ (by norm_num)]
    have h1 : (1 : ℝ) ≤ c := by linarith
    nlinarith
  refine wLow_aux hs ?_ hpole
  linarith

/-! ## `K₀ ≤ 8` -/

lemma K0_partial (n : ℕ) :
    ∑ j ∈ Finset.range n, 1 / (((j : ℝ) + 1) * ((j : ℝ) + 1 / 4)) ≤ 8 - 8 / ((n : ℝ) + 1) := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.sum_range_succ]
    push_cast
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have step : 1 / (((k : ℝ) + 1) * ((k : ℝ) + 1 / 4)) ≤ 8 / ((k : ℝ) + 1) - 8 / ((k : ℝ) + 1 + 1) := by
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

/-- **`K₀ ≤ 8`** (the true value is `4.867…`). -/
lemma K0_le : EF7.K0 ≤ 8 := by
  unfold EF7.K0
  apply Real.tsum_le_of_sum_range_le (fun j => by positivity)
  intro n
  have := K0_partial n
  have : 0 ≤ 8 / ((n : ℝ) + 1) := by positivity
  linarith

/-! ## The bound at the middle -/

/-- The bracketed bound of `midBound`, term by term. -/
lemma M_le {a K q1 q2 ip s1 L s2 B E1 S : ℝ} (ha : 0 ≤ a) (hK0 : 0 ≤ K) (hK8 : K ≤ 8)
    (hq1 : 0 ≤ q1) (hq1' : q1 ≤ 2) (hq2 : 0 ≤ q2) (hq2' : q2 ≤ 3) (hip : ip ≤ 1 / 6)
    (hE1 : E1 ≤ 3) (hs1L : s1 * L ≤ 1) (hs2B : s2 * B ≤ 5.6) (hS0 : 0 ≤ S) (hS1 : S ≤ 1) :
    2 * E1 + ip * (((2 + K) + K * a) * q1 + K * S * q2) + s1 * L + s2 * B ≤ 21 + 3 * a := by
  have hKa : 0 ≤ K * a := mul_nonneg hK0 ha
  have h1 : ((2 + K) + K * a) * q1 ≤ (10 + 8 * a) * 2 :=
    mul_le_mul (by nlinarith) hq1' hq1 (by linarith)
  have h2 : K * S * q2 ≤ 8 * 1 * 3 :=
    mul_le_mul (mul_le_mul hK8 hS1 hS0 (by norm_num)) hq2' hq2 (by norm_num)
  have hin0 : 0 ≤ ((2 + K) + K * a) * q1 + K * S * q2 :=
    add_nonneg (mul_nonneg (by linarith) hq1) (mul_nonneg (mul_nonneg hK0 hS0) hq2)
  have h3 : ip * (((2 + K) + K * a) * q1 + K * S * q2) ≤ 1 / 6 * ((10 + 8 * a) * 2 + 8 * 1 * 3) :=
    mul_le_mul hip (by linarith) hin0 (by norm_num)
  linarith

lemma M_nonneg {a K q1 q2 ip s1 L s2 B E1 S : ℝ} (ha : 0 ≤ a) (hK0 : 0 ≤ K)
    (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hip0 : 0 ≤ ip) (hE1 : 0 ≤ E1) (hs1 : 0 ≤ s1) (hL : 0 ≤ L)
    (hs2 : 0 ≤ s2) (hB : 0 ≤ B) (hS0 : 0 ≤ S) :
    0 ≤ 2 * E1 + ip * (((2 + K) + K * a) * q1 + K * S * q2) + s1 * L + s2 * B := by
  have hKa : 0 ≤ K * a := mul_nonneg hK0 ha
  have hin0 : 0 ≤ ((2 + K) + K * a) * q1 + K * S * q2 :=
    add_nonneg (mul_nonneg (by linarith) hq1) (mul_nonneg (mul_nonneg hK0 hS0) hq2)
  have := mul_nonneg hip0 hin0
  have := mul_nonneg hs1 hL
  have := mul_nonneg hs2 hB
  linarith

/-- The cross factor crushes the bound: `(e^{−h²/S²} M)² ≤ e^{−R_f/S²}/15`. -/
lemma mid_aux {M a h : ℝ} (hM0 : 0 ≤ M) (hM : M ≤ 21 + 3 * a) (ha : a ≤ c0 + h)
    (hh : 10 ^ 10 ≤ h) : (Real.exp (-(h ^ 2 / (217 / 256 : ℝ) ^ 2)) * M) ^ 2 ≤ kb0 := by
  unfold c0 at ha
  have h1 : (1 : ℝ) ≤ h := by linarith
  have hU : M ≤ 10 ^ 13 * h := by linarith
  have hE : Real.exp (-(h ^ 2 / (217 / 256 : ℝ) ^ 2)) ≤ Real.exp (-(h ^ 2)) := by
    apply Real.exp_le_exp.mpr
    have : h ^ 2 ≤ h ^ 2 / (217 / 256 : ℝ) ^ 2 := by
      rw [le_div_iff₀ (by norm_num)]; nlinarith
    linarith
  have hhe : h ≤ Real.exp h := by linarith [Real.add_one_le_exp h]
  have hEh : Real.exp (-(h ^ 2)) * h ≤ Real.exp (-h) := by
    calc Real.exp (-(h ^ 2)) * h ≤ Real.exp (-(h ^ 2)) * Real.exp h :=
          mul_le_mul_of_nonneg_left hhe (Real.exp_pos _).le
      _ = Real.exp (-(h ^ 2) + h) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-h) := Real.exp_le_exp.mpr (by nlinarith)
  have hP0 : 0 ≤ Real.exp (-(h ^ 2 / (217 / 256 : ℝ) ^ 2)) * M := mul_nonneg (Real.exp_pos _).le hM0
  have hPV : Real.exp (-(h ^ 2 / (217 / 256 : ℝ) ^ 2)) * M ≤ 10 ^ 13 * Real.exp (-h) := by
    calc Real.exp (-(h ^ 2 / (217 / 256 : ℝ) ^ 2)) * M
        ≤ Real.exp (-(h ^ 2)) * (10 ^ 13 * h) := mul_le_mul hE hU hM0 (Real.exp_pos _).le
      _ = 10 ^ 13 * (Real.exp (-(h ^ 2)) * h) := by ring
      _ ≤ 10 ^ 13 * Real.exp (-h) := mul_le_mul_of_nonneg_left hEh (by norm_num)
  have hsq := pow_le_pow_left₀ hP0 hPV 2
  have he2 : (10 ^ 13 * Real.exp (-h)) ^ 2 = 10 ^ 26 * Real.exp (-(2 * h)) := by
    rw [mul_pow, sq (Real.exp (-h)), ← Real.exp_add]; ring_nf
  have hF := exp_le_div_two_pow (a := -(2 * h))
    (b := -((2 * 28 + 33) ^ 2 + (28 + 2 * 33 + 1) ^ 2) / (217 / 256 : ℝ) ^ 2) 100
    (by norm_num; linarith)
  rw [he2] at hsq
  unfold kb0
  have hF0 := Real.exp_pos (-((2 * 28 + 33) ^ 2 + (28 + 2 * 33 + 1) ^ 2) / (217 / 256 : ℝ) ^ 2)
  set F := Real.exp (-((2 * 28 + 33) ^ 2 + (28 + 2 * 33 + 1) ^ 2) / (217 / 256 : ℝ) ^ 2)
  norm_num at hF hsq ⊢
  linarith

/-- **The middle**: `midBound(m, h)² ≤ e^{−R_f/S²}/15` for `h ≥ 10¹⁰`, `0 ≤ m ≤ c₀ + h`. -/
theorem mid_sq_le {m h : ℝ} (hm : 0 ≤ m) (hmh : m ≤ c0 + h) (hh : 10 ^ 10 ≤ h) :
    midBound (217 / 256) m h ^ 2 ≤ kb0 := by
  have hpi3 := Real.pi_gt_three
  have hpi4 := Real.pi_lt_d2
  have hsp1 := sqrt_pi_one
  have hE1 : Real.exp ((1 / 4 - m ^ 2) / (217 / 256 : ℝ) ^ 2) ≤ 3 := by
    have : Real.exp ((1 / 4 - m ^ 2) / (217 / 256 : ℝ) ^ 2) ≤ Real.exp 1 := by
      apply Real.exp_le_exp.mpr
      rw [div_le_iff₀ (by norm_num)]
      nlinarith
    linarith [Real.exp_one_lt_d9]
  have hq1 : Real.sqrt (Real.pi / (1 / (217 / 256 : ℝ) ^ 2)) ≤ 2 := by
    apply Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    rw [div_le_iff₀ (by norm_num)]; norm_num; linarith
  have hq2 : Real.sqrt (Real.pi / (1 / (2 * (217 / 256 : ℝ) ^ 2))) ≤ 3 := by
    apply Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    rw [div_le_iff₀ (by norm_num)]; norm_num; linarith
  have hip : 1 / (2 * Real.pi) ≤ 1 / 6 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hs1 : (217 / 256 : ℝ) / (2 * Real.sqrt Real.pi) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hs2 : (217 / 256 : ℝ) / Real.sqrt Real.pi ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hB := primeB_S0_le
  have hB0 : 0 ≤ primeB (217 / 256) := tsum_nonneg (primeTerm_zero_nonneg _)
  have hlabs : |Real.log Real.pi| ≤ 1.39 := by
    rw [abs_of_nonneg log_pi_nonneg]; exact log_pi_le
  have hs1L : (217 / 256 : ℝ) / (2 * Real.sqrt Real.pi) * |Real.log Real.pi| ≤ 1 := by
    have := mul_le_mul hs1 hlabs (abs_nonneg _) (by norm_num)
    linarith
  have hs2B : (217 / 256 : ℝ) / Real.sqrt Real.pi * primeB (217 / 256) ≤ 5.6 := by
    have := mul_le_mul hs2 hB hB0 (by norm_num)
    linarith
  have hM := M_le (abs_nonneg m) EF7.K0_nonneg K0_le (Real.sqrt_nonneg _) hq1 (Real.sqrt_nonneg _) hq2
    hip hE1 hs1L hs2B (S := 217 / 256) (by norm_num) (by norm_num)
  have hM0 := M_nonneg (q1 := Real.sqrt (Real.pi / (1 / (217 / 256 : ℝ) ^ 2)))
    (q2 := Real.sqrt (Real.pi / (1 / (2 * (217 / 256 : ℝ) ^ 2))))
    (abs_nonneg m) EF7.K0_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (show 0 ≤ 1 / (2 * Real.pi) by positivity)
    (Real.exp_pos ((1 / 4 - m ^ 2) / (217 / 256 : ℝ) ^ 2)).le
    (show 0 ≤ (217 / 256 : ℝ) / (2 * Real.sqrt Real.pi) by positivity) (abs_nonneg (Real.log Real.pi))
    (show 0 ≤ (217 / 256 : ℝ) / Real.sqrt Real.pi by positivity) hB0 (S := 217 / 256) (by norm_num)
  unfold midBound
  exact mid_aux hM0 hM (by rw [abs_of_nonneg hm]; exact hmh) hh

/-! ## `hstr` and `Λ₂` -/

/-- **`hstr`**, at the constants of `two_translates_published` (`κ = 6`, `c₀ = 0.96 H`). -/
theorem hstr_S0 : ∀ m h : ℝ, 0 ≤ m → 0 < h → m - h < c0 → Published.H - 131 < m + h →
    2 ≤ m + h - 6 * (217 / 256) ∧ 0 ≤ wLow (217 / 256) 6 (m + h) ∧
    ((|m - h| + 2 * (217 / 256) ≤ Published.H - 131 ∧ 0 ≤ kbLow nuTrudgian 28 Published.H 33 (217 / 256) 131
        ∧ midBound (217 / 256) m h ^ 2
          ≤ wLow (217 / 256) 6 (m + h) * kbLow nuTrudgian 28 Published.H 33 (217 / 256) 131)
      ∨ (2 ≤ |m - h| - 6 * (217 / 256) ∧ 0 ≤ wLow (217 / 256) 6 |m - h|
        ∧ midBound (217 / 256) m h ^ 2 ≤ wLow (217 / 256) 6 (m + h) * wLow (217 / 256) 6 |m - h|)) := by
  intro m h hm hh hmh hH
  have hHe := LambdaHyp.H_eq
  have hh10 : 10 ^ 10 ≤ h := by unfold c0 at hmh; linarith
  have hmc : m ≤ c0 + h := by linarith
  have hmid := mid_sq_le hm hmc hh10
  have hkb := kbLow_S0_ge
  have hkb0 := kb0_pos
  have hkb1 : kb0 ≤ 1 := by
    unfold kb0
    have : Real.exp (-((2 * 28 + 33) ^ 2 + (28 + 2 * 33 + 1) ^ 2) / (217 / 256 : ℝ) ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by norm_num)
    linarith
  have hwa : 1 ≤ wLow (217 / 256) 6 (m + h) := wLow_ge (by linarith)
  refine ⟨by linarith, by linarith, ?_⟩
  by_cases hc : |m - h| + 2 * (217 / 256) ≤ Published.H - 131
  · left
    refine ⟨hc, by linarith, ?_⟩
    calc midBound (217 / 256) m h ^ 2 ≤ kb0 := hmid
      _ = 1 * kb0 := by ring
      _ ≤ wLow (217 / 256) 6 (m + h) * kbLow nuTrudgian 28 Published.H 33 (217 / 256) 131 :=
          mul_le_mul hwa hkb hkb0.le (by linarith)
  · right
    push Not at hc
    have hwb : 1 ≤ wLow (217 / 256) 6 |m - h| := wLow_ge (by linarith)
    refine ⟨by linarith, by linarith, ?_⟩
    calc midBound (217 / 256) m h ^ 2 ≤ kb0 := hmid
      _ ≤ 1 * 1 := by linarith
      _ ≤ wLow (217 / 256) 6 (m + h) * wLow (217 / 256) 6 |m - h| :=
          mul_le_mul hwa hwb (by norm_num) (by linarith)

/-- **`Λ₂` at width `217/256`, under `PlattTrudgian`, `TrudgianS` and `hhigh` alone.** The Weil
form on two Gaussian translates of width `217/256` is nonnegative at all centres `m ± h` (`h > 0`)
and for all coefficients `x, y`, as soon as the high range (`m − h ≥ 0.96 H`) holds. The three
numerical inequalities `hnear`, `hfar`, `hstr` are proved here (`T16_43_NumericsLowRange`, `T16_23_NumericsPrimeB`, this file). -/
theorem lambda2_published (Z : Spectrum ι)
    (hPT : PlattTrudgian Z Published.H) (hTS : TrudgianS Z ThetaGap.rsTheta EmergenceBound.trudE 28)
    (hhigh : ∀ m h : ℝ, 0 ≤ m → 0 < h → c0 ≤ m - h → High (217 / 256) m h)
    (m h x y : ℝ) (hh : 0 < h) : 0 ≤ kform Z (217 / 256) m h x y :=
  two_translates_published Z hPT hTS (S := 217 / 256) (d := 131) (by norm_num) (by norm_num)
    (by norm_num) hnear_S0 hfar_S0 c0 hhigh (κ := 6) (by norm_num) hstr_S0 m h x y hh

end Topimatic.LambdaTwoNumerics

