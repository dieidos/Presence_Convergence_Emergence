/- Principal attachment: A12; location: Proof.
Used by the 33 anchors: A12, A13, AF, T1. -/
import Proof.«6_The_C_cycle».«64_Collective_reception».A12_08_ReflectedContour
import Proof.«5_The_P_cycle».«54_Almost_all_centres».A04_01_AnalyticBounds

/-!
# Towards `ExplicitFormula`, step E7, first part: the growth of `ψ`, and integrability

* `norm_digamma_le`: for `Re z ≥ ¼`, `‖ψ(z)‖ ≤ 2 + K₀ ‖z − 1‖`, from the series of `ψ`
  (`ClauseC.tendsto_digamma_series`) and `log(n + 2) ≤ H_{n+1} ≤ 1 + log(n + 1)`;
* `Q(s) = 1/s + 1/(s − 1) + ψ(s/2)/2` and `norm_Q_le`: for `½ ≤ Re s ≤ 2`, `‖s − 1‖ ≥ ½`,
  `‖Q(s)‖ ≤ (5 + K₀) + K₀ |Im s|`;
* `integrable_hLine_mul`: the Gaussian `hLine` times a continuous function of linear growth is
  integrable.
No `sorry`, no `axiom`.
-/

open Topimatic MeasureTheory Filter Topology Complex
open scoped Interval

noncomputable section

namespace Topimatic.EF7

open EF5

/-! ## The growth of `ψ` -/

/-- `K₀ = Σ_j 1/((j + 1)(j + ¼))`. -/
def K0 : ℝ := ∑' j : ℕ, 1 / (((j : ℝ) + 1) * ((j : ℝ) + 1 / 4))

lemma summable_K0 : Summable (fun j : ℕ => 1 / (((j : ℝ) + 1) * ((j : ℝ) + 1 / 4))) := by
  have h0 := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
  have h : Summable (fun j : ℕ => 4 * (1 / ((j : ℝ) + 1) ^ 2)) :=
    (h0.congr fun j => by push_cast; ring).mul_left 4
  refine h.of_nonneg_of_le (fun j => by positivity) (fun j => ?_)
  have h1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have h2 : (0 : ℝ) < (j : ℝ) + 1 / 4 := by positivity
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  nlinarith

lemma K0_nonneg : 0 ≤ K0 := tsum_nonneg fun j => by positivity

lemma log_sub_harmonic (n : ℕ) (hn : 1 ≤ n) :
    |Real.log n - ∑ j ∈ Finset.range (n + 1), ((j : ℝ) + 1)⁻¹| ≤ 2 := by
  have hH : ∑ j ∈ Finset.range (n + 1), ((j : ℝ) + 1)⁻¹ = (harmonic (n + 1) : ℝ) := by
    unfold harmonic; push_cast; rfl
  rw [hH]
  have hl := log_add_one_le_harmonic (n + 1)
  have hu := harmonic_le_one_add_log (n + 1)
  push_cast at hl hu
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have a1 : Real.log n ≤ Real.log ((n : ℝ) + 1 + 1) := Real.log_le_log hn0 (by linarith)
  have a2 : Real.log ((n : ℝ) + 1) ≤ Real.log 2 + Real.log n := by
    rw [← Real.log_mul (by norm_num) hn0.ne']
    exact Real.log_le_log (by linarith) (by linarith)
  have a3 := Real.log_two_lt_d9
  rw [abs_le]
  constructor <;> linarith

lemma norm_term_le (z : ℂ) (hz : 1 / 4 ≤ z.re) (j : ℕ) :
    ‖((j : ℂ) + 1)⁻¹ - (z + (j : ℂ))⁻¹‖ ≤ ‖z - 1‖ * (1 / (((j : ℝ) + 1) * ((j : ℝ) + 1 / 4))) := by
  have hz0 : 0 < z.re := by linarith
  have hj1 : ((j : ℂ) + 1) ≠ 0 := by
    have : ((j : ℂ) + 1) = ((j + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [this]; exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
  have hzj : z + (j : ℂ) ≠ 0 := ClauseC.add_nat_ne_zero hz0 j
  have e : ((j : ℂ) + 1)⁻¹ - (z + (j : ℂ))⁻¹ = (z - 1) / (((j : ℂ) + 1) * (z + (j : ℂ))) := by
    field_simp; ring
  rw [e, norm_div, norm_mul]
  have h1 : ‖(j : ℂ) + 1‖ = (j : ℝ) + 1 := by
    have : ((j : ℂ) + 1) = (((j : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have h2 : (j : ℝ) + 1 / 4 ≤ ‖z + (j : ℂ)‖ := by
    have := Complex.re_le_norm (z + (j : ℂ))
    simp at this
    linarith
  rw [h1, mul_one_div]
  apply div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
  gcongr

/-- **The growth of `ψ`.** For `Re z ≥ ¼`, `‖ψ(z)‖ ≤ 2 + K₀ ‖z − 1‖`. -/
theorem norm_digamma_le {z : ℂ} (hz : 1 / 4 ≤ z.re) : ‖digammaC z‖ ≤ 2 + K0 * ‖z - 1‖ := by
  have hz0 : 0 < z.re := by linarith
  have hlim := (ClauseC.tendsto_digamma_series hz0).norm
  refine le_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  set H : ℝ := ∑ j ∈ Finset.range (n + 1), ((j : ℝ) + 1)⁻¹ with hHdef
  have hsplit : (Real.log n : ℂ) - ∑ j ∈ Finset.range (n + 1), (z + (j : ℂ))⁻¹
      = ((Real.log n - H : ℝ) : ℂ)
        + ∑ j ∈ Finset.range (n + 1), (((j : ℂ) + 1)⁻¹ - (z + (j : ℂ))⁻¹) := by
    rw [Finset.sum_sub_distrib, hHdef]
    push_cast
    ring
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  have hA : ‖((Real.log n - H : ℝ) : ℂ)‖ ≤ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact log_sub_harmonic n hn
  have hB : ‖∑ j ∈ Finset.range (n + 1), (((j : ℂ) + 1)⁻¹ - (z + (j : ℂ))⁻¹)‖ ≤ K0 * ‖z - 1‖ := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun j _ => norm_term_le z hz j).trans ?_
    rw [← Finset.mul_sum, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (summable_K0.sum_le_tsum _ (fun j _ => by positivity)) (norm_nonneg _)
  linarith

/-! ## `Q(s) = 1/s + 1/(s − 1) + ψ(s/2)/2` -/

def Q (s : ℂ) : ℂ := 1 / s + 1 / (s - 1) + digammaC (s / 2) / 2

theorem norm_Q_le {s : ℂ} (h1 : 1 / 2 ≤ s.re) (h2 : s.re ≤ 2) (h3 : 1 / 2 ≤ ‖s - 1‖) :
    ‖Q s‖ ≤ (5 + K0) + K0 * |s.im| := by
  have hK := K0_nonneg
  have hs : 1 / 2 ≤ ‖s‖ := le_trans h1 (Complex.re_le_norm s)
  have hs0 : 0 < ‖s‖ := by linarith
  have hs1 : 0 < ‖s - 1‖ := by linarith
  have a : ‖1 / s‖ ≤ 2 := by
    rw [norm_div, norm_one, div_le_iff₀ hs0]; linarith
  have b : ‖1 / (s - 1)‖ ≤ 2 := by
    rw [norm_div, norm_one, div_le_iff₀ hs1]; linarith
  have hre : 1 / 4 ≤ (s / 2).re := by simp; linarith
  have hd := norm_digamma_le hre
  have hn : ‖s / 2 - 1‖ ≤ 1 + |s.im| := by
    calc ‖s / 2 - 1‖ ≤ |(s / 2 - 1).re| + |(s / 2 - 1).im| := Complex.norm_le_abs_re_add_abs_im _
      _ ≤ 1 + |s.im| := by
        have e1 : (s / 2 - 1).re = s.re / 2 - 1 := by simp
        have e2 : (s / 2 - 1).im = s.im / 2 := by simp
        rw [e1, e2, abs_div, abs_two]
        have : |s.re / 2 - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith
        have : 0 ≤ |s.im| := abs_nonneg _
        linarith
  have c : ‖digammaC (s / 2) / 2‖ ≤ 1 + K0 + K0 * |s.im| := by
    rw [norm_div, Complex.norm_two, div_le_iff₀ (by norm_num)]
    have : K0 * ‖s / 2 - 1‖ ≤ K0 * (1 + |s.im|) := mul_le_mul_of_nonneg_left hn hK
    have : 0 ≤ K0 * |s.im| := mul_nonneg hK (abs_nonneg _)
    linarith
  calc ‖Q s‖ ≤ ‖1 / s‖ + ‖1 / (s - 1)‖ + ‖digammaC (s / 2) / 2‖ := by
        unfold Q; exact (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
    _ ≤ 2 + 2 + (1 + K0 + K0 * |s.im|) := by gcongr
    _ = (5 + K0) + K0 * |s.im| := by ring

/-! ## Holomorphy -/

lemma analyticAt_Gamma {w : ℂ} (hw : 0 < w.re) : AnalyticAt ℂ Complex.Gamma w := by
  have hU : {u : ℂ | 0 < u.re} ∈ 𝓝 w :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hw
  refine DifferentiableOn.analyticAt (fun u hu => ?_) hU
  refine (Complex.differentiableAt_Gamma u fun m hm => ?_).differentiableWithinAt
  have : 0 < u.re := hu
  rw [hm] at this
  simp at this
  linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

lemma differentiableAt_digamma {w : ℂ} (hw : 0 < w.re) : DifferentiableAt ℂ digammaC w := by
  have hG := analyticAt_Gamma hw
  show DifferentiableAt ℂ (fun z => deriv Complex.Gamma z / Complex.Gamma z) w
  exact hG.deriv.differentiableAt.div hG.differentiableAt (Complex.Gamma_ne_zero_of_re_pos hw)

lemma differentiableAt_Q {s : ℂ} (h0 : 0 < s.re) (h1 : s ≠ 1) : DifferentiableAt ℂ Q s := by
  have hs0 : s ≠ 0 := by rintro rfl; simp at h0
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr h1
  have hre : 0 < (s / 2).re := by simp; linarith
  have dh : DifferentiableAt ℂ (fun u : ℂ => u / 2) s := by fun_prop
  have d3 : DifferentiableAt ℂ (fun u : ℂ => digammaC (u / 2)) s :=
    DifferentiableAt.comp (g := digammaC) (f := fun u : ℂ => u / 2) s
      (differentiableAt_digamma hre) dh
  have da : DifferentiableAt ℂ (fun u : ℂ => 1 / u) s := by
    simpa [one_div] using differentiableAt_inv hs0
  have db : DifferentiableAt ℂ (fun u : ℂ => 1 / (u - 1)) s := by
    have h1' : DifferentiableAt ℂ (fun u : ℂ => u - 1) s := by fun_prop
    have := DifferentiableAt.comp (g := fun u : ℂ => u⁻¹) (f := fun u : ℂ => u - 1) s
      (differentiableAt_inv hs1) h1'
    simpa [one_div, Function.comp_def] using this
  show DifferentiableAt ℂ (fun u => 1 / u + 1 / (u - 1) + digammaC (u / 2) / 2) s
  exact (da.add db).add (d3.div_const 2)

/-- `Q` is continuous on `Re s = σ` for `σ > 0`, `σ ≠ 1`. -/
lemma continuous_Q_line {σ : ℝ} (h0 : 0 < σ) (h1 : σ ≠ 1) :
    Continuous (fun y : ℝ => Q ((σ : ℂ) + (y : ℂ) * I)) := by
  refine continuous_iff_continuousAt.mpr fun y => ?_
  have hre : ((σ : ℂ) + (y : ℂ) * I).re = σ := by simp
  have hne : (σ : ℂ) + (y : ℂ) * I ≠ 1 := fun e => h1 (by rw [← hre, e]; simp)
  exact ContinuousAt.comp (g := Q) (differentiableAt_Q (by rw [hre]; exact h0) hne).continuousAt
    (by fun_prop)

/-! ## Integrability against the Gaussian -/

theorem integrable_hLine_mul {S : ℝ} (hS : 0 < S) (c σ α β : ℝ) (hβ : 0 ≤ β) {F : ℝ → ℂ}
    (hF : Continuous F) (hb : ∀ y, ‖F y‖ ≤ α + β * |y|) :
    Integrable (fun y => EF.hLine S c σ y * F y) := by
  set b : ℝ := 1 / S ^ 2 with hbdef
  have hb0 : 0 < b := by positivity
  set A := Real.exp ((1 / 2 - σ) ^ 2 / S ^ 2) with hA
  have g1 : Integrable (fun y : ℝ => Real.exp (-b * (y - c) ^ 2)) :=
    (integrable_exp_neg_mul_sq hb0).comp_sub_right c
  have g2 : Integrable (fun y : ℝ => |y - c| * Real.exp (-b * (y - c) ^ 2)) := by
    have := ((integrable_mul_exp_neg_mul_sq hb0).norm).comp_sub_right c
    refine this.congr (Eventually.of_forall fun y => ?_)
    simp only [norm_mul, Real.norm_eq_abs, Real.abs_exp]
  have hg : Integrable (fun y : ℝ => A * ((α + β * |c|) * Real.exp (-b * (y - c) ^ 2)
      + β * (|y - c| * Real.exp (-b * (y - c) ^ 2)))) :=
    ((g1.const_mul _).add (g2.const_mul _)).const_mul _
  refine hg.mono' ((EF.continuous_hLine S c σ).mul hF).aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  rw [norm_mul, EF.norm_hLine S c σ y hS.ne']
  have e : Real.exp (((1 / 2 - σ) ^ 2 - (y - c) ^ 2) / S ^ 2)
      = A * Real.exp (-b * (y - c) ^ 2) := by
    rw [hA, ← Real.exp_add]; congr 1; rw [hbdef]; field_simp; ring
  rw [e]
  have hy : |y| ≤ |y - c| + |c| := by linarith [abs_sub_abs_le_abs_sub y c]
  have hF' : ‖F y‖ ≤ (α + β * |c|) + β * |y - c| := by
    nlinarith [hb y, mul_le_mul_of_nonneg_left hy hβ]
  have hE : 0 ≤ A * Real.exp (-b * (y - c) ^ 2) := by positivity
  calc A * Real.exp (-b * (y - c) ^ 2) * ‖F y‖
      ≤ A * Real.exp (-b * (y - c) ^ 2) * ((α + β * |c|) + β * |y - c|) :=
        mul_le_mul_of_nonneg_left hF' hE
    _ = A * ((α + β * |c|) * Real.exp (-b * (y - c) ^ 2)
        + β * (|y - c| * Real.exp (-b * (y - c) ^ 2))) := by ring

lemma integrable_hLine {S : ℝ} (hS : 0 < S) (c σ : ℝ) : Integrable (EF.hLine S c σ) :=
  (integrable_norm_iff (EF.continuous_hLine S c σ).aestronglyMeasurable).mp
    (EF.integrable_norm_hLine hS c σ)

/-- `Q` on `Re s = σ`, `σ ∈ {½, 2}`, against the Gaussian. -/
theorem integrable_Q_line {S : ℝ} (hS : 0 < S) (c : ℝ) {σ : ℝ} (h1 : 1 / 2 ≤ σ) (h2 : σ ≤ 2)
    (h3 : 1 / 2 ≤ |σ - 1|) :
    Integrable (fun y : ℝ => EF.hLine S c σ y * Q ((σ : ℂ) + (y : ℂ) * I)) := by
  refine integrable_hLine_mul hS c σ (5 + K0) K0 K0_nonneg
    (continuous_Q_line (by linarith) (fun e => by rw [e] at h3; norm_num at h3)) (fun y => ?_)
  have hre : ((σ : ℂ) + (y : ℂ) * I).re = σ := by simp
  have him : ((σ : ℂ) + (y : ℂ) * I).im = y := by simp
  have h := norm_Q_le (s := (σ : ℂ) + (y : ℂ) * I) (by rw [hre]; exact h1) (by rw [hre]; exact h2)
    (by
      refine h3.trans ?_
      have := Complex.abs_re_le_norm ((σ : ℂ) + (y : ℂ) * I - 1)
      simpa using this)
  rwa [him] at h

end Topimatic.EF7

