/- Principal attachment: A10; location: Proof.
Used by the 33 anchors: none (outside the closure of the 33 anchors).
Role: support of A10, attached to its link of the schema path; not a proved step of the path. -/
import Proof.«6_The_C_cycle».«64_Collective_reception».A10_02_DigammaApprox

/-! Point (i) of the proposition of practice, (a): the archimedean place as a ball.

  * `archApprox S c M R n`: an `n`-step Riemann sum on `[c − R, c + R]` of
    `e^{−((r−c)/S)²} · phiM M r`, where `phiM` is the elementary finite sum of `A10_02_DigammaApprox`.
    No integral, no special function: `exp`, `log`, quotients.
  * `arch_ball`: `|archTerm S c − archApprox S c M R n| ≤ archRadius S C M R n` whenever
    `|c| ≤ C`, a sum of three explicit radii: the series of `ψ` (`∝ 1/(M+1)`), the Gaussian
    tails (`∝ (M+1) e^{−R²/2S²}`), the quadrature (`∝ R³(M+1)/n`).
  * `archRadius_sched_le`, `archRadius_tendsto`: with `M = m`, `R = S(m+1)`, `n = (m+1)⁵`, the
    radius is `≤ K/(m+1)` and tends to 0, uniformly for `|c| ≤ C`.
  * `truncCalc`, `truncCalc_error`, `totalRadius_tendsto`: the smoothed density `k_S(c)` fully computed
    (poles, Riemann sum, `log π`, primes `n < N`), with total radius
    `(S/√π)·tailB S N + archRadius`, which tends to 0.
  * `poleTerm_eq`: the poles equal `2 e^{(1/4 − c²)/S²} cos(c/S²)`. -/

noncomputable section

open MeasureTheory Filter Topology Complex
open scoped Interval

namespace Topimatic.PointOne

open Topimatic.EF7

/-! ## The integrands -/

/-- The approximate integrand: the Gaussian times `phiM`. -/
def fM (S c : ℝ) (M : ℕ) (r : ℝ) : ℝ := Real.exp (-((r - c) / S) ^ 2) * phiM M r

lemma continuous_phi : Continuous fun r : ℝ => (digammaC (1 / 4 + I * ((r : ℂ) / 2))).re := by
  have h := binet_cont.comp (continuous_id.div_const (2 : ℝ))
  refine h.congr fun r => ?_
  simp [Function.comp, Complex.ofReal_div]

lemma continuous_gauss (S c : ℝ) : Continuous fun r : ℝ => Real.exp (-((r - c) / S) ^ 2) := by
  fun_prop

lemma continuous_fM (S c : ℝ) (M : ℕ) : Continuous (fM S c M) :=
  (continuous_gauss S c).mul (continuous_phiM M)

lemma gauss_eq {S : ℝ} (hS : 0 < S) (c r : ℝ) :
    -((r - c) / S) ^ 2 = -(1 / S ^ 2) * (r - c) ^ 2 := by
  field_simp

lemma abs_fM_le {S : ℝ} (hS : 0 < S) (c : ℝ) (M : ℕ) (r : ℝ) :
    |fM S c M r| ≤ 5 * ((M : ℝ) + 1) * Real.exp (-(1 / S ^ 2) * (r - c) ^ 2) := by
  unfold fM
  rw [abs_mul, abs_of_pos (Real.exp_pos _), gauss_eq hS, mul_comm]
  exact mul_le_mul_of_nonneg_right (abs_phiM_le M r) (Real.exp_pos _).le

lemma integrable_fM {S : ℝ} (hS : 0 < S) (c : ℝ) (M : ℕ) : Integrable (fM S c M) := by
  have hb : (0 : ℝ) < 1 / S ^ 2 := by positivity
  refine ((ArchUpper.gauss_integrable hb c).const_mul (5 * ((M : ℝ) + 1))).mono'
    (continuous_fM S c M).aestronglyMeasurable (ae_of_all _ fun r => ?_)
  rw [Real.norm_eq_abs]; exact abs_fM_le hS c M r

lemma integrable_gphi {S : ℝ} (hS : 0 < S) (c : ℝ) :
    Integrable (fun r : ℝ =>
      Real.exp (-((r - c) / S) ^ 2) * (digammaC (1 / 4 + I * ((r : ℂ) / 2))).re) := by
  have hb1 : (0 : ℝ) < 1 / S ^ 2 := by positivity
  have hb2 : (0 : ℝ) < 1 / (2 * S ^ 2) := by positivity
  have hg : Integrable (fun r : ℝ =>
      ((2 + K0) + K0 * |c|) * Real.exp (-(1 / S ^ 2) * (r - c) ^ 2)
        + K0 * S * Real.exp (-(1 / (2 * S ^ 2)) * (r - c) ^ 2)) :=
    ((ArchUpper.gauss_integrable hb1 c).const_mul _).add
      ((ArchUpper.gauss_integrable hb2 c).const_mul _)
  exact hg.mono' ((continuous_gauss S c).mul continuous_phi).aestronglyMeasurable
    (ae_of_all _ fun r => ArchUpper.integrand_le hS c r)

/-- `|u| e^{−u²/S²} ≤ S e^{−u²/2S²}`. -/
lemma abs_mul_gauss_le {S : ℝ} (hS : 0 < S) (u : ℝ) :
    |u| * Real.exp (-(1 / S ^ 2) * u ^ 2) ≤ S * Real.exp (-(1 / (2 * S ^ 2)) * u ^ 2) := by
  have h1 := LipschitzK.abs_le_exp_half_sq (u / S)
  have e2 : (u / S) ^ 2 / 2 = u ^ 2 / (2 * S ^ 2) := by field_simp
  rw [e2, abs_div, abs_of_pos hS, div_le_iff₀ hS] at h1
  have e3 : Real.exp (u ^ 2 / (2 * S ^ 2)) * Real.exp (-(1 / S ^ 2) * u ^ 2)
      = Real.exp (-(1 / (2 * S ^ 2)) * u ^ 2) := by
    rw [← Real.exp_add]; congr 1; field_simp; ring
  calc |u| * Real.exp (-(1 / S ^ 2) * u ^ 2)
      ≤ (Real.exp (u ^ 2 / (2 * S ^ 2)) * S) * Real.exp (-(1 / S ^ 2) * u ^ 2) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = S * (Real.exp (u ^ 2 / (2 * S ^ 2)) * Real.exp (-(1 / S ^ 2) * u ^ 2)) := by ring
    _ = S * Real.exp (-(1 / (2 * S ^ 2)) * u ^ 2) := by rw [e3]

/-! ## (A) The series of `ψ` -/

/-- **The radius of the series.** -/
theorem abs_integral_sub_fM_le {S : ℝ} (hS : 0 < S) (c : ℝ) (M : ℕ) :
    |(∫ r : ℝ, Real.exp (-((r - c) / S) ^ 2) * (digammaC (1 / 4 + I * ((r : ℂ) / 2))).re)
        - ∫ r : ℝ, fM S c M r|
      ≤ ((2 + |c|) * Real.sqrt (Real.pi / (1 / S ^ 2))
          + S * Real.sqrt (Real.pi / (1 / (2 * S ^ 2)))) / ((M : ℝ) + 1) := by
  have hb1 : (0 : ℝ) < 1 / S ^ 2 := by positivity
  have hb2 : (0 : ℝ) < 1 / (2 * S ^ 2) := by positivity
  have hM : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  rw [← integral_sub (integrable_gphi hS c) (integrable_fM hS c M)]
  have hg : Integrable (fun r : ℝ =>
      ((2 + |c|) / ((M : ℝ) + 1)) * Real.exp (-(1 / S ^ 2) * (r - c) ^ 2)
        + (S / ((M : ℝ) + 1)) * Real.exp (-(1 / (2 * S ^ 2)) * (r - c) ^ 2)) :=
    ((ArchUpper.gauss_integrable hb1 c).const_mul _).add
      ((ArchUpper.gauss_integrable hb2 c).const_mul _)
  have hle := norm_integral_le_of_norm_le hg (ae_of_all _ fun r => by
    show ‖Real.exp (-((r - c) / S) ^ 2) * (digammaC (1 / 4 + I * ((r : ℂ) / 2))).re
      - fM S c M r‖ ≤ _
    unfold fM
    rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), gauss_eq hS]
    have h1 := abs_phi_sub_phiM M r
    have hE := Real.exp_pos (-(1 / S ^ 2) * (r - c) ^ 2)
    have hr : |r| ≤ |c| + |r - c| := by
      have : r = c + (r - c) := by ring
      conv_lhs => rw [this]
      exact abs_add_le _ _
    have hmom := abs_mul_gauss_le hS (r - c)
    calc Real.exp (-(1 / S ^ 2) * (r - c) ^ 2)
          * |(digammaC (1 / 4 + I * ((r : ℂ) / 2))).re - phiM M r|
        ≤ Real.exp (-(1 / S ^ 2) * (r - c) ^ 2) * ((2 + |r|) / ((M : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left h1 hE.le
      _ ≤ Real.exp (-(1 / S ^ 2) * (r - c) ^ 2) * ((2 + |c| + |r - c|) / ((M : ℝ) + 1)) := by
          apply mul_le_mul_of_nonneg_left _ hE.le
          apply div_le_div_of_nonneg_right _ hM.le
          linarith
      _ = ((2 + |c|) / ((M : ℝ) + 1)) * Real.exp (-(1 / S ^ 2) * (r - c) ^ 2)
          + (|r - c| * Real.exp (-(1 / S ^ 2) * (r - c) ^ 2)) / ((M : ℝ) + 1) := by ring
      _ ≤ ((2 + |c|) / ((M : ℝ) + 1)) * Real.exp (-(1 / S ^ 2) * (r - c) ^ 2)
          + (S * Real.exp (-(1 / (2 * S ^ 2)) * (r - c) ^ 2)) / ((M : ℝ) + 1) := by
          have := div_le_div_of_nonneg_right hmom hM.le
          linarith
      _ = _ := by ring)
  rw [integral_add ((ArchUpper.gauss_integrable hb1 c).const_mul _)
    ((ArchUpper.gauss_integrable hb2 c).const_mul _), integral_const_mul, integral_const_mul,
    ArchUpper.gauss_integral, ArchUpper.gauss_integral] at hle
  rw [← Real.norm_eq_abs]
  refine hle.trans (le_of_eq ?_)
  ring

/-! ## (B) The Gaussian tails -/

/-- **The radius of the tails.** -/
theorem abs_integral_sub_interval_le {S : ℝ} (hS : 0 < S) (c : ℝ) (M : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    |(∫ r : ℝ, fM S c M r) - ∫ r in (c - R)..(c + R), fM S c M r|
      ≤ 5 * ((M : ℝ) + 1) * Real.exp (-(R ^ 2 / (2 * S ^ 2)))
          * Real.sqrt (Real.pi / (1 / (2 * S ^ 2))) := by
  have hb2 : (0 : ℝ) < 1 / (2 * S ^ 2) := by positivity
  have hI := integrable_fM hS c M
  rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc,
    ← integral_add_compl measurableSet_Icc hI, add_sub_cancel_left, ← Real.norm_eq_abs]
  set B : ℝ := 5 * ((M : ℝ) + 1) * Real.exp (-(R ^ 2 / (2 * S ^ 2))) with hB
  have hB0 : 0 ≤ B := by positivity
  have hgi : Integrable (fun r : ℝ => B * Real.exp (-(1 / (2 * S ^ 2)) * (r - c) ^ 2)) :=
    (ArchUpper.gauss_integrable hb2 c).const_mul _
  have hbound : ∀ r ∈ (Set.Icc (c - R) (c + R))ᶜ,
      ‖fM S c M r‖ ≤ B * Real.exp (-(1 / (2 * S ^ 2)) * (r - c) ^ 2) := by
    intro r hr
    have hout : R ≤ |r - c| := by
      simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hr
      rcases hr with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    have hR2 : R ^ 2 ≤ (r - c) ^ 2 := by
      rw [← sq_abs (r - c)]; exact pow_le_pow_left₀ hR hout 2
    rw [Real.norm_eq_abs]
    refine (abs_fM_le hS c M r).trans ?_
    have esplit : Real.exp (-(1 / S ^ 2) * (r - c) ^ 2)
        = Real.exp (-((r - c) ^ 2 / (2 * S ^ 2))) * Real.exp (-(1 / (2 * S ^ 2)) * (r - c) ^ 2) := by
      rw [← Real.exp_add]; congr 1; field_simp; ring
    have hmono : Real.exp (-((r - c) ^ 2 / (2 * S ^ 2))) ≤ Real.exp (-(R ^ 2 / (2 * S ^ 2))) := by
      apply Real.exp_le_exp.mpr
      have := div_le_div_of_nonneg_right hR2 (by positivity : (0 : ℝ) ≤ 2 * S ^ 2)
      linarith
    rw [esplit, hB]
    have hE := Real.exp_pos (-(1 / (2 * S ^ 2)) * (r - c) ^ 2)
    have h5 : (0 : ℝ) ≤ 5 * ((M : ℝ) + 1) := by positivity
    calc 5 * ((M : ℝ) + 1) * (Real.exp (-((r - c) ^ 2 / (2 * S ^ 2)))
          * Real.exp (-(1 / (2 * S ^ 2)) * (r - c) ^ 2))
        = 5 * ((M : ℝ) + 1) * Real.exp (-((r - c) ^ 2 / (2 * S ^ 2)))
          * Real.exp (-(1 / (2 * S ^ 2)) * (r - c) ^ 2) := by ring
      _ ≤ 5 * ((M : ℝ) + 1) * Real.exp (-(R ^ 2 / (2 * S ^ 2)))
          * Real.exp (-(1 / (2 * S ^ 2)) * (r - c) ^ 2) := by
          gcongr
  have h1 := norm_integral_le_of_norm_le hgi.integrableOn
    (ae_restrict_of_forall_mem measurableSet_Icc.compl hbound)
  have h2 := setIntegral_le_integral (s := (Set.Icc (c - R) (c + R))ᶜ) hgi
    (ae_of_all _ fun r => by positivity)
  have h3 : ∫ r : ℝ, B * Real.exp (-(1 / (2 * S ^ 2)) * (r - c) ^ 2)
      = B * Real.sqrt (Real.pi / (1 / (2 * S ^ 2))) := by
    rw [integral_const_mul, ArchUpper.gauss_integral]
  exact h1.trans (h2.trans h3.le)

/-! ## (C) The quadrature -/

lemma abs_exp_sub_exp_le {a b : ℝ} (ha : a ≤ 0) (hb : b ≤ 0) :
    |Real.exp a - Real.exp b| ≤ |a - b| := by
  have key : ∀ a b : ℝ, a ≤ b → b ≤ 0 → Real.exp b - Real.exp a ≤ b - a := by
    intro a b hab hb
    have e : Real.exp a = Real.exp b * Real.exp (a - b) := by rw [← Real.exp_add]; ring_nf
    have h1 := Real.add_one_le_exp (a - b)
    have h2 : Real.exp (a - b) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h3 : Real.exp b ≤ 1 := Real.exp_le_one_iff.mpr hb
    have h4 := Real.exp_pos b
    rw [e]
    nlinarith
  rcases le_total a b with h | h
  · rw [abs_sub_comm, abs_of_nonneg (by linarith [Real.exp_le_exp.mpr h]),
      abs_sub_comm, abs_of_nonneg (by linarith)]
    exact key a b h hb
  · rw [abs_of_nonneg (by linarith [Real.exp_le_exp.mpr h]), abs_of_nonneg (by linarith)]
    exact key b a h ha

/-- The Lipschitz constant of `fM` on `[c − R, c + R]`. -/
def lipF (S : ℝ) (M : ℕ) (R : ℝ) : ℝ := 2 * R / S ^ 2 * (5 * ((M : ℝ) + 1)) + 10

lemma abs_fM_sub_le {S : ℝ} (hS : 0 < S) (c : ℝ) (M : ℕ) {R r x : ℝ}
    (hr : |r - c| ≤ R) (hx : |x - c| ≤ R) :
    |fM S c M r - fM S c M x| ≤ lipF S M R * |r - x| := by
  unfold fM lipF
  have hS2 : (0 : ℝ) < S ^ 2 := by positivity
  have hg : |Real.exp (-((r - c) / S) ^ 2) - Real.exp (-((x - c) / S) ^ 2)|
      ≤ 2 * R / S ^ 2 * |r - x| := by
    refine (abs_exp_sub_exp_le (by nlinarith [sq_nonneg ((r - c) / S)])
      (by nlinarith [sq_nonneg ((x - c) / S)])).trans ?_
    have e : -((r - c) / S) ^ 2 - -((x - c) / S) ^ 2 = (x - r) * (x + r - 2 * c) / S ^ 2 := by
      field_simp; ring
    rw [e, abs_div, abs_mul, abs_of_pos hS2, abs_sub_comm x r]
    have hs : |x + r - 2 * c| ≤ 2 * R := by
      have : x + r - 2 * c = (x - c) + (r - c) := by ring
      rw [this]; refine (abs_add_le _ _).trans ?_; linarith
    rw [div_le_iff₀ hS2]
    have h0 := abs_nonneg (r - x)
    have : 2 * R / S ^ 2 * |r - x| * S ^ 2 = 2 * R * |r - x| := by field_simp
    rw [this]
    nlinarith
  have hφ := abs_phiM_le M r
  have hφ' := abs_phiM_sub_le M r x
  have hgx : Real.exp (-((x - c) / S) ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ((x - c) / S)])
  have hgx0 := Real.exp_pos (-((x - c) / S) ^ 2)
  have e : Real.exp (-((r - c) / S) ^ 2) * phiM M r - Real.exp (-((x - c) / S) ^ 2) * phiM M x
      = (Real.exp (-((r - c) / S) ^ 2) - Real.exp (-((x - c) / S) ^ 2)) * phiM M r
        + Real.exp (-((x - c) / S) ^ 2) * (phiM M r - phiM M x) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos hgx0]
  have hrx := abs_nonneg (r - x)
  have hR0 : 0 ≤ R := (abs_nonneg _).trans hr
  have t1 : |Real.exp (-((r - c) / S) ^ 2) - Real.exp (-((x - c) / S) ^ 2)| * |phiM M r|
      ≤ 2 * R / S ^ 2 * |r - x| * (5 * ((M : ℝ) + 1)) :=
    mul_le_mul hg hφ (abs_nonneg _) (by positivity)
  have t2 : Real.exp (-((x - c) / S) ^ 2) * |phiM M r - phiM M x| ≤ 1 * (10 * |r - x|) :=
    mul_le_mul hgx hφ' (abs_nonneg _) zero_le_one
  nlinarith

/-- **The radius of the quadrature.** -/
theorem abs_interval_sub_sum_le {S : ℝ} (hS : 0 < S) (c : ℝ) (M : ℕ) {R : ℝ} (hR : 0 < R)
    {n : ℕ} (hn : 0 < n) :
    |(∫ r in (c - R)..(c + R), fM S c M r)
        - ∑ k ∈ Finset.range n, (2 * R / n) * fM S c M (c - R + k * (2 * R / n))|
      ≤ lipF S M R * (2 * R) * (2 * R / n) := by
  set h : ℝ := 2 * R / n with hh
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hh0 : 0 < h := by positivity
  have hnh : (n : ℝ) * h = 2 * R := by rw [hh]; field_simp
  set x : ℕ → ℝ := fun k => c - R + k * h with hx
  have hx0 : x 0 = c - R := by simp [hx]
  have hxn : x n = c + R := by simp only [hx]; rw [hnh]; ring
  have hcont := continuous_fM S c M
  have hadj := intervalIntegral.sum_integral_adjacent_intervals (f := fM S c M) (a := x) (n := n)
    (μ := volume) (fun k _ => hcont.intervalIntegrable _ _)
  rw [hx0, hxn] at hadj
  rw [← hadj, ← Finset.sum_sub_distrib]
  have hpiece : ∀ k ∈ Finset.range n,
      |(∫ r in x k..x (k + 1), fM S c M r) - h * fM S c M (c - R + k * h)|
        ≤ lipF S M R * h * h := by
    intro k hk
    have hk' : (k : ℝ) + 1 ≤ n := by
      have := Finset.mem_range.mp hk; exact_mod_cast this
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hxk : x (k + 1) = x k + h := by simp only [hx]; push_cast; ring
    have hconst : (∫ _ in x k..x (k + 1), fM S c M (x k)) = h * fM S c M (x k) := by
      rw [intervalIntegral.integral_const, hxk, smul_eq_mul]; ring
    have hxk_def : x k = c - R + k * h := rfl
    rw [← hxk_def, ← hconst, ← intervalIntegral.integral_sub (hcont.intervalIntegrable _ _)
      intervalIntegrable_const, ← Real.norm_eq_abs]
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := x k) (b := x (k + 1)) (C := lipF S M R * h)
      (f := fun r => fM S c M r - fM S c M (x k)) (fun y hy => by
        rw [Set.uIoc_of_le (by rw [hxk]; linarith)] at hy
        obtain ⟨hy1, hy2⟩ := hy
        rw [hxk] at hy2
        have hlo : c - R ≤ x k := by simp only [hx]; nlinarith
        have hhi : x k + h ≤ c + R := by
          simp only [hx]
          have : ((k : ℝ) + 1) * h ≤ n * h := mul_le_mul_of_nonneg_right hk' hh0.le
          nlinarith
        have hyr : |y - c| ≤ R := by rw [abs_le]; constructor <;> linarith
        have hxr : |x k - c| ≤ R := by rw [abs_le]; constructor <;> linarith
        rw [Real.norm_eq_abs]
        refine (abs_fM_sub_le hS c M hyr hxr).trans ?_
        have hL : 0 ≤ lipF S M R := by unfold lipF; positivity
        apply mul_le_mul_of_nonneg_left _ hL
        rw [abs_le]; constructor <;> linarith)
    rw [hxk, add_sub_cancel_left, abs_of_pos hh0] at hb
    rw [hxk]
    exact hb
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum hpiece).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    show (n : ℝ) * (lipF S M R * h * h) = lipF S M R * ((n : ℝ) * h) * h by ring, hnh]

/-! ## The archimedean ball -/

/-- The approximate value of the archimedean place: an elementary finite sum. -/
def archApprox (S c : ℝ) (M : ℕ) (R : ℝ) (n : ℕ) : ℝ :=
  1 / (2 * Real.pi) * ∑ k ∈ Finset.range n, (2 * R / n) * fM S c M (c - R + k * (2 * R / n))

/-- The archimedean radius, uniform for `|c| ≤ C`. -/
def archRadius (S C : ℝ) (M : ℕ) (R : ℝ) (n : ℕ) : ℝ :=
  1 / (2 * Real.pi) * (((2 + C) * Real.sqrt (Real.pi / (1 / S ^ 2))
      + S * Real.sqrt (Real.pi / (1 / (2 * S ^ 2)))) / ((M : ℝ) + 1)
    + 5 * ((M : ℝ) + 1) * Real.exp (-(R ^ 2 / (2 * S ^ 2))) * Real.sqrt (Real.pi / (1 / (2 * S ^ 2)))
    + lipF S M R * (2 * R) * (2 * R / n))

/-- **The archimedean place as a ball.** -/
theorem arch_ball {S C c R : ℝ} (hS : 0 < S) (hc : |c| ≤ C) (M : ℕ) (hR : 0 < R) {n : ℕ}
    (hn : 0 < n) : |archTerm S c - archApprox S c M R n| ≤ archRadius S C M R n := by
  have hA := abs_integral_sub_fM_le hS c M
  have hB := abs_integral_sub_interval_le hS c M hR.le
  have hC := abs_interval_sub_sum_le hS c M hR hn
  have hpi : 0 < 1 / (2 * Real.pi) := by positivity
  have hM : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  have hA' : ((2 + |c|) * Real.sqrt (Real.pi / (1 / S ^ 2))
        + S * Real.sqrt (Real.pi / (1 / (2 * S ^ 2)))) / ((M : ℝ) + 1)
      ≤ ((2 + C) * Real.sqrt (Real.pi / (1 / S ^ 2))
        + S * Real.sqrt (Real.pi / (1 / (2 * S ^ 2)))) / ((M : ℝ) + 1) := by
    apply div_le_div_of_nonneg_right _ hM.le
    have := Real.sqrt_nonneg (Real.pi / (1 / S ^ 2))
    nlinarith
  unfold archTerm archApprox archRadius
  rw [← mul_sub, abs_mul, abs_of_pos hpi]
  apply mul_le_mul_of_nonneg_left _ hpi.le
  have tri := abs_sub_le
    (∫ r : ℝ, Real.exp (-((r - c) / S) ^ 2) * (digammaC (1 / 4 + I * ((r : ℂ) / 2))).re)
    (∫ r : ℝ, fM S c M r)
    (∑ k ∈ Finset.range n, (2 * R / n) * fM S c M (c - R + k * (2 * R / n)))
  have tri2 := abs_sub_le (∫ r : ℝ, fM S c M r) (∫ r in (c - R)..(c + R), fM S c M r)
    (∑ k ∈ Finset.range n, (2 * R / n) * fM S c M (c - R + k * (2 * R / n)))
  linarith

lemma archRadius_nonneg {S C : ℝ} (hS : 0 < S) (hC : 0 ≤ C) (M : ℕ) {R : ℝ} (hR : 0 ≤ R)
    (n : ℕ) : 0 ≤ archRadius S C M R n := by
  unfold archRadius lipF
  positivity

/-! ## The radius tends to 0 -/

lemma exp_neg_half_sq_le {t : ℝ} (ht : 0 < t) : Real.exp (-(t ^ 2 / 2)) ≤ 2 / t ^ 2 := by
  rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  have := Real.add_one_le_exp (t ^ 2 / 2)
  nlinarith

/-- The radius constant along the schedule `M = m`, `R = S(m+1)`, `n = (m+1)⁵`. -/
def archK (S C : ℝ) : ℝ :=
  1 / (2 * Real.pi) * ((2 + C) * Real.sqrt (Real.pi / (1 / S ^ 2))
    + S * Real.sqrt (Real.pi / (1 / (2 * S ^ 2))) + 10 * Real.sqrt (Real.pi / (1 / (2 * S ^ 2)))
    + 40 * S + 40 * S ^ 2)

/-- **The radius along the schedule: `≤ K/(m+1)`.** -/
theorem archRadius_sched_le {S C : ℝ} (hS : 0 < S) (m : ℕ) :
    archRadius S C m (S * ((m : ℝ) + 1)) ((m + 1) ^ 5) ≤ archK S C / ((m : ℝ) + 1) := by
  unfold archRadius archK
  set t : ℝ := (m : ℝ) + 1 with ht
  have ht1 : 1 ≤ t := by have := (Nat.cast_nonneg m : (0 : ℝ) ≤ m); linarith
  have ht0 : 0 < t := by linarith
  set A2 := Real.sqrt (Real.pi / (1 / (2 * S ^ 2)))
  have hA2 : 0 ≤ A2 := Real.sqrt_nonneg _
  have hpi : 0 < 1 / (2 * Real.pi) := by positivity
  -- the tails
  have hT2 : 5 * t * Real.exp (-((S * t) ^ 2 / (2 * S ^ 2))) * A2 ≤ 10 * A2 / t := by
    have e : (S * t) ^ 2 / (2 * S ^ 2) = t ^ 2 / 2 := by field_simp
    rw [e]
    have h := exp_neg_half_sq_le ht0
    have : 5 * t * Real.exp (-(t ^ 2 / 2)) ≤ 5 * t * (2 / t ^ 2) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    have e2 : 5 * t * (2 / t ^ 2) = 10 / t := by field_simp; ring
    rw [e2] at this
    have := mul_le_mul_of_nonneg_right this hA2
    calc _ ≤ 10 / t * A2 := this
      _ = 10 * A2 / t := by ring
  -- the quadrature
  have hT3 : lipF S m (S * t) * (2 * (S * t)) * (2 * (S * t) / (((m + 1) ^ 5 : ℕ) : ℝ))
      ≤ (40 * S + 40 * S ^ 2) / t := by
    have hc : (((m + 1) ^ 5 : ℕ) : ℝ) = t ^ 5 := by rw [ht]; push_cast; ring
    rw [hc]
    unfold lipF
    rw [← ht]
    have e : (2 * (S * t) / S ^ 2 * (5 * t) + 10) * (2 * (S * t)) * (2 * (S * t) / t ^ 5)
        = 40 * S / t + 40 * S ^ 2 / t ^ 3 := by field_simp; ring
    rw [e]
    have h3 : 40 * S ^ 2 / t ^ 3 ≤ 40 * S ^ 2 / t := by
      apply div_le_div_of_nonneg_left (by positivity) ht0
      exact le_self_pow₀ ht1 (by norm_num)
    have e2 : (40 * S + 40 * S ^ 2) / t = 40 * S / t + 40 * S ^ 2 / t := by ring
    linarith
  calc _ ≤ 1 / (2 * Real.pi) * (((2 + C) * Real.sqrt (Real.pi / (1 / S ^ 2)) + S * A2) / t
        + 10 * A2 / t + (40 * S + 40 * S ^ 2) / t) := by
        apply mul_le_mul_of_nonneg_left _ hpi.le
        linarith
    _ = _ := by ring

/-- **The archimedean radius tends to 0**, uniformly for `|c| ≤ C`. -/
theorem archRadius_tendsto {S C : ℝ} (hS : 0 < S) (hC : 0 ≤ C) :
    Tendsto (fun m : ℕ => archRadius S C m (S * ((m : ℝ) + 1)) ((m + 1) ^ 5)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun m : ℕ => archK S C / ((m : ℝ) + 1)) atTop (𝓝 0) := by
    have h := (tendsto_const_div_atTop_nhds_zero_nat (archK S C)).comp (tendsto_add_atTop_nat 1)
    refine h.congr fun m => ?_
    simp [Function.comp]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun m => archRadius_nonneg hS hC m (by positivity) _) (fun m => archRadius_sched_le hS m)

/-! ## The smoothed density of a translate, fully computed -/

/-- The computed smoothed density: poles, Riemann sum, `log π`, primes `n < N`. -/
def truncCalc (S c : ℝ) (N M : ℕ) (R : ℝ) (n : ℕ) : ℝ :=
  poleTerm S c + archApprox S c M R n - S / (2 * Real.sqrt Real.pi) * Real.log Real.pi
    - S / Real.sqrt Real.pi * ∑ p ∈ Finset.range N, primeTerm S c p

/-- The total radius of a translate. -/
def totalRadius (S C : ℝ) (N M : ℕ) (R : ℝ) (n : ℕ) : ℝ :=
  S / Real.sqrt Real.pi * PrimeTruncation.tailB S N + archRadius S C M R n

/-- **The smoothed density of a translate as a ball, fully computed.** -/
theorem truncCalc_error {ι : Type*} (Z : Spectrum ι) {S C c R : ℝ} (hS : 0 < S) (hc : |c| ≤ C)
    (N M : ℕ) (hR : 0 < R) {n : ℕ} (hn : 0 < n) :
    |k Z.γ S c - truncCalc S c N M R n| ≤ totalRadius S C N M R n := by
  have h1 := PrimeTruncation.trunc_error Z hS c N
  have h2 := arch_ball hS hc M hR hn
  have e : k Z.γ S c - truncCalc S c N M R n
      = (k Z.γ S c - PrimeTruncation.truncK S c N) + (archTerm S c - archApprox S c M R n) := by
    unfold truncCalc PrimeTruncation.truncK; ring
  rw [e]
  unfold totalRadius
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-- **The total radius tends to 0** (schedule `N = M = m`, `R = S(m+1)`, `n = (m+1)⁵`). -/
theorem totalRadius_tendsto {S C : ℝ} (hS : 0 < S) (hC : 0 ≤ C) :
    Tendsto (fun m : ℕ => totalRadius S C m m (S * ((m : ℝ) + 1)) ((m + 1) ^ 5)) atTop (𝓝 0) := by
  have h1 := (PrimeTruncation.tailB_tendsto hS).const_mul (S / Real.sqrt Real.pi)
  rw [mul_zero] at h1
  have h := h1.add (archRadius_tendsto hS hC)
  rw [add_zero] at h
  exact h


end Topimatic.PointOne

