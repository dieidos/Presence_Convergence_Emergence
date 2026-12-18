/- Principal attachment: T16; location: Proof.
Used by the 33 anchors: AF. -/
import Proof.«1_Framework».T01_01_Foundation
import Proof.«5_The_P_cycle».«54_Almost_all_centres».A04_01_AnalyticBounds

/-!
# The notch ½ of the Hand

No `sorry`, no `axiom`. One named hypothesis: `ExplicitFormula`. `BinetBound` is
proved (`ClauseC.binetBound`); the prime number theorem is not used.

## Plan

Target: `IsIndex Z.γ (fun _ => S₁) (Hhalf S₁)` for every `S₁ > 0`, hence
`PincerAt Z.γ (fun _ => S₁) (Hhalf S₁) (1/2)` (`pincer_half_iff_index`).

Theorem W needs the window `c − κS ≥ 2`: it says nothing once the width
`S` is comparable to the centre. The index quantifies over *every* `S ≥ S₀`, so W alone does
not give it. The way out is a lower bound of the archimedean term valid at every width:

1. `binetG_ge_log`: `Re ψ(¼ + iy) ≥ log(1 + |y|) − C_ψ` for every real `y`, with
   `C_ψ = a_ψ + log 2 + ½` (Binet for `|y| ≥ 1`, the definition of `a_ψ` for `|y| ≤ 1`).
2. `fold_ge`: `log(1 + |r/2|) + log(1 + |c − r/2|) ≥ log(1 + |c|)` (folding `r ↦ 2c − r`).
3. `arch_ge_log`: `archTerm S c ≥ (S/2√π)·(½ log(1 + |c|) − C_ψ)` for every `S > 0`, `c`
   (the Gaussian is symmetric about `c`, so the fold costs a factor ½).
4. `primeB_anti`: `B(S) ≤ B(S₁)` for `S ≥ S₁ > 0`.
5. `k_ge_cran`: `k_S(c) ≥ (S/2√π)(½ log(1 + |c|) − C_ψ − log π − 2B(S)) − 2e^{(1/4 − c²)/S²}`.
6. `half_notch_index`: with `A(S₁) = C_ψ + log π + 2B(S₁) + 4√π/S₁` and `H = e^{2A(S₁)}`,
   `k_S(c) ≥ 0` for `|c| ≥ H` and `S ≥ S₁`.

The height `H` is explicit in the two named reals `a_ψ` and `B(S₁)`, which are not evaluated
in Lean. It is astronomically large: `log H = 2A(S₁) ≈ 13.1 + 4B(S₁) + 8√π/S₁` (the constants evaluated
outside Lean; about 38.6 for `S₁ = 1`). It grows like
`exp(e^{1/(4S₁²)})` as `S₁ → 0`, so it does not close the notches `δ < ½` at a common height
(`hand_corollary` asks for one `S₀` and one `H` for every notch): nothing here bears on RH.
-/

open Topimatic MeasureTheory

namespace Topimatic.HalfNotchBound

variable {ι : Type*}

/-- `C_ψ = a_ψ + log 2 + ½`. -/
noncomputable def Cpsi : ℝ := aPsi + Real.log 2 + 1 / 2

lemma Cpsi_pos : 0 < Cpsi := by
  unfold Cpsi
  have := binet_aPsi_nonneg
  have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  linarith

/-- **Step 1.** `Re ψ(¼ + iy) ≥ log(1 + |y|) − C_ψ` for every real `y`. -/
lemma binetG_ge_log (hB : BinetBound) (y : ℝ) : Real.log (1 + |y|) - Cpsi ≤ binetG y := by
  have ha := binet_aPsi_nonneg
  unfold Cpsi
  rcases le_total |y| 1 with h | h
  · have h1 := (abs_le.mp (binet_aPsi_le h)).1
    have h2 : Real.log (1 + |y|) ≤ Real.log 2 :=
      Real.log_le_log (by positivity) (by linarith)
    unfold binetG; linarith
  · rw [← binetG_abs]
    have hl := hB.lower |y| h
    have h2 : Real.log (1 + |y|) ≤ Real.log 2 + Real.log |y| := by
      rw [← Real.log_mul (by norm_num) (by positivity)]
      exact Real.log_le_log (by positivity) (by linarith)
    have h3 : 1 / (2 * |y|) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    unfold binetG; linarith

/-- **Step 2.** The fold `r ↦ 2c − r`. -/
lemma fold_ge (c r : ℝ) :
    Real.log (1 + |c|) ≤ Real.log (1 + |r / 2|) + Real.log (1 + |(2 * c - r) / 2|) := by
  rw [← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  have h : |c| ≤ |r / 2| + |(2 * c - r) / 2| := by
    have := abs_add_le (r / 2) ((2 * c - r) / 2)
    rwa [show r / 2 + (2 * c - r) / 2 = c by ring] at this
  nlinarith [abs_nonneg (r / 2), abs_nonneg ((2 * c - r) / 2)]

lemma gauss_integrable' {S : ℝ} (hS : 0 < S) (c : ℝ) :
    Integrable (fun r : ℝ => Real.exp (-((r - c) / S) ^ 2)) := by
  have hb : 0 < (S ^ 2)⁻¹ := by positivity
  simp_rw [binet_gauss_eq]
  exact (integrable_exp_neg_mul_sq hb).comp_sub_right c

lemma gauss_moment {S : ℝ} (hS : 0 < S) (c : ℝ) :
    Integrable (fun r : ℝ => |r - c| * Real.exp (-((r - c) / S) ^ 2)) := by
  have hb : 0 < (S ^ 2)⁻¹ := by positivity
  have := ((integrable_mul_exp_neg_mul_sq hb).comp_sub_right c).norm
  refine this.congr (Filter.Eventually.of_forall fun r => ?_)
  simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), binet_gauss_eq]

lemma integrable_hf {S : ℝ} (hS : 0 < S) (c : ℝ) :
    Integrable (fun r : ℝ => Real.exp (-((r - c) / S) ^ 2) * Real.log (1 + |r / 2|)) := by
  refine Integrable.mono'
    (((gauss_integrable' hS c).const_mul (|c| / 2)).add ((gauss_moment hS c).const_mul (1 / 2)))
    (((by fun_prop : Continuous fun r : ℝ => Real.exp (-((r - c) / S) ^ 2)).mul
      ((by fun_prop : Continuous fun r : ℝ => 1 + |r / 2|).log
        (fun r => by positivity))).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun r => ?_)
  have hp := Real.exp_pos (-((r - c) / S) ^ 2)
  have hl0 : 0 ≤ Real.log (1 + |r / 2|) := Real.log_nonneg (by linarith [abs_nonneg (r / 2)])
  have hl1 : Real.log (1 + |r / 2|) ≤ |r / 2| := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + |r / 2| by positivity); linarith
  have h3 : |r / 2| ≤ |c| / 2 + |r - c| / 2 := by
    rw [abs_div, abs_two]
    have := abs_add_le c (r - c)
    rw [show c + (r - c) = r by ring] at this
    linarith
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hp, abs_of_nonneg hl0]
  simp only [Pi.add_apply]
  nlinarith

lemma integrable_hG (hB : BinetBound) {S : ℝ} (hS : 0 < S) (c : ℝ) :
    Integrable (fun r : ℝ => Real.exp (-((r - c) / S) ^ 2) * binetG (r / 2)) := by
  have hgc : Continuous fun r : ℝ => binetG (r / 2) := by
    unfold binetG
    exact binet_cont.comp (continuous_id.div_const 2)
  refine Integrable.mono'
    (((gauss_integrable' hS c).const_mul (aPsi + 1 + |c| / 2)).add
      ((gauss_moment hS c).const_mul (1 / 2)))
    (((by fun_prop : Continuous fun r : ℝ => Real.exp (-((r - c) / S) ^ 2)).mul hgc)
      |>.aestronglyMeasurable) (Filter.Eventually.of_forall fun r => ?_)
  have hp := Real.exp_pos (-((r - c) / S) ^ 2)
  have hg : |binetG (r / 2)| ≤ aPsi + 1 + |c| / 2 + |r - c| / 2 := by
    have h1 := binetG_ge hB (r / 2)
    have h2 := binetG_le hB (r / 2)
    have h3 : |r / 2| ≤ |c| / 2 + |r - c| / 2 := by
      rw [abs_div, abs_two]
      have := abs_add_le c (r - c)
      rw [show c + (r - c) = r by ring] at this
      linarith
    have ha := binet_aPsi_nonneg
    rw [abs_le]; constructor <;> linarith [abs_nonneg c, abs_nonneg (r - c)]
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hp]
  calc Real.exp (-((r - c) / S) ^ 2) * |binetG (r / 2)|
      ≤ Real.exp (-((r - c) / S) ^ 2) * (aPsi + 1 + |c| / 2 + |r - c| / 2) :=
        mul_le_mul_of_nonneg_left hg hp.le
    _ = _ := by simp only [Pi.add_apply]; ring

/-- The Gaussian average of `log(1 + |r/2|)` is at least `½ log(1 + |c|)`. -/
lemma int_hf_ge {S : ℝ} (hS : 0 < S) (c : ℝ) :
    Real.log (1 + |c|) * (S * Real.sqrt Real.pi) / 2
      ≤ ∫ r : ℝ, Real.exp (-((r - c) / S) ^ 2) * Real.log (1 + |r / 2|) := by
  set g : ℝ → ℝ := fun r => Real.exp (-((r - c) / S) ^ 2) * Real.log (1 + |r / 2|) with hg
  have hgi : Integrable g := integrable_hf hS c
  have hrefl : (fun r => g (2 * c - r))
      = fun r => Real.exp (-((r - c) / S) ^ 2) * Real.log (1 + |(2 * c - r) / 2|) := by
    funext r
    simp only [hg]
    congr 3
    ring
  have hgi' : Integrable (fun r => Real.exp (-((r - c) / S) ^ 2)
      * Real.log (1 + |(2 * c - r) / 2|)) := by
    rw [← hrefl]; exact hgi.comp_sub_left (2 * c)
  have heq : ∫ r, g (2 * c - r) = ∫ r, g r := integral_sub_left_eq_self g volume (2 * c)
  rw [hrefl] at heq
  have hmono : ∫ r : ℝ, Real.log (1 + |c|) * Real.exp (-((r - c) / S) ^ 2)
      ≤ ∫ r : ℝ, (g r + Real.exp (-((r - c) / S) ^ 2) * Real.log (1 + |(2 * c - r) / 2|)) := by
    refine integral_mono ((gauss_integrable' hS c).const_mul _) (hgi.add hgi') fun r => ?_
    have hf := fold_ge c r
    have hp := Real.exp_pos (-((r - c) / S) ^ 2)
    simp only [hg]
    nlinarith
  rw [integral_add hgi hgi', heq, integral_const_mul, binet_int_h hS c] at hmono
  show _ ≤ ∫ r, g r
  linarith

/-- **Step 3.** The archimedean term at every width:
`archTerm S c ≥ (S/2√π)·(½ log(1 + |c|) − C_ψ)`. -/
theorem arch_ge_log (hB : BinetBound) {S : ℝ} (hS : 0 < S) (c : ℝ) :
    S / (2 * Real.sqrt Real.pi) * (Real.log (1 + |c|) / 2 - Cpsi) ≤ archTerm S c := by
  have hhint := gauss_integrable' hS c
  have hlow : ∫ r : ℝ, (Real.exp (-((r - c) / S) ^ 2) * Real.log (1 + |r / 2|)
        - Cpsi * Real.exp (-((r - c) / S) ^ 2))
      ≤ ∫ r : ℝ, Real.exp (-((r - c) / S) ^ 2) * binetG (r / 2) := by
    refine integral_mono ((integrable_hf hS c).sub (hhint.const_mul _)) (integrable_hG hB hS c)
      fun r => ?_
    have h := binetG_ge_log hB (r / 2)
    have hp := Real.exp_pos (-((r - c) / S) ^ 2)
    simp only
    nlinarith
  rw [integral_sub (integrable_hf hS c) (hhint.const_mul _), integral_const_mul,
    binet_int_h hS c] at hlow
  have hfold := int_hf_ge hS c
  unfold archTerm
  simp_rw [binet_integrand]
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hpi2 : Real.pi = Real.sqrt Real.pi ^ 2 := (Real.sq_sqrt Real.pi_pos.le).symm
  have e : S / (2 * Real.sqrt Real.pi) * (Real.log (1 + |c|) / 2 - Cpsi)
      = 1 / (2 * Real.pi) * (Real.log (1 + |c|) * (S * Real.sqrt Real.pi) / 2
        - Cpsi * (S * Real.sqrt Real.pi)) := by
    rw [show (2 * Real.pi) = 2 * Real.sqrt Real.pi ^ 2 by rw [← hpi2]]
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

lemma primeTerm_zero_nonneg (S : ℝ) (n : ℕ) : 0 ≤ primeTerm S 0 n := by
  unfold primeTerm
  rw [zero_mul, Real.cos_zero, mul_one]
  exact mul_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _))
    (Real.exp_pos _).le

lemma primeB_nonneg (S : ℝ) : 0 ≤ primeB S :=
  tsum_nonneg (primeTerm_zero_nonneg S)

/-- **Step 4.** `B` decreases: `B(S) ≤ B(S₁)` for `S ≥ S₁ > 0` (summability from the explicit
formula at `c = 0`). -/
lemma primeB_anti (Z : Spectrum ι) (hEF : ExplicitFormula Z) {S₁ S : ℝ} (hS₁ : 0 < S₁)
    (h : S₁ ≤ S) : primeB S ≤ primeB S₁ := by
  obtain ⟨P, hP, -⟩ := hEF.formula S (by linarith) 0
  obtain ⟨P₁, hP₁, -⟩ := hEF.formula S₁ hS₁ 0
  unfold primeB
  rw [hP.tsum_eq, hP₁.tsum_eq]
  refine hasSum_le (fun n => ?_) hP hP₁
  unfold primeTerm
  rw [zero_mul, Real.cos_zero, mul_one, mul_one]
  apply mul_le_mul_of_nonneg_left _
    (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _))
  rw [Real.exp_le_exp]
  have h2 : S₁ ^ 2 ≤ S ^ 2 := by nlinarith
  have := sq_nonneg (Real.log n)
  nlinarith

/-- **Step 5.** Theorem W without window, under the explicit formula:
`k_S(c) ≥ (S/2√π)(½ log(1 + |c|) − C_ψ − log π − 2B(S)) − 2e^{(1/4 − c²)/S²}`. -/
theorem k_ge_cran (Z : Spectrum ι) (hEF : ExplicitFormula Z) {S : ℝ} (hS : 0 < S) (c : ℝ) :
    S / (2 * Real.sqrt Real.pi) * (Real.log (1 + |c|) / 2 - Cpsi - Real.log Real.pi
      - 2 * primeB S) - 2 * Real.exp ((1 / 4 - c ^ 2) / S ^ 2) ≤ k Z.γ S c := by
  have h1 := k_ge_explicit Z hEF S hS c
  have h2 := arch_ge_log ClauseC.binetBound hS c
  have h3 := binet_pole_ge S c
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hS2 : S / Real.sqrt Real.pi = 2 * (S / (2 * Real.sqrt Real.pi)) := by
    field_simp
  rw [hS2] at h1
  set q := S / (2 * Real.sqrt Real.pi)
  have e : q * (Real.log (1 + |c|) / 2 - Cpsi - Real.log Real.pi - 2 * primeB S)
      = q * (Real.log (1 + |c|) / 2 - Cpsi) - q * Real.log Real.pi - 2 * q * primeB S := by
    ring
  rw [e]
  linarith

/-- `A(S₁) = C_ψ + log π + 2B(S₁) + 4√π/S₁`. -/
noncomputable def Ahalf (S₁ : ℝ) : ℝ :=
  Cpsi + Real.log Real.pi + 2 * primeB S₁ + 4 * Real.sqrt Real.pi / S₁

/-- The height of the notch ½ for the constant index `S₁`: `H(S₁) = e^{2A(S₁)}`. -/
noncomputable def Hhalf (S₁ : ℝ) : ℝ := Real.exp (2 * Ahalf S₁)

/-- **The notch ½, as an index** (under the explicit formula only). For every `S₁ > 0`,
`k_S(c) ≥ 0` for `|c| ≥ H(S₁) = e^{2A(S₁)}` and every `S ≥ S₁`. -/
theorem half_notch_index (Z : Spectrum ι) (hEF : ExplicitFormula Z) {S₁ : ℝ} (hS₁ : 0 < S₁) :
    IsIndex Z.γ (fun _ => S₁) (Hhalf S₁) := by
  intro c hc S hS
  change S₁ ≤ S at hS
  have hSpos : 0 < S := lt_of_lt_of_le hS₁ hS
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hA : 0 < Ahalf S₁ := by
    unfold Ahalf
    have := Cpsi_pos
    have := Real.log_pos (by linarith [Real.pi_gt_three] : (1 : ℝ) < Real.pi)
    have := primeB_nonneg S₁
    have : 0 < 4 * Real.sqrt Real.pi / S₁ := by positivity
    linarith
  -- the height
  have hc1 : 1 ≤ |c| := by
    have := Real.add_one_le_exp (2 * Ahalf S₁)
    unfold Hhalf at hc
    linarith
  have hlog : 2 * Ahalf S₁ ≤ Real.log (1 + |c|) := by
    have h := Real.log_le_log (Real.exp_pos _) hc
    rw [Real.log_exp] at h
    exact h.trans (Real.log_le_log (by linarith) (by linarith))
  -- the poles
  have hpole : Real.exp ((1 / 4 - c ^ 2) / S ^ 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 1 ≤ c ^ 2 := by rw [← sq_abs]; nlinarith
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  -- the primes
  have hB := primeB_anti Z hEF hS₁ hS
  -- the bracket
  have hX : 4 * Real.sqrt Real.pi / S₁
      ≤ Real.log (1 + |c|) / 2 - Cpsi - Real.log Real.pi - 2 * primeB S := by
    unfold Ahalf at hlog; linarith
  have hq : 0 ≤ S / (2 * Real.sqrt Real.pi) := by positivity
  have hqX := mul_le_mul_of_nonneg_left hX hq
  have h2 : S / (2 * Real.sqrt Real.pi) * (4 * Real.sqrt Real.pi / S₁) = 2 * (S / S₁) := by
    field_simp
    ring
  have h3 : 1 ≤ S / S₁ := by rw [le_div_iff₀ hS₁]; linarith
  have hk := k_ge_cran Z hEF hSpos c
  linarith



end Topimatic.HalfNotchBound

