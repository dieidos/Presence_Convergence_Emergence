/- Principal attachment: T7; location: Proof.
Used by the 33 anchors: none (outside the closure of the 33 anchors).
Role: support of T7, attached to its link of the schema path; not a proved step of the path. -/
import Proof.«5_The_P_cycle».«53_Returning_readings».T07_09_TranslateCombination
import Proof.«5_The_P_cycle».«53_Returning_readings».T07_11_TightCharge
import Proof.«2_Emergence».T16_27_ArchUpper

/-! The archimedean place of a tight block, with arbitrary signs: the margin grows with the height.

Serves T7 (the smoothed density through the primes is positive) and T10 (each new term has a positive
pivot), for `n` tight terms. No equivalence is produced here; the file bounds one part of the
form from below on a domain.

* `binetG_near`: near `c₀`, `Re ψ(¼ + ir/2) ≥ log((c₀ − D)/2) − 1/(c₀ − D)` (Binet bound, the
  argument of `binet_low_le`);
* `arch_weight_high`: for a nonnegative weight, a finite combination of Gaussians, dominated far
  from `c₀` by `M₀·exp(−(r − c₀)²/(2S²))`, the archimedean part is at least
  `(1/2π)·(L·S√π·Σκ − (L + aPsi + 1)·M₀·S√(2π))`;
* `GG_point_sq_le`: by the moment lemma, the square of the combination of a tight block is, at
  every point `r`, at most `exp(−ρ²)·d!·exp(λ² + 2√2|ρ|λ)·N`, with `ρ = (r − c₀)/S`;
* `arch_tight`: the archimedean part of a block of radius `r` around `c₀` is at least
  `(1/2π)·(L·S√π − (L + aPsi + 1)·d!·exp(λ² − q)·S√(2π))·N`.

Not covered: the poles (same bound at a complex point) and the assembly with the charge. -/

noncomputable section

open Matrix Topimatic MeasureTheory

namespace Topimatic.ArchTight

open ConePinch ApproxPinchZeta TranslateCombination ClauseC XorTight TightMoments TightCharge

/-! ### The Binet bound near `c₀` -/

lemma binetG_near {c₀ D r : ℝ} (hc : 2 ≤ c₀ - D) (hr : |r - c₀| ≤ D) :
    Real.log ((c₀ - D) / 2) - 1 / (c₀ - D) ≤ binetG (r / 2) := by
  have hB := ClauseC.binetBound
  have hlt : c₀ - D ≤ r := by have := (abs_le.mp hr).1; linarith
  have hy : 1 ≤ r / 2 := by linarith
  have hl := hB.lower (r / 2) hy
  rw [show 2 * (r / 2) = r by ring] at hl
  have h1 : Real.log ((c₀ - D) / 2) ≤ Real.log (r / 2) :=
    Real.log_le_log (by linarith) (by linarith)
  have h2 : 1 / r ≤ 1 / (c₀ - D) := one_div_le_one_div_of_le (by linarith) hlt
  unfold binetG
  linarith

/-! ### A weight dominated far from the block -/

/-- **The archimedean part of a weight concentrated near `c₀`.** -/
theorem arch_weight_high {ι' : Type*} [Fintype ι'] {S c₀ D M₀ : ℝ} (hS : 0 < S)
    (hc : 2 ≤ c₀ - D) (hM₀ : 0 ≤ M₀) (κ μ : ι' → ℝ)
    (h0 : ∀ r : ℝ, 0 ≤ ∑ e, κ e * Real.exp (-((r - μ e) / S) ^ 2))
    (hMaj : ∀ r : ℝ, D < |r - c₀| → ∑ e, κ e * Real.exp (-((r - μ e) / S) ^ 2)
      ≤ M₀ * Real.exp (-(1 / (2 * S ^ 2)) * (r - c₀) ^ 2)) :
    1 / (2 * Real.pi)
        * ((Real.log ((c₀ - D) / 2) - 1 / (c₀ - D)) * (S * Real.sqrt Real.pi * ∑ e, κ e)
          - (Real.log ((c₀ - D) / 2) - 1 / (c₀ - D) + aPsi + 1)
            * (M₀ * Real.sqrt (Real.pi / (1 / (2 * S ^ 2)))))
      ≤ ∑ e, κ e * archTerm S (μ e) := by
  have hB := ClauseC.binetBound
  set L : ℝ := Real.log ((c₀ - D) / 2) - 1 / (c₀ - D) with hL
  have hb2 : (0 : ℝ) < 1 / (2 * S ^ 2) := by positivity
  have hLb : 0 ≤ L + aPsi + 1 := by
    have ha := binet_aPsi_nonneg
    have h1 : 0 ≤ Real.log ((c₀ - D) / 2) := Real.log_nonneg (by linarith)
    have h2 : 1 / (c₀ - D) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hc
    rw [hL]; linarith
  have hWi : Integrable (fun r : ℝ => ∑ e, κ e * Real.exp (-((r - μ e) / S) ^ 2)) :=
    integrable_finset_sum _ fun e _ => (HalfNotchBound.gauss_integrable' hS (μ e)).const_mul _
  have hWint : ∫ r : ℝ, ∑ e, κ e * Real.exp (-((r - μ e) / S) ^ 2)
      = S * Real.sqrt Real.pi * ∑ e, κ e := by
    rw [integral_finset_sum _ fun e _ => (HalfNotchBound.gauss_integrable' hS (μ e)).const_mul _]
    simp_rw [integral_const_mul, binet_int_h hS]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by ring
  have hMi : Integrable (fun r : ℝ => Real.exp (-(1 / (2 * S ^ 2)) * (r - c₀) ^ 2)) :=
    ArchUpper.gauss_integrable hb2 c₀
  have eG : (fun r : ℝ => (∑ e, κ e * Real.exp (-((r - μ e) / S) ^ 2)) * binetG (r / 2))
      = fun r : ℝ => ∑ e, κ e * (Real.exp (-((r - μ e) / S) ^ 2) * binetG (r / 2)) := by
    funext r
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun e _ => by ring
  have hAG : Integrable (fun r : ℝ => (∑ e, κ e * Real.exp (-((r - μ e) / S) ^ 2))
      * binetG (r / 2)) := by
    rw [eG]
    exact integrable_finset_sum _ fun e _ => (HalfNotchBound.integrable_hG hB hS (μ e)).const_mul _
  have hcomb : ∑ e, κ e * archTerm S (μ e)
      = 1 / (2 * Real.pi) * ∫ r : ℝ, (∑ e, κ e * Real.exp (-((r - μ e) / S) ^ 2))
        * binetG (r / 2) := by
    rw [eG, integral_finset_sum _ fun e _ =>
      (HalfNotchBound.integrable_hG hB hS (μ e)).const_mul _]
    simp_rw [integral_const_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    unfold archTerm
    simp_rw [binet_integrand]
    ring
  have hlow : ∫ r : ℝ, (L * ∑ e, κ e * Real.exp (-((r - μ e) / S) ^ 2)
        - (L + aPsi + 1) * (M₀ * Real.exp (-(1 / (2 * S ^ 2)) * (r - c₀) ^ 2)))
      ≤ ∫ r : ℝ, (∑ e, κ e * Real.exp (-((r - μ e) / S) ^ 2)) * binetG (r / 2) := by
    refine integral_mono ((hWi.const_mul _).sub ((hMi.const_mul _).const_mul _)) hAG fun r => ?_
    have hW0 := h0 r
    have hE0 : 0 ≤ M₀ * Real.exp (-(1 / (2 * S ^ 2)) * (r - c₀) ^ 2) :=
      mul_nonneg hM₀ (Real.exp_pos _).le
    simp only
    rcases le_or_gt |r - c₀| D with hr | hr
    · have hn := binetG_near hc hr
      rw [← hL] at hn
      nlinarith [mul_le_mul_of_nonneg_left hn hW0, mul_nonneg hLb hE0]
    · have hf := binetG_ge hB (r / 2)
      have hm := hMaj r hr
      nlinarith [mul_le_mul_of_nonneg_left hf hW0, mul_le_mul_of_nonneg_left hm hLb]
  rw [integral_sub (hWi.const_mul _) ((hMi.const_mul _).const_mul _), integral_const_mul,
    integral_const_mul, integral_const_mul, hWint, ArchUpper.gauss_integral] at hlow
  rw [hcomb]
  exact mul_le_mul_of_nonneg_left hlow (by positivity)

/-! ### The combination of a tight block at one point -/

variable {n : Type*} [Fintype n]

/-- The combination at the point `r`, read at the nodes of the block. -/
lemma GG_eq {S : ℝ} (hS : 0 < S) (c v : n → ℝ) (c₀ r : ℝ) :
    GG S c v r = Real.exp (-((r - c₀) / S) ^ 2 / 2)
      * ∑ i, weights S c v c₀ i * Real.exp (-(nodes S c c₀ i ^ 2) / 2)
        * Real.exp (Real.sqrt 2 * ((r - c₀) / S) * nodes S c c₀ i) := by
  have hS2 : (S ^ 2 : ℝ) ≠ 0 := by positivity
  have hσ := sigma_sq S
  unfold GG
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : nodes S c c₀ i ^ 2 = (c i - c₀) ^ 2 / (2 * S ^ 2) := by
    unfold nodes; rw [div_pow, hσ]
  have h2 : Real.sqrt 2 * ((r - c₀) / S) * nodes S c c₀ i = (r - c₀) * (c i - c₀) / S ^ 2 := by
    have hs2 : Real.sqrt 2 ≠ 0 := by positivity
    unfold nodes
    field_simp
  unfold weights tr
  rw [show ((c i - c₀) / (S * Real.sqrt 2)) ^ 2 = nodes S c c₀ i ^ 2 from rfl, h1, h2]
  rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add, mul_left_comm, ← Real.exp_add]
  congr 2
  field_simp
  ring

/-- **The square of the combination of a tight block, at every point.** -/
theorem GG_point_sq_le {S r₀ : ℝ} (hS : 0 < S) (hr₀ : 0 ≤ r₀) (c v : n → ℝ) (c₀ : ℝ)
    (hc : ∀ i, |c i - c₀| ≤ r₀) (r : ℝ) :
    GG S c v r ^ 2
      ≤ Real.exp (-((r - c₀) / S) ^ 2)
        * (((Fintype.card n).factorial : ℝ)
          * Real.exp (lam S r₀ (Fintype.card n) ^ 2
            + 2 * |Real.sqrt 2 * ((r - c₀) / S)| * lam S r₀ (Fintype.card n))
          * geoNorm S c v) := by
  have hσ : 0 < S * Real.sqrt 2 := by positivity
  have hR : ∀ i, |nodes S c c₀ i| ≤ r₀ / (S * Real.sqrt 2) := by
    intro i
    unfold nodes
    rw [abs_div, abs_of_pos hσ]
    exact div_le_div_of_nonneg_right (hc i) hσ.le
  have hp := point_sq_le (weights S c v c₀) (nodes S c c₀) (div_nonneg hr₀ hσ.le) hR
    (Real.sqrt 2 * ((r - c₀) / S))
  rw [← norm_eq_form hS c v c₀] at hp
  rw [GG_eq hS c v c₀ r, mul_pow]
  have he : Real.exp (-((r - c₀) / S) ^ 2 / 2) ^ 2 = Real.exp (-((r - c₀) / S) ^ 2) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [he]
  exact mul_le_mul_of_nonneg_left hp (Real.exp_pos _).le

/-- Far from the block, the Gaussian dominates the growth factor. -/
lemma far_le {l D' ρ : ℝ} (hl : 0 ≤ l) (hD' : 4 * Real.sqrt 2 * l ≤ D') (hρ : D' < |ρ|) :
    -ρ ^ 2 + 2 * |Real.sqrt 2 * ρ| * l
      ≤ -(D' * (D' / 2 - 2 * Real.sqrt 2 * l)) - ρ ^ 2 / 2 := by
  have hs : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have habs : |Real.sqrt 2 * ρ| = Real.sqrt 2 * |ρ| := by rw [abs_mul, abs_of_nonneg hs]
  rw [habs]
  set x : ℝ := |ρ| with hx
  have hx2 : ρ ^ 2 = x ^ 2 := by rw [hx, sq_abs]
  rw [hx2]
  have hc0 : 0 ≤ 2 * Real.sqrt 2 * l := by positivity
  nlinarith [mul_nonneg (sub_nonneg.mpr hρ.le) (by nlinarith : 0 ≤ (x + D') / 2 - 2 * Real.sqrt 2 * l)]

/-! ### The archimedean part of a tight block -/

/-- **The archimedean place of a tight block, all signs.** -/
theorem arch_tight {S r₀ D' : ℝ} (hS : 0 < S) (hr₀ : 0 ≤ r₀) (c v : n → ℝ) (c₀ : ℝ)
    (hc : ∀ i, |c i - c₀| ≤ r₀)
    (hD' : 4 * Real.sqrt 2 * lam S r₀ (Fintype.card n) ≤ D') (hh : 2 ≤ c₀ - D' * S) :
    1 / (2 * Real.pi)
        * ((Real.log ((c₀ - D' * S) / 2) - 1 / (c₀ - D' * S)) * (S * Real.sqrt Real.pi)
          - (Real.log ((c₀ - D' * S) / 2) - 1 / (c₀ - D' * S) + aPsi + 1)
            * (((Fintype.card n).factorial : ℝ)
              * Real.exp (lam S r₀ (Fintype.card n) ^ 2
                - D' * (D' / 2 - 2 * Real.sqrt 2 * lam S r₀ (Fintype.card n)))
              * Real.sqrt (Real.pi / (1 / (2 * S ^ 2)))))
        * geoNorm S c v
      ≤ ∑ i, ∑ j, v i * v j * Real.exp (-((c i - c j) / 2) ^ 2 / S ^ 2)
        * archTerm S ((c i + c j) / 2) := by
  have hl0 := lam_nonneg hS hr₀ (Fintype.card n)
  have hN := geoNorm_nonneg hS c v
  set l : ℝ := lam S r₀ (Fintype.card n) with hl
  set q : ℝ := D' * (D' / 2 - 2 * Real.sqrt 2 * l) with hq
  set M₀ : ℝ := ((Fintype.card n).factorial : ℝ) * Real.exp (l ^ 2 - q) * geoNorm S c v with hM₀
  have hM₀0 : 0 ≤ M₀ := by positivity
  have h := arch_weight_high (S := S) (c₀ := c₀) (D := D' * S) (M₀ := M₀) hS hh hM₀0
    (fun p : n × n => v p.1 * v p.2 * Real.exp (-((c p.1 - c p.2) / 2) ^ 2 / S ^ 2))
    (fun p : n × n => (c p.1 + c p.2) / 2)
    (fun r => by rw [GG_sq hS]; exact sq_nonneg _)
    (fun r hr => by
      rw [GG_sq hS]
      refine (GG_point_sq_le hS hr₀ c v c₀ hc r).trans ?_
      have hρ : D' < |(r - c₀) / S| := by
        rw [abs_div, abs_of_pos hS, lt_div_iff₀ hS]; exact hr
      have hlo := far_le hl0 hD' hρ
      have hexp : Real.exp (-((r - c₀) / S) ^ 2)
            * Real.exp (l ^ 2 + 2 * |Real.sqrt 2 * ((r - c₀) / S)| * l)
          ≤ Real.exp (l ^ 2 - q) * Real.exp (-(1 / (2 * S ^ 2)) * (r - c₀) ^ 2) := by
        rw [← Real.exp_add, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have e : -(1 / (2 * S ^ 2)) * (r - c₀) ^ 2 = -(((r - c₀) / S) ^ 2 / 2) := by
          field_simp
        rw [e]
        linarith
      have hfN : 0 ≤ ((Fintype.card n).factorial : ℝ) * geoNorm S c v := by positivity
      calc Real.exp (-((r - c₀) / S) ^ 2)
            * (((Fintype.card n).factorial : ℝ)
              * Real.exp (l ^ 2 + 2 * |Real.sqrt 2 * ((r - c₀) / S)| * l) * geoNorm S c v)
          = (((Fintype.card n).factorial : ℝ) * geoNorm S c v)
            * (Real.exp (-((r - c₀) / S) ^ 2)
              * Real.exp (l ^ 2 + 2 * |Real.sqrt 2 * ((r - c₀) / S)| * l)) := by ring
        _ ≤ (((Fintype.card n).factorial : ℝ) * geoNorm S c v)
            * (Real.exp (l ^ 2 - q) * Real.exp (-(1 / (2 * S ^ 2)) * (r - c₀) ^ 2)) :=
            mul_le_mul_of_nonneg_left hexp hfN
        _ = M₀ * Real.exp (-(1 / (2 * S ^ 2)) * (r - c₀) ^ 2) := by rw [hM₀]; ring)
  have hsum : ∑ p : n × n, v p.1 * v p.2 * Real.exp (-((c p.1 - c p.2) / 2) ^ 2 / S ^ 2)
      = geoNorm S c v := by
    unfold geoNorm
    rw [Fintype.sum_prod_type, qf_geo]
  rw [hsum, Fintype.sum_prod_type] at h
  refine le_trans (le_of_eq ?_) h
  rw [hM₀]
  ring

end Topimatic.ArchTight

