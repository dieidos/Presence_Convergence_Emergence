/- Principal attachment: T15; location: Proof.
Used by the 33 anchors: none (outside the closure of the 33 anchors).
Role: support of T15, attached to its link of the schema path; not a proved step of the path. -/
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_01_TwoReadings

/-! The double cell read by the Hand, on the line. `TwoLevels` (T15) reads the pair `±iδ`:
  `G₊² = 4 e^{(δ² − t²)/S²} cos²(tδ/S²)`,   `G₋² = −4 e^{(δ² − t²)/S²} sin²(tδ/S²)`.
Here, the same two readings on two zeros of the line `±η`, the Hand centred at their midpoint:
  `G₊² = 4 e^{−(η² + t²)/S²} cosh²(tη/S²)`, `G₋² = +4 e^{−(η² + t²)/S²} sinh²(tη/S²)`.
This is a single formula: `δ = iη`. With `Δ = 2p₂ − p₁²` (`4η²` on the line, `−4δ²` on the
pair), the sum `G₊` blesses in both cases; the difference `G₋` carries the sign of `Δ`.
In both cases the cross form of the cell vanishes. -/

open Complex

noncomputable section

namespace Topimatic.HandCell

open Topimatic.TwoLevels


/-! ## Press: grasping the two readings at an arbitrary zero `u + iv`

`u` is the distance from the zero to the midpoint of the two centres, `v` its deviation. The line
is `v = 0`, the centred pair is `u = 0`. With `M = e^{(v² − u² − t²)/S²}`:
  `|G₊|² = 2M (cosh(2tu/S²) + cos(2tv/S²))`,  `|G₋|² = 2M (cosh(2tu/S²) − cos(2tv/S²))`.
The amplitude is read on `u`, the phase on `v`. -/

/-- Modulus and phase of the Gaussian at a complex point `p + iv`. -/
theorem g_polar (S p v : ℝ) (hS : S ≠ 0) :
    g S ((p : ℂ) + (v : ℂ) * I)
      = ((Real.exp ((v ^ 2 - p ^ 2) / (2 * S ^ 2)) : ℝ) : ℂ) * cexp (((-(p * v / S ^ 2) : ℝ) : ℂ) * I) := by
  have hS' : (S : ℂ) ≠ 0 := by exact_mod_cast hS
  unfold g
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  ring_nf
  simp only [I_sq]
  ring

lemma normSq_polar_sub (r₁ r₂ φ₁ φ₂ : ℝ) :
    Complex.normSq ((r₁ : ℂ) * cexp ((φ₁ : ℂ) * I) - (r₂ : ℂ) * cexp ((φ₂ : ℂ) * I))
      = r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos (φ₁ - φ₂) := by
  rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have h : (r₁ : ℂ) * ((Real.cos φ₁ : ℂ) + (Real.sin φ₁ : ℂ) * I)
        - (r₂ : ℂ) * ((Real.cos φ₂ : ℂ) + (Real.sin φ₂ : ℂ) * I)
      = ((r₁ * Real.cos φ₁ - r₂ * Real.cos φ₂ : ℝ) : ℂ)
        + ((r₁ * Real.sin φ₁ - r₂ * Real.sin φ₂ : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [h, Complex.normSq_add_mul_I, Real.cos_sub]
  linear_combination r₁ ^ 2 * Real.sin_sq_add_cos_sq φ₁ + r₂ ^ 2 * Real.sin_sq_add_cos_sq φ₂

lemma normSq_polar_add (r₁ r₂ φ₁ φ₂ : ℝ) :
    Complex.normSq ((r₁ : ℂ) * cexp ((φ₁ : ℂ) * I) + (r₂ : ℂ) * cexp ((φ₂ : ℂ) * I))
      = r₁ ^ 2 + r₂ ^ 2 + 2 * r₁ * r₂ * Real.cos (φ₁ - φ₂) := by
  rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have h : (r₁ : ℂ) * ((Real.cos φ₁ : ℂ) + (Real.sin φ₁ : ℂ) * I)
        + (r₂ : ℂ) * ((Real.cos φ₂ : ℂ) + (Real.sin φ₂ : ℂ) * I)
      = ((r₁ * Real.cos φ₁ + r₂ * Real.cos φ₂ : ℝ) : ℂ)
        + ((r₁ * Real.sin φ₁ + r₂ * Real.sin φ₂ : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [h, Complex.normSq_add_mul_I, Real.cos_sub]
  linear_combination r₁ ^ 2 * Real.sin_sq_add_cos_sq φ₁ + r₂ ^ 2 * Real.sin_sq_add_cos_sq φ₂

/-- The three products of the moduli. -/
lemma moduli (S t u v : ℝ) (hS : S ≠ 0) :
    Real.exp ((v ^ 2 - (u - t) ^ 2) / (2 * S ^ 2)) ^ 2
        = Real.exp ((v ^ 2 - u ^ 2 - t ^ 2) / S ^ 2) * Real.exp (2 * t * u / S ^ 2) ∧
    Real.exp ((v ^ 2 - (u + t) ^ 2) / (2 * S ^ 2)) ^ 2
        = Real.exp ((v ^ 2 - u ^ 2 - t ^ 2) / S ^ 2) * Real.exp (-(2 * t * u / S ^ 2)) ∧
    Real.exp ((v ^ 2 - (u - t) ^ 2) / (2 * S ^ 2)) * Real.exp ((v ^ 2 - (u + t) ^ 2) / (2 * S ^ 2))
        = Real.exp ((v ^ 2 - u ^ 2 - t ^ 2) / S ^ 2) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [pow_two, ← Real.exp_add, ← Real.exp_add]; congr 1; field_simp; ring
  · rw [pow_two, ← Real.exp_add, ← Real.exp_add]; congr 1; field_simp; ring
  · rw [← Real.exp_add]; congr 1; field_simp; ring

lemma points (t u v : ℝ) :
    ((u : ℂ) + (v : ℂ) * I - (t : ℂ) = ((u - t : ℝ) : ℂ) + (v : ℂ) * I) ∧
    ((u : ℂ) + (v : ℂ) * I + (t : ℂ) = ((u + t : ℝ) : ℂ) + (v : ℂ) * I) := by
  constructor <;> (push_cast; ring)

/-- **Grasping the difference at an arbitrary zero.** -/
theorem grasp_Gm (S t u v : ℝ) (hS : S ≠ 0) :
    Complex.normSq (Gm S t ((u : ℂ) + (v : ℂ) * I))
      = 2 * Real.exp ((v ^ 2 - u ^ 2 - t ^ 2) / S ^ 2)
          * (Real.cosh (2 * t * u / S ^ 2) - Real.cos (2 * t * v / S ^ 2)) := by
  obtain ⟨p1, p2⟩ := points t u v
  obtain ⟨h1, h2, h3⟩ := moduli S t u v hS
  unfold Gm
  rw [p1, p2, g_polar S (u - t) v hS, g_polar S (u + t) v hS, normSq_polar_sub]
  have hφ : -((u - t) * v / S ^ 2) - -((u + t) * v / S ^ 2) = 2 * t * v / S ^ 2 := by ring
  rw [hφ, Real.cosh_eq]
  linear_combination h1 + h2 - 2 * Real.cos (2 * t * v / S ^ 2) * h3

/-- **Grasping the sum at an arbitrary zero.** -/
theorem grasp_Gp (S t u v : ℝ) (hS : S ≠ 0) :
    Complex.normSq (Gp S t ((u : ℂ) + (v : ℂ) * I))
      = 2 * Real.exp ((v ^ 2 - u ^ 2 - t ^ 2) / S ^ 2)
          * (Real.cosh (2 * t * u / S ^ 2) + Real.cos (2 * t * v / S ^ 2)) := by
  obtain ⟨p1, p2⟩ := points t u v
  obtain ⟨h1, h2, h3⟩ := moduli S t u v hS
  unfold Gp
  rw [p1, p2, g_polar S (u - t) v hS, g_polar S (u + t) v hS, normSq_polar_add]
  have hφ : -((u - t) * v / S ^ 2) - -((u + t) * v / S ^ 2) = 2 * t * v / S ^ 2 := by ring
  rw [hφ, Real.cosh_eq]
  linear_combination h1 + h2 + 2 * Real.cos (2 * t * v / S ^ 2) * h3

/-- `sinh² a ≤ a² cosh² a`. -/
lemma sinh_sq_le_mul_cosh_sq (a : ℝ) : Real.sinh a ^ 2 ≤ a ^ 2 * Real.cosh a ^ 2 := by
  have key : |Real.sinh a| ≤ |a| * Real.cosh a := by
    rw [Real.abs_sinh]
    rcases (abs_nonneg a).eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    · obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope Real.sinh hpos
        Real.continuous_sinh.continuousOn Real.differentiable_sinh.differentiableOn
      rw [Real.deriv_sinh, Real.sinh_zero, sub_zero, sub_zero, eq_div_iff hpos.ne'] at hslope
      have hcc : Real.cosh c ≤ Real.cosh a := by
        rw [← Real.cosh_abs a]
        apply Real.cosh_le_cosh.mpr
        rw [abs_of_pos hc.1, abs_abs]
        exact hc.2.le
      rw [← hslope, mul_comm]
      exact mul_le_mul_of_nonneg_left hcc hpos.le
  have h := pow_le_pow_left₀ (abs_nonneg _) key 2
  rw [sq_abs, mul_pow, sq_abs] at h
  exact h

/-- **Press: grasping the difference is of order `t²`.** At a zero `u + iv`,
`|G₋|² ≤ 4M cosh²(tu/S²) · t²(u² + v²)/S⁴`: it vanishes with the offset, like the norm of `G₋`,
and keeps the damping `e^{−u²/S²}` of a distant zero. -/
theorem grasp_Gm_le (S t u v : ℝ) (hS : S ≠ 0) :
    Complex.normSq (Gm S t ((u : ℂ) + (v : ℂ) * I))
      ≤ 4 * Real.exp ((v ^ 2 - u ^ 2 - t ^ 2) / S ^ 2) * Real.cosh (t * u / S ^ 2) ^ 2
          * (t ^ 2 * (u ^ 2 + v ^ 2) / S ^ 4) := by
  rw [grasp_Gm S t u v hS]
  set a : ℝ := t * u / S ^ 2 with ha
  set b : ℝ := t * v / S ^ 2 with hb
  have e1 : 2 * t * u / S ^ 2 = 2 * a := by rw [ha]; ring
  have e2 : 2 * t * v / S ^ 2 = 2 * b := by rw [hb]; ring
  have e3 : t ^ 2 * (u ^ 2 + v ^ 2) / S ^ 4 = a ^ 2 + b ^ 2 := by
    rw [ha, hb]; field_simp
  rw [e1, e2, e3, Real.cosh_two_mul]
  have hM : 0 ≤ Real.exp ((v ^ 2 - u ^ 2 - t ^ 2) / S ^ 2) := (Real.exp_pos _).le
  have hcos := Real.one_sub_sq_div_two_le_cos (x := 2 * b)
  have hsq := Real.cosh_sq a
  have hsinh := sinh_sq_le_mul_cosh_sq a
  have hone : 1 ≤ Real.cosh a ^ 2 := by
    have := Real.one_le_cosh a
    nlinarith
  have hb2 : b ^ 2 ≤ b ^ 2 * Real.cosh a ^ 2 := by nlinarith [sq_nonneg b]
  have hbr : Real.cosh a ^ 2 + Real.sinh a ^ 2 - Real.cos (2 * b)
      ≤ 2 * (Real.cosh a ^ 2 * (a ^ 2 + b ^ 2)) := by nlinarith
  have := mul_le_mul_of_nonneg_left hbr (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hM)
  linarith

end Topimatic.HandCell

