/- Principal attachment: T15; location: Proof.
Used by the 33 anchors: none (outside the closure of the 33 anchors).
Role: support of T15, attached to its link of the schema path; not a proved step of the path. -/
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_15_Cell

/-! Press: grasping an arbitrary zero with two translates, relative to the norm.
For two translates with centres `m ± t` and coefficients `x`, `y`, read at a zero at distance
`w = u + iv` from the midpoint, for every `t`:
  `|x g(w − t) + y g(w + t)|² ≤ 8 W (1 + (u² + v²)/S²) · N`,
  `W = e^{(v² − u² − t²)/S²} cosh(2tu/S²)`,  `N = x² + y² + 2xy e^{−t²/S²}`.
The bound is relative to `N`: it holds when the centres merge and the coefficients are
opposite, where the `‖a‖₁²` bound of theorem Q does not close. The factor `W`
keeps the damping `e^{−(|u| − t)²/S²}` of a distant zero. -/

open Complex

noncomputable section

namespace Topimatic.HandPress

open Topimatic.TwoLevels Topimatic.HandCell

/-- The smaller of `1` and `τρ`, against `1 − E`. -/
lemma scalar {τ E ρ W M : ℝ} (hτ : 0 ≤ τ) (hE0 : 0 ≤ E) (hk : (1 + τ) * E ≤ 1) (hρ : 0 ≤ ρ)
    (hW : 0 ≤ W) (h1 : M ≤ 4 * W) (h2 : M ≤ 4 * W * (τ * ρ)) :
    M ≤ 8 * W * (1 + ρ) * (1 - E) := by
  have hE1 : E ≤ 1 := by nlinarith [mul_nonneg hτ hE0]
  have h4W : 0 ≤ 4 * W := by positivity
  rcases le_or_gt τ 1 with hle | hgt
  · have ha : τ ≤ 2 * (1 - E) := by nlinarith
    have hb : τ * ρ ≤ 2 * (1 - E) * (1 + ρ) := by
      nlinarith [mul_le_mul_of_nonneg_right ha hρ, sub_nonneg.mpr hE1]
    have := mul_le_mul_of_nonneg_left hb h4W
    linarith
  · have ha : 1 ≤ 2 * (1 - E) := by
      nlinarith [mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ 1 + τ) hE0]
    have hb : 1 ≤ 2 * (1 - E) * (1 + ρ) := by nlinarith [mul_nonneg (sub_nonneg.mpr hE1) hρ]
    have := mul_le_mul_of_nonneg_left hb h4W
    linarith

lemma normSq_add_le (a b : ℂ) : normSq (a + b) ≤ 2 * normSq a + 2 * normSq b := by
  simp only [normSq_apply, add_re, add_im]
  nlinarith [sq_nonneg (a.re - b.re), sq_nonneg (a.im - b.im)]

lemma normSq_real_mul (r : ℝ) (z : ℂ) : normSq ((r : ℂ) * z) = r ^ 2 * normSq z := by
  rw [normSq_mul, normSq_ofReal]; ring

/-- **Press.** -/
theorem press {S : ℝ} (hS : S ≠ 0) (t u v x y : ℝ) :
    normSq ((x : ℂ) * g S ((u : ℂ) + (v : ℂ) * I - t) + (y : ℂ) * g S ((u : ℂ) + (v : ℂ) * I + t))
      ≤ 8 * (Real.exp ((v ^ 2 - u ^ 2 - t ^ 2) / S ^ 2) * Real.cosh (2 * t * u / S ^ 2))
          * (1 + (u ^ 2 + v ^ 2) / S ^ 2)
          * (x ^ 2 + y ^ 2 + 2 * x * y * Real.exp (-(t ^ 2 / S ^ 2))) := by
  have hS2 : (0 : ℝ) < S ^ 2 := by positivity
  set w : ℂ := (u : ℂ) + (v : ℂ) * I with hw
  set e : ℝ := Real.exp ((v ^ 2 - u ^ 2 - t ^ 2) / S ^ 2) with he
  set C : ℝ := Real.cosh (2 * t * u / S ^ 2) with hC
  set τ : ℝ := t ^ 2 / S ^ 2 with hτ
  set ρ : ℝ := (u ^ 2 + v ^ 2) / S ^ 2 with hρ
  set E : ℝ := Real.exp (-τ) with hE
  have he0 : 0 < e := Real.exp_pos _
  have hC1 : 1 ≤ C := Real.one_le_cosh _
  have hW : 0 ≤ e * C := by positivity
  have hτ0 : 0 ≤ τ := by positivity
  have hρ0 : 0 ≤ ρ := by positivity
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hk : (1 + τ) * E ≤ 1 := by
    have h := Real.add_one_le_exp τ
    have hEe : E * Real.exp τ = 1 := by rw [hE, ← Real.exp_add]; simp
    nlinarith [mul_le_mul_of_nonneg_left h hE0]
  have hE1 : E ≤ 1 := by nlinarith [mul_nonneg hτ0 hE0]
  -- the sum
  have hP : normSq (Gp S t w) ≤ 4 * (e * C) := by
    rw [hw, grasp_Gp S t u v hS]
    have hcos := Real.cos_le_one (2 * t * v / S ^ 2)
    have := mul_le_mul_of_nonneg_left
      (by linarith : C + Real.cos (2 * t * v / S ^ 2) ≤ 2 * C) (by positivity : (0 : ℝ) ≤ 2 * e)
    linarith
  -- the difference, two bounds
  have hM1 : normSq (Gm S t w) ≤ 4 * (e * C) := by
    rw [hw, grasp_Gm S t u v hS]
    have hcos := Real.neg_one_le_cos (2 * t * v / S ^ 2)
    have := mul_le_mul_of_nonneg_left
      (by linarith : C - Real.cos (2 * t * v / S ^ 2) ≤ 2 * C) (by positivity : (0 : ℝ) ≤ 2 * e)
    linarith
  have hM2 : normSq (Gm S t w) ≤ 4 * (e * C) * (τ * ρ) := by
    have h := grasp_Gm_le S t u v hS
    have e3 : t ^ 2 * (u ^ 2 + v ^ 2) / S ^ 4 = τ * ρ := by
      rw [hτ, hρ]; field_simp
    have hc : Real.cosh (t * u / S ^ 2) ^ 2 ≤ C := by
      have e2 : 2 * t * u / S ^ 2 = 2 * (t * u / S ^ 2) := by ring
      rw [hC, e2, Real.cosh_two_mul]
      nlinarith [sq_nonneg (Real.sinh (t * u / S ^ 2))]
    rw [e3] at h
    have hX : 0 ≤ τ * ρ := mul_nonneg hτ0 hρ0
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc he0.le) hX
    rw [← hw] at h
    linarith
  have hM := scalar hτ0 hE0 hk hρ0 hW hM1 hM2
  have hP' : normSq (Gp S t w) ≤ 8 * (e * C) * (1 + ρ) * (1 + E) := by
    have : 4 * (e * C) ≤ 8 * (e * C) * (1 + ρ) * (1 + E) := by
      nlinarith [mul_nonneg hW hρ0, mul_nonneg hW hE0, mul_nonneg (mul_nonneg hW hρ0) hE0]
    linarith
  -- decomposition into sum and difference
  have heq : (x : ℂ) * g S (w - t) + (y : ℂ) * g S (w + t)
      = (((x + y) / 2 : ℝ) : ℂ) * Gp S t w + (((x - y) / 2 : ℝ) : ℂ) * Gm S t w := by
    unfold Gp Gm; push_cast; ring
  rw [heq]
  have h1 := normSq_add_le ((((x + y) / 2 : ℝ) : ℂ) * Gp S t w) ((((x - y) / 2 : ℝ) : ℂ) * Gm S t w)
  rw [normSq_real_mul, normSq_real_mul] at h1
  have h2 := mul_le_mul_of_nonneg_left hP' (by positivity : (0 : ℝ) ≤ 2 * ((x + y) / 2) ^ 2)
  have h3 := mul_le_mul_of_nonneg_left hM (by positivity : (0 : ℝ) ≤ 2 * ((x - y) / 2) ^ 2)
  nlinarith [h1, h2, h3]

end Topimatic.HandPress

