/- Principal attachment: T16; location: Proof.
Used by the 33 anchors: none (outside the closure of the 33 anchors).
Role: support of T16, attached to its link of the schema path; not a proved step of the path. -/
import Proof.«2_Emergence».T16_28_SmoothApplied

/-! The poles on a two-translate form. With `p(c) = 2 e^{(1/4 − c²)/S²} cos(c/S²)`:
  `x² p(m+h) + y² p(m−h) + 2xyE p(m) ≥ −poleLoss S (m−h) · (x² + y² + 2xyE)`.
Key: the form equals `2e^{1/4S²} (2 (X cos α + Y cos β)² − (X² + Y² + 2XY cos(α − β)))`,
`X = x e^{−(m+h)²/2S²}`, `Y = y e^{−(m−h)²/2S²}`, `α, β = (m ± h)/2S²`; this is `2 Re G(i/2)²`. -/

open Topimatic

noncomputable section

namespace Topimatic.PoleForm

/-- The pole term, in real form. -/
lemma poleTerm_eq (S c : ℝ) :
    poleTerm S c = 2 * (Real.exp ((1 / 4 - c ^ 2) / S ^ 2) * Real.cos (c / S ^ 2)) := by
  unfold poleTerm
  rw [Complex.exp_re]
  have hre : (-(((Complex.I / 2 : ℂ) - c) / S) ^ 2).re = (1 / 4 - c ^ 2) / S ^ 2 := by
    rw [div_pow, ← neg_div, ← Complex.ofReal_pow, Complex.div_ofReal_re]
    congr 1
    simp [sq]
    ring
  have him : (-(((Complex.I / 2 : ℂ) - c) / S) ^ 2).im = c / S ^ 2 := by
    rw [div_pow, ← neg_div, ← Complex.ofReal_pow, Complex.div_ofReal_im]
    congr 1
    simp [sq]
    try ring
  rw [hre, him]

lemma exp_sq (A : ℝ) : Real.exp A ^ 2 = Real.exp (2 * A) := by
  rw [pow_two (Real.exp A), ← Real.exp_add]; ring_nf

/-- The pole term, factored: `2 e^{i/4} (e^{−c² i/2})² cos(2 · c i/2)`, `i = 1/S²`. -/
lemma poleTerm_eq' (S c : ℝ) :
    poleTerm S c = 2 * (Real.exp ((S ^ 2)⁻¹ / 4) * Real.exp (-(c ^ 2 * (S ^ 2)⁻¹ / 2)) ^ 2
      * Real.cos (2 * (c * (S ^ 2)⁻¹ / 2))) := by
  rw [poleTerm_eq, exp_sq, ← Real.exp_add]
  congr 3
  · rw [div_eq_mul_inv]; ring
  · rw [div_eq_mul_inv]; ring

/-- Three cosines: `X² cos 2α + Y² cos 2β + 2XY cos(α+β) ≥ −(X² + Y² + 2XY cos(α−β))`. -/
lemma three_cos (X Y α β : ℝ) :
    -(X ^ 2 + Y ^ 2 + 2 * X * Y * Real.cos (α - β))
      ≤ X ^ 2 * Real.cos (2 * α) + Y ^ 2 * Real.cos (2 * β) + 2 * X * Y * Real.cos (α + β) := by
  rw [Real.cos_two_mul, Real.cos_two_mul, Real.cos_add, Real.cos_sub]
  nlinarith [sq_nonneg (X * Real.cos α + Y * Real.cos β)]

/-- Comparison of the deformed norm with the two-translate norm. -/
lemma compare (x y E ρ cv D : ℝ) (hE0 : 0 ≤ E) (hE1 : E ≤ 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hcv : cv ≤ 1) (hD0 : 0 ≤ D) (hD : 2 * (1 - ρ) ^ 2 + (1 - cv) ≤ D * (1 - E)) :
    ρ ^ 2 * x ^ 2 + y ^ 2 + 2 * x * y * ρ * cv ≤ (4 + D) * (x ^ 2 + y ^ 2 + 2 * x * y * E) := by
  set N : ℝ := x ^ 2 + y ^ 2 + 2 * x * y * E with hN
  have hs : 0 ≤ x ^ 2 + y ^ 2 := by positivity
  have hNq : (1 - E) * (x ^ 2 + y ^ 2) ≤ N := SmoothForm.norm_ge x y E hE0
  have s1 : (ρ * x + y) ^ 2 ≤ 2 * (x + y) ^ 2 + 2 * (1 - ρ) ^ 2 * x ^ 2 := by
    nlinarith [sq_nonneg ((x + y) + (1 - ρ) * x)]
  have s2 : -(2 * x * y * ρ * (1 - cv)) ≤ (1 - cv) * (x ^ 2 + y ^ 2) := by
    have a : 0 ≤ ρ * (1 - cv) := mul_nonneg hρ0 (by linarith)
    have b : ρ * (1 - cv) ≤ 1 - cv := by nlinarith
    nlinarith [mul_nonneg a (sq_nonneg (x + y)), mul_nonneg (sub_nonneg.mpr b) hs]
  have s3 : 2 * (x + y) ^ 2 ≤ 4 * N := by
    rw [hN]
    nlinarith [mul_nonneg hE0 (sq_nonneg (x + y)),
      mul_nonneg (sub_nonneg.mpr hE1) (sq_nonneg (x - y))]
  have s4 : (2 * (1 - ρ) ^ 2 + (1 - cv)) * (x ^ 2 + y ^ 2) ≤ D * N := by
    calc (2 * (1 - ρ) ^ 2 + (1 - cv)) * (x ^ 2 + y ^ 2)
        ≤ D * (1 - E) * (x ^ 2 + y ^ 2) := mul_le_mul_of_nonneg_right hD hs
      _ = D * ((1 - E) * (x ^ 2 + y ^ 2)) := by ring
      _ ≤ D * N := mul_le_mul_of_nonneg_left hNq hD0
  have s5 : 0 ≤ 2 * (1 - ρ) ^ 2 * y ^ 2 := by positivity
  have e : ρ ^ 2 * x ^ 2 + y ^ 2 + 2 * x * y * ρ * cv
      = (ρ * x + y) ^ 2 - 2 * x * y * ρ * (1 - cv) := by ring
  rw [e]
  nlinarith

/-- The two-translate pole loss, for a lower centre `b = m − h`. -/
def poleLoss (S b : ℝ) : ℝ :=
  2 * Real.exp ((1 / 4 - b ^ 2) / S ^ 2) * (12 + (16 * (b + S) ^ 2 + 1) / S ^ 2)

/-- **The poles on a two-translate form.** -/
theorem pole_two_translates {S m h : ℝ} (hS : 0 < S) (hh : 0 < h) (hb : 0 ≤ m - h) (x y : ℝ) :
    -(poleLoss S (m - h)) * (x ^ 2 + y ^ 2 + 2 * x * y * Real.exp (-(h ^ 2 / S ^ 2)))
      ≤ x ^ 2 * poleTerm S (m + h) + y ^ 2 * poleTerm S (m - h)
        + 2 * x * y * Real.exp (-(h ^ 2 / S ^ 2)) * poleTerm S m := by
  have hi : S ^ 2 * (S ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  have hi0 : 0 < (S ^ 2)⁻¹ := by positivity
  set i : ℝ := (S ^ 2)⁻¹ with hidef
  set E : ℝ := Real.exp (-(h ^ 2 / S ^ 2)) with hE
  set K0 : ℝ := Real.exp (i / 4) with hK0
  set ra : ℝ := Real.exp (-((m + h) ^ 2 * i / 2)) with hra
  set rb : ℝ := Real.exp (-((m - h) ^ 2 * i / 2)) with hrb
  set em : ℝ := Real.exp (-(m ^ 2 * i / 2)) with hem
  set ρ : ℝ := Real.exp (-(2 * m * h * i)) with hρ
  set cv : ℝ := Real.cos ((m + h) * i / 2 - (m - h) * i / 2) with hcv
  have hm0 : 0 < m := by linarith
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hE1 : E ≤ 1 := by
    rw [hE]; apply Real.exp_le_one_iff.mpr
    have : 0 ≤ h ^ 2 / S ^ 2 := by positivity
    linarith
  have hq : 0 ≤ 1 - E := by linarith
  have hρ0 : 0 < ρ := Real.exp_pos _
  have hρ1 : ρ ≤ 1 := by
    rw [hρ]; apply Real.exp_le_one_iff.mpr
    have : 0 ≤ 2 * m * h * i := by positivity
    linarith
  have hcv1 : cv ≤ 1 := Real.cos_le_one _
  have hEm : E * em ^ 2 = ra * rb := by
    rw [hE, hem, hra, hrb, exp_sq, ← Real.exp_add, ← Real.exp_add]
    congr 1
    rw [div_eq_mul_inv, ← hidef]; ring
  have hraρ : ra = rb * ρ := by
    rw [hra, hrb, hρ, ← Real.exp_add]
    congr 1
    ring
  have hKb : Real.exp ((1 / 4 - (m - h) ^ 2) / S ^ 2) = K0 * rb ^ 2 := by
    rw [hK0, hrb, exp_sq, ← Real.exp_add]
    congr 1
    rw [div_eq_mul_inv, ← hidef]; ring
  -- the comparison constant
  set B : ℝ := m - h + S with hB
  set D : ℝ := 8 + (16 * B ^ 2 + 1) * i with hD
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  have hD8 : 8 ≤ D := by
    rw [hD]
    have : 0 ≤ (16 * B ^ 2 + 1) * i := by positivity
    linarith
  have hDq : 2 * (1 - ρ) ^ 2 + (1 - cv) ≤ D * (1 - E) := by
    rcases le_total h S with hhS | hSh
    · -- close centres
      have hnear := SmoothApplied.near_sq_le hS hh.le hhS
      rw [← hE] at hnear
      have t1 : 1 - ρ ≤ 2 * m * h * i := by
        have := Real.add_one_le_exp (-(2 * m * h * i))
        rw [hρ]; linarith
      have t0 : 0 ≤ 1 - ρ := by linarith
      have t2 : (1 - ρ) ^ 2 ≤ (2 * m * h * i) ^ 2 := pow_le_pow_left₀ t0 t1 2
      have t3 : (2 * m * h * i) ^ 2 ≤ 8 * m ^ 2 * i * (1 - E) := by
        have a : 4 * m ^ 2 * i ^ 2 * h ^ 2 ≤ 4 * m ^ 2 * i ^ 2 * (2 * (S ^ 2 * (1 - E))) :=
          mul_le_mul_of_nonneg_left hnear (by positivity)
        have b : 4 * m ^ 2 * i ^ 2 * (2 * (S ^ 2 * (1 - E)))
            = 8 * m ^ 2 * i * (1 - E) * (S ^ 2 * i) := by ring
        rw [b, hi, mul_one] at a
        have c : (2 * m * h * i) ^ 2 = 4 * m ^ 2 * i ^ 2 * h ^ 2 := by ring
        rw [c]; exact a
      have t4 : 1 - cv ≤ i * (1 - E) := by
        have hc := Real.one_sub_sq_div_two_le_cos (x := (m + h) * i / 2 - (m - h) * i / 2)
        rw [← hcv] at hc
        have e : ((m + h) * i / 2 - (m - h) * i / 2) ^ 2 / 2 = i ^ 2 / 2 * h ^ 2 := by ring
        rw [e] at hc
        have a : i ^ 2 / 2 * h ^ 2 ≤ i ^ 2 / 2 * (2 * (S ^ 2 * (1 - E))) :=
          mul_le_mul_of_nonneg_left hnear (by positivity)
        have b : i ^ 2 / 2 * (2 * (S ^ 2 * (1 - E))) = i * (1 - E) * (S ^ 2 * i) := by ring
        rw [b, hi, mul_one] at a
        linarith
      have hmB : m ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ hm0.le (by rw [hB]; linarith) 2
      have t5 : 8 * m ^ 2 * i * (1 - E) ≤ 8 * B ^ 2 * i * (1 - E) := by
        have : 0 ≤ 8 * i * (1 - E) := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hmB this]
      have e : D * (1 - E) = 8 * (1 - E) + 16 * B ^ 2 * i * (1 - E) + i * (1 - E) := by
        rw [hD]; ring
      rw [e]
      linarith [t2.trans (t3.trans t5)]
    · -- distant centres
      obtain ⟨hEh, _⟩ := SmoothApplied.far_bounds hS hSh
      rw [← hE] at hEh
      have t0 : 0 ≤ 1 - ρ := by linarith
      have t2 : (1 - ρ) ^ 2 ≤ 1 := by nlinarith
      have t4 : 1 - cv ≤ 2 := by
        have := Real.neg_one_le_cos ((m + h) * i / 2 - (m - h) * i / 2)
        rw [← hcv] at this; linarith
      have h1 : (1 : ℝ) / 2 ≤ 1 - E := by linarith
      have h2 : 8 * ((1 : ℝ) / 2) ≤ D * (1 - E) := mul_le_mul hD8 h1 (by norm_num) hD0
      linarith
  have hcmp := compare x y E ρ cv D hE0 hE1 hρ0.le hρ1 hcv1 hD0 hDq
  have hc := three_cos (x * ra) (y * rb) ((m + h) * i / 2) ((m - h) * i / 2)
  rw [← hcv] at hc
  have hK0p : 0 < K0 := Real.exp_pos _
  have hrbp : 0 < rb := Real.exp_pos _
  have hK : 0 ≤ 2 * K0 * rb ^ 2 := by positivity
  have hloss : poleLoss S (m - h) = 2 * K0 * rb ^ 2 * (4 + D) := by
    unfold poleLoss
    rw [hKb, hD, hB, div_eq_mul_inv]
    ring
  have hcM : Real.cos ((m + h) * i / 2 + (m - h) * i / 2) = Real.cos (2 * (m * i / 2)) := by
    congr 1; ring
  rw [hcM] at hc
  rw [hloss, poleTerm_eq' S (m + h), poleTerm_eq' S (m - h), poleTerm_eq' S m]
  rw [← hidef, ← hK0, ← hra, ← hrb, ← hem]
  calc -(2 * K0 * rb ^ 2 * (4 + D)) * (x ^ 2 + y ^ 2 + 2 * x * y * E)
      = -(2 * K0 * rb ^ 2 * ((4 + D) * (x ^ 2 + y ^ 2 + 2 * x * y * E))) := by ring
    _ ≤ -(2 * K0 * rb ^ 2 * (ρ ^ 2 * x ^ 2 + y ^ 2 + 2 * x * y * ρ * cv)) :=
        neg_le_neg (mul_le_mul_of_nonneg_left hcmp hK)
    _ = 2 * K0 * -((x * ra) ^ 2 + (y * rb) ^ 2 + 2 * (x * ra) * (y * rb) * cv) := by
        rw [hraρ]; ring
    _ ≤ 2 * K0 * ((x * ra) ^ 2 * Real.cos (2 * ((m + h) * i / 2))
          + (y * rb) ^ 2 * Real.cos (2 * ((m - h) * i / 2))
          + 2 * (x * ra) * (y * rb) * Real.cos (2 * (m * i / 2))) :=
        mul_le_mul_of_nonneg_left hc (by positivity)
    _ = x ^ 2 * (2 * (K0 * ra ^ 2 * Real.cos (2 * ((m + h) * i / 2))))
          + y ^ 2 * (2 * (K0 * rb ^ 2 * Real.cos (2 * ((m - h) * i / 2))))
          + 2 * x * y * E * (2 * (K0 * em ^ 2 * Real.cos (2 * (m * i / 2)))) := by
        linear_combination (4 * K0 * x * y * Real.cos (2 * (m * i / 2))) * hEm.symm

end Topimatic.PoleForm

