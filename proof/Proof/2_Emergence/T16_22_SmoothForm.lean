/- Principal attachment: T16; location: Proof.
Used by the 33 anchors: none (outside the closure of the 33 anchors).
Role: support of T16, attached to its link of the schema path; not a proved step of the path. -/
import Mathlib

/-! The smooth-form lemma, with no numerical constant.
For a two-translate form `x² f(a) + y² f(b) + 2xyE f(m)`, `N = x² + y² + 2xyE`, `q = 1 − E`:
  (A) close centres: the form is at least `(f(m) − c₂ − c₁) N` as soon as the second difference
      is at most `2 c₂ q` and the squared half-difference at most `c₁² (1 + E) q`;
  (B) distant centres: it is at least `(f(b) − c) N` as soon as `V + E·d ≤ c q`. -/

namespace Topimatic.SmoothForm

/-- The two-translate norm dominates `q (x² + y²)`. -/
lemma norm_ge (x y E : ℝ) (hE0 : 0 ≤ E) :
    (1 - E) * (x ^ 2 + y ^ 2) ≤ x ^ 2 + y ^ 2 + 2 * x * y * E := by
  have e : x ^ 2 + y ^ 2 + 2 * x * y * E - (1 - E) * (x ^ 2 + y ^ 2) = E * (x + y) ^ 2 := by ring
  have : 0 ≤ E * (x + y) ^ 2 := mul_nonneg hE0 (sq_nonneg _)
  linarith

/-- The two-translate norm is nonnegative. -/
lemma norm_nonneg' (x y E : ℝ) (hE0 : 0 ≤ E) (hE1 : E ≤ 1) :
    0 ≤ x ^ 2 + y ^ 2 + 2 * x * y * E := by
  have e : x ^ 2 + y ^ 2 + 2 * x * y * E
      = (1 + E) / 2 * (x + y) ^ 2 + (1 - E) / 2 * (x - y) ^ 2 := by ring
  rw [e]
  have h1 : 0 ≤ (1 + E) / 2 * (x + y) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have h2 : 0 ≤ (1 - E) / 2 * (x - y) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  linarith

/-- AM–GM for the two readings, sum and difference. -/
lemma cross_le (x y E : ℝ) :
    (1 + E) * (1 - E) * ((x - y) ^ 2 * (x + y) ^ 2) ≤ (x ^ 2 + y ^ 2 + 2 * x * y * E) ^ 2 := by
  have e : (x ^ 2 + y ^ 2 + 2 * x * y * E) ^ 2 - (1 + E) * (1 - E) * ((x - y) ^ 2 * (x + y) ^ 2)
      = ((1 + E) / 2 * (x + y) ^ 2 - (1 - E) / 2 * (x - y) ^ 2) ^ 2 := by ring
  have := sq_nonneg ((1 + E) / 2 * (x + y) ^ 2 - (1 - E) / 2 * (x - y) ^ 2)
  linarith

/-- **Smooth form, close centres.** -/
theorem smooth_form_near (x y E fa fb fm d1 d2 c1 c2 : ℝ) (hE0 : 0 ≤ E) (hE1 : E ≤ 1)
    (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2)
    (h2 : |fa + fb - 2 * fm| ≤ d2) (h1 : |fa - fb| ≤ 2 * d1)
    (hd2 : d2 ≤ 2 * (c2 * (1 - E))) (hd1 : d1 ^ 2 ≤ c1 ^ 2 * ((1 + E) * (1 - E))) :
    (fm - c2 - c1) * (x ^ 2 + y ^ 2 + 2 * x * y * E)
      ≤ x ^ 2 * fa + y ^ 2 * fb + 2 * x * y * E * fm := by
  set N : ℝ := x ^ 2 + y ^ 2 + 2 * x * y * E with hN
  have hN0 : 0 ≤ N := norm_nonneg' x y E hE0 hE1
  have hNq : (1 - E) * (x ^ 2 + y ^ 2) ≤ N := norm_ge x y E hE0
  have hs : 0 ≤ x ^ 2 + y ^ 2 := by positivity
  have hid : x ^ 2 * fa + y ^ 2 * fb + 2 * x * y * E * fm
      = fm * N + ((fa + fb) / 2 - fm) * (x ^ 2 + y ^ 2) + (fa - fb) / 2 * (x ^ 2 - y ^ 2) := by
    rw [hN]; ring
  -- the second difference
  have hb := abs_le.mp h2
  have hlow : -(c2 * (1 - E)) ≤ (fa + fb) / 2 - fm := by linarith [hb.1]
  have hT1 : -(c2 * N) ≤ ((fa + fb) / 2 - fm) * (x ^ 2 + y ^ 2) := by
    have m1 := mul_le_mul_of_nonneg_right hlow hs
    have m2 := mul_le_mul_of_nonneg_left hNq hc2
    have e : -(c2 * (1 - E)) * (x ^ 2 + y ^ 2) = -(c2 * ((1 - E) * (x ^ 2 + y ^ 2))) := by ring
    linarith
  -- the half-difference
  have ha := abs_le.mp h1
  have hΔ : ((fa - fb) / 2) ^ 2 ≤ d1 ^ 2 := sq_le_sq' (by linarith [ha.1]) (by linarith [ha.2])
  have hW : 0 ≤ (x - y) ^ 2 * (x + y) ^ 2 := by positivity
  have hsq : ((fa - fb) / 2 * (x ^ 2 - y ^ 2)) ^ 2 ≤ (c1 * N) ^ 2 := by
    calc ((fa - fb) / 2 * (x ^ 2 - y ^ 2)) ^ 2
        = ((fa - fb) / 2) ^ 2 * ((x - y) ^ 2 * (x + y) ^ 2) := by ring
      _ ≤ d1 ^ 2 * ((x - y) ^ 2 * (x + y) ^ 2) := mul_le_mul_of_nonneg_right hΔ hW
      _ ≤ c1 ^ 2 * ((1 + E) * (1 - E)) * ((x - y) ^ 2 * (x + y) ^ 2) :=
          mul_le_mul_of_nonneg_right hd1 hW
      _ = c1 ^ 2 * ((1 + E) * (1 - E) * ((x - y) ^ 2 * (x + y) ^ 2)) := by ring
      _ ≤ c1 ^ 2 * N ^ 2 := mul_le_mul_of_nonneg_left (cross_le x y E) (sq_nonneg _)
      _ = (c1 * N) ^ 2 := by ring
  have hcN : 0 ≤ c1 * N := mul_nonneg hc1 hN0
  have hT2 : -(c1 * N) ≤ (fa - fb) / 2 * (x ^ 2 - y ^ 2) := by
    have := sq_le_sq.mp hsq
    rw [abs_of_nonneg hcN] at this
    exact (abs_le.mp this).1
  rw [hid]
  have e : (fm - c2 - c1) * N = fm * N - c2 * N - c1 * N := by ring
  rw [e]
  linarith

/-- **Smooth form, distant centres.** -/
theorem smooth_form_far (x y E fa fb fm V d c : ℝ) (hE0 : 0 ≤ E) (_hE1 : E ≤ 1) (hc : 0 ≤ c)
    (hV : -V ≤ fa - fb) (hV0 : 0 ≤ V) (hd : |fm - fb| ≤ d) (hcq : V + E * d ≤ c * (1 - E)) :
    (fb - c) * (x ^ 2 + y ^ 2 + 2 * x * y * E)
      ≤ x ^ 2 * fa + y ^ 2 * fb + 2 * x * y * E * fm := by
  set N : ℝ := x ^ 2 + y ^ 2 + 2 * x * y * E with hN
  have hNq : (1 - E) * (x ^ 2 + y ^ 2) ≤ N := norm_ge x y E hE0
  have hs : 0 ≤ x ^ 2 + y ^ 2 := by positivity
  have hd0 : 0 ≤ d := (abs_nonneg _).trans hd
  have hid : x ^ 2 * fa + y ^ 2 * fb + 2 * x * y * E * fm
      = fb * N + x ^ 2 * (fa - fb) + 2 * x * y * E * (fm - fb) := by
    rw [hN]; ring
  -- x² (fa − fb) ≥ −V (x² + y²)
  have hT1 : -(V * (x ^ 2 + y ^ 2)) ≤ x ^ 2 * (fa - fb) := by
    have m1 := mul_le_mul_of_nonneg_left hV (sq_nonneg x)
    have m2 : 0 ≤ V * y ^ 2 := mul_nonneg hV0 (sq_nonneg y)
    have e : x ^ 2 * -V = -(V * (x ^ 2 + y ^ 2)) + V * y ^ 2 := by ring
    linarith
  -- 2xyE (fm − fb) ≥ −E d (x² + y²)
  have hT2 : -(E * d * (x ^ 2 + y ^ 2)) ≤ 2 * x * y * E * (fm - fb) := by
    have hxy : |2 * x * y| ≤ x ^ 2 + y ^ 2 := by
      rw [abs_le]
      constructor
      · nlinarith [sq_nonneg (x + y)]
      · nlinarith [sq_nonneg (x - y)]
    have habs : |2 * x * y * E * (fm - fb)| ≤ (x ^ 2 + y ^ 2) * (E * d) := by
      calc |2 * x * y * E * (fm - fb)| = |2 * x * y| * (E * |fm - fb|) := by
            rw [show 2 * x * y * E * (fm - fb) = 2 * x * y * (E * (fm - fb)) by ring,
              abs_mul (2 * x * y) (E * (fm - fb)), abs_mul E (fm - fb), abs_of_nonneg hE0]
        _ ≤ (x ^ 2 + y ^ 2) * (E * d) :=
            mul_le_mul hxy (mul_le_mul_of_nonneg_left hd hE0) (by positivity) hs
    have := (abs_le.mp habs).1
    linarith
  have hsum : (V + E * d) * (x ^ 2 + y ^ 2) ≤ c * N := by
    calc (V + E * d) * (x ^ 2 + y ^ 2) ≤ c * (1 - E) * (x ^ 2 + y ^ 2) :=
          mul_le_mul_of_nonneg_right hcq hs
      _ = c * ((1 - E) * (x ^ 2 + y ^ 2)) := by ring
      _ ≤ c * N := mul_le_mul_of_nonneg_left hNq hc
  rw [hid]
  have e : (fb - c) * N = fb * N - c * N := by ring
  have e' : (V + E * d) * (x ^ 2 + y ^ 2) = V * (x ^ 2 + y ^ 2) + E * d * (x ^ 2 + y ^ 2) := by ring
  rw [e]
  linarith

end Topimatic.SmoothForm

