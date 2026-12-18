/- Principal attachment: T16; location: Proof.
Used by the 33 anchors: none (outside the closure of the 33 anchors).
Role: support of T16, attached to its link of the schema path; not a proved step of the path. -/
import Mathlib

/-! Two-translate low range: the algebraic core, with no derivative and no numerical constant.
A real zero `γ` reads the form `G = x g_S(· − m − h) + y g_S(· − m + h)` as
  `G(γ) = e^{−u²/2S²} e^{−h²/2S²} (s cosh θ + d sinh θ)`,  `u = γ − m`, `θ = u h / S²`,
  `s = x + y`, `d = x − y`.
Two real zeros then give, for every `h` (close or distant centres):
  `(c₁ c₂ sinh(θ₂ − θ₁))² · N ≤ T · (G(γ₁)² + G(γ₂)²)`,  `N = x² + y² + 2xyE`,
with `T = (1 − E) Σ c_j² cosh² θ_j + Σ c_j² sinh² θ_j`. This is the finite-step version of the
identity `D₂ = ½ Σ w w′ (γ − γ′)²`: no derivative of `k` in `c` is needed. -/

noncomputable section

namespace Topimatic.LowRange

/-- **Weighted two-point Gram inequality.** For two readings `p_j s + q_j d` and a weight `ω ≥ 0`:
`det² · (s² + ω d²) ≤ (ω Σ p_j² + Σ q_j²) · Σ (p_j s + q_j d)²`. -/
lemma gram_weighted (p₁ q₁ p₂ q₂ s d ω : ℝ) (hω : 0 ≤ ω) :
    (p₁ * q₂ - p₂ * q₁) ^ 2 * (s ^ 2 + ω * d ^ 2)
      ≤ (ω * (p₁ ^ 2 + p₂ ^ 2) + (q₁ ^ 2 + q₂ ^ 2))
          * ((p₁ * s + q₁ * d) ^ 2 + (p₂ * s + q₂ * d) ^ 2) := by
  have e : (ω * (p₁ ^ 2 + p₂ ^ 2) + (q₁ ^ 2 + q₂ ^ 2))
        * ((p₁ * s + q₁ * d) ^ 2 + (p₂ * s + q₂ * d) ^ 2)
      - (p₁ * q₂ - p₂ * q₁) ^ 2 * (s ^ 2 + ω * d ^ 2)
      = ω * ((p₁ ^ 2 + p₂ ^ 2) * s + (p₁ * q₁ + p₂ * q₂) * d) ^ 2
        + ((p₁ * q₁ + p₂ * q₂) * s + (q₁ ^ 2 + q₂ ^ 2) * d) ^ 2 := by ring
  have h : 0 ≤ ω * ((p₁ ^ 2 + p₂ ^ 2) * s + (p₁ * q₁ + p₂ * q₂) * d) ^ 2
      + ((p₁ * q₁ + p₂ * q₂) * s + (q₁ ^ 2 + q₂ ^ 2) * d) ^ 2 := by positivity
  linarith

/-- **Reading at a real point.** -/
lemma transl2_real {S : ℝ} (hS : 0 < S) (m h γ x y : ℝ) :
    x * Real.exp (-((γ - (m + h)) ^ 2) / (2 * S ^ 2))
        + y * Real.exp (-((γ - (m - h)) ^ 2) / (2 * S ^ 2))
      = Real.exp (-((γ - m) ^ 2) / (2 * S ^ 2)) * Real.exp (-(h ^ 2 / S ^ 2) / 2)
          * ((x + y) * Real.cosh ((γ - m) * h / S ^ 2)
            + (x - y) * Real.sinh ((γ - m) * h / S ^ 2)) := by
  have e1 : Real.exp (-((γ - (m + h)) ^ 2) / (2 * S ^ 2))
      = Real.exp (-((γ - m) ^ 2) / (2 * S ^ 2)) * Real.exp (-(h ^ 2 / S ^ 2) / 2)
        * Real.exp ((γ - m) * h / S ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    field_simp
    ring
  have e2 : Real.exp (-((γ - (m - h)) ^ 2) / (2 * S ^ 2))
      = Real.exp (-((γ - m) ^ 2) / (2 * S ^ 2)) * Real.exp (-(h ^ 2 / S ^ 2) / 2)
        * Real.exp (-((γ - m) * h / S ^ 2)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    field_simp
    ring
  rw [e1, e2, Real.cosh_eq, Real.sinh_eq]
  ring

/-- **Two real zeros bound the two-translate form from below**, relative to its norm `N`,
for every `h`. -/
theorem two_zero_lower {S : ℝ} (hS : 0 < S) (m h γ₁ γ₂ x y : ℝ) :
    (Real.exp (-((γ₁ - m) ^ 2) / (2 * S ^ 2)) * Real.exp (-(h ^ 2 / S ^ 2) / 2)
        * (Real.exp (-((γ₂ - m) ^ 2) / (2 * S ^ 2)) * Real.exp (-(h ^ 2 / S ^ 2) / 2))
        * Real.sinh ((γ₂ - m) * h / S ^ 2 - (γ₁ - m) * h / S ^ 2)) ^ 2
        * (x ^ 2 + y ^ 2 + 2 * x * y * Real.exp (-(h ^ 2 / S ^ 2)))
      ≤ ((1 - Real.exp (-(h ^ 2 / S ^ 2)))
            * ((Real.exp (-((γ₁ - m) ^ 2) / (2 * S ^ 2)) * Real.exp (-(h ^ 2 / S ^ 2) / 2)
                  * Real.cosh ((γ₁ - m) * h / S ^ 2)) ^ 2
              + (Real.exp (-((γ₂ - m) ^ 2) / (2 * S ^ 2)) * Real.exp (-(h ^ 2 / S ^ 2) / 2)
                  * Real.cosh ((γ₂ - m) * h / S ^ 2)) ^ 2)
          + ((Real.exp (-((γ₁ - m) ^ 2) / (2 * S ^ 2)) * Real.exp (-(h ^ 2 / S ^ 2) / 2)
                  * Real.sinh ((γ₁ - m) * h / S ^ 2)) ^ 2
              + (Real.exp (-((γ₂ - m) ^ 2) / (2 * S ^ 2)) * Real.exp (-(h ^ 2 / S ^ 2) / 2)
                  * Real.sinh ((γ₂ - m) * h / S ^ 2)) ^ 2))
        * ((x * Real.exp (-((γ₁ - (m + h)) ^ 2) / (2 * S ^ 2))
              + y * Real.exp (-((γ₁ - (m - h)) ^ 2) / (2 * S ^ 2))) ^ 2
          + (x * Real.exp (-((γ₂ - (m + h)) ^ 2) / (2 * S ^ 2))
              + y * Real.exp (-((γ₂ - (m - h)) ^ 2) / (2 * S ^ 2))) ^ 2) := by
  rw [transl2_real hS m h γ₁ x y, transl2_real hS m h γ₂ x y]
  set E : ℝ := Real.exp (-(h ^ 2 / S ^ 2)) with hE
  set c₁ : ℝ := Real.exp (-((γ₁ - m) ^ 2) / (2 * S ^ 2)) * Real.exp (-(h ^ 2 / S ^ 2) / 2) with hc₁
  set c₂ : ℝ := Real.exp (-((γ₂ - m) ^ 2) / (2 * S ^ 2)) * Real.exp (-(h ^ 2 / S ^ 2) / 2) with hc₂
  set θ₁ : ℝ := (γ₁ - m) * h / S ^ 2 with hθ₁
  set θ₂ : ℝ := (γ₂ - m) * h / S ^ 2 with hθ₂
  have hE1 : E ≤ 1 := by
    rw [hE]; apply Real.exp_le_one_iff.mpr
    have : 0 ≤ h ^ 2 / S ^ 2 := by positivity
    linarith
  have hω : 0 ≤ 1 - E := by linarith
  have hg := gram_weighted (c₁ * Real.cosh θ₁) (c₁ * Real.sinh θ₁) (c₂ * Real.cosh θ₂)
    (c₂ * Real.sinh θ₂) (x + y) (x - y) (1 - E) hω
  have hdet : c₁ * Real.cosh θ₁ * (c₂ * Real.sinh θ₂) - c₂ * Real.cosh θ₂ * (c₁ * Real.sinh θ₁)
      = c₁ * c₂ * Real.sinh (θ₂ - θ₁) := by
    rw [Real.sinh_sub]; ring
  rw [hdet] at hg
  have hN : x ^ 2 + y ^ 2 + 2 * x * y * E ≤ (x + y) ^ 2 + (1 - E) * (x - y) ^ 2 := by
    have : 0 ≤ (1 - E) * (x ^ 2 + y ^ 2) := mul_nonneg hω (by positivity)
    nlinarith
  have h1 := mul_le_mul_of_nonneg_left hN (sq_nonneg (c₁ * c₂ * Real.sinh (θ₂ - θ₁)))
  refine h1.trans (hg.trans (le_of_eq ?_))
  ring

/-! ## P: the numerical margin of the double cell (close centres) -/

lemma cosh_sq_le (θ : ℝ) : Real.cosh θ ^ 2 ≤ Real.exp (θ ^ 2) := by
  have h := Real.cosh_le_exp_half_sq θ
  have h0 : 0 ≤ Real.cosh θ := (Real.cosh_pos θ).le
  have e : Real.exp (θ ^ 2 / 2) ^ 2 = Real.exp (θ ^ 2) := by
    rw [pow_two (Real.exp (θ ^ 2 / 2)), ← Real.exp_add]; ring_nf
  rw [← e]
  exact pow_le_pow_left₀ h0 h 2

lemma sinh_sq_le (θ : ℝ) : Real.sinh θ ^ 2 ≤ θ ^ 2 * Real.exp (θ ^ 2) := by
  have hc := cosh_sq_le θ
  have hs : Real.sinh θ ^ 2 = Real.cosh θ ^ 2 - 1 := by rw [Real.cosh_sq]; ring
  have h1 := Real.add_one_le_exp (-(θ ^ 2))
  have hp := Real.exp_pos (θ ^ 2)
  have e : Real.exp (θ ^ 2) * Real.exp (-(θ ^ 2)) = 1 := by rw [← Real.exp_add]; simp
  have h2 : Real.exp (θ ^ 2) * (-(θ ^ 2) + 1) ≤ Real.exp (θ ^ 2) * Real.exp (-(θ ^ 2)) :=
    mul_le_mul_of_nonneg_left h1 hp.le
  rw [hs]
  nlinarith

lemma sq_le_sinh_sq (x : ℝ) : x ^ 2 ≤ Real.sinh x ^ 2 := by
  apply sq_le_sq.mpr
  rw [Real.abs_sinh]
  exact Real.self_le_sinh_iff.mpr (abs_nonneg x)

/-- **The double-cell margin, close centres.** For `0 < h ≤ S` and two real zeros `γ₁, γ₂`,
with `w_j = e^{−(γ_j − m)²/S²}` and separation `(γ₂ − γ₁)²`:
`E · w₁ w₂ · (γ₂ − γ₁)²/S² · N ≤ (2 + ((γ₁ − m)² + (γ₂ − m)²)/S²) · (G(γ₁)² + G(γ₂)²)`.
The factor no longer depends on `h`. -/
theorem two_zero_margin_near {S h : ℝ} (hS : 0 < S) (hh : 0 < h) (hhS : h ≤ S)
    (m γ₁ γ₂ x y : ℝ) :
    Real.exp (-(h ^ 2 / S ^ 2))
        * (Real.exp (-((γ₁ - m) ^ 2) / S ^ 2) * Real.exp (-((γ₂ - m) ^ 2) / S ^ 2))
        * ((γ₂ - γ₁) ^ 2 / S ^ 2)
        * (x ^ 2 + y ^ 2 + 2 * x * y * Real.exp (-(h ^ 2 / S ^ 2)))
      ≤ (2 + ((γ₁ - m) ^ 2 + (γ₂ - m) ^ 2) / S ^ 2)
        * ((x * Real.exp (-((γ₁ - (m + h)) ^ 2) / (2 * S ^ 2))
              + y * Real.exp (-((γ₁ - (m - h)) ^ 2) / (2 * S ^ 2))) ^ 2
          + (x * Real.exp (-((γ₂ - (m + h)) ^ 2) / (2 * S ^ 2))
              + y * Real.exp (-((γ₂ - (m - h)) ^ 2) / (2 * S ^ 2))) ^ 2) := by
  have key := two_zero_lower hS m h γ₁ γ₂ x y
  set E : ℝ := Real.exp (-(h ^ 2 / S ^ 2)) with hE
  set e : ℝ := Real.exp (-(h ^ 2 / S ^ 2) / 2) with he
  set a₁ : ℝ := Real.exp (-((γ₁ - m) ^ 2) / (2 * S ^ 2)) with ha₁
  set a₂ : ℝ := Real.exp (-((γ₂ - m) ^ 2) / (2 * S ^ 2)) with ha₂
  set w₁ : ℝ := Real.exp (-((γ₁ - m) ^ 2) / S ^ 2) with hw₁
  set w₂ : ℝ := Real.exp (-((γ₂ - m) ^ 2) / S ^ 2) with hw₂
  set θ₁ : ℝ := (γ₁ - m) * h / S ^ 2 with hθ₁
  set θ₂ : ℝ := (γ₂ - m) * h / S ^ 2 with hθ₂
  set N : ℝ := x ^ 2 + y ^ 2 + 2 * x * y * E with hN
  set F : ℝ := (x * Real.exp (-((γ₁ - (m + h)) ^ 2) / (2 * S ^ 2))
        + y * Real.exp (-((γ₁ - (m - h)) ^ 2) / (2 * S ^ 2))) ^ 2
      + (x * Real.exp (-((γ₂ - (m + h)) ^ 2) / (2 * S ^ 2))
        + y * Real.exp (-((γ₂ - (m - h)) ^ 2) / (2 * S ^ 2))) ^ 2 with hF
  set t : ℝ := h ^ 2 / S ^ 2 with ht
  set U₁ : ℝ := (γ₁ - m) ^ 2 / S ^ 2 with hU₁
  set U₂ : ℝ := (γ₂ - m) ^ 2 / S ^ 2 with hU₂
  set Δ : ℝ := (γ₂ - γ₁) ^ 2 / S ^ 2 with hΔ
  have ht0 : 0 < t := by rw [ht]; positivity
  have ht1 : t ≤ 1 := by
    rw [ht, div_le_one (by positivity)]
    exact pow_le_pow_left₀ hh.le hhS 2
  have hU₁0 : 0 ≤ U₁ := by rw [hU₁]; positivity
  have hU₂0 : 0 ≤ U₂ := by rw [hU₂]; positivity
  have hΔ0 : 0 ≤ Δ := by rw [hΔ]; positivity
  have hEp : 0 < E := Real.exp_pos _
  have hw₁p : 0 < w₁ := Real.exp_pos _
  have hw₂p : 0 < w₂ := Real.exp_pos _
  have hF0 : 0 ≤ F := by rw [hF]; positivity
  have hE1 : E ≤ 1 := by
    rw [hE]; apply Real.exp_le_one_iff.mpr; linarith
  have hN0 : 0 ≤ N := by
    have e1 : N = (1 + E) / 2 * (x + y) ^ 2 + (1 - E) / 2 * (x - y) ^ 2 := by rw [hN]; ring
    rw [e1]
    have h1 : 0 ≤ (1 + E) / 2 * (x + y) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have h2 : 0 ≤ (1 - E) / 2 * (x - y) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    linarith
  -- squares of the weights
  have hee : e ^ 2 = E := by
    rw [he, hE, pow_two, ← Real.exp_add]; ring_nf
  have haa₁ : a₁ ^ 2 = w₁ := by
    rw [ha₁, hw₁, pow_two, ← Real.exp_add]; congr 1; field_simp; ring
  have haa₂ : a₂ ^ 2 = w₂ := by
    rw [ha₂, hw₂, pow_two, ← Real.exp_add]; congr 1; field_simp; ring
  -- the angles
  have hθ₁sq : θ₁ ^ 2 = U₁ * t := by rw [hθ₁, hU₁, ht]; field_simp
  have hθ₂sq : θ₂ ^ 2 = U₂ * t := by rw [hθ₂, hU₂, ht]; field_simp
  have hΔθ : (θ₂ - θ₁) ^ 2 = Δ * t := by rw [hθ₁, hθ₂, hΔ, ht]; field_simp; ring
  have hwe : ∀ (w U θ : ℝ), w = Real.exp (-U) → θ ^ 2 ≤ U → w * Real.exp (θ ^ 2) ≤ 1 := by
    intro w U θ hw hθ
    rw [hw, ← Real.exp_add]
    apply Real.exp_le_one_iff.mpr; linarith
  have hw₁U : w₁ = Real.exp (-U₁) := by rw [hw₁, hU₁, neg_div]
  have hw₂U : w₂ = Real.exp (-U₂) := by rw [hw₂, hU₂, neg_div]
  have hθ₁U : θ₁ ^ 2 ≤ U₁ := by rw [hθ₁sq]; exact mul_le_of_le_one_right hU₁0 ht1
  have hθ₂U : θ₂ ^ 2 ≤ U₂ := by rw [hθ₂sq]; exact mul_le_of_le_one_right hU₂0 ht1
  have hwe₁ := hwe w₁ U₁ θ₁ hw₁U hθ₁U
  have hwe₂ := hwe w₂ U₂ θ₂ hw₂U hθ₂U
  -- the four terms of T
  have hcosh : ∀ (a w θ : ℝ), a ^ 2 = w → 0 < w → w * Real.exp (θ ^ 2) ≤ 1 →
      (a * e * Real.cosh θ) ^ 2 ≤ E := by
    intro a w θ haw hw hle
    have h1 : (a * e * Real.cosh θ) ^ 2 = E * (w * Real.cosh θ ^ 2) := by
      rw [← haw, ← hee]; ring
    rw [h1]
    have h2 : w * Real.cosh θ ^ 2 ≤ w * Real.exp (θ ^ 2) :=
      mul_le_mul_of_nonneg_left (cosh_sq_le θ) hw.le
    have h3 := mul_le_mul_of_nonneg_left (h2.trans hle) hEp.le
    linarith
  have hsinh : ∀ (a w θ : ℝ), a ^ 2 = w → 0 < w → w * Real.exp (θ ^ 2) ≤ 1 →
      (a * e * Real.sinh θ) ^ 2 ≤ E * θ ^ 2 := by
    intro a w θ haw hw hle
    have h1 : (a * e * Real.sinh θ) ^ 2 = E * (w * Real.sinh θ ^ 2) := by
      rw [← haw, ← hee]; ring
    rw [h1]
    have h2 : w * Real.sinh θ ^ 2 ≤ w * (θ ^ 2 * Real.exp (θ ^ 2)) :=
      mul_le_mul_of_nonneg_left (sinh_sq_le θ) hw.le
    have h3 : w * (θ ^ 2 * Real.exp (θ ^ 2)) ≤ θ ^ 2 := by
      have := mul_le_mul_of_nonneg_left hle (sq_nonneg θ)
      linarith
    exact mul_le_mul_of_nonneg_left (h2.trans h3) hEp.le
  have c1 := hcosh a₁ w₁ θ₁ haa₁ hw₁p hwe₁
  have c2 := hcosh a₂ w₂ θ₂ haa₂ hw₂p hwe₂
  have s1 := hsinh a₁ w₁ θ₁ haa₁ hw₁p hwe₁
  have s2 := hsinh a₂ w₂ θ₂ haa₂ hw₂p hwe₂
  rw [hθ₁sq] at s1
  rw [hθ₂sq] at s2
  have hq0 : 0 ≤ 1 - E := by linarith
  have hqt : 1 - E ≤ t := by
    have := Real.add_one_le_exp (-t)
    rw [hE]; linarith
  have hT : (1 - E) * ((a₁ * e * Real.cosh θ₁) ^ 2 + (a₂ * e * Real.cosh θ₂) ^ 2)
        + ((a₁ * e * Real.sinh θ₁) ^ 2 + (a₂ * e * Real.sinh θ₂) ^ 2)
      ≤ E * t * (2 + (U₁ + U₂)) := by
    have h1 : (1 - E) * ((a₁ * e * Real.cosh θ₁) ^ 2 + (a₂ * e * Real.cosh θ₂) ^ 2)
        ≤ t * (E + E) :=
      mul_le_mul hqt (by linarith) (by positivity) ht0.le
    have e3 : E * t * (2 + (U₁ + U₂)) = t * (E + E) + E * (U₁ * t) + E * (U₂ * t) := by ring
    rw [e3]
    linarith
  -- the determinant
  have hdet : E * t * (E * (w₁ * w₂) * Δ)
      ≤ (a₁ * e * (a₂ * e) * Real.sinh (θ₂ - θ₁)) ^ 2 := by
    have h1 : (a₁ * e * (a₂ * e) * Real.sinh (θ₂ - θ₁)) ^ 2
        = E ^ 2 * (w₁ * w₂) * Real.sinh (θ₂ - θ₁) ^ 2 := by
      rw [← haa₁, ← haa₂, ← hee]; ring
    rw [h1]
    have h2 := sq_le_sinh_sq (θ₂ - θ₁)
    rw [hΔθ] at h2
    have h3 : 0 ≤ E ^ 2 * (w₁ * w₂) := by positivity
    have h4 := mul_le_mul_of_nonneg_left h2 h3
    have e2 : E * t * (E * (w₁ * w₂) * Δ) = E ^ 2 * (w₁ * w₂) * (Δ * t) := by ring
    rw [e2]
    exact h4
  -- assembly
  have hK : (2 + ((γ₁ - m) ^ 2 + (γ₂ - m) ^ 2) / S ^ 2) = 2 + (U₁ + U₂) := by
    rw [hU₁, hU₂, add_div]
  rw [hK]
  have chain : E * t * (E * (w₁ * w₂) * Δ * N) ≤ E * t * ((2 + (U₁ + U₂)) * F) := by
    calc E * t * (E * (w₁ * w₂) * Δ * N) = E * t * (E * (w₁ * w₂) * Δ) * N := by ring
      _ ≤ (a₁ * e * (a₂ * e) * Real.sinh (θ₂ - θ₁)) ^ 2 * N :=
          mul_le_mul_of_nonneg_right hdet hN0
      _ ≤ ((1 - E) * ((a₁ * e * Real.cosh θ₁) ^ 2 + (a₂ * e * Real.cosh θ₂) ^ 2)
            + ((a₁ * e * Real.sinh θ₁) ^ 2 + (a₂ * e * Real.sinh θ₂) ^ 2)) * F := key
      _ ≤ E * t * (2 + (U₁ + U₂)) * F := mul_le_mul_of_nonneg_right hT hF0
      _ = E * t * ((2 + (U₁ + U₂)) * F) := by ring
  exact le_of_mul_le_mul_left chain (mul_pos hEp ht0)

end Topimatic.LowRange

