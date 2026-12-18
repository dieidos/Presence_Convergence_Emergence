/- Principal attachment: T15; location: Proof.
Used by the 33 anchors: none; support of T15, imported by its link T15_24_Link (not a proved step of the path). -/
import Mathlib

/-!
# The slope of clause (a) in height (T5)

The margin of clause (a) does not decrease in the height under the slope condition.
Real analysis only: no zero enters. No `sorry`, no `axiom`.
-/

noncomputable section

namespace Topimatic.HandSlope

/-! ## The slope in height -/

/-- The fine bracket at `x' = c − κS`. -/
def mF (aP e x' : ℝ) : ℝ :=
  Real.log (x' / (2 * Real.pi)) - 1 / x' - (Real.log (x' / 2) - 1 / x' + aP + 1) * e

/-- Trudgian's `E`. -/
def eT (a b e₀ T : ℝ) : ℝ := a * Real.log T + b * Real.log (Real.log T) + e₀

/-- The density of the count. -/
def dT (T : ℝ) : ℝ := (Real.log T - Real.log (2 * Real.pi)) / (2 * Real.pi) + 1 / T

/-- The margin of clause (a) at height `x`: bracket, poles, pair, count and far tail. `w₀ = t + κS`,
`w = t + Y`. `e₁`, `e₂` are the two weights at `g ∓ t`; the far tail is `Rc log(2(x + t)) + R₀`. -/
def marginAt (q e aP a b e₀ S t w₀ w e₁ e₂ Rc R₀ B U x : ℝ) : ℝ :=
  q * (mF aP e (x - w₀) - 2 * B) - 2 * Real.exp ((1 / 4 - (x - t) ^ 2) / S ^ 2) - U
    - (2 * eT a b e₀ (x + w) + 1) * e₁ - dT (x + w) * e₂ - (Rc * Real.log (2 * (x + t)) + R₀)

lemma log_diff_le (x T w : ℝ) (hT : 0 < T) (hx : T ≤ x) (hw : 0 ≤ w) :
    Real.log (x + w) - Real.log (T + w) ≤ Real.log x - Real.log T := by
  have hx0 : 0 < x := by linarith
  have hTw : 0 < T + w := by linarith
  rw [← Real.log_div (by linarith) hTw.ne', ← Real.log_div hx0.ne' hT.ne']
  apply Real.log_le_log (by positivity)
  rw [div_le_div_iff₀ hTw hT]
  nlinarith

lemma log_diff_ge (x T w : ℝ) (hTw : 0 < T - w) (hx : T ≤ x) (hw : 0 ≤ w) :
    Real.log x - Real.log T ≤ Real.log (x - w) - Real.log (T - w) := by
  have hT : 0 < T := by linarith
  have hx0 : 0 < x := by linarith
  have hxw : 0 < x - w := by linarith
  rw [← Real.log_div hx0.ne' hT.ne', ← Real.log_div hxw.ne' hTw.ne']
  apply Real.log_le_log (by positivity)
  rw [div_le_div_iff₀ hT hTw]
  nlinarith

/-- **The slope condition.** Under
`2(a + b/log T)e₁ + e₂/2π + Rc ≤ q(1 − e)`, the margin of clause (a) does not decrease in the height:
a positive margin at `T` is positive at every `x ≥ T`. -/
theorem margin_mono (q e aP a b e₀ S t w₀ w e₁ e₂ Rc R₀ B U T x : ℝ) (hS : 0 < S)
    (hq : 0 ≤ q) (he : e < 1) (ha : 0 ≤ a) (hb : 0 ≤ b) (he₁ : 0 ≤ e₁) (he₂ : 0 ≤ e₂) (hRc : 0 ≤ Rc)
    (ht : 0 ≤ t) (hw₀ : 0 ≤ w₀) (hw : 0 ≤ w) (hT1 : 1 < T) (hTt : t ≤ T) (hTw : 0 < T - w₀) (hx : T ≤ x)
    (hslope : 2 * (a + b / Real.log T) * e₁ + e₂ / (2 * Real.pi) + Rc ≤ q * (1 - e)) :
    marginAt q e aP a b e₀ S t w₀ w e₁ e₂ Rc R₀ B U T
      ≤ marginAt q e aP a b e₀ S t w₀ w e₁ e₂ Rc R₀ B U x := by
  have hT0 : 0 < T := by linarith
  have hx0 : 0 < x := by linarith
  have hlogT : 0 < Real.log T := Real.log_pos hT1
  have hS2 : 0 < S ^ 2 := by positivity
  set Δ := Real.log x - Real.log T with hΔ
  have hΔ0 : 0 ≤ Δ := by
    have := Real.log_le_log hT0 hx
    rw [hΔ]; linarith
  -- the bracket
  have hxw₀ : 0 < x - w₀ := by linarith
  have hd1 := log_diff_ge x T w₀ hTw hx hw₀
  have hF : (1 - e) * Δ ≤ mF aP e (x - w₀) - mF aP e (T - w₀) := by
    have e1 : ∀ y, 0 < y → mF aP e y = (1 - e) * (Real.log y - 1 / y)
        - Real.log (2 * Real.pi) + e * Real.log 2 - e * (aP + 1) := by
      intro y hy
      unfold mF
      rw [Real.log_div hy.ne' (by positivity), Real.log_div hy.ne' (by norm_num)]
      ring
    rw [e1 _ hxw₀, e1 _ hTw]
    have h1e : 0 < 1 - e := by linarith
    have hinv : 1 / (x - w₀) ≤ 1 / (T - w₀) := one_div_le_one_div_of_le hTw (by linarith)
    have : (1 - e) * Δ ≤ (1 - e) * ((Real.log (x - w₀) - 1 / (x - w₀)) - (Real.log (T - w₀) - 1 / (T - w₀))) :=
      mul_le_mul_of_nonneg_left (by linarith) h1e.le
    linarith
  -- the poles
  have hP : Real.exp ((1 / 4 - (x - t) ^ 2) / S ^ 2) ≤ Real.exp ((1 / 4 - (T - t) ^ 2) / S ^ 2) := by
    apply Real.exp_le_exp.mpr
    apply div_le_div_of_nonneg_right _ hS2.le
    have : (T - t) ^ 2 ≤ (x - t) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    linarith
  -- the count
  have hTw' : 1 < T + w := by linarith
  have hd2 := log_diff_le x T w hT0 hx hw
  set Δ2 := Real.log (x + w) - Real.log (T + w) with hΔ2
  have hΔ20 : 0 ≤ Δ2 := by
    have := Real.log_le_log (by linarith : 0 < T + w) (by linarith : T + w ≤ x + w)
    rw [hΔ2]; linarith
  have hlogTw : Real.log T ≤ Real.log (T + w) := Real.log_le_log hT0 (by linarith)
  have hlogTw0 : 0 < Real.log (T + w) := by linarith
  have hloglog : Real.log (Real.log (x + w)) - Real.log (Real.log (T + w)) ≤ Δ / Real.log T := by
    have hxw : 0 < Real.log (x + w) := Real.log_pos (by linarith)
    have h1 := Real.log_le_sub_one_of_pos (div_pos hxw hlogTw0)
    rw [Real.log_div hxw.ne' hlogTw0.ne'] at h1
    have h2 : Real.log (x + w) / Real.log (T + w) - 1 = Δ2 / Real.log (T + w) := by
      rw [hΔ2]; field_simp
    have h3 : Δ2 / Real.log (T + w) ≤ Δ2 / Real.log T :=
      div_le_div_of_nonneg_left hΔ20 hlogT hlogTw
    have h4 : Δ2 / Real.log T ≤ Δ / Real.log T := div_le_div_of_nonneg_right hd2 hlogT.le
    linarith
  have hE : eT a b e₀ (x + w) - eT a b e₀ (T + w) ≤ (a + b / Real.log T) * Δ := by
    unfold eT
    have h1 : a * (Real.log (x + w) - Real.log (T + w)) ≤ a * Δ :=
      mul_le_mul_of_nonneg_left hd2 ha
    have h2 := mul_le_mul_of_nonneg_left hloglog hb
    have e2 : b * (Δ / Real.log T) = b / Real.log T * Δ := by ring
    have e3 : (a + b / Real.log T) * Δ = a * Δ + b / Real.log T * Δ := by ring
    rw [e3]
    rw [e2] at h2
    linarith
  have hD : dT (x + w) - dT (T + w) ≤ Δ / (2 * Real.pi) := by
    unfold dT
    have hinv : 1 / (x + w) ≤ 1 / (T + w) := one_div_le_one_div_of_le (by linarith) (by linarith)
    have hπ : 0 < 2 * Real.pi := by positivity
    have : (Real.log (x + w) - Real.log (2 * Real.pi)) / (2 * Real.pi)
        - (Real.log (T + w) - Real.log (2 * Real.pi)) / (2 * Real.pi) = Δ2 / (2 * Real.pi) := by
      rw [hΔ2]; ring
    have h2 : Δ2 / (2 * Real.pi) ≤ Δ / (2 * Real.pi) := div_le_div_of_nonneg_right hd2 hπ.le
    linarith
  -- the far tail
  have hR : Real.log (2 * (x + t)) - Real.log (2 * (T + t)) ≤ Δ := by
    have hTt0 : 0 < T + t := by linarith
    rw [Real.log_mul (by norm_num) (by linarith), Real.log_mul (by norm_num) hTt0.ne']
    have := log_diff_le x T t hT0 hx ht
    linarith
  -- assembling
  have a1 : q * ((1 - e) * Δ) ≤ q * (mF aP e (x - w₀) - mF aP e (T - w₀)) :=
    mul_le_mul_of_nonneg_left hF hq
  have a2 := mul_le_mul_of_nonneg_right hE he₁
  have a3 := mul_le_mul_of_nonneg_right hD he₂
  have a4 := mul_le_mul_of_nonneg_left hR hRc
  have a5 := mul_le_mul_of_nonneg_right hslope hΔ0
  unfold marginAt
  have e3 : (a + b / Real.log T) * Δ * e₁ * 2 = 2 * (a + b / Real.log T) * e₁ * Δ := by ring
  have e4 : Δ / (2 * Real.pi) * e₂ = e₂ / (2 * Real.pi) * Δ := by ring
  have e5 : (2 * (a + b / Real.log T) * e₁ + e₂ / (2 * Real.pi) + Rc) * Δ
      = 2 * (a + b / Real.log T) * e₁ * Δ + e₂ / (2 * Real.pi) * Δ + Rc * Δ := by ring
  have e6 : q * (1 - e) * Δ = q * ((1 - e) * Δ) := by ring
  rw [e5, e6] at a5
  have b1 : q * (mF aP e (x - w₀) - mF aP e (T - w₀)) = q * mF aP e (x - w₀) - q * mF aP e (T - w₀) := by ring
  have b2 : (eT a b e₀ (x + w) - eT a b e₀ (T + w)) * e₁ = eT a b e₀ (x + w) * e₁ - eT a b e₀ (T + w) * e₁ := by ring
  have b3 : (dT (x + w) - dT (T + w)) * e₂ = dT (x + w) * e₂ - dT (T + w) * e₂ := by ring
  have b4 : Rc * (Real.log (2 * (x + t)) - Real.log (2 * (T + t)))
      = Rc * Real.log (2 * (x + t)) - Rc * Real.log (2 * (T + t)) := by ring
  rw [b1] at a1
  rw [b2] at a2
  rw [b3, e4] at a3
  rw [b4] at a4
  have g1 : q * (mF aP e (x - w₀) - 2 * B) = q * mF aP e (x - w₀) - q * (2 * B) := by ring
  have g2 : q * (mF aP e (T - w₀) - 2 * B) = q * mF aP e (T - w₀) - q * (2 * B) := by ring
  have g3 : (2 * eT a b e₀ (x + w) + 1) * e₁ = 2 * (eT a b e₀ (x + w) * e₁) + e₁ := by ring
  have g4 : (2 * eT a b e₀ (T + w) + 1) * e₁ = 2 * (eT a b e₀ (T + w) * e₁) + e₁ := by ring
  rw [g1, g2, g3, g4]
  linarith

end Topimatic.HandSlope

