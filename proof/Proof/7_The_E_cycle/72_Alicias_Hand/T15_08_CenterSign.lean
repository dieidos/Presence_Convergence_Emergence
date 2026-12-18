/- Principal attachment: T15; location: Proof.
Used by the 33 anchors: none; support of T15, imported by its link T15_24_Link (not a proved step of the path). -/
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_02_MirrorReflection

/-!
# The centre lemma, without a measure: the sign of the side

`sideIm S t δ a = M(a+t) sin((a+t)δ/S²) + M(a−t) sin((a−t)δ/S²)`, `M(u) = e^{(δ²−u²)/2S²}`.
With `θ = tδ/S²`, `φ = aδ/S²`, `p = at/S²`:

`sideIm = 2 e^{(δ² − a² − t²)/2S²} (cosh p · sin φ · cos θ − sinh p · cos φ · sin θ)`.

* **The sign is that of `a`** for `0 < |a| < πS²/(2δ)`, as soon as `0 < θ < π/2` and `t sin θ ≤ δ cos θ`,
  i.e. `θ ≤ χ`, `χ = arctan(δ/t)`. The case `θ = χ` is included: the third order decides.
* **It fails for `θ > χ`:** the slope at `a = 0` is negative, and so is the side just to the right.

No `sorry`, no `axiom`.
-/

open Real Filter Topology Topimatic.PairBridge

noncomputable section

namespace Topimatic.CentreSign

/-- `sinh p < p cosh p` for `p > 0`, that is `tanh p < p`. -/
lemma sinh_lt_mul_cosh {p : ℝ} (hp : 0 < p) : Real.sinh p < p * Real.cosh p := by
  set h : ℝ → ℝ := fun x => x * Real.cosh x - Real.sinh x with hh
  have hd : ∀ x, HasDerivAt h (x * Real.sinh x) x := by
    intro x
    have := ((hasDerivAt_id x).mul (Real.hasDerivAt_cosh x)).sub (Real.hasDerivAt_sinh x)
    convert this using 1
    simp
  have hmono : StrictMonoOn h (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ ?_
    · exact (continuous_id.mul Real.continuous_cosh |>.sub Real.continuous_sinh).continuousOn
    · intro x hx
      rw [interior_Ici] at hx
      rw [(hd x).deriv]
      exact mul_pos hx (Real.sinh_pos_iff.mpr hx)
  have := hmono (Set.self_mem_Ici) (Set.mem_Ici.mpr hp.le) hp
  simp only [hh, zero_mul, Real.sinh_zero, sub_zero] at this
  linarith

/-- **The factorisation of the side.** -/
lemma sideIm_eq (S t δ a : ℝ) (hS : S ≠ 0) :
    sideIm S t δ a = 2 * Real.exp ((δ ^ 2 - a ^ 2 - t ^ 2) / (2 * S ^ 2))
      * (Real.cosh (a * t / S ^ 2) * Real.sin (a * δ / S ^ 2) * Real.cos (t * δ / S ^ 2)
        - Real.sinh (a * t / S ^ 2) * Real.cos (a * δ / S ^ 2) * Real.sin (t * δ / S ^ 2)) := by
  have hS2 : S ^ 2 ≠ 0 := pow_ne_zero 2 hS
  set K := (δ ^ 2 - a ^ 2 - t ^ 2) / (2 * S ^ 2) with hK
  set p := a * t / S ^ 2 with hp
  have e1 : (δ ^ 2 - (a + t) ^ 2) / (2 * S ^ 2) = K + -p := by
    simp only [hK, hp]; field_simp; ring
  have e2 : (δ ^ 2 - (a - t) ^ 2) / (2 * S ^ 2) = K + p := by
    simp only [hK, hp]; field_simp; ring
  have e3 : (a + t) * δ / S ^ 2 = a * δ / S ^ 2 + t * δ / S ^ 2 := by ring
  have e4 : (a - t) * δ / S ^ 2 = a * δ / S ^ 2 - t * δ / S ^ 2 := by ring
  unfold sideIm
  rw [e1, e2, e3, e4, Real.exp_add, Real.exp_add, Real.sin_add, Real.sin_sub, Real.cosh_eq,
    Real.sinh_eq]
  ring

lemma sideIm_odd (S t δ a : ℝ) : sideIm S t δ (-a) = -sideIm S t δ a := by
  unfold sideIm
  have e1 : (-a + t) = -(a - t) := by ring
  have e2 : (-a - t) = -(a + t) := by ring
  rw [e1, e2, neg_sq, neg_sq, neg_mul, neg_div, neg_mul, neg_div, Real.sin_neg, Real.sin_neg]
  ring

/-- **The centre lemma, right side.** -/
theorem sideIm_pos (S t δ a : ℝ) (hS : S ≠ 0) (ht : 0 < t) (hδ : 0 < δ)
    (hθ : t * δ / S ^ 2 < π / 2) (hχ : t * Real.sin (t * δ / S ^ 2) ≤ δ * Real.cos (t * δ / S ^ 2))
    (ha : 0 < a) (haφ : a * δ / S ^ 2 < π / 2) : 0 < sideIm S t δ a := by
  have hS2 : 0 < S ^ 2 := by positivity
  set θ := t * δ / S ^ 2 with hθdef
  set φ := a * δ / S ^ 2 with hφdef
  set p := a * t / S ^ 2 with hpdef
  have hθ0 : 0 < θ := by positivity
  have hφ0 : 0 < φ := by positivity
  have hp0 : 0 < p := by positivity
  have hcθ : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ⟩
  have hsθ : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])
  have hcφ : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], haφ⟩
  have hch : 0 < Real.cosh p := Real.cosh_pos p
  -- `sin φ > φ cos φ` and `sinh p < p cosh p`
  have hsφ : φ * Real.cos φ < Real.sin φ := by
    have h := Real.lt_tan hφ0 haφ
    rw [Real.tan_eq_sin_div_cos, lt_div_iff₀ hcφ] at h
    exact h
  have hsh := sinh_lt_mul_cosh hp0
  -- the bracket
  have hlin : p * Real.sin θ ≤ φ * Real.cos θ := by
    have e1 : p * Real.sin θ = a / S ^ 2 * (t * Real.sin θ) := by simp only [hpdef]; ring
    have e2 : φ * Real.cos θ = a / S ^ 2 * (δ * Real.cos θ) := by simp only [hφdef]; ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left hχ (by positivity)
  have hA : Real.cosh p * (φ * Real.cos φ) * Real.cos θ < Real.cosh p * Real.sin φ * Real.cos θ := by
    have := mul_lt_mul_of_pos_left hsφ hch
    exact mul_lt_mul_of_pos_right this hcθ
  have hB : Real.sinh p * Real.cos φ * Real.sin θ < p * Real.cosh p * Real.cos φ * Real.sin θ := by
    have := mul_lt_mul_of_pos_right hsh hcφ
    exact mul_lt_mul_of_pos_right this hsθ
  have hC : Real.cosh p * Real.cos φ * (p * Real.sin θ) ≤ Real.cosh p * Real.cos φ * (φ * Real.cos θ) :=
    mul_le_mul_of_nonneg_left hlin (by positivity)
  have hbr : 0 < Real.cosh p * Real.sin φ * Real.cos θ - Real.sinh p * Real.cos φ * Real.sin θ := by
    nlinarith
  rw [sideIm_eq S t δ a hS]
  positivity

/-- **The centre lemma, without a measure.** For `θ ≤ χ` in the range of the Hand, the side has the
sign of the offset, on `0 < |a| < πS²/(2δ)`, which contains `0 < |a| < πS²/(4δ)`. -/
theorem centre_sign (S t δ a : ℝ) (hS : S ≠ 0) (ht : 0 < t) (hδ : 0 < δ)
    (hθ : t * δ / S ^ 2 < π / 2) (hχ : t * Real.sin (t * δ / S ^ 2) ≤ δ * Real.cos (t * δ / S ^ 2))
    (ha : a ≠ 0) (haφ : |a| * δ / S ^ 2 < π / 2) :
    SignType.sign (sideIm S t δ a) = SignType.sign a := by
  rcases lt_or_gt_of_ne ha with hneg | hpos
  · have hpos' : 0 < -a := by linarith
    have hr : -a * δ / S ^ 2 < π / 2 := by rwa [abs_of_neg hneg] at haφ
    have h := sideIm_pos S t δ (-a) hS ht hδ hθ hχ hpos' hr
    rw [sideIm_odd] at h
    rw [sign_neg hneg, sign_neg (by linarith)]
  · have hr : a * δ / S ^ 2 < π / 2 := by rwa [abs_of_pos hpos] at haφ
    have h := sideIm_pos S t δ a hS ht hδ hθ hχ hpos hr
    rw [sign_pos hpos, sign_pos h]

/-- **Beyond `χ`, the lemma fails:** if `t sin θ > δ cos θ`, the side is negative just to the right of
the centre. -/
theorem centre_sign_fails (S t δ : ℝ) (hS : S ≠ 0)
    (hχ : δ * Real.cos (t * δ / S ^ 2) < t * Real.sin (t * δ / S ^ 2)) :
    ∃ ε > 0, ∀ a, 0 < a → a < ε → sideIm S t δ a < 0 := by
  have hS2 : 0 < S ^ 2 := by positivity
  set D := 2 * Real.exp ((δ ^ 2 - t ^ 2) / (2 * S ^ 2)) / S ^ 2
    * (δ * Real.cos (t * δ / S ^ 2) - t * Real.sin (t * δ / S ^ 2)) with hD
  have hD0 : D < 0 := by
    have h1 : 0 < 2 * Real.exp ((δ ^ 2 - t ^ 2) / (2 * S ^ 2)) / S ^ 2 := by positivity
    exact mul_neg_of_pos_of_neg h1 (by linarith)
  have hder := hasDerivAt_sideIm S t δ hS
  have hlim := hder.tendsto_slope_zero_right
  have hev := hlim.eventually (gt_mem_nhds hD0)
  rw [Filter.Eventually, mem_nhdsGT_iff_exists_Ioo_subset] at hev
  obtain ⟨ε, hε, hsub⟩ := hev
  refine ⟨ε, hε, fun a ha hae => ?_⟩
  have h := hsub ⟨ha, hae⟩
  simp only [Set.mem_setOf_eq, zero_add, sideIm_zero, sub_zero, smul_eq_mul] at h
  have := mul_neg_of_pos_of_neg ha h
  rwa [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul] at this

end Topimatic.CentreSign

