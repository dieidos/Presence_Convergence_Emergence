/- Principal attachment: T13; location: Proof.
Used by the 33 anchors: none; support of T13, imported by its link T13_08_Link (not a proved step of the path). -/
import Mathlib

/-!
# The moments of a pair (R6, after Corollary N′)

In the variable `u = c − x₁`, the pair `x₁ ± iδ` contributes to `k_S(x₁ + u)` the sum
`pairK S δ u = e^{−(u + iδ)²/S²} + e^{−(u − iδ)²/S²} = 2 e^{(δ² − u²)/S²} cos(2uδ/S²)`.

* `pair_mass`: `∫ pairK = 2√π S`, for every `δ`;
* `pair_second`: `∫ u² pairK = 2√π S (S²/2 − δ²)`;
* `double_second`: a double zero of the line at `x₁` gives `2√π S · S²/2`;
* `pair_ne_double`: the two second moments differ as soon as `δ ≠ 0`.

The second moment comes from integration by parts: `∫ (u + ic)² F = (1/2β) ∫ F` and `∫ (u + ic) F = 0`,
`F = e^{−β (u + ic)²}`. Only Mathlib is imported. No `sorry`, no `axiom`.
-/

open Complex MeasureTheory

namespace Topimatic.Moments

/-- `x ↦ e^{−β (x + i c)²}`. -/
noncomputable def F (β c : ℝ) (x : ℝ) : ℂ := cexp (-(β : ℂ) * ((x : ℂ) + (c : ℂ) * I) ^ 2)

/-- `x ↦ x + i c`. -/
noncomputable def w (c : ℝ) (x : ℝ) : ℂ := (x : ℂ) + (c : ℂ) * I

lemma norm_F (β c x : ℝ) : ‖F β c x‖ = Real.exp (β * c ^ 2) * Real.exp (-β * x ^ 2) := by
  rw [F, GaussianFourier.norm_cexp_neg_mul_sq_add_mul_I, ← Real.exp_add]
  congr 1
  simp only [ofReal_re, ofReal_im]
  ring

lemma integrable_w_pow (β c : ℝ) (hβ : 0 < β) (k : ℕ) (hk : k ≤ 2) :
    Integrable (fun x : ℝ => w c x ^ k * F β c x) := by
  have h1 : Integrable (fun x : ℝ => Real.exp (-β * x ^ 2)) := integrable_exp_neg_mul_sq hβ
  have h2 : Integrable (fun x : ℝ => x ^ 2 * Real.exp (-β * x ^ 2)) := by
    simpa using integrable_rpow_mul_exp_neg_mul_sq hβ (s := 2) (by norm_num)
  have hg : Integrable (fun x : ℝ => Real.exp (β * c ^ 2) *
      ((1 + c ^ 2) * Real.exp (-β * x ^ 2) + x ^ 2 * Real.exp (-β * x ^ 2))) :=
    ((h1.const_mul (1 + c ^ 2)).add h2).const_mul _
  have hc : Continuous (fun x : ℝ => w c x ^ k * F β c x) := by
    unfold w F; fun_prop
  refine hg.mono' hc.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  rw [norm_mul, norm_pow, norm_F]
  have hw : ‖w c x‖ ^ 2 = x ^ 2 + c ^ 2 := by
    rw [w, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp
    ring
  have hwk : ‖w c x‖ ^ k ≤ 1 + c ^ 2 + x ^ 2 := by
    interval_cases k
    · rw [pow_zero]; nlinarith [sq_nonneg c, sq_nonneg x]
    · rw [pow_one]; nlinarith [hw, sq_nonneg (‖w c x‖ - 1)]
    · rw [hw]; nlinarith [sq_nonneg c]
  have he := Real.exp_pos (β * c ^ 2)
  have he2 := Real.exp_pos (-β * x ^ 2)
  calc ‖w c x‖ ^ k * (Real.exp (β * c ^ 2) * Real.exp (-β * x ^ 2))
      ≤ (1 + c ^ 2 + x ^ 2) * (Real.exp (β * c ^ 2) * Real.exp (-β * x ^ 2)) :=
        mul_le_mul_of_nonneg_right hwk (by positivity)
    _ = Real.exp (β * c ^ 2) *
          ((1 + c ^ 2) * Real.exp (-β * x ^ 2) + x ^ 2 * Real.exp (-β * x ^ 2)) := by ring

lemma hasDerivAt_w (c x : ℝ) : HasDerivAt (w c) 1 x := by
  unfold w
  simpa using (hasDerivAt_id x).ofReal_comp.add_const ((c : ℂ) * I)

lemma hasDerivAt_F (β c x : ℝ) :
    HasDerivAt (F β c) (-2 * (β : ℂ) * (w c x * F β c x)) x := by
  have h2 := (((hasDerivAt_w c x).pow 2).const_mul (-(β : ℂ))).cexp
  unfold F
  unfold w at h2 ⊢
  convert h2 using 1
  norm_num
  ring

lemma integrable_F (β c : ℝ) (hβ : 0 < β) : Integrable (F β c) := by
  simpa using integrable_w_pow β c hβ 0 (by norm_num)

lemma integrable_wF (β c : ℝ) (hβ : 0 < β) : Integrable (fun x => w c x * F β c x) := by
  simpa using integrable_w_pow β c hβ 1 (by norm_num)

/-- `∫ (x + ic) e^{−β (x + ic)²} dx = 0`. -/
lemma integral_wF (β c : ℝ) (hβ : 0 < β) : ∫ x : ℝ, w c x * F β c x = 0 := by
  have hD : Integrable (fun x => -2 * (β : ℂ) * (w c x * F β c x)) :=
    (integrable_wF β c hβ).const_mul _
  have h0 := integral_eq_zero_of_hasDerivAt_of_integrable (fun x => hasDerivAt_F β c x) hD
    (integrable_F β c hβ)
  have m : ∫ x : ℝ, -2 * (β : ℂ) * (w c x * F β c x)
      = -2 * (β : ℂ) * ∫ x : ℝ, w c x * F β c x := integral_const_mul _ _
  rw [m] at h0
  have hb : (-2 * (β : ℂ)) ≠ 0 := mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr hβ.ne')
  exact (mul_eq_zero.mp h0).resolve_left hb

/-- `∫ (x + ic)² e^{−β (x + ic)²} dx = (1/2β) ∫ e^{−β (x + ic)²} dx`, by parts. -/
lemma integral_w2F (β c : ℝ) (hβ : 0 < β) :
    ∫ x : ℝ, w c x ^ 2 * F β c x = (1 / (2 * (β : ℂ))) * ∫ x : ℝ, F β c x := by
  have hG : ∀ x, HasDerivAt (fun y => w c y * F β c y)
      (F β c x - 2 * (β : ℂ) * (w c x ^ 2 * F β c x)) x := by
    intro x
    have := (hasDerivAt_w c x).mul (hasDerivAt_F β c x)
    convert this using 1
    ring
  have i0 := integrable_F β c hβ
  have i2 := integrable_w_pow β c hβ 2 le_rfl
  have hD : Integrable (fun x => F β c x - 2 * (β : ℂ) * (w c x ^ 2 * F β c x)) :=
    i0.sub (i2.const_mul _)
  have h0 := integral_eq_zero_of_hasDerivAt_of_integrable hG hD (integrable_wF β c hβ)
  rw [integral_sub i0 (i2.const_mul _)] at h0
  have m : ∫ x : ℝ, 2 * (β : ℂ) * (w c x ^ 2 * F β c x)
      = 2 * (β : ℂ) * ∫ x : ℝ, w c x ^ 2 * F β c x := integral_const_mul _ _
  rw [m] at h0
  have hb : (2 * (β : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr hβ.ne')
  have e : ∫ x : ℝ, F β c x = 2 * (β : ℂ) * ∫ x : ℝ, w c x ^ 2 * F β c x := by
    linear_combination h0
  rw [e, ← mul_assoc, one_div, inv_mul_cancel₀ hb, one_mul]

/-- `∫ x² e^{−β (x + ic)²} dx = (1/2β − c²) ∫ e^{−β (x + ic)²} dx`. -/
lemma integral_x2F (β c : ℝ) (hβ : 0 < β) :
    ∫ x : ℝ, (x : ℂ) ^ 2 * F β c x = (1 / (2 * (β : ℂ)) - (c : ℂ) ^ 2) * ∫ x : ℝ, F β c x := by
  have e : ∀ x : ℝ, (x : ℂ) ^ 2 * F β c x
      = (w c x ^ 2 * F β c x - (2 * (c : ℂ) * I) * (w c x * F β c x))
        - (c : ℂ) ^ 2 * F β c x := by
    intro x
    unfold w
    linear_combination ((c : ℂ) ^ 2 * F β c x) * I_sq
  have iA := integrable_w_pow β c hβ 2 le_rfl
  have iB : Integrable (fun x => (2 * (c : ℂ) * I) * (w c x * F β c x)) :=
    (integrable_wF β c hβ).const_mul (2 * (c : ℂ) * I)
  have iC : Integrable (fun x => (c : ℂ) ^ 2 * F β c x) :=
    (integrable_F β c hβ).const_mul ((c : ℂ) ^ 2)
  have iAB : Integrable (fun x => w c x ^ 2 * F β c x - (2 * (c : ℂ) * I) * (w c x * F β c x)) :=
    iA.sub iB
  have hc : (∫ x : ℝ, (x : ℂ) ^ 2 * F β c x)
      = ∫ x : ℝ, ((w c x ^ 2 * F β c x - (2 * (c : ℂ) * I) * (w c x * F β c x))
        - (c : ℂ) ^ 2 * F β c x) := integral_congr_ae (Filter.Eventually.of_forall e)
  rw [hc, integral_sub iAB iC, integral_sub iA iB]
  have m1 : ∫ x : ℝ, (2 * (c : ℂ) * I) * (w c x * F β c x)
      = (2 * (c : ℂ) * I) * ∫ x : ℝ, w c x * F β c x := integral_const_mul _ _
  have m2 : ∫ x : ℝ, (c : ℂ) ^ 2 * F β c x = (c : ℂ) ^ 2 * ∫ x : ℝ, F β c x :=
    integral_const_mul _ _
  rw [m1, m2, integral_wF β c hβ, integral_w2F β c hβ]
  ring

/-- `∫ e^{−(x + ic)²/S²} dx = √π S`. -/
lemma integral_F (S c : ℝ) (hS : 0 < S) :
    ∫ x : ℝ, F (1 / S ^ 2) c x = ((Real.sqrt Real.pi * S : ℝ) : ℂ) := by
  have hb : 0 < ((1 / S ^ 2 : ℝ) : ℂ).re := by
    rw [ofReal_re]; positivity
  have h := GaussianFourier.integral_cexp_neg_mul_sq_add_real_mul_I hb c
  unfold F
  rw [h]
  have e1 : (Real.pi : ℂ) / ((1 / S ^ 2 : ℝ) : ℂ) = ((Real.pi * S ^ 2 : ℝ) : ℂ) := by
    have : (S : ℂ) ≠ 0 := ofReal_ne_zero.mpr hS.ne'
    push_cast
    field_simp
  rw [e1, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
    ← ofReal_cpow (by positivity)]
  congr 1
  rw [← Real.sqrt_eq_rpow, Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq hS.le]

/-! ## The pair and the double zero -/

/-- The part of the pair `x₁ ± iδ` in `k_S(x₁ + u)`. -/
noncomputable def pairK (S δ u : ℝ) : ℂ := F (1 / S ^ 2) δ u + F (1 / S ^ 2) (-δ) u


theorem pair_mass (S δ : ℝ) (hS : 0 < S) :
    ∫ u : ℝ, pairK S δ u = 2 * ((Real.sqrt Real.pi * S : ℝ) : ℂ) := by
  have hβ : 0 < 1 / S ^ 2 := by positivity
  unfold pairK
  rw [integral_add (integrable_F _ δ hβ) (integrable_F _ (-δ) hβ), integral_F S δ hS,
    integral_F S (-δ) hS]
  ring

theorem pair_second (S δ : ℝ) (hS : 0 < S) :
    ∫ u : ℝ, (u : ℂ) ^ 2 * pairK S δ u
      = 2 * ((Real.sqrt Real.pi * S : ℝ) : ℂ) * ((S : ℂ) ^ 2 / 2 - (δ : ℂ) ^ 2) := by
  have hβ : 0 < 1 / S ^ 2 := by positivity
  have hS' : (S : ℂ) ≠ 0 := ofReal_ne_zero.mpr hS.ne'
  have j : ∀ c : ℝ, Integrable (fun u : ℝ => (u : ℂ) ^ 2 * F (1 / S ^ 2) c u) := by
    intro c
    have e : ∀ u : ℝ, (u : ℂ) ^ 2 * F (1 / S ^ 2) c u
        = (w c u ^ 2 * F (1 / S ^ 2) c u - (2 * (c : ℂ) * I) * (w c u * F (1 / S ^ 2) c u))
          - (c : ℂ) ^ 2 * F (1 / S ^ 2) c u := by
      intro u; unfold w; linear_combination ((c : ℂ) ^ 2 * F (1 / S ^ 2) c u) * I_sq
    exact (((integrable_w_pow _ c hβ 2 le_rfl).sub ((integrable_wF _ c hβ).const_mul _)).sub
      ((integrable_F _ c hβ).const_mul _)).congr (Filter.Eventually.of_forall fun u => (e u).symm)
  have e : (fun u : ℝ => (u : ℂ) ^ 2 * pairK S δ u)
      = fun u : ℝ => (u : ℂ) ^ 2 * F (1 / S ^ 2) δ u + (u : ℂ) ^ 2 * F (1 / S ^ 2) (-δ) u := by
    funext u; unfold pairK; ring
  rw [e, integral_add (j δ) (j (-δ)), integral_x2F _ δ hβ, integral_x2F _ (-δ) hβ,
    integral_F S δ hS, integral_F S (-δ) hS]
  push_cast
  field_simp
  ring

theorem double_second (S : ℝ) (hS : 0 < S) :
    ∫ u : ℝ, (u : ℂ) ^ 2 * (2 * F (1 / S ^ 2) 0 u)
      = 2 * ((Real.sqrt Real.pi * S : ℝ) : ℂ) * ((S : ℂ) ^ 2 / 2) := by
  have hβ : 0 < 1 / S ^ 2 := by positivity
  have hS' : (S : ℂ) ≠ 0 := ofReal_ne_zero.mpr hS.ne'
  have e : (fun u : ℝ => (u : ℂ) ^ 2 * (2 * F (1 / S ^ 2) 0 u))
      = fun u : ℝ => 2 * ((u : ℂ) ^ 2 * F (1 / S ^ 2) 0 u) := by
    funext u; ring
  have m : ∫ u : ℝ, 2 * ((u : ℂ) ^ 2 * F (1 / S ^ 2) 0 u)
      = 2 * ∫ u : ℝ, (u : ℂ) ^ 2 * F (1 / S ^ 2) 0 u := integral_const_mul _ _
  rw [e, m, integral_x2F _ 0 hβ, integral_F S 0 hS]
  push_cast
  field_simp
  ring

/-- The second moment separates the pair from a double zero of the line, as soon as `δ ≠ 0`;
the mass does not (`pair_mass`, and `2√π S` for the double zero). -/
theorem pair_ne_double (S δ : ℝ) (hS : 0 < S) (hδ : δ ≠ 0) :
    ∫ u : ℝ, (u : ℂ) ^ 2 * pairK S δ u ≠ ∫ u : ℝ, (u : ℂ) ^ 2 * (2 * F (1 / S ^ 2) 0 u) := by
  rw [pair_second S δ hS, double_second S hS]
  intro h
  have hk : ((Real.sqrt Real.pi * S : ℝ) : ℂ) ≠ 0 := by
    apply ofReal_ne_zero.mpr
    exact mul_ne_zero (Real.sqrt_ne_zero'.mpr Real.pi_pos) hS.ne'
  have h2 : (δ : ℂ) ^ 2 = 0 := by
    have := mul_left_cancel₀ (mul_ne_zero two_ne_zero hk) h
    linear_combination -this
  exact hδ (by exact_mod_cast pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h2)

end Topimatic.Moments

