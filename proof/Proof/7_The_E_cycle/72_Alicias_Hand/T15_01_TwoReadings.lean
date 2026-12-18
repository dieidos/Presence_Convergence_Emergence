/- Principal attachment: T15; location: Proof.
Used by the 33 anchors: A12, A13, AF, T15, T4. -/
import Mathlib

/-!
# The two levels of the Hand

Clauses (0), (b), (d), and the prime side of (c), of the recomposed Hand Theorem.
With `g S w = exp(-w²/(2S²))` and the translates `G± = g(w - t) ± g(w + t)`:

* the sum of smoothed densities is the trace of the two squares;
* the difference of smoothed densities is the cross term, zero on a pair;
* the difference of the two squares is the centre.

Pointwise identities, hence identities for any finite family of zeros. No `sorry`, no `axiom`.
The explicit formula and the Archimedean variation of clause (c) are not here.
-/

open Complex MeasureTheory Real

noncomputable section

namespace Topimatic.TwoLevels

/-- The Gaussian whose square is the smoothed density kernel. -/
def g (S : ℝ) (w : ℂ) : ℂ := cexp (-(w ^ 2) / (2 * (S : ℂ) ^ 2))

/-- The smoothed density kernel. -/
def kk (S : ℝ) (w : ℂ) : ℂ := cexp (-(w ^ 2) / (S : ℂ) ^ 2)

/-- `G₊` at the distance `w` from the middle of the two centres. -/
def Gp (S t : ℝ) (w : ℂ) : ℂ := g S (w - t) + g S (w + t)

/-- `G₋` at the distance `w` from the middle of the two centres. -/
def Gm (S t : ℝ) (w : ℂ) : ℂ := g S (w - t) - g S (w + t)

theorem g_sq (S : ℝ) (hS : S ≠ 0) (w : ℂ) : g S w ^ 2 = kk S w := by
  have hS' : (S : ℂ) ≠ 0 := by exact_mod_cast hS
  unfold g kk
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp

theorem g_mul (S t : ℝ) (hS : S ≠ 0) (w : ℂ) :
    g S (w - t) * g S (w + t) = cexp (-((t : ℂ) ^ 2) / (S : ℂ) ^ 2) * kk S w := by
  have hS' : (S : ℂ) ≠ 0 := by exact_mod_cast hS
  unfold g kk
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  field_simp
  ring

/-- **The pinch is a trace.** -/
theorem sum_eq_trace (S t : ℝ) (hS : S ≠ 0) (w : ℂ) :
    kk S (w - t) + kk S (w + t) = (Gp S t w ^ 2 + Gm S t w ^ 2) / 2 := by
  unfold Gp Gm
  rw [← g_sq S hS (w - t), ← g_sq S hS (w + t)]
  ring

/-- **The free `t` is the cross term.** -/
theorem diff_eq_cross (S t : ℝ) (hS : S ≠ 0) (w : ℂ) :
    kk S (w - t) - kk S (w + t) = Gp S t w * Gm S t w := by
  unfold Gp Gm
  rw [← g_sq S hS (w - t), ← g_sq S hS (w + t)]
  ring

/-- **The Middle finger is the difference of the squares.** -/
theorem squares_diff (S t : ℝ) (hS : S ≠ 0) (w : ℂ) :
    Gp S t w ^ 2 - Gm S t w ^ 2 = 4 * cexp (-((t : ℂ) ^ 2) / (S : ℂ) ^ 2) * kk S w := by
  have h := g_mul S t hS w
  unfold Gp Gm
  have : (g S (w - t) + g S (w + t)) ^ 2 - (g S (w - t) - g S (w + t)) ^ 2
      = 4 * (g S (w - t) * g S (w + t)) := by ring
  rw [this, h]
  ring

/-- The three identities for any finite family of zeros. -/
theorem finset_identities {ι : Type*} (s : Finset ι) (z : ι → ℂ) (S t : ℝ) (hS : S ≠ 0) :
    (∑ i ∈ s, (kk S (z i - t) + kk S (z i + t))
        = (∑ i ∈ s, Gp S t (z i) ^ 2 + ∑ i ∈ s, Gm S t (z i) ^ 2) / 2) ∧
    (∑ i ∈ s, (kk S (z i - t) - kk S (z i + t)) = ∑ i ∈ s, Gp S t (z i) * Gm S t (z i)) ∧
    (∑ i ∈ s, Gp S t (z i) ^ 2 - ∑ i ∈ s, Gm S t (z i) ^ 2
        = 4 * cexp (-((t : ℂ) ^ 2) / (S : ℂ) ^ 2) * ∑ i ∈ s, kk S (z i)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => sum_eq_trace S t hS (z i)
  · exact Finset.sum_congr rfl fun i _ => diff_eq_cross S t hS (z i)
  · rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => squares_diff S t hS (z i)

/-- The module and the phase, `w = iδ`. -/
theorem g_on_pair (S t δ : ℝ) (hS : S ≠ 0) :
    g S ((δ : ℂ) * I - t) = (Real.exp ((δ ^ 2 - t ^ 2) / (2 * S ^ 2)) : ℂ) * cexp ((t * δ / S ^ 2 : ℝ) * I) ∧
    g S ((δ : ℂ) * I + t) = (Real.exp ((δ ^ 2 - t ^ 2) / (2 * S ^ 2)) : ℂ) * cexp (-(t * δ / S ^ 2 : ℝ) * I) := by
  have hS' : (S : ℂ) ≠ 0 := by exact_mod_cast hS
  constructor
  · unfold g
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp
    ring_nf
    simp only [I_sq]
    ring
  · unfold g
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp
    ring_nf
    simp only [I_sq]
    ring

/-- On a zero of the pair, `G₊` is real. -/
theorem Gp_on_pair (S t δ : ℝ) (hS : S ≠ 0) :
    Gp S t ((δ : ℂ) * I)
      = ((2 * Real.exp ((δ ^ 2 - t ^ 2) / (2 * S ^ 2)) * Real.cos (t * δ / S ^ 2) : ℝ) : ℂ) := by
  obtain ⟨h1, h2⟩ := g_on_pair S t δ hS
  unfold Gp
  rw [h1, h2]
  have hc := Complex.cos_add_sin_I ((t * δ / S ^ 2 : ℝ) : ℂ)
  have hc' := Complex.cos_sub_sin_I ((t * δ / S ^ 2 : ℝ) : ℂ)
  rw [← hc', ← hc]
  push_cast
  ring

/-- On a zero of the pair, `G₋` is purely imaginary. -/
theorem Gm_on_pair (S t δ : ℝ) (hS : S ≠ 0) :
    Gm S t ((δ : ℂ) * I)
      = ((2 * Real.exp ((δ ^ 2 - t ^ 2) / (2 * S ^ 2)) * Real.sin (t * δ / S ^ 2) : ℝ) : ℂ) * I := by
  obtain ⟨h1, h2⟩ := g_on_pair S t δ hS
  unfold Gm
  rw [h1, h2]
  have hc := Complex.cos_add_sin_I ((t * δ / S ^ 2 : ℝ) : ℂ)
  have hc' := Complex.cos_sub_sin_I ((t * δ / S ^ 2 : ℝ) : ℂ)
  rw [← hc', ← hc]
  push_cast
  ring

/-- The module squared. -/
private theorem half_module_sq (S t δ : ℝ) :
    Real.exp ((δ ^ 2 - t ^ 2) / (2 * S ^ 2)) ^ 2 = Real.exp ((δ ^ 2 - t ^ 2) / S ^ 2) := by
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  by_cases hS : S = 0
  · simp [hS]
  · field_simp

/-- **Weights of one zero of the pair on the two squares.** The ratio is `+1` on `G₊`, `-1` on `G₋`. -/
theorem squares_on_pair (S t δ : ℝ) (hS : S ≠ 0) :
    Gp S t ((δ : ℂ) * I) ^ 2
        = ((4 * Real.exp ((δ ^ 2 - t ^ 2) / S ^ 2) * Real.cos (t * δ / S ^ 2) ^ 2 : ℝ) : ℂ) ∧
    Gm S t ((δ : ℂ) * I) ^ 2
        = ((-(4 * Real.exp ((δ ^ 2 - t ^ 2) / S ^ 2) * Real.sin (t * δ / S ^ 2) ^ 2) : ℝ) : ℂ) := by
  constructor
  · rw [Gp_on_pair S t δ hS, ← half_module_sq]
    push_cast
    ring
  · rw [Gm_on_pair S t δ hS, ← half_module_sq]
    push_cast
    ring_nf
    simp only [I_sq]
    ring

/-- `Gp` and `Gm` are even and odd under `δ ↦ -δ`, on the pair. -/
theorem cross_vanishes_on_pair (S t δ : ℝ) (hS : S ≠ 0) :
    Gp S t ((δ : ℂ) * I) * Gm S t ((δ : ℂ) * I)
      + Gp S t (((-δ : ℝ) : ℂ) * I) * Gm S t (((-δ : ℝ) : ℂ) * I) = 0 := by
  rw [Gp_on_pair S t δ hS, Gm_on_pair S t δ hS, Gp_on_pair S t (-δ) hS, Gm_on_pair S t (-δ) hS]
  have h1 : t * (-δ) / S ^ 2 = -(t * δ / S ^ 2) := by ring
  have h2 : (-δ) ^ 2 = δ ^ 2 := by ring
  rw [h1, h2, Real.cos_neg, Real.sin_neg]
  push_cast
  ring

/-! ## Clause (b): the force of the pair -/

/-- The pair at a centre. -/
def f (S δ t : ℝ) : ℝ := 2 * Real.exp ((δ ^ 2 - t ^ 2) / S ^ 2) * Real.cos (2 * t * δ / S ^ 2)

theorem hasDerivAt_f (S δ t : ℝ) :
    HasDerivAt (f S δ)
      (-(4 / S ^ 2) * Real.exp ((δ ^ 2 - t ^ 2) / S ^ 2)
        * (t * Real.cos (2 * t * δ / S ^ 2) + δ * Real.sin (2 * t * δ / S ^ 2))) t := by
  have h1 : HasDerivAt (fun x : ℝ => (δ ^ 2 - x ^ 2) / S ^ 2) (-(2 * t) / S ^ 2) t := by
    have := ((hasDerivAt_id t).pow 2).const_sub (δ ^ 2)
    convert this.div_const (S ^ 2) using 1
    simp
  have h2 : HasDerivAt (fun x : ℝ => 2 * x * δ / S ^ 2) (2 * δ / S ^ 2) t := by
    have := (((hasDerivAt_id t).const_mul 2).mul_const δ).div_const (S ^ 2)
    convert this using 1
    simp
  have h3 := ((h1.exp.const_mul 2).mul h2.cos)
  refine h3.congr_deriv ?_
  ring

/-- **The stationary law.** With `χ = arctan(δ/t)`, the phase `π/2 + χ` is stationary, and the pair is
`-2 M sin χ` there. -/
theorem stationary_at_void (S δ t : ℝ) (ht : 0 < t)
    (hv : 2 * t * δ / S ^ 2 = Real.pi / 2 + Real.arctan (δ / t)) :
    (t * Real.cos (2 * t * δ / S ^ 2) + δ * Real.sin (2 * t * δ / S ^ 2) = 0) ∧
    f S δ t = -(2 * Real.exp ((δ ^ 2 - t ^ 2) / S ^ 2) * Real.sin (Real.arctan (δ / t))) := by
  have hs : Real.cos (2 * t * δ / S ^ 2) = -Real.sin (Real.arctan (δ / t)) := by
    rw [hv, add_comm, Real.cos_add_pi_div_two]
  have hc : Real.sin (2 * t * δ / S ^ 2) = Real.cos (Real.arctan (δ / t)) := by
    rw [hv, add_comm, Real.sin_add_pi_div_two]
  constructor
  · rw [hs, hc, Real.sin_arctan, Real.cos_arctan]
    have hr : 0 < Real.sqrt (1 + (δ / t) ^ 2) := by positivity
    field_simp
    ring
  · unfold f
    rw [hs]
    ring

/-- `v - χ` is strictly increasing: the void is unique. -/
theorem void_unique (S δ s t : ℝ) (hS : S ≠ 0) (hδ : 0 < δ) (hs : 0 < s) (ht : 0 < t)
    (hvs : 2 * s * δ / S ^ 2 = Real.pi / 2 + Real.arctan (δ / s))
    (hvt : 2 * t * δ / S ^ 2 = Real.pi / 2 + Real.arctan (δ / t)) : s = t := by
  have hS2 : 0 < S ^ 2 := by positivity
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have h1 : 2 * s * δ / S ^ 2 < 2 * t * δ / S ^ 2 := by
      apply div_lt_div_of_pos_right _ hS2; nlinarith
    have h2 : Real.arctan (δ / t) < Real.arctan (δ / s) :=
      Real.arctan_strictMono (div_lt_div_of_pos_left hδ hs h)
    linarith
  · have h1 : 2 * t * δ / S ^ 2 < 2 * s * δ / S ^ 2 := by
      apply div_lt_div_of_pos_right _ hS2; nlinarith
    have h2 : Real.arctan (δ / s) < Real.arctan (δ / t) :=
      Real.arctan_strictMono (div_lt_div_of_pos_left hδ ht h)
    linarith

/-- The void lies strictly between the Index and the Thumb. -/
theorem void_between (S δ t : ℝ) (hS : S ≠ 0) (hδ : 0 < δ) (ht : 0 < t)
    (hv : 2 * t * δ / S ^ 2 = Real.pi / 2 + Real.arctan (δ / t)) :
    Real.pi * S ^ 2 / (4 * δ) < t ∧ t < Real.pi * S ^ 2 / (2 * δ) := by
  have hS2 : 0 < S ^ 2 := by positivity
  have hχ0 : 0 < Real.arctan (δ / t) := Real.arctan_pos.mpr (by positivity)
  have hχ1 : Real.arctan (δ / t) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  have key : 2 * t * δ = (Real.pi / 2 + Real.arctan (δ / t)) * S ^ 2 := by
    rw [← hv]; field_simp
  constructor
  · rw [div_lt_iff₀ (by positivity)]
    nlinarith
  · rw [lt_div_iff₀ (by positivity)]
    nlinarith

/-! ## Clause (c): the prime side of the difference -/

/-- `|Σ a (cos((c+t)L) - cos((c-t)L))| ≤ 2 Σ a |sin(tL)|`, for non-negative weights. -/
theorem prime_side_difference {ι : Type*} (s : Finset ι) (a L : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i) (c t : ℝ) :
    |∑ i ∈ s, a i * (Real.cos ((c + t) * L i) - Real.cos ((c - t) * L i))|
      ≤ 2 * ∑ i ∈ s, a i * |Real.sin (t * L i)| := by
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  have h : Real.cos ((c + t) * L i) - Real.cos ((c - t) * L i)
      = -2 * (Real.sin (c * L i) * Real.sin (t * L i)) := by
    rw [add_mul, sub_mul, Real.cos_add, Real.cos_sub]; ring
  rw [h, abs_mul, abs_of_nonneg (ha i hi), abs_mul, abs_mul]
  have h1 : |Real.sin (c * L i)| ≤ 1 := Real.abs_sin_le_one _
  have h2 : (0 : ℝ) ≤ |Real.sin (t * L i)| := abs_nonneg _
  have h3 := ha i hi
  simp only [abs_neg, abs_two]
  nlinarith [mul_nonneg h3 h2, mul_le_mul_of_nonneg_right h1 (mul_nonneg h3 h2)]

/-! ## Clause (d): letting go -/

/-- The Gaussian integral along a horizontal line. -/
theorem integral_shifted (S δ : ℝ) (hS : 0 < S) :
    ∫ t : ℝ, cexp (-(((t : ℂ) + (δ : ℂ) * I) ^ 2) / (S : ℂ) ^ 2) = ((S * Real.sqrt Real.pi : ℝ) : ℂ) := by
  have hS' : (S : ℂ) ≠ 0 := by exact_mod_cast hS.ne'
  have hb : ((-1 / (S : ℂ) ^ 2 : ℂ)).re < 0 := by
    have : (-1 / (S : ℂ) ^ 2 : ℂ) = ((-1 / S ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.ofReal_re]
    have : 0 < S ^ 2 := by positivity
    exact div_neg_of_neg_of_pos (by norm_num) this
  have h := integral_cexp_quadratic hb (-(2 * (δ : ℂ) * I) / (S : ℂ) ^ 2) ((δ : ℂ) ^ 2 / (S : ℂ) ^ 2)
  have e1 : ∀ t : ℝ, cexp (-(((t : ℂ) + (δ : ℂ) * I) ^ 2) / (S : ℂ) ^ 2)
      = cexp ((-1 / (S : ℂ) ^ 2) * (t : ℂ) ^ 2 + (-(2 * (δ : ℂ) * I) / (S : ℂ) ^ 2) * t
          + (δ : ℂ) ^ 2 / (S : ℂ) ^ 2) := by
    intro t
    congr 1
    field_simp
    ring_nf
    simp only [I_sq]
    ring
  simp_rw [e1]
  rw [h]
  have e2 : ((δ : ℂ) ^ 2 / (S : ℂ) ^ 2
      - (-(2 * (δ : ℂ) * I) / (S : ℂ) ^ 2) ^ 2 / (4 * (-1 / (S : ℂ) ^ 2))) = 0 := by
    field_simp
    ring_nf
    simp only [I_sq]
    ring
  rw [e2, Complex.exp_zero, mul_one]
  have e3 : ((Real.pi : ℂ) / -(-1 / (S : ℂ) ^ 2)) = ((Real.pi * S ^ 2 : ℝ) : ℂ) := by
    push_cast
    field_simp
  have e4 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [e3, e4, ← Complex.ofReal_cpow (by positivity)]
  congr 1
  rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (by positivity), Real.sqrt_sq hS.le]
  ring

/-- The real part of the Gaussian along the line is half of the pair. -/
theorem re_kernel (S δ t : ℝ) (hS : S ≠ 0) :
    (cexp (-(((t : ℂ) + (δ : ℂ) * I) ^ 2) / (S : ℂ) ^ 2)).re
      = Real.exp ((δ ^ 2 - t ^ 2) / S ^ 2) * Real.cos (2 * t * δ / S ^ 2) := by
  have hS' : (S : ℂ) ≠ 0 := by exact_mod_cast hS
  have e : -(((t : ℂ) + (δ : ℂ) * I) ^ 2) / (S : ℂ) ^ 2
      = (((δ ^ 2 - t ^ 2) / S ^ 2 : ℝ) : ℂ) + ((-(2 * t * δ / S ^ 2) : ℝ) : ℂ) * I := by
    push_cast
    field_simp
    ring_nf
    simp only [I_sq]
    ring
  have hr : ((((δ ^ 2 - t ^ 2) / S ^ 2 : ℝ) : ℂ) + ((-(2 * t * δ / S ^ 2) : ℝ) : ℂ) * I).re
      = (δ ^ 2 - t ^ 2) / S ^ 2 := by
    rw [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]
  have hi : ((((δ ^ 2 - t ^ 2) / S ^ 2 : ℝ) : ℂ) + ((-(2 * t * δ / S ^ 2) : ℝ) : ℂ) * I).im
      = -(2 * t * δ / S ^ 2) := by
    rw [Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one, zero_add]
  rw [e, Complex.exp_re, hr, hi, Real.cos_neg]

/-- **Clause (d), letting go.** Over all centres, the deviation disappears: the pair counts for two. -/
theorem pair_integral (S δ : ℝ) (hS : 0 < S) : ∫ t : ℝ, f S δ t = 2 * (S * Real.sqrt Real.pi) := by
  have hb : (0 : ℝ) < ((1 / (S : ℂ) ^ 2 : ℂ)).re := by
    have : (1 / (S : ℂ) ^ 2 : ℂ) = ((1 / S ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.ofReal_re]
    positivity
  have hS' : (S : ℂ) ≠ 0 := by exact_mod_cast hS.ne'
  have hint : Integrable (fun t : ℝ => cexp (-(((t : ℂ) + (δ : ℂ) * I) ^ 2) / (S : ℂ) ^ 2)) := by
    have h := integrable_cexp_quadratic (b := 1 / (S : ℂ) ^ 2) hb (-(2 * (δ : ℂ) * I) / (S : ℂ) ^ 2)
      ((δ : ℂ) ^ 2 / (S : ℂ) ^ 2)
    refine h.congr (Filter.Eventually.of_forall fun t => ?_)
    simp only
    congr 1
    field_simp
    ring_nf
    simp only [I_sq]
    ring
  have hf : ∀ t : ℝ, f S δ t = 2 * (cexp (-(((t : ℂ) + (δ : ℂ) * I) ^ 2) / (S : ℂ) ^ 2)).re := by
    intro t
    rw [re_kernel S δ t hS.ne']
    unfold f
    ring
  simp_rw [hf]
  rw [MeasureTheory.integral_const_mul]
  have hre : (∫ t : ℝ, (cexp (-(((t : ℂ) + (δ : ℂ) * I) ^ 2) / (S : ℂ) ^ 2)).re)
      = (∫ t : ℝ, cexp (-(((t : ℂ) + (δ : ℂ) * I) ^ 2) / (S : ℂ) ^ 2)).re := by
    exact integral_re hint
  rw [hre, integral_shifted S δ hS, Complex.ofReal_re]

end Topimatic.TwoLevels

