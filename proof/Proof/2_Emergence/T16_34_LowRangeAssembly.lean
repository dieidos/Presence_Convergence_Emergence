/- Principal attachment: T16; location: Proof.
Used by the 33 anchors: none (outside the closure of the 33 anchors).
Role: support of T16, attached to its link of the schema path; not a proved step of the path. -/
import Proof.«7_The_E_cycle».«71_Presence».A13_01_MirrorGap
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_21_Open
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_19_Press

/-! Low-range assembly: tighten with two verified zeros, press the far zeros.

  * `low_range_margin` (any number of translates). Under Platt–Trudgian, if two distinct zeros
    capture at least `μ·N` and the mirror gap of the zeros beyond `H` is at most `ε·N`, then
    `(μ − ε)·N ≤ Q`. Proof: `Q = capture − gap` (`MirrorGap.mirror_gap_beyond`), and the capture
    dominates two of its terms.
  * `low_range_two` (two translates, centres `m ± h`, every `h`). The capture of two real zeros is
    bounded below by `HandOpen.two_zero_far`: `μ = (α₁ α₂ (1 − e^{−2h(γ₂−γ₁)/S²}))²/8`.

Not in this file, and still a hypothesis here: the existence of the two zeros (gap lemma) and the
value of `Σ wt` (Trudgian counts). These are numbers, handled by certificates. -/

noncomputable section

open Matrix Classical Complex

namespace Topimatic.LowRangeAssembly

open RigidityFull EmergenceReturn

variable {ι : Type*}

/-- **Tighten and press, for any number of translates.** -/
theorem low_range_margin {n : Type*} [Fintype n] [DecidableEq n] (Z : Spectrum ι) {H S : ℝ}
    (hPT : PlattTrudgian Z H) (hS : 0 < S) (c v : n → ℝ) (i₁ i₂ : ι) (hne : i₁ ≠ i₂)
    {μ ε N : ℝ}
    (hnear : μ * N ≤ ‖Gv S c v (Z.γ i₁)‖ ^ 2 + ‖Gv S c v (Z.γ i₂)‖ ^ 2)
    (hfar : 2 * ∑' i, (if |(Z.γ i).re| ≤ H then 0 else (Gv S c v (Z.γ i)).im ^ 2) ≤ ε * N) :
    (μ - ε) * N ≤ quad (Wm Z S c) v := by
  have hgap := MirrorGap.mirror_gap_beyond Z hPT S hS c v
  have hsum := summable_Gv_norm Z S hS c v
  have h2 : ∑ i ∈ ({i₁, i₂} : Finset ι), ‖Gv S c v (Z.γ i)‖ ^ 2 ≤ ∑' i, ‖Gv S c v (Z.γ i)‖ ^ 2 :=
    hsum.sum_le_tsum _ fun i _ => sq_nonneg _
  rw [Finset.sum_pair hne, ← quad_Gam Z S hS] at h2
  linarith

/-- Two translates, written out explicitly. -/
lemma Gv_two (S m h x y : ℝ) (z : ℂ) :
    Gv S ![m + h, m - h] ![x, y] z
      = (x : ℂ) * g S (z - ((m + h : ℝ) : ℂ)) + (y : ℂ) * g S (z - ((m - h : ℝ) : ℂ)) := by
  unfold Gv
  rw [Fin.sum_univ_two]
  rfl

/-- A translate evaluated at a real point. -/
lemma g_real (S γ c : ℝ) :
    g S ((γ : ℂ) - (c : ℂ)) = ((Real.exp (-((γ - c) ^ 2) / (2 * S ^ 2)) : ℝ) : ℂ) := by
  unfold g
  rw [Complex.ofReal_exp]
  congr 1
  push_cast
  ring

/-- The capture of two translates at a real zero. -/
lemma norm_sq_real (S m h x y γ : ℝ) :
    ‖Gv S ![m + h, m - h] ![x, y] (γ : ℂ)‖ ^ 2
      = (x * Real.exp (-((γ - (m + h)) ^ 2) / (2 * S ^ 2))
          + y * Real.exp (-((γ - (m - h)) ^ 2) / (2 * S ^ 2))) ^ 2 := by
  rw [Gv_two, g_real, g_real, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- **The two-translate low range, for every distance between the centres.** -/
theorem low_range_two (Z : Spectrum ι) {H S : ℝ} (hPT : PlattTrudgian Z H) (hS : 0 < S)
    (m h x y : ℝ) (i₁ i₂ : ι) (hne : i₁ ≠ i₂) (γ₁ γ₂ : ℝ) (hγ₁ : Z.γ i₁ = (γ₁ : ℂ))
    (hγ₂ : Z.γ i₂ = (γ₂ : ℂ)) {ε : ℝ}
    (hfar : 2 * ∑' i, (if |(Z.γ i).re| ≤ H then 0
        else (Gv S ![m + h, m - h] ![x, y] (Z.γ i)).im ^ 2)
      ≤ ε * (x ^ 2 + y ^ 2 + 2 * x * y * Real.exp (-(h ^ 2 / S ^ 2)))) :
    ((Real.exp (-((γ₁ - (m - h)) ^ 2) / (2 * S ^ 2))
          * Real.exp (-((γ₂ - (m + h)) ^ 2) / (2 * S ^ 2))
          * (1 - Real.exp (-(2 * h * (γ₂ - γ₁) / S ^ 2)))) ^ 2 / 8 - ε)
        * (x ^ 2 + y ^ 2 + 2 * x * y * Real.exp (-(h ^ 2 / S ^ 2)))
      ≤ quad (Wm Z S ![m + h, m - h]) ![x, y] := by
  refine low_range_margin Z hPT hS _ _ i₁ i₂ hne ?_ hfar
  rw [hγ₁, hγ₂, norm_sq_real, norm_sq_real]
  have := HandOpen.two_zero_far hS m h γ₁ γ₂ x y
  linarith


/-- **The two-translate low range, close centres (`h ≤ S`).** The margin does not vanish with `h`. -/
theorem low_range_two_near (Z : Spectrum ι) {H S h : ℝ} (hPT : PlattTrudgian Z H) (hS : 0 < S)
    (hh : 0 < h) (hhS : h ≤ S) (m x y : ℝ) (i₁ i₂ : ι) (hne : i₁ ≠ i₂) (γ₁ γ₂ : ℝ)
    (hγ₁ : Z.γ i₁ = (γ₁ : ℂ)) (hγ₂ : Z.γ i₂ = (γ₂ : ℂ)) {ε : ℝ}
    (hfar : 2 * ∑' i, (if |(Z.γ i).re| ≤ H then 0
        else (Gv S ![m + h, m - h] ![x, y] (Z.γ i)).im ^ 2)
      ≤ ε * (x ^ 2 + y ^ 2 + 2 * x * y * Real.exp (-(h ^ 2 / S ^ 2)))) :
    (Real.exp (-(h ^ 2 / S ^ 2))
          * (Real.exp (-((γ₁ - m) ^ 2) / S ^ 2) * Real.exp (-((γ₂ - m) ^ 2) / S ^ 2))
          * ((γ₂ - γ₁) ^ 2 / S ^ 2) / (2 + ((γ₁ - m) ^ 2 + (γ₂ - m) ^ 2) / S ^ 2) - ε)
        * (x ^ 2 + y ^ 2 + 2 * x * y * Real.exp (-(h ^ 2 / S ^ 2)))
      ≤ quad (Wm Z S ![m + h, m - h]) ![x, y] := by
  refine low_range_margin Z hPT hS _ _ i₁ i₂ hne ?_ hfar
  rw [hγ₁, hγ₂, norm_sq_real, norm_sq_real]
  have key := LowRange.two_zero_margin_near hS hh hhS m γ₁ γ₂ x y
  have hden : 0 < 2 + ((γ₁ - m) ^ 2 + (γ₂ - m) ^ 2) / S ^ 2 := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hden]
  linarith

/-- A nonnegative margin gives nonnegativity. -/
lemma nonneg_of_margin {μ ε N q : ℝ} (h : (μ - ε) * N ≤ q) (hμ : ε ≤ μ) (hN : 0 ≤ N) : 0 ≤ q :=
  (mul_nonneg (sub_nonneg.mpr hμ) hN).trans h

/-- **Very distant centres.** The two-translate form is nonnegative as soon as its minor is. -/
theorem pair_form_nonneg {ka kb c : ℝ} (ha : 0 ≤ ka) (hb : 0 ≤ kb) (h : c ^ 2 ≤ ka * kb)
    (x y : ℝ) : 0 ≤ x ^ 2 * ka + y ^ 2 * kb + 2 * x * y * c := by
  rcases ha.eq_or_lt with h0 | hpos
  · have hc : c = 0 := by
      have : c ^ 2 ≤ 0 := by rw [← h0] at h; simpa using h
      exact pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm this (sq_nonneg c))
    rw [← h0, hc]
    nlinarith [mul_nonneg (sq_nonneg y) hb]
  · have key : 0 ≤ ka * (x ^ 2 * ka + y ^ 2 * kb + 2 * x * y * c) := by
      nlinarith [sq_nonneg (x * ka + y * c), mul_nonneg (sq_nonneg y) (sub_nonneg.mpr h)]
    exact nonneg_of_mul_nonneg_right key hpos

end Topimatic.LowRangeAssembly

