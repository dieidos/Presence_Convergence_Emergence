/- Principal attachment: T16; location: Proof.
Used by the 33 anchors: none (outside the closure of the 33 anchors).
Role: support of T16, attached to its link of the schema path; not a proved step of the path. -/
import Proof.«2_Emergence».T16_35_LambdaTwo

/-! Far zeros, controlled by Trudgian's count: proves one field of the `LambdaTwo` certificate.

For two translates with centres `m ± h` (`h ≥ 0`), both in `[−(H − d), H − d]`, the weight of the
zeros beyond `H` is bounded relative to the geometric norm `N`:
  `farSum ≤ 4 · 8 e^{1/4S²} (1 + (2h² + ¼)/S²) · (Σ_n ν(H+n) · (1 + 2(d+n)²/S²) e^{−(d+n)²/S²}) · N`,
for `d ≥ S`. Hypotheses: `TrudgianWindowCount` (at most `ν(t)` zeros per unit slice above `H`) and
summability of the series. No hypothesis on the position of the far zeros: the strip `|Im γ| < ½`
is a field of `Spectrum`.

Proof. `HandPress.press` gives, zero by zero, `|G(γ)|² ≤ 8 W (1 + ρ) N`. For a zero at distance `D` from
the nearest centre, `W ≤ e^{1/4S²} e^{−D²/S²}` and `1 + ρ ≤ A + 2D²/S²`, `A = 1 + (2h² + ¼)/S²`; for
`t ≥ t₀ ≥ 1`, `(A + 2t) e^{−t} ≤ A (1 + 2t₀) e^{−t₀}` (from `e^s ≥ 1 + s`), so the full Gaussian is
kept. `thmQV_far_sum` groups by slices. -/

noncomputable section

open Matrix Classical Complex

namespace Topimatic.FarZeros

open RigidityFull LowRangeAssembly LambdaTwo

variable {ι : Type*}

lemma cosh_le_exp_abs (x : ℝ) : Real.cosh x ≤ Real.exp |x| := by
  rw [Real.cosh_eq]
  have h1 : Real.exp x ≤ Real.exp |x| := Real.exp_le_exp.mpr (le_abs_self x)
  have h2 : Real.exp (-x) ≤ Real.exp |x| := Real.exp_le_exp.mpr (neg_le_abs x)
  linarith

/-- The polynomial against the full Gaussian: decay beyond `t₀ ≥ 1`. -/
lemma mono {A t t₀ : ℝ} (hA : 1 ≤ A) (h1 : 1 ≤ t₀) (h : t₀ ≤ t) :
    (A + 2 * t) * Real.exp (-t) ≤ A * ((1 + 2 * t₀) * Real.exp (-t₀)) := by
  have hs : 1 + (t - t₀) ≤ Real.exp (t - t₀) := by linarith [Real.add_one_le_exp (t - t₀)]
  have he : Real.exp (-t₀) = Real.exp (-t) * Real.exp (t - t₀) := by
    rw [← Real.exp_add]; congr 1; ring
  have hp : 0 < Real.exp (-t) := Real.exp_pos _
  have hpos : 0 ≤ A * (1 + 2 * t₀) := by positivity
  have key : A + 2 * t ≤ A * (1 + 2 * t₀) * (1 + (t - t₀)) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hA),
      mul_nonneg (mul_nonneg (sub_nonneg.mpr h) (by linarith : (0 : ℝ) ≤ A)) (by linarith : (0 : ℝ) ≤ t₀),
      mul_nonneg (sub_nonneg.mpr hA) (by linarith : (0 : ℝ) ≤ t₀),
      mul_le_mul hA h1 zero_le_one (by linarith : (0 : ℝ) ≤ A)]
  have key2 : A + 2 * t ≤ A * (1 + 2 * t₀) * Real.exp (t - t₀) :=
    key.trans (mul_le_mul_of_nonneg_left hs hpos)
  rw [he]
  nlinarith [mul_le_mul_of_nonneg_right key2 hp.le]

/-- **The profile of a far zero.** -/
lemma profile_le {S u v h D₀ : ℝ} (hS : 0 < S) (hh : 0 ≤ h) (hD₀ : S ≤ D₀) (hD : D₀ ≤ |u| - h)
    (hv : v ^ 2 ≤ 1 / 4) :
    8 * (Real.exp ((v ^ 2 - u ^ 2 - h ^ 2) / S ^ 2) * Real.cosh (2 * h * u / S ^ 2))
        * (1 + (u ^ 2 + v ^ 2) / S ^ 2)
      ≤ 8 * Real.exp (1 / (4 * S ^ 2)) * (1 + (2 * h ^ 2 + 1 / 4) / S ^ 2)
          * ((1 + 2 * D₀ ^ 2 / S ^ 2) * Real.exp (-(D₀ ^ 2) / S ^ 2)) := by
  have hS2 : (0 : ℝ) < S ^ 2 := by positivity
  have hD₀0 : 0 ≤ D₀ := hS.le.trans hD₀
  set D : ℝ := |u| - h with hDdef
  have hD0 : 0 ≤ D := hD₀0.trans hD
  set t : ℝ := D ^ 2 / S ^ 2 with ht
  have ht0 : 0 ≤ t := by positivity
  set A : ℝ := 1 + (2 * h ^ 2 + 1 / 4) / S ^ 2 with hA
  have hA0 : 0 ≤ A := by positivity
  have hu2 : u ^ 2 = (D + h) ^ 2 := by rw [hDdef, sub_add_cancel, sq_abs]
  -- the weight
  have hX : Real.exp ((v ^ 2 - u ^ 2 - h ^ 2) / S ^ 2) * Real.cosh (2 * h * u / S ^ 2)
      ≤ Real.exp (1 / (4 * S ^ 2)) * Real.exp (-t) := by
    have hc := cosh_le_exp_abs (2 * h * u / S ^ 2)
    have habs : |2 * h * u / S ^ 2| = 2 * h * |u| / S ^ 2 := by
      rw [abs_div, abs_mul, abs_mul, abs_of_nonneg hh, abs_of_pos hS2]; simp
    rw [habs] at hc
    calc Real.exp ((v ^ 2 - u ^ 2 - h ^ 2) / S ^ 2) * Real.cosh (2 * h * u / S ^ 2)
        ≤ Real.exp ((v ^ 2 - u ^ 2 - h ^ 2) / S ^ 2) * Real.exp (2 * h * |u| / S ^ 2) :=
          mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le
      _ = Real.exp (v ^ 2 / S ^ 2 - t) := by
          rw [← Real.exp_add]; congr 1
          rw [ht, hDdef, ← sq_abs u]; field_simp; ring
      _ ≤ Real.exp (1 / (4 * S ^ 2) - t) := by
          apply Real.exp_le_exp.mpr
          have : v ^ 2 / S ^ 2 ≤ 1 / (4 * S ^ 2) := by
            rw [div_le_div_iff₀ hS2 (by positivity)]; nlinarith
          linarith
      _ = Real.exp (1 / (4 * S ^ 2)) * Real.exp (-t) := by rw [← Real.exp_add]; congr 1
  -- the polynomial
  have hP : 1 + (u ^ 2 + v ^ 2) / S ^ 2 ≤ A + 2 * t := by
    have e : A + 2 * t = 1 + (2 * D ^ 2 + 2 * h ^ 2 + 1 / 4) / S ^ 2 := by
      rw [hA, ht]; field_simp; ring
    rw [e, add_le_add_iff_left, div_le_div_iff_of_pos_right hS2, hu2]
    nlinarith [sq_nonneg (D - h)]
  have hP0 : 0 ≤ 1 + (u ^ 2 + v ^ 2) / S ^ 2 := by positivity
  have hE : 0 ≤ Real.exp (1 / (4 * S ^ 2)) := (Real.exp_pos _).le
  -- the full Gaussian
  set t₀ : ℝ := D₀ ^ 2 / S ^ 2 with ht₀
  have ht₀1 : 1 ≤ t₀ := by
    rw [ht₀, le_div_iff₀ hS2]; nlinarith
  have htt : t₀ ≤ t := by
    rw [ht₀, ht, div_le_div_iff_of_pos_right hS2]; nlinarith
  have hA1 : 1 ≤ A := by
    rw [hA]; have : 0 ≤ (2 * h ^ 2 + 1 / 4) / S ^ 2 := by positivity
    linarith
  have hm := mono hA1 ht₀1 htt
  have e1 : -(D₀ ^ 2) / S ^ 2 = -t₀ := by rw [ht₀]; ring
  have e2 : 2 * D₀ ^ 2 / S ^ 2 = 2 * t₀ := by rw [ht₀]; ring
  rw [e1, e2]
  calc 8 * (Real.exp ((v ^ 2 - u ^ 2 - h ^ 2) / S ^ 2) * Real.cosh (2 * h * u / S ^ 2))
          * (1 + (u ^ 2 + v ^ 2) / S ^ 2)
      ≤ 8 * (Real.exp (1 / (4 * S ^ 2)) * Real.exp (-t)) * (A + 2 * t) := by
        have := mul_le_mul hX hP hP0 (mul_nonneg hE (Real.exp_pos _).le)
        linarith
    _ = 8 * Real.exp (1 / (4 * S ^ 2)) * ((A + 2 * t) * Real.exp (-t)) := by ring
    _ ≤ 8 * Real.exp (1 / (4 * S ^ 2)) * (A * ((1 + 2 * t₀) * Real.exp (-t₀))) :=
        mul_le_mul_of_nonneg_left hm (by positivity)
    _ = _ := by ring

/-- How two translates capture an arbitrary zero, relative to `N` (`HandPress.press`, rewritten). -/
lemma term_le (Z : Spectrum ι) {S : ℝ} (hS : 0 < S) (m h x y : ℝ) (i : ι) :
    (Gv S ![m + h, m - h] ![x, y] (Z.γ i)).im ^ 2
      ≤ 8 * (Real.exp (((Z.γ i).im ^ 2 - ((Z.γ i).re - m) ^ 2 - h ^ 2) / S ^ 2)
            * Real.cosh (2 * h * ((Z.γ i).re - m) / S ^ 2))
          * (1 + (((Z.γ i).re - m) ^ 2 + (Z.γ i).im ^ 2) / S ^ 2) * Nf S h x y := by
  have hz1 : Z.γ i - ((m + h : ℝ) : ℂ)
      = (((Z.γ i).re - m : ℝ) : ℂ) + (((Z.γ i).im : ℝ) : ℂ) * I - (h : ℂ) := by
    apply Complex.ext <;> simp
    ring
  have hz2 : Z.γ i - ((m - h : ℝ) : ℂ)
      = (((Z.γ i).re - m : ℝ) : ℂ) + (((Z.γ i).im : ℝ) : ℂ) * I + (h : ℂ) := by
    apply Complex.ext <;> simp
    ring
  have hp := HandPress.press hS.ne' h ((Z.γ i).re - m) (Z.γ i).im x y
  simp only [show ∀ w : ℂ, TwoLevels.g S w = g S w from fun _ => rfl] at hp
  rw [← hz1, ← hz2, ← Gv_two] at hp
  have him : (Gv S ![m + h, m - h] ![x, y] (Z.γ i)).im ^ 2
      ≤ normSq (Gv S ![m + h, m - h] ![x, y] (Z.γ i)) := by
    rw [Complex.normSq_apply]
    nlinarith [mul_self_nonneg (Gv S ![m + h, m - h] ![x, y] (Z.γ i)).re]
  unfold Nf
  linarith

/-- **The far zeros, via Trudgian's count.** -/
theorem far_sum_trudgian (Z : Spectrum ι) {ν : ℝ → ℝ} {H S m h d : ℝ}
    (hC : TrudgianWindowCount Z ν H) (hS : 0 < S) (hh : 0 ≤ h) (hd : S ≤ d)
    (hcen : |m| + h ≤ H - d)
    (hsum : Summable (fun n : ℕ => ν (H + n) * ((1 + 2 * (d + n) ^ 2 / S ^ 2) * Real.exp (-((d + n) ^ 2) / S ^ 2))))
    (x y : ℝ) :
    farSum Z S H m h x y
      ≤ 4 * (8 * Real.exp (1 / (4 * S ^ 2)) * (1 + (2 * h ^ 2 + 1 / 4) / S ^ 2)
            * ∑' n : ℕ, ν (H + n) * ((1 + 2 * (d + n) ^ 2 / S ^ 2) * Real.exp (-((d + n) ^ 2) / S ^ 2)))
          * Nf S h x y := by
  set c₀ : ℝ := 8 * Real.exp (1 / (4 * S ^ 2)) * (1 + (2 * h ^ 2 + 1 / 4) / S ^ 2) with hc₀
  have hc₀0 : 0 ≤ c₀ := by positivity
  set w : ℕ → ℝ := fun n =>
    c₀ * ((1 + 2 * (d + n) ^ 2 / S ^ 2) * Real.exp (-((d + n) ^ 2) / S ^ 2)) with hw
  have hw0 : ∀ n, 0 ≤ w n := fun n => mul_nonneg hc₀0 (by positivity)
  have hwsum : Summable (fun n : ℕ => ν (H + n) * w n) := by
    refine (hsum.mul_left c₀).congr fun n => ?_
    simp only [hw]; ring
  have htsw : ∑' n : ℕ, ν (H + n) * w n
      = c₀ * ∑' n : ℕ, ν (H + n) * ((1 + 2 * (d + n) ^ 2 / S ^ 2) * Real.exp (-((d + n) ^ 2) / S ^ 2)) := by
    rw [← tsum_mul_left]; congr 1; funext n; simp only [hw]; ring
  set φ : ι → ℝ := fun i =>
    8 * (Real.exp (((Z.γ i).im ^ 2 - ((Z.γ i).re - m) ^ 2 - h ^ 2) / S ^ 2)
          * Real.cosh (2 * h * ((Z.γ i).re - m) / S ^ 2))
      * (1 + (((Z.γ i).re - m) ^ 2 + (Z.γ i).im ^ 2) / S ^ 2) with hφ
  have hφw : ∀ i (n : ℕ), H + n ≤ |(Z.γ i).re| → φ i ≤ w n := by
    intro i n hi
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hv : (Z.γ i).im ^ 2 ≤ 1 / 4 := by
      have := Z.strip i
      have h0 := abs_nonneg (Z.γ i).im
      rw [← sq_abs]; nlinarith
    have hdist : d + n ≤ |(Z.γ i).re - m| - h := by
      have h1 : |(Z.γ i).re| - |m| ≤ |(Z.γ i).re - m| := abs_sub_abs_le_abs_sub _ _
      linarith
    exact profile_le hS hh (by linarith) hdist hv
  have hN0 : 0 ≤ Nf S h x y := Nf_nonneg S h x y hS
  set f : ι → ℝ := fun i =>
    if |(Z.γ i).re| ≤ H then 0 else (Gv S ![m + h, m - h] ![x, y] (Z.γ i)).im ^ 2 with hf
  have hf0 : 0 ≤ f := by
    intro i; simp only [hf, Pi.zero_apply]; split_ifs
    · exact le_rfl
    · exact sq_nonneg _
  have hfin : ∀ u : Finset ι, ∑ i ∈ u, f i ≤ (2 * ∑' n : ℕ, ν (H + n) * w n) * Nf S h x y := by
    intro u
    have h1 : ∑ i ∈ u, f i ≤ ∑ i ∈ u.filter (fun i => H < |(Z.γ i).re|), φ i * Nf S h x y := by
      rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun i _ => ?_
      simp only [hf]
      by_cases hi : |(Z.γ i).re| ≤ H
      · rw [if_pos hi, if_neg (not_lt.mpr hi)]
      · rw [if_neg hi, if_pos (not_le.mp hi)]
        exact term_le Z hS m h x y i
    have h2 := thmQV_far_sum Z hC w hw0 hwsum φ hφw (u.filter (fun i => H < |(Z.γ i).re|))
      (fun i hi => (Finset.mem_filter.mp hi).2)
    rw [← Finset.sum_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right h2 hN0)
  have htot := Real.tsum_le_of_sum_le hf0 hfin
  unfold farSum
  rw [htsw] at htot
  have : 2 * ∑' i, f i ≤ 2 * ((2 * (c₀ * ∑' n : ℕ, ν (H + n)
      * ((1 + 2 * (d + n) ^ 2 / S ^ 2) * Real.exp (-((d + n) ^ 2) / S ^ 2)))) * Nf S h x y) :=
    mul_le_mul_of_nonneg_left htot (by norm_num)
  linarith

end Topimatic.FarZeros

