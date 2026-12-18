/- Principal attachment: T16; location: Proof.
Used by the 33 anchors: none (outside the closure of the 33 anchors).
Role: support of T16, attached to its link of the schema path; not a proved step of the path. -/
import Proof.«2_Emergence».T16_37_FarZeros

/-! The `LowNear` and `LowFar` fields of the `LambdaTwo` certificate, proved from the named
hypotheses of `T01_01_Foundation`.

  * `lowNear_of_two_zeros`, `lowFar_of_two_zeros`: both regimes from any two real zeros, through
    their distances to the centres. Everything else in the folder follows from these.
  * `two_zeros_of_gap`: the gap lemma (`ZeroGap`) and Platt–Trudgian give, above every `T ≥ t_G`,
    two distinct real zeros, `γ₁ ∈ [T, T + G₀]` and `γ₂ ∈ [γ₁ + 1, γ₁ + 1 + G₀]`.

Not in this file: midpoints below `t_G` (see `LowCentres`) and the numerical inequality itself. -/

noncomputable section

open Matrix Classical Complex

namespace Topimatic.LowNearField

open RigidityFull LowRangeAssembly LambdaTwo FarZeros

variable {ι : Type*}

/-- **Two verified zeros above `T`.** -/
theorem two_zeros_of_gap (Z : Spectrum ι) {G : ℝ → ℝ} {tG H G₀ T : ℝ} (hZG : ZeroGap Z G tG H)
    (hPT : PlattTrudgian Z H) (htG : 0 ≤ tG) (hG : ∀ t, tG ≤ t → G t ≤ G₀) (hG₀ : 0 ≤ G₀)
    (hT : tG ≤ T) (hTH : T + 2 * G₀ + 1 ≤ H) :
    ∃ (i₁ i₂ : ι) (γ₁ γ₂ : ℝ), i₁ ≠ i₂ ∧ Z.γ i₁ = (γ₁ : ℂ) ∧ Z.γ i₂ = (γ₂ : ℂ)
      ∧ T ≤ γ₁ ∧ γ₁ ≤ T + G₀ ∧ γ₁ + 1 ≤ γ₂ ∧ γ₂ ≤ γ₁ + 1 + G₀ := by
  obtain ⟨i₁, a1, a2⟩ := hZG.gap T hT (by linarith [hG T hT])
  have b1 : (Z.γ i₁).re ≤ T + G₀ := a2.trans (by linarith [hG T hT])
  have hT' : tG ≤ (Z.γ i₁).re + 1 := by linarith
  obtain ⟨i₂, c1, c2⟩ := hZG.gap ((Z.γ i₁).re + 1) hT' (by linarith [hG _ hT'])
  have d1 : (Z.γ i₂).re ≤ (Z.γ i₁).re + 1 + G₀ := c2.trans (by linarith [hG _ hT'])
  have real : ∀ i, 0 ≤ (Z.γ i).re → (Z.γ i).re ≤ H → Z.γ i = (((Z.γ i).re : ℝ) : ℂ) := by
    intro i h0 hH
    have him := hPT.real i (by rw [abs_of_nonneg h0]; exact hH)
    exact Complex.ext (by simp) (by simp [him])
  refine ⟨i₁, i₂, (Z.γ i₁).re, (Z.γ i₂).re, ?_, real i₁ (by linarith) (by linarith),
    real i₂ (by linarith) (by linarith), a1, b1, c1, d1⟩
  intro e
  rw [e] at c1
  linarith

/-- **Close centres, any two real zeros.** -/
theorem lowNear_of_two_zeros (Z : Spectrum ι) {ν : ℝ → ℝ} {H S m h d R γ₁ γ₂ : ℝ} {i₁ i₂ : ι}
    (hC : TrudgianWindowCount Z ν H) (hS : 0 < S) (hh : 0 < h) (hhS : h ≤ S)
    (hd : S ≤ d) (hcen : |m| + h ≤ H - d) (hν0 : ∀ n : ℕ, 0 ≤ ν (H + n))
    (hsum : Summable (fun n : ℕ => ν (H + n) * ((1 + 2 * (d + n) ^ 2 / S ^ 2) * Real.exp (-((d + n) ^ 2) / S ^ 2))))
    (hne : i₁ ≠ i₂) (hγ₁ : Z.γ i₁ = (γ₁ : ℂ)) (hγ₂ : Z.γ i₂ = (γ₂ : ℂ))
    (hgap : 1 ≤ (γ₂ - γ₁) ^ 2) (hq : (γ₁ - m) ^ 2 + (γ₂ - m) ^ 2 ≤ R)
    (hnum : 4 * (8 * Real.exp (1 / (4 * S ^ 2)) * (1 + (2 * S ^ 2 + 1 / 4) / S ^ 2)
          * ∑' n : ℕ, ν (H + n) * ((1 + 2 * (d + n) ^ 2 / S ^ 2) * Real.exp (-((d + n) ^ 2) / S ^ 2)))
        ≤ Real.exp (-1) * Real.exp (-R / S ^ 2) / (2 * S ^ 2 + R)) :
    LowNear Z S H m h := by
  have hS2 : (0 : ℝ) < S ^ 2 := by positivity
  set sν : ℝ := ∑' n : ℕ, ν (H + n) * ((1 + 2 * (d + n) ^ 2 / S ^ 2) * Real.exp (-((d + n) ^ 2) / S ^ 2)) with hsdef
  have hs0 : 0 ≤ sν := tsum_nonneg fun n => mul_nonneg (hν0 n) (by positivity)
  refine ⟨hhS, i₁, i₂, γ₁, γ₂,
    4 * (8 * Real.exp (1 / (4 * S ^ 2)) * (1 + (2 * h ^ 2 + 1 / 4) / S ^ 2) * sν),
    hne, hγ₁, hγ₂, ?_, fun x y => far_sum_trudgian Z hC hS hh.le hd hcen hsum x y⟩
  have hc : 1 + (2 * h ^ 2 + 1 / 4) / S ^ 2 ≤ 1 + (2 * S ^ 2 + 1 / 4) / S ^ 2 := by
    have : h ^ 2 ≤ S ^ 2 := by nlinarith
    rw [add_le_add_iff_left, div_le_div_iff_of_pos_right hS2]
    linarith
  have hE4 : 0 ≤ 8 * Real.exp (1 / (4 * S ^ 2)) := by positivity
  have hstep : 4 * (8 * Real.exp (1 / (4 * S ^ 2)) * (1 + (2 * h ^ 2 + 1 / 4) / S ^ 2) * sν)
      ≤ 4 * (8 * Real.exp (1 / (4 * S ^ 2)) * (1 + (2 * S ^ 2 + 1 / 4) / S ^ 2) * sν) := by
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc hE4) hs0
    linarith
  refine hstep.trans (hnum.trans ?_)
  set u₁ : ℝ := γ₁ - m with hu₁
  set u₂ : ℝ := γ₂ - m with hu₂
  have hq0 : 0 ≤ u₁ ^ 2 + u₂ ^ 2 := by positivity
  have hR0 : 0 ≤ R := hq0.trans hq
  have hE : Real.exp (-1) ≤ Real.exp (-(h ^ 2 / S ^ 2)) := by
    apply Real.exp_le_exp.mpr
    have : h ^ 2 / S ^ 2 ≤ 1 := by rw [div_le_one hS2]; nlinarith
    linarith
  have hw : Real.exp (-R / S ^ 2)
      ≤ Real.exp (-(u₁ ^ 2) / S ^ 2) * Real.exp (-(u₂ ^ 2) / S ^ 2) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have e : -(u₁ ^ 2) / S ^ 2 + -(u₂ ^ 2) / S ^ 2 = -(u₁ ^ 2 + u₂ ^ 2) / S ^ 2 := by ring
    rw [e, div_le_div_iff_of_pos_right hS2]
    linarith
  have hΔ : 1 / S ^ 2 ≤ (γ₂ - γ₁) ^ 2 / S ^ 2 := by
    rw [div_le_div_iff_of_pos_right hS2]; exact hgap
  have hnum0 : Real.exp (-1) * Real.exp (-R / S ^ 2) * (1 / S ^ 2)
      ≤ Real.exp (-(h ^ 2 / S ^ 2))
        * (Real.exp (-(u₁ ^ 2) / S ^ 2) * Real.exp (-(u₂ ^ 2) / S ^ 2))
        * ((γ₂ - γ₁) ^ 2 / S ^ 2) := by
    have p1 := mul_le_mul hE hw (Real.exp_pos _).le (Real.exp_pos _).le
    exact mul_le_mul p1 hΔ (by positivity) (by positivity)
  have hnum0' : 0 ≤ Real.exp (-(h ^ 2 / S ^ 2))
        * (Real.exp (-(u₁ ^ 2) / S ^ 2) * Real.exp (-(u₂ ^ 2) / S ^ 2))
        * ((γ₂ - γ₁) ^ 2 / S ^ 2) := by positivity
  have hden : 0 < 2 + (u₁ ^ 2 + u₂ ^ 2) / S ^ 2 := by positivity
  have hden₀ : 0 < 2 + R / S ^ 2 := by positivity
  have hdle : 2 + (u₁ ^ 2 + u₂ ^ 2) / S ^ 2 ≤ 2 + R / S ^ 2 := by
    rw [add_le_add_iff_left, div_le_div_iff_of_pos_right hS2]; exact hq
  have e0 : Real.exp (-1) * Real.exp (-R / S ^ 2) / (2 * S ^ 2 + R)
      = Real.exp (-1) * Real.exp (-R / S ^ 2) * (1 / S ^ 2) / (2 + R / S ^ 2) := by
    field_simp
  rw [e0, div_le_div_iff₀ hden₀ hden]
  exact mul_le_mul hnum0 hdle hden.le hnum0'

/-- The margin of two real zeros, each read by its own centre, bounded below via their distances. -/
lemma mu_far_lower {S h m R γ₁ γ₂ : ℝ} (hS : 0 < S) (hhS : S ≤ h) (hgap : γ₁ + 1 ≤ γ₂)
    (hq : (γ₁ - (m - h)) ^ 2 + (γ₂ - (m + h)) ^ 2 ≤ R) :
    Real.exp (-R / S ^ 2) * (1 - Real.exp (-(2 / S))) ^ 2 / 8
      ≤ (Real.exp (-((γ₁ - (m - h)) ^ 2) / (2 * S ^ 2))
          * Real.exp (-((γ₂ - (m + h)) ^ 2) / (2 * S ^ 2))
          * (1 - Real.exp (-(2 * h * (γ₂ - γ₁) / S ^ 2)))) ^ 2 / 8 := by
  have hh : 0 < h := hS.trans_le hhS
  have hS2 : (0 : ℝ) < S ^ 2 := by positivity
  set v₁ : ℝ := γ₁ - (m - h) with hv₁
  set v₂ : ℝ := γ₂ - (m + h) with hv₂
  have hα : Real.exp (-R / (2 * S ^ 2))
      ≤ Real.exp (-(v₁ ^ 2) / (2 * S ^ 2)) * Real.exp (-(v₂ ^ 2) / (2 * S ^ 2)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have e : -(v₁ ^ 2) / (2 * S ^ 2) + -(v₂ ^ 2) / (2 * S ^ 2)
        = -(v₁ ^ 2 + v₂ ^ 2) / (2 * S ^ 2) := by ring
    rw [e, div_le_div_iff_of_pos_right (by positivity)]
    linarith
  have hexp : Real.exp (-(2 * h * (γ₂ - γ₁) / S ^ 2)) ≤ Real.exp (-(2 / S)) := by
    apply Real.exp_le_exp.mpr
    have h1 : 2 / S ≤ 2 * h * (γ₂ - γ₁) / S ^ 2 := by
      rw [div_le_div_iff₀ hS hS2]
      nlinarith [mul_le_mul hhS (by linarith : (1 : ℝ) ≤ γ₂ - γ₁) zero_le_one hh.le]
    linarith
  have h1m0 : 0 ≤ 1 - Real.exp (-(2 / S)) := by
    have : Real.exp (-(2 / S)) ≤ 1 := Real.exp_le_one_iff.mpr (by
      have : 0 < 2 / S := by positivity
      linarith)
    linarith
  have h1m : 1 - Real.exp (-(2 / S)) ≤ 1 - Real.exp (-(2 * h * (γ₂ - γ₁) / S ^ 2)) := by linarith
  have hprod : Real.exp (-R / (2 * S ^ 2)) * (1 - Real.exp (-(2 / S)))
      ≤ Real.exp (-(v₁ ^ 2) / (2 * S ^ 2)) * Real.exp (-(v₂ ^ 2) / (2 * S ^ 2))
        * (1 - Real.exp (-(2 * h * (γ₂ - γ₁) / S ^ 2))) :=
    mul_le_mul hα h1m h1m0 (by positivity)
  have hprod0 : 0 ≤ Real.exp (-R / (2 * S ^ 2)) * (1 - Real.exp (-(2 / S))) := by positivity
  have hsq := pow_le_pow_left₀ hprod0 hprod 2
  have e : (Real.exp (-R / (2 * S ^ 2)) * (1 - Real.exp (-(2 / S)))) ^ 2
      = Real.exp (-R / S ^ 2) * (1 - Real.exp (-(2 / S))) ^ 2 := by
    rw [mul_pow, pow_two (Real.exp (-R / (2 * S ^ 2))), ← Real.exp_add]
    congr 2
    field_simp
    ring
  rw [e] at hsq
  linarith

/-- **Distant centres, any two real zeros.** -/
theorem lowFar_of_two_zeros (Z : Spectrum ι) {ν : ℝ → ℝ} {H S m h d R γ₁ γ₂ : ℝ} {i₁ i₂ : ι}
    (hC : TrudgianWindowCount Z ν H) (hS : 0 < S) (hhS : S ≤ h)
    (hd : S ≤ d) (hcen : |m| + h ≤ H - d) (hH : 0 ≤ H) (hν0 : ∀ n : ℕ, 0 ≤ ν (H + n))
    (hsum : Summable (fun n : ℕ => ν (H + n) * ((1 + 2 * (d + n) ^ 2 / S ^ 2) * Real.exp (-((d + n) ^ 2) / S ^ 2))))
    (hne : i₁ ≠ i₂) (hγ₁ : Z.γ i₁ = (γ₁ : ℂ)) (hγ₂ : Z.γ i₂ = (γ₂ : ℂ))
    (hgap : γ₁ + 1 ≤ γ₂) (hq : (γ₁ - (m - h)) ^ 2 + (γ₂ - (m + h)) ^ 2 ≤ R)
    (hnum : 4 * (8 * Real.exp (1 / (4 * S ^ 2)) * (1 + (2 * H ^ 2 + 1 / 4) / S ^ 2)
          * ∑' n : ℕ, ν (H + n) * ((1 + 2 * (d + n) ^ 2 / S ^ 2) * Real.exp (-((d + n) ^ 2) / S ^ 2)))
        ≤ Real.exp (-R / S ^ 2) * (1 - Real.exp (-(2 / S))) ^ 2 / 8) :
    LowFar Z S H m h := by
  have hh : 0 < h := hS.trans_le hhS
  have hS2 : (0 : ℝ) < S ^ 2 := by positivity
  set sν : ℝ := ∑' n : ℕ, ν (H + n) * ((1 + 2 * (d + n) ^ 2 / S ^ 2) * Real.exp (-((d + n) ^ 2) / S ^ 2)) with hsdef
  have hs0 : 0 ≤ sν := tsum_nonneg fun n => mul_nonneg (hν0 n) (by positivity)
  refine ⟨i₁, i₂, γ₁, γ₂,
    4 * (8 * Real.exp (1 / (4 * S ^ 2)) * (1 + (2 * h ^ 2 + 1 / 4) / S ^ 2) * sν),
    hne, hγ₁, hγ₂, ?_, fun x y => far_sum_trudgian Z hC hS hh.le hd hcen hsum x y⟩
  have hhH : h ≤ H := by linarith [abs_nonneg m, hS.le]
  have hc : 1 + (2 * h ^ 2 + 1 / 4) / S ^ 2 ≤ 1 + (2 * H ^ 2 + 1 / 4) / S ^ 2 := by
    have : h ^ 2 ≤ H ^ 2 := by nlinarith
    rw [add_le_add_iff_left, div_le_div_iff_of_pos_right hS2]
    linarith
  have hE4 : 0 ≤ 8 * Real.exp (1 / (4 * S ^ 2)) := by positivity
  have hstep : 4 * (8 * Real.exp (1 / (4 * S ^ 2)) * (1 + (2 * h ^ 2 + 1 / 4) / S ^ 2) * sν)
      ≤ 4 * (8 * Real.exp (1 / (4 * S ^ 2)) * (1 + (2 * H ^ 2 + 1 / 4) / S ^ 2) * sν) := by
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc hE4) hs0
    linarith
  refine hstep.trans (hnum.trans ?_)
  exact mu_far_lower hS hhS hgap hq




end Topimatic.LowNearField

