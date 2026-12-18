/- Principal attachment: T6; location: Proof.
Used by the 33 anchors: none (outside the closure of the 33 anchors).
Role: support of T6, attached to its link of the schema path; not a proved step of the path. -/
import Proof.«1_Framework».T01_01_Foundation

/-! The smoothed density `k_S` is Lipschitz in the centre on every bounded interval.

  * `lipschitz_k`: for `S > 0` and `R ≥ 0`, there is `L ≥ 0` such that
      `|k_S(c₁) − k_S(c₂)| ≤ L · |c₁ − c₂|`  for `|c₁|, |c₂| ≤ R`.

Proof. Each term `c ↦ exp(−(γ − c)²/S²)` has derivative `exp(…) · 2(γ − c)/S²`, of norm at
most `(2(S + 1)/S²) e^{1/4S²} e^{R²/2S²} · e^{−x²/4S²}` on `[−R, R]` (`x = Re γ`), by
`|u| ≤ S e^{u²/2S²}`. The sum converges by the density of the spectrum. -/

noncomputable section

open Complex

namespace Topimatic.LipschitzK

variable {ι : Type*}

/-- The complex term. -/
def φ (γ : ℂ) (S : ℝ) (c : ℝ) : ℂ := Complex.exp (-((γ - c) ^ 2) / (S : ℂ) ^ 2)

lemma hasDerivAt_φ (γ : ℂ) (S c : ℝ) :
    HasDerivAt (φ γ S) (φ γ S c * (2 * (γ - c) / (S : ℂ) ^ 2)) c := by
  have h0 : HasDerivAt (fun t : ℝ => ((t : ℝ) : ℂ)) 1 c := (hasDerivAt_id c).ofReal_comp
  have h1 : HasDerivAt (fun t : ℝ => γ - (t : ℂ)) (-1) c := by
    simpa using h0.const_sub γ
  have h2 := ((h1.pow 2).neg.div_const ((S : ℂ) ^ 2)).cexp
  unfold φ
  convert h2 using 1
  simp only [Pi.neg_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  ring

lemma re_exponent (γ : ℂ) (S c : ℝ) :
    (-((γ - c) ^ 2) / (S : ℂ) ^ 2).re = (γ.im ^ 2 - (γ.re - c) ^ 2) / S ^ 2 := by
  have e : ((S : ℂ) ^ 2) = ((S ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [e, Complex.div_ofReal_re]
  congr 1
  simp [pow_two, Complex.mul_re]

lemma abs_le_exp_half_sq (t : ℝ) : |t| ≤ Real.exp (t ^ 2 / 2) := by
  have h1 : t ^ 2 / 2 + 1 ≤ Real.exp (t ^ 2 / 2) := Real.add_one_le_exp _
  have h2 : |t| ≤ t ^ 2 / 2 + 1 := by
    have := sq_nonneg (|t| - 1)
    have e : |t| ^ 2 = t ^ 2 := sq_abs t
    nlinarith
  exact h2.trans h1

/-- The Lipschitz constant of the term of ordinate `x`, on `[−R, R]`. -/
def Cst (S R x : ℝ) : ℝ :=
  2 * (S + 1) / S ^ 2 * Real.exp (1 / (4 * S ^ 2)) * Real.exp (R ^ 2 / (2 * S ^ 2))
    * Real.exp (-(1 / (4 * S ^ 2)) * x ^ 2)

lemma norm_deriv_le {γ : ℂ} (hγ : |γ.im| < 1 / 2) {S R c : ℝ} (hS : 0 < S) (hc : |c| ≤ R) :
    ‖φ γ S c * (2 * (γ - c) / (S : ℂ) ^ 2)‖ ≤ Cst S R γ.re := by
  have hS2 : 0 < S ^ 2 := by positivity
  set u : ℝ := γ.re - c with hu
  -- the norm of the exponential
  have hφ : ‖φ γ S c‖ = Real.exp ((γ.im ^ 2 - u ^ 2) / S ^ 2) := by
    unfold φ
    rw [Complex.norm_exp, re_exponent γ S c]
  -- the norm of the factor
  have hfac : ‖(2 * (γ - c) / (S : ℂ) ^ 2 : ℂ)‖ ≤ 2 * (|u| + 1 / 2) / S ^ 2 := by
    rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have h2 : ‖(2 : ℂ)‖ = 2 := by simp
    rw [h2]
    apply div_le_div_of_nonneg_right _ hS2.le
    have hn : ‖γ - (c : ℂ)‖ ≤ |u| + 1 / 2 := by
      have h := Complex.norm_le_abs_re_add_abs_im (γ - (c : ℂ))
      have hre : (γ - (c : ℂ)).re = u := by simp [hu]
      have him : (γ - (c : ℂ)).im = γ.im := by simp
      rw [hre, him] at h
      linarith
    linarith
  -- |u| + 1/2 ≤ (S + 1) e^{u²/2S²}
  have hlin : |u| + 1 / 2 ≤ (S + 1) * Real.exp (u ^ 2 / (2 * S ^ 2)) := by
    have h1 := abs_le_exp_half_sq (u / S)
    have e1 : (u / S) ^ 2 / 2 = u ^ 2 / (2 * S ^ 2) := by field_simp
    rw [e1, abs_div, abs_of_pos hS, div_le_iff₀ hS] at h1
    have h3 : (1 : ℝ) ≤ Real.exp (u ^ 2 / (2 * S ^ 2)) := Real.one_le_exp (by positivity)
    nlinarith
  -- the exponent
  have him : γ.im ^ 2 ≤ 1 / 4 := by
    have := abs_lt.mp hγ
    nlinarith
  have hcR : c ^ 2 ≤ R ^ 2 := by
    calc c ^ 2 = |c| ^ 2 := (sq_abs c).symm
      _ ≤ R ^ 2 := pow_le_pow_left₀ (abs_nonneg c) hc 2
  have hx : γ.re ^ 2 / 2 - c ^ 2 ≤ u ^ 2 := by
    rw [hu]; nlinarith [sq_nonneg (γ.re - 2 * c)]
  have hexp : Real.exp ((γ.im ^ 2 - u ^ 2) / S ^ 2) * Real.exp (u ^ 2 / (2 * S ^ 2))
      ≤ Real.exp (1 / (4 * S ^ 2)) * Real.exp (R ^ 2 / (2 * S ^ 2))
        * Real.exp (-(1 / (4 * S ^ 2)) * γ.re ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have e : (γ.im ^ 2 - u ^ 2) / S ^ 2 + u ^ 2 / (2 * S ^ 2)
        = (γ.im ^ 2 - u ^ 2 / 2) / S ^ 2 := by field_simp; ring
    have e' : 1 / (4 * S ^ 2) + R ^ 2 / (2 * S ^ 2) + -(1 / (4 * S ^ 2)) * γ.re ^ 2
        = (1 / 4 + R ^ 2 / 2 - γ.re ^ 2 / 4) / S ^ 2 := by field_simp; ring
    rw [e, e']
    apply div_le_div_of_nonneg_right _ hS2.le
    linarith
  rw [norm_mul, hφ]
  have hE0 : 0 ≤ Real.exp ((γ.im ^ 2 - u ^ 2) / S ^ 2) := (Real.exp_pos _).le
  calc Real.exp ((γ.im ^ 2 - u ^ 2) / S ^ 2) * ‖(2 * (γ - c) / (S : ℂ) ^ 2 : ℂ)‖
      ≤ Real.exp ((γ.im ^ 2 - u ^ 2) / S ^ 2) * (2 * (|u| + 1 / 2) / S ^ 2) :=
        mul_le_mul_of_nonneg_left hfac hE0
    _ ≤ Real.exp ((γ.im ^ 2 - u ^ 2) / S ^ 2)
          * (2 * ((S + 1) * Real.exp (u ^ 2 / (2 * S ^ 2))) / S ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ hE0
        apply div_le_div_of_nonneg_right _ hS2.le
        linarith
    _ = 2 * (S + 1) / S ^ 2
          * (Real.exp ((γ.im ^ 2 - u ^ 2) / S ^ 2) * Real.exp (u ^ 2 / (2 * S ^ 2))) := by ring
    _ ≤ 2 * (S + 1) / S ^ 2 * (Real.exp (1 / (4 * S ^ 2)) * Real.exp (R ^ 2 / (2 * S ^ 2))
          * Real.exp (-(1 / (4 * S ^ 2)) * γ.re ^ 2)) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = Cst S R γ.re := by unfold Cst; ring

/-- Each term is Lipschitz on `[−R, R]`. -/
lemma kterm_lipschitz (Z : Spectrum ι) {S R : ℝ} (hS : 0 < S) (i : ι) {c₁ c₂ : ℝ}
    (h₁ : |c₁| ≤ R) (h₂ : |c₂| ≤ R) :
    |kterm Z.γ S c₁ i - kterm Z.γ S c₂ i| ≤ Cst S R (Z.γ i).re * |c₁ - c₂| := by
  have hconv : Convex ℝ (Set.Icc (-R) R) := convex_Icc _ _
  have hd : ∀ x ∈ Set.Icc (-R) R, HasDerivWithinAt (φ (Z.γ i) S)
      (φ (Z.γ i) S x * (2 * (Z.γ i - x) / (S : ℂ) ^ 2)) (Set.Icc (-R) R) x :=
    fun x _ => (hasDerivAt_φ (Z.γ i) S x).hasDerivWithinAt
  have hb : ∀ x ∈ Set.Icc (-R) R,
      ‖φ (Z.γ i) S x * (2 * (Z.γ i - x) / (S : ℂ) ^ 2)‖ ≤ Cst S R (Z.γ i).re :=
    fun x hx => norm_deriv_le (Z.strip i) hS (abs_le.mpr ⟨hx.1, hx.2⟩)
  have h := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
    (Set.mem_Icc.mpr (abs_le.mp h₂)) (Set.mem_Icc.mpr (abs_le.mp h₁))
  have hre : kterm Z.γ S c₁ i - kterm Z.γ S c₂ i
      = (φ (Z.γ i) S c₁ - φ (Z.γ i) S c₂).re := by
    rw [Complex.sub_re]; rfl
  rw [hre, ← Real.norm_eq_abs (c₁ - c₂)]
  exact (Complex.abs_re_le_norm _).trans h

/-- **The smoothed density is Lipschitz in the centre on `[−R, R]`.** -/
theorem lipschitz_k (Z : Spectrum ι) {S : ℝ} (hS : 0 < S) (R : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ c₁ c₂ : ℝ, |c₁| ≤ R → |c₂| ≤ R →
      |k Z.γ S c₁ - k Z.γ S c₂| ≤ L * |c₁ - c₂| := by
  have hsum : Summable (fun i => Cst S R (Z.γ i).re) := by
    unfold Cst
    exact (Z.density (1 / (4 * S ^ 2)) (by positivity)).mul_left _
  have hC0 : ∀ i, 0 ≤ Cst S R (Z.γ i).re := fun i => by unfold Cst; positivity
  refine ⟨∑' i, Cst S R (Z.γ i).re, tsum_nonneg hC0, fun c₁ c₂ h₁ h₂ => ?_⟩
  have s₁ := summable_kterm Z S c₁ hS.ne'
  have s₂ := summable_kterm Z S c₂ hS.ne'
  rw [k_eq_tsum_kterm, k_eq_tsum_kterm, ← s₁.tsum_sub s₂, ← tsum_mul_right]
  have hbd : ∀ i, |kterm Z.γ S c₁ i - kterm Z.γ S c₂ i| ≤ Cst S R (Z.γ i).re * |c₁ - c₂| :=
    fun i => kterm_lipschitz Z hS i h₁ h₂
  have hsr : Summable (fun i => Cst S R (Z.γ i).re * |c₁ - c₂|) := hsum.mul_right _
  have hsa : Summable (fun i => |kterm Z.γ S c₁ i - kterm Z.γ S c₂ i|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hbd hsr
  calc |∑' i, (kterm Z.γ S c₁ i - kterm Z.γ S c₂ i)|
      ≤ ∑' i, |kterm Z.γ S c₁ i - kterm Z.γ S c₂ i| := by
        have := norm_tsum_le_tsum_norm (f := fun i => kterm Z.γ S c₁ i - kterm Z.γ S c₂ i)
          (by simpa [Real.norm_eq_abs] using hsa)
        simpa [Real.norm_eq_abs] using this
    _ ≤ ∑' i, Cst S R (Z.γ i).re * |c₁ - c₂| := Summable.tsum_le_tsum hbd hsa hsr

end Topimatic.LipschitzK

