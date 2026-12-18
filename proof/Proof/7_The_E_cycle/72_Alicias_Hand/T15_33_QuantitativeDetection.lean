/- Principal attachment: T15; location: Proof.
Used by the 33 anchors: none (Theorem D of the article, stated in full). -/
import Proof.«1_Framework».T01_01_Foundation

/-! # Theorem D (quantitative detection)

Let `x₁ + iδ` (`0 < δ < ½`) be a zero, with its conjugate `x₁ − iδ`, and split the other zeros
into « near » ones, of deviation at most `δ`, and « far » ones. For `t > 0`, put `s² = 2tδ/π`,
`c = x₁ + t` and `u = Re γ − c`. Then
`k_s(c) ≤ e^{δ²/s²} [−2e^{−t²/s²} + Σ_near e^{−u²/s²}] + e^{1/(4s²)} Σ_far e^{−u²/s²}`.
Proof: for `γ − c = u + iv`, `|e^{−(γ−c)²/s²}| = e^{(v² − u²)/s²}`; the pair gives
`2e^{(δ² − t²)/s²} cos(2tδ/s²)` with `cos(2tδ/s²) = cos π = −1`; near zeros have `|v| ≤ δ`,
far zeros `|v| < ½`. No `sorry`, no `axiom`. -/

open Complex

namespace Topimatic

variable {ι : Type*}

/-- The modulus bound of one term: `Re e^{−(γ−c)²/s²} ≤ e^{(Im γ)²/s²} · e^{−(Re γ − c)²/s²}`. -/
lemma kterm_le_im (γ : ℂ) (c s : ℝ) :
    (Complex.exp (-((γ - c) ^ 2) / (s : ℂ) ^ 2)).re
      ≤ Real.exp (γ.im ^ 2 / s ^ 2) * Real.exp (-((γ.re - c) ^ 2) / s ^ 2) := by
  refine (Complex.re_le_norm _).trans ?_
  rw [Complex.norm_exp, ← Real.exp_add, Real.exp_le_exp]
  have hs2 : (s : ℂ) ^ 2 = ((s ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [hs2, Complex.div_ofReal_re, Complex.neg_re, pow_two, Complex.mul_re]
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
  apply le_of_eq
  ring

/-- The pair `x₁ ± iδ` at the centre `x₁ + t` and the width `s² = 2tδ/π`: each of the two zeros
contributes `−e^{(δ² − t²)/s²}`. -/
lemma pair_term (x₁ t δ s δ' : ℝ) (hs : s ≠ 0) (hst : s ^ 2 = 2 * t * δ / Real.pi)
    (ht : 0 < t) (hδ : 0 < δ) (hδ' : δ' = δ ∨ δ' = -δ) :
    (Complex.exp (-(((x₁ : ℂ) + δ' * I - ((x₁ + t : ℝ) : ℂ)) ^ 2) / (s : ℂ) ^ 2)).re
      = -Real.exp ((δ ^ 2 - t ^ 2) / s ^ 2) := by
  rw [zero_term s (x₁ + t) x₁ δ' hs]
  have hpi : 2 * t * δ / s ^ 2 = Real.pi := by
    rw [hst]
    have : 2 * t * δ ≠ 0 := by positivity
    field_simp
  rcases hδ' with rfl | rfl
  · have harg : -(2 * (x₁ - (x₁ + t)) * δ') / s ^ 2 = Real.pi := by rw [← hpi]; ring
    rw [harg, Real.cos_pi, mul_neg_one, neg_inj]; congr 1; ring
  · have harg : -(2 * (x₁ - (x₁ + t)) * -δ) / s ^ 2 = -Real.pi := by rw [← hpi]; ring
    rw [harg, Real.cos_neg, Real.cos_pi, mul_neg_one, neg_inj]; congr 1; ring

/-- **Theorem D (quantitative detection).** `i₀` and `j₀` index the zero `x₁ + iδ` and its
conjugate `x₁ − iδ`; `near` contains zeros of deviation at most `δ`; the far zeros are the others.
With `s² = 2tδ/π` and `c = x₁ + t`,
`k_s(c) ≤ e^{δ²/s²} [−2e^{−t²/s²} + Σ_near e^{−u²/s²}] + e^{1/(4s²)} Σ_far e^{−u²/s²}`,
`u = Re γ − c`. -/
theorem quantitative_detection (Z : Spectrum ι) (i₀ j₀ : ι) (hij : i₀ ≠ j₀) (x₁ δ t s : ℝ)
    (hδ : 0 < δ) (ht : 0 < t) (hs : 0 < s) (hst : s ^ 2 = 2 * t * δ / Real.pi)
    (hi : Z.γ i₀ = x₁ + δ * I) (hj : Z.γ j₀ = x₁ - δ * I)
    (near : Set ι) (hnear : ∀ i ∈ near, |(Z.γ i).im| ≤ δ) :
    k Z.γ s (x₁ + t)
      ≤ Real.exp (δ ^ 2 / s ^ 2) * (-2 * Real.exp (-(t ^ 2) / s ^ 2)
          + ∑' i, (near \ {i₀, j₀}).indicator
              (fun i => Real.exp (-(((Z.γ i).re - (x₁ + t)) ^ 2) / s ^ 2)) i)
        + Real.exp (1 / (4 * s ^ 2)) * ∑' i, (near ∪ {i₀, j₀})ᶜ.indicator
              (fun i => Real.exp (-(((Z.γ i).re - (x₁ + t)) ^ 2) / s ^ 2)) i := by
  classical
  set c : ℝ := x₁ + t with hc
  set w : ι → ℝ := fun i => Real.exp (-(((Z.γ i).re - c) ^ 2) / s ^ 2) with hw
  set P : ℝ := Real.exp ((δ ^ 2 - t ^ 2) / s ^ 2) with hP
  set e₁ : ℝ := Real.exp (δ ^ 2 / s ^ 2) with he₁
  set e₂ : ℝ := Real.exp (1 / (4 * s ^ 2)) with he₂
  set N : Set ι := near \ {i₀, j₀} with hN
  set F : Set ι := (near ∪ {i₀, j₀})ᶜ with hF
  set p : ι → ℝ := fun i => if i = i₀ ∨ i = j₀ then -P else 0 with hp
  have hwsum : Summable w := by
    have h := summable_gauss Z (1 / s ^ 2) c (by positivity)
    refine h.congr fun i => ?_
    simp only [hw, mul_one_div]
  have hpsum : Summable p := summable_of_ne_finset_zero (s := {i₀, j₀}) (fun i hi' => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi'
    simp [hp, hi'.1, hi'.2])
  set b : ι → ℝ := fun i => p i + e₁ * N.indicator w i + e₂ * F.indicator w i with hb
  have hbsum : Summable b :=
    (hpsum.add ((hwsum.indicator N).mul_left e₁)).add ((hwsum.indicator F).mul_left e₂)
  -- term by term
  have hterm : ∀ i, kterm Z.γ s c i ≤ b i := by
    intro i
    simp only [kterm, hb, hp]
    by_cases h0 : i = i₀
    · subst h0
      have hNi : i ∉ N := by simp [hN]
      have hFi : i ∉ F := by simp [hF]
      rw [if_pos (Or.inl rfl), Set.indicator_of_notMem hNi, Set.indicator_of_notMem hFi, hi]
      rw [pair_term x₁ t δ s δ hs.ne' hst ht hδ (Or.inl rfl)]
      simp [hP]
    by_cases h1 : i = j₀
    · subst h1
      have hNi : i ∉ N := by simp [hN]
      have hFi : i ∉ F := by simp [hF]
      rw [if_pos (Or.inr rfl), Set.indicator_of_notMem hNi, Set.indicator_of_notMem hFi, hj]
      have e : ((x₁ : ℂ) - δ * I) = (x₁ : ℂ) + ((-δ : ℝ) : ℂ) * I := by push_cast; ring
      rw [e, pair_term x₁ t δ s (-δ) hs.ne' hst ht hδ (Or.inr rfl)]
      simp [hP]
    rw [if_neg (by tauto)]
    have hle := kterm_le_im (Z.γ i) c s
    have hw0 : 0 ≤ w i := (Real.exp_pos _).le
    by_cases hn : i ∈ near
    · have hNi : i ∈ N := by simp [hN, hn, h0, h1]
      have hFi : i ∉ F := by simp [hF, hn]
      rw [Set.indicator_of_mem hNi, Set.indicator_of_notMem hFi]
      have hv : (Z.γ i).im ^ 2 ≤ δ ^ 2 := by
        have := hnear i hn
        nlinarith [abs_nonneg (Z.γ i).im, sq_abs (Z.γ i).im]
      have : Real.exp ((Z.γ i).im ^ 2 / s ^ 2) ≤ e₁ := by
        rw [he₁, Real.exp_le_exp]; exact div_le_div_of_nonneg_right hv (by positivity)
      have := mul_le_mul_of_nonneg_right this hw0
      simp only [hw] at this ⊢
      linarith
    · have hNi : i ∉ N := by simp [hN, hn]
      have hFi : i ∈ F := by simp [hF, hn, h0, h1]
      rw [Set.indicator_of_notMem hNi, Set.indicator_of_mem hFi]
      have hv : (Z.γ i).im ^ 2 ≤ 1 / 4 := by
        have := Z.strip i
        nlinarith [abs_nonneg (Z.γ i).im, sq_abs (Z.γ i).im]
      have : Real.exp ((Z.γ i).im ^ 2 / s ^ 2) ≤ e₂ := by
        rw [he₂, Real.exp_le_exp, show 1 / (4 * s ^ 2) = (1 / 4) / s ^ 2 by field_simp]
        exact div_le_div_of_nonneg_right hv (by positivity)
      have := mul_le_mul_of_nonneg_right this hw0
      simp only [hw] at this ⊢
      linarith
  have hk : k Z.γ s c ≤ ∑' i, b i := by
    rw [k_eq_tsum_kterm]
    exact Summable.tsum_le_tsum hterm (summable_kterm Z s c hs.ne') hbsum
  -- the sum of `b`
  have hpt : ∑' i, p i = -2 * P := by
    rw [tsum_eq_sum (s := {i₀, j₀}) (fun i hi' => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi'
      simp [hp, hi'.1, hi'.2]), Finset.sum_pair hij]
    simp [hp, hij, Ne.symm hij]; ring
  have hbt : ∑' i, b i = -2 * P + e₁ * ∑' i, N.indicator w i + e₂ * ∑' i, F.indicator w i := by
    simp only [hb]
    rw [Summable.tsum_add (hpsum.add ((hwsum.indicator N).mul_left e₁))
        ((hwsum.indicator F).mul_left e₂),
      Summable.tsum_add hpsum ((hwsum.indicator N).mul_left e₁), tsum_mul_left, tsum_mul_left, hpt]
  have hPe : P = e₁ * Real.exp (-(t ^ 2) / s ^ 2) := by
    rw [hP, he₁, ← Real.exp_add]; congr 1; ring
  calc k Z.γ s c ≤ ∑' i, b i := hk
    _ = e₁ * (-2 * Real.exp (-(t ^ 2) / s ^ 2) + ∑' i, N.indicator w i)
          + e₂ * ∑' i, F.indicator w i := by rw [hbt, hPe]; ring


end Topimatic
