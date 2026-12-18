/- Principal attachment: T14; location: Proof.
Used by the 33 anchors: none (Corollary R.1, the explicit one-translate witness, with multiplicity). -/
import Proof.«7_The_E_cycle».«73_Convergence».T14_02_NegativeWitness
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_33_QuantitativeDetection

/-! # Corollary R.1: the explicit one-translate witness

For a zero `ρ₁` off the line, `γ₁ = x₁ + iδ₁`, of multiplicity `m`, at the centre `c = x₁ + t` and the
quarter-turn width `S² = 2tδ₁/π`, the pair `{ρ₁, 1 − ρ̄₁}` contributes exactly
`−2m e^{(δ₁² − t²)/S²}`. Hence `k_S(c) < 0` as soon as
`N_c = Σ_{ρ ∉ pair} e^{(δ_ρ² − (x_ρ − c)²)/S²} < 2m e^{(δ₁² − t²)/S²}`. No `sorry`, no `axiom`. -/

open Complex Filter Topology

namespace Topimatic.ConvergenceFull

variable {ι : Type*}

/-- The fibre of `γ₁` is a nontrivial zero. -/
lemma isNT_of_index (Z : Spectrum ι) {i₀ : ι} {w : ℂ} (h : Z.γ i₀ = w) :
    ZetaSpectrum.IsNT (1 / 2 + I * w) := by
  have hz := Z.zero i₀
  have hs := abs_lt.mp (Z.strip i₀)
  rw [h] at hz hs
  refine ⟨hz, ?_, ?_⟩ <;>
    simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul,
      zero_sub, Complex.div_re] <;> norm_num <;> linarith [hs.1, hs.2]

/-- **Corollary R.1 (explicit one-translate witness).** `m` is the multiplicity of `γ₁ = x₁ + iδ₁`.
The pair contributes `−2m e^{(δ₁² − t²)/S²}`, and `k_S(x₁ + t) < 0` as soon as `N_c` is smaller
than `2m e^{(δ₁² − t²)/S²}`. -/
theorem one_translate_witness (Z : Spectrum ι) (x₁ δ t S : ℝ) (hδ : 0 < δ) (ht : 0 < t)
    (hS : 0 < S) (hst : S ^ 2 = 2 * t * δ / Real.pi) (i₀ : ι) (hi₀ : Z.γ i₀ = x₁ + δ * I) :
    let w : ℂ := x₁ + δ * I
    let m : ℝ := Nat.card {i // Z.γ i = w}
    let P : Set ι := {i | Z.γ i = w ∨ Z.γ i = (starRingEnd ℂ) w}
    let N : ℝ := ∑' i, Pᶜ.indicator
      (fun i => Real.exp (((Z.γ i).im ^ 2 - ((Z.γ i).re - (x₁ + t)) ^ 2) / S ^ 2)) i
    (∑' i, P.indicator (kterm Z.γ S (x₁ + t)) i = -2 * m * Real.exp ((δ ^ 2 - t ^ 2) / S ^ 2)) ∧
      (N < 2 * m * Real.exp ((δ ^ 2 - t ^ 2) / S ^ 2) → k Z.γ S (x₁ + t) < 0) := by
  classical
  intro w m P N
  set c : ℝ := x₁ + t with hc
  set E : ℝ := Real.exp ((δ ^ 2 - t ^ 2) / S ^ 2) with hE
  have hw' : (starRingEnd ℂ) w = x₁ + ((-δ : ℝ) : ℂ) * I := by
    simp only [w, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
  have hne : w ≠ (starRingEnd ℂ) w := by
    intro h
    have := congrArg Complex.im h
    simp only [w, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, Complex.I_re, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I,
      Complex.neg_im, mul_zero, mul_one, zero_add, add_zero, mul_neg] at this
    linarith
  have hNT := isNT_of_index Z hi₀
  have hmconj : (Nat.card {i // Z.γ i = (starRingEnd ℂ) w} : ℝ) = m := by
    simp only [m]; exact_mod_cast card_fib_conj Z w hNT
  -- each index of the pair contributes `−E`
  have hpair : ∀ i ∈ P, kterm Z.γ S c i = -E := by
    intro i hi
    rcases hi with h | h
    · simp only [kterm, hc, h, w]
      rw [show ((x₁ + t : ℝ) : ℂ) = ((x₁ + t : ℝ) : ℂ) from rfl]
      exact pair_term x₁ t δ S δ hS.ne' hst ht hδ (Or.inl rfl)
    · simp only [kterm, hc, h, hw']
      exact pair_term x₁ t δ S (-δ) hS.ne' hst ht hδ (Or.inr rfl)
  -- the pair part, through the fibres
  have hind : ∀ i, P.indicator (kterm Z.γ S c) i = -E * (eFib Z w i + eFib Z ((starRingEnd ℂ) w) i) := by
    intro i
    rw [Set.indicator_apply]
    by_cases h1 : Z.γ i = w
    · have h2 : Z.γ i ≠ (starRingEnd ℂ) w := fun h => hne (h1.symm.trans h)
      have hmem : i ∈ P := Or.inl h1
      rw [if_pos hmem, hpair i hmem]
      simp [eFib, h1, hne]
    · by_cases h2 : Z.γ i = (starRingEnd ℂ) w
      · have hmem : i ∈ P := Or.inr h2
        rw [if_pos hmem, hpair i hmem]
        simp [eFib, h2, Ne.symm hne]
      · have hP : i ∉ P := by simp [P, h1, h2]
        rw [if_neg hP]
        simp [eFib, h1, h2]
  have hpairSum : HasSum (P.indicator (kterm Z.γ S c)) (-2 * m * E) := by
    have := ((hasSum_eFib Z w).add (hasSum_eFib Z ((starRingEnd ℂ) w))).mul_left (-E)
    rw [hmconj] at this
    convert this using 1
    · funext i; exact hind i
    · simp only [m]; ring
  refine ⟨hpairSum.tsum_eq, fun hN => ?_⟩
  -- the other zeros
  set u : ι → ℝ := fun i => Real.exp (((Z.γ i).im ^ 2 - ((Z.γ i).re - c) ^ 2) / S ^ 2) with hu
  have hus : Summable u := by
    have h := (summable_gauss Z (1 / S ^ 2) c (by positivity)).mul_left
      (Real.exp (1 / (4 * S ^ 2)))
    refine h.of_nonneg_of_le (fun i => (Real.exp_pos _).le) (fun i => ?_)
    rw [hu]; simp only
    rw [← Real.exp_add, Real.exp_le_exp]
    have hv : (Z.γ i).im ^ 2 ≤ 1 / 4 := by
      have := Z.strip i
      nlinarith [abs_nonneg (Z.γ i).im, sq_abs (Z.γ i).im]
    have : (Z.γ i).im ^ 2 / S ^ 2 ≤ (1 / 4) / S ^ 2 := div_le_div_of_nonneg_right hv (by positivity)
    rw [show 1 / (4 * S ^ 2) = (1 / 4) / S ^ 2 by field_simp]
    have e1 : ((Z.γ i).im ^ 2 - ((Z.γ i).re - c) ^ 2) / S ^ 2
        = (Z.γ i).im ^ 2 / S ^ 2 + -((Z.γ i).re - c) ^ 2 * (1 / S ^ 2) := by ring
    rw [e1]; linarith
  have hterm : ∀ i, kterm Z.γ S c i ≤ P.indicator (kterm Z.γ S c) i + Pᶜ.indicator u i := by
    intro i
    rw [Set.indicator_apply, Set.indicator_apply]
    by_cases hi : i ∈ P
    · have hi' : i ∉ Pᶜ := by simpa using hi
      rw [if_pos hi, if_neg hi']; simp
    · have hi' : i ∈ Pᶜ := by simpa using hi
      rw [if_neg hi, if_pos hi', zero_add]
      have h := kterm_le_im (Z.γ i) c S
      simp only [kterm, hu]
      rw [← Real.exp_add] at h
      convert h using 2; ring
  have hk : k Z.γ S c ≤ -2 * m * E + N := by
    rw [k_eq_tsum_kterm]
    calc ∑' i, kterm Z.γ S c i ≤ ∑' i, (P.indicator (kterm Z.γ S c) i + Pᶜ.indicator u i) :=
          Summable.tsum_le_tsum hterm (summable_kterm Z S c hS.ne')
            (hpairSum.summable.add (hus.indicator _))
      _ = -2 * m * E + N := by
          rw [Summable.tsum_add hpairSum.summable (hus.indicator _), hpairSum.tsum_eq]
  linarith


end Topimatic.ConvergenceFull
