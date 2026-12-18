/- Principal attachment: A7; location: Proof.
Used by the 33 anchors: none (Theorem A, point 4: the bound of the rest R). -/
import Proof.«7_The_E_cycle».«71_Presence».A07_03_ZeroCount

/-! # Theorem A, point 4: the bound of the rest `R`

For centres `c ≥ 0`,
`|R| ≤ (3ϖ/2S√π) e^{1/4S²} Σ_{c ∈ C} e^{−c²/S²} Σ_ρ e^{−(Re γ_ρ)²/S²}`.
The rest gathers the zeros of negative height (no zero has height `0`, `re_ne_zero`) and the cross
terms. For `x ≤ 0 ≤ c`, `(x − c)² ≥ x² + c²`; by the symmetry `γ ↦ −γ`, the zeros of negative height
carry half of `Σ_ρ e^{−x²/S²}`; and `|e^{−(γ² + c²)/S²}| ≤ e^{1/4S²} e^{−x²/S²} e^{−c²/S²}`.
No `sorry`, no `axiom`. -/

open Complex Topimatic

noncomputable section

namespace Topimatic.PresenceCount

variable {ι : Type*}

/-- The height weight `e^{−(Re γ)²/S²}`. -/
def heightWeight (Z : Spectrum ι) (S : ℝ) (i : ι) : ℝ := Real.exp (-((Z.γ i).re ^ 2) / S ^ 2)

lemma summable_heightWeight (Z : Spectrum ι) {S : ℝ} (hS : 0 < S) :
    Summable (heightWeight Z S) :=
  (summable_gauss Z (1 / S ^ 2) 0 (by positivity)).congr fun i => by
    unfold heightWeight; congr 1; ring

/-- The zeros of negative height carry half of the height weight. -/
lemma tsum_neg_height_half (Z : Spectrum ι) {S : ℝ} (hS : 0 < S) :
    ∑' i, (if 0 < (Z.γ i).re then 0 else heightWeight Z S i) = (∑' i, heightWeight Z S i) / 2 := by
  obtain ⟨e, he⟩ := (spectrum_symmetric Z).symm
  have hw := summable_heightWeight Z hS
  have hsN := thmA_summable_ite' hw (fun i => 0 < (Z.γ i).re)
  have hsP := thmA_summable_ite hw (fun i => 0 < (Z.γ i).re)
  have hweven : ∀ i, heightWeight Z S (e i) = heightWeight Z S i := by
    intro i; unfold heightWeight; rw [he i, Complex.neg_re, neg_sq]
  -- reindexing by `e` exchanges the two halves
  have hswap : ∑' i, (if 0 < (Z.γ i).re then 0 else heightWeight Z S i)
      = ∑' i, (if 0 < (Z.γ i).re then heightWeight Z S i else 0) := by
    rw [← e.tsum_eq]
    refine tsum_congr fun i => ?_
    rw [he i, Complex.neg_re, hweven i]
    have h0 := re_ne_zero Z i
    by_cases hp : 0 < (Z.γ i).re
    · rw [if_neg (by linarith), if_pos hp]
    · have hn : (Z.γ i).re < 0 := lt_of_le_of_ne (not_lt.mp hp) h0
      rw [if_pos (by linarith), if_neg hp]
  have hsplit : ∑' i, heightWeight Z S i
      = ∑' i, (if 0 < (Z.γ i).re then heightWeight Z S i else 0)
        + ∑' i, (if 0 < (Z.γ i).re then 0 else heightWeight Z S i) := by
    rw [← (hsP.hasSum.add hsN.hasSum).tsum_eq]
    exact tsum_congr fun i => by split_ifs <;> simp
  rw [hsplit, ← hswap]; ring

/-- A zero of non-positive height, at a centre `c ≥ 0`. -/
lemma norm_G_neg_height_le (Z : Spectrum ι) (S c : ℝ) (hc : 0 ≤ c) (i : ι)
    (hi : ¬ 0 < (Z.γ i).re) :
    ‖thmA_G S (Z.γ i - c)‖
      ≤ Real.exp (1 / (4 * S ^ 2)) * Real.exp (-(c ^ 2) / S ^ 2) * heightWeight Z S i := by
  refine (thmA_norm_Gz_le Z S c i).trans ?_
  have hx : (Z.γ i).re ≤ 0 := not_lt.mp hi
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  unfold heightWeight
  rw [← Real.exp_add, Real.exp_le_exp]
  have hS2 : 0 ≤ S ^ 2 := sq_nonneg S
  have hnum : -(((Z.γ i).re - c) ^ 2) ≤ -(c ^ 2) + -((Z.γ i).re ^ 2) := by
    nlinarith [mul_nonneg (neg_nonneg.mpr hx) hc]
  calc -(((Z.γ i).re - c) ^ 2) / S ^ 2 ≤ (-(c ^ 2) + -((Z.γ i).re ^ 2)) / S ^ 2 :=
        div_le_div_of_nonneg_right hnum hS2
    _ = _ := by rw [add_div]

/-- The cross term. -/
lemma norm_X_le (Z : Spectrum ι) (S c : ℝ) (i : ι) :
    ‖thmA_X S c (Z.γ i)‖
      ≤ Real.exp (1 / (4 * S ^ 2)) * Real.exp (-(c ^ 2) / S ^ 2) * heightWeight Z S i := by
  rw [thmA_X_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have := thmA_norm_G_le S (Z.γ i) (Z.strip i)
  unfold heightWeight
  calc Real.exp (-(c ^ 2) / S ^ 2) * ‖thmA_G S (Z.γ i)‖
      ≤ Real.exp (-(c ^ 2) / S ^ 2)
          * (Real.exp (1 / (4 * S ^ 2)) * Real.exp (-((Z.γ i).re ^ 2) / S ^ 2)) :=
        mul_le_mul_of_nonneg_left this (Real.exp_pos _).le
    _ = _ := by ring

/-- **Theorem A, point 4.** For centres `c ≥ 0`,
`|R| ≤ (3ϖ/2S√π) e^{1/4S²} Σ_{c ∈ C} e^{−c²/S²} Σ_ρ e^{−(Re γ_ρ)²/S²}`. -/
theorem rest_bound (Z : Spectrum ι) (S a h : ℝ) (hS : 0 < S) (hh : 0 < h) (C : Finset ℤ)
    (hC : ∀ n ∈ C, 0 ≤ thmA_cen a h n) :
    |restH Z S a h C|
      ≤ 3 * h / (2 * S * Real.sqrt Real.pi) * Real.exp (1 / (4 * S ^ 2))
        * (∑ n ∈ C, Real.exp (-(thmA_cen a h n ^ 2) / S ^ 2)) * ∑' i, heightWeight Z S i := by
  set E := Real.exp (1 / (4 * S ^ 2)) with hE
  set W := ∑' i, heightWeight Z S i with hW
  have hw := summable_heightWeight Z hS
  have hsq : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hK : 0 < h / (S * Real.sqrt Real.pi) := by positivity
  -- one centre
  have hone : ∀ n ∈ C,
      |(∑' i, if 0 < (Z.γ i).re then 0 else (thmA_G S (Z.γ i - thmA_cen a h n)).re)
        + ∑' i, (thmA_X S (thmA_cen a h n) (Z.γ i)).re|
      ≤ 3 / 2 * (E * Real.exp (-(thmA_cen a h n ^ 2) / S ^ 2) * W) := by
    intro n hn
    set c := thmA_cen a h n
    have hc := hC n hn
    set D := E * Real.exp (-(c ^ 2) / S ^ 2) with hD
    have hD0 : 0 ≤ D := by positivity
    have hG := thmA_summable_G Z S hS c
    have hX : Summable (fun i => thmA_X S c (Z.γ i)) :=
      Summable.of_norm_bounded (hw.mul_left D) (fun i => norm_X_le Z S c i)
    -- the negative heights
    have h1 : |∑' i, if 0 < (Z.γ i).re then 0 else (thmA_G S (Z.γ i - c)).re| ≤ D * (W / 2) := by
      have hsN := thmA_summable_ite' (thmA_re_summable hG) (fun i => 0 < (Z.γ i).re)
      have hb : ∀ i, |if 0 < (Z.γ i).re then 0 else (thmA_G S (Z.γ i - c)).re|
          ≤ D * (if 0 < (Z.γ i).re then 0 else heightWeight Z S i) := by
        intro i
        split_ifs with hp
        · simp
        · exact (Complex.abs_re_le_norm _).trans (norm_G_neg_height_le Z S c hc i hp)
      have hsb := (thmA_summable_ite' hw (fun i => 0 < (Z.γ i).re)).mul_left D
      calc |∑' i, if 0 < (Z.γ i).re then 0 else (thmA_G S (Z.γ i - c)).re|
          ≤ ∑' i, |if 0 < (Z.γ i).re then 0 else (thmA_G S (Z.γ i - c)).re| := by
            rw [← Real.norm_eq_abs]
            refine (norm_tsum_le_tsum_norm hsN.norm).trans (le_of_eq ?_)
            exact tsum_congr fun i => Real.norm_eq_abs _
        _ ≤ ∑' i, D * (if 0 < (Z.γ i).re then 0 else heightWeight Z S i) :=
            hsN.abs.tsum_le_tsum hb hsb
        _ = D * (W / 2) := by rw [tsum_mul_left, tsum_neg_height_half Z hS]
    -- the cross terms
    have h2 : |∑' i, (thmA_X S c (Z.γ i)).re| ≤ D * W := by
      have hXr := thmA_re_summable hX
      calc |∑' i, (thmA_X S c (Z.γ i)).re|
          ≤ ∑' i, |(thmA_X S c (Z.γ i)).re| := by
            rw [← Real.norm_eq_abs]
            refine (norm_tsum_le_tsum_norm hXr.norm).trans (le_of_eq ?_)
            exact tsum_congr fun i => Real.norm_eq_abs _
        _ ≤ ∑' i, D * heightWeight Z S i :=
            hXr.abs.tsum_le_tsum (fun i => (Complex.abs_re_le_norm _).trans (norm_X_le Z S c i))
              (hw.mul_left D)
        _ = D * W := tsum_mul_left
    calc _ ≤ D * (W / 2) + D * W := (abs_add_le _ _).trans (add_le_add h1 h2)
      _ = 3 / 2 * D * W := by ring
      _ = _ := by ring
  unfold restH
  rw [abs_mul, abs_of_pos hK]
  calc h / (S * Real.sqrt Real.pi) * |∑ n ∈ C,
        ((∑' i, if 0 < (Z.γ i).re then 0 else (thmA_G S (Z.γ i - thmA_cen a h n)).re)
          + ∑' i, (thmA_X S (thmA_cen a h n) (Z.γ i)).re)|
      ≤ h / (S * Real.sqrt Real.pi)
          * ∑ n ∈ C, 3 / 2 * (E * Real.exp (-(thmA_cen a h n ^ 2) / S ^ 2) * W) :=
        mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum hone)) hK.le
    _ = _ := by
        rw [← Finset.mul_sum, show ∑ n ∈ C, E * Real.exp (-(thmA_cen a h n ^ 2) / S ^ 2) * W
            = E * (∑ n ∈ C, Real.exp (-(thmA_cen a h n ^ 2) / S ^ 2)) * W by
          rw [Finset.mul_sum, Finset.sum_mul],
          show 3 * h / (2 * S * Real.sqrt Real.pi) = 3 / 2 * (h / (S * Real.sqrt Real.pi)) by
            field_simp]
        ring


end Topimatic.PresenceCount
