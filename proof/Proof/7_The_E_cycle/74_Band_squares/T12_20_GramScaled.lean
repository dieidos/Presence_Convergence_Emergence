/- The weighted Gram certificate (diagonal scaling D W D), read by T12.
Principal attachment: T12; location: Proof.
Used by the 33 anchors: none. -/
import Proof.«7_The_E_cycle».«74_Band_squares».T12_17_GramBlocks

/-! # T12 · The weighted fallback: certify `D W D`, read `W`

When the radii of some rows are large compared with the margin, the row test of `gramCheck` may fail
where a ball Cholesky succeeds. The fallback scales the matrix by positive weights, `D = diag(w)`:
the boxes of `D W D` follow from those of `W` (`box_scaled`), the Gram certificate of `D W D` is read by
T12 (`gramCheck_blocks`), and `form_of_scaled` returns to `W`:
`μ ‖y‖² ≤ yᵀ (D W D) y` for every `y` gives `μ / w_max² · ‖x‖² ≤ xᵀ W x`.
No `sorry`, no `axiom`, no `native_decide`. -/

open Finset

namespace Topimatic.GramCertificate

/-- **From the scaled form back to `W`.** -/
theorem form_of_scaled (n : ℕ) (w : ℕ → ℝ) (hw : ∀ i < n, 0 < w i) (wmax : ℝ)
    (hwm : ∀ i < n, w i ≤ wmax) (μ : ℝ) (hμ : 0 ≤ μ) (W : ℕ → ℕ → ℝ)
    (h : ∀ y, μ * ∑ i ∈ range n, y i ^ 2 ≤ qform n (fun i j => w i * w j * W i j) y) (x : ℕ → ℝ) :
    μ / wmax ^ 2 * ∑ i ∈ range n, x i ^ 2 ≤ qform n W x := by
  set y : ℕ → ℝ := fun i => x i / w i with hy
  have hq : qform n (fun i j => w i * w j * W i j) y = qform n W x := by
    unfold qform
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
    have h1 := (hw i (mem_range.mp hi)).ne'
    have h2 := (hw j (mem_range.mp hj)).ne'
    simp only [hy]; field_simp
  have hs : ∑ i ∈ range n, x i ^ 2 / wmax ^ 2 ≤ ∑ i ∈ range n, y i ^ 2 := by
    refine sum_le_sum fun i hi => ?_
    have h0 := hw i (mem_range.mp hi)
    have h1 := hwm i (mem_range.mp hi)
    simp only [hy, div_pow]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (pow_le_pow_left₀ h0.le h1 2)
  have := h y
  rw [hq] at this
  calc μ / wmax ^ 2 * ∑ i ∈ range n, x i ^ 2 = μ * ∑ i ∈ range n, x i ^ 2 / wmax ^ 2 := by
        rw [← sum_div]; ring
    _ ≤ μ * ∑ i ∈ range n, y i ^ 2 := mul_le_mul_of_nonneg_left hs hμ
    _ ≤ qform n W x := this

/-- **The boxes of `D W D`.** With integer weights `W_i` (scale `2^e`), the entry `(i, j)` of the scaled
matrix lies in the box `W_i W_j (M ± R)` at the scale `2^(P + 2e)`. -/
theorem box_scaled {P e : ℕ} (wt : ℕ → ℕ) (M R : ℕ → ℕ → ℤ) (W : ℕ → ℕ → ℝ) (i j : ℕ)
    (h : |W i j - (symm M i j : ℝ) / 2 ^ P| ≤ |(symm R i j : ℝ)| / 2 ^ P) :
    |(wt i : ℝ) / 2 ^ e * ((wt j : ℝ) / 2 ^ e) * W i j -
        ((wt i : ℝ) * wt j * symm M i j) / 2 ^ (P + 2 * e)| ≤
      |(wt i : ℝ) * wt j * symm R i j| / 2 ^ (P + 2 * e) := by
  have hpow : (2 : ℝ) ^ (P + 2 * e) = 2 ^ P * (2 ^ e * 2 ^ e) := by ring
  have hw : 0 ≤ (wt i : ℝ) / 2 ^ e * ((wt j : ℝ) / 2 ^ e) := by positivity
  have e1 : (wt i : ℝ) / 2 ^ e * ((wt j : ℝ) / 2 ^ e) * W i j -
      ((wt i : ℝ) * wt j * symm M i j) / 2 ^ (P + 2 * e) =
      (wt i : ℝ) / 2 ^ e * ((wt j : ℝ) / 2 ^ e) * (W i j - (symm M i j : ℝ) / 2 ^ P) := by
    rw [hpow]; field_simp
  have e2 : |(wt i : ℝ) * wt j * symm R i j| / 2 ^ (P + 2 * e) =
      (wt i : ℝ) / 2 ^ e * ((wt j : ℝ) / 2 ^ e) * (|(symm R i j : ℝ)| / 2 ^ P) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ wt i),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ wt j), hpow]
    field_simp
  rw [e1, e2, abs_mul, abs_of_nonneg hw]
  exact mul_le_mul_of_nonneg_left h hw

/-- The scaled upper triangle: `W_i W_j M_ij`. -/
def scaleUp (wt : ℕ → ℕ) (M : ℕ → ℕ → ℤ) (i j : ℕ) : ℤ := (wt i : ℤ) * wt j * M i j

theorem symm_scaleUp (wt : ℕ → ℕ) (M : ℕ → ℕ → ℤ) (i j : ℕ) :
    symm (scaleUp wt M) i j = (wt i : ℤ) * wt j * symm M i j := by
  unfold symm scaleUp
  split_ifs <;> ring

/-- **T12 · The weighted Gram certificate.** If `gramCheck` accepts the scaled boxes `W_i W_j (M ± R)` at
the scale `2^(P + 2e)`, then every symmetric `W` in the boxes `M ± R` satisfies
`W ⪰ μ / 2^(P + 2e) / w_max² · I`, with `w_i = W_i / 2^e` and `w_max = Wmax / 2^e`. -/
theorem gramCheck_scaled {n P e q b : ℕ} {M R C : ℕ → ℕ → ℤ} {σ μ : ℤ} (wt : ℕ → ℕ) (wmax : ℕ)
    (hwt : ∀ i < n, 0 < wt i) (hwm : ∀ i < n, wt i ≤ wmax) (hμ : 0 ≤ μ)
    (hc : gramCheck n (P + 2 * e) q (scaleUp wt M) (scaleUp wt R) (fun _ => σ) (bandC b C) μ = true)
    (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hW : ∀ i < n, ∀ j < n, |W i j - (symm M i j : ℝ) / 2 ^ P| ≤ |(symm R i j : ℝ)| / 2 ^ P)
    (x : ℕ → ℝ) :
    (μ : ℝ) / 2 ^ (P + 2 * e) / ((wmax : ℝ) / 2 ^ e) ^ 2 * ∑ i ∈ range n, x i ^ 2 ≤ qform n W x := by
  set w : ℕ → ℝ := fun i => (wt i : ℝ) / 2 ^ e with hwdef
  have hsc := (gramCheck_blocks hc (fun i j => w i * w j * W i j)
    (fun i j => by simp only [hwdef]; rw [hWs]; ring) (fun i hi j hj => by
      have := box_scaled (P := P) (e := e) wt M R W i j (hW i hi j hj)
      rw [symm_scaleUp, symm_scaleUp]; push_cast; simpa [hwdef] using this)).2
  exact form_of_scaled n w (fun i hi => by simp only [hwdef]; have := hwt i hi; positivity)
    ((wmax : ℝ) / 2 ^ e) (fun i hi => by
      simp only [hwdef]; exact div_le_div_of_nonneg_right (by exact_mod_cast hwm i hi) (by positivity))
    _ (by positivity) W hsc x


end Topimatic.GramCertificate
