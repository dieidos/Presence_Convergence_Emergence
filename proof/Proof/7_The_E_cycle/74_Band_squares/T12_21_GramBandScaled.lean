/- The weighted Gram certificate on a long band (D W D), read by T12.
Principal attachment: T12; location: Proof.
Used by the 33 anchors: none. -/
import Proof.«7_The_E_cycle».«74_Band_squares».T12_19_GramBand
import Proof.«7_The_E_cycle».«74_Band_squares».T12_20_GramScaled

/-! # T12 · The weighted fallback on a long band

As `gramCheck_scaled`, for the band verifier: the near boxes of `D W D` are `W_i W_j (M ± R)`, and the far
rows of `D W D` are bounded by `W_i · W_max · far_i` (`w_j ≤ w_max`). `gramBand_blocks` reads the scaled
certificate (T12), and `form_of_scaled` returns to `W`.
No `sorry`, no `axiom`, no `native_decide`. -/

open Finset

namespace Topimatic.GramCertificate

/-- The scaled band data: `W_i W_{i+d} Mb i d`. -/
def scaleBand (wt : ℕ → ℕ) (Mb : ℕ → ℕ → ℤ) (i d : ℕ) : ℤ := (wt i : ℤ) * wt (i + d) * Mb i d

/-- The scaled far bound: `W_i · W_max · far_i`. -/
def scaleFar (wt : ℕ → ℕ) (wmax : ℕ) (far : ℕ → ℤ) (i : ℕ) : ℤ := (wt i : ℤ) * wmax * far i

theorem symm_bandUp_scale (K : ℕ) (wt : ℕ → ℕ) (Mb : ℕ → ℕ → ℤ) (i j : ℕ) :
    symm (bandUp K (scaleBand wt Mb)) i j = (wt i : ℤ) * wt j * symm (bandUp K Mb) i j := by
  unfold symm bandUp scaleBand
  by_cases hij : i ≤ j
  · rw [if_pos hij, if_pos hij]
    have e : i + (j - i) = j := by omega
    split_ifs <;> (try simp only [e]); ring
  · rw [if_neg hij, if_neg hij]
    have e : j + (i - j) = i := by omega
    split_ifs <;> (try simp only [e]) <;> ring

/-- **T12 · The weighted Gram certificate on a long band.** -/
theorem gramBand_scaled {n P e q K B : ℕ} {Mb Rb C : ℕ → ℕ → ℤ} {far : ℕ → ℤ} {σ μ : ℤ}
    (wt : ℕ → ℕ) (wmax : ℕ) (hwt : ∀ i < n, 0 < wt i) (hwm : ∀ i < n, wt i ≤ wmax) (hμ : 0 ≤ μ)
    (hBK : B ≤ K) (hB : 0 < B)
    (hc : gramBandCheck n (P + 2 * e) q K B (scaleBand wt Mb) (scaleBand wt Rb) (scaleFar wt wmax far)
      σ C μ = true)
    (W : ℕ → ℕ → ℝ) (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < n, ∀ j < n, near K i j →
      |W i j - (symm (bandUp K Mb) i j : ℝ) / 2 ^ P| ≤ |(symm (bandUp K Rb) i j : ℝ)| / 2 ^ P)
    (hfar : ∀ i < n, ∑ j ∈ (range n).filter (fun j => ¬ near K i j), |W i j| ≤ (far i : ℝ) / 2 ^ P)
    (x : ℕ → ℝ) :
    (μ : ℝ) / 2 ^ (P + 2 * e) / ((wmax : ℝ) / 2 ^ e) ^ 2 * ∑ i ∈ range n, x i ^ 2 ≤ qform n W x := by
  set w : ℕ → ℝ := fun i => (wt i : ℝ) / 2 ^ e with hwdef
  have hw0 : ∀ i, 0 ≤ w i := fun i => by simp only [hwdef]; positivity
  have hwle : ∀ i < n, w i ≤ (wmax : ℝ) / 2 ^ e := fun i hi => by
    simp only [hwdef]; exact div_le_div_of_nonneg_right (by exact_mod_cast hwm i hi) (by positivity)
  have hnear' : ∀ i < n, ∀ j < n, near K i j →
      |w i * w j * W i j - (symm (bandUp K (scaleBand wt Mb)) i j : ℝ) / 2 ^ (P + 2 * e)| ≤
        |(symm (bandUp K (scaleBand wt Rb)) i j : ℝ)| / 2 ^ (P + 2 * e) := by
    intro i hi j hj hn
    have := box_scaled (P := P) (e := e) wt (bandUp K Mb) (bandUp K Rb) W i j (hnear i hi j hj hn)
    rw [symm_bandUp_scale, symm_bandUp_scale]; push_cast; simpa [hwdef] using this
  have hfar' : ∀ i < n, ∑ j ∈ (range n).filter (fun j => ¬ near K i j), |w i * w j * W i j| ≤
      (scaleFar wt wmax far i : ℝ) / 2 ^ (P + 2 * e) := by
    intro i hi
    have hs : ∑ j ∈ (range n).filter (fun j => ¬ near K i j), |w i * w j * W i j| ≤
        w i * ((wmax : ℝ) / 2 ^ e) * ∑ j ∈ (range n).filter (fun j => ¬ near K i j), |W i j| := by
      rw [mul_sum]
      refine sum_le_sum fun j hj => ?_
      have hjn := mem_range.mp (mem_filter.mp hj).1
      rw [abs_mul, abs_mul, abs_of_nonneg (hw0 i), abs_of_nonneg (hw0 j)]
      have := mul_le_mul_of_nonneg_left (hwle j hjn) (hw0 i)
      nlinarith [abs_nonneg (W i j)]
    have hf := hfar i hi
    have hk : 0 ≤ w i * ((wmax : ℝ) / 2 ^ e) := mul_nonneg (hw0 i) (by positivity)
    refine hs.trans ((mul_le_mul_of_nonneg_left hf hk).trans (le_of_eq ?_))
    simp only [hwdef, scaleFar]; push_cast
    rw [pow_add, pow_mul]; field_simp
    rw [← pow_mul, ← pow_mul, mul_comm 2 e]; ring
  have hsc := (gramBand_blocks hBK hB hc (fun i j => w i * w j * W i j)
    (fun i j => by simp only; rw [hWs]; ring) hnear' hfar').2
  exact form_of_scaled n w (fun i hi => by simp only [hwdef]; have := hwt i hi; positivity)
    ((wmax : ℝ) / 2 ^ e) hwle _ (by positivity) W hsc x


end Topimatic.GramCertificate
