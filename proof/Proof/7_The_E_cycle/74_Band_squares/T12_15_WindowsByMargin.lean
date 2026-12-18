/- Principal attachment: T12; location: Proof.
Used by the 33 anchors: none (windows set by the margin: W ⪰ μ_c I). -/
import Mathlib

/-! # Windows set by the margin: `W ⪰ μ_c I`

Let the wheels be divided into windows (`win i` is the window of the wheel `i`). Suppose that
* on each window `w`, `μ_w` is a lower bound of `W`: `μ_w ‖y‖² ≤ yᵀWy` for every `y` supported on `w`;
* the entries between different windows are bounded: `|W_ij| ≤ b_ij`, with `b` symmetric;
* `r_w` bounds the row sums, from `w` to the other windows: `Σ_{win j ≠ win i} b_ij ≤ r_{win i}`.
Then, with `μ_c ≤ μ_w − r_w` for every `w` (the best being `μ_c = min_w (μ_w − r_w)`),
`μ_c ‖x‖² ≤ xᵀWx` for every `x`. The numbers `μ_w`, `r_w` are certified in balls outside Lean.
Proof: split `xᵀWx` into the windows and the cross entries, and apply `2|x_i x_j| ≤ x_i² + x_j²`.
No `sorry`, no `axiom`. -/

open Finset

namespace Topimatic.BlockGershgorin

/-- **Windows set by the margin: `W ⪰ μ_c I`.** -/
theorem windows_by_margin {κ ι' : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι']
    (W : ι' → ι' → ℝ) (win : ι' → κ) (μ r : κ → ℝ) (b : ι' → ι' → ℝ) (μc : ℝ)
    (hwin : ∀ (w : κ) (y : ι' → ℝ), (∀ i, win i ≠ w → y i = 0) →
      μ w * ∑ i, y i ^ 2 ≤ ∑ i, ∑ j, W i j * y i * y j)
    (hb : ∀ i j, win i ≠ win j → |W i j| ≤ b i j) (hbsym : ∀ i j, b i j = b j i)
    (hr : ∀ i, ∑ j ∈ univ.filter (fun j => win j ≠ win i), b i j ≤ r (win i))
    (hμc : ∀ w, μc ≤ μ w - r w) (x : ι' → ℝ) :
    μc * ∑ i, x i ^ 2 ≤ ∑ i, ∑ j, W i j * x i * x j := by
  classical
  -- the restriction of `x` to a window
  set y : κ → ι' → ℝ := fun w i => if win i = w then x i else 0 with hy
  have hysupp : ∀ w i, win i ≠ w → y w i = 0 := fun w i h => by simp only [hy, if_neg h]
  -- the window part
  have hdiag : ∑ w, ∑ i, ∑ j, W i j * y w i * y w j
      = ∑ i, ∑ j, (if win i = win j then W i j * x i * x j else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hy]
    rw [Finset.sum_eq_single (win i)]
    · by_cases h : win i = win j
      · rw [if_pos rfl, if_pos h.symm, if_pos h]
      · rw [if_pos rfl, if_neg (Ne.symm h), if_neg h]; ring
    · intro w _ hw
      rw [if_neg (Ne.symm hw)]; ring
    · intro h; exact absurd (mem_univ _) h
  have hdiagsq : ∀ w, ∑ i, y w i ^ 2 = ∑ i, (if win i = w then x i ^ 2 else 0) := fun w =>
    Finset.sum_congr rfl fun i _ => by simp only [hy]; split_ifs <;> ring
  have hlow_diag : ∑ i, μ (win i) * x i ^ 2
      ≤ ∑ i, ∑ j, (if win i = win j then W i j * x i * x j else 0) := by
    rw [← hdiag]
    have : ∑ i, μ (win i) * x i ^ 2 = ∑ w, μ w * ∑ i, y w i ^ 2 := by
      simp only [hdiagsq, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single (win i)]
      · rw [if_pos rfl]
      · intro w _ hw; rw [if_neg (Ne.symm hw), mul_zero]
      · intro h; exact absurd (mem_univ _) h
    rw [this]
    exact Finset.sum_le_sum fun w _ => hwin w (y w) (hysupp w)
  -- the cross part
  have hcross : -∑ i, r (win i) * x i ^ 2
      ≤ ∑ i, ∑ j, (if win i = win j then 0 else W i j * x i * x j) := by
    have hterm : ∀ i j, -(if win i = win j then 0 else b i j * ((x i ^ 2 + x j ^ 2) / 2))
        ≤ (if win i = win j then 0 else W i j * x i * x j) := by
      intro i j
      split_ifs with h
      · simp
      · have h1 := hb i j h
        have h2 : |x i * x j| ≤ (x i ^ 2 + x j ^ 2) / 2 := by
          rw [abs_mul]; nlinarith [sq_nonneg (|x i| - |x j|), sq_abs (x i), sq_abs (x j)]
        have h3 : |W i j * x i * x j| ≤ b i j * ((x i ^ 2 + x j ^ 2) / 2) := by
          rw [mul_assoc, abs_mul]
          exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
        linarith [neg_abs_le (W i j * x i * x j)]
    have hsum : ∑ i, ∑ j, (if win i = win j then 0 else b i j * ((x i ^ 2 + x j ^ 2) / 2))
        = ∑ i, x i ^ 2 * ∑ j ∈ univ.filter (fun j => win j ≠ win i), b i j := by
      have hsplit : ∀ i j, (if win i = win j then 0 else b i j * ((x i ^ 2 + x j ^ 2) / 2))
          = (if win i = win j then 0 else b i j * x i ^ 2) / 2
            + (if win i = win j then 0 else b i j * x j ^ 2) / 2 := fun i j => by
        split_ifs <;> ring
      simp only [hsplit, Finset.sum_add_distrib, ← Finset.sum_div]
      have hswap : ∑ i, ∑ j, (if win i = win j then 0 else b i j * x j ^ 2)
          = ∑ i, ∑ j, (if win i = win j then 0 else b i j * x i ^ 2) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        by_cases h : win j = win i
        · rw [if_pos h, if_pos h.symm]
        · rw [if_neg h, if_neg (Ne.symm h), hbsym]
      rw [hswap, add_halves]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : win i = win j
      · rw [if_pos h, if_neg (by rw [h]; exact fun h' => h' rfl)]
      · rw [if_neg h, if_pos (Ne.symm h)]; ring
    have hle : ∑ i, x i ^ 2 * ∑ j ∈ univ.filter (fun j => win j ≠ win i), b i j
        ≤ ∑ i, r (win i) * x i ^ 2 :=
      Finset.sum_le_sum fun i _ => by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hr i) (sq_nonneg _)
    have := Finset.sum_le_sum fun i (_ : i ∈ univ) => Finset.sum_le_sum fun j (_ : j ∈ univ) =>
      hterm i j
    simp only [Finset.sum_neg_distrib] at this
    linarith [hsum ▸ this]
  -- assembly
  have hsplit : ∑ i, ∑ j, W i j * x i * x j
      = ∑ i, ∑ j, (if win i = win j then W i j * x i * x j else 0)
        + ∑ i, ∑ j, (if win i = win j then 0 else W i j * x i * x j) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
  have hfin : μc * ∑ i, x i ^ 2 ≤ ∑ i, μ (win i) * x i ^ 2 - ∑ i, r (win i) * x i ^ 2 := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      have := mul_le_mul_of_nonneg_right (hμc (win i)) (sq_nonneg (x i))
      linarith
  linarith


end Topimatic.BlockGershgorin
