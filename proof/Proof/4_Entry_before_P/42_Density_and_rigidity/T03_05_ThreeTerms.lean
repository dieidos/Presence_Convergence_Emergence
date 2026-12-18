/- Entry before P; vertex served: T3 (density and rigidity).
Principal attachment: T3; location: Proof.
Three terms: pairwise agreement does not give collective agreement. The form with diagonal
1 and off-diagonal entries −3/4 is positive definite on every pair of terms, and takes the
value −3/2 on the three together.
A finite calculation; it is not an equivalence to the Riemann hypothesis.
Imported by Part 008; not a step of the path. -/
import Mathlib.Tactic

namespace Topimatic.ThreeTerms

/-- Diagonal 1, off-diagonal −3/4. -/
noncomputable def W (i j : Fin 3) : ℝ := if i = j then 1 else -3/4

/-- The quadratic form of `W`. -/
noncomputable def form (v : Fin 3 → ℝ) : ℝ := ∑ i, ∑ j, W i j * v i * v j

/-- Every pair of terms agrees: each 2×2 principal block is positive definite. -/
theorem pair_pos (i j : Fin 3) (hij : i ≠ j) (x y : ℝ) (h : x ≠ 0 ∨ y ≠ 0) :
    0 < W i i * x ^ 2 + 2 * W i j * x * y + W j j * y ^ 2 := by
  have e : W i i * x ^ 2 + 2 * W i j * x * y + W j j * y ^ 2
      = (x - 3 / 4 * y) ^ 2 + 7 / 16 * y ^ 2 := by
    simp only [W, if_neg hij, if_true]
    ring
  rw [e]
  rcases h with hx | hy
  · by_cases hy : y = 0
    · subst hy
      have := pow_pos (abs_pos.mpr hx) 2
      rw [sq_abs] at this
      nlinarith
    · have := pow_pos (abs_pos.mpr hy) 2
      rw [sq_abs] at this
      nlinarith [sq_nonneg (x - 3 / 4 * y)]
  · have := pow_pos (abs_pos.mpr hy) 2
    rw [sq_abs] at this
    nlinarith [sq_nonneg (x - 3 / 4 * y)]

/-- The three together disagree: the form is −3/2 on `(1, 1, 1)`. -/
theorem all_three : form (fun _ => 1) = -3/2 := by
  simp [form, W, Fin.sum_univ_three]
  norm_num

/-- **Three terms.** Positive on every pair, negative on the three together. -/
theorem pairwise_positive_collectively_negative :
    (∀ i j : Fin 3, i ≠ j → ∀ x y : ℝ, x ≠ 0 ∨ y ≠ 0 →
      0 < W i i * x ^ 2 + 2 * W i j * x * y + W j j * y ^ 2) ∧
    form (fun _ => 1) < 0 :=
  ⟨pair_pos, by rw [all_three]; norm_num⟩

end Topimatic.ThreeTerms

