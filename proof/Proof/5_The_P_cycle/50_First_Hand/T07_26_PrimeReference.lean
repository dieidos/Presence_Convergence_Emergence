/- First Hand (cycle P, production from the primes), towards AF.
Principal attachment: T7; location: Proof.
The positive reference of the primes. For any finite family of terms with weights `w ≥ 0`
and frequencies `ℓ` (for instance the prime powers `p^k ≤ X` with `ℓ = log p^k`), and any
`Z > 0`, the kernel `R(c, d) = (1/Z) Σ w cos((c − d) ℓ)` is of positive type: on any finite
family of centres, `uᵀ R u = (1/Z) Σ w ((Σ u cos(c ℓ))² + (Σ u sin(c ℓ))²) ≥ 0`.
What is NOT formalized here: the domination of the prime form by a multiple of this
reference on fifteen translates, which is a ball computation.
It is not an equivalence to the Riemann hypothesis.
Imported by Part 008; not a step of the path. -/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

open Finset

namespace Topimatic.PrimeReference

variable {κ n : Type*} [Fintype n]

/-- The reference kernel of a finite family of weighted frequencies. -/
noncomputable def R (T : Finset κ) (w ℓ : κ → ℝ) (Z : ℝ) (c d : ℝ) : ℝ :=
  1 / Z * ∑ t ∈ T, w t * Real.cos ((c - d) * ℓ t)

/-- One frequency: the form is a sum of two squares. -/
theorem one_frequency (c u : n → ℝ) (x : ℝ) :
    ∑ i, ∑ j, u i * u j * Real.cos ((c i - c j) * x)
      = (∑ i, u i * Real.cos (c i * x)) ^ 2 + (∑ i, u i * Real.sin (c i * x)) ^ 2 := by
  rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sub_mul, Real.cos_sub]
  ring

/-- **The reference of the primes as a sum of squares.** -/
theorem form_eq (T : Finset κ) (w ℓ : κ → ℝ) (Z : ℝ) (c u : n → ℝ) :
    ∑ i, ∑ j, u i * u j * R T w ℓ Z (c i) (c j)
      = 1 / Z * ∑ t ∈ T, w t *
          ((∑ i, u i * Real.cos (c i * ℓ t)) ^ 2 + (∑ i, u i * Real.sin (c i * ℓ t)) ^ 2) := by
  have expand : ∀ i j, u i * u j * R T w ℓ Z (c i) (c j)
      = ∑ t ∈ T, 1 / Z * (w t * (u i * u j * Real.cos ((c i - c j) * ℓ t))) := by
    intro i j
    unfold R
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by ring
  calc ∑ i, ∑ j, u i * u j * R T w ℓ Z (c i) (c j)
      = ∑ i, ∑ j, ∑ t ∈ T, 1 / Z * (w t * (u i * u j * Real.cos ((c i - c j) * ℓ t))) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => expand i j
    _ = ∑ i, ∑ t ∈ T, ∑ j, 1 / Z * (w t * (u i * u j * Real.cos ((c i - c j) * ℓ t))) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ t ∈ T, ∑ i, ∑ j, 1 / Z * (w t * (u i * u j * Real.cos ((c i - c j) * ℓ t))) :=
        Finset.sum_comm
    _ = ∑ t ∈ T, 1 / Z * (w t * ∑ i, ∑ j, u i * u j * Real.cos ((c i - c j) * ℓ t)) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        simp only [Finset.mul_sum]
    _ = _ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun t _ => by rw [one_frequency]

/-- **The reference of the primes is of positive type**, for every finite family of centres,
every cut-off and all nonnegative weights. -/
theorem form_nonneg (T : Finset κ) (w ℓ : κ → ℝ) {Z : ℝ} (hZ : 0 < Z)
    (hw : ∀ t ∈ T, 0 ≤ w t) (c u : n → ℝ) :
    0 ≤ ∑ i, ∑ j, u i * u j * R T w ℓ Z (c i) (c j) := by
  rw [form_eq]
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun t ht => mul_nonneg (hw t ht) (by positivity))

end Topimatic.PrimeReference

