import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Complex.Basic

namespace DoubleRecurrence

def moment (u v : ℂ) (n : ℕ) : ℂ := u ^ n + v ^ n

/-- Trace of X (2X - p₁). The trace of 2X - p₁ itself vanishes identically. -/
theorem second_trace (u v : ℂ) :
    2 * moment u v 2 - moment u v 1 ^ 2 = (u - v) ^ 2 := by
  unfold moment
  ring

/-- This recurrence is exact as soon as the contour counts two, even when
the two slots coincide. Its coefficients use the same coordinate origin. -/
theorem recurrence_two (u v : ℂ) (n : ℕ) :
    2 * moment u v (n + 2) =
      2 * moment u v 1 * moment u v (n + 1) -
        (moment u v 1 ^ 2 - moment u v 2) * moment u v n := by
  simp only [moment, pow_add, pow_one]
  ring

/-- A cut separating the heights refutes the proposed identity exactly. -/
theorem separated_cut (u v : ℂ) (cut : ℝ)
    (lower : u.re < cut) (upper : cut < v.re) :
    2 * moment u v 2 ≠ moment u v 1 ^ 2 := by
  intro eqn
  have hz : (u - v) ^ 2 = 0 := by rw [← second_trace, eqn, sub_self]
  have hne : u ≠ v := fun h => (lt_trans lower upper).ne (congrArg Complex.re h)
  exact (pow_ne_zero 2 (sub_ne_zero.mpr hne)) hz

/-- Newton's polynomial at the barycentre detects a double root. -/
theorem midpoint_product (u v : ℂ) :
    4 * (((u + v) / 2 - u) * ((u + v) / 2 - v)) =
      -(2 * moment u v 2 - moment u v 1 ^ 2) := by
  rw [second_trace]
  ring

theorem midpoint_is_root_iff (u v : ℂ) :
    ((u + v) / 2 = u ∨ (u + v) / 2 = v) ↔ u = v := by
  constructor
  · rintro (h | h)
    · linear_combination -2 * h
    · linear_combination 2 * h
  · rintro rfl
    left
    ring

theorem rank_one_iff (u v : ℂ) :
    (∀ n : ℕ, 2 * moment u v (n + 1) = (u + v) * moment u v n) ↔ u = v := by
  constructor
  · intro h
    have h₂ : 2 * moment u v 2 = (u + v) * moment u v 1 := h 1
    have hz : (u - v) ^ 2 = 0 := by
      rw [← second_trace, h₂]
      simp only [moment, pow_one]
      ring
    by_contra hne
    exact (pow_ne_zero 2 (sub_ne_zero.mpr hne)) hz
  · rintro rfl n
    simp only [moment, pow_succ]
    ring

theorem shifted_discriminant (a b : ℂ) :
    2 * moment (a + Complex.I * b) (a - Complex.I * b) 2 -
      moment (a + Complex.I * b) (a - Complex.I * b) 1 ^ 2 = -4 * b ^ 2 := by
  rw [second_trace]
  calc
    _ = 4 * Complex.I ^ 2 * b ^ 2 := by ring
    _ = _ := by rw [Complex.I_sq]; ring

end DoubleRecurrence
