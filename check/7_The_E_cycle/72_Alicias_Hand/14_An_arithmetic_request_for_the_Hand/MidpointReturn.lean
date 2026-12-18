import Proof.«6_The_C_cycle».«61_Alicias_classes».T08_04_Occurrences

namespace Topimatic.AliciaHeart

/-- At every even step the same parent moment recovers the starting position.
At every odd step it gives the other position, with the zero assertion there. -/
theorem midpoint_return (i j : ZetaSpectrum.Idx) (m : ℂ)
    (moment : m + m = i.1.val + j.1.val) (n : ℕ) :
    let step := fun z : ℂ => 2 * m - z
    step^[2 * n] i.1.val = i.1.val ∧
      step^[2 * n + 1] i.1.val = j.1.val ∧
      riemannZeta (step^[2 * n + 1] i.1.val) = 0 := by
  let step := fun z : ℂ => 2 * m - z
  change step^[2 * n] i.1.val = i.1.val ∧
    step^[2 * n + 1] i.1.val = j.1.val ∧ riemannZeta (step^[2 * n + 1] i.1.val) = 0
  have forward := zeta_at_remaining_first_moment i j m moment
  have backward := zeta_at_remaining_first_moment j i m (moment.trans (add_comm _ _))
  have even : ∀ k : ℕ, step^[2 * k] i.1.val = i.1.val := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Nat.mul_succ, Function.iterate_add_apply, show step^[2] i.1.val = i.1.val from
        calc step (step i.1.val) = step j.1.val := congrArg step forward.1
             _ = i.1.val := backward.1]
      exact ih
  have odd : step^[2 * n + 1] i.1.val = j.1.val := by
    rw [Nat.add_comm, Function.iterate_add_apply, even n]
    exact forward.1
  exact ⟨even n, odd, odd.symm ▸ j.1.property.1⟩

#print axioms midpoint_return
end Topimatic.AliciaHeart
