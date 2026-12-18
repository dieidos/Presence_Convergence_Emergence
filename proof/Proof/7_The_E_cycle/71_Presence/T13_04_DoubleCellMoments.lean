/- Principal attachment: T13; location: Proof.
Used by the 33 anchors: AF.
Carries the T13 reading on the double cell (`pair_formed_by_moments`, `cell_reading` of the diagram of the article);
the T14 reading `common_height_recenter_identity` is in T14_06_CellSeparation.lean. -/
import Proof.«7_The_E_cycle».«71_Presence».T13_02_PairMoments

/-! Power sums of two complex ordinates reconstruct their positions and control a trial disk. -/
open Classical Topimatic
noncomputable section
namespace Topimatic.AliciaHeart

/-- In a double cell the two exact moments determine the unordered pair
of positions with multiplicity. The original cell supplies the labels. -/
theorem pair_formed_by_moments (u v x y : ℂ) (first : u+v=x+y)
    (second : u^2+v^2=x^2+y^2) : (u=x ∧ v=y) ∨ (u=y ∧ v=x) := by
  have form (a b t : ℂ) :
      (t-a)*(t-b) = t^2-(a+b)*t+((a+b)^2-(a^2+b^2))/2 := by ring
  have eq : (u-x)*(u-y) = (u-u)*(u-v) := by
    rw [form x y u, form u v u, first, second]
  rcases mul_eq_zero.mp (eq.trans (by simp)) with hx | hy
  · have h := sub_eq_zero.mp hx
    have sum := first
    rw [h] at sum
    exact Or.inl ⟨h, add_left_cancel sum⟩
  · have h := sub_eq_zero.mp hy
    have sum := first
    rw [h, add_comm x y] at sum
    exact Or.inr ⟨h, add_left_cancel sum⟩

/-- The two power sums on the original contour suffice for an inner disk.
The inequalities are strict at its boundary, including for a repeated root. -/
theorem pair_in_disk_of_prime_moments (u v : ℂ) (t r h k : ℝ)
    (centre : ‖u+v-2*(t:ℂ)‖ ≤ h)
    (spread : ‖2*(u^2+v^2)-(u+v)^2‖ ≤ k)
    (room : h < 2*r) (budget : k < (2*r-h)^2) :
    ‖u-(t:ℂ)‖ < r ∧ ‖v-(t:ℂ)‖ < r := by
  rw [show 2*(u^2+v^2)-(u+v)^2 = (u-v)^2 by ring, norm_pow] at spread
  have sep := (sq_lt_sq₀ (norm_nonneg (u-v)) (sub_nonneg.mpr room.le)).mp (spread.trans_lt budget)
  have bound (x y : ℂ) (cs : ‖x+y-2*(t:ℂ)‖ ≤ h) (gap : ‖x-y‖ < 2*r-h) :
      ‖x-(t:ℂ)‖ < r := by
    have tri := norm_add_le (x+y-2*(t:ℂ)) (x-y)
    rw [show x+y-2*(t:ℂ)+(x-y) = 2*(x-(t:ℂ)) by ring, norm_mul] at tri
    norm_num at tri
    linarith
  exact ⟨bound u v centre sep, bound v u (by rwa [add_comm v u]) (by rwa [norm_sub_rev])⟩

end Topimatic.AliciaHeart

