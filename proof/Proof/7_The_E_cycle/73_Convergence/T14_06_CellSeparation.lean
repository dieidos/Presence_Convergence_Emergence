/- Principal attachment: T14; location: Proof.
Used by the 33 anchors: none (the T14 reading of the double cell, `cell_reading` of the diagram of the article).
Convergence on the double cell. The full name `Topimatic.AliciaHeart.common_height_recenter_identity` is unchanged;
only its file moved under the prefix of its object. Imported by the link T14_07_Link.lean. -/
import Proof.«7_The_E_cycle».«71_Presence».T13_04_DoubleCellMoments

/-! Convergence on the double cell: the discriminant measures the separation of the two occurrences. -/
open Classical Topimatic
noncomputable section
namespace Topimatic.AliciaHeart

/-- The discriminant on a conjugate pair gives the exact effect of moving
the centre. Its signed value is invariant under a common translation. -/
theorem common_height_recenter_identity (u : ℂ) (t : ℝ) :
    let v := (starRingEnd ℂ) u
    4 * ‖u-(t:ℂ)‖^2 =
      ((u+v).re-2*t)^2 - (2*(u^2+v^2)-(u+v)^2).re := by
  dsimp only
  rw [Complex.sq_norm]
  simp [Complex.normSq_apply, pow_two, Complex.mul_re]
  ring

end Topimatic.AliciaHeart

