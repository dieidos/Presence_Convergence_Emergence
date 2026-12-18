/- Principal attachment: T1; location: Proof.
Used by the 33 anchors: none (the common map: phase lines and modulus lines are orthogonal). -/
import Proof.«1_Framework».T01_01_Foundation

/-! # The common map: the lines of constant phase and of constant modulus are orthogonal

For the pair `x₁ ± iδ` at the centres `x₁ ± t`, the phase is `θ(t, δ) = tδ/S²` and the modulus is
`M_S(t) = e^{(δ² − t²)/S²}`. In the plane `(t, δ)`, the gradient of `θ` is `(δ, t)/S²` and the
gradient of `log M_S` is `(−2t, 2δ)/S²`. They are orthogonal: the lines of constant phase (the
fingers) and the lines of constant modulus (the palm) cross at right angles, since `z ↦ z²` is
conformal. No `sorry`, no `axiom`. -/

namespace Topimatic.CommonMap

/-- **The common map, orthogonality.** The four partial derivatives of `θ = tδ/S²` and of
`log M_S = (δ² − t²)/S²`, and the vanishing of the scalar product of the two gradients. -/
theorem phase_modulus_orthogonal (S t δ : ℝ) :
    HasDerivAt (fun t' => t' * δ / S ^ 2) (δ / S ^ 2) t ∧
    HasDerivAt (fun δ' => t * δ' / S ^ 2) (t / S ^ 2) δ ∧
    HasDerivAt (fun t' => (δ ^ 2 - t' ^ 2) / S ^ 2) (-(2 * t) / S ^ 2) t ∧
    HasDerivAt (fun δ' => (δ' ^ 2 - t ^ 2) / S ^ 2) (2 * δ / S ^ 2) δ ∧
    (δ / S ^ 2) * (-(2 * t) / S ^ 2) + (t / S ^ 2) * (2 * δ / S ^ 2) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, by ring⟩
  · simpa using ((hasDerivAt_id t).mul_const δ).div_const (S ^ 2)
  · simpa using ((hasDerivAt_id δ).const_mul t).div_const (S ^ 2)
  · have h := (((hasDerivAt_id t).pow 2).const_sub (δ ^ 2)).div_const (S ^ 2)
    convert h using 1; simp
  · have h := (((hasDerivAt_id δ).pow 2).sub_const (t ^ 2)).div_const (S ^ 2)
    convert h using 1; simp


end Topimatic.CommonMap
