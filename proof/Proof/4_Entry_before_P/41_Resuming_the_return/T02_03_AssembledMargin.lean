/- Principal attachment: T2; location: Proof.
Used by the 33 anchors: none (controlled gluing: the assembled margin `1 + ℓ − r − τ`). -/
import Proof.«4_Entry_before_P».«41_Resuming_the_return».T02_01_ExternalReception

/-! # Controlled gluing: the assembled margin

A quadratic partition `Σ_w χ_w(i)² = 1`, local lower bounds `ℓ`, a localisation defect bounded by
`r‖y‖²` and an identification error `τ` give a collective proposal whose margin, measured from the
floor `−1` of the mirror, is `1 + ℓ − r − τ`. No `sorry`, no `axiom`. -/

open Matrix

namespace Topimatic.ReversibleTransmission
open CohomologyTransmission HandTransmission PracticeBridge

variable {X : Type*} [Fintype X] [DecidableEq X]

omit [DecidableEq X] in
/-- **The assembled margin of controlled gluing.** -/
theorem proposal_of_localisation_margin {P : Type*} [Fintype P]
    (σ : X → X) (W : X → X → ℝ) (χ : P → X → ℝ) (lam r tau : ℝ)
    (hpartition : ∀ i, ∑ w, χ w i ^ 2 = 1)
    (hloc : ∀ w (y : X → ℝ), (∀ i, χ w i = 0 → y i = 0) →
      lam * ∑ i, y i ^ 2 ≤ ∑ i, ∑ j, W i j * y i * y j)
    (hInteraction : ∀ x : X → ℝ,
      |∑ i, ∑ j, (1/2 * ∑ w, (χ w i-χ w j)^2)*W i j*x i*x j|
      ≤ r * ∑ i, x i ^ 2)
    (hidentify : ∀ x : X → ℝ,
      |(∑ i, ∑ j, W i j*x i*x j)-mirrorEnergy σ x| ≤ tau*(x ⬝ᵥ x)) :
    (proposal_of_localisation σ W χ lam r tau hpartition hloc hInteraction hidentify).margin
      = 1 + lam - r - tau := by
  simp only [MirrorProposal.margin, proposal_of_localisation]
  ring


end Topimatic.ReversibleTransmission
