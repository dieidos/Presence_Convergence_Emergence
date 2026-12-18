/- Principal attachment: T5; location: Proof.
Used by the 33 anchors: none; support of T5, imported by its link T05_08_Link (not a proved step of the path). -/
import Proof.«1_Framework».T01_08_Registry
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_22_TwoLevelsTheorem

/-!
# The published verified height

`PlattTrudgian Z H` takes the height `H` as a free parameter. This file fixes it at the published value of the
registry, `H := Registry.verifiedHeight`, the height of Platt and Trudgian (2021), and proves `2π ≤ H`
(`two_pi_le_H`). No `sorry`, no `axiom`.
-/

open Topimatic Topimatic.ClauseC MeasureTheory

noncomputable section

namespace Topimatic.Published

variable {ι : Type*}

/-- The verified height of Platt and Trudgian, `3 000 175 332 800`, as a real. -/
def H : ℝ := (Registry.verifiedHeight : ℝ)

lemma two_pi_le_H : 2 * Real.pi ≤ H := by
  have := Real.pi_le_four
  unfold H Registry.verifiedHeight
  push_cast
  linarith






end Topimatic.Published

