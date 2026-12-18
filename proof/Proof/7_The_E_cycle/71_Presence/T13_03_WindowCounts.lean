/- Principal attachment: T13; location: Proof.
Used by the 33 anchors: none; support of T13, imported by its link T13_08_Link (not a proved step of the path). -/
import Proof.«5_The_P_cycle».«51_Barrier_for_upper_bounds».T04_04_ClassicalCounts
import Proof.«2_Emergence».T16_09_ThetaSlope

/-!
# The window count, with the true Riemann–Siegel ϑ

`TrudgianCount` from `TrudgianS` alone: the slope of ϑ is a theorem (`ThetaSlope.rsTheta_slope`).
No `sorry`, no `axiom`. Composition written for T5 (window).
-/

open Real

namespace Topimatic.CountsFree

open Topimatic Topimatic.ClassicalCounts Topimatic.ThetaSlope Topimatic.ThetaGap

variable {ι : Type*}

/-- **`TrudgianCount` from Trudgian's bound on `S(T)` alone**, `ϑ` being the Riemann–Siegel theta. -/
theorem trudgianCount_rs (Z : Spectrum ι) {E : ℝ → ℝ} {tG a b Em ε₀ : ℝ}
    (hS : TrudgianS Z rsTheta E tG) (hε₀ : 0 < ε₀) (hb : 2 * Real.pi ≤ b) (hDε : slopeD b * ε₀ ≤ 1)
    (ha : tG + ε₀ ≤ a) (ha0 : ε₀ < a) (hE : ∀ T, a - ε₀ ≤ T → T ≤ b → E T ≤ Em) :
    TrudgianCount Z.γ a b (slopeD b) (2 * Em + 1) :=
  trudgianCount_of_S Z hS hε₀ (slopeD_nonneg hb) hDε ha ha0 hE
    (rsTheta_slope ha0 (by linarith [Real.pi_gt_three]))

end Topimatic.CountsFree

