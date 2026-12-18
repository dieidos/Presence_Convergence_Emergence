/- Principal attachment: T15; location: Proof.
Used by the 33 anchors: none; support of T15, imported by its link T15_24_Link (not a proved step of the path). -/
import Proof.«1_Framework».T01_01_Foundation

/-!
# The pinch: the offset where a pair is neutral

The core of the pinch argument. A pair `x ± iδ` contributes at both centres `x ∓ t` the
value `2 e^{(δ²−t²)/S²} cos(2tδ/S²)`. At `t = πS²/(4δ)` this vanishes; at `t = πS²/(4a)` it is `≤ 0`
for every deviation in `[a, 3a]`, and no `t` keeps the first negative arch on a wider cell.
No `sorry`, no `axiom`. The zero count entering the upper bound stays a hypothesis, as in the Hand Theorem.
-/

open Complex Topimatic

noncomputable section

namespace Topimatic.Pinch

/-- The pair at the centre `x − t`. -/
theorem pair_left (x t δ S : ℝ) (hS : S ≠ 0) :
    (Complex.exp (-(((x : ℂ) + (δ : ℂ) * I - ((x - t : ℝ) : ℂ)) ^ 2) / (S : ℂ) ^ 2)).re
      + (Complex.exp (-(((x : ℂ) + ((-δ : ℝ) : ℂ) * I - ((x - t : ℝ) : ℂ)) ^ 2) / (S : ℂ) ^ 2)).re
      = 2 * Real.exp ((δ ^ 2 - t ^ 2) / S ^ 2) * Real.cos (2 * t * δ / S ^ 2) := by
  rw [zero_term S (x - t) x δ hS, zero_term S (x - t) x (-δ) hS]
  have h1 : -(2 * (x - (x - t)) * δ) / S ^ 2 = -(2 * t * δ / S ^ 2) := by ring
  have h2 : -(2 * (x - (x - t)) * (-δ)) / S ^ 2 = 2 * t * δ / S ^ 2 := by ring
  have h3 : (δ ^ 2 - (x - (x - t)) ^ 2) / S ^ 2 = (δ ^ 2 - t ^ 2) / S ^ 2 := by ring
  have h4 : ((-δ) ^ 2 - (x - (x - t)) ^ 2) / S ^ 2 = (δ ^ 2 - t ^ 2) / S ^ 2 := by ring
  rw [h1, h2, h3, h4, Real.cos_neg]
  ring


/-- **Neutrality.** At `4tδ = πS²` (phase `θ = tδ/S² = π/4`), the pair contributes exactly `0`. -/
theorem neutral_pair (x t δ S : ℝ) (hS : S ≠ 0) (_hδ : δ ≠ 0) (hlaw : 4 * t * δ = Real.pi * S ^ 2) :
    (Complex.exp (-(((x : ℂ) + (δ : ℂ) * I - ((x - t : ℝ) : ℂ)) ^ 2) / (S : ℂ) ^ 2)).re
      + (Complex.exp (-(((x : ℂ) + ((-δ : ℝ) : ℂ) * I - ((x - t : ℝ) : ℂ)) ^ 2) / (S : ℂ) ^ 2)).re
      = 0 := by
  rw [pair_left x t δ S hS]
  have hS2 : S ^ 2 ≠ 0 := pow_ne_zero 2 hS
  have : 2 * t * δ / S ^ 2 = Real.pi / 2 := by
    rw [div_eq_iff hS2]; linarith
  rw [this, Real.cos_pi_div_two, mul_zero]


variable {ι : Type*}


end Topimatic.Pinch

