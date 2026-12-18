/- Principal attachment: T8; location: Proof.
Used by the 33 anchors: none. Support of T8, read on the edge T8 -> T10 (from hand to hand).
The rolling wheel: the unit radius turns by an angle `θ`; two successive radii couple
by `b = cos θ` (their inner product), and the chain of hands of `T08_23_ChainPivots` is read with
this coupling.
* The Gram pivot of two unit radii at angle `θ` is `sin² θ` (`rolling_pivot`).
* For `θ ∈ (0, π/2)`, pivot = coupling iff `cos θ = (√5 − 1)/2`; then `cos² θ = (3 − √5)/2`
  (`rolling_golden`).
* For `θ ∈ [0, π]`, with `b = |cos θ|`, every pivot of the chain is positive iff
  `θ ∈ [π/3, 2π/3]` (`rolling_chain_iff`, from `chain_pivots_pos_iff`).
A geometric reading of the chain; no statement of the Hand is added, and no new equivalence to RH. -/
import Proof.«6_The_C_cycle».«61_Alicias_classes».T08_23_ChainPivots

noncomputable section

namespace Topimatic.RollingWheel

open Topimatic.ChainPivots
open Real

/-- **(1) The Gram pivot of two unit radii at angle `θ`.** The radii `(1, 0)` and `(cos θ, sin θ)`
have inner product `cos θ` and unit norms; the pivot `1 − b²/1` is `sin² θ`. -/
theorem rolling_pivot (θ : ℝ) :
    (1 * cos θ + 0 * sin θ = cos θ ∧ cos θ ^ 2 + sin θ ^ 2 = 1) ∧
      pivot (cos θ) 1 = sin θ ^ 2 := by
  refine ⟨⟨by ring, cos_sq_add_sin_sq θ⟩, ?_⟩
  show 1 - cos θ ^ 2 / pivot (cos θ) 0 = sin θ ^ 2
  simp only [pivot, div_one]
  rw [sin_sq]

/-- **(2) The golden turn.** For `θ ∈ (0, π/2)`: pivot = coupling (`sin² θ = cos θ`) iff
`cos θ = (√5 − 1)/2 = 1/φ`; then the price `cos² θ` is `(3 − √5)/2`. -/
theorem rolling_golden {θ : ℝ} (h0 : 0 < θ) (h1 : θ < π / 2) :
    (sin θ ^ 2 = cos θ ↔ cos θ = (Real.sqrt 5 - 1) / 2) ∧
      (cos θ = (Real.sqrt 5 - 1) / 2 → cos θ ^ 2 = (3 - Real.sqrt 5) / 2) := by
  have hc : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h50 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  rw [sin_sq]
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_⟩
  · have hq : (cos θ - (Real.sqrt 5 - 1) / 2) * (cos θ + (Real.sqrt 5 + 1) / 2) = 0 := by
      nlinarith
    rcases mul_eq_zero.mp hq with h' | h'
    · linarith
    · exfalso; linarith
  · rw [h]; nlinarith
  · rw [h]; nlinarith

lemma abs_cos_le_half_iff {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ π) :
    |cos θ| ≤ 1 / 2 ↔ π / 3 ≤ θ ∧ θ ≤ 2 * π / 3 := by
  have hpi := pi_pos
  have c1 : cos (π / 3) = 1 / 2 := cos_pi_div_three
  have c2 : cos (2 * π / 3) = -(1 / 2) := by
    rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, c1]
  constructor
  · intro h
    rw [abs_le] at h
    constructor
    · by_contra hc
      push Not at hc
      have := cos_lt_cos_of_nonneg_of_le_pi h0 (by linarith) hc
      linarith
    · by_contra hc
      push Not at hc
      have := cos_lt_cos_of_nonneg_of_le_pi (by positivity) hπ hc
      linarith
  · rintro ⟨h1, h2⟩
    rw [abs_le]
    constructor
    · have := cos_le_cos_of_nonneg_of_le_pi h0 (by linarith) h2
      linarith
    · have := cos_le_cos_of_nonneg_of_le_pi (by positivity) hπ h1
      linarith

/-- **(3) The chain of the rolling wheel.** For `θ ∈ [0, π]`, with coupling `b = |cos θ|`, every
pivot is positive iff `θ ∈ [π/3, 2π/3]`. -/
theorem rolling_chain_iff {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ π) :
    (∀ n, 0 < pivot |cos θ| n) ↔ π / 3 ≤ θ ∧ θ ≤ 2 * π / 3 := by
  rw [chain_pivots_pos_iff (abs_nonneg _)]
  exact abs_cos_le_half_iff h0 hπ

end Topimatic.RollingWheel
