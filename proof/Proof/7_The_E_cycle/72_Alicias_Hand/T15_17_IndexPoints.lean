/- Principal attachment: T15; location: Proof.
Used by the 33 anchors: none (outside the closure of the 33 anchors).
Role: support of T15, attached to its link of the schema path; not a proved step of the path. -/
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_16_Inflection

/-! "The concave-convex ratio of the palm is necessarily held taut so that the index points."
(The author.)

The index, at finite step. For the function computed by the primes, `F_S(c) = e^{c²/S²} k_S(c)`,
the index at centre `m` and step `h` is the rescaled slope of the logarithm:
  `idx S F m h = (S²/4h) · log (F(m+h) / F(m−h))`.

  * `idx_single`: for a single zero of the line, the index is exactly its position `γ`, whatever
    the centre and the step. The index points.
  * `idx_mono_iff`: where `F` is strictly positive, the index advances with the centre if and
    only if the palm is taut: `idx(m−h) ≤ idx(m+h)  ⇔  F(m)² ≤ F(m+2h) F(m−2h)`.
  * `pair_vanishes_at_index`: the part of a single pair vanishes at the Index `x + πS²/(4δ)`.
    The logarithm is no longer defined there: the index has nothing left to point at.

Hence: the index points everywhere (it is defined and it advances) if and only if the palm is
taut everywhere. This is an equivalence; neither side is proved on its own. -/

noncomputable section

namespace Topimatic.IndexPoints

open Topimatic.Inflection

/-- The index at centre `m`, at step `h`. -/
def idx (S : ℝ) (F : ℝ → ℝ) (m h : ℝ) : ℝ := S ^ 2 / (4 * h) * Real.log (F (m + h) / F (m - h))

lemma Fz_pos (S γ c : ℝ) : 0 < Fz S γ c := by unfold Fz; positivity

/-- **A single zero: the index points exactly at its position.** -/
theorem idx_single {S h : ℝ} (hS : S ≠ 0) (hh : h ≠ 0) (γ m : ℝ) : idx S (Fz S γ) m h = γ := by
  have hF0 : Fz S γ m ≠ 0 := (Fz_pos S γ m).ne'
  have r : Fz S γ (m + h) / Fz S γ (m - h) = Real.exp (4 * γ * h / S ^ 2) := by
    rw [Fz_shift hS, show m - h = m + -h by ring, Fz_shift hS, mul_div_mul_left _ _ hF0,
      ← Real.exp_sub]
    congr 1
    ring
  unfold idx
  rw [r, Real.log_exp]
  field_simp

/-- **The index advances if and only if the palm is taut.** -/
theorem idx_mono_iff {S h : ℝ} (hS : S ≠ 0) (hh : 0 < h) (F : ℝ → ℝ) (m : ℝ)
    (h0 : 0 < F m) (hp : 0 < F (m + 2 * h)) (hm : 0 < F (m - 2 * h)) :
    idx S F (m - h) h ≤ idx S F (m + h) h ↔ F m ^ 2 ≤ F (m + 2 * h) * F (m - 2 * h) := by
  have hc : 0 < S ^ 2 / (4 * h) := by positivity
  unfold idx
  rw [show m - h + h = m by ring, show m - h - h = m - 2 * h by ring,
    show m + h + h = m + 2 * h by ring, show m + h - h = m by ring,
    mul_le_mul_iff_of_pos_left hc, Real.log_le_log_iff (div_pos h0 hm) (div_pos hp h0),
    div_le_div_iff₀ hm h0]
  constructor <;> intro h' <;> nlinarith [h']

/-- **The hollow palm: at the Index, the part of a pair vanishes.** -/
theorem pair_vanishes_at_index {S δ : ℝ} (hS : S ≠ 0) (hδ : δ ≠ 0) (x : ℝ) :
    Fp S x δ (x + Real.pi * S ^ 2 / (4 * δ)) = 0 := by
  have e : 2 * δ * (x + Real.pi * S ^ 2 / (4 * δ) - x) / S ^ 2 = Real.pi / 2 := by
    field_simp; ring
  unfold Fp
  rw [e, Real.cos_pi_div_two, mul_zero]

end Topimatic.IndexPoints

