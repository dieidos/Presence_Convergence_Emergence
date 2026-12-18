/- Principal attachment: T7; location: Proof.
Used by the 33 anchors: none (outside the closure of the 33 anchors).
Role: support of T7, attached to its link of the schema path; not a proved step of the path. -/
import Proof.«5_The_P_cycle».«53_Returning_readings».T07_05_ApproxPinchZeta

/-! The combination of `n` translates read at a point, its norm expanded, and its square as a
combination of Gaussians indexed by pairs. Used by the tight chain (`ArchTight`, `SmoothPart`,
`Intermediate`). -/

noncomputable section

open Matrix Topimatic

namespace Topimatic.TranslateCombination

open ConePinch ApproxPinchZeta ClauseC

variable {n : Type*} [Fintype n]

/-- The combination of `n` translates, read at the point `r`. -/
def GG (S : ℝ) (c a : n → ℝ) (r : ℝ) : ℝ := ∑ i, a i * tr S (c i) r

/-- The norm `N`, expanded. -/
lemma qf_geo (S : ℝ) (c a : n → ℝ) :
    qf (geo S c) a = ∑ i, ∑ j, a i * a j * Real.exp (-((c i - c j) / 2) ^ 2 / S ^ 2) := by
  unfold qf geo dotProduct mulVec dotProduct
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The square of the combination is a combination of Gaussians indexed by pairs. -/
lemma GG_sq {S : ℝ} (hS : 0 < S) (c a : n → ℝ) (r : ℝ) :
    ∑ p : n × n, a p.1 * a p.2 * Real.exp (-((c p.1 - c p.2) / 2) ^ 2 / S ^ 2)
        * Real.exp (-((r - (c p.1 + c p.2) / 2) / S) ^ 2)
      = GG S c a r ^ 2 := by
  have hsq : GG S c a r ^ 2
      = ∑ i, ∑ j, a i * a j * (tr S (c i) r * tr S (c j) r) := by
    unfold GG
    rw [pow_two, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [Fintype.sum_prod_type, hsq]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h := tr_mul hS (c i) (c j) r
  unfold ew at h
  rw [h]
  ring

end Topimatic.TranslateCombination

