/- Principal attachment: T12; location: Proof.
Used by the 33 anchors: none (outside the closure of the 33 anchors).
Role: support of T12, attached to its link of the schema path; not a proved step of the path. -/
import Proof.«7_The_E_cycle».«71_Presence».A13_01_MirrorGap

/-! A combination of two established results among the eighteen forms: T12/T13 (under
Platt–Trudgian, the gap between grasping and blessing comes only from the zeros beyond the
verified height) read on T7 (any combination, any number of terms, any signs).

* `grasp_dominates`: under `PlattTrudgian Z H`, for every combination of translates,
  `Q(G) ≥ N(G) − 2·N_far(G)`, where `N` is the norm over all zeros and `N_far` the norm over the
  zeros of height greater than `H`.
No bound depends on the number of terms or on the signs. This is not a right-hand side: the
condition on the far norm is not established for every combination. -/

noncomputable section

open Matrix Topimatic

namespace Topimatic.GraspDominates

open RigidityFull

variable {ι n : Type*} [Fintype n] [DecidableEq n]

lemma im_sq_le_norm_sq (w : ℂ) : w.im ^ 2 ≤ ‖w‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  nlinarith [mul_self_nonneg w.re]

omit [DecidableEq n] in
/-- **Blessing dominates the near norm minus the far norm.** Under Platt–Trudgian at height
`H`, for every combination of translates, whatever the number of terms and the signs. -/
theorem grasp_dominates (Z : Spectrum ι) {H : ℝ} (hPT : PlattTrudgian Z H) (S : ℝ) (hS : 0 < S)
    (c v : n → ℝ) :
    (∑' i, ‖Gv S c v (Z.γ i)‖ ^ 2)
        - 2 * ∑' i, (if |(Z.γ i).re| ≤ H then 0 else ‖Gv S c v (Z.γ i)‖ ^ 2)
      ≤ quad (Wm Z S c) v := by
  have hgap := MirrorGap.mirror_gap_beyond Z hPT S hS c v
  rw [quad_Gam Z S hS] at hgap
  have hsN := summable_Gv_norm Z S hS c v
  have hsFar : Summable (fun i => if |(Z.γ i).re| ≤ H then (0 : ℝ)
      else ‖Gv S c v (Z.γ i)‖ ^ 2) := by
    refine Summable.of_nonneg_of_le (fun i => ?_) (fun i => ?_) hsN
    · split_ifs
      · exact le_rfl
      · positivity
    · split_ifs
      · positivity
      · exact le_rfl
  have hsIm : Summable (fun i => if |(Z.γ i).re| ≤ H then (0 : ℝ)
      else (Gv S c v (Z.γ i)).im ^ 2) := by
    refine Summable.of_nonneg_of_le (fun i => ?_) (fun i => ?_) hsN
    · split_ifs
      · exact le_rfl
      · positivity
    · split_ifs
      · positivity
      · exact im_sq_le_norm_sq _
  have hle : ∑' i, (if |(Z.γ i).re| ≤ H then (0 : ℝ) else (Gv S c v (Z.γ i)).im ^ 2)
      ≤ ∑' i, (if |(Z.γ i).re| ≤ H then (0 : ℝ) else ‖Gv S c v (Z.γ i)‖ ^ 2) := by
    refine hsIm.tsum_le_tsum (fun i => ?_) hsFar
    split_ifs
    · exact le_rfl
    · exact im_sq_le_norm_sq _
  linarith


end Topimatic.GraspDominates

