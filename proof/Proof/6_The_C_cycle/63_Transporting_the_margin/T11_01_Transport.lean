/- Principal attachment: T11; location: Proof.
Used by the 33 anchors: none (outside the closure of the 33 anchors).
Role: support of T11, attached to its link of the schema path; not a proved step of the path. -/
import Proof.«7_The_E_cycle».«74_Band_squares».T12_05_DenseBlocks
import Proof.«2_Emergence».T16_33_TwoRays
import Proof.«6_The_C_cycle».«62_Positive_transmission».T09_01_Realization

/-! T11 in use: the margin of a block, transported by `Transmission.transport_margin`
(edge A11: "transporting a form with error ε consumes ε of margin").

Two forms on the coefficients `v` of a block:
* the near norm `N_near = N − N_far`;
* the form `Q = quad (Wm Z S c) v`.

The transport:
* `transport_tail` (T11): from the near norm to the form, error `ε_S(L)·card`
  (`tail_gap`: `|Q − N_near| ≤ N_far`, via `grasp_dominates` and `matrix_defect`). -/

noncomputable section

open Matrix Topimatic

namespace Topimatic.Transport

open RigidityFull EmergenceReturn Precision TauMuBounds DenseBlocks

variable {ι n : Type*} [Fintype n] [DecidableEq n]


/-- The near norm: over the zeros of height at most `H`. -/
def near (Z : Spectrum ι) (S H : ℝ) (c v : n → ℝ) : ℝ :=
  (∑' i, ‖Gv S c v (Z.γ i)‖ ^ 2)
    - ∑' i, (if |(Z.γ i).re| ≤ H then 0 else ‖Gv S c v (Z.γ i)‖ ^ 2)

/-! ### The tail gap -/

omit [DecidableEq n] in
/-- **The gap between the form and the near norm is at most the far norm**, on both sides.
Under Platt–Trudgian. -/
theorem tail_gap (Z : Spectrum ι) {H : ℝ} (hPT : PlattTrudgian Z H) {S : ℝ} (hS : 0 < S)
    (c v : n → ℝ) :
    |quad (Wm Z S c) v - near Z S H c v|
      ≤ ∑' i, (if |(Z.γ i).re| ≤ H then 0 else ‖Gv S c v (Z.γ i)‖ ^ 2) := by
  have hlow := GraspDominates.grasp_dominates Z hPT S hS c v
  have hdef := matrix_defect Z S hS c v
  rw [quad_Gam Z S hS] at hdef
  have hnn : 0 ≤ 2 * ∑' i, (Gv S c v (Z.γ i)).im ^ 2 :=
    mul_nonneg (by norm_num) (tsum_nonneg fun i => sq_nonneg _)
  unfold near
  rw [abs_le]
  constructor <;> linarith


omit [DecidableEq n] in
/-- **T11 on the tail.** If the near norm has margin `μ`, the form has margin
`μ − ε_S(L)·card`. -/
theorem transport_tail (Z : Spectrum ι) {ν : ℝ → ℝ} {H S L : ℝ} (hPT : PlattTrudgian Z H)
    (hC : TrudgianWindowCount Z ν H) (hS : 0 < S) (hL : 0 ≤ L)
    (hν : ∀ j : ℕ, 0 ≤ ν (H + j))
    (hsum : Summable (fun j : ℕ => ν (H + j) * Real.exp (-(L + j) ^ 2 / S ^ 2)))
    (c : n → ℝ) (hc : ∀ k, |c k| ≤ H - L) {μ : ℝ}
    (hμ : ∀ v : n → ℝ, μ * ∑ k, v k ^ 2 ≤ near Z S H c v) (v : n → ℝ) :
    (μ - thmQV_eps ν H S L * (Fintype.card n : ℝ)) * ∑ k, v k ^ 2 ≤ quad (Wm Z S c) v := by
  have hε0 : 0 ≤ thmQV_eps ν H S L := by
    unfold thmQV_eps
    have : 0 ≤ ∑' j : ℕ, ν (H + j) * Real.exp (-(L + j) ^ 2 / S ^ 2) :=
      tsum_nonneg fun j => mul_nonneg (hν j) (Real.exp_pos _).le
    positivity
  refine Transmission.transport_margin (fun w => near Z S H c w) (fun w => quad (Wm Z S c) w)
    (fun w => ∑ k, w k ^ 2) μ (thmQV_eps ν H S L * (Fintype.card n : ℝ)) hμ (fun w => ?_) v
  refine (tail_gap Z hPT hS c w).trans ?_
  have h2 := far_grasp_le Z hS H c w
  have hm : 0 ≤ ∑ k, |w k| := Finset.sum_nonneg fun k _ => abs_nonneg _
  have h3 : ∑ k, |w k| * tail Z S H (c k) ≤ thmQV_eps ν H S L * ∑ k, |w k| := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (tail_le Z hC hS hL (hc k) hsum) (abs_nonneg _)
  have h4 := mul_le_mul_of_nonneg_left h3 hm
  have h5 := mul_le_mul_of_nonneg_left (mass_sq_le w) hε0
  nlinarith [h2, h4, h5]

/-! ### The centre gap -/


end Topimatic.Transport

