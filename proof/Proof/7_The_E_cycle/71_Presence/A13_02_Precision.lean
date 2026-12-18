/- Principal attachment: A13; location: Proof.
Used by the 33 anchors: none (outside the closure of the 33 anchors).
Role: support of A13, attached to its link of the schema path; not a proved step of the path. -/
import Proof.«7_The_E_cycle».«74_Band_squares».T12_03_GraspDominates

/-! The first crossing, dug deeper: the fatigue moves from the width to the precision.

`GraspDominates.grasp_dominates`: under Platt–Trudgian, `Q(G) ≥ N(G) − 2·N_far(G)`. Here the far
norm is bounded by the mass of the coefficients:
* `tail Z S H p`: the norm of a single translate centred at `p` over the zeros beyond `H`;
* `far_grasp_le`: `N_far(G) ≤ (Σ|v_k|) · Σ_k |v_k| · tail(c_k)`;
* `precision`: under Platt–Trudgian, if `tail(c_k) ≤ τ` for each centre,
  `Q(G) ≥ N(G) − 2τ·(Σ|v_k|)²`, for any number of terms and all signs.

In the sixteen-vertex diagram, this is the large square E read along its two sides up to the
Hand: on the left T7 — A7 — T13 — A13 — T15 (the identity `N − Q = 2Σ(Im G)²`), on the right
T12 — A15 (the remainder bounded by its row sums). A13 asks for "a bound on N − Q": here is one,
in terms of mass.

No upper bound on the primes is used. This is not a right-hand side: combinations whose norm is
smaller than `2τ` times the square of their mass are not covered. -/

noncomputable section

open Matrix Topimatic

namespace Topimatic.Precision

open RigidityFull

variable {ι n : Type*} [Fintype n] [DecidableEq n]

/-- The norm of a single translate centred at `p` over the zeros of height greater than `H`. -/
def tail (Z : Spectrum ι) (S H p : ℝ) : ℝ :=
  ∑' i, (if |(Z.γ i).re| ≤ H then 0 else ‖g S (Z.γ i - p)‖ ^ 2)

omit [Fintype n] [DecidableEq n] in
lemma summable_far (Z : Spectrum ι) {S : ℝ} (hS : 0 < S) (H p : ℝ) :
    Summable (fun i => if |(Z.γ i).re| ≤ H then (0 : ℝ) else ‖g S (Z.γ i - p)‖ ^ 2) := by
  have h := summable_Gam_term Z S hS p p
  have e : ∀ i, ((starRingEnd ℂ) (g S (Z.γ i - p)) * g S (Z.γ i - p)).re
      = ‖g S (Z.γ i - p)‖ ^ 2 := fun i => by
    rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  simp_rw [e] at h
  refine Summable.of_nonneg_of_le (fun i => ?_) (fun i => ?_) h
  · split_ifs
    · exact le_rfl
    · positivity
  · split_ifs
    · positivity
    · exact le_rfl


omit [DecidableEq n] in
/-- At a point, the square of the combination is bounded by the mass of the coefficients times
the weighted sum of the squares of the translates. -/
lemma Gv_norm_sq_le (S : ℝ) (c v : n → ℝ) (z : ℂ) :
    ‖Gv S c v z‖ ^ 2 ≤ (∑ k, |v k|) * ∑ k, |v k| * ‖g S (z - c k)‖ ^ 2 := by
  have h1 : ‖Gv S c v z‖ ≤ ∑ k, |v k| * ‖g S (z - c k)‖ := by
    unfold Gv
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h2 : (∑ k, |v k| * ‖g S (z - c k)‖) ^ 2
      ≤ (∑ k, |v k|) * ∑ k, |v k| * ‖g S (z - c k)‖ ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset n)
      (fun k => Real.sqrt |v k|) (fun k => Real.sqrt |v k| * ‖g S (z - c k)‖)
    have e1 : ∀ k, Real.sqrt |v k| * (Real.sqrt |v k| * ‖g S (z - c k)‖)
        = |v k| * ‖g S (z - c k)‖ := fun k => by
      rw [← mul_assoc, Real.mul_self_sqrt (abs_nonneg _)]
    have e2 : ∀ k, Real.sqrt |v k| ^ 2 = |v k| := fun k => Real.sq_sqrt (abs_nonneg _)
    have e3 : ∀ k, (Real.sqrt |v k| * ‖g S (z - c k)‖) ^ 2 = |v k| * ‖g S (z - c k)‖ ^ 2 :=
      fun k => by rw [mul_pow, Real.sq_sqrt (abs_nonneg _)]
    simp_rw [e1, e2, e3] at hcs
    exact hcs
  have h0 : 0 ≤ ‖Gv S c v z‖ := norm_nonneg _
  calc ‖Gv S c v z‖ ^ 2 ≤ (∑ k, |v k| * ‖g S (z - c k)‖) ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ ≤ _ := h2

omit [DecidableEq n] in
/-- **The far norm is bounded by the mass of the coefficients.** -/
theorem far_grasp_le (Z : Spectrum ι) {S : ℝ} (hS : 0 < S) (H : ℝ) (c v : n → ℝ) :
    ∑' i, (if |(Z.γ i).re| ≤ H then 0 else ‖Gv S c v (Z.γ i)‖ ^ 2)
      ≤ (∑ k, |v k|) * ∑ k, |v k| * tail Z S H (c k) := by
  have hsk : ∀ k, Summable (fun i => |v k|
      * (if |(Z.γ i).re| ≤ H then (0 : ℝ) else ‖g S (Z.γ i - c k)‖ ^ 2)) :=
    fun k => (summable_far Z hS H (c k)).mul_left _
  have hsum : Summable (fun i => (∑ k, |v k|) * ∑ k, |v k|
      * (if |(Z.γ i).re| ≤ H then (0 : ℝ) else ‖g S (Z.γ i - c k)‖ ^ 2)) :=
    (summable_sum fun k _ => hsk k).mul_left _
  have hpt : ∀ i, (if |(Z.γ i).re| ≤ H then (0 : ℝ) else ‖Gv S c v (Z.γ i)‖ ^ 2)
      ≤ (∑ k, |v k|) * ∑ k, |v k|
        * (if |(Z.γ i).re| ≤ H then (0 : ℝ) else ‖g S (Z.γ i - c k)‖ ^ 2) := by
    intro i
    by_cases hi : |(Z.γ i).re| ≤ H
    · simp [hi]
    · simp only [hi, if_false]
      exact Gv_norm_sq_le S c v (Z.γ i)
  have hnn : ∀ i, 0 ≤ (if |(Z.γ i).re| ≤ H then (0 : ℝ) else ‖Gv S c v (Z.γ i)‖ ^ 2) := by
    intro i
    split_ifs
    · exact le_rfl
    · positivity
  have hsL : Summable (fun i => if |(Z.γ i).re| ≤ H then (0 : ℝ)
      else ‖Gv S c v (Z.γ i)‖ ^ 2) := Summable.of_nonneg_of_le hnn hpt hsum
  have hle := hsL.tsum_le_tsum hpt hsum
  refine hle.trans (le_of_eq ?_)
  rw [tsum_mul_left, Summable.tsum_finsetSum fun k _ => hsk k]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [tsum_mul_left]
  rfl

omit [DecidableEq n] in
/-- **The precision theorem.** Under Platt–Trudgian at height `H`, if the far norm of each
translate is at most `τ`, then for every combination, whatever the number of terms and the
signs: `Q(G) ≥ N(G) − 2τ·(Σ|v_k|)²`. -/
theorem precision (Z : Spectrum ι) {H : ℝ} (hPT : PlattTrudgian Z H) {S : ℝ} (hS : 0 < S)
    (c v : n → ℝ) {τ : ℝ} (hτ : ∀ k, tail Z S H (c k) ≤ τ) :
    quad (Gam Z S c) v - 2 * τ * (∑ k, |v k|) ^ 2 ≤ quad (Wm Z S c) v := by
  have h1 := GraspDominates.grasp_dominates Z hPT S hS c v
  have h2 := far_grasp_le Z hS H c v
  have h3 : ∑ k, |v k| * tail Z S H (c k) ≤ τ * ∑ k, |v k| := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hτ k) (abs_nonneg _)
  have hm : 0 ≤ ∑ k, |v k| := Finset.sum_nonneg fun k _ => abs_nonneg _
  have h4 := mul_le_mul_of_nonneg_left h3 hm
  rw [quad_Gam Z S hS]
  nlinarith [h1, h2, h4]


omit [DecidableEq n] in
lemma mass_sq_le (v : n → ℝ) : (∑ k, |v k|) ^ 2 ≤ (Fintype.card n : ℝ) * ∑ k, v k ^ 2 := by
  have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset n)) (f := fun k => |v k|)
  simp only [sq_abs, Finset.card_univ] at h
  exact h


end Topimatic.Precision

