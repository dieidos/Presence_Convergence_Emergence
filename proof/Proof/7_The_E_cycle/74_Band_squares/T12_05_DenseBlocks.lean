/- Principal attachment: T12; location: Proof.
Used by the 33 anchors: none (outside the closure of the 33 anchors).
Role: support of T12, attached to its link of the schema path; not a proved step of the path. -/
import Proof.«7_The_E_cycle».«74_Band_squares».T12_04_TauMuBounds
import Mathlib.LinearAlgebra.Vandermonde

/-! Dense blocks: the witnesses need not be close to each term.

`TauMuBounds.sum_sq_mulVec_ge`, read on the witness matrix `TauMuBounds.Mw`, requires a witness
zero near each center (dominant diagonal).
Here the only requirement is that the witness matrix be invertible:
* `near_sub_far_le`: under Platt–Trudgian, `Σ_k |G(γ_{z k})|² − N_far(G) ≤ Q(G)` for distinct
  witnesses of height at most `H` (without the factor 2 of `Precision.precision`);
* `blessed_of_sigma`: if `σ·Σ v² ≤ Σ_k (Σ_l M k l · v_l)²`, then `(σ − ε_S(L)·card)·Σ v² ≤ Q(G)`;

Scope: the comparison of the margin
with `ε·card` is not established in general: no explicit lower bound on this margin is proved
here. This is not a right-hand side. -/

noncomputable section

open Matrix Topimatic

namespace Topimatic.DenseBlocks

open RigidityFull Precision TauMuBounds

variable {ι n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- **Witnesses minus the far part.** Under Platt–Trudgian, the form dominates the capture on
distinct witnesses of height at most `H`, minus the far capture. -/
theorem near_sub_far_le (Z : Spectrum ι) {H : ℝ} (hPT : PlattTrudgian Z H) {S : ℝ}
    (hS : 0 < S) (c v : n → ℝ) (z : n → ι) (hz : Function.Injective z)
    (hzH : ∀ k, |(Z.γ (z k)).re| ≤ H) :
    (∑ k, ‖Gv S c v (Z.γ (z k))‖ ^ 2)
        - ∑' i, (if |(Z.γ i).re| ≤ H then 0 else ‖Gv S c v (Z.γ i)‖ ^ 2)
      ≤ quad (Wm Z S c) v := by
  classical
  have hdom := GraspDominates.grasp_dominates Z hPT S hS c v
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
  have hsub := hsN.tsum_sub hsFar
  have hsNear := hsN.sub hsFar
  have hnn : ∀ i, 0 ≤ ‖Gv S c v (Z.γ i)‖ ^ 2
      - (if |(Z.γ i).re| ≤ H then (0 : ℝ) else ‖Gv S c v (Z.γ i)‖ ^ 2) := by
    intro i
    split_ifs
    · simp only [sub_zero]; positivity
    · simp
  have h1 := hsNear.sum_le_tsum (Finset.univ.image z) (fun i _ => hnn i)
  rw [Finset.sum_image (fun a _ b _ h => hz h)] at h1
  have h2 : ∑ k, (‖Gv S c v (Z.γ (z k))‖ ^ 2
      - (if |(Z.γ (z k)).re| ≤ H then (0 : ℝ) else ‖Gv S c v (Z.γ (z k))‖ ^ 2))
      = ∑ k, ‖Gv S c v (Z.γ (z k))‖ ^ 2 :=
    Finset.sum_congr rfl fun k _ => by rw [if_pos (hzH k), sub_zero]
  rw [h2, hsub] at h1
  linarith

omit [DecidableEq n] in
/-- The value of the combination at a verified witness zero, read on the witness matrix. -/
lemma Gv_witness (Z : Spectrum ι) {H : ℝ} (hPT : PlattTrudgian Z H) (S : ℝ) (c v : n → ℝ)
    (z : n → ι) (hzH : ∀ k, |(Z.γ (z k)).re| ≤ H) (k : n) :
    ‖Gv S c v (Z.γ (z k))‖ ^ 2 = (∑ l, Mw Z S c z k l * v l) ^ 2 := by
  have him := hPT.real (z k) (hzH k)
  have hγ : Z.γ (z k) = ((Z.γ (z k)).re : ℂ) := Complex.ext (by simp) (by simp [him])
  rw [hγ, Gv_real, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Mw]
  ring

omit [DecidableEq n] in
/-- **Blessed by the margin of the witnesses.** -/
theorem blessed_of_sigma (Z : Spectrum ι) {ν : ℝ → ℝ} {H S L : ℝ} (hPT : PlattTrudgian Z H)
    (hC : TrudgianWindowCount Z ν H) (hS : 0 < S) (hL : 0 ≤ L)
    (hν : ∀ j : ℕ, 0 ≤ ν (H + j))
    (hsum : Summable (fun j : ℕ => ν (H + j) * Real.exp (-(L + j) ^ 2 / S ^ 2)))
    (c : n → ℝ) (hc : ∀ k, |c k| ≤ H - L) (z : n → ι) (hz : Function.Injective z)
    (hzH : ∀ k, |(Z.γ (z k)).re| ≤ H) {σ : ℝ}
    (hσ : ∀ v : n → ℝ, σ * ∑ k, v k ^ 2 ≤ ∑ k, (∑ l, Mw Z S c z k l * v l) ^ 2) (v : n → ℝ) :
    (σ - thmQV_eps ν H S L * (Fintype.card n : ℝ)) * ∑ k, v k ^ 2 ≤ quad (Wm Z S c) v := by
  have hε0 : 0 ≤ thmQV_eps ν H S L := by
    unfold thmQV_eps
    have : 0 ≤ ∑' j : ℕ, ν (H + j) * Real.exp (-(L + j) ^ 2 / S ^ 2) :=
      tsum_nonneg fun j => mul_nonneg (hν j) (Real.exp_pos _).le
    positivity
  have h1 := near_sub_far_le Z hPT hS c v z hz hzH
  simp_rw [Gv_witness Z hPT S c v z hzH] at h1
  have h2 := far_grasp_le Z hS H c v
  have hm : 0 ≤ ∑ k, |v k| := Finset.sum_nonneg fun k _ => abs_nonneg _
  have h3 : ∑ k, |v k| * tail Z S H (c k) ≤ thmQV_eps ν H S L * ∑ k, |v k| := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (tail_le Z hC hS hL (hc k) hsum) (abs_nonneg _)
  have h4 := mul_le_mul_of_nonneg_left h3 hm
  have h5 := mul_le_mul_of_nonneg_left (mass_sq_le v) hε0
  have h6 := hσ v
  have e : (σ - thmQV_eps ν H S L * (Fintype.card n : ℝ)) * ∑ k, v k ^ 2
      = σ * ∑ k, v k ^ 2 - thmQV_eps ν H S L * ((Fintype.card n : ℝ) * ∑ k, v k ^ 2) := by ring
  rw [e]
  nlinarith [h1, h2, h4, h5, h6]



/-! ### Regular blocks: Vandermonde -/



end Topimatic.DenseBlocks

