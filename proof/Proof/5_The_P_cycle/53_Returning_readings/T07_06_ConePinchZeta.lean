/- Principal attachment: T7; location: Proof.
Used by the 33 anchors: none (outside the closure of the 33 anchors).
Role: support of T7, attached to its link of the schema path; not a proved step of the path. -/
import Proof.«5_The_P_cycle».«53_Returning_readings».T07_04_ConePinch
import Proof.«7_The_E_cycle».«71_Presence».A13_01_MirrorGap
import Proof.«2_Emergence».T16_12_SignedCoverageAudit

/-! The pinch in the cone for ζ, at the emergence width `S_adm`:
  RH ⇔ for every finite family of centres and two vectors `p, q` with nonnegative coordinates,
        Q(p + q) ≤ 2 (Q(p) + Q(q)),
where `Q` is the form of the arithmetic matrix, computed from the primes. The other jaw,
`Q(p) + Q(q) ≤ Q(p + q)`, is proved without hypothesis.
Ingredients: `ConePinch.sum_pinched`, positivity of the entries (`emergence_entries_pos`), the
exact defect (`matrix_defect`) and `emergence_with_negative_collective_if_not_RH`.
This is an equivalence: proving its right-hand side would prove the hypothesis. -/

noncomputable section

open Matrix

namespace Topimatic.ConePinchZeta

open RigidityFull EmergenceReturn PCEClosureAudit

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- Under RH, the arithmetic form is nonnegative on every combination, at every width. -/
theorem quad_nonneg_of_RH (hRH : RiemannHypothesis) {S : ℝ} (hS : 0 < S) (c v : n → ℝ) :
    0 ≤ quad (primeMatrix S c) v := by
  have hpure := pure_of_RH ZetaSpectrum.spectrum hRH
  have hdef := matrix_defect ZetaSpectrum.spectrum S hS c v
  have hzero : ∑' i, (Gv S c v (ZetaSpectrum.spectrum.γ i)).im ^ 2 = 0 := by
    have : ∀ i, (Gv S c v (ZetaSpectrum.spectrum.γ i)).im ^ 2 = 0 := fun i => by
      rw [MirrorGap.Gv_im_eq_zero S c v (hpure i)]; ring
    simp only [this, tsum_zero]
  rw [hzero, mul_zero] at hdef
  have hG : 0 ≤ quad (Gam ZetaSpectrum.spectrum S c) v := by
    rw [quad_Gam ZetaSpectrum.spectrum S hS]
    exact tsum_nonneg fun i => by positivity
  rw [primeMatrix_eq_Wm S hS]
  linarith

omit [Fintype n] [DecidableEq n] in
/-- The arithmetic matrix is symmetric. -/
lemma primeMatrix_symm {S : ℝ} (hS : 0 < S) (c : n → ℝ) : (primeMatrix S c).IsSymm := by
  have h := primeMatrix_hermitian S hS c
  simpa only [IsHermitian, conjTranspose_eq_transpose_of_trivial] using h


/-- **RH is equivalent to the pinch in the cone.** -/
theorem rh_iff_cone_pinch :
    RiemannHypothesis ↔ ∀ (cs : Finset ℝ) (p q : cs → ℝ), (∀ i, 0 ≤ p i) → (∀ i, 0 ≤ q i) →
      quad (primeMatrix AdmissibleWidth.Sadm (fun t : cs => (t : ℝ))) (p + q)
        ≤ 2 * (quad (primeMatrix AdmissibleWidth.Sadm (fun t : cs => (t : ℝ))) p
          + quad (primeMatrix AdmissibleWidth.Sadm (fun t : cs => (t : ℝ))) q) := by
  constructor
  · intro hRH cs p q hp hq
    exact ((ConePinch.sum_pinched _ (primeMatrix_symm AdmissibleWidth.Sadm_pos _)
      (fun i j => (emergence_entries_pos _ i j).le)).2.mp
        (fun v => quad_nonneg_of_RH hRH AdmissibleWidth.Sadm_pos _ v)) p q hp hq
  · intro h
    by_contra hnot
    obtain ⟨cs, v, -, hneg, -, -⟩ := emergence_with_negative_collective_if_not_RH hnot
    have hall := (ConePinch.sum_pinched _ (primeMatrix_symm AdmissibleWidth.Sadm_pos _)
      (fun i j => (emergence_entries_pos (fun t : cs => (t : ℝ)) i j).le)).2.mpr (h cs)
    have := hall v
    unfold ConePinch.qf at this
    unfold quad at hneg
    linarith

end Topimatic.ConePinchZeta

