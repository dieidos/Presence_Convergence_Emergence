/- Principal attachment: A13; location: Proof.
Used by the 33 anchors: none (outside the closure of the 33 anchors).
Role: support of A13, attached to its link of the schema path; not a proved step of the path. -/
import Proof.«6_The_C_cycle».«64_Collective_reception».A12_12_SchurMirrorIdentity

/-! The mirror gap under a sealed verdict. For every finite real combination `G` of translates,
`matrix_defect` (edge A13) gives `N(G) − Q(G) = 2 Σ_ρ (Im G(γ_ρ))²`. Under Platt–Trudgian, a zero
of height `|Re γ| ≤ H` is real: `G` is real there, and its reading lies on the mirror. The gap
therefore only involves the zeros beyond `H`:
  `N(G) − Q(G) = 2 Σ_{|Re γ_ρ| > H} (Im G(γ_ρ))²`.
This is not a computed margin; it follows from the verdict. Nothing is claimed beyond `H`. -/

noncomputable section

open Matrix Classical

namespace Topimatic.MirrorGap

open RigidityFull EmergenceReturn

variable {ι n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- At a real point, a real combination of translates is real. -/
lemma Gv_im_eq_zero (S : ℝ) (c v : n → ℝ) {z : ℂ} (hz : z.im = 0) : (Gv S c v z).im = 0 := by
  have hconj : (starRingEnd ℂ) z = z := Complex.conj_eq_iff_im.mpr hz
  have h := Gv_conj S c v z
  rw [hconj] at h
  exact Complex.conj_eq_iff_im.mp h.symm


omit [DecidableEq n] in
/-- **The mirror gap only involves the zeros beyond `H`.** -/
theorem mirror_gap_beyond (Z : Spectrum ι) {H : ℝ} (hPT : PlattTrudgian Z H) (S : ℝ) (hS : 0 < S)
    (c v : n → ℝ) :
    quad (Gam Z S c) v - quad (Wm Z S c) v
      = 2 * ∑' i, (if |(Z.γ i).re| ≤ H then 0 else (Gv S c v (Z.γ i)).im ^ 2) := by
  rw [matrix_defect Z S hS c v]
  congr 1
  apply tsum_congr
  intro i
  split_ifs with h
  · rw [Gv_im_eq_zero S c v (hPT.real i h)]
    simp
  · rfl

end Topimatic.MirrorGap

