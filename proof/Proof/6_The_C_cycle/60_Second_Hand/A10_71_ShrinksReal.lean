/- Second Hand (cycle C, reception) and the return; edge served: A10 (soundness of a checked reading), with T15 for the panels of Alicia's Hand; part of the convergence of the boxes for the public prover.
Principal attachment: A10; location: Proof.
Used by the 33 anchors: none. -/
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_70_Slice

/-! # The real choices of the parameters

* `encReal_eq`: the real bound of a box is the shrinking part plus the remainder;
* `ER_tendsto`: the bound of the remainder, summed over the abscissa indices, tends to `0` with
  the cut `N`;
* `centre_bounds`: the centres of the panels of the slices lie in the closed rectangle.

No `sorry`, no `axiom`. -/

namespace Topimatic.PublicProver
open BoxCheck Filter Topology

theorem encReal_eq (bs : List ℕ) (m N k : ℕ) (c h : ℂ) (d e : ℝ) (hd : absSum h = 2 * d) :
    encReal (panelExact bs m N k 1 c) h d e =
      smallPart bs m N k d c + 2 * (e - panelErrReal c bs m N k 1 d) := by
  unfold encReal smallPart
  rw [hd]
  ring

theorem ER_tendsto (kk Q : ℕ) {A : ℝ} (hA : 0 ≤ A) :
    Tendsto (fun N : ℕ => ∑ q' ∈ Finset.Icc 2 Q, epsReal2 kk N q' A A) atTop (𝓝 0) := by
  have := tendsto_finset_sum (Finset.Icc 2 Q) fun q' hq' =>
    epsReal2_tendsto kk q' (Finset.mem_Icc.mp hq').1 hA hA
  simpa using this

/-- The remainder at a centre is at most the remainder at the bound `A` of the magnitudes. -/
theorem ER_le (kk N Q : ℕ) {c : ℂ} {A : ℝ} (h1 : absSum (c - 1) + 1 / 4 + 1 ≤ A)
    (h2 : absSum c + 1 / 4 + 1 ≤ A) :
    ∑ q' ∈ Finset.Icc 2 Q, epsReal2 kk N q' (absSum (c - 1) + 1 / 4 + 1) (absSum c + 1 / 4 + 1) ≤
      ∑ q' ∈ Finset.Icc 2 Q, epsReal2 kk N q' A A :=
  Finset.sum_le_sum fun q' _ => epsReal2_mono kk N q'
    (by have := absSum_nonneg (c - 1); linarith) (by have := absSum_nonneg c; linarith) h1 h2

/-- **The centres of the panels lie in the rectangle.** -/
theorem centre_bounds {w a t : ℚ} (hw : 0 < w) (hat : a ≤ t) {m : ℕ} (hm : 0 < m) {s c j : ℕ}
    (hs : s < 4) (hc : c < m) (hj : j < 16) :
    let sd := sideData w a t (m * sliceLen) s
    let z := qc (sd.1 + ((c * sliceLen : ℕ) : ℚ) * sd.2.2.1 + sd.2.2.1 / 2)
      (sd.2.1 + ((c * sliceLen : ℕ) : ℚ) * sd.2.2.2 + sd.2.2.2 / 2) + (j : ℂ) * qc sd.2.2.1 sd.2.2.2
    (1 / 2 - w : ℝ) ≤ z.re ∧ z.re ≤ 1 / 2 + w ∧ (a : ℝ) ≤ z.im ∧ z.im ≤ t := by
  intro sd z
  have hL : (sliceLen : ℕ) = 16 := rfl
  set v : ℝ := (c : ℝ) * 16 + 1 / 2 + j with hv
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hn : (0 : ℝ) < (m : ℝ) * 16 := by positivity
  have hv0 : 0 ≤ v := by positivity
  have hv1 : v ≤ (m : ℝ) * 16 := by
    have : (c : ℝ) + 1 ≤ m := by exact_mod_cast hc
    have : (j : ℝ) + 1 ≤ 16 := by exact_mod_cast hj
    linarith
  set u : ℝ := v / ((m : ℝ) * 16) with hu
  have u0 : 0 ≤ u := div_nonneg hv0 hn.le
  have u1 : u ≤ 1 := (div_le_one hn).mpr hv1
  have hre : z.re = (sd.1 : ℝ) + v * sd.2.2.1 := by
    simp only [z, qc, Complex.add_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
      zero_mul, sub_zero, hL]
    push_cast
    ring
  have him : z.im = (sd.2.1 : ℝ) + v * sd.2.2.2 := by
    simp only [z, qc, Complex.add_im, Complex.mul_im, Complex.natCast_re, Complex.natCast_im,
      zero_mul, add_zero, hL]
    push_cast
    ring
  have hwR : (0 : ℝ) < w := by exact_mod_cast hw
  have hatR : (a : ℝ) ≤ t := by exact_mod_cast hat
  rw [hre, him]
  have key : ∀ x : ℝ, v * (x / ((m : ℝ) * 16)) = x * u := fun x => by rw [hu]; ring
  obtain rfl | rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by omega
  · simp only [sd, sideData, hL]
    push_cast
    rw [show (v : ℝ) * (2 * (w : ℝ) / ((m : ℝ) * 16)) = 2 * w * u by rw [hu]; ring]
    refine ⟨by first | linarith | nlinarith, by first | linarith | nlinarith, by first | linarith, by first | linarith⟩
  · simp only [sd, sideData, hL]
    push_cast
    rw [show (v : ℝ) * (((t : ℝ) - a) / ((m : ℝ) * 16)) = (t - a) * u by rw [hu]; ring]
    refine ⟨by first | linarith, by first | linarith, by first | linarith | nlinarith, by first | linarith | nlinarith⟩
  · simp only [sd, sideData, hL]
    push_cast
    rw [show (v : ℝ) * (-(2 * (w : ℝ)) / ((m : ℝ) * 16)) = -(2 * w * u) by rw [hu]; ring]
    refine ⟨by first | linarith | nlinarith, by first | linarith | nlinarith, by first | linarith, by first | linarith⟩
  · simp only [sd, sideData, hL]
    push_cast
    rw [show (v : ℝ) * (-((t : ℝ) - a) / ((m : ℝ) * 16)) = -((t - a) * u) by rw [hu]; ring]
    refine ⟨by first | linarith, by first | linarith, by first | linarith | nlinarith, by first | linarith | nlinarith⟩


end Topimatic.PublicProver
