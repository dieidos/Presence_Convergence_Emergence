/- T13 to T15. Reduce the two pointwise ζ boxes to bounds on the exact
prime polynomial with the error margins used in the archived calculation.
Principal attachment: T15; location: Proof. -/
import Proof.«7_The_E_cycle».«71_Presence».T13_11_AliciaPrimeJet
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_31_AliciaCheckedContours

noncomputable section
namespace Topimatic.AliciaPrimeJet
open Filter Topology Complex Metric AliciaContourPiece AliciaContourPanels PublishedHypotheses

def anchor : ℂ := ⟨20,23⟩
def archivePoly := jet (regularHead 200000) anchor 120
def padding (M L : ℝ) := M*(L/32)^121/(1-L/32) +
  smallCircleError anchor 200000 * ∑ j ∈ Finset.range 121, (L/9)^j

/-- Componentwise padded enclosure of a finite polynomial evaluation. -/
def Margins (b : Box) (v : ℂ) (e : ℝ) : Prop :=
  b.reLo ≤ (scale : ℝ)*(v.re-e) ∧ (scale : ℝ)*(v.re+e) ≤ b.reHi ∧
  b.imLo ≤ (scale : ℝ)*(v.im-e) ∧ (scale : ℝ)*(v.im+e) ≤ b.imHi

private theorem contains_of_margin {b : Box} {v w : ℂ} {e : ℝ}
    (h : Margins b v e) (err : ‖w-v‖ ≤ e) : b.contains w := by
  obtain ⟨rl,ru,il,iu⟩ := h
  have r := abs_le.mp ((Complex.abs_re_le_norm (w-v)).trans err)
  have i := abs_le.mp ((Complex.abs_im_le_norm (w-v)).trans err)
  rw [Complex.sub_re] at r
  rw [Complex.sub_im] at i
  have pos : 0 ≤ (scale : ℝ) := by norm_num [scale]
  exact ⟨rl.trans (mul_le_mul_of_nonneg_left (by linarith [r.1]) pos),
    (mul_le_mul_of_nonneg_left (by linarith [r.2]) pos).trans ru,
    il.trans (mul_le_mul_of_nonneg_left (by linarith [i.1]) pos),
    (mul_le_mul_of_nonneg_left (by linarith [i.2]) pos).trans iu⟩

theorem sample_of_jet (p : Panel) (g : Segment) {M L : ℝ} (hM : 0 ≤ M)
    (large : ∀ z ∈ sphere anchor 32, ‖zetaReg z‖ ≤ M) (radius : L < 32)
    (covers : ∀ t ∈ Set.Icc (0:ℝ) 1, ‖g.point t-anchor‖ + 1/4 ≤ L)
    (away : ∀ t ∈ Set.Icc (0:ℝ) 1, g.point t ≠ 1)
    (polynomial : ∀ t ∈ Set.Icc (0:ℝ) 1,
      Margins p.value (archivePoly (g.point t)) (padding M L) ∧
      Margins p.derivative (deriv archivePoly (g.point t)) (padding M L / (1/4))) :
    Sampled p g := by
  intro t ht
  let s := g.point t
  have cover : ‖s-anchor‖+1/4 ≤ L := covers t ht
  have bound (z : ℂ) (hz : ‖z-anchor‖ ≤ L) : ‖zetaReg z-archivePoly z‖ ≤ padding M L :=
    jet_value_error (a := anchor) rfl (N := 200000) (by decide) 120 hM hz radius large
  have diff : Differentiable ℂ archivePoly := by unfold archivePoly jet; fun_prop
  have derr := panel_derivative_error archivePoly diff s (padding M L) (fun z hz => by
    apply bound
    have hdist : dist z s = 1/4 := hz
    rw [dist_eq_norm] at hdist
    calc ‖z-anchor‖ = ‖(z-s)+(s-anchor)‖ := by congr 1; abel
         _ ≤ _ := (norm_add_le _ _).trans (by linarith))
  have matchReg : zetaReg =ᶠ[𝓝 s] regularized := by
    filter_upwards [eventually_ne_nhds (away t ht)] with z hz
    simp [zetaReg, hz, regularized]
  have value := bound s (by linarith)
  rw [matchReg.self_of_nhds] at value
  rw [matchReg.deriv_eq] at derr
  exact ⟨contains_of_margin (polynomial t ht).1 value, contains_of_margin (polynomial t ht).2 derr⟩


/-- Arithmetic work left to evaluate the exact polynomial on one entire
panel. The radius can vary from panel to panel. -/
def JetFit (M : ℝ) (p : Panel) (g : Segment) : Prop :=
  ∃ L : ℝ, L < 32 ∧ (∀ t ∈ Set.Icc (0:ℝ) 1, ‖g.point t-anchor‖ + 1/4 ≤ L) ∧
    (∀ t ∈ Set.Icc (0:ℝ) 1, g.point t ≠ 1) ∧
    ∀ t ∈ Set.Icc (0:ℝ) 1, Margins p.value (archivePoly (g.point t)) (padding M L) ∧
      Margins p.derivative (deriv archivePoly (g.point t)) (padding M L / (1/4))

open AliciaPalindromeReceipt in
theorem received_from_prime_jet {raw supplement : String} {e : CheckedEvidence}
    (received : receiveContours raw supplement = some e)
    {M : ℝ} (hM : 0 ≤ M) (large : ∀ z ∈ sphere anchor 32, ‖zetaReg z‖ ≤ M)
    (parent : List.Forall₂ (JetFit M) e.piece.parent.panels (contourParts cornerLo (cornerHi 26) 128))
    (lower : List.Forall₂ (JetFit M) e.piece.lower.panels (contourParts cornerLo (cornerHi 23) 32)) :
    TopimaticsClosure.Blessed (MirrorTate.mirrorInv ZetaSpectrum.spectrum) parentCell ∧
    ∃! i : ZetaSpectrum.Idx, i ∈ parentCell ∧ (ZetaSpectrum.gam i).re < 23 := by
  have sound {p g} (fit : JetFit M p g) : Sampled p g := by
    obtain ⟨L,radius,cover,away,poly⟩ := fit
    exact sample_of_jet _ _ hM large radius cover away poly
  exact received_cut received (parent.imp (fun _ _ h => sound h)) (lower.imp (fun _ _ h => sound h))

end Topimatic.AliciaPrimeJet
