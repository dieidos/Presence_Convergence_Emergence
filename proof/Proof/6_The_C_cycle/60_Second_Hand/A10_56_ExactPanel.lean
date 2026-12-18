/- Second Hand (cycle C, reception) and the return; edge served: A10 (soundness of a checked reading), with T15 for the panels of Alicia's Hand; part of the convergence of the boxes for the public prover.
Principal attachment: A10; location: Proof.
Used by the 33 anchors: none. -/
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_33_BoxPanel

/-! # The exact twin of a panel

The ball polynomial of a panel holds an exact polynomial in `v = s - c`. To bound the boxes
uniformly over the contour, this polynomial is written out as an explicit function of the centre
`c`, of the bases of the heads and of the cut `N` (`panelExact`), and the ball polynomial of the
evaluator is shown to hold it (`panelApprox_contains`). It does not depend on the precision, on
the number of terms of `π`, nor on the number of terms of the even values of ζ.

No `sorry`, no `axiom`. -/

namespace Topimatic.PublicProver
open BoxCheck

/-- `k` derivatives of a term, on its polynomial: `p ↦ p' - ℓ p`. -/
noncomputable def derivExact (ℓ : ℝ) : ℕ → List ℂ → List ℂ
  | 0, p => p
  | k + 1, p => padd (pderiv (derivExact ℓ k p)) (pscale (-(ℓ : ℂ)) (derivExact ℓ k p))

/-- The exact approximant of the `N`-term at the centre `c`, differentiated `k` times. -/
noncomputable def nTermExact (m N k K : ℕ) (c : ℂ) : List ℂ :=
  pmul (derivExact (Real.log N) k (qNHorner m N c))
    (pscale ((N : ℂ) ^ (-c)) (eTerms (-(Real.log N : ℂ)) 0 K))

/-- The exact approximant of a panel, from the bases `bs` of its heads. -/
noncomputable def panelExact (bs : List ℕ) (m N k K : ℕ) (c : ℂ) : List ℂ :=
  padd (headApprox c (bs.map fun n : ℕ => ((n : ℂ) ^ (-c), Real.log n)) K k) (nTermExact m N k K c)

variable {P : ℕ}

theorem derivBN_poly_contains {c : ℂ} {t : TermB} {pv : List ℂ} {ℓ : ℝ}
    (hL : t.L.Contains P ℓ) (hp : LContains P t.poly pv) :
    ∀ k, LContains P (derivBN P k t).poly (derivExact ℓ k pv) ∧ (derivBN P k t).L = t.L ∧
      (derivBN P k t).Z = t.Z
  | 0 => ⟨hp, rfl, rfl⟩
  | k + 1 => by
    obtain ⟨h1, h2, h3⟩ := derivBN_poly_contains (c := c) hL hp k
    refine ⟨?_, h2, h3⟩
    show LContains P (bpadd (bpderiv (derivBN P k t).poly)
      (bpscale P (cneg (ofRealB (derivBN P k t).L)) (derivBN P k t).poly)) _
    rw [h2]
    exact bpadd_sound (bpderiv_sound h1) (bpscale_sound (cneg_sound (ofRealB_sound hL)) h1)

/-- **The ball polynomial of a panel holds its exact twin.** -/
theorem panelApprox_contains {np K M m k N : ℕ} (hk : k ≤ 2) (hM : 1 ≤ M) (hN : 1 ≤ N)
    {C : CBall} {c : ℂ} (hC : C.Contains P c) {hs : List HeadB} {last : BaseData}
    (hh : ∀ h ∈ hs, h.Sound P c K) (hlast : last.1 = N) (hl : last.Sound P c) :
    LContains P (panelApprox P np K M m k C hs last) (panelExact (hs.map HeadB.n) m N k K c) := by
  have hH := headApproxB_sound hC hh k hk
  have e : headData c hs = (hs.map HeadB.n).map fun n : ℕ => ((n : ℂ) ^ (-c), Real.log n) := by
    simp [headData]
  rw [e] at hH
  have hL : last.2.2.Contains P (Real.log N) := by rw [← hlast]; exact hl.2.2
  have hZ : last.2.1.Contains P ((N : ℂ) ^ (-c)) := by rw [← hlast]; exact hl.2.1
  have hq : LContains P (baseTB (bqNHorner P np M m last.1 C) last).poly (qNHorner m N c) := by
    rw [hlast]
    exact bqNHorner_sound hM hN hC
  obtain ⟨hpoly, eL, eZ⟩ := derivBN_poly_contains (c := c) (t := baseTB (bqNHorner P np M m last.1 C) last)
    (by simpa [baseTB] using hL) hq k
  refine bpadd_sound hH ?_
  show LContains P (bpmul P (nTermB P np M m k C last).poly
    (bpscale P (nTermB P np M m k C last).Z
      (beTerms P (cneg (ofRealB (nTermB P np M m k C last).L)) 0 K (oneC P)))) _
  unfold nTermB
  rw [eL, eZ]
  have hW : (cneg (ofRealB (baseTB (bqNHorner P np M m last.1 C) last).L)).Contains P
      (-(Real.log N : ℂ)) := cneg_sound (ofRealB_sound (by simpa [baseTB] using hL))
  exact bpmul_sound hpoly (bpscale_sound (by simpa [baseTB] using hZ)
    (beTerms_sound hW K 0 (oneC P) (by simpa using oneC_sound P)))


end Topimatic.PublicProver
