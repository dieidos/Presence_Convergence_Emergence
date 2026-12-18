/- T15. Receive the named act and the prime-side panel supplement together.
Principal attachment: T15; location: Proof. -/
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_28_AliciaContourCount
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_30_AliciaPanelSound

namespace Topimatic.AliciaPalindromeReceipt
open AliciaContourPiece AliciaContourPanels

structure CheckedEvidence where
  piece : CheckedPiece
  parent : Recomputed piece.parentPairs 2
  lower : Recomputed piece.lowerPairs 1

def receiveContours (receipt supplement : String) : Option CheckedEvidence := do
  guard (readCounts receipt == some (2, 1))
  let piece ← readPiece expected supplement
  let (parent, lower) ← checkQuotients piece
  return ⟨piece, parent, lower⟩

/-- Only the pointwise boxes of f and f′ remain as analytic input. The
arithmetic in the verifier supplies the quotient and isolates each integer. -/
theorem checked_samples (e : CheckedEvidence)
    (parent : List.Forall₂ Sampled e.piece.parent.panels (contourParts cornerLo (cornerHi 26) 128))
    (lower : List.Forall₂ Sampled e.piece.lower.panels (contourParts cornerLo (cornerHi 23) 32)) :
    parentCell.card = 2 ∧ (cutCell 23).card = 1 := by
  have hp := checked_winding (by decide : 0 < 128) e.piece.parent e.parent parent
    (by simpa [cornerLo, cornerHi] using flows_match 26 128)
  have hl := checked_winding (by decide : 0 < 32) e.piece.lower e.lower lower
    (by simpa [cornerLo, cornerHi] using flows_match 23 32)
  have wp : e.parent.span.contains (winding 26).re := hp.2
  have wl : e.lower.span.contains (winding 23).re := hl.2
  rw [winding_eq_card (by norm_num) (by norm_num) hp.1, cutCell_parent] at wp
  rw [winding_eq_card (by norm_num) (by norm_num) hl.1] at wl
  exact ⟨Span.count_eq e.parent.isolated (by simpa using wp),
         Span.count_eq e.lower.isolated (by simpa using wl)⟩

theorem received_cut {raw supplement : String} {e : CheckedEvidence}
    (received : receiveContours raw supplement = some e)
    (parent : List.Forall₂ Sampled e.piece.parent.panels (contourParts cornerLo (cornerHi 26) 128))
    (lower : List.Forall₂ Sampled e.piece.lower.panels (contourParts cornerLo (cornerHi 23) 32)) :
    TopimaticsClosure.Blessed (MirrorTate.mirrorInv ZetaSpectrum.spectrum) parentCell ∧
    ∃! i : ZetaSpectrum.Idx, i ∈ parentCell ∧ (ZetaSpectrum.gam i).re < 23 := by
  have accepted : readCounts raw = some (2, 1) := by
    by_contra missing
    simp [receiveContours, missing, guard] at received
  have counts := checked_samples e parent lower
  exact checked_parent_cut accepted counts.1 counts.2

end Topimatic.AliciaPalindromeReceipt
