/- Second Hand (cycle C, reception) for `sound`; the return for the theorem of receipts.
Principal attachment: A10; location: Proof.
The theorem of receipts with the receipt of order joined to acceptance. The acceptance of
`A10_10_AliciaReceiptInstance` concludes only for an occurrence alone in its slice, so its coverage
would also force every zero to be simple. Here a receipt is also accepted when the order of
the zero, certified at the named point, equals the count of its slice (or of the whole cell
below a cut): a multiple zero on the line can then be covered. Soundness is proved; coverage
remains the hypothesis.
What remains inside acceptance, as before: the soundness of the boxes on their panels, and
now the certified order, which the counts alone do not give.
Imported by the root 000, which brings `receipts_iff_closure_full` into its import cone. -/
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_10_AliciaReceiptInstance
import Proof.«6_The_C_cycle».«60_Second_Hand».T08_14_AliciaOrderReceipt

namespace Topimatic.AliciaVerificationRectangle
open AliciaContourPiece AliciaContourPanels MirrorTate TopimaticsClosure

local notation "σ" => mirrorInv ZetaSpectrum.spectrum

/-- A cell below a cut holds every copy of each of its zeros. -/
theorem below_covers (w a t : ℝ) {i : ZetaSpectrum.Idx} (hi : i ∈ below w a t)
    (j : ZetaSpectrum.Idx) (h : j.1.val = i.1.val) : j ∈ below w a t := by
  have g := gamma_of_same_point h
  refine (mem_below w a t j).mpr ?_
  rw [g]
  exact (mem_below w a t i).mp hi

/-- The receipt of order on the cell below one cut: if the order of the zero equals the
count of the cut, every copy is fixed. -/
theorem fixed_of_cell_order {w a : ℚ} (hw : 0 < w) (ha : 0 < a) (c : CheckedCut w a)
    (sound : c.Sound) (i : ZetaSpectrum.Idx) (hi : i ∈ below w a c.top)
    (certified : (analyticOrderAt riemannZeta i.1.val).toNat = c.count) : σ i = i := by
  have card := count_sound hw ha c sound
  exact fixed_of_fibre_fills _ (below_stable _ _ _) i hi (below_covers _ _ _ hi)
    (by omega)

/-- Acceptance by the receipt of order: the bytes are a piece that the generic reader
accepts, and the occurrence lies in a cell or a slice, with sound boxes, whose count equals
the order of its zero. -/
def AcceptedByOrder (i : ZetaSpectrum.Idx) (bytes : ByteArray) : Prop :=
  ∃ (raw : String) (e : Evidence), String.fromUTF8? bytes = some raw ∧ receive raw = some e ∧
    ∃ c' ∈ e.cuts, c'.Sound ∧
      ((i ∈ below e.halfWidth e.lo c'.top ∧
          (analyticOrderAt riemannZeta i.1.val).toNat = c'.count) ∨
        ∃ c ∈ e.cuts, c.Sound ∧ c.top ≤ c'.top ∧
          i ∈ sliceCell e.halfWidth e.lo c.top c'.top ∧
          (analyticOrderAt riemannZeta i.1.val).toNat + c.count = c'.count)

/-- The acceptance of the instance with order: by a thin slice, or by a certified order, for
an occurrence that stands for `i` (the same reading or the opposite one). -/
noncomputable def acceptWithOrder (i : ZetaSpectrum.Idx) (bytes : ByteArray) : Bool :=
  open Classical in decide (∃ j, Reflects j i ∧ (Accepted j bytes ∨ AcceptedByOrder j bytes))

/-- An acceptance by certified order fixes the occurrence it names, for every verification rectangle. -/
theorem acceptedByOrder_sound (i : ZetaSpectrum.Idx) (bytes : ByteArray)
    (h : AcceptedByOrder i bytes) : σ i = i := by
  obtain ⟨_, e, _, _, c', _, sound', byOrder⟩ := h
  rcases byOrder with ⟨mem, certified⟩ | ⟨c, _, sound, order, mem, certified⟩
  · exact fixed_of_cell_order e.width_pos e.lo_pos c' sound' i mem certified
  · exact fixed_of_slice_order e.width_pos e.lo_pos c c' order sound sound' i mem certified

/-- **Soundness of reception with the receipt of order, for every verification rectangle.** -/
theorem acceptWithOrder_sound (i : ZetaSpectrum.Idx) (bytes : ByteArray)
    (h : acceptWithOrder i bytes = true) : σ i = i := by
  classical
  obtain ⟨j, hj, acc⟩ : ∃ j, Reflects j i ∧ (Accepted j bytes ∨ AcceptedByOrder j bytes) := by
    simpa [acceptWithOrder] using h
  rcases acc with thin | byOrder
  · exact fixed_of_reflects hj (accepted_sound j bytes thin)
  · exact fixed_of_reflects hj (acceptedByOrder_sound j bytes byOrder)

/-- **The theorem of receipts, with reception by thin slice or by certified order.**
Coverage alone implies the Riemann hypothesis; this coverage no longer requires the zeros to
be simple. -/
theorem rh_of_order_verifier
    (produce : ZetaSpectrum.Idx → ℕ → Option ByteArray)
    (coverage : ∀ i, ∃ n bytes, produce i n = some bytes ∧ acceptWithOrder i bytes = true) :
    RiemannHypothesis :=
  RiemannHypothesisPractice.rh_of_engine_receipts produce acceptWithOrder acceptWithOrder_sound
    coverage

end Topimatic.AliciaVerificationRectangle
