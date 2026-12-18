/- Second Hand (cycle C, reception); vertex served: T8 (classes, with multiplicity),
with T13 for the counts.
Principal attachment: T8; location: Proof.
The receipt of order for a multiple copy, for every verification rectangle. The occurrences of ζ are counted
with multiplicity, so a count bounds an order:
* the order of a zero is at most the count of any stable cell that holds it;
* a slice of count one holds a simple zero;
* if the order of a zero equals the count of its slice, the slice is the fibre of that single
  point, and every copy of it is fixed under the mirror.
The last statement is what concludes a slice of even count: the counts of ζ do not give the
order, which must be certified at the named point (for instance by the statements of
`OccurrenceOrder` in Part 008); given that order, the count concludes.
What is NOT formalized here: the count of the zeros of the derivative on the same contours
(an argument principle for `d/ds[(s-1)ζ(s)]`), which would give "all zeros simple" directly.
It is not an equivalence to the Riemann hypothesis.
Imported by Part 008; not a step of the path. -/
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_08_AliciaVerificationRectangleVerifier

namespace Topimatic.AliciaVerificationRectangle
open MirrorTate TopimaticsClosure AliciaContourPiece AliciaContourPanels

local notation "σ" => mirrorInv ZetaSpectrum.spectrum

/-- Two occurrences of the same zero have the same reading. -/
theorem gamma_of_same_point {i j : ZetaSpectrum.Idx} (h : j.1.val = i.1.val) :
    ZetaSpectrum.spectrum.γ j = ZetaSpectrum.spectrum.γ i := by
  change ZetaSpectrum.gam j = ZetaSpectrum.gam i
  unfold ZetaSpectrum.gam
  rw [h]

/-- The copies of one zero inside a cell that holds them all: their number is the order. -/
theorem fibre_card (T : Finset ZetaSpectrum.Idx) (i : ZetaSpectrum.Idx)
    (covers : ∀ j : ZetaSpectrum.Idx, j.1.val = i.1.val → j ∈ T) :
    (T.filter (fun j => j.1.val = i.1.val)).card
      = (analyticOrderAt riemannZeta i.1.val).toNat := by
  classical
  let e : ↥(T.filter (fun j => j.1.val = i.1.val)) ≃
      {j : ZetaSpectrum.Idx // 1/2 + Complex.I * ZetaSpectrum.gam j = i.1.val} :=
    Equiv.subtypeEquivRight fun j => by
      rw [Finset.mem_filter, ZetaSpectrum.rho_gam]
      exact ⟨And.right, fun h => ⟨covers j h, h⟩⟩
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using
    (Nat.card_congr e).trans (ZetaSpectrum.card_fibre i.1.property)

/-- **A count bounds an order.** -/
theorem order_le_card (T : Finset ZetaSpectrum.Idx) (i : ZetaSpectrum.Idx)
    (covers : ∀ j : ZetaSpectrum.Idx, j.1.val = i.1.val → j ∈ T) :
    (analyticOrderAt riemannZeta i.1.val).toNat ≤ T.card := by
  classical
  rw [← fibre_card T i covers]
  exact Finset.card_filter_le _ _

/-- **A cell filled by the copies of one zero fixes each of them.** If a stable cell holds
all the copies of a zero and its count is the order of that zero, the zero is on the line. -/
theorem fixed_of_fibre_fills (T : Finset ZetaSpectrum.Idx) (stable : Stable σ T)
    (i : ZetaSpectrum.Idx) (hi : i ∈ T)
    (covers : ∀ j : ZetaSpectrum.Idx, j.1.val = i.1.val → j ∈ T)
    (full : (analyticOrderAt riemannZeta i.1.val).toNat = T.card) : σ i = i := by
  classical
  have whole : T.filter (fun j => j.1.val = i.1.val) = T :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
      (by rw [fibre_card T i covers, full])
  have mirrored : σ i ∈ T.filter (fun j => j.1.val = i.1.val) := by
    rw [whole]
    exact stable i hi
  have same := gamma_of_same_point (Finset.mem_filter.mp mirrored).2
  rw [mirrorInv_spec] at same
  exact (mirrorInv_fixed_iff ZetaSpectrum.spectrum i).mpr (Complex.conj_eq_iff_im.mp same)

/-- The slice of a verification rectangle between the heights `t` and `t'`. -/
noncomputable def sliceCell (w a t t' : ℝ) : Finset ZetaSpectrum.Idx :=
  open Classical in
  (below w a t').filter (fun i => ¬ (ZetaSpectrum.spectrum.γ i).re < t)

theorem sliceCell_stable (w a t t' : ℝ) : Stable σ (sliceCell w a t t') := by
  classical
  intro i hi
  obtain ⟨mem, high⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨below_stable w a t' i mem, by rwa [AliciaGenericCell.height_kept]⟩

theorem sliceCell_covers (w a t t' : ℝ) {i : ZetaSpectrum.Idx} (hi : i ∈ sliceCell w a t t')
    (j : ZetaSpectrum.Idx) (h : j.1.val = i.1.val) : j ∈ sliceCell w a t t' := by
  classical
  obtain ⟨mem, high⟩ := Finset.mem_filter.mp hi
  have g := gamma_of_same_point h
  refine Finset.mem_filter.mpr ⟨(mem_below w a t' j).mpr ?_, by rwa [g]⟩
  rw [g]
  exact (mem_below w a t' i).mp mem

/-- The count of a slice, from two accepted cuts with sound boxes. -/
theorem sliceCell_card {w a : ℚ} (hw : 0 < w) (ha : 0 < a) (c c' : CheckedCut w a)
    (order : c.top ≤ c'.top) (sound : c.Sound) (sound' : c'.Sound) :
    (sliceCell w a c.top c'.top).card + c.count = c'.count := by
  classical
  have lowCard := count_sound hw ha c sound
  have highCard := count_sound hw ha c' sound'
  have split := Finset.card_filter_add_card_filter_not (s := below (w:ℝ) (a:ℝ) (c'.top:ℝ))
    (fun i => (ZetaSpectrum.spectrum.γ i).re < (c.top:ℝ))
  rw [filter_below (show (c.top:ℝ) ≤ c'.top by exact_mod_cast order)] at split
  have e : (sliceCell (w:ℝ) (a:ℝ) (c.top:ℝ) (c'.top:ℝ)).card
      = ((below (w:ℝ) (a:ℝ) (c'.top:ℝ)).filter
          (fun i => ¬ (ZetaSpectrum.spectrum.γ i).re < (c.top:ℝ))).card := by
    unfold sliceCell
    congr 1
  omega

/-- **The order of a zero is at most the count of its slice**, for every verification rectangle. -/
theorem order_le_slice_count {w a : ℚ} (hw : 0 < w) (ha : 0 < a) (c c' : CheckedCut w a)
    (order : c.top ≤ c'.top) (sound : c.Sound) (sound' : c'.Sound)
    (i : ZetaSpectrum.Idx) (hi : i ∈ sliceCell w a c.top c'.top) :
    (analyticOrderAt riemannZeta i.1.val).toNat + c.count ≤ c'.count := by
  have card := sliceCell_card hw ha c c' order sound sound'
  have le := order_le_card _ i (sliceCell_covers _ _ _ _ hi)
  omega

/-- **A slice of count one holds a simple zero**, for every verification rectangle. -/
theorem simple_of_thin_slice {w a : ℚ} (hw : 0 < w) (ha : 0 < a) (c c' : CheckedCut w a)
    (order : c.top ≤ c'.top) (sound : c.Sound) (sound' : c'.Sound)
    (thin : c'.count = c.count + 1)
    (i : ZetaSpectrum.Idx) (hi : i ∈ sliceCell w a c.top c'.top) :
    (analyticOrderAt riemannZeta i.1.val).toNat = 1 := by
  have le := order_le_slice_count hw ha c c' order sound sound' i hi
  have pos := i.1.property.order_pos
  omega

/-- **The receipt of order.** For every verification rectangle: if the order of a zero, certified at the
named point, equals the count of its slice, every copy of that zero is fixed under the
mirror. This concludes a slice of even count once the order is known. -/
theorem fixed_of_slice_order {w a : ℚ} (hw : 0 < w) (ha : 0 < a) (c c' : CheckedCut w a)
    (order : c.top ≤ c'.top) (sound : c.Sound) (sound' : c'.Sound)
    (i : ZetaSpectrum.Idx) (hi : i ∈ sliceCell w a c.top c'.top)
    (certified : (analyticOrderAt riemannZeta i.1.val).toNat + c.count = c'.count) :
    σ i = i := by
  have card := sliceCell_card hw ha c c' order sound sound'
  exact fixed_of_fibre_fills _ (sliceCell_stable _ _ _ _) i hi (sliceCell_covers _ _ _ _ hi)
    (by omega)

end Topimatic.AliciaVerificationRectangle
