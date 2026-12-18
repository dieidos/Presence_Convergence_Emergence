/- Second Hand (cycle C, reception); edge served: A10 (soundness of a checked reading).
Principal attachment: A10; location: Proof.
Used by the 33 anchors: none. -/
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_20_BinaryPiece
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_19_ScaledVerifier

/-! # The binary gate of the derivative pieces (brick E)

A derivative piece is the binary piece of a cut whose function on the contour is
`d/ds[(s−1)ζ(s)]`, prefixed by the two bytes `0x44 0x5A` (« DZ »). It is read by
`receiveBinDeriv`, which strips the prefix and reads the rest with `receiveBin`.
* `DerivSoundAt`: the boxes, at the scale `2^k` declared by the piece, hold the derivative of
  `(s−1)ζ(s)` and its own derivative on every panel, and `π₀` holds `1/(2π)`;
* `BinDerivSound bytes`: every cut read by `receiveBinDeriv` has sound boxes (the target of
  `VerifyBoxesDeriv bytes = true → BinDerivSound bytes`);
* `derivative_count_soundAt`: the count read is the number of zeros of the derivative in the
  closed rectangle, with multiplicity;
* `simple_of_derivative_bin`: a binary derivative piece with sound boxes and count `0` makes every
  zero of ζ below its top simple.
The label is hygiene, not soundness: the meaning of a piece is carried by this gate. No `sorry`,
no `axiom`. -/

noncomputable section

namespace Topimatic.ScaledPieces
open Complex AliciaContourPiece AliciaContourPanels AliciaVerificationRectangle
  AliciaVerificationRectangle.EntirePanels

/-- The reader of the binary derivative pieces: the label « DZ », then the binary piece. -/
def receiveBinDeriv : List UInt8 → Option EvidenceBin
  | 0x44 :: 0x5A :: rest => receiveBin rest
  | _ => none

/-- Sound boxes on every panel of a cut of a derivative piece, at scale `2^k`. -/
def CheckedCutAt.DerivSoundAt {k : ℕ} {π₀ : Span} {w a : ℚ} (c : CheckedCutAt k π₀ w a) : Prop :=
  π₀.contains (1 / (2 * Real.pi)) ∧
  List.Forall₂ (SampledAt k (deriv entireRegularized)) c.contour.panels
    (contourParts (cornerLo w a) (cornerHi w c.top) c.blocks)

/-- The boxes of the binary derivative piece read from the bytes are sound. -/
def BinDerivSound (bytes : ByteArray) : Prop :=
  ∀ e : EvidenceBin, receiveBinDeriv bytes.data.toList = some e → e.cut.DerivSoundAt

/-- **Count of the zeros of the derivative, at scale `2^k`.** -/
theorem derivative_count_soundAt {k : ℕ} {π₀ : Span} {w a : ℚ} (hw : 0 < w)
    (c : CheckedCutAt k π₀ w a) (sound : c.DerivSoundAt) :
    ∃ Zs : Finset ℂ,
      (∀ s, s ∈ Zs ↔ s ∈ Rect (cornerLo w a) (cornerHi w c.top) ∧ deriv entireRegularized s = 0) ∧
      ∑ ρ ∈ Zs, (analyticOrderAt (deriv entireRegularized) ρ).toNat = c.count := by
  have hF := differentiable_deriv_entireRegularized
  obtain ⟨clear, inside⟩ := winding_spanAt hF sound.1 c.positive sound.2 c.contour.separated
    (flows_match w a c.top c.blocks) c.recomputed.sum_eq
  have hp : deriv entireRegularized (cornerLo (w:ℝ) (a:ℝ)) ≠ 0 :=
    clear _ (.inl ⟨Set.left_mem_uIcc, .inl rfl⟩)
  let Zs := (zeros_finite hF hp (isCompact_rect (cornerLo (w:ℝ) (a:ℝ))
    (cornerHi (w:ℝ) (c.top:ℝ)))).toFinset
  have hZs : ∀ s, s ∈ Zs ↔ s ∈ Rect (cornerLo (w:ℝ) (a:ℝ)) (cornerHi (w:ℝ) (c.top:ℝ)) ∧
      deriv entireRegularized s = 0 := fun s => by simp [Zs]
  refine ⟨Zs, hZs, ?_⟩
  have hre : (cornerLo (w:ℝ) (a:ℝ)).re ≤ (cornerHi (w:ℝ) (c.top:ℝ)).re := by
    change (1:ℝ)/2 - w ≤ 1/2 + w
    have : (0:ℝ) < w := by exact_mod_cast hw
    linarith
  have him : (cornerLo (w:ℝ) (a:ℝ)).im ≤ (cornerHi (w:ℝ) (c.top:ℝ)).im := by
    change (a:ℝ) ≤ c.top
    exact_mod_cast c.above
  have sum := rectInt_logDeriv_eq_sum hF hre him clear Zs hZs
  rw [sum] at inside
  have two : (2 * Real.pi * I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  rw [mul_div_cancel_left₀ _ two] at inside
  exact Span.count_eq c.recomputed.isolated (by simpa using inside)

/-- **The receipt of simplicity read from a binary derivative piece.** -/
theorem simple_of_derivative_bin {bytes : ByteArray} (s : BinDerivSound bytes) {e : EvidenceBin}
    (he : receiveBinDeriv bytes.data.toList = some e) (none : e.cut.count = 0) :
    ∀ i ∈ below e.w e.a e.cut.top, (analyticOrderAt riemannZeta i.1.val).toNat = 1 := by
  have sound := s e he
  have hw := e.width_pos
  have ha : (0:ℝ) < e.a := by exact_mod_cast e.lo_pos
  have hat : (e.a:ℝ) ≤ e.cut.top := by exact_mod_cast e.cut.above
  obtain ⟨Zs, hZs, sum⟩ := derivative_count_soundAt hw e.cut sound
  apply simple_of_derivative_free ha hat
  intro z hz zero
  have ne1 : z ≠ 1 := by
    rintro rfl
    have h2 : (1:ℂ).im ∈ Set.Icc (e.a:ℝ) e.cut.top := Set.uIcc_of_le hat ▸ hz.2
    simp at h2
    have h3 : (e.a:ℝ) ≤ 0 := by exact_mod_cast h2.1
    linarith
  rw [← deriv_entireRegularized_eq ne1] at zero
  have nat := sum.trans none
  have term := (Finset.sum_eq_zero_iff.mp nat) z ((hZs z).mpr ⟨hz, zero⟩)
  have hF := differentiable_deriv_entireRegularized
  have pos : analyticOrderAt (deriv entireRegularized) z ≠ 0 := fun h0 =>
    ((hF.analyticAt z).analyticOrderAt_eq_zero.mp h0) zero
  have hp : deriv entireRegularized (cornerLo (e.w:ℝ) (e.a:ℝ)) ≠ 0 := by
    obtain ⟨clear, _⟩ := winding_spanAt hF sound.1 e.cut.positive sound.2 e.cut.contour.separated
      (flows_match e.w e.a e.cut.top e.cut.blocks) e.cut.recomputed.sum_eq
    exact clear _ (.inl ⟨Set.left_mem_uIcc, .inl rfl⟩)
  rcases ENat.toNat_eq_zero.mp term with h | h
  · exact pos h
  · exact order_ne_top_of_ne hF hp z h


end Topimatic.ScaledPieces
