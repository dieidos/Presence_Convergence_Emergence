/- Second Hand (cycle C, reception) and the return; edge served: A10, with T8 for the orders.
Principal attachment: A10; location: Proof.
The converse of the theorem of receipts, without hypothesis. The verifier reads the JSON
pieces of the practice (`receive`, `receiveScaled`) and the binary pieces of
`A10_20_BinaryPiece` (`receiveBin`). The binary format has a proved round trip
(`receiveBin_encode`), so the "bytes" part of `Certifiable` (`Serializable`) is no longer
needed; its analytic part is proved (`certifiable_analytic`). Hence coverage by this verifier
is equivalent to the Riemann hypothesis and to the closure ❤ = ♡ (`receipts_iff_RH_full`,
`receipts_iff_closure_full`).
What stays inside acceptance, as in every verifier of the path: the soundness of the boxes on
their panels and of the declared enclosure of `1/(2π)` (`CheckedCutAt.Sound`), a proposition
about ζ decided classically, which the public verifier checks outside Lean.
Coverage itself is not proved: it is equivalent to the Riemann hypothesis.
Imported by the root 000, which brings `receipts_iff_closure_full` into its import cone. -/
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_24_AliciaScaledConverse
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_20_BinaryPiece

noncomputable section
open Complex
namespace Topimatic.AliciaVerificationRectangle
open AliciaContourPiece AliciaContourPanels MirrorTate TopimaticsClosure ScaledPieces

local notation "σ" => mirrorInv ZetaSpectrum.spectrum

/-- Acceptance by a binary piece. -/
def AcceptedBin (i : ZetaSpectrum.Idx) (bytes : ByteArray) : Prop :=
  ∃ e : EvidenceBin, receiveBin bytes.data.toList = some e ∧ e.cut.Sound ∧
    i ∈ below e.w e.a e.cut.top ∧ (analyticOrderAt riemannZeta i.1.val).toNat = e.cut.count

theorem acceptedBin_sound (i : ZetaSpectrum.Idx) (bytes : ByteArray) (h : AcceptedBin i bytes) :
    σ i = i := by
  obtain ⟨e, _, sound, mem, order⟩ := h
  have card := count_soundAt e.width_pos e.lo_pos e.cut sound
  exact fixed_of_fibre_fills _ (below_stable _ _ _) i mem (below_covers _ _ _ mem) (by omega)

/-- The acceptance of the full verifier: JSON pieces at fixed scale, by order, at declared
scale, or binary pieces. -/
noncomputable def acceptFull (i : ZetaSpectrum.Idx) (bytes : ByteArray) : Bool :=
  open Classical in
  decide (∃ j, Reflects j i ∧ (Accepted j bytes ∨ AcceptedByOrder j bytes ∨
    AcceptedScaled j bytes ∨ AcceptedBin j bytes))

/-- **Soundness of the full verifier.** -/
theorem acceptFull_sound (i : ZetaSpectrum.Idx) (bytes : ByteArray)
    (h : acceptFull i bytes = true) : σ i = i := by
  classical
  obtain ⟨j, hj, acc⟩ : ∃ j, Reflects j i ∧ (Accepted j bytes ∨ AcceptedByOrder j bytes ∨
      AcceptedScaled j bytes ∨ AcceptedBin j bytes) := by
    simpa [acceptFull] using h
  rcases acc with thin | byOrder | scaled | bin
  · exact fixed_of_reflects hj (accepted_sound j bytes thin)
  · exact fixed_of_reflects hj (acceptedByOrder_sound j bytes byOrder)
  · exact fixed_of_reflects hj (acceptedScaled_sound j bytes scaled)
  · exact fixed_of_reflects hj (acceptedBin_sound j bytes bin)

theorem rh_of_full_verifier
    (produce : ZetaSpectrum.Idx → ℕ → Option ByteArray)
    (coverage : ∀ i, ∃ n bytes, produce i n = some bytes ∧ acceptFull i bytes = true) :
    RiemannHypothesis :=
  RiemannHypothesisPractice.rh_of_engine_receipts produce acceptFull acceptFull_sound coverage

/-- Under the Riemann hypothesis, every occurrence has a binary receipt that is accepted. -/
theorem coverage_of_RH_full (rh : RiemannHypothesis) (i : ZetaSpectrum.Idx) :
    ∃ bytes, acceptFull i bytes = true := by
  classical
  obtain ⟨j, hj, nonneg⟩ := reflects_nonneg i
  have pos : 0 < (ZetaSpectrum.spectrum.γ j).re :=
    lt_of_le_of_ne nonneg (Ne.symm (Topimatic.re_ne_zero ZetaSpectrum.spectrum j))
  have fixed : σ j = j :=
    (mirrorInv_fixed_iff _ j).mpr (Topimatic.pure_of_RH ZetaSpectrum.spectrum rh j)
  obtain ⟨w, a, t, w0, a0, hat, clear, mem, card⟩ := exists_isolating_verificationRectangle j fixed pos
  obtain ⟨k, π₀, c, ht, sound, hcount⟩ := certifiable_analytic w0 a0 hat clear
  obtain ⟨c', hc', htop, hblocks, hcnt, hpan⟩ := receiveBin_encode w0 a0 c
  refine ⟨ByteArray.mk (encodeCut c).toArray, ?_⟩
  simp only [acceptFull, decide_eq_true_eq]
  refine ⟨j, hj, Or.inr (Or.inr (Or.inr ⟨⟨w, a, k, π₀, w0, a0, c'⟩, ?_, ?_, ?_, ?_⟩))⟩
  · simpa using hc'
  · exact sound_of_fields c c' htop hblocks hpan sound
  · show j ∈ below (w : ℝ) (a : ℝ) (c'.top : ℝ)
    rw [htop, ht]; exact mem
  · show (analyticOrderAt riemannZeta j.1.val).toNat = c'.count
    omega

/-- **The theorem of receipts and its converse, without hypothesis.** A prover whose
receipts cover every occurrence, for the full verifier, exists if and only if the Riemann
hypothesis holds. -/
theorem receipts_iff_RH_full :
    (∃ produce : ZetaSpectrum.Idx → ℕ → Option ByteArray,
      ∀ i, ∃ n bytes, produce i n = some bytes ∧ acceptFull i bytes = true) ↔
      RiemannHypothesis := by
  constructor
  · rintro ⟨produce, coverage⟩
    exact rh_of_full_verifier produce coverage
  · intro rh
    choose bytes hb using coverage_of_RH_full rh
    exact ⟨fun i _ => some (bytes i), fun i => ⟨0, bytes i, rfl, hb i⟩⟩

open Classical in
/-- **The receipts and the closure, without hypothesis.** -/
theorem receipts_iff_closure_full :
    (∃ produce : ZetaSpectrum.Idx → ℕ → Option ByteArray,
      ∀ i, ∃ n bytes, produce i n = some bytes ∧ acceptFull i bytes = true) ↔
      HeartEqualsHeart σ :=
  receipts_iff_RH_full.trans (heart_eq_heart_iff_RH ZetaSpectrum.spectrum).symm

end Topimatic.AliciaVerificationRectangle
