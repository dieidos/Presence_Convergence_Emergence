/- Second Hand (cycle C, reception); the theorem of receipts with the soundness of the boxes as a
visible hypothesis.
Principal attachment: A10; location: Proof.
Used by the 33 anchors: none. -/
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_25_AliciaBinaryConverse

/-! # The theorem of receipts with the soundness of the boxes as a visible hypothesis

In `Accepted`, `AcceptedByOrder`, `AcceptedScaled` and `AcceptedBin`, the soundness of the boxes
(`CheckedCut.Sound`, `CheckedCutAt.Sound`) is a conjunct of acceptance. Here it is separated:
* the raw acceptances `AcceptedRaw`, `AcceptedByOrderRaw`, `AcceptedScaledRaw`, `AcceptedBinRaw`
  are the same propositions without the soundness conjuncts;
* `PieceSound`, `ScaledSound`, `BinSound` say that the boxes of every piece read from the bytes are
  sound;
* `rh_of_generic_verifier_of_sound`, `rh_of_order_verifier_of_sound`,
  `rh_of_full_verifier_of_sound` and `receipts_iff_RH_bin_of_sound` state the theorem of receipts
  and its converse with this soundness as a hypothesis in the signature, on the model of
  `verified_up_to_of_cuts`;
* `receipts_iff_RH_full_bytes`: the form with a prover and a step is equivalent to the existence
  of one accepted receipt per occurrence.
The theorems of `A10_10_AliciaReceiptInstance`, `A10_11_AliciaOrderInstance` and `A10_25_AliciaBinaryConverse` are unchanged. No `sorry`, no `axiom`. -/

open Complex

namespace Topimatic.AliciaVerificationRectangle
open AliciaContourPiece AliciaContourPanels MirrorTate TopimaticsClosure ScaledPieces

local notation "σ" => mirrorInv ZetaSpectrum.spectrum

/-- The boxes of every JSON piece at fixed scale read from the bytes are sound. -/
def PieceSound (bytes : ByteArray) : Prop :=
  ∀ (raw : String) (e : Evidence), String.fromUTF8? bytes = some raw → receive raw = some e →
    ∀ c ∈ e.cuts, c.Sound

/-- The boxes of every JSON piece at declared scale read from the bytes are sound. -/
def ScaledSound (bytes : ByteArray) : Prop :=
  ∀ (raw : String) (e : EvidenceAt), String.fromUTF8? bytes = some raw →
    receiveScaled raw = some e → ∀ c ∈ e.cuts, c.Sound

/-- The boxes of the binary piece read from the bytes are sound. -/
def BinSound (bytes : ByteArray) : Prop :=
  ∀ e : EvidenceBin, receiveBin bytes.data.toList = some e → e.cut.Sound

/-- `Accepted` without its soundness conjuncts. -/
def AcceptedRaw (i : ZetaSpectrum.Idx) (bytes : ByteArray) : Prop :=
  ∃ (raw : String) (e : Evidence), String.fromUTF8? bytes = some raw ∧ receive raw = some e ∧
    ∃ c' ∈ e.cuts, i ∈ below e.halfWidth e.lo c'.top ∧
      (c'.count ≤ 1 ∨
        ∃ c ∈ e.cuts, c.top ≤ c'.top ∧ c'.count ≤ c.count + 1 ∧
          ¬ (ZetaSpectrum.spectrum.γ i).re < c.top)

/-- `AcceptedByOrder` without its soundness conjuncts. -/
def AcceptedByOrderRaw (i : ZetaSpectrum.Idx) (bytes : ByteArray) : Prop :=
  ∃ (raw : String) (e : Evidence), String.fromUTF8? bytes = some raw ∧ receive raw = some e ∧
    ∃ c' ∈ e.cuts,
      ((i ∈ below e.halfWidth e.lo c'.top ∧
          (analyticOrderAt riemannZeta i.1.val).toNat = c'.count) ∨
        ∃ c ∈ e.cuts, c.top ≤ c'.top ∧
          i ∈ sliceCell e.halfWidth e.lo c.top c'.top ∧
          (analyticOrderAt riemannZeta i.1.val).toNat + c.count = c'.count)

/-- `AcceptedScaled` without its soundness conjunct. -/
def AcceptedScaledRaw (i : ZetaSpectrum.Idx) (bytes : ByteArray) : Prop :=
  ∃ (raw : String) (e : EvidenceAt), String.fromUTF8? bytes = some raw ∧
    receiveScaled raw = some e ∧ ∃ c ∈ e.cuts,
      i ∈ below e.halfWidth e.lo c.top ∧
      (analyticOrderAt riemannZeta i.1.val).toNat = c.count

/-- `AcceptedBin` without its soundness conjunct. -/
def AcceptedBinRaw (i : ZetaSpectrum.Idx) (bytes : ByteArray) : Prop :=
  ∃ e : EvidenceBin, receiveBin bytes.data.toList = some e ∧
    i ∈ below e.w e.a e.cut.top ∧ (analyticOrderAt riemannZeta i.1.val).toNat = e.cut.count

theorem accepted_of_raw {i : ZetaSpectrum.Idx} {bytes : ByteArray} (h : AcceptedRaw i bytes)
    (s : PieceSound bytes) : Accepted i bytes := by
  obtain ⟨raw, e, h1, h2, c', hc', mem, thin⟩ := h
  have hs := s raw e h1 h2
  refine ⟨raw, e, h1, h2, c', hc', hs c' hc', mem, ?_⟩
  rcases thin with t | ⟨c, hc, o, t, hi⟩
  · exact Or.inl t
  · exact Or.inr ⟨c, hc, hs c hc, o, t, hi⟩

theorem acceptedByOrder_of_raw {i : ZetaSpectrum.Idx} {bytes : ByteArray}
    (h : AcceptedByOrderRaw i bytes) (s : PieceSound bytes) : AcceptedByOrder i bytes := by
  obtain ⟨raw, e, h1, h2, c', hc', body⟩ := h
  have hs := s raw e h1 h2
  refine ⟨raw, e, h1, h2, c', hc', hs c' hc', ?_⟩
  rcases body with b | ⟨c, hc, o, mem, cert⟩
  · exact Or.inl b
  · exact Or.inr ⟨c, hc, hs c hc, o, mem, cert⟩

theorem acceptedScaled_of_raw {i : ZetaSpectrum.Idx} {bytes : ByteArray}
    (h : AcceptedScaledRaw i bytes) (s : ScaledSound bytes) : AcceptedScaled i bytes := by
  obtain ⟨raw, e, h1, h2, c, hc, mem, ord⟩ := h
  exact ⟨raw, e, h1, h2, c, hc, s raw e h1 h2 c hc, mem, ord⟩

theorem acceptedBin_of_raw {i : ZetaSpectrum.Idx} {bytes : ByteArray}
    (h : AcceptedBinRaw i bytes) (s : BinSound bytes) : AcceptedBin i bytes := by
  obtain ⟨e, h1, mem, ord⟩ := h
  exact ⟨e, h1, s e h1, mem, ord⟩

/-- **The theorem of receipts for the generic verifier, soundness visible.** -/
theorem rh_of_generic_verifier_of_sound
    (produce : ZetaSpectrum.Idx → ℕ → Option ByteArray)
    (sound : ∀ i n bytes, produce i n = some bytes → PieceSound bytes)
    (coverage : ∀ i, ∃ n bytes, produce i n = some bytes ∧
      ∃ j, Reflects j i ∧ AcceptedRaw j bytes) :
    RiemannHypothesis := by
  classical
  refine rh_of_generic_verifier produce (fun i => ?_)
  obtain ⟨n, bytes, hp, j, hj, hr⟩ := coverage i
  refine ⟨n, bytes, hp, ?_⟩
  simp only [accept, decide_eq_true_eq]
  exact ⟨j, hj, accepted_of_raw hr (sound i n bytes hp)⟩

/-- **The theorem of receipts with the receipt of order, soundness visible.** -/
theorem rh_of_order_verifier_of_sound
    (produce : ZetaSpectrum.Idx → ℕ → Option ByteArray)
    (sound : ∀ i n bytes, produce i n = some bytes → PieceSound bytes)
    (coverage : ∀ i, ∃ n bytes, produce i n = some bytes ∧
      ∃ j, Reflects j i ∧ (AcceptedRaw j bytes ∨ AcceptedByOrderRaw j bytes)) :
    RiemannHypothesis := by
  classical
  refine rh_of_order_verifier produce (fun i => ?_)
  obtain ⟨n, bytes, hp, j, hj, hr⟩ := coverage i
  refine ⟨n, bytes, hp, ?_⟩
  simp only [acceptWithOrder, decide_eq_true_eq]
  have s := sound i n bytes hp
  rcases hr with r | r
  · exact ⟨j, hj, Or.inl (accepted_of_raw r s)⟩
  · exact ⟨j, hj, Or.inr (acceptedByOrder_of_raw r s)⟩

/-- **The theorem of receipts for the full verifier, soundness visible.** -/
theorem rh_of_full_verifier_of_sound
    (produce : ZetaSpectrum.Idx → ℕ → Option ByteArray)
    (sound : ∀ i n bytes, produce i n = some bytes →
      PieceSound bytes ∧ ScaledSound bytes ∧ BinSound bytes)
    (coverage : ∀ i, ∃ n bytes, produce i n = some bytes ∧
      ∃ j, Reflects j i ∧ (AcceptedRaw j bytes ∨ AcceptedByOrderRaw j bytes ∨
        AcceptedScaledRaw j bytes ∨ AcceptedBinRaw j bytes)) :
    RiemannHypothesis := by
  classical
  refine rh_of_full_verifier produce (fun i => ?_)
  obtain ⟨n, bytes, hp, j, hj, hr⟩ := coverage i
  refine ⟨n, bytes, hp, ?_⟩
  simp only [acceptFull, decide_eq_true_eq]
  obtain ⟨s1, s2, s3⟩ := sound i n bytes hp
  rcases hr with r | r | r | r
  · exact ⟨j, hj, Or.inl (accepted_of_raw r s1)⟩
  · exact ⟨j, hj, Or.inr (Or.inl (acceptedByOrder_of_raw r s1))⟩
  · exact ⟨j, hj, Or.inr (Or.inr (Or.inl (acceptedScaled_of_raw r s2)))⟩
  · exact ⟨j, hj, Or.inr (Or.inr (Or.inr (acceptedBin_of_raw r s3)))⟩

/-- Under the Riemann hypothesis, every occurrence has binary bytes whose boxes are sound and that
the raw binary acceptance accepts. -/
theorem coverage_of_RH_bin_sound (rh : RiemannHypothesis) (i : ZetaSpectrum.Idx) :
    ∃ bytes, BinSound bytes ∧ ∃ j, Reflects j i ∧ AcceptedBinRaw j bytes := by
  classical
  obtain ⟨j, hj, nonneg⟩ := reflects_nonneg i
  have pos : 0 < (ZetaSpectrum.spectrum.γ j).re :=
    lt_of_le_of_ne nonneg (Ne.symm (Topimatic.re_ne_zero ZetaSpectrum.spectrum j))
  have fixed : σ j = j :=
    (mirrorInv_fixed_iff _ j).mpr (Topimatic.pure_of_RH ZetaSpectrum.spectrum rh j)
  obtain ⟨w, a, t, w0, a0, hat, clear, mem, card⟩ := exists_isolating_verificationRectangle j fixed pos
  obtain ⟨k, π₀, c, ht, sound, hcount⟩ := certifiable_analytic w0 a0 hat clear
  obtain ⟨c', hc', htop, hblocks, hcnt, hpan⟩ := receiveBin_encode w0 a0 c
  have hrecv : receiveBin (ByteArray.mk (encodeCut c).toArray).data.toList
      = some ⟨w, a, k, π₀, w0, a0, c'⟩ := by simpa using hc'
  refine ⟨ByteArray.mk (encodeCut c).toArray, ?_, j, hj, ⟨w, a, k, π₀, w0, a0, c'⟩, hrecv, ?_, ?_⟩
  · intro e he
    rw [hrecv] at he
    cases he
    exact sound_of_fields c c' htop hblocks hpan sound
  · show j ∈ below (w : ℝ) (a : ℝ) (c'.top : ℝ)
    rw [htop, ht]; exact mem
  · show (analyticOrderAt riemannZeta j.1.val).toNat = c'.count
    omega

/-- **The theorem of receipts and its converse, soundness visible.** A prover of binary
receipts whose boxes are sound and that cover every occurrence exists if and only if the Riemann
hypothesis holds. -/
theorem receipts_iff_RH_bin_of_sound :
    (∃ produce : ZetaSpectrum.Idx → ℕ → Option ByteArray,
      (∀ i n bytes, produce i n = some bytes → BinSound bytes) ∧
      ∀ i, ∃ n bytes, produce i n = some bytes ∧ ∃ j, Reflects j i ∧ AcceptedBinRaw j bytes) ↔
      RiemannHypothesis := by
  classical
  constructor
  · rintro ⟨produce, sound, coverage⟩
    refine rh_of_full_verifier produce (fun i => ?_)
    obtain ⟨n, bytes, hp, j, hj, hr⟩ := coverage i
    refine ⟨n, bytes, hp, ?_⟩
    simp only [acceptFull, decide_eq_true_eq]
    exact ⟨j, hj, Or.inr (Or.inr (Or.inr (acceptedBin_of_raw hr (sound i n bytes hp))))⟩
  · intro rh
    choose bytes hs hb using coverage_of_RH_bin_sound rh
    refine ⟨fun i _ => some (bytes i), fun i n b hp => ?_, fun i => ⟨0, bytes i, rfl, hb i⟩⟩
    cases hp
    exact hs i

/-- **The converse, stated on the bytes.** One receipt accepted by the full verifier per
occurrence exists if and only if the Riemann hypothesis holds. -/
theorem receipts_iff_RH_full_bytes :
    (∀ i, ∃ bytes, acceptFull i bytes = true) ↔ RiemannHypothesis := by
  constructor
  · intro h
    choose bytes hb using h
    exact rh_of_full_verifier (fun i _ => some (bytes i)) (fun i => ⟨0, bytes i, rfl, hb i⟩)
  · exact coverage_of_RH_full


end Topimatic.AliciaVerificationRectangle
