/- Second Hand (cycle C, reception) and the return; edge served: A10, with T8 for the orders.
Principal attachment: A10; location: Proof.
The converse of the theorem of receipts, with the scale and the precision of `π` read from
the piece.
`Certifiable` of `A10_12_AliciaReceiptConverse` is split in two:
* **the analytic part, proved** (`certifiable_analytic`): for every verification rectangle whose contour
  does not vanish, there is a cut at some scale, with some enclosure of `1/(2π)`, whose boxes
  are sound and whose count is the number of occurrences in the cell. Compactness and uniform
  continuity, no analysis of ζ (`exists_sound_panels`);
* **the "bytes" part, a named hypothesis** (`Serializable`): such a cut is written as bytes
  that the reader `receiveScaled` reads back, with the same verification rectangle, height, count and panels.
  It is a property of the format (writing and reading JSON), not of ζ, and is not proved.
Under `Serializable`, coverage by the verifier that also reads scaled pieces is equivalent to
the Riemann hypothesis and to the closure ❤ = ♡ (`receipts_iff_RH_scaled`,
`receipts_iff_closure_scaled`), superseded by `receipts_iff_closure_full`, which the path reads at AF.
Imported by the root 000, which brings `receipts_iff_closure_full` into its import cone. -/
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_12_AliciaReceiptConverse
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_23_SoundPanelsExist
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_21_ScaledReader

noncomputable section
open Complex
namespace Topimatic.AliciaVerificationRectangle
open AliciaContourPiece AliciaContourPanels MirrorTate TopimaticsClosure ScaledPieces

local notation "σ" => mirrorInv ZetaSpectrum.spectrum

/-- **The analytic part of `Certifiable`, proved.** -/
theorem certifiable_analytic {w a t : ℚ} (hw : 0 < w) (ha : 0 < a) (hat : a ≤ t)
    (clear : ∀ s, EF.OnBoundary (cornerLo w a) (cornerHi w t) s → regularized s ≠ 0) :
    ∃ (k : ℕ) (π₀ : Span) (c : CheckedCutAt k π₀ w a), c.top = t ∧ c.Sound ∧
      c.count = (below w a t).card := by
  have ha' : (0:ℝ) < a := by exact_mod_cast ha
  have hat' : (a:ℝ) ≤ t := by exact_mod_cast hat
  have ne1 : ∀ s, EF.OnBoundary (cornerLo w a) (cornerHi w t) s → s ≠ 1 := by
    intro s hb
    have hs := boundary_in_rect hb
    have h2 : s.im ∈ Set.Icc (a:ℝ) t := Set.uIcc_of_le hat' ▸ hs.2
    rintro rfl
    simp at h2
    linarith [h2.1]
  have eq : ∀ s, EF.OnBoundary (cornerLo w a) (cornerHi w t) s →
      entireRegularized =ᶠ[nhds s] regularized := fun s hb =>
    entireRegularized_eventuallyEq (ne1 s hb)
  have clearF : ∀ s, EF.OnBoundary (cornerLo w a) (cornerHi w t) s → entireRegularized s ≠ 0 :=
    fun s hb => by rw [(eq s hb).eq_of_nhds]; exact clear s hb
  obtain ⟨k, n, π₀, ps, n0, len, sep, zc, samples, hπ, S, hS, wS⟩ :=
    exists_sound_panels differentiable_entireRegularized hw hat clearF
  obtain ⟨_, inside⟩ := winding_spanAt differentiable_entireRegularized hπ n0 samples sep
    (flows_match w a t n) hS
  have same : EF.rectInt (logDeriv entireRegularized) (cornerLo w a) (cornerHi w t) =
      EF.rectInt (logDeriv regularized) (cornerLo w a) (cornerHi w t) :=
    EF.rectInt_congr fun s hb => by
      have h := eq s hb
      rw [logDeriv_apply, logDeriv_apply, h.deriv_eq, h.eq_of_nhds]
  have card := winding_eq_card (w := (w:ℝ)) (a := (a:ℝ)) (t := (t:ℝ))
    (by exact_mod_cast hw) ha' hat' clear
  rw [same, card] at inside
  set N := (below w a t).card
  have inside' : S.contains (N : ℝ) := by simpa using inside
  have iso : S.isolatesNat N := by
    have l : S.lo ≤ (N : ℚ) := by exact_mod_cast inside'.1
    have u : (N : ℚ) ≤ S.hi := by exact_mod_cast inside'.2
    have wS' : S.hi - S.lo < 1 := wS
    exact ⟨by linarith, l, u, by linarith⟩
  cases ps with
  | nil => simp at len; omega
  | cons p rest =>
    have zr : zeroContribution rest := fun q hq => zc q (List.mem_cons_of_mem _ hq)
    have sep' : ∀ q ∈ withCount k N (p :: rest), q.value.excludesZero = true := by
      intro q hq
      obtain ⟨p', hp', hv, _⟩ := withCount_mem hq
      rw [hv]; exact sep p' hp'
    let contour : CheckedContourAt k N := ⟨withCount k N (p :: rest), sep', withCount_isolates zr⟩
    have clen : contour.panels.length = 4 * n := by
      show (withCount k N (p :: rest)).length = 4 * n
      rw [withCount_length]; exact len
    let rc : Recomputed k π₀ (contour.panels.zip (flows w a t n)) N :=
      ⟨S, by show sumQBound k π₀ ((withCount k N (p :: rest)).zip (flows w a t n)) = some S
             rw [sumQBound_withCount]; exact hS, iso⟩
    refine ⟨k, π₀, ⟨t, n, N, n0, hat, contour, clen, rc⟩, rfl, ⟨hπ, ?_⟩, rfl⟩
    show List.Forall₂ (SampledAt k entireRegularized) (withCount k N (p :: rest)) _
    apply forall₂_withCount _ samples
    intro p q g hv hd h u hu
    have := h u hu
    rw [← hv, ← hd]
    exact this

/-! ## Reception of the scaled pieces -/

/-- Acceptance by a scaled piece: the bytes are read by `receiveScaled`, and the occurrence
lies in the cell of a cut with sound boxes whose count is the order of its zero. -/
def AcceptedScaled (i : ZetaSpectrum.Idx) (bytes : ByteArray) : Prop :=
  ∃ (raw : String) (e : EvidenceAt), String.fromUTF8? bytes = some raw ∧
    receiveScaled raw = some e ∧ ∃ c ∈ e.cuts, c.Sound ∧
      i ∈ below e.halfWidth e.lo c.top ∧
      (analyticOrderAt riemannZeta i.1.val).toNat = c.count

theorem acceptedScaled_sound (i : ZetaSpectrum.Idx) (bytes : ByteArray)
    (h : AcceptedScaled i bytes) : σ i = i := by
  obtain ⟨_, e, _, _, c, _, sound, mem, order⟩ := h
  have card := count_soundAt e.width_pos e.lo_pos c sound
  exact fixed_of_fibre_fills _ (below_stable _ _ _) i mem (below_covers _ _ _ mem) (by omega)

/-- The acceptance of the verifier that also reads scaled pieces. -/
noncomputable def acceptScaled (i : ZetaSpectrum.Idx) (bytes : ByteArray) : Bool :=
  open Classical in
  decide (∃ j, Reflects j i ∧
    (Accepted j bytes ∨ AcceptedByOrder j bytes ∨ AcceptedScaled j bytes))

/-- **Soundness of reception, for every verification rectangle, scale and enclosure of `π`.** -/
theorem acceptScaled_sound (i : ZetaSpectrum.Idx) (bytes : ByteArray)
    (h : acceptScaled i bytes = true) : σ i = i := by
  classical
  obtain ⟨j, hj, acc⟩ : ∃ j, Reflects j i ∧
      (Accepted j bytes ∨ AcceptedByOrder j bytes ∨ AcceptedScaled j bytes) := by
    simpa [acceptScaled] using h
  rcases acc with thin | byOrder | scaled
  · exact fixed_of_reflects hj (accepted_sound j bytes thin)
  · exact fixed_of_reflects hj (acceptedByOrder_sound j bytes byOrder)
  · exact fixed_of_reflects hj (acceptedScaled_sound j bytes scaled)

/-- The theorem of receipts for this verifier. -/
theorem rh_of_scaled_verifier
    (produce : ZetaSpectrum.Idx → ℕ → Option ByteArray)
    (coverage : ∀ i, ∃ n bytes, produce i n = some bytes ∧ acceptScaled i bytes = true) :
    RiemannHypothesis :=
  RiemannHypothesisPractice.rh_of_engine_receipts produce acceptScaled acceptScaled_sound coverage

/-! ## The "bytes" part, and the converse -/

/-- **The "bytes" part of `Certifiable` — a hypothesis, not proved.** Every cut with sound
boxes is written as bytes that `receiveScaled` reads back with the same verification rectangle, height and
count, and with sound boxes. It concerns the format only. -/
def Serializable : Prop :=
  ∀ (k : ℕ) (π₀ : Span) (w a : ℚ) (c : CheckedCutAt k π₀ w a), 0 < w → 0 < a → c.Sound →
    ∃ (bytes : ByteArray) (raw : String) (e : EvidenceAt),
      String.fromUTF8? bytes = some raw ∧ receiveScaled raw = some e ∧
      e.halfWidth = w ∧ e.lo = a ∧ ∃ c' ∈ e.cuts, c'.Sound ∧ c'.top = c.top ∧ c'.count = c.count

/-- Under `Serializable` and the Riemann hypothesis, every occurrence has an accepted receipt. -/
theorem coverage_of_RH_scaled (ser : Serializable) (rh : RiemannHypothesis)
    (i : ZetaSpectrum.Idx) : ∃ bytes, acceptScaled i bytes = true := by
  classical
  obtain ⟨j, hj, nonneg⟩ := reflects_nonneg i
  have pos : 0 < (ZetaSpectrum.spectrum.γ j).re :=
    lt_of_le_of_ne nonneg (Ne.symm (Topimatic.re_ne_zero ZetaSpectrum.spectrum j))
  have fixed : σ j = j :=
    (mirrorInv_fixed_iff _ j).mpr (Topimatic.pure_of_RH ZetaSpectrum.spectrum rh j)
  obtain ⟨w, a, t, w0, a0, hat, clear, mem, card⟩ := exists_isolating_verificationRectangle j fixed pos
  obtain ⟨k, π₀, c, ht, sound, hcount⟩ := certifiable_analytic w0 a0 hat clear
  obtain ⟨bytes, raw, e, utf, recv, hw, ha, c', hc', sound', htop, hcnt⟩ :=
    ser k π₀ w a c w0 a0 sound
  have same : below (e.halfWidth : ℝ) (e.lo : ℝ) (c'.top : ℝ) = below (w : ℝ) (a : ℝ) (t : ℝ) := by
    rw [htop, ht, hw, ha]
  refine ⟨bytes, ?_⟩
  simp only [acceptScaled, decide_eq_true_eq]
  refine ⟨j, hj, Or.inr (Or.inr ⟨raw, e, utf, recv, c', hc', sound', ?_, ?_⟩)⟩
  · rw [same]; exact mem
  · omega

/-- **The theorem of receipts and its converse, under `Serializable`.** -/
theorem receipts_iff_RH_scaled (ser : Serializable) :
    (∃ produce : ZetaSpectrum.Idx → ℕ → Option ByteArray,
      ∀ i, ∃ n bytes, produce i n = some bytes ∧ acceptScaled i bytes = true) ↔
      RiemannHypothesis := by
  constructor
  · rintro ⟨produce, coverage⟩
    exact rh_of_scaled_verifier produce coverage
  · intro rh
    choose bytes hb using coverage_of_RH_scaled ser rh
    exact ⟨fun i _ => some (bytes i), fun i => ⟨0, bytes i, rfl, hb i⟩⟩

open Classical in
/-- **The receipts and the closure, under `Serializable`.** -/
theorem receipts_iff_closure_scaled (ser : Serializable) :
    (∃ produce : ZetaSpectrum.Idx → ℕ → Option ByteArray,
      ∀ i, ∃ n bytes, produce i n = some bytes ∧ acceptScaled i bytes = true) ↔
      HeartEqualsHeart σ :=
  (receipts_iff_RH_scaled ser).trans (heart_eq_heart_iff_RH ZetaSpectrum.spectrum).symm

end Topimatic.AliciaVerificationRectangle
