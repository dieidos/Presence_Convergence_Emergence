/- Second Hand (cycle C, reception) for `sound`; the return for the theorem of receipts.
Principal attachment: A10; location: Proof.
An explicit instance of the theorem of receipts `rh_of_engine_receipts`: the function
`accept` is the level-A acceptance of the generic verifier, and its hypothesis `sound` is
proved here. The cells of a verification rectangle lie above the real axis; an occurrence below it is
received through the opposite occurrence (`Reflects`), which the functional equation gives. What remains a hypothesis is `coverage`, and, inside acceptance itself, the
soundness of the boxes on their panels (level A): acceptance is a proposition decided
classically, not a computation on the bytes alone.
Also links the fixed verification rectangle of heights 20 to 26 (`received_cut`) to the same conclusion.
Imported by the root 000, which brings `receipts_iff_closure_full` into its import cone. -/
import Proof.«8_AF».AF_24_EngineReceipts
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_08_AliciaVerificationRectangleVerifier
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_31_AliciaCheckedContours

namespace Topimatic.AliciaVerificationRectangle
open AliciaContourPiece AliciaContourPanels MirrorTate TopimaticsClosure

local notation "σ" => mirrorInv ZetaSpectrum.spectrum

/-- Level-A acceptance of a receipt for the occurrence `i`. The bytes are a piece that the
generic reader accepts; the occurrence lies below an accepted cut with sound boxes; and
either that cut has count at most one, or a lower accepted cut with sound boxes leaves a
slice of count at most one that holds the occurrence. -/
def Accepted (i : ZetaSpectrum.Idx) (bytes : ByteArray) : Prop :=
  ∃ (raw : String) (e : Evidence), String.fromUTF8? bytes = some raw ∧ receive raw = some e ∧
    ∃ c' ∈ e.cuts, c'.Sound ∧ i ∈ below e.halfWidth e.lo c'.top ∧
      (c'.count ≤ 1 ∨
        ∃ c ∈ e.cuts, c.Sound ∧ c.top ≤ c'.top ∧ c'.count ≤ c.count + 1 ∧
          ¬ (ZetaSpectrum.spectrum.γ i).re < c.top)

/-- **An accepted receipt fixes the occurrence it names**, for every verification rectangle. -/
theorem accepted_sound (i : ZetaSpectrum.Idx) (bytes : ByteArray) (h : Accepted i bytes) :
    σ i = i := by
  obtain ⟨_, e, _, _, c', _, sound', mem, thin⟩ := h
  rcases thin with thin | ⟨c, _, sound, order, thin, high⟩
  · exact fixed_below_thin_cut e.width_pos e.lo_pos c' sound' thin i mem
  · exact fixed_between_cuts e.width_pos e.lo_pos c c' order sound sound' thin i mem high

/-- An occurrence `j` stands for `i` when it has the same reading, or the opposite one: the
zero `1 - ρ` of the functional equation. The cells of a verification rectangle lie above the real axis
(`0 < lo`), so an occurrence below it is received through the opposite one. -/
def Reflects (j i : ZetaSpectrum.Idx) : Prop :=
  ZetaSpectrum.spectrum.γ j = ZetaSpectrum.spectrum.γ i ∨
    ZetaSpectrum.spectrum.γ j = -ZetaSpectrum.spectrum.γ i

/-- Fixity passes from an occurrence to every occurrence it stands for. -/
theorem fixed_of_reflects {i j : ZetaSpectrum.Idx} (h : Reflects j i) (fixed : σ j = j) :
    σ i = i := by
  rw [mirrorInv_fixed_iff] at fixed ⊢
  rcases h with h | h <;> rw [h] at fixed <;> simpa using fixed

/-- Every occurrence is stood for by one of positive height, or of height zero. -/
theorem reflects_nonneg (i : ZetaSpectrum.Idx) :
    ∃ j, Reflects j i ∧ 0 ≤ (ZetaSpectrum.spectrum.γ j).re := by
  by_cases h : 0 ≤ (ZetaSpectrum.spectrum.γ i).re
  · exact ⟨i, .inl rfl, h⟩
  · obtain ⟨j, hj⟩ := ZetaSpectrum.spectrum.neg i
    refine ⟨j, .inr hj, ?_⟩
    rw [hj, Complex.neg_re]
    linarith

/-- The acceptance function of the instance: the bytes are an accepted receipt for an
occurrence that stands for `i`. -/
noncomputable def accept (i : ZetaSpectrum.Idx) (bytes : ByteArray) : Bool :=
  open Classical in decide (∃ j, Reflects j i ∧ Accepted j bytes)

/-- **Soundness of reception, for every verification rectangle.** An accepted receipt fixes its occurrence. -/
theorem accept_sound (i : ZetaSpectrum.Idx) (bytes : ByteArray) (h : accept i bytes = true) :
    σ i = i := by
  classical
  obtain ⟨j, hj, acc⟩ : ∃ j, Reflects j i ∧ Accepted j bytes := by
    simpa [accept] using h
  exact fixed_of_reflects hj (accepted_sound j bytes acc)

/-- **The theorem of receipts, with reception discharged.** For the acceptance of the
generic verifier, coverage alone implies the Riemann hypothesis.
The thesis, in one sentence: the closure ❤ = ♡ is equivalent to RH; reception is sound for
every verification rectangle (`accept_sound`); receipts accumulate (`TopimaticsFinal.blessed_request_prefix`);
coverage implies RH (for this verifier, coverage asks for simple zeros) and stays open;
no finite replay gives it. With the receipt of order, `rh_of_order_verifier` no longer
requires simple zeros. -/
theorem rh_of_generic_verifier
    (produce : ZetaSpectrum.Idx → ℕ → Option ByteArray)
    (coverage : ∀ i, ∃ n bytes, produce i n = some bytes ∧ accept i bytes = true) :
    RiemannHypothesis :=
  RiemannHypothesisPractice.rh_of_engine_receipts produce accept accept_sound coverage


end Topimatic.AliciaVerificationRectangle
