/- Principal attachment: T8; location: Proof.
Used by the 33 anchors: none (outside the closure of the 33 anchors).
Role: support of T8, attached to its link of the schema path; not a proved step of the path. -/
import Proof.«8_AF».AF_03_ExternalReturn
import Proof.«8_AF».AF_04_ExternalClosure
import Proof.«6_The_C_cycle».«61_Alicias_classes».T08_19_HandToHandGeneric

/-! "The Hand that blesses passes its blessings on to other hands, which in turn bless; that is what
doing it for all heights means." (The author.)

The sentence, as an induction on heights. The block of height `N` is the block `heightBlock Z N`:
all occurrences of height at most `N`. Slice `N` is what the next hand brings that is new:
`heightBlock Z (N+1) \ heightBlock Z N`.

  * `closure_iff_slices`: ❤ = ♡ ⇔ the block of height 0 blesses, and every slice is blessed.
    The transmission is free: a hand receives all the blessings of the previous one
    (`AliciaHandTransfer.transmission_keeps_verdict`, `blessed_restrict`); it only has to bless
    its own slice.
  * `blessed_of_verified`: under Platt–Trudgian, every block of height at most `H` blesses.
  * `closure_iff_slices_above`: under Platt–Trudgian, ❤ = ♡ ⇔ every slice above the verified
    height is blessed. The induction starts from the verified height.

Not stated here: that a slice is blessed. Blessing a slice means its occurrences lie on the
line; no transmission gives that (`response_exists_iff`).

To bless is to educate, to educate is to bless: the same two words, read in either order; neither
is assigned to ❤ or to ♡. What is proved is the step: transmission keeps the verdict, and a slice
is blessed in turn (`HandToHandGeneric.step_iff`, `HandToHandGeneric.transmission_keeps_verdict`).
That every step succeeds is open and equivalent to RH (`zeta_slices_iff_RH`).
Alicia is here the engine as a whole: she reads the outcome, designates, transmits and practises
the step; she does not prove that it always succeeds.
`closure_iff_slices` is the instance, for the height ladder of a spectrum, of
`HandToHandGeneric.closure_iff_slices`; Alicia's reading mirror is the second instance
(`T08_20_AliciaReadingHands`). -/

noncomputable section

open Classical

namespace Topimatic.HandToHand

open TopimaticsClosure RHIntegration

variable {ι : Type*}

/-- Slice `N`: what the block of height `N + 1` brings that is new. -/
def slice (Z : Spectrum ι) (N : ℕ) : Finset ι := heightBlock Z (N + 1) \ heightBlock Z N

/-- **Hand to hand.** -/
theorem closure_iff_slices (Z : Spectrum ι) :
    HeartEqualsHeart (MirrorTate.mirrorInv Z) ↔
      Blessed (MirrorTate.mirrorInv Z) (heightBlock Z 0)
        ∧ ∀ N, Blessed (MirrorTate.mirrorInv Z) (slice Z N) := by
  rw [HandToHandGeneric.closure_iff_slices (MirrorTate.mirrorInv_inv Z)
    (HandToHandGeneric.heightLadder Z)]
  rfl

/-- For zeta, blessing the initial block and all subsequent slices is equivalent to RH. -/
theorem zeta_slices_iff_RH :
    (Blessed (MirrorTate.mirrorInv ZetaSpectrum.spectrum) (heightBlock ZetaSpectrum.spectrum 0) ∧
      ∀ n, Blessed (MirrorTate.mirrorInv ZetaSpectrum.spectrum) (slice ZetaSpectrum.spectrum n)) ↔
      RiemannHypothesis :=
  (closure_iff_slices ZetaSpectrum.spectrum).symm.trans (heart_eq_heart_iff_RH ZetaSpectrum.spectrum)


/-- Under Platt–Trudgian, every block of height at most `H` blesses. -/
theorem blessed_of_verified (Z : Spectrum ι) {H : ℝ} (hPT : PlattTrudgian Z H) (N : ℕ)
    (hN : (N : ℝ) ≤ H) : Blessed (MirrorTate.mirrorInv Z) (heightBlock Z N) := by
  rw [blessed_iff_fixed _ (MirrorTate.mirrorInv_inv Z)]
  intro i hi
  rw [mem_heightBlock] at hi
  exact (MirrorTate.mirrorInv_fixed_iff Z i).mpr (hPT.real i (hi.trans hN))

/-- **The induction starts from the verified height.** -/
theorem closure_iff_slices_above (Z : Spectrum ι) {H : ℝ} (hPT : PlattTrudgian Z H) (N₀ : ℕ)
    (hN₀ : (N₀ : ℝ) ≤ H) :
    HeartEqualsHeart (MirrorTate.mirrorInv Z) ↔
      ∀ N, N₀ ≤ N → Blessed (MirrorTate.mirrorInv Z) (slice Z N) := by
  have hinv := MirrorTate.mirrorInv_inv Z
  rw [closure_iff_slices Z]
  constructor
  · exact fun h N _ => h.2 N
  · intro h
    refine ⟨blessed_of_verified Z hPT 0 (by simpa using (Nat.cast_nonneg N₀).trans hN₀), fun N => ?_⟩
    rcases le_or_gt N₀ N with hle | hlt
    · exact h N hle
    · have hN1 : ((N + 1 : ℕ) : ℝ) ≤ H := by
        have : N + 1 ≤ N₀ := hlt
        exact (by exact_mod_cast this : ((N + 1 : ℕ) : ℝ) ≤ N₀).trans hN₀
      exact blessed_restrict _ hinv Finset.sdiff_subset (blessed_of_verified Z hPT (N + 1) hN1)

end Topimatic.HandToHand

