/- Principal attachment: T8; location: Proof.
Used by the 33 anchors: none (the first equivalence of Alicia's closure on a fixed trajectory). -/
import Proof.«6_The_C_cycle».«61_Alicias_classes».T08_04_Occurrences
import Proof.«8_AF».AF_11_AdmissibleWidth

/-! # Alicia's closure on a fixed trajectory: the halving form

For the mirror of `ζ`, `❤ = ♡` holds iff the set `𝒜` of admissible widths
(`S > 0` with `k_S(c) ≥ 0` at every real centre) is stable under `S ↦ S/√2`.
The second equivalence of the same statement, along the trajectory `s_n = S_adm/(√2)^n`,
is `AliciaHeart.closure_iff_cofinal_Sadm`. No `sorry`, no `axiom`. -/

namespace Topimatic.AliciaHeart

/-- **Alicia's closure, halving form.** `❤ = ♡` for the mirror of `ζ` iff every admissible
width `S` gives the admissible width `S/√2`. -/
theorem closure_iff_halving_stable :
    TopimaticsClosure.HeartEqualsHeart (MirrorTate.mirrorInv ZetaSpectrum.spectrum) ↔
      ∀ S : ℝ, 0 < S → (∀ c, 0 ≤ k ZetaSpectrum.spectrum.γ S c) →
        ∀ c, 0 ≤ k ZetaSpectrum.spectrum.γ (S / Real.sqrt 2) c :=
  zeta_closure_iff_RH.trans (AdmissibleWidth.rh_iff_halving_stable ZetaSpectrum.spectrum)


end Topimatic.AliciaHeart
