/- Principal attachment: T7; location: Proof.
Used by the 33 anchors: T1. -/
import Proof.«1_Framework».T01_10_Equivalences
import Proof.«5_The_P_cycle».«53_Returning_readings».T07_01_PrimeZeroIdentity
import Proof.«4_Entry_before_P».«42_Density_and_rigidity».T03_01_OneWidthDensity

/-!
# The Emergence Conjecture, for ζ, is an inequality on the primes

A module of the `Proof` library. No `sorry`, no `axiom`.

`MirrorPrimes.primeSmoothedDensity S cs a` is computed from the poles, the archimedean place and the
primes alone; it does not depend on the zeros. With the explicit formula, proved for ζ
(`HandChain.explicitFormula_all`), it is the smoothed density `Q_S` of the combination of translates
(`PresenceAlign.smoothedDensity_by_primes_transl`). Hence, at one width `S`, the Riemann hypothesis is
equivalent to the positivity of `primeSmoothedDensity` on every combination: form (v), under one
name. The equality of the two sides is proved; the inequality is the Conjecture, open.
-/

open Topimatic

noncomputable section

namespace Topimatic.PrimeConjecture

variable {ι : Type*}

/-- **The Emergence Conjecture, by the primes.** At one width `S > 0`, the Riemann hypothesis
holds if and only if the smoothed density computed by the primes is nonnegative on every finite real
combination of translates. -/
theorem rh_iff_primeSmoothedDensity_nonneg (Z : Spectrum ι) (S : ℝ) (hS : 0 < S) :
    RiemannHypothesis ↔ ∀ (cs : Finset ℝ) (a : ℝ → ℝ), 0 ≤ MirrorPrimes.primeSmoothedDensity S cs a := by
  have hEF := HandChain.explicitFormula_all Z
  have hQ : ∀ (cs : Finset ℝ) (a : ℝ → ℝ),
      Q Z.γ (transl S cs a) = MirrorPrimes.primeSmoothedDensity S cs a :=
    fun cs a => PresenceAlign.smoothedDensity_by_primes_transl Z hEF S hS cs a
  constructor
  · intro hRH cs a
    rw [← hQ cs a]
    exact HandChain.translates_nonneg_of_pure Z.γ (pure_of_RH Z hRH) S cs a
  · intro h
    exact rh_of_translates_density Z S hS (fun cs a => by rw [hQ cs a]; exact h cs a)

/-- The same, for the zeros of ζ indexed by `ZetaSpectrum.spectrum`. -/
theorem rh_iff_primeSmoothedDensity_nonneg_zeta (S : ℝ) (hS : 0 < S) :
    RiemannHypothesis ↔ ∀ (cs : Finset ℝ) (a : ℝ → ℝ), 0 ≤ MirrorPrimes.primeSmoothedDensity S cs a :=
  rh_iff_primeSmoothedDensity_nonneg ZetaSpectrum.spectrum S hS

end Topimatic.PrimeConjecture

