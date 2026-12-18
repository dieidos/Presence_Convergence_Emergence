/- Principal attachment: T15; location: Proof.
Used by the 33 anchors: T15 (`TopimaticsDiagram.T15`).
The head theorem of the Hand. The full name `Topimatic.Registry.hand_two_levels` is unchanged;
only its file moved under the prefix of its vertex. Imported by AF_17_Topimatics.lean and by the link
T15_24_Link.lean. -/
import Proof.«1_Framework».T01_08_Registry

/-! The two levels of the Hand, as one statement. -/
open Complex Topimatic

noncomputable section

namespace Topimatic.Registry

open Topimatic.TwoLevels in
/-- **The two levels, as one statement.** For any finite family of zeros: the pinch is the trace of
the two squares, the free `t` is their cross term, and the Middle finger is their difference. On a
pair: `+1` on `G₊`, `-1` on `G₋`, the cross term vanishes, and over all centres the pair counts for
two, whatever its deviation. -/
theorem hand_two_levels {ι : Type*} (s : Finset ι) (z : ι → ℂ) (S t δ : ℝ) (hS : 0 < S) :
    (∑ i ∈ s, (kk S (z i - t) + kk S (z i + t))
        = (∑ i ∈ s, Gp S t (z i) ^ 2 + ∑ i ∈ s, Gm S t (z i) ^ 2) / 2) ∧
    (∑ i ∈ s, (kk S (z i - t) - kk S (z i + t)) = ∑ i ∈ s, Gp S t (z i) * Gm S t (z i)) ∧
    (∑ i ∈ s, Gp S t (z i) ^ 2 - ∑ i ∈ s, Gm S t (z i) ^ 2
        = 4 * cexp (-((t : ℂ) ^ 2) / (S : ℂ) ^ 2) * ∑ i ∈ s, kk S (z i)) ∧
    (Gp S t ((δ : ℂ) * I) ^ 2
        = ((4 * Real.exp ((δ ^ 2 - t ^ 2) / S ^ 2) * Real.cos (t * δ / S ^ 2) ^ 2 : ℝ) : ℂ)) ∧
    (Gm S t ((δ : ℂ) * I) ^ 2
        = ((-(4 * Real.exp ((δ ^ 2 - t ^ 2) / S ^ 2) * Real.sin (t * δ / S ^ 2) ^ 2) : ℝ) : ℂ)) ∧
    (Gp S t ((δ : ℂ) * I) * Gm S t ((δ : ℂ) * I)
      + Gp S t (((-δ : ℝ) : ℂ) * I) * Gm S t (((-δ : ℝ) : ℂ) * I) = 0) ∧
    (∫ x : ℝ, f S δ x = 2 * (S * Real.sqrt Real.pi)) := by
  obtain ⟨h1, h2, h3⟩ := finset_identities s z S t hS.ne'
  obtain ⟨h4, h5⟩ := squares_on_pair S t δ hS.ne'
  exact ⟨h1, h2, h3, h4, h5, cross_vanishes_on_pair S t δ hS.ne', pair_integral S δ hS⟩

end Topimatic.Registry

#check @Topimatic.Registry.hand_two_levels
