/- The return (AF, T15 -> T16) for the theorem of receipts.
Principal attachment: AF; location: Proof.
The theorem of receipts: if every accepted receipt fixes its occurrence under the mirror and
the prover gives an accepted receipt for every occurrence in finite time, the Riemann
hypothesis holds. It is a specification and uses no step of the path. Its instances and its converse
(`AliciaVerificationRectangle.receipts_iff_closure_full`) are imported by the root 000, which brings
`receipts_iff_closure_full` into its import cone. -/
import Proof.«1_Framework».T01_02_ZetaSpectrum
import Proof.«8_AF».AF_10_Mirror

namespace Topimatic.RiemannHypothesisPractice
open Topimatic

/-- Final obligation for an actual engine: bind a checked receipt to the
requested occurrence and produce such a receipt in finite time for every
request. The finite replays in the article are instances, not a coverage proof.
The thesis, in one sentence: the closure ❤ = ♡ is equivalent to RH (`heart_eq_heart_iff_RH`);
reception is sound for every verification rectangle (`AliciaVerificationRectangle.accept_sound`,
`AliciaVerificationRectangle.acceptWithOrder_sound`); receipts accumulate (`blessed_request_prefix`);
coverage, an engine accepting every occurrence in finite time, implies RH and stays open;
no finite replay gives it. -/
theorem rh_of_engine_receipts
    (produce : ZetaSpectrum.Idx → ℕ → Option ByteArray)
    (accept : ZetaSpectrum.Idx → ByteArray → Bool)
    (sound : ∀ i bytes, accept i bytes = true →
      MirrorTate.mirrorInv ZetaSpectrum.spectrum i = i)
    (coverage : ∀ i, ∃ n bytes, produce i n = some bytes ∧ accept i bytes = true) :
    RiemannHypothesis := by
  apply RH_of_pure ZetaSpectrum.spectrum
  intro i
  obtain ⟨_, bytes, _, checked⟩ := coverage i
  exact (MirrorTate.mirrorInv_fixed_iff ZetaSpectrum.spectrum i).mp (sound i bytes checked)


end Topimatic.RiemannHypothesisPractice
