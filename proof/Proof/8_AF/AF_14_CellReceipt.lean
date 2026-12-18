/- Principal attachment: AF; location: Proof.
Used by the 33 anchors: AF (through `AF_moment_return`).
The T15 reading of the double cell (`cell_reading` of the diagram of the article): the Hand keeps the two labels. The full name `Topimatic.AliciaHeart.heart_transmits_disk_receipt` is unchanged;
only its file moved under the prefix of its object. Imported by the link T15_24_Link.lean. -/
import Proof.«8_AF».AF_13_DiskReceipts

/-! The Hand on the double cell: the heart operation releases the cell and keeps its receipt. -/
open Classical Topimatic
noncomputable section
namespace Topimatic.AliciaHeart
open MirrorTate

/-- The actual heart operation releases the cell and transmits the identical
typed receipt, whose bound still applies to every original label. -/
theorem heart_transmits_disk_receipt {a b F} (p : DiskReceipt a b F)
    (s : ReversibleTransmission.GripState _ (Sigma (DiskReceipt a b)))
    (stored : Sigma.mk F p ∈ s.certificates) :
    let next := ReversibleTransmission.heart s F p stored
    F ∉ next.current.held ∧ next.current.certificates = s.certificates ∧
      next.pending = some ⟨F,p⟩ ∧ ∀ i ∈ F, 4*(i.1.val.re-1/2)^2 < (p.excess : ℝ) := by
  obtain ⟨released, kept, sent⟩ := ReversibleTransmission.heart_releases_and_retains s F p stored
  exact ⟨released, kept, sent, p.bounds_label⟩

end Topimatic.AliciaHeart

