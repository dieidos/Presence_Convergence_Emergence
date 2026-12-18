/- Part 4 of the proof; location: Proof.
Principal attachment: T8; location: Proof.
Used by the 33 anchors: none (it names the anchors of its block; the path is in 000_RiemannHypothesisPractice.lean).
Cycle C: T8, T9, A9, A11.
It imports the links of its four objects and reads Entry 4 (Topimatic.ProofEntries.SpectralPositivity), which takes up no vertex form.
No new mathematics: the anchors keep their hypotheses; no object is claimed to imply another. -/
import Proof.«6_The_C_cycle».«61_Alicias_classes».T08_12_Link
import Proof.«6_The_C_cycle».«62_Positive_transmission».T09_02_Link
import Proof.«6_The_C_cycle».«61_Alicias_classes».A09_01_Link
import Proof.«6_The_C_cycle».«62_Positive_transmission».A11_01_Link
import Proof.«6_The_C_cycle».«Alicia_04_CollectiveTransmissionPCE»

/-! # Part 4. Cycle C: T8, T9, A9, A11. -/

#check @Topimatic.TopimaticsDiagram.T08
#check @Topimatic.TopimaticsDiagram.T09
#check @Topimatic.TopimaticsDiagram.A09
#check @Topimatic.TopimaticsDiagram.A11

/-! Entry 4: one of the eight equivalent formulations of RH, read in four roles. -/
#check @Topimatic.ProofEntries.SpectralPositivity.Presence
#check @Topimatic.ProofEntries.SpectralPositivity.Convergence
#check @Topimatic.ProofEntries.SpectralPositivity.Emergence
#check @Topimatic.ProofEntries.SpectralPositivity.Alicia
