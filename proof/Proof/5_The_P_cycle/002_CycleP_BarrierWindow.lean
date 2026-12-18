/- Part 2 of the proof; location: Proof.
Principal attachment: T4; location: Proof.
Used by the 33 anchors: none (it names the anchors of its block; the path is in 000_RiemannHypothesisPractice.lean).
Cycle P: T4, T5, A3, A5.
It imports the links of its four objects and reads Entry 2 (Topimatic.ProofEntries.FullCohomology), which takes up the form of T8.
No new mathematics: the anchors keep their hypotheses; no object is claimed to imply another. -/
import Proof.«5_The_P_cycle».«51_Barrier_for_upper_bounds».T04_10_Link
import Proof.«5_The_P_cycle».«52_Certified_window».T05_08_Link
import Proof.«5_The_P_cycle».«51_Barrier_for_upper_bounds».A03_02_Link
import Proof.«5_The_P_cycle».«52_Certified_window».A05_01_Link
import Proof.«5_The_P_cycle».«Alicia_02_CohomologyPCE»

/-! # Part 2. Cycle P: T4, T5, A3, A5. -/

#check @Topimatic.TopimaticsDiagram.T04
#check @Topimatic.TopimaticsDiagram.T05
#check @Topimatic.TopimaticsDiagram.A03
#check @Topimatic.TopimaticsDiagram.A05

/-! Entry 2: one of the eight equivalent formulations of RH, read in four roles. -/
#check @Topimatic.ProofEntries.FullCohomology.Presence
#check @Topimatic.ProofEntries.FullCohomology.Convergence
#check @Topimatic.ProofEntries.FullCohomology.Emergence
#check @Topimatic.ProofEntries.FullCohomology.Alicia
