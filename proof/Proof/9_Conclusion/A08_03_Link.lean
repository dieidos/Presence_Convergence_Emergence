/- (reading relay; it declares nothing).
Principal attachment: A8; location: Proof.
Link of A8 on the path of Proof/000_RiemannHypothesisPractice.lean: it imports the files of prefix 24 used on the path.
Used by the 33 anchors: none (the relay checks the anchor of A8; no proof depends on it).
The anchored theorem keeps its hypotheses; importing this file proves nothing more. -/
import Proof.«8_AF».AF_17_Topimatics
import Proof.«9_Conclusion».A08_02_Signature
import Proof.«9_Conclusion».A08_01_TheoremS

/-!
Conclusion 24 (A8) — AliciaCohomologyCountIndex

Reading entry point: the result is reused, not copied.
Status: Connection proved in the finite model.
Contract: The count minus twice the negative index gives the number of fixed points, hence the model of H0.
Conditions: Independence of the rows and Hermiticity; a fixed finite model. The extension is over a stable set.
Limit: Does not compute H0 of a window of ζ from the count alone: interactions and the exterior zeros come into play.

This file checks the anchor below. The proof dependencies remain
those of the original result; importing a module does not prove an
additional implication.
-/

#check @Topimatic.TopimaticsDiagram.A08
