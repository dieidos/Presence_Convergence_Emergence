/- (reading relay; it declares nothing).
Principal attachment: A16; location: Proof.
Link of A16 on the path of Proof/000_RiemannHypothesisPractice.lean: it imports the files of prefix 32 used on the path.
Used by the 33 anchors: none (the relay checks the anchor of A16; no proof depends on it).
The anchored theorem keeps its hypotheses; importing this file proves nothing more. -/
import Proof.«8_AF».AF_17_Topimatics

/-!
Conclusion 32 (A16) — ConvergenceGaussianProduct

Reading entry point: the result is reused, not copied.
Status: Product identity proved; no automatic preservation of the band.
Contract: The products of the Gaussians give the couplings and the changes of width used in the matrices and in Convergence.
Conditions: Nonzero width; power/variance conditions for the product–heat identity.
Limit: This identity guarantees neither that the band keeps the same range, nor that its margin survives every change of width.

This file checks the anchor below. The proof dependencies remain
those of the original result; importing a module does not prove an
additional implication.
-/

#check @Topimatic.TopimaticsDiagram.A16
