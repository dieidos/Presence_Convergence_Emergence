/- (reading relay; it declares nothing).
Principal attachment: A13; location: Proof.
Link of A13 on the path of Proof/000_RiemannHypothesisPractice.lean: it imports the files of prefix 29 used on the path.
Used by the 33 anchors: none (the relay checks the anchor of A13; no proof depends on it).
The anchored theorem keeps its hypotheses; importing this file proves nothing more. -/
import Proof.«8_AF».AF_17_Topimatics
import Proof.«7_The_E_cycle».«71_Presence».A13_01_MirrorGap
import Proof.«7_The_E_cycle».«71_Presence».A13_02_Precision

/-!
Conclusion 29 (A13) — AliciaHandArithmeticReadings

Reading entry point: the result is reused, not copied.
Status: Identity of the Hand proved in the arithmetic coordinates.
Contract: Presence identifies W; the Hand rereads N-Q=2Σ(Im G)² and the ± polarisation after Schur.
Conditions: S>0; invertibility for the residual version. Γ remains the spectral reference.
Limit: A bound on N-Q is still necessary to certify the sign; the identity does not give N=Q.

This file checks the anchor below. The proof dependencies remain
those of the original result; importing a module does not prove an
additional implication.
-/

#check @Topimatic.TopimaticsDiagram.A13
