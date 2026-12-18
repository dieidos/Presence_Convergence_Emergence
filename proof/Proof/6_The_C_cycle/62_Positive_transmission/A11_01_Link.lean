/- (reading relay; it declares nothing).
Principal attachment: A11; location: Proof.
Link of A11 on the path of Proof/000_RiemannHypothesisPractice.lean: it imports the files of prefix 27 used on the path.
Used by the 33 anchors: none (the relay checks the anchor of A11; no proof depends on it).
The anchored theorem keeps its hypotheses; importing this file proves nothing more. -/
import Proof.«8_AF».AF_17_Topimatics

/-!
Conclusion 27 (A11) — TransmissionMarginTransport

Reading entry point: the result is reused, not copied.
Status: Transport proved under comparison.
Contract: Transporting a form with error ε consumes ε of margin; the convex mixture preserves the mean of the margins.
Conditions: Same reference r and a proof of |q1-q0|≤εr; same mirror for the propositions.
Limit: A better exterior margin is not deduced from the reception alone.

This file checks the anchor below. The proof dependencies remain
those of the original result; importing a module does not prove an
additional implication.
-/

#check @Topimatic.TopimaticsDiagram.A11
