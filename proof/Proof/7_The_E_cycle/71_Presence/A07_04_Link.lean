/- (reading relay; it declares nothing).
Principal attachment: A7; location: Proof.
Link of A7 on the path of Proof/000_RiemannHypothesisPractice.lean: it imports the files of prefix 23 used on the path.
Used by the 33 anchors: none (the relay checks the anchor of A7; no proof depends on it).
The anchored theorem keeps its hypotheses; importing this file proves nothing more. -/
import Proof.«8_AF».AF_17_Topimatics
import Proof.«7_The_E_cycle».«71_Presence».A07_01_LatticeEstimate
import Proof.«7_The_E_cycle».«71_Presence».A07_03_ZeroCount
import Proof.«7_The_E_cycle».«71_Presence».A07_02_GlobalCount

/-!
Conclusion 23 (A7) — ReadingsArithmeticIdentity

Reading entry point: the result is reused, not copied.
Status: Identity proved.
Contract: T13 and T7 read exactly the same form through the explicit formula for ζ.
Conditions: Same width and same test; S>0.
Limit: This is an equality of readings, with no positivity conclusion.

This file checks the anchor below. The proof dependencies remain
those of the original result; importing a module does not prove an
additional implication.
-/

#check @Topimatic.TopimaticsDiagram.A07
