/- (reading relay; it declares nothing).
Principal attachment: A6; location: Proof.
Link of A6 on the path of Proof/000_RiemannHypothesisPractice.lean: it imports the files of prefix 22 used on the path.
Used by the 33 anchors: none (the relay checks the anchor of A6; no proof depends on it).
The anchored theorem keeps its hypotheses; importing this file proves nothing more. -/
import Proof.«8_AF».AF_17_Topimatics

/-!
Conclusion 22 (A6) — AlmostAllGlobalityBoundary

Reading entry point: the result is reused, not copied.
Status: Almost-everywhere/everywhere passage NOT proved.
Contract: The actual result is the asymptotic density zero of the bad centres. Even the eventual positivity of a continuous polynomial does not give positivity everywhere.
Conditions: The general counter-test x²-1 is not a model of ζ; it only invalidates the extrapolation rule.
Limit: Supply an additional argument eliminating the exceptions and controlling the signed combinations.

This file checks the anchor below. The proof dependencies remain
those of the original result; importing a module does not prove an
additional implication.
-/

#check @Topimatic.TopimaticsDiagram.A06
