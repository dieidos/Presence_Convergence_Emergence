/- (reading relay; it declares nothing).
Principal attachment: A4; location: Proof.
Link of A4 on the path of Proof/000_RiemannHypothesisPractice.lean: it imports the files of prefix 20 used on the path.
Used by the 33 anchors: none (the relay checks the anchor of A4; no proof depends on it).
The anchored theorem keeps its hypotheses; importing this file proves nothing more. -/
import Proof.«8_AF».AF_17_Topimatics
import Proof.«5_The_P_cycle».«54_Almost_all_centres».A04_01_AnalyticBounds

/-!
Conclusion 20 (A4) — HandDifferenceExceptionControl

Reading entry point: the result is reused, not copied.
Status: Connection proved under quadratic control.
Contract: A bad centre forces a large sum over the primes; the second moment bounds their measure.
Conditions: WeightedHilbert and the Dgap/height conditions.
Limit: Does not turn a uniform bound into the exclusion of each exception.
Source: the anchored theorem is in T06_01_ExceptionalMeasure.lean.

This file checks the anchor below. The proof dependencies remain
those of the original result; importing a module does not prove an
additional implication.
-/

#check @Topimatic.TopimaticsDiagram.A04
