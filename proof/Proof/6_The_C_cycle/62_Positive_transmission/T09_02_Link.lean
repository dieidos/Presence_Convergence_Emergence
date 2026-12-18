/- (reading relay; it declares nothing).
Principal attachment: T9; location: Proof.
Link of T9 on the path of Proof/000_RiemannHypothesisPractice.lean: it imports the files of prefix 09 used on the path.
Used by the 33 anchors: none (the relay checks the anchor of T9; no proof depends on it).
The anchored theorem keeps its hypotheses; importing this file proves nothing more. -/
import Proof.«8_AF».AF_17_Topimatics
import Proof.«6_The_C_cycle».«62_Positive_transmission».T09_01_Realization

/-!
Conclusion 09 (T9) — TransmissionMaximalIncrement

Reading entry point: the result is reused, not copied.
Status: Finite equivalence and composition law.
Contract: To transmit positively means to realize exactly all the interactions by squares, while keeping what is acquired. For the mirror, this is equivalent to the maximality of H0; certified extensions compose.
Conditions: Old positive block in the Schur model; involution/stability in the cohomological model. Each of the two extensions must be certified.
Limit: Composition does not produce the missing certificate of the next step. Copy, data transport and positive transmission have different types.
Source: the anchored theorem is in T08_02_Transmission.lean.

This file checks the anchor below. The proof dependencies remain
those of the original result; importing a module does not prove an
additional implication.
-/

#check @Topimatic.TopimaticsDiagram.T09
