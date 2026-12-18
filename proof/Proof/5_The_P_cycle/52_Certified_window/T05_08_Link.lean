/- (reading relay; it declares nothing).
Principal attachment: T5; location: Proof.
Link of T5 on the path of Proof/000_RiemannHypothesisPractice.lean: it imports the files of prefix 05 used on the path.
Used by the 33 anchors: none (the relay checks the anchor of T5; no proof depends on it).
The anchored theorem keeps its hypotheses; importing this file proves nothing more. -/
import Proof.«8_AF».AF_17_Topimatics
import Proof.«5_The_P_cycle».«52_Certified_window».T05_01_VerifiedCohomology
import Proof.«5_The_P_cycle».«52_Certified_window».T05_02_PublishedInstances
import Proof.«5_The_P_cycle».«52_Certified_window».T05_03_TrudgianCounts
import Proof.«5_The_P_cycle».«52_Certified_window».T05_04_AdmissibilityBounds
import Proof.«5_The_P_cycle».«52_Certified_window».T05_05_AllLargerWidths
import Proof.«5_The_P_cycle».«52_Certified_window».T05_06_PublishedHypotheses
import Proof.«5_The_P_cycle».«52_Certified_window».T05_07_PublishedSources

/-!
Conclusion 05 (T5) — WindowCertificate

Reading entry point: the result is reused, not copied.
Status: Conditional local certification.
Contract: An arithmetic certificate on a bounded rectangle of centres and widths implies k>0 on that rectangle; the variants connect large widths and the verified zone.
Conditions: hcert, published bounds and window parameters according to the signature. ExplicitFormula is available for ζ, and Binet as well; do not erase the other premises.
Limit: Enclose the analytic data of each certificate. A window, even a continuous one, does not cover all the signed families.

This file checks the anchor below. The proof dependencies remain
those of the original result; importing a module does not prove an
additional implication.
-/

#check @Topimatic.TopimaticsDiagram.T05
