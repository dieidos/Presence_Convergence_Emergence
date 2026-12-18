/- (reading relay; it declares nothing).
Principal attachment: T10; location: Proof.
Link of T10 on the path of Proof/000_RiemannHypothesisPractice.lean: it imports the files of prefix 10 used on the path.
Used by the 33 anchors: none (the relay checks the anchor of T10; no proof depends on it).
The anchored theorem keeps its hypotheses; importing this file proves nothing more. -/
import Proof.«8_AF».AF_17_Topimatics
import Proof.«6_The_C_cycle».«64_Collective_reception».T10_01_SchurBudget
import Proof.«5_The_P_cycle».«53_Returning_readings».T07_10_TightStatement
import Proof.«8_AF».AF_08_IntermediateReplay
import Proof.«6_The_C_cycle».«64_Collective_reception».T10_02_LastSchurComplement

/-!
Conclusion 10 (T10) — CollectiveReception

Reading entry point: the result is reused, not copied.
Status: Reception and extension verified under a budget.
Contract: The connection C produces E and K; S=K-EᵀA⁻¹E. Coercivity and errors give κ-η²/a as residual margin. A faithful accepted receipt gives maximal growth.
Conditions: A invertible Hermitian, a>0, hcoercive, herror, hrem; Encloses and positiveCheck for the receipt. SignedGluingCases keeps its analytic enclosures as premises.
Limit: these bounds are proved on each new arithmetic datum; the engine's verdict on that datum then holds by this theorem.
Source: the anchored theorem is in T02_01_ExternalReception.lean.

This file checks the anchor below. The proof dependencies remain
those of the original result; importing a module does not prove an
additional implication.
-/

#check @Topimatic.TopimaticsDiagram.T10
