/- (reading relay; it declares nothing).
Principal attachment: A12; location: Proof.
Link of A12 on the path of Proof/000_RiemannHypothesisPractice.lean: it imports the files of prefix 28 used on the path.
Used by the 33 anchors: none (the relay checks the anchor of A12; no proof depends on it).
The anchored theorem keeps its hypotheses; importing this file proves nothing more. -/
import Proof.«8_AF».AF_17_Topimatics
import Proof.«6_The_C_cycle».«64_Collective_reception».A12_01_ArithmeticDefect
import Proof.«6_The_C_cycle».«64_Collective_reception».A12_13_RationalBudget
import Proof.«6_The_C_cycle».«64_Collective_reception».A12_02_BudgetA12
import Proof.«6_The_C_cycle».«64_Collective_reception».A12_12_SchurMirrorIdentity
import Proof.«6_The_C_cycle».«64_Collective_reception».A12_03_PrimeLineIntegral
import Proof.«6_The_C_cycle».«64_Collective_reception».A12_04_XiLogDerivative
import Proof.«6_The_C_cycle».«64_Collective_reception».A12_05_ZeroAvoidingHeights
import Proof.«6_The_C_cycle».«64_Collective_reception».A12_06_RectangleResidues
import Proof.«6_The_C_cycle».«64_Collective_reception».A12_07_ZeroSumLimit
import Proof.«6_The_C_cycle».«64_Collective_reception».A12_08_ReflectedContour
import Proof.«6_The_C_cycle».«64_Collective_reception».A12_09_DigammaIntegrability
import Proof.«6_The_C_cycle».«64_Collective_reception».A12_10_CriticalLineShift
import Proof.«6_The_C_cycle».«64_Collective_reception».A12_11_ZetaExplicitFormula
import Proof.«6_The_C_cycle».«64_Collective_reception».A12_14_SiteReturn

/-!
Conclusion 28 (A12) — SignedGluingBudget

Reading entry point: the result is reused, not copied.
Status: Signed block LDLᵀ elimination added and proved under a local budget.
Contract: κ-η²/a>0 and the bounds of the block LDLᵀ elimination give a finite certificate of the Site on every nonzero residue, with arbitrary signs.
Conditions: Coercivity of the old block, error, remainder, invertibility and positive budget; no universal positivity is assumed.
Limit: The budget is a local condition to be proved for each block of ζ. This result does not claim to produce it automatically.

This file checks the anchor below. The proof dependencies remain
those of the original result; importing a module does not prove an
additional implication.
-/

#check @Topimatic.TopimaticsDiagram.A12
