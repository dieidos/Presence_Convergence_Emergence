/- Principal attachment: T8; location: Proof.
Used by the 33 anchors: none (outside the closure of the 33 anchors).
Role: support of T8, attached to its link of the schema path; not a proved step of the path. -/
import Proof.«6_The_C_cycle».«61_Alicias_classes».T08_05_Fibre
import Proof.«5_The_P_cycle».«53_Returning_readings».T07_01_PrimeZeroIdentity
import Proof.«5_The_P_cycle».«52_Certified_window».T05_01_VerifiedCohomology
import Proof.«8_AF».AF_15_PairMomentCertificate
import Proof.«8_AF».AF_01_UniversalClosure
import Proof.«1_Framework».T01_11_EightForms
import Proof.«8_AF».AF_17_Topimatics
import Proof.«6_The_C_cycle».«61_Alicias_classes».T08_03_Orbits
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_14_SignedFamilies
import Proof.«7_The_E_cycle».«71_Presence».T13_02_PairMoments
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_13_PivotCertificate
import Proof.«1_Framework».T01_14_EmptyPalm
import Proof.«1_Framework».T01_02_ZetaSpectrum
import Proof.«6_The_C_cycle».«61_Alicias_classes».T08_07_HeartReturns
import Proof.«7_The_E_cycle».«71_Presence».A07_02_GlobalCount

/-! The route of counts and parity, with the MAND of the proof roots at the centre
(`AliciaHeart.mandDiagonal`: the return of an occurrence under the mirror, equal to 1 exactly when
the occurrence is fixed). No new idea: each statement joins two results already proved.

  * `window`: the occurrences whose height lies in `[A + L, B − L]`.

What this does not give: parity never separates an exchanged pair (a pair enters or leaves a
mirror-stable cell as a whole). The last step on a
pair asks for the receipt of a double cell (`AliciaHeart.tested_pair_for_formulation`), which no
statement here produces. Nothing here is an equivalence with the Riemann hypothesis.

Diagram: T7 and T13 (the count by the primes), T8 (the class of an occurrence), T5 (the verified
range). -/

noncomputable section

open Classical

namespace Topimatic.OddCount

open TopimaticsClosure RHIntegration MirrorTate PresenceLattice PresenceCount PresenceAlign

variable {ι : Type*}

/-! ### The verified range as a starting trace -/


/-! ### The block of a height window -/

/-- The occurrences whose height lies in `[A + L, B − L]`. -/
def window (Z : Spectrum ι) (A B L : ℝ) : Finset ι :=
  (heightBlock Z ⌈max |A + L| |B - L|⌉₊).filter fun i => thmA_Int Z A B L i


/-! ### Parity gives a fresh occurrence of MAND 1 (for ζ) -/


end Topimatic.OddCount

