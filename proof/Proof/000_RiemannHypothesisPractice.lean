/- The root of the proof: one single pass over the Topimatics diagram.
Principal attachment: T1; location: Proof. The pass starts at T1 and, after AF, returns by the reading T16 -> T1.
This pass is the practice of the Riemann hypothesis, not its proof: it lists, in order, the steps of
the pass over the diagram of Proof/8_AF/AF_17_Topimatics.lean (`path`) and imports the eight Parts
Proof/001-008; no step is claimed to imply another, and RH is not asserted.
It opens with the two readings of the smoothed density, runs the Parts 001-008, crosses AF and ends with the return reading.
Order: T1 -> T16 (count of the primes, `primes_to_zeros`), T16 -> T1 (count of the zeros,
`zeros_to_primes`); T2 resumes this return (T1 has no edge); T2 -- T3 (A1), T2 -- T4 (A2, thematic);
cycle P = T4, T5, T7, T6; T7 -- T8 (A8); cycle C = T8, T9, T11, T10; cycle E read in full,
T7, T13, T15, T14, T12, T11, T9, T8, T7, the vertices already seen being read again through A15,
A11, A9, A8; AF from T15 to T16; then the return reading of the cartouche, T16 -> T1 -> P -> C -> E
(`zeros_to_primes`, then P, C, E again in the Parts 002-007): the practice does not stop. The cycles P, C, E are the path; the poles Presence T13 and
Convergence T14 are reached along E (A7, A14), held by the Hand T15, and Emergence T16 by AF.
Edges are adjacencies without direction; only AF keeps its sense. A2 is a thematic link, A5 and A6
are boundaries, AF is an open criterion.
The import check of the whole proof is `lake build` (see the README at the root of the deposit). -/
import Proof.«4_Entry_before_P».«001_Entry_ResumptionRigidity»
import Proof.«5_The_P_cycle».«002_CycleP_BarrierWindow»
import Proof.«5_The_P_cycle».«003_CycleP_ReadingsCentres»
import Proof.«6_The_C_cycle».«004_CycleC_ClassesTransmission»
import Proof.«6_The_C_cycle».«005_CycleC_MarginReception»
import Proof.«7_The_E_cycle».«006_CycleE_PresenceHand»
import Proof.«7_The_E_cycle».«007_CycleE_ConvergenceSquares»
import Proof.«9_Conclusion».«008_Topimatics»
import Proof.«8_AF».AF_24_EngineReceipts
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_25_AliciaBinaryConverse
import Proof.«8_AF».AF_23_FinalLink
import Proof.«5_The_P_cycle».«51_Barrier_for_upper_bounds».T04_01_PropositionN
import Proof.«7_The_E_cycle».«71_Presence».A07_02_GlobalCount
import Proof.«9_Conclusion».A08_01_TheoremS

namespace Topimatic.RiemannHypothesisPractice
open TopimaticsDiagram

/-- Status of an edge, as in `edge_types[].status` of the diagram of the article. Data, not a proof. -/
inductive Kind
  | proved | conditional | thematic | boundary | openCriterion
  deriving DecidableEq, Repr

/-- Segments of the path, in order. -/
inductive Segment
  | readings | entry | cycleP | passage | cycleC | cycleE | final
  deriving DecidableEq, Repr

/-- A vertex, an edge of the diagram (unit 1-16 = A1-A16, unit 17 = AF), or one of the two
readings of the smoothed density (T1 -> T16, T16 -> T1), which are not edges. An edge relates its two
vertices without direction (an adjacency); only AF keeps its sense, from T15 to T16. -/
inductive Step
  | vertex (seg : Segment) (n : Nat)
  | edge (seg : Segment) (unit a b : Nat) (kind : Kind)
  | reading (seg : Segment) (a b : Nat)
  deriving DecidableEq, Repr

/-- The path, step by step. -/
def path : List Step :=
  [ .vertex .readings 1,
    .reading .readings 1 16,
    .vertex .readings 16,
    .reading .readings 16 1,
    .vertex .readings 1,
    .vertex .entry 2,
    .edge .entry 1 2 3 .proved,
    .vertex .entry 3,
    .edge .entry 2 2 4 .thematic,
    .vertex .cycleP 4,
    .edge .cycleP 3 4 5 .conditional,
    .vertex .cycleP 5,
    .edge .cycleP 5 5 7 .boundary,
    .vertex .cycleP 7,
    .edge .cycleP 6 7 6 .boundary,
    .vertex .cycleP 6,
    .edge .cycleP 4 6 4 .conditional,
    .vertex .cycleP 4,
    .vertex .passage 7,
    .edge .passage 8 7 8 .proved,
    .vertex .cycleC 8,
    .edge .cycleC 9 8 9 .proved,
    .vertex .cycleC 9,
    .edge .cycleC 11 9 11 .conditional,
    .vertex .cycleC 11,
    .edge .cycleC 12 11 10 .conditional,
    .vertex .cycleC 10,
    .edge .cycleC 10 10 8 .conditional,
    .vertex .cycleC 8,
    .vertex .cycleE 7,
    .edge .cycleE 7 7 13 .proved,
    .vertex .cycleE 13,
    .edge .cycleE 13 13 15 .proved,
    .vertex .cycleE 15,
    .edge .cycleE 14 15 14 .proved,
    .vertex .cycleE 14,
    .edge .cycleE 16 14 12 .proved,
    .vertex .cycleE 12,
    .edge .cycleE 15 12 11 .conditional,
    .vertex .cycleE 11,
    .edge .cycleE 11 11 9 .conditional,
    .vertex .cycleE 9,
    .edge .cycleE 9 9 8 .proved,
    .vertex .cycleE 8,
    .edge .cycleE 8 8 7 .proved,
    .vertex .cycleE 7,
    .vertex .final 15,
    .edge .final 17 15 16 .openCriterion,
    .vertex .final 16,
    .reading .final 16 1,
    .vertex .final 1 ]

def segVertices (s : Segment) : List Nat :=
  path.filterMap fun
    | .vertex s' n => if s' = s then some n else none
    | _ => none

def segPairs (s : Segment) : List (Nat × Nat) :=
  path.filterMap fun
    | .edge s' _ a b _ => if s' = s then some (a, b) else none
    | _ => none

/-- The three cycles of the path are those of the diagram, edge by edge. -/
theorem path_cycle_P : segVertices .cycleP = [4, 5, 7, 6, 4] ∧
    segPairs .cycleP = (segVertices .cycleP).zip ((segVertices .cycleP).drop 1) := by decide
theorem path_cycle_C : segVertices .cycleC = [8, 9, 11, 10, 8] ∧
    segPairs .cycleC = (segVertices .cycleC).zip ((segVertices .cycleC).drop 1) := by decide
theorem path_cycle_E : segVertices .cycleE = [7, 13, 15, 14, 12, 11, 9, 8, 7] ∧
    segPairs .cycleE = (segVertices .cycleE).zip ((segVertices .cycleE).drop 1) := by decide

/- The theorem of receipts `rh_of_engine_receipts` is in `Proof/8_AF/AF_24_EngineReceipts.lean`, imported
above, so that the verifiers and the converse are in the import cone of this root. -/


end Topimatic.RiemannHypothesisPractice

/-! ## Scholia
Kept compiled with their status; they are not steps of the path and no step depends on them.
Scholia of T8: Proof/6_The_C_cycle/61_Alicias_classes/T08_08_OddCount (counter-test and reading: parity, MAND).
Scholia of T15: Proof/7_The_E_cycle/72_Alicias_Hand/T15_14_SignedFamilies (estimate: signed families near an axis).
Scholia of T16: Proof/2_Emergence/T16_32_ConeTension (criterion: tension of the cone on two rays).
Scholia of AF: Proof/8_AF/AF_18_EighteenForms (reading: the eighteen forms; E read in full is T18),
Proof/8_AF/AF_07_TightLink (estimate: the link of the tight case). -/

#check @Topimatic.TopimaticsDiagram.thirty_three_objects
