/- Principal attachment: AF; location: Proof.
Used by the 33 anchors: A1, A10, A11, A12, A13, A14, A15, A16, A2, A3, A4, A5, A6, A7, A8, A9, AF, T1, T10, T11, T12, T13, T14, T15, T16, T2, T3, T4, T5, T6, T7, T8, T9. -/
import Proof.«8_AF».AF_05_CompositionContracts
import Proof.«8_AF».AF_15_PairMomentCertificate
import Proof.«8_AF».AF_16_CellReturn
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_22_TwoLevelsTheorem
import Proof.«8_AF».AF_04_ExternalClosure
import Proof.«5_The_P_cycle».«51_Barrier_for_upper_bounds».T04_01_PropositionN
import Proof.«7_The_E_cycle».«71_Presence».A07_02_GlobalCount
import Proof.«9_Conclusion».A08_01_TheoremS

/-!
Topimatics diagram: one reading entry point for the complete import closure.
T13 Presence -- T15 Alicia's Hand -- T14 Convergence. T16 receives Emergence:
Topimatics, dynamics of topoi, with the return reading at T1.
The sixteen slots reorder the existing 9+7 registry rows. No analytic
hypothesis is removed. Edges describe contracts to audit, not seventeen
proved implications. P, C, E cycles are incidence data, not operator laws.
T1/T16 below denote the arithmetic and spectral READINGS for the same test;
their equality is not an inverse algorithm between bare prime/zero counts.
-/
noncomputable section
namespace Topimatic.TopimaticsDiagram

/-- Reordered existing results; resource metadata is preserved verbatim.
Row `n` carries, as its `anchor` string, the name of the target of the `abbrev` of T`n` below
(short name in `Registry.results`, qualified name in `Registry.returnResults`). -/
def orderedResults : List Registry.Result :=
  [ (Registry.returnResults[6]),
    (Registry.returnResults[5]),
    (Registry.results[7]),
    (Registry.results[3]),
    (Registry.results[6]),
    (Registry.results[5]),
    (Registry.returnResults[0]),
    (Registry.returnResults[1]),
    (Registry.returnResults[2]),
    (Registry.returnResults[3]),
    (Registry.returnResults[4]),
    (Registry.results[4]),
    (Registry.results[0]),
    (Registry.results[1]),
    (Registry.results[8]),
    (Registry.results[2]) ]

def edges : List (Nat × Nat) :=
  [(2, 3), (2, 4), (4, 5), (4, 6), (5, 7), (6, 7), (7, 13), (7, 8), (8, 9), (8, 10), (9, 11), (10, 11), (13, 15), (15, 16), (15, 14), (11, 12), (12, 14)]

/-- T1: existing proof, with all its original parameters. -/
abbrev T01 := @RHIntegration.integrated_closure

/-- T2: existing proof, with all its original parameters. -/
abbrev T02 := @ReversibleTransmission.resumption_success

/-- T3: existing proof, with all its original parameters. -/
abbrev T03 := @RigidityFull.density_fixJ

/-- T4: existing proof, with all its original parameters. -/
abbrev T04 := @NPrimeExact.nPrime_S0W

/-- T5: existing proof, with all its original parameters. -/
abbrev T05 := @WindowAlign.window_of_certificate_at_H

/-- T6: existing proof, with all its original parameters. -/
abbrev T06 := @AlmostAllAlign.almost_all_centres_text

/-- T7: existing proof, with all its original parameters. -/
abbrev T07 := @MirrorPrimes.count_by_primes

/-- T8: existing proof, with all its original parameters. -/
abbrev T08 := @CohomologyTransmission.increment_with_defect

/-- T9: existing proof, with all its original parameters. -/
abbrev T09 := @CohomologyTransmission.maximal_increment_iff_positive_transmission

/-- T10: existing proof, with all its original parameters. -/
abbrev T10 := @ReversibleTransmission.received_maximal_growth

/-- T11: existing proof, with all its original parameters. -/
abbrev T11 := @ReversibleTransmission.blend_margin

/-- T12: existing proof, with all its original parameters. -/
abbrev T12 := @BandSchur.article_form_eigen

/-- T13: existing proof, with all its original parameters. -/
abbrev T13 := @PresenceCount.count_free

/-- T14: existing proof, with all its original parameters. -/
abbrev T14 := @ConvergenceFull.witness_multiplicity_asymptotic

/-- T15: existing proof, with all its original parameters. -/
abbrev T15 := @Registry.hand_two_levels

/-- T16: existing proof, with all its original parameters. -/
abbrev T16 := @Fine.theorem_W_fine

/-- Typed edge anchors. An anchor may certify only a restricted contract;
it is never an implication between the entire collections at its endpoints.
A2, A5 and A6 are boundary/obstruction anchors, not local-global proofs.
A3, A4, A9 and A10 point to the declaration proper to the edge, as cited in `edge_types[].reference`
of the diagram. -/
abbrev A01 := @ConvergenceReturn.convergence_covers_return
abbrev A02 := @TouchingTouched.contact_preserves_residual
abbrev A03 := @WindowAlign.W_signed_at_height
abbrev A04 := @AlmostAllAlign.inclusion_text
abbrev A05 := @WindowAlign.window_at_H_unbounded_empty
abbrev A06 := @TopimaticsContracts.eventual_positive_not_global
abbrev A07 := @PresenceAlign.smoothedDensity_by_primes_transl
abbrev A08 := @MirrorPrimes.fixed_eq_count_minus_index
abbrev A09 := @TopimaticsContracts.positive_transmission_composes
abbrev A10 := @PracticeBridge.positive_sound
abbrev A11 := @Transmission.transport_margin
abbrev A12 := @TopimaticsContracts.signed_budget_returns
abbrev A13 := @TopimaticsContracts.arithmetic_defect
abbrev A14 := @ConvergenceReturn.alicia_minus_covered
abbrev A15 := @BandSchur.rest_rowsum
abbrev A16 := @product_lemma

/-- AF has a proved success domain and an exact residual criterion.
Neither asserts success for every signed extension. -/
abbrev AF_cone := @SiteHandReturn.adaptive_emergence_success
abbrev AF_residual := @TopimaticsContracts.residual_replay_iff
abbrev AF_obstruction := @TopimaticsContracts.final_return_obstruction
abbrev AF_universal_iff := @RHIntegration.zeta_prover_iff_RH

/-- Finite moment outcome on AF for two distinct labels of a prescribed cell. -/
abbrev AF_moment_return := @AliciaHeart.same_height_recenter_alternative

def ordinaryEdges : List (Nat × Nat) := edges.filter (· != (15, 16))

theorem thirty_three_objects : orderedResults.length + ordinaryEdges.length + 1 = 33 := by decide

def adjacent (a b : Nat) : Bool := edges.contains (a,b) || edges.contains (b,a)
def closedWalk (xs : List Nat) : Bool :=
  (xs.zip (xs.drop 1)).all (fun e => adjacent e.1 e.2)

theorem cycle_P : closedWalk [4,5,7,6,4] = true := by decide

theorem cycle_C : closedWalk [8,9,11,10,8] = true := by decide

theorem cycle_E : closedWalk [7,13,15,14,12,11,9,8,7] = true := by decide

theorem T1_is_isolated : edges.all (fun e => e.1 != 1 && e.2 != 1) = true := by decide

/-- Arithmetic reading: prime powers, archimedean term and poles. -/
def arithmeticReading (S : ℝ) (cs : Finset ℝ) (a : ℝ → ℝ) : ℝ :=
  MirrorPrimes.primeSmoothedDensity S cs a

/-- Spectral reading of exactly the same Gaussian combination. -/
def spectralReading (S : ℝ) (cs : Finset ℝ) (a : ℝ → ℝ) : ℝ :=
  Q ZetaSpectrum.spectrum.γ (transl S cs a)

/-- T1 to T16: explicit formula, specialized to zeta without an EF premise. -/
theorem primes_to_zeros (S : ℝ) (hS : 0 < S) (cs : Finset ℝ) (a : ℝ → ℝ) :
    arithmeticReading S cs a = spectralReading S cs a := by
  exact (PresenceAlign.smoothedDensity_by_primes_transl ZetaSpectrum.spectrum
    EF8.explicitFormula_zeta S hS cs a).symm

/-- T16 to T1: reverse reading of the same identity, not bare-count inversion. -/
theorem zeros_to_primes (S : ℝ) (hS : 0 < S) (cs : Finset ℝ) (a : ℝ → ℝ) :
    spectralReading S cs a = arithmeticReading S cs a :=
  (primes_to_zeros S hS cs a).symm

open RigidityFull ConvergenceReturn

end Topimatic.TopimaticsDiagram
