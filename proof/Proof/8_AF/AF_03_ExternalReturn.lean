/- Principal attachment: AF; location: Proof.
Used by the 33 anchors: T1 (`integrated_closure`).
The closure of AF (`zeta_prover_iff_RH` and the height blocks) is in AF_04_ExternalClosure.lean. -/
import Proof.«1_Framework».T01_14_EmptyPalm
import Proof.«4_Entry_before_P».«41_Resuming_the_return».A02_01_SiteUpdate
import Proof.«6_The_C_cycle».«64_Collective_reception».A12_14_SiteReturn
import Proof.«5_The_P_cycle».«53_Returning_readings».T07_03_PowerClosure
import Proof.«5_The_P_cycle».«51_Barrier_for_upper_bounds».T04_02_PrimeAlignment
import Proof.«1_Framework».T01_13_OffLineCountermodel
import Proof.«5_The_P_cycle».«51_Barrier_for_upper_bounds».T04_09_ExactNotch
import Proof.«6_The_C_cycle».«64_Collective_reception».A10_01_ReplayCases
import Proof.«6_The_C_cycle».«64_Collective_reception».A12_13_RationalBudget
import Proof.«2_Emergence».T16_14_AllLargeWidths
import Proof.«2_Emergence».T16_16_WidthOneBound
import Proof.«5_The_P_cycle».«52_Certified_window».T05_06_PublishedHypotheses

/-!
One entry point for the project's modules (through imports).
Import coverage is not a claim that every lemma is a premise of one proof.
The theorem below integrates the actual universal conclusions, keeping the
existence of a successful external prover as a proposition, not an axiom.
The sixteen diagram slots (TopimaticsDiagram) include identities, finite
certificates and conditional criteria, not automatic implications to RH.
-/
noncomputable section
open Filter Topology
namespace Topimatic.RHIntegration
open Classical CohomologyTransmission ReversibleTransmission TopimaticsClosure

variable {ι : Type*}

/-- External proposals for every finite stable block, faithful to that block,
with a strictly positive limiting margin. This does not specify an algorithm
from primes. Its existence is precisely the unresolved universal obligation. -/
def ExternalProver (Z : Spectrum ι) : Prop :=
  ∀ (F : Finset ι) (hF : ∀ i ∈ F, MirrorTate.mirrorInv Z i ∈ F),
    ∃ (p : ℕ → MirrorProposal (MirrorTate.mirOn Z F hF)) (L : ℝ),
      0 < L ∧ Tendsto (fun n => (p n).margin) atTop (𝓝 L)

/-- The external-return condition is exactly as strong as RH. The reverse
direction constructs constant spectral proposals under RH; it is not an
unconditional arithmetic prover. -/
theorem external_prover_iff_RH (Z : Spectrum ι) :
    ExternalProver Z ↔ RiemannHypothesis := by
  constructor
  · exact rh_of_external_convergence Z
  · intro h F hF
    let σ := MirrorTate.mirOn Z F hF
    have hf : ∀ i, σ i = i :=
      (transmitsMirror_iff_fixed σ (MirrorTate.mirOn_inv Z F hF)).mp
        ((rh_iff_positive_cohomology Z).mp h F hF)
    refine ⟨fun _ => canonicalProposal σ hf, 2, by norm_num, ?_⟩
    simpa only [MirrorProposal.margin, canonicalProposal, add_self_div_two,
      show (1 : ℝ) + 1 - 0 = 2 by norm_num] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (𝓝 2))


/-- Integrated universal contract: the Main, cohomology, positive transmission,
Schur pivots, Alicia's gap, exhaustive response, external proposals and the
prime-side reading agree. Neither side is asserted unconditionally. -/
theorem integrated_closure (Z : Spectrum ι) (S : ℝ) (hS : 0 < S) :
    RiemannHypothesis ↔
      ImplicationIII Z.γ ∧
      Palindrome.Full Z ∧
      Palindrome.PositiveMemory Z ∧
      Palindrome.Extensions Z S ∧
      Palindrome.Gap Z S ∧
      HeartEqualsHeart (MirrorTate.mirrorInv Z) ∧
      ExternalProver Z ∧
      (∀ (cs : Finset ℝ) (a : ℝ → ℝ),
        0 ≤ MirrorPrimes.primeSmoothedDensity S cs a) ∧
      (∀ (cs : Finset ℝ) (a : ℝ → ℝ),
        Q Z.γ (transl S cs a) = ∑' i, ‖transl S cs a (Z.γ i)‖^2) := by
  constructor
  · intro h
    obtain ⟨hm, hf, ht, he, hg⟩ := (Palindrome.palindrome_closure Z S hS).mp h
    have hc := (heart_eq_heart_iff_RH Z).mpr h
    exact ⟨hm, hf, ht, he, hg, hc, (external_prover_iff_RH Z).mpr h,
      (PrimeConjecture.rh_iff_primeSmoothedDensity_nonneg Z S hS).mp h,
      (closure_iff_grasp_equals_bless Z S hS).mp hc⟩
  · intro h
    exact (heart_eq_heart_iff_RH Z).mp h.2.2.2.2.2.1

end Topimatic.RHIntegration

