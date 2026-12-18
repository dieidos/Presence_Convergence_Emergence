/- Principal attachment: T1; location: Proof.
Used by the 33 anchors: T1.
It serves only the T1 anchor `integrated_closure`. -/
import Proof.«6_The_C_cycle».«61_Alicias_classes».T08_02_Transmission
import Proof.«6_The_C_cycle».«64_Collective_reception».T10_01_SchurBudget
import Proof.«5_The_P_cycle».«53_Returning_readings».T07_24_VerdictSoundness
import Proof.«1_Framework».T01_11_EightForms
import Proof.«1_Framework».T01_08_Registry

/-! A common checked entry point for the return P-C-E. This assembles established
equivalences; it neither constructs prime-side cohomology nor proves RH.
The operational symmetry of the practice is not asserted to be an inverse or a cube of maps. -/
noncomputable section
namespace Topimatic.Palindrome
open Classical
variable {ι : Type*}

def Full (Z : Spectrum ι) : Prop :=
  ∀ (F : Finset ι) (hF : ∀ i ∈ F, MirrorTate.mirrorInv Z i ∈ F),
    Nat.card (MirrorTate.H0 (MirrorTate.mirOn Z F hF)) = 2^Nat.card F

def PositiveMemory (Z : Spectrum ι) : Prop :=
  ∀ (F : Finset ι) (hF : ∀ i ∈ F, MirrorTate.mirrorInv Z i ∈ F),
    CohomologyTransmission.TransmitsMirror (MirrorTate.mirOn Z F hF)

def Extensions (Z : Spectrum ι) (S : ℝ) : Prop :=
  ∀ (n : ℕ) (c : ℕ → ℝ), Set.InjOn c (Set.Iio n) →
    BandSchur.PivotsPos (NewPivots.Bw Z S c) (List.range n)

def Gap (Z : Spectrum ι) (S : ℝ) : Prop :=
  ∃ ε : ℝ, 0<ε ∧ ∀ (cs : Finset ℝ) (a : ℝ → ℝ),
    (-1+ε)*(∑' i, ‖transl S cs a (Z.γ i)‖^2) ≤ Q Z.γ (transl S cs a)

/-- Final gluing: all universal readings agree. Existence remains open. -/
theorem palindrome_closure (Z : Spectrum ι) (S : ℝ) (hS : 0<S) :
    RiemannHypothesis ↔
      ImplicationIII Z.γ ∧ Full Z ∧ PositiveMemory Z ∧ Extensions Z S ∧ Gap Z S := by
  constructor
  · intro h
    exact ⟨(implicationIII_iff_RH Z).mpr h,
      (MirrorTate.rh_iff_tate_full Z).mp h,
      (CohomologyTransmission.rh_iff_positive_cohomology Z).mp h,
      (NewPivots.rh_iff_new_pivots Z S hS).mp h,
      (AliciaAudit.rh_iff_uniform_lower_gap Z S hS).mp h⟩
  · intro h
    exact (implicationIII_iff_RH Z).mp h.1

/-- A uniformly certified model would close the whole palindrome. The two
uniform estimates are inputs of this statement. -/
theorem closure_of_uniform_model (Z : Spectrum ι) (S : ℝ) (hS : 0<S)
    (model : Finset ℝ → (ℝ → ℝ) → ℝ) (μ ε : ℝ) (hgap : -1<μ-ε)
    (hm : ∀ cs a, μ*(∑' i, ‖transl S cs a (Z.γ i)‖^2) ≤ model cs a)
    (he : ∀ cs a, |Q Z.γ (transl S cs a)-model cs a| ≤
      ε*(∑' i, ‖transl S cs a (Z.γ i)‖^2)) :
    ImplicationIII Z.γ ∧ Full Z ∧ PositiveMemory Z ∧ Extensions Z S ∧ Gap Z S := by
  exact (palindrome_closure Z S hS).mp
    (Transmission.rh_of_model_error Z S hS model μ ε hgap hm he)

end Topimatic.Palindrome
