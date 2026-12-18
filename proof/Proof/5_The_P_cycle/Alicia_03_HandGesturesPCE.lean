/- Principal attachment: T1; location: Proof.
Used by the 33 anchors: none (it reads anchors of Proof/8_AF/AF_17_Topimatics.lean in four roles).
One of the eight equivalent formulations of RH (T1, universal closure); imported by the link T01_16 of T1.
The four roles are reading roles, not four new theorems. -/
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_14_SignedFamilies
import Proof.«8_AF».AF_01_UniversalClosure
import Proof.«7_The_E_cycle».«71_Presence».T13_02_PairMoments
import Proof.«1_Framework».T01_11_EightForms
import Proof.«8_AF».AF_17_Topimatics
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_13_PivotCertificate
import Proof.«7_The_E_cycle».«71_Presence».A07_02_GlobalCount

/-! Entry 3: Hand closed at every notch.
Four reading roles, with reusable anchors. These aliases are not four new
theorems and do not assert implications between complete diagram nodes.
The equivalence below reuses the audited eight_forms theorem, with its parameters. -/
open Classical Topimatic Topimatic.RigidityFull Filter Topology
noncomputable section
namespace Topimatic.ProofEntries.ClosedHand
variable {ι : Type*}

abbrev Presence := @Topimatic.TopimaticsDiagram.T13
abbrev Convergence := @Topimatic.TopimaticsDiagram.A16
abbrev Emergence := @Topimatic.TopimaticsDiagram.T16
abbrev Alicia := @Topimatic.TopimaticsDiagram.T15

def Property (Z : Spectrum ι) (S₀ : ℝ → ℝ) (H _S : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → HandClosedAt Z.γ S₀ H δ

theorem rh_iff (Z : Spectrum ι) (S₀ : ℝ → ℝ) (H : ℝ) (hS₀ : ∀ c, 0 < S₀ c)
    (hbelow : ∀ i, |(Z.γ i).re| < H → (Z.γ i).im = 0) (S : ℝ) (hS : 0 < S) :
    RiemannHypothesis ↔ Property Z S₀ H S := by
  rcases EightForms.eight_forms Z S₀ H hS₀ hbelow S hS with
    ⟨⟨h1, h2⟩, h3, ⟨h4, h5, h6, h7, h7b, h7c⟩, h8⟩
  exact h3

/- Three gestures of the Hand (grasp, press, measure) and two operations of the heart,
with the original hypotheses. -/
abbrev grasp := @Topimatic.HandClauses.clause_a
abbrev press := @Topimatic.HandClauses.void_global_max
abbrev measure := @Topimatic.TwoLevels.prime_side_difference
abbrev heart_releases_and_retains := @Topimatic.ReversibleTransmission.heart_releases_and_retains
abbrev heart_calls_external := @Topimatic.ReversibleTransmission.heart_calls_external

end Topimatic.ProofEntries.ClosedHand
