/- Principal attachment: T1; location: Proof.
Used by the 33 anchors: none (it reads anchors of Proof/8_AF/AF_17_Topimatics.lean in four roles).
One of the eight equivalent formulations of RH (T1, universal closure); imported by the link T01_16 of T1.
The four roles are reading roles, not four new theorems. -/
import Proof.«8_AF».AF_01_UniversalClosure
import Proof.«6_The_C_cycle».«61_Alicias_classes».T08_03_Orbits
import Proof.«1_Framework».T01_11_EightForms
import Proof.«8_AF».AF_17_Topimatics
import Proof.«6_The_C_cycle».«61_Alicias_classes».T08_10_FibreReceipts

/-! Entry 2: Maximal cohomology.
Four reading roles, with reusable anchors. These aliases are not four new
theorems and do not assert implications between complete diagram nodes.
The equivalence below reuses the audited eight_forms theorem, with its parameters. -/
open Classical Topimatic Topimatic.RigidityFull Filter Topology
noncomputable section
namespace Topimatic.ProofEntries.FullCohomology
variable {ι : Type*}

abbrev Presence := @Topimatic.TopimaticsDiagram.T08
abbrev Convergence := @Topimatic.TopimaticsDiagram.A14
abbrev Emergence := @Topimatic.TopimaticsDiagram.A09
abbrev Alicia := @Topimatic.TopimaticsDiagram.T15

def Property (Z : Spectrum ι) (_S₀ : ℝ → ℝ) (_H _S : ℝ) : Prop :=
  ∀ (F : Finset ι) (hF : ∀ i ∈ F, MirrorTate.mirrorInv Z i ∈ F), Nat.card (MirrorTate.H0 (MirrorTate.mirOn Z F hF)) = 2 ^ Nat.card F

theorem rh_iff (Z : Spectrum ι) (S₀ : ℝ → ℝ) (H : ℝ) (hS₀ : ∀ c, 0 < S₀ c)
    (hbelow : ∀ i, |(Z.γ i).re| < H → (Z.γ i).im = 0) (S : ℝ) (hS : 0 < S) :
    RiemannHypothesis ↔ Property Z S₀ H S := by
  rcases EightForms.eight_forms Z S₀ H hS₀ hbelow S hS with
    ⟨⟨h1, h2⟩, h3, ⟨h4, h5, h6, h7, h7b, h7c⟩, h8⟩
  exact h2

end Topimatic.ProofEntries.FullCohomology

