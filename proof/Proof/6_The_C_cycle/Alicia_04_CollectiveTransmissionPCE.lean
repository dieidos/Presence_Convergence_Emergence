/- Principal attachment: T1; location: Proof.
Used by the 33 anchors: none (it reads anchors of Proof/8_AF/AF_17_Topimatics.lean in four roles).
One of the eight equivalent formulations of RH (T1, universal closure); imported by the link T01_16 of T1.
The four roles are reading roles, not four new theorems. -/
import Proof.«8_AF».AF_01_UniversalClosure
import Proof.«1_Framework».T01_14_EmptyPalm
import Proof.«1_Framework».T01_11_EightForms
import Proof.«8_AF».AF_17_Topimatics

/-! Entry 4: Spectral positivity.
Four reading roles, with reusable anchors. These aliases are not four new
theorems and do not assert implications between complete diagram nodes.
The equivalence below reuses the audited eight_forms theorem, with its parameters. -/
open Classical Topimatic Topimatic.RigidityFull Filter Topology
noncomputable section
namespace Topimatic.ProofEntries.SpectralPositivity
variable {ι : Type*}

abbrev Presence := @Topimatic.TopimaticsDiagram.T03
abbrev Convergence := @Topimatic.TopimaticsDiagram.A01
-- The role name `Emergence` belongs to the reading of this entry (four roles per entry). It points here
-- to the anchor T14, which is Convergence in the diagram: entry roles and diagram vertices are two
-- distinct organizations of reading; this alias does not rename T14.
abbrev Emergence := @Topimatic.TopimaticsDiagram.T14
abbrev Alicia := @Topimatic.TopimaticsDiagram.AF_obstruction

def Property (Z : Spectrum ι) (_S₀ : ℝ → ℝ) (_H S : ℝ) : Prop :=
  ∀ (cs : Finset ℝ) (a : ℝ → ℝ), 0 ≤ Q Z.γ (transl S cs a)

theorem rh_iff (Z : Spectrum ι) (S₀ : ℝ → ℝ) (H : ℝ) (hS₀ : ∀ c, 0 < S₀ c)
    (hbelow : ∀ i, |(Z.γ i).re| < H → (Z.γ i).im = 0) (S : ℝ) (hS : 0 < S) :
    RiemannHypothesis ↔ Property Z S₀ H S := by
  rcases EightForms.eight_forms Z S₀ H hS₀ hbelow S hS with
    ⟨⟨h1, h2⟩, h3, ⟨h4, h5, h6, h7, h7b, h7c⟩, h8⟩
  exact h4

end Topimatic.ProofEntries.SpectralPositivity
