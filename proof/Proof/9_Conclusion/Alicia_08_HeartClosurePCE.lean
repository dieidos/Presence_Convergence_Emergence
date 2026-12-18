/- Principal attachment: T1; location: Proof.
Used by the 33 anchors: none (it reads anchors of Proof/8_AF/AF_17_Topimatics.lean in four roles).
One of the eight equivalent formulations of RH (T1, universal closure); imported by the link T01_16 of T1.
The four roles are reading roles, not four new theorems. -/
import Proof.«8_AF».AF_01_UniversalClosure
import Proof.«1_Framework».T01_11_EightForms
import Proof.«8_AF».AF_17_Topimatics

/-! Entry 8: Exact equality at the mirror.
Four reading roles, with reusable anchors. These aliases are not four new
theorems and do not assert implications between complete diagram nodes.
The equivalence below reuses the audited eight_forms theorem, with its parameters. -/
open Classical Topimatic Topimatic.RigidityFull Filter Topology
noncomputable section
namespace Topimatic.ProofEntries.ExactMirror
variable {ι : Type*}

abbrev Presence := @Topimatic.TopimaticsDiagram.A13
abbrev Convergence := @Topimatic.TopimaticsDiagram.A14
abbrev Emergence := @Topimatic.TopimaticsDiagram.A09
abbrev Alicia := @Topimatic.TopimaticsDiagram.AF_universal_iff

def Property (Z : Spectrum ι) (_S₀ : ℝ → ℝ) (_H S : ℝ) : Prop :=
  ∀ (cs : Finset ℝ) (a : ℝ → ℝ), Q Z.γ (transl S cs a) = ∑' i, ‖transl S cs a (Z.γ i)‖ ^ 2

theorem rh_iff (Z : Spectrum ι) (S₀ : ℝ → ℝ) (H : ℝ) (hS₀ : ∀ c, 0 < S₀ c)
    (hbelow : ∀ i, |(Z.γ i).re| < H → (Z.γ i).im = 0) (S : ℝ) (hS : 0 < S) :
    RiemannHypothesis ↔ Property Z S₀ H S := by
  rcases EightForms.eight_forms Z S₀ H hS₀ hbelow S hS with
    ⟨⟨h1, h2⟩, h3, ⟨h4, h5, h6, h7, h7b, h7c⟩, h8⟩
  exact h8

/-- ❤ = ♡ is the same universal property as this eighth formulation. -/
theorem heart_iff_property [DecidableEq ι] (Z : Spectrum ι) (S₀ : ℝ → ℝ)
    (H S : ℝ) (hS : 0 < S) :
    TopimaticsClosure.HeartEqualsHeart (MirrorTate.mirrorInv Z) ↔ Property Z S₀ H S :=
  TopimaticsClosure.closure_iff_grasp_equals_bless Z S hS

/-- For the zeta spectrum this entry can be read entirely in terms of double cells. -/
theorem zeta_iff_double_cell_receipts (S₀ : ℝ → ℝ) (H S : ℝ) (hS : 0 < S) :
    Property ZetaSpectrum.spectrum S₀ H S ↔ AliciaHeart.DoubleCellReceipts :=
  (heart_iff_property ZetaSpectrum.spectrum S₀ H S hS).symm.trans
    (AliciaHeart.zeta_closure_iff_RH.trans AliciaHeart.rh_iff_small_receipts_on_double_cells)

end Topimatic.ProofEntries.ExactMirror
