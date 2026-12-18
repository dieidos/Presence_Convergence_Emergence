/- Principal attachment: T1; location: Proof.
Used by the 33 anchors: T1. -/
import Proof.«1_Framework».T01_05_NormBound
import Proof.«1_Framework».T01_02_ZetaSpectrum
import Proof.«4_Entry_before_P».«42_Density_and_rigidity».T03_01_OneWidthDensity

/-!
Audit of the Hand of Alicia.

The uniform-gap criterion below is a short corollary of the project's existing
rigidity theorem. It does NOT establish the gap, nor RH, nor any novelty claim.
The finite-dimensional examples test logical shortcuts. The final example
uses the actual Gaussian product prefactor and a positive midpoint profile,
but this profile is NOT asserted to come from zeta.
-/

noncomputable section

open Topimatic

namespace Topimatic.AliciaAudit

variable {ι : Type*}

/-- Any lower bound strictly above -1, uniform over ALL combinations at a fixed
width and relative to the spectral norm squared, forces RH. -/
theorem rh_of_uniform_lower_gap (Z : Spectrum ι) (S : ℝ) (hS : 0 < S)
    (α : ℝ) (hα : -1 < α)
    (hbound : ∀ (cs : Finset ℝ) (a : ℝ → ℝ),
      α * (∑' i, ‖transl S cs a (Z.γ i)‖ ^ 2) ≤ Q Z.γ (transl S cs a)) :
    RiemannHypothesis := by
  by_contra hRH
  have hoff : ¬ Pure Z.γ := fun hp => hRH (RH_of_pure Z hp)
  obtain ⟨cs, a, _, hn, hq⟩ :=
    form_neg_one_of_not_pure Z (zeroCount Z) hoff S hS ((α + 1) / 2) (by linarith)
  have hb := hbound cs a
  have hpos := mul_pos (show 0 < (α + 1) / 2 by linarith) hn
  nlinarith

/-- Exact equivalence, with a uniform epsilon independent of centres,
coefficients and family size. The norm remains a ZERO-side quantity. -/
theorem rh_iff_uniform_lower_gap (Z : Spectrum ι) (S : ℝ) (hS : 0 < S) :
    RiemannHypothesis ↔ ∃ ε : ℝ, 0 < ε ∧
      ∀ (cs : Finset ℝ) (a : ℝ → ℝ),
        (-1 + ε) * (∑' i, ‖transl S cs a (Z.γ i)‖ ^ 2) ≤ Q Z.γ (transl S cs a) := by
  constructor
  · intro hRH
    refine ⟨1, one_pos, ?_⟩
    intro cs a
    rw [form_eq_of_pure Z.γ (pure_of_RH Z hRH) S cs a]
    simp only [neg_add_cancel, zero_mul]
    exact tsum_nonneg fun i => sq_nonneg _
  · rintro ⟨ε, hε, hb⟩
    exact rh_of_uniform_lower_gap Z S hS (-1 + ε) (by linarith) hb













end Topimatic.AliciaAudit

