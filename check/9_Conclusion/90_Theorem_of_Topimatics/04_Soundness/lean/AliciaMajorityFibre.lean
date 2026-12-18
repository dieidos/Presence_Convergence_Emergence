import Proof.«6_The_C_cycle».«61_Alicias_classes».T08_04_Occurrences

namespace Topimatic.OccurrenceOrder

open MirrorTate AliciaHeart
private abbrev FibrePoint := {s : ℂ // ZetaSpectrum.IsNT s}
local notation "Z" => ZetaSpectrum.spectrum
local notation "σ" => mirrorInv Z

/-- This finite set uses the analytic zero and its order as mathematical inputs. -/
noncomputable def namedFibre (z : FibrePoint) : Finset ZetaSpectrum.Idx := by
  classical
  exact Finset.univ.image (fun k : Fin (analyticOrderAt riemannZeta z.val).toNat =>
    (⟨z, k⟩ : ZetaSpectrum.Idx))

theorem mem_namedFibre (z : FibrePoint) (j : ZetaSpectrum.Idx) :
    j ∈ namedFibre z ↔ j.1.val = z.val := by
  classical
  constructor
  · intro h
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp h
    rfl
  · rcases j with ⟨w, k⟩
    intro eq
    have same : w = z := Subtype.ext eq
    subst w
    exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩

/-- A local equivalence for the *requested* copy. A majority certificate may also
contain other points. Existence here does not compute a prime-side receipt. -/
theorem fixed_iff_majority_cell (i : ZetaSpectrum.Idx) :
    σ i = i ↔ ∃ F : Finset ZetaSpectrum.Idx, TopimaticsClosure.Stable σ F ∧
      (∀ j : ZetaSpectrum.Idx, j.1.val = i.1.val → j ∈ F) ∧
      F.card < 2 * (analyticOrderAt riemannZeta i.1.val).toNat := by
  classical
  constructor
  · intro hi
    let F := namedFibre i.1
    have exactCell := mem_namedFibre i.1
    have count : F.card = (analyticOrderAt riemannZeta i.1.val).toNat := by
      dsimp [F, namedFibre]
      rw [Finset.card_image_of_injective]
      · simp
      · intro k l eq
        exact Fin.ext (congrArg (fun j : ZetaSpectrum.Idx => j.2.val) eq)
    have pos := i.1.property.order_pos
    refine ⟨F, ?_, fun j hj => (exactCell j).mpr hj, by omega⟩
    intro j hj
    have hp := (exactCell j).mp hj
    have same : ZetaSpectrum.spectrum.γ j = ZetaSpectrum.spectrum.γ i := by
      change -Complex.I * (j.1.val - 1/2) = -Complex.I * (i.1.val - 1/2)
      rw [hp]
    have fixed := (mirrorInv_fixed_iff Z j).mpr (by rw [same]; exact (mirrorInv_fixed_iff Z i).mp hi)
    simpa [fixed] using hj
  · rintro ⟨F, stable, covers, bound⟩
    have h := mand_return_of_order_count stable i covers bound
    by_contra moved
    simp [mandDiagonal_eq, moved] at h

theorem rh_iff_every_copy_has_majority_cell :
    RiemannHypothesis ↔ ∀ i : ZetaSpectrum.Idx, ∃ F : Finset ZetaSpectrum.Idx,
      TopimaticsClosure.Stable σ F ∧
      (∀ j : ZetaSpectrum.Idx, j.1.val = i.1.val → j ∈ F) ∧
      F.card < 2 * (analyticOrderAt riemannZeta i.1.val).toNat := by
  classical
  rw [← TopimaticsClosure.heart_eq_heart_iff_RH Z,
      TopimaticsClosure.closure_iff_fixed σ (mirrorInv_inv Z)]
  exact forall_congr' fixed_iff_majority_cell

#print axioms rh_iff_every_copy_has_majority_cell
end Topimatic.OccurrenceOrder
