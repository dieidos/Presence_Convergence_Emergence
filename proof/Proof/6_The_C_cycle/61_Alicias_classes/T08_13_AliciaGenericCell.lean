/- Principal attachment: T8; location: Proof.
From counts to fixity, for any stable block and any cuts. No constant of a particular
verification rectangle appears here: the mirror preserves heights, so a part cut out by heights is stable,
and a stable part holding at most one occurrence holds a fixed one.
Not imported by the path; first step (G1) of the generic verifier. -/
import Proof.«6_The_C_cycle».«61_Alicias_classes».T08_11_Blessing

namespace Topimatic.AliciaGenericCell
open MirrorTate TopimaticsClosure

private noncomputable abbrev Z := ZetaSpectrum.spectrum
local notation "σ" => mirrorInv ZetaSpectrum.spectrum


/-- A part of a stable block cut out by a mirror-invariant property is fixed pointwise as
soon as it holds at most one occurrence. -/
theorem fixed_of_thin_part (C : Finset ZetaSpectrum.Idx) (stable : Stable σ C)
    (P : ZetaSpectrum.Idx → Prop) [DecidablePred P] (kept : ∀ i, P (σ i) ↔ P i)
    (thin : (C.filter P).card ≤ 1) : ∀ i ∈ C.filter P, σ i = i := by
  intro i hi
  obtain ⟨hC, hP⟩ := Finset.mem_filter.mp hi
  have mirrored : σ i ∈ C.filter P := Finset.mem_filter.mpr ⟨stable i hC, (kept i).mpr hP⟩
  exact Finset.card_le_one.mp thin _ mirrored _ hi

/-- The mirror preserves the height of an occurrence. -/
theorem height_kept (i : ZetaSpectrum.Idx) : (Z.γ (σ i)).re = (Z.γ i).re := by
  simp [mirrorInv_spec]

/-- Occurrences of a block whose height lies in `[a, b)`. -/
noncomputable def slice (C : Finset ZetaSpectrum.Idx) (a b : ℝ) : Finset ZetaSpectrum.Idx :=
  open Classical in C.filter (fun i => a ≤ (Z.γ i).re ∧ (Z.γ i).re < b)

/-- A horizontal slice of a stable block with at most one occurrence is fixed. -/
theorem slice_fixed (C : Finset ZetaSpectrum.Idx) (stable : Stable σ C) (a b : ℝ)
    (thin : (slice C a b).card ≤ 1) : ∀ i ∈ slice C a b, σ i = i := by
  classical
  exact fixed_of_thin_part C stable _ (fun i => by rw [height_kept]) thin

/-- If horizontal slices, each with at most one occurrence, cover a stable block, the block
is blessed. The cuts are arbitrary real heights. -/
theorem blessed_of_thin_slices (C : Finset ZetaSpectrum.Idx) (stable : Stable σ C)
    (slices : List (ℝ × ℝ))
    (covered : ∀ i ∈ C, ∃ p ∈ slices, i ∈ slice C p.1 p.2)
    (thin : ∀ p ∈ slices, (slice C p.1 p.2).card ≤ 1) : Blessed σ C := by
  classical
  refine (blessed_iff_fixed _ (mirrorInv_inv Z) C).mpr ?_
  intro i hi
  obtain ⟨p, hp, mem⟩ := covered i hi
  exact slice_fixed C stable p.1 p.2 (thin p hp) i mem

/-- Two counts suffice on any stable block and for any cut: a block of two occurrences with
exactly one below the cut is blessed, and the lower occurrence is unique. -/
theorem blessed_of_two_counts (C : Finset ZetaSpectrum.Idx) (stable : Stable σ C) (q : ℝ)
    (parent : C.card = 2)
    (lower : (open Classical in C.filter (fun i => (Z.γ i).re < q)).card = 1) :
    Blessed σ C ∧ ∃! i : ZetaSpectrum.Idx, i ∈ C ∧ (Z.γ i).re < q := by
  classical
  have upper : (C.filter (fun i => ¬ (Z.γ i).re < q)).card = 1 := by
    have total := Finset.card_filter_add_card_filter_not
      (s := C) (p := fun i => (Z.γ i).re < q)
    omega
  have low := fixed_of_thin_part C stable (fun i => (Z.γ i).re < q)
    (fun i => by simp only [height_kept]) lower.le
  have high := fixed_of_thin_part C stable (fun i => ¬ (Z.γ i).re < q)
    (fun i => by simp only [height_kept]) upper.le
  refine ⟨(blessed_iff_fixed _ (mirrorInv_inv Z) C).mpr ?_, ?_⟩
  · intro i hi
    by_cases h : (Z.γ i).re < q
    · exact low i (Finset.mem_filter.mpr ⟨hi, h⟩)
    · exact high i (Finset.mem_filter.mpr ⟨hi, h⟩)
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp lower
    refine ⟨a, Finset.mem_filter.mp (ha ▸ Finset.mem_singleton_self a), ?_⟩
    intro j hj
    have mem : j ∈ C.filter (fun i => (Z.γ i).re < q) := Finset.mem_filter.mpr hj
    rwa [ha, Finset.mem_singleton] at mem

end Topimatic.AliciaGenericCell
