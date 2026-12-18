/- Principal attachment: T8; location: Proof.
Used by the 33 anchors: none; support of T8, imported by its link T08_12_Link (not a proved step of the path).
Receipts, orbit classes and rectangles on a fibre of common height. The statements of
`Topimatic.ProofEntries.FullCohomology` live here, and Entry 02 (`002_CycleP_BarrierWindow`)
imports them. -/
import Proof.«8_AF».AF_17_Topimatics
import Proof.«6_The_C_cycle».«61_Alicias_classes».T08_03_Orbits

open Classical Topimatic Topimatic.RigidityFull Filter Topology
noncomputable section
namespace Topimatic.ProofEntries.FullCohomology

open AliciaHeart MirrorTate in
/-- At a common height, arbitrarily small receipts on this same block are
equivalent to nonvanishing of the orbit class of each retained label. -/
theorem receipts_iff_orbit_classes {F : Finset ZetaSpectrum.Idx} {a b : ℚ} {x : ℝ}
    (stable : TopimaticsClosure.Stable (mirrorInv ZetaSpectrum.spectrum) F)
    (ax : (a : ℝ) < x) (xb : x < (b : ℝ)) (height : ∀ i ∈ F, i.1.val.im = x) :
    (∀ ε : ℝ, 0 < ε → ∃ p : DiskReceipt a b F, (p.excess : ℝ) < ε) ↔
      ∀ i : F, (QuotientAddGroup.mk (mandOrbitRepresentative (mirOn ZetaSpectrum.spectrum F stable)
        (mirOn_inv ZetaSpectrum.spectrum F stable) i) : H0 (mirOn ZetaSpectrum.spectrum F stable)) ≠ 0 := by
  rw [small_receipts_iff_on_line ax xb height]
  constructor
  · intro onLine i
    apply (mandClass_on_zeta_block F stable i).mpr
    simp [mandDiagonal_occurrence, onLine i i.property]
  · intro nonzero i hi
    have h := (mandClass_on_zeta_block F stable ⟨i,hi⟩).mp (nonzero ⟨i,hi⟩)
    change mandDiagonal (mirrorInv ZetaSpectrum.spectrum) i ≠ 0 at h
    by_contra off
    simp only [mandDiagonal_occurrence, if_neg off, ne_self_iff_false] at h

open AliciaHeart MirrorTate in
/-- On an entire fibre of common height the signed centred second moment
vanishes exactly when every labelled orbit class survives. -/
theorem centred_second_iff_orbit_classes {F : Finset ZetaSpectrum.Idx} {x : ℝ}
    (stable : TopimaticsClosure.Stable (mirrorInv ZetaSpectrum.spectrum) F)
    (height : ∀ i ∈ F, i.1.val.im = x) :
    (∑ i ∈ F, ((ZetaSpectrum.spectrum.γ i - (x:ℂ))^2).re) = 0 ↔
      ∀ i : F, (QuotientAddGroup.mk (mandOrbitRepresentative (mirOn ZetaSpectrum.spectrum F stable)
        (mirOn_inv ZetaSpectrum.spectrum F stable) i) : H0 (mirOn ZetaSpectrum.spectrum F stable)) ≠ 0 := by
  obtain ⟨a,ax⟩ := exists_rat_lt x
  obtain ⟨b,xb⟩ := exists_rat_gt x
  rw [← receipts_iff_orbit_classes stable ax xb height, small_receipts_iff_on_line ax xb height]
  have sum : (∑ i ∈ F, ((ZetaSpectrum.spectrum.γ i - (x:ℂ))^2).re) =
      -(∑ i ∈ F, (i.1.val.re-1/2)^2) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have im : (ZetaSpectrum.spectrum.γ i).im = 1/2-i.1.val.re := ZetaSpectrum.gam_im i
    simp [pow_two, Complex.mul_re, EF5.gam_re, height i hi, im]; ring
  rw [sum, neg_eq_zero, Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)]
  simp [sub_eq_zero]



end Topimatic.ProofEntries.FullCohomology

