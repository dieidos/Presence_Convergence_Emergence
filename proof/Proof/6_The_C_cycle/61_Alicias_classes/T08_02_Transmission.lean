/- Principal attachment: T8; location: Proof.
Used by the 33 anchors: A9, AF, T1, T10, T11, T2, T8, T9. -/
import Proof.«8_AF».AF_10_Mirror
import Proof.«6_The_C_cycle».«62_Positive_transmission».T09_01_Realization
import Proof.«6_The_C_cycle».«61_Alicias_classes».T08_01_Closure

/-! The dimension is computed in the F₂ coordinate model supplied by tate_H0_equiv.
Positive transmission concerns the REAL mirror energy, not a positivity order on F₂.
The unconditional statement is an equivalence, not maximal growth for zeta. -/
noncomputable section
open Complex Finset
namespace Topimatic.CohomologyTransmission
open Classical

def h0dim (F : Finset ℂ) : ℕ := (F.filter (fun z => z.im=0)).card

theorem h0dim_coordinate_finrank (F : Finset ℂ)
    (hF : ∀ z ∈ F, (starRingEnd ℂ) z ∈ F) :
    Module.finrank (ZMod 2)
      ({z : F // MirrorTate.conjOn F hF z = z} → ZMod 2) = h0dim F := by
  rw [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card,
    MirrorTate.fixed_card F hF]
  rfl


theorem dimension_increment (F F' : Finset ℂ) (hsub : F ⊆ F') :
    h0dim F' - h0dim F = h0dim (F' \ F) := by
  have hf : (F' \ F).filter (fun z => z.im=0) =
      F'.filter (fun z => z.im=0) \ F.filter (fun z => z.im=0) := by
    ext z
    simp only [mem_filter, mem_sdiff]
    tauto
  unfold h0dim
  rw [hf, card_sdiff_of_subset (filter_subset_filter _ hsub)]

theorem maximal_increment_iff (F F' : Finset ℂ) (hsub : F ⊆ F') :
    h0dim F'-h0dim F = (F' \ F).card ↔ ∀ z ∈ F' \ F, z.im=0 := by
  rw [dimension_increment F F' hsub]
  exact Finset.card_filter_eq_iff

theorem difference_stable (F F' : Finset ℂ)
    (hF : ∀ z ∈ F, (starRingEnd ℂ) z ∈ F)
    (hF' : ∀ z ∈ F', (starRingEnd ℂ) z ∈ F') :
    ∀ z ∈ F' \ F, (starRingEnd ℂ) z ∈ F' \ F := by
  intro z hz
  obtain ⟨hz', hz⟩ := mem_sdiff.mp hz
  refine mem_sdiff.mpr ⟨hF' z hz', ?_⟩
  intro hc
  have hh := hF _ hc
  simp only [Complex.conj_conj] at hh
  exact hz hh

def mirrorEnergy {X : Type*} [Fintype X] (σ : X → X) (v : X → ℝ) : ℝ :=
  ∑ i, v i * v (σ i)

theorem mirror_nonnegative_iff_fixed {X : Type*} [Fintype X] [DecidableEq X]
    (σ : X → X) (hinv : Function.Involutive σ) :
    (∀ v, 0 ≤ mirrorEnergy σ v) ↔ ∀ i, σ i=i := by
  constructor
  · intro hp i
    by_contra hne
    have hne' : i ≠ σ i := Ne.symm hne
    let v : X → ℝ := fun z => if z=i then 1 else if z=σ i then -1 else 0
    have hv : ∀ z, v z*v (σ z) =
        -(if z=i then (1:ℝ) else 0)-(if z=σ i then (1:ℝ) else 0) := by
      intro z
      by_cases hzi : z=i
      · subst z
        simp [v, hne, hne']
      · by_cases hzs : z=σ i
        · subst z
          simp [v, hne, hinv i]
        · have h1 : σ z ≠ i := by
            intro h
            apply hzs
            have hh := congrArg σ h
            simpa only [hinv z] using hh
          have h2 : σ z ≠ σ i := fun h => hzi (hinv.injective h)
          simp [v, hzi, hzs, h1, h2]
    have hval : mirrorEnergy σ v = -2 := by
      unfold mirrorEnergy
      simp_rw [hv]
      norm_num
    have h := hp v
    rw [hval] at h
    norm_num at h
  · intro h v
    unfold mirrorEnergy
    simp_rw [h]
    exact sum_nonneg fun i _ => mul_self_nonneg _

/-- Preserve the old coordinate x exactly and realize all new mirror interactions
by a linear Euclidean map. This is positive transmission, not mere storage. -/
def TransmitsMirror {X : Type*} [Fintype X] (σ : X → X) : Prop :=
  ∃ R : (X → ℝ) →ₗ[ℝ] (X → ℝ), ∀ (x : ℝ) v,
    x^2+mirrorEnergy σ v = x^2+∑ i, (R v i)^2

theorem transmitsMirror_iff_fixed {X : Type*} [Fintype X] [DecidableEq X]
    (σ : X → X) (hinv : Function.Involutive σ) :
    TransmitsMirror σ ↔ ∀ i, σ i=i := by
  constructor
  · rintro ⟨R, hR⟩
    apply (mirror_nonnegative_iff_fixed σ hinv).mp
    intro v
    have h := hR 0 v
    simp only [zero_pow (by norm_num : 2 ≠ 0), zero_add] at h
    rw [h]
    exact sum_nonneg fun i _ => sq_nonneg _
  · intro h
    refine ⟨LinearMap.id, ?_⟩
    intro x v
    simp [mirrorEnergy, h, pow_two]

/-- Maximal cohomological growth iff the new invariant block transmits positively. -/
theorem maximal_increment_iff_positive_transmission (F F' : Finset ℂ) (hsub : F ⊆ F')
    (hE : ∀ z ∈ F' \ F, (starRingEnd ℂ) z ∈ F' \ F) :
    h0dim F'-h0dim F = (F' \ F).card ↔
      TransmitsMirror (MirrorTate.conjOn (F' \ F) hE) := by
  rw [maximal_increment_iff F F' hsub,
    transmitsMirror_iff_fixed _ (MirrorTate.conjOn_inv _ hE)]
  constructor
  · intro h z
    apply Subtype.ext
    exact Complex.conj_eq_iff_im.mpr (h z z.property)
  · intro h z hz
    have hh := congrArg Subtype.val (h ⟨z,hz⟩)
    exact Complex.conj_eq_iff_im.mp hh

/-- Exact accounting: each newly exchanged pair costs two dimensions. -/
theorem increment_with_defect (F F' : Finset ℂ) (hsub : F ⊆ F')
    (hE : ∀ z ∈ F' \ F, (starRingEnd ℂ) z ∈ F' \ F) :
    (h0dim F'-h0dim F)+2*(MirrorTate.upperHalf (F' \ F)).card = (F' \ F).card := by
  rw [dimension_increment F F' hsub]
  exact (MirrorTate.values_count (F' \ F) hE).symm


example : ¬ TransmitsMirror Bool.not := by
  rw [transmitsMirror_iff_fixed Bool.not (by intro b; cases b <;> rfl)]
  intro h
  have hh := h false
  cases hh

/-- Full H0, RH, and the uniform spectral gap: the exact requested chain. -/
theorem full_cohomology_iff_gap {ι : Type*} (Z : Spectrum ι) (S : ℝ) (hS : 0<S) :
    (∀ (F : Finset ι) (hF : ∀ i ∈ F, MirrorTate.mirrorInv Z i ∈ F),
      Nat.card (MirrorTate.H0 (MirrorTate.mirOn Z F hF)) = 2^Nat.card F) ↔
    ∃ ε : ℝ, 0<ε ∧ ∀ (cs : Finset ℝ) (a : ℝ → ℝ),
      (-1+ε)*(∑' i, ‖transl S cs a (Z.γ i)‖^2) ≤ Q Z.γ (transl S cs a) :=
  (MirrorTate.rh_iff_tate_full Z).symm.trans (AliciaAudit.rh_iff_uniform_lower_gap Z S hS)

/-- Cohomology transmits positively precisely when its real mirror realization does.
This is not the statement that the old classes merely inject into the new ones. -/
theorem full_cohomology_iff_positive_transmission {ι : Type*} (Z : Spectrum ι) :
    (∀ (F : Finset ι) (hF : ∀ i ∈ F, MirrorTate.mirrorInv Z i ∈ F),
      Nat.card (MirrorTate.H0 (MirrorTate.mirOn Z F hF)) = 2^Nat.card F) ↔
    ∀ (F : Finset ι) (hF : ∀ i ∈ F, MirrorTate.mirrorInv Z i ∈ F),
      TransmitsMirror (MirrorTate.mirOn Z F hF) := by
  constructor
  · intro h F hF
    apply (transmitsMirror_iff_fixed _ (MirrorTate.mirOn_inv Z F hF)).mpr
    exact (MirrorTate.tate_H0_full_iff _ (MirrorTate.mirOn_inv Z F hF)).mp (h F hF)
  · intro h F hF
    apply (MirrorTate.tate_H0_full_iff _ (MirrorTate.mirOn_inv Z F hF)).mpr
    exact (transmitsMirror_iff_fixed _ (MirrorTate.mirOn_inv Z F hF)).mp (h F hF)

theorem rh_iff_positive_cohomology {ι : Type*} (Z : Spectrum ι) :
    RiemannHypothesis ↔ ∀ (F : Finset ι) (hF : ∀ i ∈ F, MirrorTate.mirrorInv Z i ∈ F),
      TransmitsMirror (MirrorTate.mirOn Z F hF) :=
  (MirrorTate.rh_iff_tate_full Z).trans (full_cohomology_iff_positive_transmission Z)


end Topimatic.CohomologyTransmission
