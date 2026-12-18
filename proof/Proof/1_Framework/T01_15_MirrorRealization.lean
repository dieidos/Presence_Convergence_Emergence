/- Principal attachment: T1; location: Proof.
Used by the 33 anchors: none; support of T1, imported by its link T01_16_Link (not a proved step of the path). -/
import Proof.«1_Framework».T01_12_PalindromeReturn

/-! Topimatics: the finite interface between collective extension and the mirror.
The identification of the Schur form with the mirror form is an explicit input.
No prime-side construction or Grothendieck duality is asserted by this module. -/
noncomputable section
open Matrix
namespace Topimatic.Topimatics
open CohomologyTransmission CollectiveTransmission
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- Under an exact identification, positive extension is triviality of the mirror.
Nondegeneracy or a symmetry alone does not supply this positivity. -/
theorem extension_iff_fixed (A : Matrix m m ℝ) (B : Matrix m n ℝ)
    (D : Matrix n n ℝ) (hA : A.PosDef) (hD : D.IsHermitian) [Invertible A]
    (σ : n → n) (hinv : Function.Involutive σ)
    (hidentify : ∀ y, y ⬝ᵥ ((D-Bᴴ*A⁻¹*B) *ᵥ y) = mirrorEnergy σ y) :
    (Matrix.fromBlocks A B Bᴴ D).PosSemidef ↔ ∀ i, σ i=i := by
  rw [hA.fromBlocks₁₁ B D, ← mirror_nonnegative_iff_fixed σ hinv]
  constructor
  · intro hp y
    rw [← hidentify y]
    simpa only [star_trivial] using hp.dotProduct_mulVec_nonneg y
  · intro hp
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (hD.sub ((hA.posSemidef.inv.conjTranspose_mul_mul_same B).isHermitian))
    intro y
    simpa only [star_trivial, hidentify] using hp y

/-- The proposed connection and its certified budget force the identified mirror
to be fixed. Identification is essential and remains to be built from primes. -/
theorem fixed_of_budget (A : Matrix m m ℝ) (B C : Matrix m n ℝ)
    (D : Matrix n n ℝ) (hA : A.PosDef) (hD : D.IsHermitian) [Invertible A]
    (σ : n → n) (hinv : Function.Involutive σ)
    (hidentify : ∀ y, y ⬝ᵥ ((D-Bᴴ*A⁻¹*B) *ᵥ y) = mirrorEnergy σ y)
    (a η κ : ℝ) (ha : 0<a) (hbudget : 0 ≤ κ-η^2/a)
    (hcoercive : ∀ x : m → ℝ, a*(x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x))
    (herror : ∀ y : n → ℝ, (error A B C *ᵥ y) ⬝ᵥ (error A B C *ᵥ y) ≤ η^2*(y ⬝ᵥ y))
    (hrem : ∀ y : n → ℝ, κ*(y ⬝ᵥ y) ≤ y ⬝ᵥ (remainder A B C D *ᵥ y)) :
    ∀ i, σ i=i :=
  (extension_iff_fixed A B D hA hD σ hinv hidentify).mp
    (collective_positive_of_budget A B C D hA hD a η κ ha hbudget hcoercive herror hrem)

/-- On new distinct spectral values, the same interface is maximal H0 growth. -/
theorem extension_iff_maximal_growth (F F' : Finset ℂ) (hsub : F ⊆ F')
    (hE : ∀ z ∈ F' \ F, (starRingEnd ℂ) z ∈ F' \ F)
    (A : Matrix m m ℝ) (B : Matrix m ↥(F' \ F) ℝ)
    (D : Matrix ↥(F' \ F) ↥(F' \ F) ℝ)
    (hA : A.PosDef) (hD : D.IsHermitian) [Invertible A]
    (hidentify : ∀ y, y ⬝ᵥ ((D-Bᴴ*A⁻¹*B) *ᵥ y) =
      mirrorEnergy (MirrorTate.conjOn (F' \ F) hE) y) :
    (Matrix.fromBlocks A B Bᴴ D).PosSemidef ↔
      h0dim F'-h0dim F = (F' \ F).card := by
  rw [maximal_increment_iff_positive_transmission F F' hsub hE,
    transmitsMirror_iff_fixed _ (MirrorTate.conjOn_inv _ hE)]
  exact extension_iff_fixed A B D hA hD _ (MirrorTate.conjOn_inv _ hE) hidentify

end Topimatic.Topimatics

-- The original return anchors remain available; extended anchors are checked in ReversibleTransmission.
#check @Topimatic.CohomologyTransmission.full_cohomology_iff_gap
#check @Topimatic.CohomologyTransmission.increment_with_defect
#check @Topimatic.CohomologyTransmission.maximal_increment_iff_positive_transmission
#check @Topimatic.CollectiveTransmission.collective_positive_of_budget
#check @Topimatic.Transmission.transport_margin
#check @Topimatic.PracticeBridge.positive_sound
#check @Topimatic.Topimatics.extension_iff_maximal_growth
