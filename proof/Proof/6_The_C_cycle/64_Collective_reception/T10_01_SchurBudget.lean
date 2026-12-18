/- Principal attachment: T10; location: Proof.
Used by the 33 anchors: A12, A2. -/
import Mathlib

/-! Collective extension with a proposed connection C. Norm bounds are stated as
quadratic Euclidean inequalities, avoiding the sup norm on function spaces. -/
noncomputable section
open Matrix
namespace Topimatic.CollectiveTransmission
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

def error (A : Matrix m m ℝ) (B C : Matrix m n ℝ) := B-A*C
def remainder (A : Matrix m m ℝ) (B C : Matrix m n ℝ) (D : Matrix n n ℝ) :=
  D-Bᴴ*C-Cᴴ*B+Cᴴ*A*C

omit [Fintype n] [DecidableEq n] in
theorem residual_identity (A : Matrix m m ℝ) (B C : Matrix m n ℝ)
    (D : Matrix n n ℝ) (hA : A.IsHermitian) [Invertible A] :
    D-Bᴴ*A⁻¹*B = remainder A B C D - (error A B C)ᴴ*A⁻¹*(error A B C) := by
  unfold remainder error
  simp only [conjTranspose_sub, conjTranspose_mul, hA.eq, Matrix.sub_mul, Matrix.mul_sub]
  simp only [Matrix.mul_assoc, Matrix.inv_mul_cancel_left_of_invertible,
    Matrix.mul_inv_cancel_left_of_invertible]
  abel

/-- Coercivity controls the inverse energy; this is not an assumed inverse bound. -/
theorem inverse_energy_le (A : Matrix m m ℝ) [Invertible A] (a : ℝ) (ha : 0<a)
    (hA : ∀ x : m → ℝ, a*(x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x)) (z : m → ℝ) :
    z ⬝ᵥ (A⁻¹ *ᵥ z) ≤ (z ⬝ᵥ z)/a := by
  let x := A⁻¹ *ᵥ z
  have hx : A *ᵥ x = z := by
    dsimp [x]
    rw [mulVec_mulVec, Matrix.mul_inv_of_invertible, one_mulVec]
  have hc := hA x
  rw [hx] at hc
  have hs : 0 ≤ (z-a • x) ⬝ᵥ (z-a • x) := by
    simpa only [star_trivial] using dotProduct_star_self_nonneg (z-a • x)
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, dotProduct_comm z x] at hs
  change z ⬝ᵥ x ≤ _
  rw [dotProduct_comm z x, le_div_iff₀ ha]
  nlinarith [mul_le_mul_of_nonneg_left hc ha.le]

omit [DecidableEq n] in
/-- The exact block estimate requested: S >= (kappa-eta²/a) I. -/
theorem residual_lower_bound (A : Matrix m m ℝ) (B C : Matrix m n ℝ)
    (D : Matrix n n ℝ) (hA : A.IsHermitian) [Invertible A]
    (a η κ : ℝ) (ha : 0<a)
    (hcoercive : ∀ x : m → ℝ, a*(x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x))
    (herror : ∀ y : n → ℝ, (error A B C *ᵥ y) ⬝ᵥ (error A B C *ᵥ y) ≤ η^2*(y ⬝ᵥ y))
    (hrem : ∀ y : n → ℝ, κ*(y ⬝ᵥ y) ≤ y ⬝ᵥ (remainder A B C D *ᵥ y)) :
    ∀ y : n → ℝ, (κ-η^2/a)*(y ⬝ᵥ y) ≤ y ⬝ᵥ ((D-Bᴴ*A⁻¹*B) *ᵥ y) := by
  intro y
  rw [residual_identity A B C D hA, sub_mulVec, dotProduct_sub]
  have hi := inverse_energy_le A a ha hcoercive (error A B C *ᵥ y)
  have he := herror y
  have hk := hrem y
  have hid : y ⬝ᵥ (((error A B C)ᴴ*A⁻¹*error A B C) *ᵥ y) =
      (error A B C *ᵥ y) ⬝ᵥ (A⁻¹ *ᵥ (error A B C *ᵥ y)) := by
    simp only [← mulVec_mulVec, dotProduct_mulVec, conjTranspose_eq_transpose_of_trivial,
      vecMul_transpose]
  rw [hid]
  have hscaled := (div_le_div_iff_of_pos_right ha).mpr he
  have hratio : η^2*(y ⬝ᵥ y)/a = (η^2/a)*(y ⬝ᵥ y) := by ring
  rw [hratio] at hscaled
  nlinarith


omit [DecidableEq n] in
/-- A proposed connection becomes a certified positive collective. -/
theorem collective_positive_of_budget (A : Matrix m m ℝ) (B C : Matrix m n ℝ)
    (D : Matrix n n ℝ) (hA : A.PosDef) (hD : D.IsHermitian) [Invertible A]
    (a η κ : ℝ) (ha : 0<a) (hbudget : 0 ≤ κ-η^2/a)
    (hcoercive : ∀ x : m → ℝ, a*(x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x))
    (herror : ∀ y : n → ℝ, (error A B C *ᵥ y) ⬝ᵥ (error A B C *ᵥ y) ≤ η^2*(y ⬝ᵥ y))
    (hrem : ∀ y : n → ℝ, κ*(y ⬝ᵥ y) ≤ y ⬝ᵥ (remainder A B C D *ᵥ y)) :
    (Matrix.fromBlocks A B Bᴴ D).PosSemidef := by
  apply (hA.fromBlocks₁₁ B D).mpr
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (hD.sub ((hA.posSemidef.inv.conjTranspose_mul_mul_same B).isHermitian))
  intro y
  have h := residual_lower_bound A B C D hA.isHermitian a η κ ha hcoercive herror hrem y
  have hn : 0 ≤ y ⬝ᵥ y := by
    simpa only [star_trivial] using dotProduct_star_self_nonneg y
  simpa only [star_trivial] using le_trans (mul_nonneg hbudget hn) h

end Topimatic.CollectiveTransmission
