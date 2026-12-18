/- Second Hand (cycle C, reception); vertex served: T10 (collective reception), with T9.
Principal attachment: T10; location: Proof.
Extending a realization while keeping what is acquired. `A` is positive definite and `F`
realizes it (`Fᵀ F = A`): the columns of `F` are the old vectors. The enlarged form is
`W₊ = [[A, B], [Bᵀ, D]]`. A realization of `W₊` extends `F` when it keeps the old vectors:
its matrix is `[[F, X], [0, Y]]`, the rows of `Y` being the new dimensions.
Such an extension exists if and only if the Schur complement `S = D − Bᵀ A⁻¹ B` is positive
semidefinite. When `F` is square (no spare old dimension), every extension has `YᵀY = S`,
so it needs at least `rank S` new dimensions.
This completes `Leads.residual_rank_le` (Proof/7_The_E_cycle/72_Alicias_Hand/T15_18_Leads), which gives the necessity
of the rank only. It is not an equivalence to the Riemann hypothesis.
Imported by Part 008; not a step of the path. -/
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic

open Matrix
open scoped MatrixOrder

namespace Topimatic.RealizationExtension

variable {r m n k : Type*} [Fintype r] [Fintype m] [Fintype n] [Fintype k]
  [DecidableEq r] [DecidableEq m] [DecidableEq n] [DecidableEq k]

/-- An extension of the realization `F` to the new terms, with new dimensions indexed by
`k`: components `X` of the new vectors in the old dimensions, components `Y` in the new
ones, with the prescribed products `B` with the old vectors and `D` among themselves. -/
def Extends (F : Matrix r m ℝ) (B : Matrix m n ℝ) (D : Matrix n n ℝ) (k : Type*) [Fintype k] :
    Prop :=
  ∃ (X : Matrix r n ℝ) (Y : Matrix k n ℝ), Fᵀ * X = B ∧ Xᵀ * X + Yᵀ * Y = D


omit [DecidableEq r] in
/-- The orthogonal projection on the span of the old vectors. -/
private lemma projection {F : Matrix r m ℝ} {A : Matrix m m ℝ} (hA : A.PosDef)
    (hF : Fᵀ * F = A) :
    (F * A⁻¹ * Fᵀ)ᵀ = F * A⁻¹ * Fᵀ ∧ (F * A⁻¹ * Fᵀ) * (F * A⁻¹ * Fᵀ) = F * A⁻¹ * Fᵀ := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have hAt : Aᵀ = A := by
    have h := hA.isHermitian
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at h
  have hinvt : (A⁻¹)ᵀ = A⁻¹ := by rw [transpose_nonsing_inv, hAt]
  constructor
  · rw [transpose_mul, transpose_mul, transpose_transpose, hinvt, Matrix.mul_assoc]
  · calc F * A⁻¹ * Fᵀ * (F * A⁻¹ * Fᵀ)
        = F * A⁻¹ * (Fᵀ * F) * A⁻¹ * Fᵀ := by simp only [Matrix.mul_assoc]
      _ = F * (A⁻¹ * A) * A⁻¹ * Fᵀ := by rw [hF]; simp only [Matrix.mul_assoc]
      _ = F * A⁻¹ * Fᵀ := by rw [Matrix.nonsing_inv_mul A hdet, Matrix.mul_one]

omit [Fintype n] [DecidableEq r] [DecidableEq n] [DecidableEq k] in
/-- In any extension, the Schur complement is the sum of two Gram matrices: the part of the
new vectors orthogonal to the old ones inside the old dimensions, and the new dimensions. -/
theorem schur_of_extension {F : Matrix r m ℝ} {A : Matrix m m ℝ} {B : Matrix m n ℝ}
    {D : Matrix n n ℝ} (hA : A.PosDef) (hF : Fᵀ * F = A) {X : Matrix r n ℝ} {Y : Matrix k n ℝ}
    (hB : Fᵀ * X = B) (hD : Xᵀ * X + Yᵀ * Y = D) :
    D - Bᵀ * A⁻¹ * B
      = (X - F * A⁻¹ * Fᵀ * X)ᵀ * (X - F * A⁻¹ * Fᵀ * X) + Yᵀ * Y := by
  obtain ⟨hPt, hPP⟩ := projection hA hF
  set P := F * A⁻¹ * Fᵀ with hP
  have gram : (X - P * X)ᵀ * (X - P * X) = Xᵀ * X - Xᵀ * (P * X) := by
    simp only [transpose_sub, transpose_mul, hPt, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_assoc]
    rw [← Matrix.mul_assoc P P X, hPP]
    abel
  have cross : Bᵀ * A⁻¹ * B = Xᵀ * (P * X) := by
    rw [← hB, transpose_mul, transpose_transpose, hP]
    simp only [Matrix.mul_assoc]
  rw [gram, cross, ← hD]
  abel

omit [DecidableEq r] in
/-- **Extending a realization while keeping what is acquired.** For `A` positive definite
and any realization `F` of `A`, an extension to the new terms exists, with as many new
dimensions as new terms, if and only if the Schur complement is positive semidefinite. -/
theorem extends_iff_schur_posSemidef {F : Matrix r m ℝ} {A : Matrix m m ℝ} (hA : A.PosDef)
    (hF : Fᵀ * F = A) (B : Matrix m n ℝ) (D : Matrix n n ℝ) :
    Extends F B D n ↔ (D - Bᵀ * A⁻¹ * B).PosSemidef := by
  constructor
  · rintro ⟨X, Y, hB, hD⟩
    rw [schur_of_extension hA hF hB hD]
    have g1 := posSemidef_conjTranspose_mul_self (X - F * A⁻¹ * Fᵀ * X)
    have g2 := posSemidef_conjTranspose_mul_self Y
    rw [conjTranspose_eq_transpose_of_trivial] at g1 g2
    exact g1.add g2
  · intro hS
    obtain ⟨Y, hY⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hS.nonneg
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at hY
    obtain ⟨hPt, hPP⟩ := projection hA hF
    have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
    refine ⟨F * A⁻¹ * B, Y, ?_, ?_⟩
    · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hF, Matrix.mul_nonsing_inv A hdet,
        Matrix.one_mul]
    · have hAt : Aᵀ = A := by
        have h := hA.isHermitian
        rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at h
      have hinvt : (A⁻¹)ᵀ = A⁻¹ := by rw [transpose_nonsing_inv, hAt]
      have old : (F * A⁻¹ * B)ᵀ * (F * A⁻¹ * B) = Bᵀ * A⁻¹ * B := by
        rw [transpose_mul, transpose_mul, hinvt]
        calc Bᵀ * (A⁻¹ * Fᵀ) * (F * A⁻¹ * B)
            = Bᵀ * A⁻¹ * (Fᵀ * F) * A⁻¹ * B := by simp only [Matrix.mul_assoc]
          _ = Bᵀ * (A⁻¹ * A) * A⁻¹ * B := by rw [hF]; simp only [Matrix.mul_assoc]
          _ = Bᵀ * A⁻¹ * B := by rw [Matrix.nonsing_inv_mul A hdet, Matrix.mul_one]
      rw [old, ← hY]
      abel

omit [DecidableEq n] [DecidableEq k] in
/-- **The new dimensions cannot be fewer than the rank of the Schur complement**, when the
realization `F` is square: the old vectors then span all the old dimensions, and every
extension has `YᵀY` equal to the Schur complement. -/
theorem rank_schur_le_of_extends {F : Matrix m m ℝ} {A : Matrix m m ℝ} (hA : A.PosDef)
    (hF : Fᵀ * F = A) {B : Matrix m n ℝ} {D : Matrix n n ℝ} (h : Extends F B D k) :
    (D - Bᵀ * A⁻¹ * B).rank ≤ Fintype.card k := by
  obtain ⟨X, Y, hB, hD⟩ := h
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have hFdet : IsUnit F.det := by
    have h1 : (Fᵀ * F).det = A.det := by rw [hF]
    rw [det_mul, det_transpose] at h1
    exact isUnit_of_mul_isUnit_left (h1 ▸ hdet)
  have full : F * A⁻¹ * Fᵀ = 1 := by
    have hFt : IsUnit Fᵀ.det := by rwa [det_transpose]
    have e : A⁻¹ = F⁻¹ * (Fᵀ)⁻¹ := by rw [← hF, Matrix.mul_inv_rev]
    rw [e, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv F hFdet, Matrix.one_mul,
      Matrix.nonsing_inv_mul Fᵀ hFt]
  have e := schur_of_extension hA hF hB hD
  rw [full, Matrix.one_mul, sub_self, transpose_zero, Matrix.zero_mul, zero_add] at e
  rw [e]
  exact (Matrix.rank_mul_le_right _ _).trans (Matrix.rank_le_card_height _)

end Topimatic.RealizationExtension

