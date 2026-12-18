/- Second Hand (cycle C, reception); vertex served: T10 (collective reception), with T9.
Principal attachment: T10; location: Proof.
The rank is attained. If the Schur complement `S = D − Bᵀ A⁻¹ B` is positive semidefinite, an
extension of the realization exists with exactly `rank S` new dimensions: one new dimension
for each nonzero eigenvalue of `S`. With `rank_schur_le_of_extends`, this gives, for a
realization whose vectors span their whole space (`F` square): the least number of new
dimensions is `rank S`.
It completes `RealizationExtension`; it is not an equivalence to the Riemann hypothesis.
Imported by Part 008; not a step of the path. -/
import Proof.«6_The_C_cycle».«60_Second_Hand».T10_04_RealizationExtension
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef

open Matrix
open scoped MatrixOrder

namespace Topimatic.RealizationExtension

variable {r m n k : Type*} [Fintype r] [Fintype m] [Fintype n] [Fintype k]
  [DecidableEq r] [DecidableEq m] [DecidableEq n] [DecidableEq k]

/-- Spectral data of a positive semidefinite real matrix: nonnegative eigenvalues, an
orthogonal diagonalization, and the rank as the number of nonzero eigenvalues. -/
theorem spectral_data {S : Matrix n n ℝ} (hS : S.PosSemidef) :
    ∃ (lam : n → ℝ) (U : Matrix n n ℝ), (∀ i, 0 ≤ lam i) ∧ S = U * diagonal lam * Uᵀ ∧
      S.rank = Fintype.card {i // lam i ≠ 0} := by
  refine ⟨hS.1.eigenvalues, (hS.1.eigenvectorUnitary : Matrix n n ℝ), hS.eigenvalues_nonneg, ?_,
    hS.1.rank_eq_card_non_zero_eigs⟩
  have h := hS.1.spectral_theorem
  simpa [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id] using h

/-- A positive semidefinite matrix is a Gram matrix with one row for each nonzero eigenvalue. -/
theorem gram_of_nonzero_eigenvalues {S : Matrix n n ℝ} {lam : n → ℝ} {U : Matrix n n ℝ}
    (nonneg : ∀ i, 0 ≤ lam i) (spec : S = U * diagonal lam * Uᵀ) :
    ∃ Y : Matrix {i // lam i ≠ 0} n ℝ, Yᵀ * Y = S := by
  classical
  let Y : Matrix {i // lam i ≠ 0} n ℝ := fun i j => Real.sqrt (lam i) * U j i
  refine ⟨Y, ?_⟩
  ext j l
  have rhs : S j l = ∑ i, lam i * (U j i * U l i) := by
    rw [spec, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_diagonal, Matrix.transpose_apply]
    ring
  have lhs : (Yᵀ * Y) j l = ∑ i : {i // lam i ≠ 0}, lam i * (U j i * U l i) := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.transpose_apply]
    have sq := Real.mul_self_sqrt (nonneg i)
    change Real.sqrt (lam i) * U j i * (Real.sqrt (lam i) * U l i) = _
    calc Real.sqrt (lam i) * U j i * (Real.sqrt (lam i) * U l i)
        = Real.sqrt (lam i) * Real.sqrt (lam i) * (U j i * U l i) := by ring
      _ = lam i * (U j i * U l i) := by rw [sq]
  rw [lhs, rhs]
  have filt : ∑ i ∈ Finset.univ.filter (fun i => lam i ≠ 0), lam i * (U j i * U l i)
      = ∑ i, lam i * (U j i * U l i) :=
    Finset.sum_filter_of_ne fun i _ h hz => h (by rw [hz, zero_mul])
  rw [← filt]
  exact (Finset.sum_subtype (Finset.univ.filter (fun i => lam i ≠ 0)) (by simp)
    (fun i => lam i * (U j i * U l i))).symm

omit [Fintype m] [Fintype n] [DecidableEq r] [DecidableEq m] [DecidableEq n] [DecidableEq k] in
/-- The number of new dimensions can be relabelled. -/
theorem Extends.reindex {k' : Type*} [Fintype k'] {F : Matrix r m ℝ} {B : Matrix m n ℝ}
    {D : Matrix n n ℝ} (h : Extends F B D k) (e : k' ≃ k) : Extends F B D k' := by
  obtain ⟨X, Y, hB, hD⟩ := h
  refine ⟨X, Y.submatrix e id, hB, ?_⟩
  rw [← hD]
  congr 1
  ext j l
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id]
  exact e.sum_comp (fun i => Y i j * Y i l)

omit [DecidableEq r] in
/-- **The rank is attained.** For `A` positive definite and any realization `F` of `A`, if
the Schur complement is positive semidefinite, an extension exists with exactly as many new
dimensions as its rank. -/
theorem extends_with_rank {F : Matrix r m ℝ} {A : Matrix m m ℝ} (hA : A.PosDef)
    (hF : Fᵀ * F = A) (B : Matrix m n ℝ) (D : Matrix n n ℝ)
    (hS : (D - Bᵀ * A⁻¹ * B).PosSemidef) :
    Extends F B D (Fin (D - Bᵀ * A⁻¹ * B).rank) := by
  classical
  obtain ⟨lam, U, nonneg, spec, rank⟩ := spectral_data hS
  obtain ⟨Y, hY⟩ := gram_of_nonzero_eigenvalues nonneg spec
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have hAt : Aᵀ = A := by
    have h := hA.isHermitian
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at h
  have hinvt : (A⁻¹)ᵀ = A⁻¹ := by rw [transpose_nonsing_inv, hAt]
  have old : (F * A⁻¹ * B)ᵀ * (F * A⁻¹ * B) = Bᵀ * A⁻¹ * B := by
    rw [transpose_mul, transpose_mul, hinvt]
    calc Bᵀ * (A⁻¹ * Fᵀ) * (F * A⁻¹ * B)
        = Bᵀ * A⁻¹ * (Fᵀ * F) * A⁻¹ * B := by simp only [Matrix.mul_assoc]
      _ = Bᵀ * (A⁻¹ * A) * A⁻¹ * B := by rw [hF]; simp only [Matrix.mul_assoc]
      _ = Bᵀ * A⁻¹ * B := by rw [Matrix.nonsing_inv_mul A hdet, Matrix.mul_one]
  have ext : Extends F B D {i // lam i ≠ 0} := by
    refine ⟨F * A⁻¹ * B, Y, ?_, ?_⟩
    · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hF, Matrix.mul_nonsing_inv A hdet,
        Matrix.one_mul]
    · rw [old, hY]
      abel
  exact ext.reindex (Fintype.equivFinOfCardEq rank.symm).symm

/-- **The least number of new dimensions is the rank of the Schur complement**, for a
realization whose vectors span their whole space (`F` square) and a positive semidefinite
Schur complement: an extension with `rank S` new dimensions exists, and none has fewer. -/
theorem least_new_dimensions {F : Matrix m m ℝ} {A : Matrix m m ℝ} (hA : A.PosDef)
    (hF : Fᵀ * F = A) (B : Matrix m n ℝ) (D : Matrix n n ℝ)
    (hS : (D - Bᵀ * A⁻¹ * B).PosSemidef) :
    IsLeast {d : ℕ | Extends F B D (Fin d)} (D - Bᵀ * A⁻¹ * B).rank := by
  refine ⟨extends_with_rank hA hF B D hS, ?_⟩
  intro d hd
  simpa using rank_schur_le_of_extends hA hF hd

end Topimatic.RealizationExtension

