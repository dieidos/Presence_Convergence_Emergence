/- Principal attachment: T10; location: Proof.
Used by the 33 anchors: none; support of T10, imported by its link (attachments in the diagram of the article: T10, T12, T15, AF).
Cited by the article and by its diagram. -/
import Proof.«9_Conclusion».A15_01_Certificates
import Proof.«6_The_C_cycle».«64_Collective_reception».A12_12_SchurMirrorIdentity

/-! A proposed quadratic interpretation of the economic text's "blessed share".
The document supplies no matrix entries or zeta identification. We separate
the construction of a new block from verification of an already fixed block.
This is an audit, not a new fundamental theorem or an assertion of RH.
-/
noncomputable section
open Matrix
namespace Topimatic.LastSchurComplementQuadraticAudit

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Account for all prescribed couplings before retaining a new reserve L. -/
def createdBlock (A : Matrix m m ℝ) (B : Matrix m n ℝ) (L : Matrix n n ℝ) :=
  Bᴴ*A⁻¹*B+L

omit [Fintype n] [DecidableEq n] in
theorem created_share (A : Matrix m m ℝ) (B : Matrix m n ℝ) (L : Matrix n n ℝ) :
    createdBlock A B L-Bᴴ*A⁻¹*B = L := by
  unfold createdBlock
  abel

omit [DecidableEq n] in
/-- Exact decomposition, with all the original mixed interactions present. -/
theorem created_quadratic (A : Matrix m m ℝ) (B : Matrix m n ℝ)
    (L : Matrix n n ℝ) [Invertible A] (hA : A.IsHermitian)
    (x : m → ℝ) (y : n → ℝ) :
    (Sum.elim x y) ⬝ᵥ
        ((Matrix.fromBlocks A B Bᴴ (createdBlock A B L)) *ᵥ (Sum.elim x y)) =
      (x+(A⁻¹*B)*ᵥy) ⬝ᵥ (A *ᵥ (x+(A⁻¹*B)*ᵥy)) + y ⬝ᵥ (L *ᵥ y) := by
  have h := Matrix.schur_complement_eq₁₁ B (createdBlock A B L) x y hA
  simpa only [star_trivial, ← dotProduct_mulVec, created_share] using h

omit [DecidableEq n] in
theorem created_positive (A : Matrix m m ℝ) (B : Matrix m n ℝ)
    (L : Matrix n n ℝ) (hA : A.PosDef) (hL : L.PosDef) :
    (Matrix.fromBlocks A B Bᴴ (createdBlock A B L)).PosDef := by
  letI : Invertible A := hA.isUnit.invertible
  have hps : (Matrix.fromBlocks A B Bᴴ (createdBlock A B L)).PosSemidef := by
    apply (hA.fromBlocks₁₁ B _).mpr
    rw [created_share]
    exact hL.posSemidef
  apply Matrix.PosDef.of_dotProduct_mulVec_pos hps.isHermitian
  intro v hv
  let x : m → ℝ := v ∘ Sum.inl
  let y : n → ℝ := v ∘ Sum.inr
  have hvxy : v = Sum.elim x y := by
    funext i
    cases i <;> rfl
  simp only [star_trivial]
  rw [hvxy, created_quadratic A B L hA.isHermitian]
  by_cases hy : y = 0
  · have hx : x ≠ 0 := by
      intro hx
      apply hv
      rw [hvxy, hx, hy]
      funext i
      cases i <;> rfl
    simpa only [hy, mulVec_zero, add_zero, zero_dotProduct, add_zero, star_trivial]
      using hA.dotProduct_mulVec_pos hx
  · have ha : 0 ≤ (x+(A⁻¹*B)*ᵥy) ⬝ᵥ (A *ᵥ (x+(A⁻¹*B)*ᵥy)) := by
      simpa only [star_trivial] using
        hA.posSemidef.dotProduct_mulVec_nonneg (x+(A⁻¹*B)*ᵥy)
    have hl : 0 < y ⬝ᵥ (L *ᵥ y) := by
      simpa only [star_trivial] using hL.dotProduct_mulVec_pos hy
    exact add_pos_of_nonneg_of_pos ha hl

/-- Every old positive block and every prescribed coupling admit a created
positive extension, WHEN the new diagonal block is free to be chosen. -/
theorem universal_free_creation (A : Matrix m m ℝ) (B : Matrix m n ℝ)
    (hA : A.PosDef) :
    ∃ D : Matrix n n ℝ, (Matrix.fromBlocks A B Bᴴ D).PosDef ∧
      D-Bᴴ*A⁻¹*B = 1 :=
  ⟨createdBlock A B 1, created_positive A B 1 hA Matrix.PosDef.one,
    created_share A B 1⟩

omit [Fintype n] [DecidableEq n] in
/-- For a fixed target, identification is a separate, exact obligation. -/
theorem prescribed_block_matches_iff (A : Matrix m m ℝ) (B : Matrix m n ℝ)
    (D L : Matrix n n ℝ) :
    D = createdBlock A B L ↔ D-Bᴴ*A⁻¹*B = L := by
  unfold createdBlock
  constructor
  · intro h
    rw [h]
    abel
  · intro h
    have he := sub_eq_iff_eq_add.mp h
    simpa only [add_comm L] using he

omit [Fintype n] [DecidableEq n] in
/-- The same matching obligation on the ACTUAL prime matrix of zeta.
It is not discharged by choosing the free block of universal_free_creation. -/
theorem zeta_created_block_matches_iff (S : ℝ) (c : m ⊕ n → ℝ)
    (L : Matrix n n ℝ) :
    EmergenceReturn.added S c =
        createdBlock (EmergenceReturn.old S c) (EmergenceReturn.cross S c) L ↔
      EmergenceReturn.added S c - (EmergenceReturn.cross S c)ᴴ *
        (EmergenceReturn.old S c)⁻¹ * EmergenceReturn.cross S c = L :=
  prescribed_block_matches_iff _ _ _ _


end Topimatic.LastSchurComplementQuadraticAudit
