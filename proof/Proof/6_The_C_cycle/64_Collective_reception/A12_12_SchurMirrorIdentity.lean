/- Principal attachment: A12; location: Proof.
Used by the 33 anchors: A1, A12, A13, A14, AF. -/
import Proof.«6_The_C_cycle».«64_Collective_reception».A12_01_ArithmeticDefect
import Proof.«6_The_C_cycle».«64_Collective_reception».A12_11_ZetaExplicitFormula

/-! Emergence returns to Presence by an exact pullback of the signed zeta form.
No RH or universal positivity is assumed. Schur coordinates retain the spectral
norm and imaginary defect; they are not coordinates of an unweighted mirror. -/
noncomputable section
open Matrix
namespace Topimatic.EmergenceReturn
open RigidityFull

variable {ι n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Arithmetic smoothed density, including poles and the archimedean term. -/
def primeSmoothedDensity (S c : ℝ) : ℝ :=
  poleTerm S c + archTerm S c
    - S / (2 * Real.sqrt Real.pi) * Real.log Real.pi
    - S / Real.sqrt Real.pi * ∑' k : ℕ, primeTerm S c k

def primeMatrix (S : ℝ) (c : n → ℝ) : Matrix n n ℝ :=
  fun i j => Real.exp (-((c i-c j)/2)^2/S^2) * primeSmoothedDensity S ((c i+c j)/2)

omit [Fintype n] [DecidableEq n] in
/-- Presence identifies the arithmetic matrix with the actual signed spectral form.
The explicit formula is proved for zeta, not a new hypothesis. -/
theorem primeMatrix_eq_Wm (S : ℝ) (hS : 0 < S) (c : n → ℝ) :
    primeMatrix S c = Wm ZetaSpectrum.spectrum S c := by
  ext i j
  rw [Wm_apply _ S hS.ne', smoothedDensity_by_primes _ EF8.explicitFormula_zeta S hS]
  rfl

omit [Fintype n] [DecidableEq n] in
theorem primeMatrix_hermitian (S : ℝ) (hS : 0 < S) (c : n → ℝ) :
    (primeMatrix S c).IsHermitian := by
  rw [primeMatrix_eq_Wm S hS]
  simpa only [IsHermitian, conjTranspose_eq_transpose_of_trivial] using
    Wm_symm ZetaSpectrum.spectrum S c

omit [DecidableEq n] in
/-- The exact defect in arbitrary finite coefficient coordinates. -/
theorem matrix_defect (Z : Spectrum ι) (S : ℝ) (hS : 0 < S) (c v : n → ℝ) :
    quad (Gam Z S c) v - quad (Wm Z S c) v =
      2 * ∑' i, (Gv S c v (Z.γ i)).im^2 := by
  rw [quad_Gam Z S hS, quad_Wm Z S hS]
  unfold Q
  rw [← (summable_Gv_norm Z S hS c v).tsum_sub (summable_Gv_sq Z S hS c v)]
  have hp : ∀ w : ℂ, ‖w‖^2-(w^2).re = 2*w.im^2 := by
    intro w
    rw [Complex.sq_norm, Complex.normSq_apply, sq, Complex.mul_re]
    ring
  simp_rw [hp]
  rw [tsum_mul_left]

/-- A residual coefficient vector, with the old coordinates chosen by elimination. -/
def residualLift (A : Matrix m m ℝ) (B : Matrix m n ℝ) (y : n → ℝ) : m ⊕ n → ℝ :=
  Sum.elim (-((A⁻¹*B) *ᵥ y)) y

omit [DecidableEq n] in
/-- Schur elimination is an exact return to the original form, without a sign premise. -/
theorem schur_pullback (A : Matrix m m ℝ) (B : Matrix m n ℝ) (D : Matrix n n ℝ)
    [Invertible A] (hA : A.IsHermitian) (y : n → ℝ) :
    quad (Matrix.fromBlocks A B Bᴴ D) (residualLift A B y) =
      quad (D-Bᴴ*A⁻¹*B) y := by
  have h := Matrix.schur_complement_eq₁₁ B D (-((A⁻¹*B) *ᵥ y)) y hA
  simpa only [star_trivial, neg_add_cancel, zero_vecMul, zero_dotProduct, zero_add,
    ← dotProduct_mulVec, quad, residualLift] using h

def old (S : ℝ) (c : m ⊕ n → ℝ) := (primeMatrix S c).toBlocks₁₁
def cross (S : ℝ) (c : m ⊕ n → ℝ) := (primeMatrix S c).toBlocks₁₂
def added (S : ℝ) (c : m ⊕ n → ℝ) := (primeMatrix S c).toBlocks₂₂

omit [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] in
theorem old_hermitian (S : ℝ) (hS : 0 < S) (c : m ⊕ n → ℝ) :
    (old S c).IsHermitian := by
  exact (primeMatrix_hermitian S hS c).submatrix Sum.inl

omit [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] in
theorem prime_blocks (S : ℝ) (hS : 0 < S) (c : m ⊕ n → ℝ) :
    Matrix.fromBlocks (old S c) (cross S c) (cross S c)ᴴ (added S c) =
      primeMatrix S c := by
  have hh := primeMatrix_hermitian S hS c
  ext i j
  cases i with
  | inl i => cases j <;> rfl
  | inr i =>
    cases j with
    | inl j => exact congrFun (congrFun hh (Sum.inr i)) (Sum.inl j)
    | inr j => rfl

omit [DecidableEq n] in
/-- The desired return on zeta: arithmetic Schur energy is exactly Q of its residual probe.
Invertibility of the old block is the only elimination hypothesis. -/
theorem prime_schur_return (S : ℝ) (hS : 0 < S) (c : m ⊕ n → ℝ)
    [Invertible (old S c)] (y : n → ℝ) :
    quad (added S c-(cross S c)ᴴ*(old S c)⁻¹*cross S c) y =
      Q ZetaSpectrum.spectrum.γ (Gv S c (residualLift (old S c) (cross S c) y)) := by
  rw [← schur_pullback _ _ _ (old_hermitian S hS c) y,
    prime_blocks S hS c, primeMatrix_eq_Wm S hS c, quad_Wm _ S hS]

omit [DecidableEq n] in
/-- Alicia's plus/minus reading survives the return exactly, with its negative square. -/
theorem prime_schur_hand (S : ℝ) (hS : 0 < S) (c : m ⊕ n → ℝ)
    [Invertible (old S c)] (y : n → ℝ) :
    let x := fun i => Gv S c (residualLift (old S c) (cross S c) y)
      (ZetaSpectrum.spectrum.γ i)
    quad (added S c-(cross S c)ᴴ*(old S c)⁻¹*cross S c) y =
      ∑' i, (‖x i + x (MirrorTate.mirrorInv ZetaSpectrum.spectrum i)‖^2 / 4
        - ‖x i - x (MirrorTate.mirrorInv ZetaSpectrum.spectrum i)‖^2 / 4) := by
  dsimp only
  rw [prime_schur_return S hS c y]
  unfold Q
  apply tsum_congr
  intro i
  rw [MirrorTate.mirrorInv_spec, Gv_conj, PresenceAlign.re_sq_polar]

/-- A return that covers every direction of a finite mirror transfers its local
positivity to fixedness. Coverage, not merely exact pullback, is essential. -/
theorem complete_return_iff_fixed {X U : Type*} [Fintype X] [DecidableEq X]
    (σ : X → X) (hinv : Function.Involutive σ) (T : U → (X → ℝ))
    (hcover : Function.Surjective T) :
    (∀ u, 0 ≤ CohomologyTransmission.mirrorEnergy σ (T u)) ↔ ∀ i, σ i=i := by
  rw [← CohomologyTransmission.mirror_nonnegative_iff_fixed σ hinv]
  constructor
  · intro h v
    obtain ⟨u, rfl⟩ := hcover v
    exact h u
  · intro h u
    exact h (T u)

/-- A model counterexample to dropping coverage: the constant directions see a
nonnegative swap-mirror energy, although the swap mirror moves a point.
This is a finite involution, not a counterexample about zeta. -/
theorem incomplete_positive_return :
    (∀ t : ℝ, 0 ≤ CohomologyTransmission.mirrorEnergy Bool.not (fun _ => t)) ∧
      Bool.not false ≠ false := by
  constructor
  · intro t
    simp only [CohomologyTransmission.mirrorEnergy, Fintype.sum_bool]
    nlinarith [sq_nonneg t]
  · decide

end Topimatic.EmergenceReturn
