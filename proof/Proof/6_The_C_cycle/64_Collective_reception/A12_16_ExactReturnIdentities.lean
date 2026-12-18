/- Principal attachment: A12; location: Proof.
Used by the 33 anchors: none (the exact return to Presence: the connection, the defect identity
and the strictly positive reference). -/
import Proof.«6_The_C_cycle».«64_Collective_reception».A12_12_SchurMirrorIdentity
import Proof.«1_Framework».T01_04_UnboundedZeros

/-! # The exact return to Presence: the three remaining identities

For the arithmetic matrix of the translates with blocks `A` (old), `B` (cross), `D` (added), `A`
invertible, and `y ↦ Ly = (−A⁻¹By, y)`, `x_ρ = G_y(γ_ρ)`:
* `connection_invariant`, `connection_return`: for every proposed connection `C`, with
  `E = B − AC` and `K = D − BᵀC − CᵀB + CᵀAC`, `K − EᵀA⁻¹E = D − BᵀA⁻¹B`, so
  `yᵀ(K − EᵀA⁻¹E)y = Q_ζ(G_y)`;
* `return_defect`: `Σ_ρ ‖x_ρ‖² − yᵀS_res y = 2 Σ_ρ (Im x_ρ)²`;
* `return_reference_pos`: for distinct centres and `y ≠ 0`, the reference `Σ_ρ ‖x_ρ‖²` is strictly
  positive without RH, and `|yᵀS_res y|` does not exceed it.
No `sorry`, no `axiom`. -/

open Matrix

namespace Topimatic.EmergenceReturn

open RigidityFull

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

omit [Fintype n] [DecidableEq n] in
/-- **The connection does not change the residual.** -/
theorem connection_invariant (A : Matrix m m ℝ) (B : Matrix m n ℝ) (D : Matrix n n ℝ)
    [Invertible A] (hA : Aᴴ = A) (C : Matrix m n ℝ) :
    (D - Bᴴ * C - Cᴴ * B + Cᴴ * A * C) - (B - A * C)ᴴ * A⁻¹ * (B - A * C)
      = D - Bᴴ * A⁻¹ * B := by
  rw [conjTranspose_sub, conjTranspose_mul, hA]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc,
    Matrix.inv_mul_cancel_left_of_invertible]
  have h2 : Cᴴ * (A * (A⁻¹ * B)) = Cᴴ * B := by rw [Matrix.mul_inv_cancel_left_of_invertible]
  rw [h2]
  abel

omit [DecidableEq n] in
/-- **Every connection gives the same return.** -/
theorem connection_return (S : ℝ) (hS : 0 < S) (c : m ⊕ n → ℝ) [Invertible (old S c)]
    (C : Matrix m n ℝ) (y : n → ℝ) :
    quad ((added S c - (cross S c)ᴴ * C - Cᴴ * cross S c + Cᴴ * old S c * C)
        - (cross S c - old S c * C)ᴴ * (old S c)⁻¹ * (cross S c - old S c * C)) y
      = Q ZetaSpectrum.spectrum.γ (Gv S c (residualLift (old S c) (cross S c) y)) := by
  rw [connection_invariant (old S c) (cross S c) (added S c) (old_hermitian S hS c) C]
  exact prime_schur_return S hS c y

omit [DecidableEq n] in
/-- **The defect of the return.** -/
theorem return_defect (S : ℝ) (hS : 0 < S) (c : m ⊕ n → ℝ) [Invertible (old S c)] (y : n → ℝ) :
    (∑' i, ‖Gv S c (residualLift (old S c) (cross S c) y) (ZetaSpectrum.spectrum.γ i)‖ ^ 2)
        - quad (added S c - (cross S c)ᴴ * (old S c)⁻¹ * cross S c) y
      = 2 * ∑' i, (Gv S c (residualLift (old S c) (cross S c) y)
          (ZetaSpectrum.spectrum.γ i)).im ^ 2 := by
  set v := residualLift (old S c) (cross S c) y
  rw [prime_schur_return S hS c y]
  unfold Q
  have hn := summable_Gv_norm ZetaSpectrum.spectrum S hS c v
  have hq := summable_Gv_sq ZetaSpectrum.spectrum S hS c v
  rw [← hn.tsum_sub hq, ← tsum_mul_left]
  refine tsum_congr fun i => ?_
  set z := Gv S c v (ZetaSpectrum.spectrum.γ i)
  have : (z ^ 2).re = z.re ^ 2 - z.im ^ 2 := by rw [sq, Complex.mul_re]; ring
  rw [this, Complex.sq_norm, Complex.normSq_apply]
  ring

/-- **The reference is strictly positive, without RH, and dominates the return.** -/
theorem return_reference_pos (S : ℝ) (hS : 0 < S) (c : m ⊕ n → ℝ) [Invertible (old S c)]
    (hc : Function.Injective c) (y : n → ℝ) (hy : y ≠ 0) :
    0 < ∑' i, ‖Gv S c (residualLift (old S c) (cross S c) y) (ZetaSpectrum.spectrum.γ i)‖ ^ 2 ∧
      |quad (added S c - (cross S c)ᴴ * (old S c)⁻¹ * cross S c) y|
        ≤ ∑' i, ‖Gv S c (residualLift (old S c) (cross S c) y) (ZetaSpectrum.spectrum.γ i)‖ ^ 2 := by
  set v := residualLift (old S c) (cross S c) y
  have hn := summable_Gv_norm ZetaSpectrum.spectrum S hS c v
  have hv : v ≠ 0 := by
    intro h
    apply hy
    funext k
    have := congrFun h (Sum.inr k)
    simpa [v, residualLift] using this
  obtain ⟨i, hi⟩ := exists_Gv_ne ZetaSpectrum.spectrum (ZeroHeights.zerosUnbounded _) S hS c hc v hv
  refine ⟨hn.tsum_pos (fun j => by positivity) i (pow_pos (norm_pos_iff.mpr hi) 2), ?_⟩
  rw [prime_schur_return S hS c y]
  exact form_abs_le _ _ hn


end Topimatic.EmergenceReturn
