/- Principal attachment: A12; location: Proof.
Used by the 33 anchors: none (outside the closure of the 33 anchors).
Role: support of A12, attached to its link of the schema path; not a proved step of the path. -/
import Proof.«7_The_E_cycle».«71_Presence».A13_02_Precision
import Proof.«8_AF».AF_05_CompositionContracts

/-! The cycle C closed onto E: the block of fixed points of `A13_02_Precision.lean` supplies the budget of edge A12.

A12 (`TopimaticsContracts.signed_budget_returns`) returns a finite Site certificate on every
nonzero residual, with arbitrary signs, as soon as a budget `κ − η²/a > 0` is supplied; its
statement notes that this budget remains to be produced for each block of ζ. Here:
* `coercive`: under Platt–Trudgian, if `tail(c_k) ≤ τ` and the capture of the block dominates
  `μ·Σ v_k²`, then `(μ − 2τ·card)·Σ v_k² ≤ Q(G)` on the whole block;
* `budget_A12`: for ζ, on a block `m ⊕ n` with `δ = μ − 2τ·card (m ⊕ n) > 0`, the three
  hypotheses of A12 hold with `a = δ`, `η = 0`, `κ = δ` and the exact link `C = old⁻¹·cross`;
  A12 therefore returns its certificate on every nonzero residual.

Scope: the chosen link is the exact one (zero error), so the budget equals `δ`. The condition
`μ > 2τ·card` remains to be established block by block; it is not proved for every block. -/

noncomputable section

open Matrix Topimatic

namespace Topimatic.BudgetA12

open RigidityFull EmergenceReturn SiteHandReturn Precision

variable {ι : Type*} {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- **The block is coercive.** Under Platt–Trudgian, the form dominates `(μ − 2τ·card)` times
the sum of squared coefficients. -/
theorem coercive (Z : Spectrum ι) {H : ℝ} (hPT : PlattTrudgian Z H) {S : ℝ}
    (hS : 0 < S) (c : n → ℝ) {τ μ : ℝ} (hτ0 : 0 ≤ τ) (hτ : ∀ k, tail Z S H (c k) ≤ τ)
    (hGam : ∀ v : n → ℝ, μ * ∑ k, v k ^ 2 ≤ quad (Gam Z S c) v) (v : n → ℝ) :
    (μ - 2 * τ * (Fintype.card n : ℝ)) * ∑ k, v k ^ 2 ≤ quad (Wm Z S c) v := by
  have h := precision Z hPT hS c v hτ
  have hm := mass_sq_le v
  have h1 : 2 * τ * (∑ k, |v k|) ^ 2 ≤ 2 * τ * ((Fintype.card n : ℝ) * ∑ k, v k ^ 2) :=
    mul_le_mul_of_nonneg_left hm (by positivity)
  have h3 := hGam v
  have e : (μ - 2 * τ * (Fintype.card n : ℝ)) * ∑ k, v k ^ 2
      = μ * ∑ k, v k ^ 2 - 2 * τ * ((Fintype.card n : ℝ) * ∑ k, v k ^ 2) := by ring
  rw [e]
  linarith

omit [DecidableEq n] in
/-- **The budget of A12, supplied by the block of fixed points.** For ζ, under Platt–Trudgian, on a block
`m ⊕ n` whose smallest capture `μ` exceeds `2τ·card (m ⊕ n)`, the signed return of A12 gives a
finite certificate on every nonzero residual. -/
theorem budget_A12 {H : ℝ} (hPT : PlattTrudgian ZetaSpectrum.spectrum H) {S : ℝ} (hS : 0 < S)
    (c : m ⊕ n → ℝ) [Invertible (old S c)] {τ μ : ℝ} (hτ0 : 0 ≤ τ)
    (hτ : ∀ k, tail ZetaSpectrum.spectrum S H (c k) ≤ τ)
    (hμ : 2 * τ * (Fintype.card (m ⊕ n) : ℝ) < μ)
    (hGam : ∀ v : m ⊕ n → ℝ, μ * ∑ k, v k ^ 2 ≤ quad (Gam ZetaSpectrum.spectrum S c) v)
    (y : n → ℝ) (hy : y ≠ 0) :
    ∃ k, 0 < lower S c (residualLift (old S c) (cross S c) y)
      (replay S c (residualLift (old S c) (cross S c) y) k) := by
  set δ : ℝ := μ - 2 * τ * (Fintype.card (m ⊕ n) : ℝ) with hδ
  have hδpos : 0 < δ := by rw [hδ]; linarith
  have hco : ∀ v : m ⊕ n → ℝ, δ * ∑ k, v k ^ 2 ≤ quad (primeMatrix S c) v := by
    intro v
    rw [primeMatrix_eq_Wm S hS]
    exact coercive ZetaSpectrum.spectrum hPT hS c hτ0 hτ hGam v
  -- the exact link: zero error
  have herr0 : CollectiveTransmission.error (old S c) (cross S c) ((old S c)⁻¹ * cross S c)
      = 0 := by
    unfold CollectiveTransmission.error
    rw [Matrix.mul_inv_cancel_left_of_invertible, sub_self]
  have hremEq : CollectiveTransmission.remainder (old S c) (cross S c)
      ((old S c)⁻¹ * cross S c) (added S c)
      = added S c - (cross S c)ᴴ * (old S c)⁻¹ * cross S c := by
    have h := CollectiveTransmission.residual_identity (old S c) (cross S c)
      ((old S c)⁻¹ * cross S c) (added S c) (old_hermitian S hS c)
    rw [herr0] at h
    simp only [Matrix.mul_zero, sub_zero] at h
    exact h.symm
  refine TopimaticsContracts.signed_budget_returns S hS c ((old S c)⁻¹ * cross S c) δ 0 δ hδpos
    (by simpa using hδpos) ?_ ?_ ?_ y hy
  · -- coercivity of the old block
    intro x
    have h := hco (Sum.elim x (0 : n → ℝ))
    have hq : quad (primeMatrix S c) (Sum.elim x (0 : n → ℝ)) = x ⬝ᵥ (old S c *ᵥ x) := by
      rw [← prime_blocks S hS c]
      simp [quad, Matrix.fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type]
    have hs : ∑ k, (Sum.elim x (0 : n → ℝ)) k ^ 2 = x ⬝ᵥ x := by
      simp [Fintype.sum_sum_type, dotProduct, sq]
    rw [hq, hs] at h
    exact h
  · -- zero error
    intro y'
    rw [herr0]
    simp
  · -- the remainder is the Schur complement, read on the whole block
    intro y'
    rw [hremEq]
    have hp := schur_pullback (old S c) (cross S c) (added S c) (old_hermitian S hS c) y'
    rw [prime_blocks S hS c] at hp
    have h := hco (residualLift (old S c) (cross S c) y')
    rw [hp] at h
    have hs : y' ⬝ᵥ y' ≤ ∑ k, (residualLift (old S c) (cross S c) y') k ^ 2 := by
      rw [Fintype.sum_sum_type]
      have h1 : 0 ≤ ∑ i, (residualLift (old S c) (cross S c) y') (Sum.inl i) ^ 2 :=
        Finset.sum_nonneg fun i _ => sq_nonneg _
      have h2 : ∑ j, (residualLift (old S c) (cross S c) y') (Sum.inr j) ^ 2 = y' ⬝ᵥ y' := by
        simp [residualLift, dotProduct, sq]
      linarith
    have h4 := mul_le_mul_of_nonneg_left hs hδpos.le
    exact h4.trans h

end Topimatic.BudgetA12

