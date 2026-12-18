/- Principal attachment: T11; location: Proof.
Used by the 33 anchors: none (the renormalisation theorem, read on the zeros of a spectrum). -/
import Proof.«6_The_C_cycle».«63_Transporting_the_margin».T11_03_LocalisationSchurBound

/-! # The renormalisation theorem, on the zeros

Let `F_i` (`i` in a finite set, placed at positions `p(i)`) be a family of wheels, and `W` their
matrix on the zeros, `W_ij = Σ_ρ Re(F_i(γ_ρ) F_j(γ_ρ))`, each series being summable. Let `(χ_w)` be
weights with `Σ_w χ_w(i)² = 1` and `Σ_w (χ_w(i) − χ_w(j))² ≤ L_χ² (p(i) − p(j))²`, and
`Σ_j (p(i) − p(j))² |W_ij| ≤ M` for every `i`, so that `β = (L_χ²/2) M`. Under the hypothesis `(H_E)`
that every window has smallest eigenvalue at least `μ + β`, every finite combination
`G = Σ a_i F_i` satisfies `Σ_ρ G(γ_ρ)² ≥ μ ‖a‖²` (Lemma L with the Schur bound).
`(H_E)` is a hypothesis of the statement, not a theorem. No `sorry`, no `axiom`. -/

open Complex

namespace Topimatic

variable {ι : Type*}

/-- The smoothed density of a finite combination is the form of the matrix of the wheels on the zeros. -/
theorem smoothedDensity_combination_eq_form {ι' : Type*} [Fintype ι'] (Z : Spectrum ι) (F : ι' → ℂ → ℂ)
    (hsum : ∀ i j, Summable (fun ρ => (F i (Z.γ ρ) * F j (Z.γ ρ)).re)) (a : ι' → ℝ) :
    Q Z.γ (fun z => ∑ i, (a i : ℂ) * F i z)
      = ∑ i, ∑ j, (∑' ρ, (F i (Z.γ ρ) * F j (Z.γ ρ)).re) * a i * a j := by
  unfold Q
  have hpt : ∀ ρ, ((∑ i, (a i : ℂ) * F i (Z.γ ρ)) ^ 2).re
      = ∑ i, ∑ j, a i * a j * (F i (Z.γ ρ) * F j (Z.γ ρ)).re := by
    intro ρ
    rw [sq, Finset.sum_mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show (a i : ℂ) * F i (Z.γ ρ) * ((a j : ℂ) * F j (Z.γ ρ))
        = ((a i * a j : ℝ) : ℂ) * (F i (Z.γ ρ) * F j (Z.γ ρ)) by push_cast; ring, Complex.re_ofReal_mul]
  simp only [hpt]
  rw [Summable.tsum_finsetSum fun i _ => summable_sum fun j _ => (hsum i j).mul_left _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Summable.tsum_finsetSum fun j _ => (hsum i j).mul_left _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [tsum_mul_left]; ring

/-- **The renormalisation theorem, on the zeros** (conditional on `(H_E)`). -/
theorem scale_positivity_zeta {κ ι' : Type*} [Fintype κ] [Fintype ι'] (Z : Spectrum ι)
    (F : ι' → ℂ → ℂ) (hsum : ∀ i j, Summable (fun ρ => (F i (Z.γ ρ) * F j (Z.γ ρ)).re))
    (χ : κ → ι' → ℝ) (p : ι' → ℝ) (μ Lχ M : ℝ) (hχ : ∀ i, ∑ w, χ w i ^ 2 = 1)
    (hLip : ∀ i j, ∑ w, (χ w i - χ w j) ^ 2 ≤ Lχ ^ 2 * (p i - p j) ^ 2)
    (hM : ∀ i, ∑ j, (p i - p j) ^ 2 * |∑' ρ, (F i (Z.γ ρ) * F j (Z.γ ρ)).re| ≤ M)
    (hHE : ∀ w (y : ι' → ℝ), (∀ i, χ w i = 0 → y i = 0) →
      (μ + Lχ ^ 2 / 2 * M) * ∑ i, y i ^ 2
        ≤ ∑ i, ∑ j, (∑' ρ, (F i (Z.γ ρ) * F j (Z.γ ρ)).re) * y i * y j)
    (a : ι' → ℝ) :
    μ * ∑ i, a i ^ 2 ≤ Q Z.γ (fun z => ∑ i, (a i : ℂ) * F i z) := by
  rw [smoothedDensity_combination_eq_form Z F hsum a]
  have hW : ∀ i j, (∑' ρ, (F i (Z.γ ρ) * F j (Z.γ ρ)).re) = ∑' ρ, (F j (Z.γ ρ) * F i (Z.γ ρ)).re :=
    fun i j => by simp only [mul_comm]
  have := localisation_lower_schur (fun i j => ∑' ρ, (F i (Z.γ ρ) * F j (Z.γ ρ)).re) hW χ p
    (μ + Lχ ^ 2 / 2 * M) Lχ M hχ hHE hLip hM a
  simpa using this


end Topimatic
