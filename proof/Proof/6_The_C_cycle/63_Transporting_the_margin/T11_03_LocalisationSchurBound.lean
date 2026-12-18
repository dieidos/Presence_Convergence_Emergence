/- Principal attachment: T11; location: Proof.
Used by the 33 anchors: none (Lemma L with the Schur bound of the overlap remainder). -/
import Proof.«1_Framework».T01_01_Foundation

/-! # Lemma L: the Schur bound of the overlap remainder

Let `W` be a real symmetric matrix on a finite set of indices placed at real positions `p(i)`, and
`χ_w` weights with `Σ_w χ_w(i)² = 1` and `Σ_w (χ_w(i) − χ_w(j))² ≤ L_χ² (p(i) − p(j))²`. If
`Σ_j (p(i) − p(j))² |W_ij| ≤ M` for every `i` and every window `W_w` satisfies `λ ‖y‖² ≤ yᵀWy` on
its support, then `λ_min(W) ≥ λ − (L_χ²/2) M`. Proof: the identity of `localisation_identity`, and
Schur's test on the remainder `R_ij = ½ Σ_w (χ_w(i) − χ_w(j))² W_ij`. No `sorry`, no `axiom`. -/

namespace Topimatic

/-- **Schur's test on the overlap remainder.** -/
theorem localisation_remainder_schur {κ ι' : Type*} [Fintype κ] [Fintype ι']
    (W : ι' → ι' → ℝ) (hW : ∀ i j, W i j = W j i) (χ : κ → ι' → ℝ) (p : ι' → ℝ) (Lχ M : ℝ)
    (hLip : ∀ i j, ∑ w, (χ w i - χ w j) ^ 2 ≤ Lχ ^ 2 * (p i - p j) ^ 2)
    (hM : ∀ i, ∑ j, (p i - p j) ^ 2 * |W i j| ≤ M) (x : ι' → ℝ) :
    |∑ i, ∑ j, (1 / 2 * ∑ w, (χ w i - χ w j) ^ 2) * W i j * x i * x j|
      ≤ Lχ ^ 2 / 2 * M * ∑ i, x i ^ 2 := by
  set b : ι' → ι' → ℝ := fun i j => Lχ ^ 2 / 2 * ((p i - p j) ^ 2 * |W i j|) with hb
  have hbsym : ∀ i j, b i j = b j i := by
    intro i j; simp only [hb]; rw [hW i j]; ring
  have hb0 : ∀ i j, 0 ≤ b i j := by
    intro i j; simp only [hb]
    have : 0 ≤ Lχ ^ 2 * ((p i - p j) ^ 2 * |W i j|) := by positivity
    linarith
  have hterm : ∀ i j, |(1 / 2 * ∑ w, (χ w i - χ w j) ^ 2) * W i j * x i * x j|
      ≤ b i j * ((x i ^ 2 + x j ^ 2) / 2) := by
    intro i j
    have hs0 : 0 ≤ ∑ w, (χ w i - χ w j) ^ 2 := Finset.sum_nonneg fun w _ => sq_nonneg _
    have h1 : |(1 / 2 * ∑ w, (χ w i - χ w j) ^ 2) * W i j| ≤ b i j := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      simp only [hb]
      have := mul_le_mul_of_nonneg_right (hLip i j) (abs_nonneg (W i j))
      nlinarith [this]
    have h2 : |x i * x j| ≤ (x i ^ 2 + x j ^ 2) / 2 := by
      rw [abs_mul]
      nlinarith [sq_nonneg (|x i| - |x j|), sq_abs (x i), sq_abs (x j)]
    rw [show (1 / 2 * ∑ w, (χ w i - χ w j) ^ 2) * W i j * x i * x j
        = ((1 / 2 * ∑ w, (χ w i - χ w j) ^ 2) * W i j) * (x i * x j) by ring, abs_mul]
    exact mul_le_mul h1 h2 (abs_nonneg _) (hb0 i j)
  calc |∑ i, ∑ j, (1 / 2 * ∑ w, (χ w i - χ w j) ^ 2) * W i j * x i * x j|
      ≤ ∑ i, ∑ j, |(1 / 2 * ∑ w, (χ w i - χ w j) ^ 2) * W i j * x i * x j| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, b i j * ((x i ^ 2 + x j ^ 2) / 2) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
    _ = ∑ i, ∑ j, b i j * x i ^ 2 := by
        have hsplit : ∑ i, ∑ j, b i j * ((x i ^ 2 + x j ^ 2) / 2)
            = (∑ i, ∑ j, b i j * x i ^ 2) / 2 + (∑ i, ∑ j, b i j * x j ^ 2) / 2 := by
          rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
        have hswap : ∑ i, ∑ j, b i j * x j ^ 2 = ∑ i, ∑ j, b i j * x i ^ 2 := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hbsym]
        rw [hsplit, hswap]; ring
    _ = ∑ i, x i ^ 2 * ∑ j, b i j := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    _ ≤ ∑ i, x i ^ 2 * (Lχ ^ 2 / 2 * M) := by
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        simp only [hb]
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hM i) (by positivity)
    _ = Lχ ^ 2 / 2 * M * ∑ i, x i ^ 2 := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring

/-- **Lemma L, with the Schur bound.** `λ_min(W) ≥ λ − (L_χ²/2) M`. -/
theorem localisation_lower_schur {κ ι' : Type*} [Fintype κ] [Fintype ι']
    (W : ι' → ι' → ℝ) (hW : ∀ i j, W i j = W j i) (χ : κ → ι' → ℝ) (p : ι' → ℝ)
    (lam Lχ M : ℝ) (hχ : ∀ i, ∑ w, χ w i ^ 2 = 1)
    (hloc : ∀ w (y : ι' → ℝ), (∀ i, χ w i = 0 → y i = 0) →
      lam * ∑ i, y i ^ 2 ≤ ∑ i, ∑ j, W i j * y i * y j)
    (hLip : ∀ i j, ∑ w, (χ w i - χ w j) ^ 2 ≤ Lχ ^ 2 * (p i - p j) ^ 2)
    (hM : ∀ i, ∑ j, (p i - p j) ^ 2 * |W i j| ≤ M) (x : ι' → ℝ) :
    (lam - Lχ ^ 2 / 2 * M) * ∑ i, x i ^ 2 ≤ ∑ i, ∑ j, W i j * x i * x j :=
  localisation_lower W χ x lam (Lχ ^ 2 / 2 * M) hχ hloc
    (localisation_remainder_schur W hW χ p Lχ M hLip hM x)


end Topimatic
