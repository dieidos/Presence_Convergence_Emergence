/- Principal attachment: T12; location: Proof.
Used by the 33 anchors: none (ten tight terms give a positive definite form). -/
import Proof.«7_The_E_cycle».«74_Band_squares».T12_09_TenBlock

/-! # Ten tight terms: a positive definite form

The coefficient of the dense block is strictly positive, so the prime form of the ten tight terms is
positive definite, not only nonnegative. No `sorry`, no `axiom`. -/

open Matrix Topimatic Complex

namespace Topimatic.TenBlock

open RigidityFull EmergenceReturn Precision TauMuBounds DenseBlocks SeparatedMargin VandermondeMargin

/-- The coefficient of the dense block is positive as soon as `10·ε ≤ exp(−5510)`. -/
lemma dense_coef_pos {e : ℝ} (he : e * 10 ≤ Real.exp (-5510)) :
    0 < (Real.exp (-((36 : ℝ) ^ 2) / (2 * (1 / 2 : ℝ) ^ 2))
          * Real.exp (-((10 : ℝ) * (1 / 10)) ^ 2 / (2 * (1 / 2 : ℝ) ^ 2))) ^ 2
        / ((10 : ℝ) ^ 2 * (((1 + Real.exp (36 * (1 / 10) / (1 / 2 : ℝ) ^ 2))
            / (44 / 25 * (1 / 10) / (1 / 2 : ℝ) ^ 2)) ^ (10 - 1)) ^ 2) - e * 10 := by
  have hA : (Real.exp (-((36 : ℝ) ^ 2) / (2 * (1 / 2 : ℝ) ^ 2))
        * Real.exp (-((10 : ℝ) * (1 / 10)) ^ 2 / (2 * (1 / 2 : ℝ) ^ 2))) ^ 2
      = Real.exp (-5188) := by
    rw [← Real.exp_add, ← Real.exp_nat_mul]
    congr 1
    norm_num
  set X : ℝ := Real.exp (36 * (1 / 10) / (1 / 2 : ℝ) ^ 2) with hX
  have hXb : X ≤ Real.exp 15 := Real.exp_le_exp.mpr (by norm_num)
  have hX1 : 1 ≤ X := by
    rw [hX, ← Real.exp_zero]; exact Real.exp_le_exp.mpr (by norm_num)
  have he2 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have hfac : (1 + X) / (44 / 25 * (1 / 10) / (1 / 2 : ℝ) ^ 2) ≤ Real.exp 17 := by
    rw [div_le_iff₀ (by norm_num)]
    have h17 : Real.exp 17 = Real.exp 2 * Real.exp 15 := by rw [← Real.exp_add]; norm_num
    rw [h17]
    have hp : 0 < Real.exp 15 := Real.exp_pos _
    nlinarith [mul_le_mul he2 hXb (by linarith) (by linarith : (0 : ℝ) ≤ Real.exp 2)]
  have hfac0 : 0 ≤ (1 + X) / (44 / 25 * (1 / 10) / (1 / 2 : ℝ) ^ 2) := by positivity
  have hpow : (((1 + X) / (44 / 25 * (1 / 10) / (1 / 2 : ℝ) ^ 2)) ^ (10 - 1)) ^ 2
      ≤ Real.exp 306 := by
    rw [← pow_mul]
    calc ((1 + X) / (44 / 25 * (1 / 10) / (1 / 2 : ℝ) ^ 2)) ^ ((10 - 1) * 2)
        ≤ Real.exp 17 ^ ((10 - 1) * 2) := pow_le_pow_left₀ hfac0 hfac _
      _ = Real.exp 306 := by rw [← Real.exp_nat_mul]; congr 1; norm_num
  have h100 : (10 : ℝ) ^ 2 ≤ Real.exp 14 := by
    have := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 14 by norm_num)
    norm_num at this ⊢
    linarith
  set D : ℝ := (10 : ℝ) ^ 2 * (((1 + X) / (44 / 25 * (1 / 10) / (1 / 2 : ℝ) ^ 2)) ^ (10 - 1)) ^ 2
    with hD
  have hDpos : 0 < D := by rw [hD]; positivity
  have hDle : D ≤ Real.exp 320 := by
    have h320 : Real.exp 320 = Real.exp 14 * Real.exp 306 := by rw [← Real.exp_add]; norm_num
    rw [h320, hD]
    exact mul_le_mul h100 hpow (by positivity) (Real.exp_pos _).le
  rw [hA, sub_pos]
  refine lt_of_le_of_lt he ?_
  rw [lt_div_iff₀ hDpos]
  calc Real.exp (-5510) * D ≤ Real.exp (-5510) * Real.exp 320 :=
        mul_le_mul_of_nonneg_left hDle (Real.exp_pos _).le
    _ = Real.exp (-5190) := by rw [← Real.exp_add]; norm_num
    _ < Real.exp (-5188) := Real.exp_lt_exp.mpr (by norm_num)

/-- **Ten tight terms near the first zero of ζ**, centers `14 + k/10`, width `1/2`, arbitrary
signs: the prime form is positive definite. -/
theorem dense_block_ten_pos {H : ℝ} (hH : 95 ≤ H)
    (hPT : PlattTrudgian ZetaSpectrum.spectrum H)
    (hC : TrudgianWindowCount ZetaSpectrum.spectrum nuTrudgian H)
    (hZ : TenZeros) (v : Fin 10 → ℝ) (hv : v ≠ 0) :
    0 < quad (primeMatrix (1 / 2) (fun k : Fin 10 => (14 : ℝ) + (k : ℕ) * (1 / 10))) v := by
  have hpi : 2 * Real.pi ≤ H := by linarith [Real.pi_lt_d2]
  obtain ⟨t, z, hγ, hprox⟩ := witnesses hZ
  have hν : ∀ j : ℕ, 0 ≤ nuTrudgian (H + j) := fun j => by
    have := nuTrudgian_ge_one (show 2 * Real.pi ≤ H + j by
      linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
    linarith
  have hsum : Summable (fun j : ℕ =>
      nuTrudgian (H + j) * Real.exp (-((H - 15) + j) ^ 2 / (1 / 2 : ℝ) ^ 2)) := by
    have := nuTrudgian_summable hpi 0 (H - 15) (1 / 2) (by norm_num)
    simpa only [zero_sub] using this
  have ht : ∀ k, 14 ≤ t k ∧ t k ≤ 50 := fun k => by
    have h1 := abs_le.mp (hprox k)
    have h2 := centers10_bounds k
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hgap : ∀ i j : Fin 10, i ≠ j → (44 / 25 : ℝ) ≤ |t i - t j| := by
    intro i j hij
    have h1 := centers10_sep i j hij
    have h2 : |centres10 i - centres10 j|
        ≤ |centres10 i - t i| + |t i - t j| + |t j - centres10 j| := by
      have a := abs_sub_le (centres10 i) (t i) (centres10 j)
      have b := abs_sub_le (t i) (t j) (centres10 j)
      linarith
    have h3 : |centres10 i - t i| ≤ 1 / 200 := by rw [abs_sub_comm]; exact hprox i
    linarith [hprox j]
  have hbloc := regular_block_gap ZetaSpectrum.spectrum (ν := nuTrudgian) (S := 1 / 2)
    (L := H - 15) (N := 10) hPT hC (by norm_num) (by linarith) hν hsum (14 : ℝ) (h := 1 / 10)
    (R := 36) (g := 44 / 25) (by norm_num) (by norm_num)
    (fun k => by
      have hk : ((k : ℕ) : ℝ) ≤ 9 := by exact_mod_cast Nat.lt_succ_iff.mp k.2
      have hk0 : (0 : ℝ) ≤ ((k : ℕ) : ℝ) := Nat.cast_nonneg _
      rw [abs_le]; constructor <;> linarith)
    z (fun k => by rw [hγ k, abs_le]; constructor <;> linarith [(ht k).1, (ht k).2])
    (fun j => by rw [hγ j]; exact (ht j).1)
    (fun j => by rw [hγ j]; linarith [(ht j).2])
    (fun i j hij => by rw [hγ i, hγ j]; exact hgap i j hij) v
  rw [primeMatrix_eq_Wm (1 / 2) (by norm_num)]
  refine lt_of_lt_of_le ?_ hbloc
  have hvpos : 0 < ∑ k, v k ^ 2 := by
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hv
    exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨k, Finset.mem_univ k, by simp only [Pi.zero_apply] at hk; positivity⟩
  refine mul_pos ?_ hvpos
  -- ε
  have hε := ConcreteBlock.eps_le (H := H) (L := H - 15) (S := 1 / 2) (by linarith) (by norm_num) (by norm_num)
    (by linarith)
  set u : ℝ := H - 15 with hu
  have hu80 : 80 ≤ u := by rw [hu]; linarith
  have hx1 : 80 * u - 5535 ≤ u ^ 2 - 5535 := by nlinarith
  have hx0 : (865 : ℝ) ≤ u ^ 2 - 5535 := by nlinarith
  have hx2 : 865 * (u ^ 2 - 5535) ≤ (u ^ 2 - 5535) ^ 2 := by nlinarith
  have hexp : 1 + (u ^ 2 - 5535) + (u ^ 2 - 5535) ^ 2 / 2 ≤ Real.exp (u ^ 2 - 5535) :=
    Real.quadratic_le_exp_of_nonneg (by linarith)
  have hbig : 280 * (u + 16) ≤ Real.exp (u ^ 2 - 5535) := by nlinarith
  have hsplit : Real.exp (25 - u ^ 2) * Real.exp (u ^ 2 - 5535) = Real.exp (-5510) := by
    rw [← Real.exp_add]; congr 1; ring
  have hE : 0 < Real.exp (25 - u ^ 2) := Real.exp_pos _
  have h10 : thmQV_eps nuTrudgian H (1 / 2) u * 10 ≤ Real.exp (-5510) := by
    have hH1 : H + 1 = u + 16 := by rw [hu]; ring
    rw [hH1] at hε
    nlinarith [mul_le_mul_of_nonneg_left hbig hE.le]
  have := dense_coef_pos h10
  simpa using this


end Topimatic.TenBlock
