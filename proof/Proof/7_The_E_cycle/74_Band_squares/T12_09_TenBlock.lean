/- Principal attachment: T12; location: Proof.
Used by the 33 anchors: none (outside the closure of the 33 anchors).
Role: support of T12, attached to its link of the schema path; not a proved step of the path. -/
import Proof.«7_The_E_cycle».«74_Band_squares».T12_08_ConcreteBlock
import Proof.«7_The_E_cycle».«74_Band_squares».T12_07_VandermondeMargin

/-! Two concrete blocks of ten terms for ζ, with arbitrary signs.

Named hypothesis `TenZeros`: the first ten zeros, each within `1/200` of its center, from the
published ordinates (Odlyzko's tables, LMFDB): 14.134725…, 21.022040…, 25.010858…, 30.424876…,
32.935062…, 37.586178…, 40.918719…, 43.327073…, 48.005151…, 49.773832…. Not proved in Lean.

* `block_ten_zeros_quarter`: ten terms placed on the first ten zeros; for `H ≥ 80` and
  `1/10 ≤ S ≤ 1/2`, `(1/4)·Σ v² ≤ quad (primeMatrix S centres10) v`.
* `dense_block_ten`: ten tight terms, centers `14 + k/10` (`k = 0, …, 9`), width `S = 1/2`;
  for `H ≥ 95`, `0 ≤ quad (primeMatrix (1/2) centres) v`. The window of centers `[14, 14.9]`
  contains only one zero; the other nine witnesses are taken higher up. -/

noncomputable section

open Matrix Topimatic Complex

namespace Topimatic.TenBlock

open RigidityFull EmergenceReturn Precision TauMuBounds DenseBlocks SeparatedMargin VandermondeMargin

/-- Midpoints of the certified intervals of the first ten zeros. -/
def centres10 : Fin 10 → ℝ :=
  ![2827 / 200, 4205 / 200, 5003 / 200, 6085 / 200, 6587 / 200, 7517 / 200, 8183 / 200,
    8665 / 200, 9601 / 200, 9955 / 200]

/-- The first ten zeros, each within `1/200` of its center. -/
def TenZeros : Prop := ∃ t : Fin 10 → ℝ,
  (∀ k, riemannZeta (1 / 2 + (t k : ℂ) * I) = 0) ∧ ∀ k, |t k - centres10 k| ≤ 1 / 200

lemma centers10_bounds (k : Fin 10) : 14 + 1 / 10 ≤ centres10 k ∧ centres10 k ≤ 49 + 9 / 10 := by
  fin_cases k <;> simp [centres10] <;> constructor <;> norm_num

lemma centers10_sep (k l : Fin 10) (hkl : k ≠ l) :
    (177 / 100 : ℝ) ≤ |centres10 k - centres10 l| := by
  fin_cases k <;> fin_cases l <;> first
    | exact absurd rfl hkl
    | (simp [centres10]; rw [le_abs]; norm_num)

/-- The witnesses in the spectrum of ζ, with their real parts. -/
lemma witnesses (hZ : TenZeros) : ∃ (t : Fin 10 → ℝ) (z : Fin 10 → ZetaSpectrum.Idx),
    (∀ k, (ZetaSpectrum.spectrum.γ (z k)).re = t k) ∧ ∀ k, |t k - centres10 k| ≤ 1 / 200 := by
  obtain ⟨t, hzero, hprox⟩ := hZ
  have hNT : ∀ k, ZetaSpectrum.IsNT (1 / 2 + (t k : ℂ) * I) := fun k =>
    ⟨hzero k, by simp, by simp; norm_num⟩
  refine ⟨t, fun k => ZetaSpectrum.pt (hNT k), fun k => ?_, hprox⟩
  show (ZetaSpectrum.gam (ZetaSpectrum.pt (hNT k))).re = t k
  unfold ZetaSpectrum.gam ZetaSpectrum.pt
  simp

/-! ### Ten terms on ten zeros -/

lemma margin10_ge {S : ℝ} (hS1 : 1 / 10 ≤ S) (hS2 : S ≤ 1 / 2) :
    (13 / 20 : ℝ) ≤ Real.exp (-((1 / 200 : ℝ) ^ 2) / (2 * S ^ 2))
      - ((Fintype.card (Fin 10) : ℝ) - 1)
        * Real.exp (-((177 / 100 - 1 / 200 : ℝ) ^ 2) / (2 * S ^ 2)) := by
  have hS : 0 < S := by linarith
  have hS2' : (0 : ℝ) < 2 * S ^ 2 := by positivity
  have hSsq1 : S ^ 2 ≤ 1 / 4 := by nlinarith
  have hSsq2 : (1 / 100 : ℝ) ≤ S ^ 2 := by nlinarith
  have hA : -(1 / 800 : ℝ) ≤ -((1 / 200 : ℝ) ^ 2) / (2 * S ^ 2) := by
    rw [le_div_iff₀ hS2']; nlinarith
  have hdiag : (799 / 800 : ℝ) ≤ Real.exp (-((1 / 200 : ℝ) ^ 2) / (2 * S ^ 2)) := by
    have := Real.add_one_le_exp (-((1 / 200 : ℝ) ^ 2) / (2 * S ^ 2))
    linarith
  set B : ℝ := (177 / 100 - 1 / 200 : ℝ) ^ 2 / (2 * S ^ 2) with hBdef
  have hB : (623 / 100 : ℝ) ≤ B := by
    rw [hBdef, le_div_iff₀ hS2']; nlinarith
  have hexp : Real.exp (-((177 / 100 - 1 / 200 : ℝ) ^ 2) / (2 * S ^ 2)) ≤ 1 / 26 := by
    rw [neg_div, ← hBdef, Real.exp_neg]
    have h1 : (26 : ℝ) ≤ Real.exp B := by
      have := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ B by linarith)
      nlinarith
    rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith
  have hcard : (Fintype.card (Fin 10) : ℝ) = 10 := by simp
  rw [hcard]
  linarith

/-- **Ten terms on the first ten zeros of ζ**, arbitrary signs, `1/10 ≤ S ≤ 1/2`. -/
theorem block_ten_zeros_quarter {H S : ℝ} (hH : 80 ≤ H)
    (hPT : PlattTrudgian ZetaSpectrum.spectrum H)
    (hC : TrudgianWindowCount ZetaSpectrum.spectrum nuTrudgian H)
    (hZ : TenZeros) (hS1 : 1 / 10 ≤ S) (hS2 : S ≤ 1 / 2) (v : Fin 10 → ℝ) :
    1 / 4 * ∑ k, v k ^ 2 ≤ quad (primeMatrix S centres10) v := by
  have hS : 0 < S := by linarith
  have hpi : 2 * Real.pi ≤ H := by linarith [Real.pi_lt_d2]
  obtain ⟨t, z, hγ, hprox⟩ := witnesses hZ
  have hν : ∀ j : ℕ, 0 ≤ nuTrudgian (H + j) := fun j => by
    have := nuTrudgian_ge_one (show 2 * Real.pi ≤ H + j by
      linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
    linarith
  have hsum : Summable (fun j : ℕ =>
      nuTrudgian (H + j) * Real.exp (-((H - 50) + j) ^ 2 / S ^ 2)) := by
    have := nuTrudgian_summable hpi 0 (H - 50) S hS
    simpa only [zero_sub] using this
  have hcabs : ∀ k, |centres10 k| ≤ 50 := fun k => by
    have := centers10_bounds k
    rw [abs_le]; constructor <;> linarith [this.1, this.2]
  have hm := margin10_ge hS1 hS2
  have hbloc := separated_block_blessed ZetaSpectrum.spectrum (ν := nuTrudgian) (L := H - 50)
    (δ := 1 / 200) (g := 177 / 100) hPT hC hS (by linarith) hν hsum (by norm_num) (by norm_num)
    centres10 (fun k => by linarith [hcabs k]) z
    (fun k => by
      rw [hγ k]
      have h1 : |t k| ≤ |t k - centres10 k| + |centres10 k| := by
        have := abs_add_le (t k - centres10 k) (centres10 k)
        rwa [sub_add_cancel] at this
      linarith [hprox k, hcabs k])
    (fun k => by rw [hγ k]; exact hprox k)
    centers10_sep (by linarith) v
  rw [primeMatrix_eq_Wm S hS]
  have hs : 0 ≤ ∑ k, v k ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
  set m : ℝ := Real.exp (-((1 / 200 : ℝ) ^ 2) / (2 * S ^ 2))
      - ((Fintype.card (Fin 10) : ℝ) - 1)
        * Real.exp (-((177 / 100 - 1 / 200 : ℝ) ^ 2) / (2 * S ^ 2)) with hmdef
  have hm2 : (169 / 400 : ℝ) ≤ m ^ 2 := by nlinarith
  have hcard : (Fintype.card (Fin 10) : ℝ) = 10 := by simp
  -- ε
  have hε := ConcreteBlock.eps_le (H := H) (L := H - 50) (S := S) (by linarith) hS1 (by linarith) (by linarith)
  set u : ℝ := H - 50 with hu
  have hu30 : 30 ≤ u := by rw [hu]; linarith
  have hx1 : 30 * u - 25 ≤ u ^ 2 - 25 := by nlinarith
  have hx2 : 875 * (u ^ 2 - 25) ≤ (u ^ 2 - 25) ^ 2 := by nlinarith
  have hexp : 1 + (u ^ 2 - 25) + (u ^ 2 - 25) ^ 2 / 2 ≤ Real.exp (u ^ 2 - 25) :=
    Real.quadratic_le_exp_of_nonneg (by nlinarith)
  have hbig : 1650 * (u + 51) ≤ Real.exp (u ^ 2 - 25) := by nlinarith
  have hinv : Real.exp (25 - u ^ 2) * Real.exp (u ^ 2 - 25) = 1 := by
    rw [← Real.exp_add]; simp
  have hE : 0 < Real.exp (25 - u ^ 2) := Real.exp_pos _
  have hsmall : 28 * (H + 1) * Real.exp (25 - u ^ 2) ≤ 69 / 4000 := by
    have hH1 : H + 1 = u + 51 := by rw [hu]; ring
    rw [hH1]
    nlinarith [mul_le_mul_of_nonneg_left hbig hE.le]
  have hle : 1 / 4 * ∑ k, v k ^ 2
      ≤ (m ^ 2 - thmQV_eps nuTrudgian H S u * (Fintype.card (Fin 10) : ℝ)) * ∑ k, v k ^ 2 := by
    refine mul_le_mul_of_nonneg_right ?_ hs
    rw [hcard]; linarith
  exact hle.trans hbloc

/-! ### Ten tight terms near the first zero -/

/-- The coefficient of the dense block is nonnegative as soon as `10·ε ≤ exp(−5510)`. -/
lemma dense_coef_nonneg {e : ℝ} (he : e * 10 ≤ Real.exp (-5510)) :
    0 ≤ (Real.exp (-((36 : ℝ) ^ 2) / (2 * (1 / 2 : ℝ) ^ 2))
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
  rw [hA, sub_nonneg]
  refine he.trans ?_
  rw [le_div_iff₀ hDpos]
  calc Real.exp (-5510) * D ≤ Real.exp (-5510) * Real.exp 320 :=
        mul_le_mul_of_nonneg_left hDle (Real.exp_pos _).le
    _ = Real.exp (-5190) := by rw [← Real.exp_add]; norm_num
    _ ≤ Real.exp (-5188) := Real.exp_le_exp.mpr (by norm_num)

/-- **Ten tight terms near the first zero of ζ**, centers `14 + k/10`, width `1/2`, arbitrary
signs: the prime form is nonnegative. -/
theorem dense_block_ten {H : ℝ} (hH : 95 ≤ H)
    (hPT : PlattTrudgian ZetaSpectrum.spectrum H)
    (hC : TrudgianWindowCount ZetaSpectrum.spectrum nuTrudgian H)
    (hZ : TenZeros) (v : Fin 10 → ℝ) :
    0 ≤ quad (primeMatrix (1 / 2) (fun k : Fin 10 => (14 : ℝ) + (k : ℕ) * (1 / 10))) v := by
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
  refine le_trans ?_ hbloc
  refine mul_nonneg ?_ (Finset.sum_nonneg fun k _ => sq_nonneg _)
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
  have := dense_coef_nonneg h10
  simpa using this

end Topimatic.TenBlock

