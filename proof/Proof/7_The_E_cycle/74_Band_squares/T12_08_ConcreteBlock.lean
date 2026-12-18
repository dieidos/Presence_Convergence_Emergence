/- Principal attachment: T12; location: Proof.
Used by the 33 anchors: none (outside the closure of the 33 anchors).
Role: support of T12, attached to its link of the schema path; not a proved step of the path. -/
import Proof.«7_The_E_cycle».«74_Band_squares».T12_06_SeparatedMargin

/-! The four centers of a concrete block of ζ (midpoints of the published ordinates of the first
four zeros: Odlyzko's tables, LMFDB), and the numerical bound `eps_le`: `ε_S(L) ≤ 28·(H + 1)·exp(25 − L²)` for
`H ≥ 32`, `L ≥ 1`. The block theorems on the first four zeros, with their named hypothesis,
are not part of the proof. -/

noncomputable section

open Matrix Topimatic Complex

namespace Topimatic.ConcreteBlock

open RigidityFull EmergenceReturn Precision TauMuBounds DenseBlocks SeparatedMargin

/-- The centers: midpoints of the certified intervals of the first four zeros. -/
def centres : Fin 4 → ℝ := ![2827 / 200, 4205 / 200, 5003 / 200, 6085 / 200]


/-- **A numerical upper bound on `ε`.** For `1/10 ≤ S ≤ 1`, `L ≥ 1`, `H ≥ 32`:
`ε_S(L) ≤ 28·(H + 1)·exp(25 − L²)`. -/
theorem eps_le {H S L : ℝ} (hH : 32 ≤ H) (hS1 : 1 / 10 ≤ S) (hS2 : S ≤ 1) (hL : 1 ≤ L) :
    thmQV_eps nuTrudgian H S L ≤ 28 * (H + 1) * Real.exp (25 - L ^ 2) := by
  have hS : 0 < S := by linarith
  have hpi : 2 * Real.pi ≤ H := by linarith [Real.pi_lt_d2]
  have hSsq1 : S ^ 2 ≤ 1 := by nlinarith
  have hSsq2 : (1 / 100 : ℝ) ≤ S ^ 2 := by nlinarith
  have hSsq0 : (0 : ℝ) < S ^ 2 := by positivity
  have hsum : Summable (fun j : ℕ => nuTrudgian (H + j) * Real.exp (-(L + j) ^ 2 / S ^ 2)) := by
    have := nuTrudgian_summable hpi 0 L S hS
    simpa only [zero_sub] using this
  have hgeo : Summable (fun j : ℕ => 7 * (H + 1) * Real.exp (-(L ^ 2)) * (1 / 2 : ℝ) ^ j) :=
    summable_geometric_two.mul_left _
  have hterm : ∀ j : ℕ, nuTrudgian (H + j) * Real.exp (-(L + j) ^ 2 / S ^ 2)
      ≤ 7 * (H + 1) * Real.exp (-(L ^ 2)) * (1 / 2 : ℝ) ^ j := by
    intro j
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have h1 := nuTrudgian_growth (show (0 : ℝ) ≤ H by linarith) j
    have h2 : Real.exp (-(L + j) ^ 2 / S ^ 2) ≤ Real.exp (-(L ^ 2)) * Real.exp (-2) ^ j := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      rw [div_le_iff₀ hSsq0]
      have hx : 0 ≤ L ^ 2 + 2 * (j : ℝ) := by positivity
      nlinarith [mul_nonneg hx (sub_nonneg.mpr hSsq1), mul_nonneg hj (sub_nonneg.mpr hL),
        sq_nonneg (j : ℝ)]
    have h3 : Real.exp (-2) ≤ 1 / 4 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      have h := Real.add_one_le_exp (1 : ℝ)
      have h' : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [h']; nlinarith [Real.exp_pos (1 : ℝ)]
    have h4 : Real.exp (-2) ^ j ≤ (1 / 4 : ℝ) ^ j :=
      pow_le_pow_left₀ (Real.exp_pos _).le h3 j
    have h5 : (1 + (j : ℝ)) * (1 / 4 : ℝ) ^ j ≤ (1 / 2 : ℝ) ^ j := by
      have hn : (1 + (j : ℝ)) ≤ 2 ^ j := by
        have := Nat.lt_two_pow_self (n := j)
        have h' : ((j + 1 : ℕ) : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) := by exact_mod_cast this
        push_cast at h'; linarith
      have e : (1 / 4 : ℝ) ^ j = (1 / 2 : ℝ) ^ j * (1 / 2 : ℝ) ^ j := by
        rw [← mul_pow]; norm_num
      have e2 : (2 : ℝ) ^ j * (1 / 2 : ℝ) ^ j = 1 := by rw [← mul_pow]; norm_num
      have hp : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ j := by positivity
      rw [e]
      nlinarith [mul_le_mul_of_nonneg_right hn (mul_nonneg hp hp)]
    have hE : 0 ≤ Real.exp (-(L ^ 2)) := (Real.exp_pos _).le
    have hH1 : (0 : ℝ) ≤ 7 * (H + 1) := by linarith
    calc nuTrudgian (H + j) * Real.exp (-(L + j) ^ 2 / S ^ 2)
        ≤ (7 * (H + 1) * (1 + j)) * (Real.exp (-(L ^ 2)) * (1 / 4 : ℝ) ^ j) :=
          mul_le_mul h1 (h2.trans (mul_le_mul_of_nonneg_left h4 hE)) (Real.exp_pos _).le
            (by positivity)
      _ = 7 * (H + 1) * Real.exp (-(L ^ 2)) * ((1 + (j : ℝ)) * (1 / 4 : ℝ) ^ j) := by ring
      _ ≤ 7 * (H + 1) * Real.exp (-(L ^ 2)) * (1 / 2 : ℝ) ^ j :=
          mul_le_mul_of_nonneg_left h5 (by positivity)
  have htsum := hsum.tsum_le_tsum hterm hgeo
  rw [tsum_mul_left, tsum_geometric_two] at htsum
  have hpre : Real.exp (1 / (4 * S ^ 2)) ≤ Real.exp 25 := by
    refine Real.exp_le_exp.mpr ?_
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hT0 : 0 ≤ ∑' j : ℕ, nuTrudgian (H + j) * Real.exp (-(L + j) ^ 2 / S ^ 2) :=
    tsum_nonneg fun j => mul_nonneg (by
      have := nuTrudgian_ge_one (show 2 * Real.pi ≤ H + j by
        linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
      linarith) (Real.exp_pos _).le
  unfold thmQV_eps
  have e : 28 * (H + 1) * Real.exp (25 - L ^ 2)
      = 2 * Real.exp 25 * (7 * (H + 1) * Real.exp (-(L ^ 2)) * 2) := by
    rw [sub_eq_add_neg, Real.exp_add]; ring
  rw [e]
  have h25 : 0 ≤ Real.exp 25 := (Real.exp_pos _).le
  have := mul_le_mul hpre htsum hT0 h25
  nlinarith

end Topimatic.ConcreteBlock


