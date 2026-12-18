/- Principal attachment: T16; location: Proof.
Used by the 33 anchors: none (outside the closure of the 33 anchors).
Role: support of T16, attached to its link of the schema path; not a proved step of the path. -/
import Proof.«2_Emergence».T16_41_LambdaTwoSynthesis

/-! No `sorry`, no `axiom`.

# The low-range inequalities `hnear` and `hfar`, and the lower bound `kbLow`, in Lean

At the constants of `LambdaTwoSynthesis.two_translates_published`: `S = 217/256`, `d = 131`, `t_G = 28`,
`G₀ = 33`, `H = Published.H = 3 000 175 332 800`, `ν = nuTrudgian`.

* `sNu_le`: the series of distant weights is bounded by an explicit geometric series,
  `sNu ≤ 2 · 7(H + 1)(1 + 2d²/S²) e^{−d²/S²}` whenever `8 e^{−2d/S²} ≤ 1/2`; term by term:
  `ν(H + n) ≤ 7(H + 1)(1 + n)` (`nuTrudgian_growth`), `1 + 2(d + n)²/S² ≤ (1 + 2d²/S²)(1 + n)²`,
  `(d + n)² ≥ d² + 2dn`, `(1 + n)³ ≤ 8ⁿ`. The exponent `d²/S²` is kept whole: the lemma
  `LambdaTwoSynthesis.poly_exp_le` would halve it (`log sNu ≈ −11 909`), and `hnear` would no longer hold.
* `exp_le_div_two_pow`: `e^a ≤ e^b / 2ⁿ` if `a + n ≤ b`; exponentials of order `e^{−23 000}`
  are never evaluated, only compared.
* `hnear_S0`, `hfar_S0`: the two hypotheses of `two_translates_published`, verbatim.
* `kbLow_S0_ge`: `kbLow ≥ e^{−R_f/S²}/15`, `R_f = 89² + 95²` (for the straddling regime).

Proved margins: `hnear` with a spare factor `2^{−100}`, `hfar` with `2^{−200}`
(in logarithms, `−23 842 + 4` against `−17 750`, and `−23 842 + 62` against `−23 587`). -/

open Topimatic Real

noncomputable section

namespace Topimatic.LambdaTwoNumerics

open Topimatic.LambdaTwoSynthesis

/-- `e^a ≤ e^b / 2ⁿ` whenever `a + n ≤ b`. -/
lemma exp_le_div_two_pow {a b : ℝ} (n : ℕ) (h : a + n ≤ b) : Real.exp a ≤ Real.exp b / 2 ^ n := by
  have h2 : (2 : ℝ) ^ n ≤ Real.exp n := by
    rw [← Real.exp_one_pow]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) n
  rw [le_div_iff₀ (by positivity)]
  calc Real.exp a * 2 ^ n ≤ Real.exp a * Real.exp n :=
        mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
    _ = Real.exp (a + n) := (Real.exp_add _ _).symm
    _ ≤ Real.exp b := Real.exp_le_exp.mpr h

/-- The terms of the series of distant weights are nonnegative. -/
lemma sNu_term_nonneg {H S d : ℝ} (hH2 : 2 * Real.pi ≤ H) (n : ℕ) :
    0 ≤ nuTrudgian (H + n) * ((1 + 2 * (d + n) ^ 2 / S ^ 2) * Real.exp (-((d + n) ^ 2) / S ^ 2)) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hν := nuTrudgian_ge_one (show 2 * Real.pi ≤ H + n by linarith)
  have : 0 ≤ (1 + 2 * (d + n) ^ 2 / S ^ 2) := by positivity
  exact mul_nonneg (by linarith) (mul_nonneg this (Real.exp_pos _).le)

lemma sNu_nonneg {H S d : ℝ} (hH2 : 2 * Real.pi ≤ H) : 0 ≤ sNu nuTrudgian H S d :=
  tsum_nonneg (sNu_term_nonneg hH2)

/-- **The series of distant weights, bounded by a geometric series.** -/
theorem sNu_le {H S d : ℝ} (hH2 : 2 * Real.pi ≤ H) (hS : 0 < S) (hd : 1 ≤ d)
    (hq : 8 * Real.exp (-(2 * d / S ^ 2)) ≤ 1 / 2) :
    sNu nuTrudgian H S d
      ≤ 2 * (7 * (H + 1) * (1 + 2 * d ^ 2 / S ^ 2) * Real.exp (-(d ^ 2) / S ^ 2)) := by
  have hpi := Real.pi_gt_three
  have hH : 0 ≤ H := by linarith
  set C := 7 * (H + 1) * (1 + 2 * d ^ 2 / S ^ 2) * Real.exp (-(d ^ 2) / S ^ 2) with hC
  set e := Real.exp (-(2 * d / S ^ 2)) with he
  have he0 : 0 ≤ e := (Real.exp_pos _).le
  have hS2 : 0 < S ^ 2 := by positivity
  have hH1 : 0 < H + 1 := by linarith
  have hC0 : 0 ≤ C :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hH1.le) (by positivity)) (Real.exp_pos _).le
  have hterm : ∀ n : ℕ, nuTrudgian (H + n)
      * ((1 + 2 * (d + n) ^ 2 / S ^ 2) * Real.exp (-((d + n) ^ 2) / S ^ 2)) ≤ C * (8 * e) ^ n := by
    intro n
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hν := nuTrudgian_growth hH n
    have hdn : d + n ≤ d * (1 + n) := by nlinarith
    have hpoly : 1 + 2 * (d + n) ^ 2 / S ^ 2 ≤ (1 + 2 * d ^ 2 / S ^ 2) * (1 + n) ^ 2 := by
      have h1 : (d + n) ^ 2 ≤ d ^ 2 * (1 + n) ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) hdn 2
      have h2 : 2 * (d + n) ^ 2 / S ^ 2 ≤ 2 * d ^ 2 / S ^ 2 * (1 + n) ^ 2 := by
        rw [div_mul_eq_mul_div]
        apply div_le_div_of_nonneg_right _ hS2.le
        nlinarith
      have h3 : (1 : ℝ) ≤ (1 + n) ^ 2 := by nlinarith
      nlinarith [show 0 ≤ 2 * d ^ 2 / S ^ 2 by positivity]
    have hexp : Real.exp (-((d + n) ^ 2) / S ^ 2) ≤ Real.exp (-(d ^ 2) / S ^ 2) * e ^ n := by
      rw [he, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
      have key : -((d + n) ^ 2) / S ^ 2
          = (-(d ^ 2) / S ^ 2 + n * (-(2 * d / S ^ 2))) - n ^ 2 / S ^ 2 := by ring
      have : 0 ≤ (n : ℝ) ^ 2 / S ^ 2 := by positivity
      linarith
    have hpow : (1 + (n : ℝ)) ^ 3 ≤ 8 ^ n := by
      have h2n : (1 + (n : ℝ)) ≤ 2 ^ n := by
        have h' : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
        have : ((n + 1 : ℕ) : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast h'
        push_cast at this; linarith
      calc (1 + (n : ℝ)) ^ 3 ≤ ((2 : ℝ) ^ n) ^ 3 := pow_le_pow_left₀ (by positivity) h2n 3
        _ = 8 ^ n := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hA0 : 0 ≤ 7 * (H + 1) * (1 + (n : ℝ)) := mul_nonneg (by linarith) (by linarith)
    calc nuTrudgian (H + n) * ((1 + 2 * (d + n) ^ 2 / S ^ 2) * Real.exp (-((d + n) ^ 2) / S ^ 2))
        ≤ (7 * (H + 1) * (1 + n))
          * (((1 + 2 * d ^ 2 / S ^ 2) * (1 + n) ^ 2) * (Real.exp (-(d ^ 2) / S ^ 2) * e ^ n)) := by
          apply mul_le_mul hν (mul_le_mul hpoly hexp (Real.exp_pos _).le (by positivity))
            (by positivity) hA0
      _ = C * ((1 + n) ^ 3 * e ^ n) := by rw [hC]; ring
      _ ≤ C * (8 ^ n * e ^ n) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow (by positivity)) hC0
      _ = C * (8 * e) ^ n := by rw [mul_pow]
  have hq1 : 8 * e < 1 := by linarith
  have hq0 : 0 ≤ 8 * e := by positivity
  have hg : Summable (fun n : ℕ => C * (8 * e) ^ n) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left C
  have hfs := Summable.of_nonneg_of_le (sNu_term_nonneg (S := S) (d := d) hH2) hterm hg
  have hinv : (1 - 8 * e)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  unfold sNu
  calc ∑' n : ℕ, nuTrudgian (H + n)
        * ((1 + 2 * (d + n) ^ 2 / S ^ 2) * Real.exp (-((d + n) ^ 2) / S ^ 2))
      ≤ ∑' n : ℕ, C * (8 * e) ^ n := Summable.tsum_le_tsum hterm hfs hg
    _ = C * (1 - 8 * e)⁻¹ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]
    _ ≤ C * 2 := mul_le_mul_of_nonneg_left hinv hC0
    _ = 2 * C := by ring

/-- The common scheme of `hnear`, `hfar` and `kbLow`: `e^{1/(4S²)} ≤ 3`, `sNu ≤ 2K·E`, `E ≤ F/2ⁿ`. -/
lemma chain {X N E F A K : ℝ} (n : ℕ) (hX : X ≤ 3) (hN0 : 0 ≤ N) (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hs : N ≤ 2 * (K * E)) (hE : E ≤ F / 2 ^ n) :
    4 * (8 * X * A * N) ≤ 4 * (8 * 3 * A * (2 * (K * (F / 2 ^ n)))) := by
  have h1 : 8 * X * A * N ≤ 8 * 3 * A * N :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hA) hN0
  have h3 : 2 * (K * E) ≤ 2 * (K * (F / 2 ^ n)) := by
    have := mul_le_mul_of_nonneg_left hE hK; linarith
  have h2 : 8 * 3 * A * N ≤ 8 * 3 * A * (2 * (K * (F / 2 ^ n))) :=
    mul_le_mul_of_nonneg_left (hs.trans h3) (by positivity)
  linarith

/-! ## The constants of `two_translates_published` -/

lemma H_ge : 2 * Real.pi ≤ (3000175332800 : ℝ) := by linarith [Real.pi_lt_d2]

/-- `8 e^{−2·131/S²} ≤ 1/2`. -/
lemma q_S0 : 8 * Real.exp (-(2 * 131 / (217 / 256 : ℝ) ^ 2)) ≤ 1 / 2 := by
  have h := exp_le_div_two_pow (a := -(2 * 131 / (217 / 256 : ℝ) ^ 2)) (b := 0) 4 (by norm_num)
  rw [Real.exp_zero] at h
  linarith

/-- `sNu` at the Lean constants. -/
lemma sNu_S0 : sNu nuTrudgian 3000175332800 (217 / 256) 131
    ≤ 2 * (7 * (3000175332800 + 1) * (1 + 2 * 131 ^ 2 / (217 / 256 : ℝ) ^ 2)
      * Real.exp (-(131 ^ 2) / (217 / 256 : ℝ) ^ 2)) :=
  sNu_le H_ge (by norm_num) (by norm_num) q_S0

/-- `e^{1/(4S²)} ≤ 3`. -/
lemma X_S0 : Real.exp (1 / (4 * (217 / 256 : ℝ) ^ 2)) ≤ 3 := by
  have h1 : Real.exp (1 / (4 * (217 / 256 : ℝ) ^ 2)) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by norm_num)
  linarith [Real.exp_one_lt_d9]

/-- `e^{−2/S} ≤ 1/4`, hence `(1 − e^{−2/S})² ≥ 9/16`. -/
lemma Y_S0 : 9 / 16 ≤ (1 - Real.exp (-(2 / (217 / 256 : ℝ)))) ^ 2 := by
  have h := exp_le_div_two_pow (a := -(2 / (217 / 256 : ℝ))) (b := 0) 2 (by norm_num)
  rw [Real.exp_zero] at h
  have h0 := Real.exp_pos (-(2 / (217 / 256 : ℝ)))
  norm_num at h
  nlinarith

/-- **`hnear`**, at the constants of `two_translates_published`. -/
theorem hnear_S0 :
    4 * (8 * Real.exp (1 / (4 * (217 / 256 : ℝ) ^ 2))
          * (1 + (2 * (217 / 256 : ℝ) ^ 2 + 1 / 4) / (217 / 256 : ℝ) ^ 2)
          * sNu nuTrudgian Published.H (217 / 256) 131)
        ≤ Real.exp (-1) * Real.exp (-((28 + 33) ^ 2 + (28 + 2 * 33 + 1) ^ 2) / (217 / 256 : ℝ) ^ 2)
            / (2 * (217 / 256 : ℝ) ^ 2 + ((28 + 33) ^ 2 + (28 + 2 * 33 + 1) ^ 2)) := by
  rw [LambdaHyp.H_eq]
  have hE := exp_le_div_two_pow (a := -(131 ^ 2) / (217 / 256 : ℝ) ^ 2)
    (b := -((28 + 33) ^ 2 + (28 + 2 * 33 + 1) ^ 2) / (217 / 256 : ℝ) ^ 2) 100 (by norm_num)
  have hc := chain 100 X_S0 (sNu_nonneg H_ge)
    (show (0 : ℝ) ≤ 1 + (2 * (217 / 256 : ℝ) ^ 2 + 1 / 4) / (217 / 256 : ℝ) ^ 2 by norm_num)
    (by norm_num) sNu_S0 hE
  have hF0 := Real.exp_pos (-((28 + 33) ^ 2 + (28 + 2 * 33 + 1) ^ 2) / (217 / 256 : ℝ) ^ 2)
  have hprod := mul_le_mul_of_nonneg_right Real.exp_neg_one_gt_d9.le hF0.le
  refine hc.trans ?_
  refine le_trans ?_ (div_le_div_of_nonneg_right hprod (by norm_num))
  set F := Real.exp (-((28 + 33) ^ 2 + (28 + 2 * 33 + 1) ^ 2) / (217 / 256 : ℝ) ^ 2)
  norm_num
  linarith

/-- **`hfar`**, at the constants of `two_translates_published`. -/
theorem hfar_S0 :
    4 * (8 * Real.exp (1 / (4 * (217 / 256 : ℝ) ^ 2))
          * (1 + (2 * Published.H ^ 2 + 1 / 4) / (217 / 256 : ℝ) ^ 2)
          * sNu nuTrudgian Published.H (217 / 256) 131)
        ≤ Real.exp (-((2 * 28 + 33) ^ 2 + (28 + 2 * 33 + 1) ^ 2) / (217 / 256 : ℝ) ^ 2)
            * (1 - Real.exp (-(2 / (217 / 256 : ℝ)))) ^ 2 / 8 := by
  rw [LambdaHyp.H_eq]
  have hE := exp_le_div_two_pow (a := -(131 ^ 2) / (217 / 256 : ℝ) ^ 2)
    (b := -((2 * 28 + 33) ^ 2 + (28 + 2 * 33 + 1) ^ 2) / (217 / 256 : ℝ) ^ 2) 200 (by norm_num)
  have hc := chain 200 X_S0 (sNu_nonneg H_ge)
    (show (0 : ℝ) ≤ 1 + (2 * (3000175332800 : ℝ) ^ 2 + 1 / 4) / (217 / 256 : ℝ) ^ 2 by norm_num)
    (by norm_num) sNu_S0 hE
  have hF0 := Real.exp_pos (-((2 * 28 + 33) ^ 2 + (28 + 2 * 33 + 1) ^ 2) / (217 / 256 : ℝ) ^ 2)
  have hprod := mul_le_mul_of_nonneg_left Y_S0 hF0.le
  refine hc.trans ?_
  refine le_trans ?_ (div_le_div_of_nonneg_right hprod (by norm_num))
  set F := Real.exp (-((2 * 28 + 33) ^ 2 + (28 + 2 * 33 + 1) ^ 2) / (217 / 256 : ℝ) ^ 2)
  norm_num
  linarith

/-- The lower bound of `kbLow` used in the straddling regime. -/
def kb0 : ℝ := Real.exp (-((2 * 28 + 33) ^ 2 + (28 + 2 * 33 + 1) ^ 2) / (217 / 256 : ℝ) ^ 2) / 15

lemma kb0_pos : 0 < kb0 := by unfold kb0; positivity

/-- **`kbLow ≥ e^{−R_f/S²}/15`** at the Lean constants. -/
theorem kbLow_S0_ge : kb0 ≤ kbLow nuTrudgian 28 Published.H 33 (217 / 256) 131 := by
  unfold kbLow kb0
  rw [LambdaHyp.H_eq]
  have hE := exp_le_div_two_pow (a := -(131 ^ 2) / (217 / 256 : ℝ) ^ 2)
    (b := -((2 * 28 + 33) ^ 2 + (28 + 2 * 33 + 1) ^ 2) / (217 / 256 : ℝ) ^ 2) 200 (by norm_num)
  have hc := chain 200 X_S0 (sNu_nonneg H_ge)
    (show (0 : ℝ) ≤ 1 + (2 * (217 / 256 : ℝ) ^ 2 + 1 / 4) / (217 / 256 : ℝ) ^ 2 by norm_num)
    (by norm_num) sNu_S0 hE
  have hF0 := Real.exp_pos (-((2 * 28 + 33) ^ 2 + (28 + 2 * 33 + 1) ^ 2) / (217 / 256 : ℝ) ^ 2)
  have hprod := mul_le_mul_of_nonneg_left Y_S0 hF0.le
  set F := Real.exp (-((2 * 28 + 33) ^ 2 + (28 + 2 * 33 + 1) ^ 2) / (217 / 256 : ℝ) ^ 2)
  set G := F * (1 - Real.exp (-(2 / (217 / 256 : ℝ)))) ^ 2
  set L := 4 * (8 * Real.exp (1 / (4 * (217 / 256 : ℝ) ^ 2))
      * (1 + (2 * (217 / 256 : ℝ) ^ 2 + 1 / 4) / (217 / 256 : ℝ) ^ 2)
      * sNu nuTrudgian 3000175332800 (217 / 256) 131)
  norm_num at hc hprod ⊢
  linarith

end Topimatic.LambdaTwoNumerics

