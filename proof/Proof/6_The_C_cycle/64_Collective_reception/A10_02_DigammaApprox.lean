/- Principal attachment: A10; location: Proof.
Used by the 33 anchors: none (outside the closure of the 33 anchors).
Role: support of A10, attached to its link of the schema path; not a proved step of the path. -/
import Proof.«5_The_P_cycle».«53_Returning_readings».T07_08_PrimeTruncation
import Proof.«2_Emergence».T16_27_ArchUpper

/-! Point (i) of the proposition of practice, first brick: `ψ` on the line `Re z = ¼` approximated
by an elementary finite sum, with explicit radius.

  * `digamma_eq_series`: for `Re z ≥ ¼`, `ψ(z) = −γ + Σ_j (1/(j+1) − 1/(z+j))`.
  * `norm_digamma_sub_approx`: `‖ψ(z) − (log(M+1) − Σ_{j ≤ M} 1/(z+j))‖ ≤ (1 + ‖z − 1‖)/(M+1)`.
  * `phiM M r = log(M+1) − Σ_{j ≤ M} (j+¼)/((j+¼)² + r²/4)`: the real approximate value of
    `Re ψ(¼ + ir/2)`; `abs_phi_sub_phiM`: the error is `≤ (2 + |r|)/(M+1)`.
  * `abs_phiM_le`, `abs_phiM_sub_le`: `|phiM| ≤ 5(M+1)` and `phiM` is `10`-Lipschitz. -/

noncomputable section

open Filter Topology Complex

namespace Topimatic.PointOne

open Topimatic.EF7

/-- The term of the series of `ψ`. -/
def dTerm (z : ℂ) (j : ℕ) : ℂ := ((j : ℂ) + 1)⁻¹ - (z + (j : ℂ))⁻¹

lemma summable_norm_dTerm {z : ℂ} (hz : 1 / 4 ≤ z.re) : Summable (fun j => ‖dTerm z j‖) :=
  (summable_K0.mul_left ‖z - 1‖).of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun j => norm_term_le z hz j)

lemma harmonic_eq_sum (n : ℕ) :
    ((harmonic n : ℚ) : ℝ) = ∑ j ∈ Finset.range n, ((j : ℝ) + 1)⁻¹ := by
  unfold harmonic; push_cast; rfl

/-- **The series of `ψ`.** -/
theorem digamma_eq_series {z : ℂ} (hz : 1 / 4 ≤ z.re) :
    digammaC z = -(Real.eulerMascheroniConstant : ℂ) + ∑' j, dTerm z j := by
  have hz0 : 0 < z.re := by linarith
  have hlim := ClauseC.tendsto_digamma_series hz0
  have hsum : Summable (dTerm z) := (summable_norm_dTerm hz).of_norm
  have hpart : Tendsto (fun n : ℕ => ∑ j ∈ Finset.range (n + 1), dTerm z j) atTop
      (𝓝 (∑' j, dTerm z j)) :=
    hsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  -- `H_{n+1} − log n → γ`
  have hH : Tendsto (fun n : ℕ => ((harmonic (n + 1) : ℚ) : ℝ) - Real.log n) atTop
      (𝓝 Real.eulerMascheroniConstant) := by
    have h1 := Real.tendsto_harmonic_sub_log
    have h2 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      have h3 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      exact h3.congr fun n => one_div _
    have := h1.add h2
    rw [add_zero] at this
    refine this.congr fun n => ?_
    rw [harmonic_succ]; push_cast; ring
  have hH' : Tendsto (fun n : ℕ => (((((harmonic (n + 1) : ℚ) : ℝ) - Real.log n : ℝ)) : ℂ)) atTop
      (𝓝 (Real.eulerMascheroniConstant : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp hH
  have hlim2 := hH'.neg.add hpart
  refine tendsto_nhds_unique hlim (hlim2.congr fun n => ?_)
  unfold dTerm
  rw [Finset.sum_sub_distrib, harmonic_eq_sum]
  push_cast
  ring

/-- The telescoping tail. -/
lemma tail_K0_le (M : ℕ) :
    ∑' j : ℕ, 1 / ((((j + (M + 1) : ℕ) : ℝ) + 1) * (((j + (M + 1) : ℕ) : ℝ) + 1 / 4))
      ≤ 1 / ((M : ℝ) + 1) := by
  apply Real.tsum_le_of_sum_range_le (fun j => by positivity)
  intro m
  have hM : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  have htel : ∀ m : ℕ, ∑ j ∈ Finset.range m,
      (1 / ((M : ℝ) + 1 + j) - 1 / ((M : ℝ) + 1 + (j + 1)))
        = 1 / ((M : ℝ) + 1) - 1 / ((M : ℝ) + 1 + m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  calc ∑ j ∈ Finset.range m, 1 / ((((j + (M + 1) : ℕ) : ℝ) + 1) * (((j + (M + 1) : ℕ) : ℝ) + 1 / 4))
      ≤ ∑ j ∈ Finset.range m, (1 / ((M : ℝ) + 1 + j) - 1 / ((M : ℝ) + 1 + (j + 1))) := by
        apply Finset.sum_le_sum
        intro j _
        have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
        push_cast
        rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
          (by positivity)]
        nlinarith
    _ = 1 / ((M : ℝ) + 1) - 1 / ((M : ℝ) + 1 + m) := htel m
    _ ≤ 1 / ((M : ℝ) + 1) := by
        have : 0 ≤ 1 / ((M : ℝ) + 1 + m) := by positivity
        linarith

/-- The distance from `H_n − log n` to `γ`. -/
lemma abs_euler_sub_le (n : ℕ) (hn : n ≠ 0) :
    |((harmonic n : ℚ) : ℝ) - Real.log n - Real.eulerMascheroniConstant| ≤ 1 / n := by
  have h1 := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' n
  have h2 := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant n
  simp only [Real.eulerMascheroniSeq', hn, if_false] at h1
  unfold Real.eulerMascheroniSeq at h2
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hlog : Real.log ((n : ℝ) + 1) - Real.log n ≤ 1 / n := by
    rw [← Real.log_div (by positivity) hn0.ne']
    have := Real.log_le_sub_one_of_pos (show 0 < ((n : ℝ) + 1) / n by positivity)
    have e : ((n : ℝ) + 1) / n - 1 = 1 / n := by field_simp; ring
    linarith
  rw [abs_le]; constructor <;> linarith

lemma summable_K0_shift (M : ℕ) : Summable (fun j : ℕ =>
    1 / ((((j + (M + 1) : ℕ) : ℝ) + 1) * (((j + (M + 1) : ℕ) : ℝ) + 1 / 4))) :=
  (summable_nat_add_iff (M + 1)
    (f := fun j : ℕ => 1 / (((j : ℝ) + 1) * ((j : ℝ) + 1 / 4)))).mpr summable_K0

lemma norm_tail_dTerm_le {z : ℂ} (hz : 1 / 4 ≤ z.re) (M : ℕ) :
    ‖∑' j, dTerm z (j + (M + 1))‖ ≤ ‖z - 1‖ / ((M : ℝ) + 1) := by
  have hsN : Summable (fun j => ‖dTerm z (j + (M + 1))‖) :=
    (summable_nat_add_iff (M + 1) (f := fun j => ‖dTerm z j‖)).mpr (summable_norm_dTerm hz)
  refine (norm_tsum_le_tsum_norm hsN).trans ?_
  have hK := summable_K0_shift M
  have h1 : ∑' j, ‖dTerm z (j + (M + 1))‖
      ≤ ∑' j : ℕ, ‖z - 1‖ * (1 / ((((j + (M + 1) : ℕ) : ℝ) + 1)
          * (((j + (M + 1) : ℕ) : ℝ) + 1 / 4))) :=
    Summable.tsum_le_tsum (fun j => norm_term_le z hz (j + (M + 1))) hsN (hK.mul_left _)
  rw [tsum_mul_left] at h1
  have h2 := mul_le_mul_of_nonneg_left (tail_K0_le M) (norm_nonneg (z - 1))
  calc _ ≤ _ := h1
    _ ≤ _ := h2
    _ = ‖z - 1‖ / ((M : ℝ) + 1) := by ring

lemma sum_range_dTerm (z : ℂ) (M : ℕ) : ∑ j ∈ Finset.range (M + 1), dTerm z j
    = (((harmonic (M + 1) : ℚ) : ℝ) : ℂ) - ∑ j ∈ Finset.range (M + 1), (z + (j : ℂ))⁻¹ := by
  unfold dTerm; rw [Finset.sum_sub_distrib, harmonic_eq_sum]; push_cast; ring

lemma abs_euler_succ_le (M : ℕ) :
    |((harmonic (M + 1) : ℚ) : ℝ) - Real.log ((M : ℝ) + 1) - Real.eulerMascheroniConstant|
      ≤ 1 / ((M : ℝ) + 1) := by
  have := abs_euler_sub_le (M + 1) (Nat.succ_ne_zero M)
  push_cast at this
  exact this

/-- **`ψ` approximated by a finite sum.** -/
theorem norm_digamma_sub_approx {z : ℂ} (hz : 1 / 4 ≤ z.re) (M : ℕ) :
    ‖digammaC z - ((Real.log ((M : ℝ) + 1) : ℂ) - ∑ j ∈ Finset.range (M + 1), (z + (j : ℂ))⁻¹)‖
      ≤ (1 + ‖z - 1‖) / ((M : ℝ) + 1) := by
  have hsum : Summable (dTerm z) := (summable_norm_dTerm hz).of_norm
  have hsplit := hsum.sum_add_tsum_nat_add (M + 1)
  have e : digammaC z - ((Real.log ((M : ℝ) + 1) : ℂ) - ∑ j ∈ Finset.range (M + 1), (z + (j : ℂ))⁻¹)
      = ((((harmonic (M + 1) : ℚ) : ℝ) - Real.log ((M : ℝ) + 1)
          - Real.eulerMascheroniConstant : ℝ) : ℂ)
        + ∑' j, dTerm z (j + (M + 1)) := by
    rw [digamma_eq_series hz, ← hsplit, sum_range_dTerm]
    push_cast
    ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have hA : ‖((((harmonic (M + 1) : ℚ) : ℝ) - Real.log ((M : ℝ) + 1)
      - Real.eulerMascheroniConstant : ℝ) : ℂ)‖ ≤ 1 / ((M : ℝ) + 1) := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_euler_succ_le M
  have hB := norm_tail_dTerm_le hz M
  calc _ ≤ 1 / ((M : ℝ) + 1) + ‖z - 1‖ / ((M : ℝ) + 1) := add_le_add hA hB
    _ = _ := by ring

/-! ## The real approximate value -/

/-- `phiM M r = log(M+1) − Σ_{j ≤ M} (j+¼)/((j+¼)² + (r/2)²)`. -/
def phiM (M : ℕ) (r : ℝ) : ℝ :=
  Real.log ((M : ℝ) + 1)
    - ∑ j ∈ Finset.range (M + 1), ((j : ℝ) + 1 / 4) / (((j : ℝ) + 1 / 4) ^ 2 + (r / 2) ^ 2)

lemma re_inv_term (r : ℝ) (j : ℕ) :
    ((1 / 4 + I * ((r : ℂ) / 2)) + (j : ℂ))⁻¹.re
      = ((j : ℝ) + 1 / 4) / (((j : ℝ) + 1 / 4) ^ 2 + (r / 2) ^ 2) := by
  rw [Complex.inv_re, Complex.normSq_apply]
  simp
  congr 1 <;> ring

lemma re_approx (M : ℕ) (r : ℝ) :
    ((Real.log ((M : ℝ) + 1) : ℂ)
      - ∑ j ∈ Finset.range (M + 1), ((1 / 4 + I * ((r : ℂ) / 2)) + (j : ℂ))⁻¹).re = phiM M r := by
  rw [Complex.sub_re, Complex.ofReal_re, Complex.re_sum]
  unfold phiM
  congr 1
  exact Finset.sum_congr rfl fun j _ => re_inv_term r j

/-- **The distance from `Re ψ(¼ + ir/2)` to `phiM`.** -/
theorem abs_phi_sub_phiM (M : ℕ) (r : ℝ) :
    |(digammaC (1 / 4 + I * ((r : ℂ) / 2))).re - phiM M r| ≤ (2 + |r|) / ((M : ℝ) + 1) := by
  have hz : (1 : ℝ) / 4 ≤ (1 / 4 + I * ((r : ℂ) / 2)).re := by simp
  have h := norm_digamma_sub_approx hz M
  rw [← re_approx M r, ← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans (h.trans ?_)
  have hn : ‖(1 / 4 + I * ((r : ℂ) / 2)) - 1‖ ≤ 1 + |r| := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have e1 : ((1 / 4 + I * ((r : ℂ) / 2)) - 1).re = -3 / 4 := by simp; norm_num
    have e2 : ((1 / 4 + I * ((r : ℂ) / 2)) - 1).im = r / 2 := by simp
    rw [e1, e2]
    have h34 : |(-3 / 4 : ℝ)| = 3 / 4 := by norm_num [abs_of_neg]
    have hr2 : |r / 2| = |r| / 2 := by rw [abs_div, abs_two]
    rw [h34, hr2]
    have := abs_nonneg r
    linarith
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith

lemma term_nonneg (j : ℕ) (r : ℝ) :
    0 ≤ ((j : ℝ) + 1 / 4) / (((j : ℝ) + 1 / 4) ^ 2 + (r / 2) ^ 2) := by positivity

lemma term_le (j : ℕ) (r : ℝ) :
    ((j : ℝ) + 1 / 4) / (((j : ℝ) + 1 / 4) ^ 2 + (r / 2) ^ 2) ≤ 4 := by
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (r / 2)]

/-- `|phiM M r| ≤ 5(M+1)`. -/
lemma abs_phiM_le (M : ℕ) (r : ℝ) : |phiM M r| ≤ 5 * ((M : ℝ) + 1) := by
  have hM : (1 : ℝ) ≤ (M : ℝ) + 1 := by have := (Nat.cast_nonneg M : (0 : ℝ) ≤ M); linarith
  have hl0 : 0 ≤ Real.log ((M : ℝ) + 1) := Real.log_nonneg hM
  have hl1 : Real.log ((M : ℝ) + 1) ≤ (M : ℝ) + 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (M : ℝ) + 1 by linarith); linarith
  have hs0 : 0 ≤ ∑ j ∈ Finset.range (M + 1),
      ((j : ℝ) + 1 / 4) / (((j : ℝ) + 1 / 4) ^ 2 + (r / 2) ^ 2) :=
    Finset.sum_nonneg fun j _ => term_nonneg j r
  have hs1 : ∑ j ∈ Finset.range (M + 1),
      ((j : ℝ) + 1 / 4) / (((j : ℝ) + 1 / 4) ^ 2 + (r / 2) ^ 2) ≤ 4 * ((M : ℝ) + 1) := by
    have := Finset.sum_le_sum (s := Finset.range (M + 1)) fun j _ => term_le j r
    simpa [mul_comm] using this
  unfold phiM
  rw [abs_le]; constructor <;> linarith

/-- The step of a term: `|t_j(r) − t_j(x)| ≤ |r − x| / (2 (j+¼)²)`. -/
lemma abs_term_sub_le (j : ℕ) (r x : ℝ) :
    |((j : ℝ) + 1 / 4) / (((j : ℝ) + 1 / 4) ^ 2 + (r / 2) ^ 2)
      - ((j : ℝ) + 1 / 4) / (((j : ℝ) + 1 / 4) ^ 2 + (x / 2) ^ 2)|
      ≤ |r - x| / (2 * ((j : ℝ) + 1 / 4) ^ 2) := by
  set a : ℝ := (j : ℝ) + 1 / 4 with ha
  have ha0 : 0 < a := by positivity
  set P : ℝ := a ^ 2 + (r / 2) ^ 2 with hPdef
  set P' : ℝ := a ^ 2 + (x / 2) ^ 2 with hP'def
  have hP : 0 < P := by positivity
  have hP' : 0 < P' := by positivity
  have hPa : a * |r| ≤ P := by
    have h1 := sq_nonneg (a - |r| / 2)
    have h2 : (r / 2) ^ 2 = |r| ^ 2 / 4 := by rw [div_pow, sq_abs]; ring
    rw [hPdef, h2]; nlinarith
  have hPa' : a * |x| ≤ P' := by
    have h1 := sq_nonneg (a - |x| / 2)
    have h2 : (x / 2) ^ 2 = |x| ^ 2 / 4 := by rw [div_pow, sq_abs]; ring
    rw [hP'def, h2]; nlinarith
  have hP2 : a ^ 2 ≤ P := by rw [hPdef]; have := sq_nonneg (r / 2); linarith
  have hP2' : a ^ 2 ≤ P' := by rw [hP'def]; have := sq_nonneg (x / 2); linarith
  have e : a / P - a / P' = a * ((x - r) * (x + r)) / (4 * (P * P')) := by
    field_simp; ring
  rw [e, abs_div, abs_mul, abs_mul, abs_of_pos ha0, abs_of_pos (by positivity : (0 : ℝ) < 4 * (P * P')),
    div_le_div_iff₀ (by positivity) (by positivity), abs_sub_comm x r]
  -- `a³ |x + r| ≤ 2 P P'`
  have hxr : |x + r| ≤ |x| + |r| := abs_add_le x r
  have key : a ^ 3 * |x + r| ≤ 2 * (P * P') := by
    have h1 : a ^ 2 * (a * |x|) ≤ P * P' := mul_le_mul hP2 hPa' (by positivity) hP.le
    have h2 : (a * |r|) * a ^ 2 ≤ P * P' := mul_le_mul hPa hP2' (by positivity) hP.le
    have h3 : a ^ 3 * |x + r| ≤ a ^ 3 * (|x| + |r|) :=
      mul_le_mul_of_nonneg_left hxr (by positivity)
    nlinarith
  have hrx := abs_nonneg (r - x)
  nlinarith [mul_le_mul_of_nonneg_left key hrx]

/-- `Σ_{j ≤ m} 1/(j+¼)² ≤ 20 − 1/(m+¼)`. -/
lemma sum_inv_sq_le (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), 1 / ((j : ℝ) + 1 / 4) ^ 2 ≤ 20 - 1 / ((m : ℝ) + 1 / 4) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have step : 1 / (((m + 1 : ℕ) : ℝ) + 1 / 4) ^ 2
        ≤ 1 / ((m : ℝ) + 1 / 4) - 1 / (((m + 1 : ℕ) : ℝ) + 1 / 4) := by
      push_cast
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
        (by positivity)]
      nlinarith
    linarith

/-- **`phiM` is `10`-Lipschitz.** -/
lemma abs_phiM_sub_le (M : ℕ) (r x : ℝ) : |phiM M r - phiM M x| ≤ 10 * |r - x| := by
  unfold phiM
  have e : Real.log ((M : ℝ) + 1)
        - ∑ j ∈ Finset.range (M + 1), ((j : ℝ) + 1 / 4) / (((j : ℝ) + 1 / 4) ^ 2 + (r / 2) ^ 2)
      - (Real.log ((M : ℝ) + 1)
        - ∑ j ∈ Finset.range (M + 1), ((j : ℝ) + 1 / 4) / (((j : ℝ) + 1 / 4) ^ 2 + (x / 2) ^ 2))
      = -∑ j ∈ Finset.range (M + 1),
          (((j : ℝ) + 1 / 4) / (((j : ℝ) + 1 / 4) ^ 2 + (r / 2) ^ 2)
            - ((j : ℝ) + 1 / 4) / (((j : ℝ) + 1 / 4) ^ 2 + (x / 2) ^ 2)) := by
    rw [Finset.sum_sub_distrib]; ring
  rw [e, abs_neg]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun j _ => abs_term_sub_le j r x).trans ?_
  have h := sum_inv_sq_le M
  have h0 : 0 < 1 / ((M : ℝ) + 1 / 4) := by positivity
  have e2 : ∑ j ∈ Finset.range (M + 1), |r - x| / (2 * ((j : ℝ) + 1 / 4) ^ 2)
      = |r - x| / 2 * ∑ j ∈ Finset.range (M + 1), 1 / ((j : ℝ) + 1 / 4) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by field_simp
  rw [e2]
  have := abs_nonneg (r - x)
  nlinarith

lemma continuous_phiM (M : ℕ) : Continuous (phiM M) := by
  unfold phiM
  refine continuous_const.sub (continuous_finset_sum _ fun j _ => ?_)
  exact continuous_const.div (by fun_prop) (fun r => by positivity)

end Topimatic.PointOne

