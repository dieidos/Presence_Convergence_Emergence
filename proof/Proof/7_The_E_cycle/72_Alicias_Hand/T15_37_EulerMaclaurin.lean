/- Second Hand (cycle C, reception); edge served: A10 (soundness of a checked reading): the evaluation
of ζ on the contour, in place of the jet of the primes, for the boxes of A10.
Principal attachment: T15; location: Proof.
Used by the 33 anchors: none.
Box check, step 2: the Euler–Maclaurin formula for ζ, with an explicit remainder.
Part 1: one unit interval, by integration by parts against the Bernoulli functions. -/
import Mathlib

open intervalIntegral MeasureTheory Set Filter Topology

namespace Topimatic.BoxCheck.EulerMaclaurin

/-- The Bernoulli function of order `k`, shifted to the unit interval starting at `a`,
as a complex function. -/
noncomputable def bern (k : ℕ) (a x : ℝ) : ℂ := (bernoulliFun k (x - a) : ℂ)

theorem bern_hasDerivAt (k : ℕ) (a x : ℝ) :
    HasDerivAt (fun y => bern (k + 1) a y / (k + 1)) (bern k a x) x := by
  have h := ((antideriv_bernoulliFun k (x - a)).comp_sub_const x a).ofReal_comp
  convert h using 1
  funext y
  simp [bern]

theorem bern_continuous (k : ℕ) (a : ℝ) : Continuous (bern k a) := by
  unfold bern
  fun_prop (disch := exact continuous_bernoulliFun)

/-- **One step.** On `[a, a+1]`, integrating `F` against the Bernoulli function of order `k`
moves one derivative onto `F` and raises the order by one. -/
theorem step (k : ℕ) {a : ℝ} {F G : ℝ → ℂ}
    (hF : ∀ x ∈ uIcc a (a + 1), HasDerivAt F (G x) x)
    (hG : IntervalIntegrable G volume a (a + 1)) :
    ∫ x in a..a + 1, F x * bern k a x =
      F (a + 1) * (bernoulliFun (k + 1) 1 / (k + 1) : ℝ) -
        F a * (bernoulliFun (k + 1) 0 / (k + 1) : ℝ) -
        ∫ x in a..a + 1, G x * (bern (k + 1) a x / (k + 1)) := by
  have h := integral_mul_deriv_eq_deriv_mul hF (fun x _ => bern_hasDerivAt k a x) hG
    ((bern_continuous k a).intervalIntegrable _ _)
  have e1 : bern (k + 1) a (a + 1) / (k + 1) = ((bernoulliFun (k + 1) 1 / (k + 1) : ℝ) : ℂ) := by
    simp [bern]
  have e0 : bern (k + 1) a a / (k + 1) = ((bernoulliFun (k + 1) 0 / (k + 1) : ℝ) : ℂ) := by
    simp [bern]
  refine h.trans ?_
  rw [e1, e0]
  congr 1

/-- Boundary coefficient of order `j`: `B_{j+1}(t)/(j+1)!`. -/
noncomputable def coef (j : ℕ) (t : ℝ) : ℂ := ((bernoulliFun (j + 1) t / (j + 1).factorial : ℝ) : ℂ)

/-- **Euler–Maclaurin on one unit interval, at any order `m`.** `F j` is the `j`-th derivative
of `F 0` on `[a, a+1]`. -/
theorem unit_interval (m : ℕ) {a : ℝ} {F : ℕ → ℝ → ℂ}
    (hF : ∀ j, ∀ x ∈ uIcc a (a + 1), HasDerivAt (F j) (F (j + 1) x) x)
    (hc : ∀ j, ContinuousOn (F j) (uIcc a (a + 1))) :
    ∫ x in a..a + 1, F 0 x =
      (∑ j ∈ Finset.range m, (-1 : ℂ) ^ j * (F j (a + 1) * coef j 1 - F j a * coef j 0)) +
        (-1 : ℂ) ^ m * ((∫ x in a..a + 1, F m x * bern m a x) / m.factorial) := by
  induction m with
  | zero =>
    simp [bern, bernoulliFun_zero]
  | succ m ih =>
    have hs := step m (F := F m) (G := F (m + 1)) (hF m) ((hc (m + 1)).intervalIntegrable)
    rw [ih, hs, Finset.sum_range_succ]
    have hint : (∫ x in a..a + 1, F (m + 1) x * (bern (m + 1) a x / (m + 1))) =
        (∫ x in a..a + 1, F (m + 1) x * bern (m + 1) a x) / (m + 1) := by
      have e : (fun x => F (m + 1) x * (bern (m + 1) a x / (m + 1))) =
          fun x => F (m + 1) x * bern (m + 1) a x / (m + 1) := by
        funext x
        ring
      rw [e]
      exact intervalIntegral.integral_div (((m : ℂ) + 1)) (fun x => F (m + 1) x * bern (m + 1) a x)
    rw [hint]
    have hm : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
    have hm1 : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast m.succ_ne_zero
    simp only [coef, Nat.factorial_succ]
    push_cast
    field_simp
    ring

/-! Part 2: the function `x ↦ x^(-s)` and its derivatives. -/

/-- `c_j = (-s)(-s-1)⋯(-s-j+1)`, so that the `j`-th derivative of `x^(-s)` is `c_j x^(-s-j)`. -/
noncomputable def pw (s : ℂ) (j : ℕ) : ℂ := ∏ i ∈ Finset.range j, (-s - i)

/-- The `j`-th derivative of `x ↦ x^(-s)` on the positive half-line. -/
noncomputable def fam (s : ℂ) (j : ℕ) (x : ℝ) : ℂ := pw s j * (x : ℂ) ^ (-s - j)

theorem fam_zero (s : ℂ) (x : ℝ) : fam s 0 x = (x : ℂ) ^ (-s) := by
  simp [fam, pw]

theorem fam_hasDerivAt (s : ℂ) (j : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fam s j) (fam s (j + 1) x) x := by
  have h := ((Complex.hasStrictDerivAt_cpow_const (c := -s - j)
    (Complex.ofReal_mem_slitPlane.mpr hx)).hasDerivAt.comp_ofReal).const_mul (pw s j)
  convert h using 1
  simp only [fam, pw, Finset.prod_range_succ]
  have e : -s - ((j + 1 : ℕ) : ℂ) = -s - j - 1 := by push_cast; ring
  rw [e]
  ring

theorem fam_continuousOn (s : ℂ) (j : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ContinuousOn (fam s j) (uIcc a b) := by
  intro x hx
  have hx0 : 0 < x := by
    rcases le_total a b with h | h
    · rw [uIcc_of_le h] at hx; exact lt_of_lt_of_le ha hx.1
    · rw [uIcc_of_ge h] at hx; exact lt_of_lt_of_le hb hx.1
  exact (fam_hasDerivAt s j hx0).continuousAt.continuousWithinAt

/-- The remainder integral on `[n, n+1]`. -/
noncomputable def piece (s : ℂ) (m : ℕ) (n : ℝ) : ℂ := ∫ x in n..n + 1, fam s m x * bern m n x

/-- **Euler–Maclaurin on `[N, N+L]`**, before telescoping. -/
theorem sum_intervals (m L : ℕ) {N : ℝ} (hN : 0 < N) (s : ℂ) :
    ∫ x in N..N + L, fam s 0 x =
      ∑ i ∈ Finset.range L, ((∑ j ∈ Finset.range m, (-1 : ℂ) ^ j *
          (fam s j (N + i + 1) * coef j 1 - fam s j (N + i) * coef j 0)) +
        (-1 : ℂ) ^ m * (piece s m (N + i) / m.factorial)) := by
  have split : ∫ x in N..N + L, fam s 0 x =
      ∑ i ∈ Finset.range L, ∫ x in (N + i)..(N + i + 1), fam s 0 x := by
    have := intervalIntegral.sum_integral_adjacent_intervals (a := fun i : ℕ => N + i) (n := L)
      (f := fam s 0) (μ := volume) (fun i _ => (fam_continuousOn s 0 (by positivity)
        (by positivity)).intervalIntegrable)
    simpa [add_assoc] using this.symm
  rw [split]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hpos : 0 < N + i := by positivity
  have hF : ∀ j, ∀ x ∈ uIcc (N + i) (N + i + 1), HasDerivAt (fam s j) (fam s (j + 1) x) x := by
    intro j x hx
    rw [uIcc_of_le (by linarith)] at hx
    exact fam_hasDerivAt s j (lt_of_lt_of_le hpos hx.1)
  have hc : ∀ j, ContinuousOn (fam s j) (uIcc (N + i) (N + i + 1)) := fun j =>
    fam_continuousOn s j hpos (by positivity)
  rw [unit_interval m hF hc]
  rfl

/-! Part 3: boundary coefficients and telescoping. -/

theorem coef_one_eq_zero_of_pos {j : ℕ} (hj : 1 ≤ j) : coef j 1 = coef j 0 := by
  unfold coef
  rw [bernoulliFun_eval_one]
  simp [show j ≠ 0 by omega]

theorem coef_zero_one : coef 0 1 = 1 / 2 := by
  simp [coef, bernoulliFun_one]; norm_num

theorem coef_zero_zero : coef 0 0 = -1 / 2 := by
  simp [coef, bernoulliFun_one]; norm_num

/-- A sum of boundary differences, rewritten as a telescoped term plus a plain sum. -/
theorem boundary_sum (F : ℝ → ℂ) (c₁ c₀ : ℂ) (N : ℝ) (L : ℕ) :
    ∑ i ∈ Finset.range L, (F (N + i + 1) * c₁ - F (N + i) * c₀) =
      c₁ * (F (N + L) - F N) + (c₁ - c₀) * ∑ i ∈ Finset.range L, F (N + i) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    push_cast
    rw [show N + (L : ℝ) + 1 = N + (L + 1) by ring]
    ring

/-- **Euler–Maclaurin on `[N, N+L]`, telescoped**, for an order `m ≥ 1`. -/
theorem telescoped (m L : ℕ) (hm : 1 ≤ m) {N : ℝ} (hN : 0 < N) (s : ℂ) :
    ∫ x in N..N + L, fam s 0 x =
      ∑ i ∈ Finset.range L, fam s 0 (N + i) + (fam s 0 (N + L) - fam s 0 N) / 2 +
        ∑ j ∈ Finset.Ico 1 m, (-1 : ℂ) ^ j * coef j 0 * (fam s j (N + L) - fam s j N) +
        (-1 : ℂ) ^ m / m.factorial * ∑ i ∈ Finset.range L, piece s m (N + i) := by
  rw [sum_intervals m L hN s, Finset.sum_add_distrib, Finset.sum_comm]
  have hsplit : Finset.range m = insert 0 (Finset.Ico 1 m) := by
    ext j; simp [Finset.mem_Ico]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  simp only [← Finset.mul_sum, boundary_sum, coef_zero_one, coef_zero_zero]
  have hIco : ∀ j ∈ Finset.Ico 1 m, (-1 : ℂ) ^ j * (coef j 1 * (fam s j (N + L) - fam s j N) +
      (coef j 1 - coef j 0) * ∑ i ∈ Finset.range L, fam s j (N + i)) =
      (-1 : ℂ) ^ j * coef j 0 * (fam s j (N + L) - fam s j N) := by
    intro j hj
    rw [coef_one_eq_zero_of_pos (Finset.mem_Ico.mp hj).1]
    ring
  rw [Finset.sum_congr rfl hIco, ← Finset.sum_div]
  ring

/-! Part 4: size of the remainder pieces. -/

theorem norm_fam (s : ℂ) (j : ℕ) {x : ℝ} (hx : 0 < x) :
    ‖fam s j x‖ = ‖pw s j‖ * x ^ (-(s.re + j)) := by
  rw [fam, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx]
  congr 2
  simp; ring

/-- One remainder piece is at most `‖c_m‖ n^(-(σ+m)) B`, where `B` bounds the Bernoulli
function of order `m` on `[0, 1]`. -/
theorem norm_piece_le (s : ℂ) (m : ℕ) {n : ℝ} (hn : 0 < n) (hσ : 0 ≤ s.re + m) {B : ℝ}
    (hB : ∀ u ∈ Icc (0 : ℝ) 1, |bernoulliFun m u| ≤ B) :
    ‖piece s m n‖ ≤ ‖pw s m‖ * n ^ (-(s.re + m)) * B := by
  unfold piece
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := n) (b := n + 1)
    (C := ‖pw s m‖ * n ^ (-(s.re + m)) * B) (f := fun x => fam s m x * bern m n x) ?_
  · simpa using h
  intro x hx
  rw [uIoc_of_le (by linarith)] at hx
  have hx0 : 0 < x := lt_trans hn hx.1
  rw [norm_mul, norm_fam s m hx0]
  have hb : ‖bern m n x‖ ≤ B := by
    rw [bern, Complex.norm_real, Real.norm_eq_abs]
    exact hB _ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hpow : x ^ (-(s.re + m)) ≤ n ^ (-(s.re + m)) :=
    Real.rpow_le_rpow_of_nonpos hn hx.1.le (by linarith)
  have h0 : 0 ≤ ‖pw s m‖ * x ^ (-(s.re + m)) := by positivity
  calc ‖pw s m‖ * x ^ (-(s.re + m)) * ‖bern m n x‖ ≤ ‖pw s m‖ * x ^ (-(s.re + m)) * B :=
        mul_le_mul_of_nonneg_left hb h0
    _ ≤ ‖pw s m‖ * n ^ (-(s.re + m)) * B := by
        have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0 ⟨le_rfl, zero_le_one⟩)
        gcongr

/-! Part 5: letting `L → ∞`, for `Re s > 1`. -/

theorem summable_shift {p : ℝ} (hp : p < -1) (N : ℕ) :
    Summable (fun i : ℕ => ((N : ℝ) + i) ^ p) := by
  have h := (summable_nat_add_iff N).mpr (Real.summable_nat_rpow.mpr hp)
  refine h.congr fun i => ?_
  push_cast
  ring_nf

theorem tendsto_shift (N : ℕ) : Tendsto (fun L : ℕ => (N : ℝ) + L) atTop atTop :=
  tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop

theorem tendsto_cpow_shift {c : ℂ} (hc : c.re < 0) {N : ℕ} (hN : 1 ≤ N) :
    Tendsto (fun L : ℕ => ((((N : ℝ) + L : ℝ)) : ℂ) ^ c) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hpos : ∀ L : ℕ, (0 : ℝ) < N + L := fun L => by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    positivity
  simp_rw [Complex.norm_cpow_eq_rpow_re_of_pos (hpos _)]
  have h := (tendsto_rpow_neg_atTop (y := -c.re) (by linarith)).comp (tendsto_shift N)
  simpa [Function.comp] using h

theorem tendsto_fam_shift (s : ℂ) (j : ℕ) (hs : 1 < s.re) {N : ℕ} (hN : 1 ≤ N) :
    Tendsto (fun L : ℕ => fam s j ((N : ℝ) + L)) atTop (𝓝 0) := by
  have hj : (0 : ℝ) ≤ j := by positivity
  have h := (tendsto_cpow_shift (c := -s - j) (by simp; linarith) hN).const_mul (pw s j)
  simpa [fam] using h

theorem exists_bernoulli_bound (m : ℕ) : ∃ B : ℝ, ∀ u ∈ Icc (0 : ℝ) 1, |bernoulliFun m u| ≤ B := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_bernoulliFun (k := m)).continuousOn
  exact ⟨B, fun u hu => by simpa [Real.norm_eq_abs] using hB u hu⟩

theorem summable_piece (s : ℂ) (m : ℕ) (hs : 1 < s.re + m) {N : ℕ} (hN : 1 ≤ N) :
    Summable (fun i : ℕ => piece s m ((N : ℝ) + i)) := by
  obtain ⟨B, hB⟩ := exists_bernoulli_bound m
  have hg := (summable_shift (p := -(s.re + m)) (by linarith) N).mul_left (‖pw s m‖) |>.mul_right B
  refine Summable.of_norm_bounded hg fun i => ?_
  have hpos : (0 : ℝ) < N + i := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    positivity
  exact norm_piece_le s m hpos (by linarith) hB

theorem summable_fam_shift (s : ℂ) (hs : 1 < s.re) {N : ℕ} (hN : 1 ≤ N) :
    Summable (fun i : ℕ => fam s 0 ((N : ℝ) + i)) := by
  have hg := summable_shift (p := -s.re) (by linarith) N
  refine Summable.of_norm_bounded hg fun i => ?_
  have hpos : (0 : ℝ) < N + i := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    positivity
  rw [norm_fam s 0 hpos]
  simp [pw]

/-- **The tail of the series in Euler–Maclaurin form**, for `Re s > 1` and order `m ≥ 1`. -/
theorem hasSum_tail (m : ℕ) (hm : 1 ≤ m) {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun i : ℕ => fam s 0 ((N : ℝ) + i))
      ((N : ℂ) ^ (1 - s) / (s - 1) + fam s 0 N / 2 +
        ∑ j ∈ Finset.Ico 1 m, (-1 : ℂ) ^ j * coef j 0 * fam s j N -
        (-1 : ℂ) ^ m / m.factorial * ∑' i : ℕ, piece s m ((N : ℝ) + i)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hs1 : s ≠ 1 := by rintro rfl; norm_num at hs
  rw [(summable_fam_shift s hs hN).hasSum_iff_tendsto_nat]
  -- the partial sums, from the telescoped formula
  have key : ∀ L : ℕ, ∑ i ∈ Finset.range L, fam s 0 ((N : ℝ) + i) =
      (∫ x in (N : ℝ)..N + L, fam s 0 x) - (fam s 0 (N + L) - fam s 0 N) / 2 -
        ∑ j ∈ Finset.Ico 1 m, (-1 : ℂ) ^ j * coef j 0 * (fam s j (N + L) - fam s j N) -
        (-1 : ℂ) ^ m / m.factorial * ∑ i ∈ Finset.range L, piece s m (N + i) := by
    intro L
    rw [telescoped m L hm hN0 s]
    ring
  simp_rw [key]
  -- the integral
  have hint : ∀ L : ℕ, (∫ x in (N : ℝ)..N + L, fam s 0 x) =
      ((((N : ℝ) + L : ℝ) : ℂ) ^ (1 - s) - (N : ℂ) ^ (1 - s)) / (1 - s) := by
    intro L
    simp_rw [fam_zero]
    rw [integral_cpow (Or.inr ⟨by intro h; apply hs1; linear_combination -h, by
      rw [uIcc_of_le (le_add_of_nonneg_right (by positivity))]; intro h; linarith [h.1]⟩)]
    push_cast
    ring_nf
  simp_rw [hint]
  have l1 : Tendsto (fun L : ℕ => ((((N : ℝ) + L : ℝ) : ℂ) ^ (1 - s) - (N : ℂ) ^ (1 - s)) / (1 - s))
      atTop (𝓝 ((0 - (N : ℂ) ^ (1 - s)) / (1 - s))) :=
    ((tendsto_cpow_shift (c := 1 - s) (by simp; linarith) hN).sub_const _).div_const _
  have l2 := ((tendsto_fam_shift s 0 hs hN).sub_const (fam s 0 N)).div_const 2
  have l3 := tendsto_finset_sum (Finset.Ico 1 m) fun j _ =>
    ((tendsto_fam_shift s j hs hN).sub_const (fam s j N)).const_mul ((-1 : ℂ) ^ j * coef j 0)
  have hsm : 1 < s.re + m := by
    have : (0 : ℝ) ≤ m := by positivity
    linarith
  have l4 := ((summable_piece s m hsm hN).hasSum.tendsto_sum_nat).const_mul
    ((-1 : ℂ) ^ m / m.factorial)
  have lim := ((l1.sub l2).sub l3).sub l4
  convert lim using 2
  have hs' : (1 - s) ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  have hs'' : (s - 1) ≠ 0 := sub_ne_zero.mpr hs1
  simp only [zero_sub, mul_neg, Finset.sum_neg_distrib]
  rw [show (N : ℂ) ^ (1 - s) / (s - 1) = -(N : ℂ) ^ (1 - s) / (1 - s) by
    rw [neg_div, ← div_neg, neg_sub]]
  ring

/-! Part 6: the formula for ζ when `Re s > 1`, and the remainder as a holomorphic function. -/

/-- Main term of Euler–Maclaurin, at order `m` and cut `N`. -/
noncomputable def emMain (m N : ℕ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.Ico 1 N, (n : ℂ) ^ (-s) + (N : ℂ) ^ (1 - s) / (s - 1) + fam s 0 N / 2 +
    ∑ j ∈ Finset.Ico 1 m, (-1 : ℂ) ^ j * coef j 0 * fam s j N

/-- Remainder of Euler–Maclaurin. -/
noncomputable def emRem (m N : ℕ) (s : ℂ) : ℂ :=
  (-1 : ℂ) ^ m / m.factorial * ∑' i : ℕ, piece s m ((N : ℝ) + i)

theorem zeta_eq_em_of_one_lt (m : ℕ) (hm : 1 ≤ m) {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = emMain m N s - emRem m N s := by
  rw [zeta_eq_tsum_one_div_nat_cpow hs]
  have hsum : Summable (fun n : ℕ => 1 / (n : ℂ) ^ s) := Complex.summable_one_div_nat_cpow.mpr hs
  rw [← hsum.sum_add_tsum_nat_add N]
  have ht := hasSum_tail m hm hN hs
  have e : (fun i : ℕ => 1 / ((i + N : ℕ) : ℂ) ^ s) = fun i : ℕ => fam s 0 ((N : ℝ) + i) := by
    funext i
    rw [fam_zero, Complex.cpow_neg, one_div]
    push_cast
    ring_nf
  rw [e, ht.tsum_eq]
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have head : ∑ n ∈ Finset.range N, 1 / (n : ℂ) ^ s = ∑ n ∈ Finset.Ico 1 N, (n : ℂ) ^ (-s) := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    simp only [Nat.cast_zero, Complex.zero_cpow hs0, div_zero, zero_add]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Complex.cpow_neg, one_div]
  rw [head]
  unfold emMain emRem
  ring

/-- The remainder integral without its polynomial factor. -/
noncomputable def jint (s : ℂ) (m : ℕ) (n : ℝ) : ℂ :=
  ∫ x in n..n + 1, (x : ℂ) ^ (-s - m) * bern m n x

theorem piece_eq (s : ℂ) (m : ℕ) (n : ℝ) : piece s m n = pw s m * jint s m n := by
  unfold piece jint fam
  simp_rw [mul_assoc]
  exact intervalIntegral.integral_const_mul _ _

theorem pos_of_mem_Icc {n x : ℝ} (hn : 0 < n) (hx : x ∈ Icc n (n + 1)) : 0 < x :=
  lt_of_lt_of_le hn hx.1

theorem jint_hasDerivAt (m : ℕ) {n : ℝ} (hn : 0 < n) (z₀ : ℂ) :
    HasDerivAt (fun z => jint z m n)
      (∫ x in n..n + 1, -(Complex.log x) * (x : ℂ) ^ (-z₀ - m) * bern m n x) z₀ := by
  set F : ℂ → ℝ → ℂ := fun z x => (x : ℂ) ^ (-z - m) * bern m n x
  set F' : ℂ → ℝ → ℂ := fun z x => -(Complex.log x) * (x : ℂ) ^ (-z - m) * bern m n x
  have slit : ∀ x ∈ Icc n (n + 1), (x : ℂ) ∈ Complex.slitPlane := fun x hx =>
    Complex.ofReal_mem_slitPlane.mpr (pos_of_mem_Icc hn hx)
  have hjoint : ContinuousOn (fun p : ℂ × ℝ => F' p.1 p.2)
      (Metric.closedBall z₀ 1 ×ˢ Icc n (n + 1)) := by
    intro p hp
    have hs := slit p.2 hp.2
    apply ContinuousAt.continuousWithinAt
    have h1 : ContinuousAt (fun q : ℂ × ℝ => ((q.2 : ℝ) : ℂ)) p :=
      (Complex.continuous_ofReal.comp continuous_snd).continuousAt
    have h2 : ContinuousAt (fun q : ℂ × ℝ => -q.1 - (m : ℂ)) p := by fun_prop
    have h3 : ContinuousAt (fun q : ℂ × ℝ => bern m n q.2) p :=
      ((bern_continuous m n).comp continuous_snd).continuousAt
    exact ((h1.clog hs).neg.mul (h1.cpow h2 hs)).mul h3
  obtain ⟨C, hC⟩ := (isCompact_closedBall z₀ 1 |>.prod isCompact_Icc).exists_bound_of_continuousOn
    hjoint
  have hFcont : ∀ z, ContinuousOn (F z) (Icc n (n + 1)) := by
    intro z x hx
    apply ContinuousAt.continuousWithinAt
    exact ((Complex.continuous_ofReal.continuousAt).cpow continuousAt_const (slit x hx)).mul
      (bern_continuous m n).continuousAt
  have hF'cont : ContinuousOn (F' z₀) (Icc n (n + 1)) := by
    intro x hx
    have h := hjoint (z₀, x) ⟨Metric.mem_closedBall_self zero_le_one, hx⟩
    exact (h.comp (Continuous.prodMk_right z₀).continuousWithinAt
      (fun y hy => ⟨Metric.mem_closedBall_self zero_le_one, hy⟩))
  have hsub : uIoc n (n + 1) ⊆ Icc n (n + 1) := by
    rw [uIoc_of_le (by linarith)]
    exact Ioc_subset_Icc_self
  have hIcc : uIcc n (n + 1) = Icc n (n + 1) := uIcc_of_le (by linarith)
  have res := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (x₀ := z₀) (a := n) (b := n + 1) (μ := volume) (bound := fun _ => C)
    (s := Metric.ball z₀ 1) (Metric.ball_mem_nhds _ one_pos)
    (Eventually.of_forall fun z => ((hFcont z).mono hsub).aestronglyMeasurable measurableSet_uIoc)
    (by rw [← hIcc] at hFcont; exact (hFcont z₀).intervalIntegrable)
    ((hF'cont.mono hsub).aestronglyMeasurable measurableSet_uIoc)
    (Eventually.of_forall fun t ht z hz =>
      hC (z, t) ⟨Metric.ball_subset_closedBall hz, hsub ht⟩)
    intervalIntegral.intervalIntegrable_const
    (Eventually.of_forall fun t ht z _ => by
      have ht0 : (t : ℂ) ≠ 0 := by
        exact_mod_cast (pos_of_mem_Icc hn (hsub ht)).ne'
      have hd := (((hasDerivAt_id z).neg.sub_const (m : ℂ)).const_cpow (c := (t : ℂ))
        (Or.inl ht0)).mul_const (bern m n t)
      convert hd using 1
      simp only [F', Pi.neg_apply, id]
      ring)
  exact res.2

/-! Part 7: continuation to `Re s > 1 - m`. -/

theorem norm_pw_le (s : ℂ) (m : ℕ) : ‖pw s m‖ ≤ ∏ i ∈ Finset.range m, (‖s‖ + i) := by
  unfold pw
  rw [norm_prod]
  refine Finset.prod_le_prod (fun i _ => norm_nonneg _) fun i _ => ?_
  calc ‖-s - (i : ℂ)‖ ≤ ‖-s‖ + ‖(i : ℂ)‖ := norm_sub_le _ _
    _ = ‖s‖ + i := by simp

theorem prod_mono {a b : ℝ} (h0 : 0 ≤ a) (h : a ≤ b) (m : ℕ) :
    ∏ i ∈ Finset.range m, (a + i) ≤ ∏ i ∈ Finset.range m, (b + i) :=
  Finset.prod_le_prod (fun i _ => by positivity) fun i _ => by linarith

theorem pw_differentiable (m : ℕ) : Differentiable ℂ (fun s => pw s m) := by
  unfold pw
  fun_prop

theorem piece_differentiable (m : ℕ) {n : ℝ} (hn : 0 < n) :
    Differentiable ℂ (fun s => piece s m n) := by
  intro z
  simp_rw [piece_eq]
  exact (pw_differentiable m z).mul (jint_hasDerivAt m hn z).differentiableAt

/-- The remainder series is holomorphic on the half-plane `Re s > 1 - m`. -/
theorem differentiableOn_remainder (m : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    DifferentiableOn ℂ (fun s => ∑' i : ℕ, piece s m ((N : ℝ) + i)) {s | 1 - (m : ℝ) < s.re} := by
  intro s₀ hs₀
  simp only [mem_setOf_eq] at hs₀
  set δ := (s₀.re - (1 - m)) / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  obtain ⟨B, hB⟩ := exists_bernoulli_bound m
  set K := ∏ i ∈ Finset.range m, (‖s₀‖ + δ + i)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hu := ((summable_shift (p := -(1 + δ)) (by linarith) N).mul_left K).mul_right B
  have hball : DifferentiableOn ℂ (fun s => ∑' i : ℕ, piece s m ((N : ℝ) + i))
      (Metric.ball s₀ δ) := by
    refine Complex.differentiableOn_tsum_of_summable_norm hu
      (fun i => (piece_differentiable m (by positivity)).differentiableOn) Metric.isOpen_ball ?_
    intro i w hw
    have hdist : ‖w - s₀‖ < δ := by simpa [dist_eq_norm] using hw
    have hre : s₀.re - δ < w.re := by
      have := Complex.abs_re_le_norm (w - s₀)
      rw [Complex.sub_re] at this
      linarith [(abs_lt.mp (lt_of_le_of_lt this hdist)).1]
    have hwre : 1 + δ ≤ w.re + m := by rw [hδ] at hre ⊢; linarith
    have hi : (0 : ℝ) ≤ i := by positivity
    have hpos : (0 : ℝ) < N + i := by positivity
    have h1 := norm_piece_le w m hpos (by linarith) hB
    have h2 : ‖pw w m‖ ≤ K := by
      refine (norm_pw_le w m).trans (prod_mono (norm_nonneg _) ?_ m)
      have := norm_sub_norm_le w s₀
      linarith
    have h3 : ((N : ℝ) + i) ^ (-(w.re + m)) ≤ ((N : ℝ) + i) ^ (-(1 + δ)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0 ⟨le_rfl, zero_le_one⟩)
    calc ‖piece w m ((N : ℝ) + i)‖ ≤ ‖pw w m‖ * ((N : ℝ) + i) ^ (-(w.re + m)) * B := h1
      _ ≤ K * ((N : ℝ) + i) ^ (-(1 + δ)) * B := by gcongr
  exact (hball.differentiableAt (Metric.ball_mem_nhds s₀ hδ0)).differentiableWithinAt

/-- `(s-1) ζ(s)`, extended by `1` at `s = 1`: an entire function. -/
noncomputable def zr (s : ℂ) : ℂ := if s = 1 then 1 else (s - 1) * riemannZeta s

theorem zr_continuous : Continuous zr := by
  rw [continuous_iff_continuousAt]
  intro s
  by_cases hs : s = 1
  · subst hs
    have h := riemannZeta_residue_one
    have hne : Tendsto zr (𝓝[≠] 1) (𝓝 (zr 1)) := by
      rw [show zr 1 = 1 by simp [zr]]
      refine h.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      simp [zr, show z ≠ 1 from hz]
    have hpu : Tendsto zr (pure 1) (𝓝 (zr 1)) := tendsto_pure_nhds _ _
    have := hne.sup hpu
    rwa [nhdsNE_sup_pure] at this
  · have hc : ContinuousAt (fun z => (z - 1) * riemannZeta z) s :=
      (continuousAt_id.sub continuousAt_const).mul (differentiableAt_riemannZeta hs).continuousAt
    refine hc.congr ?_
    filter_upwards [isOpen_ne.mem_nhds hs] with z hz
    simp [zr, show z ≠ 1 from hz]

theorem zr_differentiable : Differentiable ℂ zr := by
  rw [← differentiableOn_univ]
  apply (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
    (c := (1 : ℂ)) Filter.univ_mem).mp
  refine ⟨?_, zr_continuous.continuousAt⟩
  intro s hs
  have h1 : s ≠ 1 := hs.2
  have eq : zr =ᶠ[𝓝 s] fun z => (z - 1) * riemannZeta z := by
    filter_upwards [isOpen_ne.mem_nhds h1] with z hz using by simp [zr, hz]
  exact (((differentiableAt_id.sub_const (1 : ℂ)).mul
    (differentiableAt_riemannZeta h1)).congr_of_eventuallyEq eq).differentiableWithinAt

/-- `(s-1)` times the Euler–Maclaurin expression, with the pole removed. -/
noncomputable def emReg (m N : ℕ) (s : ℂ) : ℂ :=
  (s - 1) * (∑ n ∈ Finset.Ico 1 N, (n : ℂ) ^ (-s) + fam s 0 N / 2 +
    ∑ j ∈ Finset.Ico 1 m, (-1 : ℂ) ^ j * coef j 0 * fam s j N - emRem m N s) + (N : ℂ) ^ (1 - s)

theorem emReg_differentiableOn (m : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    DifferentiableOn ℂ (emReg m N) {s | 1 - (m : ℝ) < s.re} := by
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hrem : DifferentiableOn ℂ (emRem m N) {s | 1 - (m : ℝ) < s.re} :=
    (differentiableOn_remainder m hN).const_mul _
  have hhead : Differentiable ℂ (fun s : ℂ => ∑ n ∈ Finset.Ico 1 N, (n : ℂ) ^ (-s)) := by
    intro s
    refine DifferentiableAt.fun_sum fun n hn => ?_
    have : (n : ℂ) ≠ 0 := by exact_mod_cast (by simp at hn; omega : n ≠ 0)
    exact (differentiableAt_id.neg).const_cpow (Or.inl this)
  have hfam : ∀ j, Differentiable ℂ (fun s => fam s j N) := by
    intro j s
    unfold fam
    exact (pw_differentiable j s).mul
      ((differentiableAt_id.neg.sub_const _).const_cpow (Or.inl (by exact_mod_cast hN0)))
  unfold emReg
  refine DifferentiableOn.add ?_ ?_
  · refine (differentiableOn_id.sub_const 1).mul ?_
    refine DifferentiableOn.sub ?_ hrem
    refine ((hhead.differentiableOn.add ((hfam 0).differentiableOn.div_const 2)).add ?_)
    exact DifferentiableOn.fun_sum fun j _ => ((hfam j).differentiableOn.const_mul _)
  · exact ((differentiable_id.const_sub 1).const_cpow (Or.inl hN0)).differentiableOn

/-- `(s-1) ζ(s)` (extended by `1` at `s = 1`) equals the regularized Euler–Maclaurin expression
on the half-plane `Re s > 1 - m`, including at `s = 1`. -/
theorem zr_eq_emReg (m : ℕ) (hm : 1 ≤ m) {N : ℕ} (hN : 1 ≤ N) {s : ℂ}
    (hs : 1 - (m : ℝ) < s.re) : zr s = emReg m N s := by
  set U := {s : ℂ | 1 - (m : ℝ) < s.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hzr : AnalyticOnNhd ℂ zr U := (zr_differentiable.differentiableOn).analyticOnNhd hU
  have hem : AnalyticOnNhd ℂ (emReg m N) U := (emReg_differentiableOn m hN).analyticOnNhd hU
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h2 : (2 : ℂ) ∈ U := by simp [U]; linarith
  have hnear : zr =ᶠ[𝓝 (2 : ℂ)] emReg m N := by
    have hopen : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (by simp : (1 : ℝ) < (2 : ℂ).re)] with z hz
    have hz1 : z ≠ 1 := by rintro rfl; simp at hz
    have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    rw [zr, if_neg hz1, zeta_eq_em_of_one_lt m hm hN hz, emReg, emMain]
    field_simp
    ring
  exact hzr.eqOn_of_preconnected_of_eventuallyEq hem
    (convex_halfSpace_re_gt (1 - (m : ℝ))).isPreconnected h2 hnear hs

/-- **Euler–Maclaurin for ζ, at order `m`, on the half-plane `Re s > 1 - m`.** -/
theorem zeta_eq_em (m : ℕ) (hm : 1 ≤ m) {N : ℕ} (hN : 1 ≤ N) {s : ℂ}
    (hs : 1 - (m : ℝ) < s.re) (hs1 : s ≠ 1) :
    riemannZeta s = emMain m N s - emRem m N s := by
  set U := {s : ℂ | 1 - (m : ℝ) < s.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hzr : AnalyticOnNhd ℂ zr U := (zr_differentiable.differentiableOn).analyticOnNhd hU
  have hem : AnalyticOnNhd ℂ (emReg m N) U := (emReg_differentiableOn m hN).analyticOnNhd hU
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h2 : (2 : ℂ) ∈ U := by simp [U]; linarith
  have hnear : zr =ᶠ[𝓝 (2 : ℂ)] emReg m N := by
    have hopen : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (by simp : (1 : ℝ) < (2 : ℂ).re)] with z hz
    have hz1 : z ≠ 1 := by rintro rfl; simp at hz
    have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    rw [zr, if_neg hz1, zeta_eq_em_of_one_lt m hm hN hz, emReg, emMain]
    field_simp
    ring
  have heq := hzr.eqOn_of_preconnected_of_eventuallyEq hem
    (convex_halfSpace_re_gt (1 - (m : ℝ))).isPreconnected h2 hnear
  have := heq hs
  rw [zr, if_neg hs1, emReg] at this
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  apply mul_left_cancel₀ hs1'
  rw [this]
  unfold emMain
  field_simp
  ring

/-! Part 8: explicit bounds. -/

/-- **Fourier bound for the Bernoulli functions of even order** on `[0, 1]`. -/
theorem abs_bernoulliFun_le {k : ℕ} (hk : k ≠ 0) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |bernoulliFun (2 * k) x| ≤ 2 * (2 * k).factorial / (2 * Real.pi) ^ (2 * k) * (Real.pi ^ 2 / 6) := by
  have hS := hasSum_one_div_nat_pow_mul_cos hk hx
  set c : ℝ := (-1 : ℝ) ^ (k + 1) * (2 * Real.pi) ^ (2 * k) / 2 / (2 * k).factorial
  have hterm : ∀ n : ℕ, |1 / (n : ℝ) ^ (2 * k) * Real.cos (2 * Real.pi * n * x)| ≤ 1 / (n : ℝ) ^ 2 := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [show 2 * k ≠ 0 by omega]
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      rw [abs_mul, abs_of_pos (by positivity)]
      calc 1 / (n : ℝ) ^ (2 * k) * |Real.cos (2 * Real.pi * n * x)| ≤ 1 / (n : ℝ) ^ (2 * k) * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)
        _ = 1 / (n : ℝ) ^ (2 * k) := mul_one _
        _ ≤ 1 / (n : ℝ) ^ 2 := by
            apply one_div_le_one_div_of_le (by positivity)
            exact pow_le_pow_right₀ hn1 (by omega)
  have hup := hasSum_le (fun n => le_of_abs_le (hterm n)) hS hasSum_zeta_two
  have hlo := hasSum_le (fun n => (abs_le.mp (hterm n)).1) hasSum_zeta_two.neg hS
  have habs : |c * bernoulliFun (2 * k) x| ≤ Real.pi ^ 2 / 6 := by
    rw [abs_le]
    exact ⟨by simpa [bernoulliFun] using hlo, by simpa [bernoulliFun] using hup⟩
  have hc : |c| = (2 * Real.pi) ^ (2 * k) / 2 / (2 * k).factorial := by
    simp only [c, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    rw [abs_of_pos Real.pi_pos, Nat.abs_cast, abs_two]
  have hcpos : 0 < |c| := by rw [hc]; positivity
  rw [abs_mul, hc] at habs
  rw [hc] at hcpos
  have key : |bernoulliFun (2 * k) x| ≤ (Real.pi ^ 2 / 6) / ((2 * Real.pi) ^ (2 * k) / 2 / (2 * k).factorial) := by
    rw [le_div_iff₀ hcpos]
    linarith [mul_comm ((2 * Real.pi) ^ (2 * k) / 2 / (2 * k).factorial) |bernoulliFun (2 * k) x|]
  calc |bernoulliFun (2 * k) x| ≤ _ := key
    _ = _ := by field_simp

/-- Comparison of a tail of `n^(-p)` with an integral. -/
theorem tsum_shift_le {p : ℝ} (hp : 1 < p) {N : ℕ} (hN : 1 ≤ N) :
    ∑' i : ℕ, ((N : ℝ) + i) ^ (-p) ≤ (N : ℝ) ^ (-p) + (N : ℝ) ^ (1 - p) / (p - 1) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  refine Real.tsum_le_of_sum_range_le (fun i => by positivity) fun L => ?_
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp only [Finset.range_zero, Finset.sum_empty]
    have : 0 ≤ (N : ℝ) ^ (1 - p) / (p - 1) := div_nonneg (by positivity) (by linarith)
    positivity
  obtain ⟨a, rfl⟩ : ∃ a, L = a + 1 := ⟨L - 1, by omega⟩
  rw [Finset.sum_range_succ']
  have hanti : AntitoneOn (fun x : ℝ => x ^ (-p)) (Icc (N : ℝ) (N + a)) := by
    intro x hx y hy hxy
    exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hN0 hx.1) hxy (by linarith)
  have hsum := hanti.sum_le_integral
  have hint : ∫ x in (N : ℝ)..N + a, x ^ (-p) = ((N + a : ℝ) ^ (1 - p) - (N : ℝ) ^ (1 - p)) / (1 - p) := by
    rw [integral_rpow (Or.inr ⟨by linarith, by
      rw [uIcc_of_le (le_add_of_nonneg_right (by positivity))]; intro h; linarith [h.1]⟩)]
    congr 1 <;> ring_nf
  have hle : ((N + a : ℝ) ^ (1 - p) - (N : ℝ) ^ (1 - p)) / (1 - p) ≤ (N : ℝ) ^ (1 - p) / (p - 1) := by
    rw [show (1 : ℝ) - p = -(p - 1) by ring, div_neg, sub_div]
    have : 0 ≤ ((N + a : ℝ) ^ (-(p - 1))) / (p - 1) := div_nonneg (by positivity) (by linarith)
    linarith
  have e : ∀ i : ℕ, ((N : ℝ) + ((i + 1 : ℕ) : ℝ)) ^ (-p) = ((N : ℝ) + (i + 1 : ℕ)) ^ (-p) := fun i => rfl
  simp only [Nat.cast_zero, add_zero]
  push_cast at hsum ⊢
  linarith

/-- **Explicit bound of the remainder**, at even order `m = 2k`. -/
theorem norm_emRem_le {k : ℕ} (hk : k ≠ 0) {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 1 < s.re + 2 * k) :
    ‖emRem (2 * k) N s‖ ≤ ‖pw s (2 * k)‖ * (2 / (2 * Real.pi) ^ (2 * k) * (Real.pi ^ 2 / 6)) *
      ((N : ℝ) ^ (-(s.re + 2 * k)) + (N : ℝ) ^ (1 - (s.re + 2 * k)) / (s.re + 2 * k - 1)) := by
  set B := 2 * (2 * k).factorial / (2 * Real.pi) ^ (2 * k) * (Real.pi ^ 2 / 6)
  have hB : ∀ u ∈ Icc (0 : ℝ) 1, |bernoulliFun (2 * k) u| ≤ B := fun u hu => abs_bernoulliFun_le hk hu
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hsm : 1 < s.re + ((2 * k : ℕ) : ℝ) := by push_cast; exact hs
  have hsumm := summable_piece s (2 * k) hsm hN
  have hg := (summable_shift (p := -(s.re + (2 * k : ℕ))) (by linarith) N)
  have hbound : ∀ i : ℕ, ‖piece s (2 * k) ((N : ℝ) + i)‖ ≤
      ‖pw s (2 * k)‖ * ((N : ℝ) + i) ^ (-(s.re + (2 * k : ℕ))) * B := fun i =>
    norm_piece_le s (2 * k) (by positivity) (by linarith) hB
  have htsum : ‖∑' i : ℕ, piece s (2 * k) ((N : ℝ) + i)‖ ≤
      ‖pw s (2 * k)‖ * B * ∑' i : ℕ, ((N : ℝ) + i) ^ (-(s.re + (2 * k : ℕ))) := by
    refine (norm_tsum_le_tsum_norm hsumm.norm).trans ?_
    rw [← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun i => ?_) hsumm.norm (hg.mul_left _)
    calc _ ≤ _ := hbound i
      _ = _ := by ring
  have htail := tsum_shift_le (p := s.re + (2 * k : ℕ)) hsm hN
  unfold emRem
  rw [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast]
  have hfac : (0 : ℝ) < ((2 * k).factorial : ℝ) := by exact_mod_cast (2 * k).factorial_pos
  calc 1 / ((2 * k).factorial : ℝ) * ‖∑' i : ℕ, piece s (2 * k) ((N : ℝ) + i)‖
      ≤ 1 / ((2 * k).factorial : ℝ) * (‖pw s (2 * k)‖ * B *
          ((N : ℝ) ^ (-(s.re + (2 * k : ℕ))) + (N : ℝ) ^ (1 - (s.re + (2 * k : ℕ))) /
            (s.re + (2 * k : ℕ) - 1))) := by
        gcongr
        exact htsum.trans (mul_le_mul_of_nonneg_left htail (by positivity))
    _ = _ := by
        simp only [B]
        push_cast
        field_simp

end Topimatic.BoxCheck.EulerMaclaurin

