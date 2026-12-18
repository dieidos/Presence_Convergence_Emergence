/- Topimatics T13; step G5 of level B of the generic verifier.
Principal attachment: T13; location: Proof.
The jet of the primes of `AliciaPrimeJet` with its constants as parameters: any anchor `a` and small
radius `r` with `a.re - r ≥ 11` (the public prover takes `a.re = 20`, `r = 9`), any large radius `R`
(the public prover takes 32), any derivative radius `ρ` (the public prover takes 1/4), any cut `N ≥ 8` and
any degree. The tail bounds of `AliciaPrimeJet` hold for every `Re s ≥ 11` and are reused as
they stand. What remains of level B: the bound of `(s-1)ζ(s)` on the large circle (G6), the
coefficients of the jet as a computation of formal series (G7), certified dyadic
enclosures of log, exp, cos and sin (G8), the decidable panel check (G9). An anchor with
`a.re - r` between 1 and 11 would need the tail with a real exponent: not done here.
Not imported by the path. -/
import Proof.«7_The_E_cycle».«71_Presence».T13_11_AliciaPrimeJet

noncomputable section
namespace Topimatic.AliciaPrimeJet.Generic
open Finset Complex Metric PublishedHypotheses Topimatic.AliciaPrimeJet

theorem regularHead_differentiable (N : ℕ) : Differentiable ℂ (regularHead N) := by
  have hh : Differentiable ℂ (fun z => logHead z N) := by
    apply Differentiable.fun_sum
    intro n _
    by_cases hn : n = 0
    · simp [hn, logTerm, logWeight, differentiable_const]
    have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    intro z
    apply DifferentiableAt.div (differentiableAt_const _)
    · exact differentiableAt_id.const_cpow (Or.inl hnc)
    · exact Complex.cpow_ne_zero_iff.mpr (.inl hnc)
  exact (differentiable_id.sub_const (1 : ℂ)).mul (Complex.differentiable_exp.comp hh)

/-- Numerator of the coefficient errors from the prime-power cut, on the small radius `r`. -/
def smallCircleError (center : ℂ) (r : ℝ) (N : ℕ) :=
  (‖center-1‖+r) * Real.exp (1/10) * Real.exp (tailRadius N) * tailRadius N

theorem smallCircle_bound {a z : ℂ} {r : ℝ} (hdisk : 11 ≤ a.re - r) (hz : ‖z-a‖ ≤ r)
    {N : ℕ} (hN : 8 ≤ N) :
    ‖zetaReg z - regularHead N z‖ ≤ smallCircleError a r N := by
  have h := Complex.re_le_norm (a-z)
  rw [Complex.sub_re, norm_sub_rev] at h
  have hs : 11 ≤ z.re := by linarith
  have hne : z ≠ 1 := by rintro rfl; norm_num at hs
  have he := norm_zeta_sub_exp_head hN hs
  have ht : ‖z-1‖ ≤ ‖a-1‖+r := by
    calc ‖z-1‖ = ‖(a-1)+(z-a)‖ := by congr 1; ring
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add_right hz _)
  simp only [zetaReg, hne, if_false, regularHead, ← mul_sub, norm_mul]
  unfold smallCircleError
  have hr : 0 ≤ ‖a-1‖+r := add_nonneg (norm_nonneg _) ((norm_nonneg _).trans hz)
  simpa only [mul_assoc] using mul_le_mul ht he (norm_nonneg _) hr

theorem prime_coefficient_error {a : ℂ} {r : ℝ} (hr : 0 < r) (hdisk : 11 ≤ a.re - r)
    {N : ℕ} (hN : 8 ≤ N) (j : ℕ) :
    ‖iteratedDeriv j (fun z => zetaReg z - regularHead N z) a / (j.factorial : ℂ)‖ ≤
      smallCircleError a r N / r^j := by
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hr
    (differentiable_zetaReg.sub (regularHead_differentiable N)).diffContOnCl
    (fun z hz => smallCircle_bound hdisk (mem_sphere_iff_norm.mp hz).le hN)
  rw [norm_div, Complex.norm_natCast, div_le_iff₀ (by positivity)]
  simpa only [div_eq_mul_inv, mul_comm, mul_assoc, mul_left_comm] using h


private lemma large_coefficient_bound {a : ℂ} {R M : ℝ} (hR : 0 < R)
    (large : ∀ z ∈ sphere a R, ‖zetaReg z‖ ≤ M) (j : ℕ) :
    ‖coefficient zetaReg a j‖ ≤ M / R^j := by
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hR
    differentiable_zetaReg.diffContOnCl large
  rw [coefficient, norm_div, Complex.norm_natCast, div_le_iff₀ (by positivity)]
  simpa only [div_eq_mul_inv, mul_comm, mul_assoc, mul_left_comm] using h

/-- **Step G5.** Cauchy's two-circle continuation for any anchor and small radius with `a.re − r ≥ 11`, large radius,
cut and degree. Besides `11 ≤ a.re − r`, the premise is the large-circle bound `M` of `(s-1)ζ(s)` (G6). -/
theorem jet_value_error {a z : ℂ} {r R : ℝ} (hr : 0 < r) (hdisk : 11 ≤ a.re - r)
    {N : ℕ} (hN : 8 ≤ N) (degree : ℕ) {M L : ℝ} (hM : 0 ≤ M) (hz : ‖z-a‖ ≤ L) (hL : L < R)
    (large : ∀ w ∈ sphere a R, ‖zetaReg w‖ ≤ M) :
    ‖zetaReg z - jet (regularHead N) a degree z‖ ≤
      M * (L/R)^(degree+1) / (1-L/R) +
      smallCircleError a r N * ∑ j ∈ range (degree+1), (L/r)^j := by
  let term := fun j : ℕ => coefficient zetaReg a j * (z-a)^j
  have ht : HasSum term (zetaReg z) := by
    simpa [term, coefficient, div_eq_mul_inv, smul_eq_mul, mul_assoc, mul_comm, mul_left_comm]
      using Complex.hasSum_taylorSeries_of_entire differentiable_zetaReg a z
  have hsplit : jet zetaReg a degree z + ∑' j, term (j+(degree+1)) = zetaReg z :=
    (ht.summable.sum_add_tsum_nat_add (degree+1)).trans ht.tsum_eq
  have hL0 := (norm_nonneg _).trans hz
  have hR : 0 < R := lt_of_le_of_lt hL0 hL
  have hr0 : 0 ≤ L/R := by positivity
  have hr1 : L/R < 1 := (div_lt_one hR).mpr hL
  have hb (j : ℕ) : ‖term j‖ ≤ M*(L/R)^j := by
    unfold term
    rw [norm_mul, norm_pow]
    exact (mul_le_mul (large_coefficient_bound hR large j)
      (pow_le_pow_left₀ (norm_nonneg _) hz j) (by positivity) (by positivity)).trans_eq
      (by rw [div_pow]; ring)
  have hgeo := (hasSum_geometric_of_lt_one hr0 hr1).mul_left (M*(L/R)^(degree+1))
  have htail : ‖∑' j, term (j+(degree+1))‖ ≤ M*(L/R)^(degree+1)/(1-L/R) := by
    apply (norm_tsum_le_tsum_norm ?_).trans
    · apply (Summable.tsum_le_tsum ?_ ?_ hgeo.summable).trans_eq
        (hgeo.tsum_eq.trans (by ring))
      · intro j
        simpa [pow_add, mul_comm, mul_assoc, mul_left_comm] using hb (j+(degree+1))
      · exact summable_norm_iff.mpr ((summable_nat_add_iff _).mpr ht.summable)
    · exact summable_norm_iff.mpr ((summable_nat_add_iff _).mpr ht.summable)
  have hm : 0 ≤ smallCircleError a r N := by
    have h := prime_coefficient_error hr hdisk hN 0
    simpa using (norm_nonneg _).trans h
  have hdiff : ‖jet zetaReg a degree z - jet (regularHead N) a degree z‖ ≤
      smallCircleError a r N * ∑ j ∈ range (degree+1), (L/r)^j := by
    rw [jet, jet, ← sum_sub_distrib, Finset.mul_sum]
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro j _
    rw [← sub_mul, norm_mul, norm_pow]
    have hj := prime_coefficient_error hr hdisk hN j
    rw [iteratedDeriv_fun_sub (differentiable_zetaReg.analyticAt a |>.contDiffAt)
      ((regularHead_differentiable N).analyticAt a |>.contDiffAt), sub_div] at hj
    exact (mul_le_mul hj (pow_le_pow_left₀ (norm_nonneg _) hz j)
      (by positivity) (by positivity)).trans_eq (by rw [div_pow]; ring)
  calc
    _ = ‖(∑' j, term (j+(degree+1))) +
          (jet zetaReg a degree z - jet (regularHead N) a degree z)‖ := by
      congr 1
      rw [← hsplit]
      ring
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add htail hdiff)

/-- The public prover's constants are an instance: anchor of real part 20, radii 9 and 32. -/
theorem jet_value_error_engine {a z : ℂ} (ha : a.re = 20) {N : ℕ} (hN : 8 ≤ N)
    (degree : ℕ) {M L : ℝ} (hM : 0 ≤ M) (hz : ‖z-a‖ ≤ L) (hL : L < 32)
    (large : ∀ w ∈ sphere a 32, ‖zetaReg w‖ ≤ M) :
    ‖zetaReg z - jet (regularHead N) a degree z‖ ≤
      M * (L/32)^(degree+1) / (1-L/32) +
      smallCircleError a 9 N * ∑ j ∈ range (degree+1), (L/9)^j :=
  jet_value_error (by norm_num) (by rw [ha]; norm_num) hN degree hM hz hL large

end Topimatic.AliciaPrimeJet.Generic
