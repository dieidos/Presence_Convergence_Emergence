/- Topimatics T13. The tail of the prime-power logarithm on the radius-nine
disk of the public prover's jet of the primes; both branches of its prime_tail estimate.
Principal attachment: T13; location: Proof. -/
import Proof.«2_Emergence».T16_11_WidthRoot
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Proof.«5_The_P_cycle».«52_Certified_window».T05_07_PublishedSources
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.TaylorSeries

noncomputable section
namespace Topimatic.AliciaPrimeJet

open Finset

/-- The weight is 1/k at n=p^k and zero away from prime powers. -/
def logWeight (n : ℕ) := ArithmeticFunction.vonMangoldt n / Real.log n

theorem logWeight_prime_power {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    logWeight (p^k) = 1 / (k : ℝ) := by
  unfold logWeight
  rw [ArithmeticFunction.vonMangoldt_apply_pow hk.ne', ArithmeticFunction.vonMangoldt_apply_prime hp,
    Nat.cast_pow, Real.log_pow]
  have hl : Real.log p ≠ 0 := (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
  have hkr : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  field_simp

private def weight (x : ℝ) := 1 / x^11
private def integralTail (x : ℝ) := 1 / (10*x^10)

/-- Discrete comparison with the integral of t^(-11). -/
private lemma tail_step {x : ℝ} (hx : 0 < x) :
    weight (x+1) ≤ integralTail x - integralTail (x+1) := by
  unfold weight integralTail
  have hx1 : 0 < x+1 := by linarith
  field_simp
  rw [← sub_nonneg]
  ring_nf
  positivity

private lemma weight_step {x : ℝ} (hx : 0 < x) : weight (x+1) ≤ weight x := by
  unfold weight
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ hx.le (by linarith) 11)

private lemma psi_step (n : ℕ) :
    Chebyshev.psi (↑(n+1) : ℝ) = Chebyshev.psi n + ArithmeticFunction.vonMangoldt (n+1) := by
  simp only [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast, ← Nat.range_succ_eq_Icc_zero]
  exact sum_range_succ _ _

private def budget (c : ℝ) (n : ℕ) :=
  c * integralTail n + (c*n - Chebyshev.psi n) * weight n

private lemma budget_step (c : ℝ) (hc : 0 ≤ c) {n : ℕ} (hn : 0 < n)
    (hpsi : Chebyshev.psi n ≤ c*n) :
    ArithmeticFunction.vonMangoldt (n+1) * weight (n+1) + budget c (n+1) ≤ budget c n := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have h₁ := mul_nonneg hc (sub_nonneg.mpr (tail_step hn'))
  have h₂ := mul_nonneg (sub_nonneg.mpr hpsi) (sub_nonneg.mpr (weight_step hn'))
  unfold budget
  rw [psi_step]
  push_cast
  nlinarith only [h₁, h₂]

private lemma arithmetic_sum_bound {N : ℕ} (hN : 8 ≤ N) (m : ℕ) :
    ∑ j ∈ range m, ArithmeticFunction.vonMangoldt (N+j+1) * weight (N+j+1)
      ≤ budget (EmergenceAlign.thetaXe N) N := by
  let c := EmergenceAlign.thetaXe N
  have hNR : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hpsi (j : ℕ) : Chebyshev.psi (↑(N+j) : ℝ) ≤ c * (N+j : ℕ) := by
    apply EmergenceAlign.psi_le_thetaX
    · exact EmergenceAlign.exp_two_le_eight.trans (by exact_mod_cast hN)
    · exact_mod_cast (Nat.le_add_right N j)
  have hc : 0 ≤ c := by
    have h := hpsi 0
    simp at h
    exact nonneg_of_mul_nonneg_left ((Chebyshev.psi_nonneg N).trans h) hNR
  have aux (j : ℕ) : ∑ i ∈ range j, ArithmeticFunction.vonMangoldt (N+i+1) * weight (N+i+1)
      + budget c (N+j) ≤ budget c N := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [sum_range_succ]
      have h := budget_step c hc (n := N+j) (by omega) (hpsi j)
      push_cast at *
      rw [← Nat.add_assoc N j 1]
      linarith
  have rem : 0 ≤ budget c (N+m) := by
    unfold budget
    exact add_nonneg (mul_nonneg hc (by unfold integralTail; positivity))
      (mul_nonneg (sub_nonneg.mpr (hpsi m)) (by unfold weight; positivity))
  linarith [aux m]

/-- Prime-power logarithm at the anchor. -/
def logTerm (s : ℂ) (n : ℕ) : ℂ := (logWeight n : ℂ) / (n : ℂ)^s

private lemma term_bound {N n : ℕ} (hN : 1 < N) (hn : N ≤ n) {s : ℂ} (hs : 11 ≤ s.re) :
    ‖logTerm s n‖ ≤ ArithmeticFunction.vonMangoldt n * weight n / Real.log N ∧
    ‖logTerm s n‖ ≤ weight n := by
  have hn1 : (1 : ℝ) < n := by exact_mod_cast lt_of_lt_of_le hN hn
  have hlN : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  have hln : 0 < Real.log n := Real.log_pos hn1
  have hlog : Real.log N ≤ Real.log n := Real.log_le_log (by positivity) (by exact_mod_cast hn)
  have hw : 0 ≤ logWeight n := div_nonneg ArithmeticFunction.vonMangoldt_nonneg hln.le
  have hle : logWeight n ≤ 1 :=
    (div_le_one hln).mpr ArithmeticFunction.vonMangoldt_le_log
  have hd : (n : ℝ)^11 ≤ (n : ℝ)^s.re := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hn1.le
    exact_mod_cast hs
  rw [logTerm, norm_div, Complex.norm_of_nonneg hw, Complex.norm_natCast_cpow_of_pos (by omega)]
  have h := div_le_div_of_nonneg_left hw (by positivity) hd
  constructor
  · apply h.trans
    have h' := div_le_div_of_nonneg_left (ArithmeticFunction.vonMangoldt_nonneg (n := n)) hlN hlog
    calc logWeight n / (n : ℝ)^11 ≤
        (ArithmeticFunction.vonMangoldt n / Real.log N) / (n : ℝ)^11 :=
          div_le_div_of_nonneg_right h' (by positivity)
      _ = _ := by unfold weight; ring
  · exact h.trans (div_le_div_of_nonneg_right hle (by positivity))

theorem log_tail_bound {N : ℕ} (hN : 8 ≤ N) {s : ℂ} (hs : 11 ≤ s.re) :
    ∑' j : ℕ, ‖logTerm s (N+j+1)‖ ≤
      min (1 / (10*(N : ℝ)^10))
        ((11 * EmergenceAlign.thetaXe N * N / 10 - Chebyshev.psi N) /
          ((N : ℝ)^11 * Real.log N)) := by
  have hnr : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlog : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have bounds (j : ℕ) := term_bound (s := s) (N := N) (n := N+j+1) (by omega) (by omega) hs
  apply le_min
  · apply Real.tsum_le_of_sum_range_le (fun _ => norm_nonneg _)
    intro m
    have aux : ∑ j ∈ range m, ‖logTerm s (N+j+1)‖ ≤ integralTail N - integralTail (N+m) := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [sum_range_succ]
        have h := tail_step (x := (N : ℝ)+m) (by positivity)
        have b := (bounds m).2
        push_cast at *
        rw [← add_assoc (N : ℝ) (m : ℝ) 1]
        linarith
    have hm : 0 ≤ integralTail (N+m : ℕ) := by unfold integralTail; positivity
    push_cast at hm
    exact aux.trans (sub_le_self _ hm)
  · apply Real.tsum_le_of_sum_range_le (fun _ => norm_nonneg _)
    intro m
    calc
      _ ≤ ∑ j ∈ range m, ArithmeticFunction.vonMangoldt (N+j+1) * weight (N+j+1) / Real.log N :=
        sum_le_sum fun j _ => by simpa using (bounds j).1
      _ = _ := (Finset.sum_div _ _ _).symm
      _ ≤ budget (EmergenceAlign.thetaXe N) N / Real.log N :=
        div_le_div_of_nonneg_right (arithmetic_sum_bound hN m) hlog.le
      _ = _ := by unfold budget integralTail weight; field_simp; ring


theorem logTerm_summable {s : ℂ} (hs : 11 ≤ s.re) : Summable (logTerm s) := by
  apply (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 11)).of_norm_bounded_eventually_nat
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  exact (term_bound (N := 2) (by norm_num) hn hs).2

private lemma prime_sum (s : ℂ) (hs : 11 ≤ s.re) (p : Nat.Primes) :
    ∑' k : ℕ, logTerm s (p.val ^ (k+1)) = -Complex.log (1 - (p.val : ℂ)^(-s)) := by
  have hlt : ‖(p.val : ℂ)^(-s)‖ < 1 := by
    rw [Complex.norm_natCast_cpow_of_pos p.prop.pos, Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.prop.one_lt) (by linarith)
  have h := (hasSum_nat_add_iff' 1).mpr (Complex.hasSum_taylorSeries_neg_log hlt)
  simp only [sum_range_one, pow_zero, Nat.cast_zero, div_zero, sub_zero] at h
  rw [← h.tsum_eq]
  apply tsum_congr
  intro k
  rw [logTerm, logWeight_prime_power p.prop (Nat.succ_pos k), Nat.cast_pow,
    ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul, Complex.cpow_neg]
  push_cast
  simp only [inv_pow]
  ring

/-- Reindex the absolutely convergent logarithm by prime powers, then use
Mathlib's Euler product for ζ. -/
theorem exp_log_series {s : ℂ} (hs : 11 ≤ s.re) :
    Complex.exp (∑' n : ℕ, logTerm s n) = riemannZeta s := by
  let S := {n : ℕ | IsPrimePow n}
  let f := fun x : S => logTerm s x.val
  let g := fun x : Nat.Primes × ℕ => logTerm s (x.1.val^(x.2+1))
  have support : Function.support (logTerm s) ⊆ S := by
    intro n hn
    by_contra h
    exact hn (by simp [logTerm, logWeight, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr h])
  have hsumm : Summable g := (Nat.Primes.prodNatEquiv.summable_iff (f := f)).mpr
    ((logTerm_summable hs).subtype S)
  rw [← riemannZeta_eulerProduct_exp_log (by linarith : 1 < s.re)]
  congr 1
  calc
    _ = ∑' i : S, f i := (tsum_subtype_eq_of_support_subset support).symm
    _ = ∑' x : Nat.Primes × ℕ, g x := (Nat.Primes.prodNatEquiv.tsum_eq f).symm
    _ = ∑' p : Nat.Primes, ∑' k : ℕ, logTerm s (p.val ^ (k+1)) := hsumm.tsum_prod
    _ = _ := tsum_congr (prime_sum s hs)


def logHead (s : ℂ) (N : ℕ) := ∑ n ∈ range (N+1), logTerm s n

def tailRadius (N : ℕ) :=
  min (1 / (10*(N : ℝ)^10))
    ((11 * EmergenceAlign.thetaXe N * N / 10 - Chebyshev.psi N) /
      ((N : ℝ)^11 * Real.log N))

private lemma head_small {s : ℂ} (hs : 11 ≤ s.re) (N : ℕ) :
    ‖logHead s N‖ ≤ 1/10 := by
  apply (norm_sum_le _ _).trans
  cases N with
  | zero => simp [logTerm, logWeight]
  | succ m =>
    have aux : (∑ n ∈ range (m+2), ‖logTerm s n‖) + integralTail (m+1) ≤ 1/10 := by
      induction m with
      | zero => norm_num [Finset.sum_range_succ, logTerm, logWeight, integralTail]
      | succ m ih =>
        rw [show m.succ+2 = (m+2)+1 by omega, Finset.sum_range_succ]
        have h := tail_step (x := (m : ℝ)+1) (by positivity)
        have ht := (term_bound (s := s) (N := 2) (n := m+2) (by norm_num) (by omega) hs).2
        push_cast at *
        have eq : (m : ℝ)+2 = (m+1)+1 := by ring
        rw [eq] at ht
        linarith
    have hn : 0 ≤ integralTail (m+1 : ℝ) := by unfold integralTail; positivity
    linarith

/-- The finite logarithm, exponentiated as in prime_jet, approximates the
actual ζ throughout the small disk; this supplies the input to Cauchy's
coefficient estimate, before continuation to the contour. -/
theorem norm_zeta_sub_exp_head {N : ℕ} (hN : 8 ≤ N) {s : ℂ} (hs : 11 ≤ s.re) :
    ‖riemannZeta s - Complex.exp (logHead s N)‖ ≤
      Real.exp (1/10) * Real.exp (tailRadius N) * tailRadius N := by
  let tail := ∑' j : ℕ, logTerm s (N+j+1)
  have summ := logTerm_summable hs
  have summNorm := (summable_nat_add_iff (N+1)).mpr (summable_norm_iff.mpr summ)
  have ht : ‖tail‖ ≤ tailRadius N := by
    apply (norm_tsum_le_tsum_norm ?_).trans (log_tail_bound hN hs)
    simpa [Nat.add_comm, Nat.add_assoc, Nat.add_left_comm] using summNorm
  have split : logHead s N + tail = ∑' n : ℕ, logTerm s n := by
    simpa [logHead, tail, Nat.add_comm, Nat.add_assoc, Nat.add_left_comm] using
      summ.sum_add_tsum_nat_add (N+1)
  have h₁ : ‖Complex.exp (logHead s N)‖ ≤ Real.exp (1/10) := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (head_small hs N))
  have h₂ : ‖Complex.exp tail - 1‖ ≤ ‖tail‖ * Real.exp ‖tail‖ := by
    simpa using Complex.norm_exp_sub_sum_le_norm_mul_exp tail 1
  rw [← exp_log_series hs, ← split, Complex.exp_add, ← mul_sub_one, norm_mul]
  calc
    _ ≤ Real.exp (1/10) * (‖tail‖ * Real.exp ‖tail‖) :=
      mul_le_mul h₁ h₂ (norm_nonneg _) (Real.exp_pos _).le
    _ ≤ Real.exp (1/10) * (tailRadius N * Real.exp (tailRadius N)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul ht (Real.exp_le_exp.mpr ht)
        (Real.exp_pos _).le ((norm_nonneg _).trans ht)) (Real.exp_pos _).le
    _ = _ := by ring


open Complex Filter Topology Metric PublishedHypotheses

/-- The large circle includes 1 for both verification rectangles. Use the actual removable
extension, whose value at 1 is the residue. -/
theorem differentiable_zetaReg : Differentiable ℂ zetaReg := by
  rw [← differentiableOn_univ]
  apply (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
    (c := (1:ℂ)) Filter.univ_mem).mp
  refine ⟨?_, zetaReg_continuous.continuousAt⟩
  intro s hs
  have h1 : s ≠ 1 := hs.2
  have eq : zetaReg =ᶠ[𝓝 s] fun z => (z-1) * riemannZeta z := by
    filter_upwards [eventually_ne_nhds h1] with z hz using by simp [zetaReg, hz]
  exact (((differentiableAt_id.sub_const (1 : ℂ)).mul (differentiableAt_riemannZeta h1)).congr_of_eventuallyEq eq).differentiableWithinAt

def regularHead (N : ℕ) (s : ℂ) := (s-1) * Complex.exp (logHead s N)

private lemma regularHead_differentiable (N : ℕ) : Differentiable ℂ (regularHead N) := by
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

/-- Numerator for all coefficient errors from the prime-power cut on radius 9. -/
def smallCircleError (center : ℂ) (N : ℕ) :=
  (‖center-1‖+9) * Real.exp (1/10) * Real.exp (tailRadius N) * tailRadius N

theorem smallCircle_bound {a z : ℂ} (ha : a.re = 20) (hz : ‖z-a‖ ≤ 9) {N : ℕ} (hN : 8 ≤ N) :
    ‖zetaReg z - regularHead N z‖ ≤ smallCircleError a N := by
  have h := Complex.re_le_norm (a-z)
  rw [Complex.sub_re, norm_sub_rev, ha] at h
  have hs : 11 ≤ z.re := by linarith
  have hne : z ≠ 1 := by rintro rfl; norm_num at hs
  have he := norm_zeta_sub_exp_head hN hs
  have ht : ‖z-1‖ ≤ ‖a-1‖+9 := by
    calc ‖z-1‖ = ‖(a-1)+(z-a)‖ := by congr 1; ring
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add_right hz _)
  simp only [zetaReg, hne, if_false, regularHead, ← mul_sub, norm_mul]
  unfold smallCircleError
  simpa only [mul_assoc] using mul_le_mul ht he (norm_nonneg _) (by positivity)

theorem prime_coefficient_error {a : ℂ} (ha : a.re = 20) {N : ℕ} (hN : 8 ≤ N) (j : ℕ) :
    ‖iteratedDeriv j (fun z => zetaReg z - regularHead N z) a / (j.factorial : ℂ)‖ ≤
      smallCircleError a N / 9^j := by
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j (by norm_num : (0:ℝ) < 9)
    (differentiable_zetaReg.sub (regularHead_differentiable N)).diffContOnCl
    (fun z hz => smallCircle_bound ha (mem_sphere_iff_norm.mp hz).le hN)
  rw [norm_div, Complex.norm_natCast, div_le_iff₀ (by positivity)]
  simpa only [div_eq_mul_inv, mul_comm, mul_assoc, mul_left_comm] using h

/-- Cauchy's estimate on the extra quarter-radius used by the public prover for the
derivative of its recentered polynomial. The remaining input is a uniform
value error on that sphere. -/
theorem panel_derivative_error (poly : ℂ → ℂ) (hp : Differentiable ℂ poly) (s : ℂ) (E : ℝ)
    (valueError : ∀ z ∈ Metric.sphere s (1/4), ‖zetaReg z - poly z‖ ≤ E) :
    ‖deriv zetaReg s - deriv poly s‖ ≤ E / (1/4) := by
  have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0:ℝ) < 1/4)
    (differentiable_zetaReg.sub hp).diffContOnCl valueError
  rwa [deriv_sub (differentiable_zetaReg s) (hp s)] at h


def coefficient (f : ℂ → ℂ) (a : ℂ) (j : ℕ) : ℂ :=
  iteratedDeriv j f a / (j.factorial : ℂ)

def jet (f : ℂ → ℂ) (a : ℂ) (degree : ℕ) (z : ℂ) : ℂ :=
  ∑ j ∈ range (degree+1), coefficient f a j * (z-a)^j

private lemma large_coefficient_bound {a : ℂ} {M : ℝ}
    (large : ∀ z ∈ sphere a 32, ‖zetaReg z‖ ≤ M) (j : ℕ) :
    ‖coefficient zetaReg a j‖ ≤ M / 32^j := by
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j
    (by norm_num : (0:ℝ) < 32) differentiable_zetaReg.diffContOnCl large
  rw [coefficient, norm_div, Complex.norm_natCast, div_le_iff₀ (by positivity)]
  simpa only [div_eq_mul_inv, mul_comm, mul_assoc, mul_left_comm] using h

/-- Cauchy's two-circle continuation, with exactly the two error terms used
by truncation_errors at length L. The remaining analytic premise is the
large-circle modulus estimate for the *regularized* zeta function. -/
theorem jet_value_error {a z : ℂ} (ha : a.re = 20) {N : ℕ} (hN : 8 ≤ N)
    (degree : ℕ) {M L : ℝ} (hM : 0 ≤ M) (hz : ‖z-a‖ ≤ L) (hL : L < 32)
    (large : ∀ w ∈ sphere a 32, ‖zetaReg w‖ ≤ M) :
    ‖zetaReg z - jet (regularHead N) a degree z‖ ≤
      M * (L/32)^(degree+1) / (1-L/32) +
      smallCircleError a N * ∑ j ∈ range (degree+1), (L/9)^j := by
  let term := fun j : ℕ => coefficient zetaReg a j * (z-a)^j
  have ht : HasSum term (zetaReg z) := by
    simpa [term, coefficient, div_eq_mul_inv, smul_eq_mul, mul_assoc, mul_comm, mul_left_comm]
      using Complex.hasSum_taylorSeries_of_entire differentiable_zetaReg a z
  have hsplit : jet zetaReg a degree z + ∑' j, term (j+(degree+1)) = zetaReg z :=
    (ht.summable.sum_add_tsum_nat_add (degree+1)).trans ht.tsum_eq
  have hL0 := (norm_nonneg _).trans hz
  have hr0 : 0 ≤ L/32 := by positivity
  have hr : L/32 < 1 := by linarith
  have hb (j : ℕ) : ‖term j‖ ≤ M*(L/32)^j := by
    unfold term
    rw [norm_mul, norm_pow]
    exact (mul_le_mul (large_coefficient_bound large j) (pow_le_pow_left₀ (norm_nonneg _) hz j)
      (by positivity) (by positivity)).trans_eq (by rw [div_pow]; ring)
  have hgeo := (hasSum_geometric_of_lt_one hr0 hr).mul_left (M*(L/32)^(degree+1))
  have htail : ‖∑' j, term (j+(degree+1))‖ ≤ M*(L/32)^(degree+1)/(1-L/32) := by
    apply (norm_tsum_le_tsum_norm ?_).trans
    · apply (Summable.tsum_le_tsum ?_ ?_ hgeo.summable).trans_eq
        (hgeo.tsum_eq.trans (by ring))
      · intro j
        simpa [pow_add, mul_comm, mul_assoc, mul_left_comm] using hb (j+(degree+1))
      · exact summable_norm_iff.mpr ((summable_nat_add_iff _).mpr ht.summable)
    · exact summable_norm_iff.mpr ((summable_nat_add_iff _).mpr ht.summable)
  have hm : 0 ≤ smallCircleError a N := by
    have h := prime_coefficient_error ha hN 0
    simpa using (norm_nonneg _).trans h
  have hdiff : ‖jet zetaReg a degree z - jet (regularHead N) a degree z‖ ≤
      smallCircleError a N * ∑ j ∈ range (degree+1), (L/9)^j := by
    rw [jet, jet, ← sum_sub_distrib, Finset.mul_sum]
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro j _
    rw [← sub_mul, norm_mul, norm_pow]
    have hj := prime_coefficient_error ha hN j
    rw [iteratedDeriv_fun_sub (differentiable_zetaReg.analyticAt a |>.contDiffAt)
      ((regularHead_differentiable N).analyticAt a |>.contDiffAt), sub_div] at hj
    exact (mul_le_mul hj (pow_le_pow_left₀ (norm_nonneg _) hz j)
      (by positivity) (by positivity)).trans_eq (by rw [div_pow]; ring)
  calc
    _ = ‖(∑' j, term (j+(degree+1))) + (jet zetaReg a degree z - jet (regularHead N) a degree z)‖ := by
      congr 1
      rw [← hsplit]
      ring
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add htail hdiff)

end Topimatic.AliciaPrimeJet
