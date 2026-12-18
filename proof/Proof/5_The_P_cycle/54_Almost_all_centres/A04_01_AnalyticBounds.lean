/- Principal attachment: A4; location: Proof.
Used by the 33 anchors: A12, A13, A4, AF, T1, T4, T6. -/
import Proof.«1_Framework».T01_01_Foundation
import Proof.«2_Emergence».T16_01_FineBracket
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_01_TwoReadings
import Proof.«5_The_P_cycle».«51_Barrier_for_upper_bounds».T04_01_PropositionN

/-!
# Proposition 5.4.a and clause (c) of the Hand

No `sorry`, no `axiom`. Named hypotheses, both classical:
`ExplicitFormula` and `WeightedHilbert`. `BinetBound` is proved here (`binetBound`).
-/

open Topimatic MeasureTheory Filter Topology

namespace Topimatic.ClauseC

/-! ## Almost all centres with the fine bracket -/

/-- The archimedean half with the fine bracket, under `BinetBound`. -/
theorem archBound_fine (hB : BinetBound) {κ : ℝ} (hκ : 0 < κ) :
    ArchBound (fun S c => Fine.fine aPsi (erfcR κ) (c - κ * S)) κ := by
  intro S c hS hc
  have h := binet_arch_ge hB hS hκ hc
  have hx : 0 < c - κ * S := by linarith
  have e := Fine.fine_eq aPsi (erfcR κ) hx
  simp only [e]
  rw [Fine.erfcB_eq_erfcR] at h
  have hid : S / (2 * Real.sqrt Real.pi) *
        ((1 - erfcR κ) * (Real.log ((c - κ * S) / 2) - 1 / (c - κ * S)) - Real.log Real.pi
          - (aPsi + 1) * erfcR κ)
      = S / (2 * Real.sqrt Real.pi) *
        ((Real.log ((c - κ * S) / 2) - 1 / (c - κ * S))
          - (Real.log ((c - κ * S) / 2) - 1 / (c - κ * S) + aPsi + 1) * erfcR κ)
        - S / (2 * Real.sqrt Real.pi) * Real.log Real.pi := by ring
  rw [hid]
  linarith

/-- **Proposition 5.4.a as the paper states it**, fine bracket included. -/
theorem almost_all_centres_fine {ι : Type*} (Z : Spectrum ι) (hEF : ExplicitFormula Z)
    {C₁ : ℝ} (hC : 0 ≤ C₁) (hH : WeightedHilbert C₁) (hB : BinetBound)
    {κ : ℝ} (hκ : 1 ≤ κ) {S T : ℝ} (hS : 0 < S) (hT : 0 < T) (hTκ : 2 ≤ T - κ * S)
    (hD : 0 < Dgap (fun S c => Fine.fine aPsi (erfcR κ) (c - κ * S)) S T) :
    (∫ c in T..2 * T, primeSum S c ^ 2 ≤ meanSqBound C₁ S T) ∧
      volume {c : ℝ | c ∈ Set.Icc T (2 * T) ∧ k Z.γ S c ≤ 0}
        ≤ ENNReal.ofReal (4 * meanSqBound C₁ S T /
            Dgap (fun S c => Fine.fine aPsi (erfcR κ) (c - κ * S)) S T ^ 2) := by
  have he : erfcR κ < 1 := by
    have h1 := erfcR_le_exp_neg_one hκ
    have h2 : Real.exp (-1) < 1 := by
      rw [Real.exp_lt_one_iff]; norm_num
    linarith
  refine almost_all_centres Z hEF hC hH (archBound_fine hB (by linarith)) hS hT hTκ ?_ hD
  intro c hc _
  rcases hc.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact (Fine.fine_strict_mono aPsi he (by linarith) (by linarith)).le

/-! ## The constant `C₁` in closed form -/

/-- Preissmann's constant. Its admissibility is a published theorem, kept as a hypothesis. -/
noncomputable def C1Pre : ℝ := Real.pi * Real.sqrt (1 + 2 / 3 * Real.sqrt (6 / 5))

theorem C1Pre_pos : 0 < C1Pre := by
  unfold C1Pre
  have := Real.pi_pos
  positivity


/-! ## Clause (c): the prime side as a series -/

theorem summable_sinWeight {S : ℝ} (hS : 0 < S) (t : ℝ) :
    Summable (fun n : ℕ => primeTerm S 0 n * |Real.sin (t * Real.log n)|) := by
  refine Summable.of_nonneg_of_le
    (fun n => mul_nonneg (primeTerm_zero_nonneg S n) (abs_nonneg _)) (fun n => ?_)
    (summable_primeTerm_zero hS)
  exact mul_le_of_le_one_right (primeTerm_zero_nonneg S n) (Real.abs_sin_le_one _)

theorem primeSum_difference {S : ℝ} (hS : 0 < S) (c t : ℝ) :
    |primeSum S (c + t) - primeSum S (c - t)|
      ≤ 2 * ∑' n : ℕ, primeTerm S 0 n * |Real.sin (t * Real.log n)| := by
  unfold primeSum
  rw [← (summable_primeTerm hS (c + t)).tsum_sub (summable_primeTerm hS (c - t)),
    ← tsum_mul_left]
  have hsw := summable_sinWeight hS t
  have hterm : ∀ n : ℕ, ‖primeTerm S (c + t) n - primeTerm S (c - t) n‖
      ≤ 2 * (primeTerm S 0 n * |Real.sin (t * Real.log n)|) := by
    intro n
    have ha := primeTerm_zero_nonneg S n
    have := Topimatic.TwoLevels.prime_side_difference {n} (fun _ => primeTerm S 0 n)
      (fun _ => Real.log n) (fun _ _ => ha) c t
    simp only [Finset.sum_singleton] at this
    rw [primeTerm_eq_mul_cos S (c + t) n, primeTerm_eq_mul_cos S (c - t) n, Real.norm_eq_abs,
      ← mul_sub]
    exact this
  exact (norm_tsum_le_tsum_norm
      (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm (hsw.mul_left 2))).trans
    ((Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm (hsw.mul_left 2)).tsum_le_tsum hterm
      (hsw.mul_left 2))

/-- Clause (c) under `ExplicitFormula`, with the two variations left as letters. -/
theorem clause_c_reduced {ι : Type*} (Z : Spectrum ι) (hEF : ExplicitFormula Z)
    {S : ℝ} (hS : 0 < S) (c t : ℝ) :
    |k Z.γ S (c + t) - k Z.γ S (c - t)|
      ≤ 2 * S / Real.sqrt Real.pi * ∑' n : ℕ, primeTerm S 0 n * |Real.sin (t * Real.log n)|
        + |archTerm S (c + t) - archTerm S (c - t)|
        + |poleTerm S (c + t) - poleTerm S (c - t)| := by
  have h1 : k Z.γ S (c + t) = poleTerm S (c + t) + archTerm S (c + t)
      - S / (2 * Real.sqrt Real.pi) * Real.log Real.pi - S / Real.sqrt Real.pi * primeSum S (c + t) :=
    smoothedDensity_by_primes Z hEF S hS (c + t)
  have h2 : k Z.γ S (c - t) = poleTerm S (c - t) + archTerm S (c - t)
      - S / (2 * Real.sqrt Real.pi) * Real.log Real.pi - S / Real.sqrt Real.pi * primeSum S (c - t) :=
    smoothedDensity_by_primes Z hEF S hS (c - t)
  have hp := primeSum_difference hS c t
  have hq : 0 ≤ S / Real.sqrt Real.pi := by positivity
  have hmul := mul_le_mul_of_nonneg_left hp hq
  rw [h1, h2]
  have eq : poleTerm S (c + t) + archTerm S (c + t)
        - S / (2 * Real.sqrt Real.pi) * Real.log Real.pi - S / Real.sqrt Real.pi * primeSum S (c + t)
      - (poleTerm S (c - t) + archTerm S (c - t)
        - S / (2 * Real.sqrt Real.pi) * Real.log Real.pi - S / Real.sqrt Real.pi * primeSum S (c - t))
      = (poleTerm S (c + t) - poleTerm S (c - t)) + (archTerm S (c + t) - archTerm S (c - t))
        - S / Real.sqrt Real.pi * (primeSum S (c + t) - primeSum S (c - t)) := by ring
  rw [eq]
  have habs : |S / Real.sqrt Real.pi * (primeSum S (c + t) - primeSum S (c - t))|
      ≤ S / Real.sqrt Real.pi * (2 * ∑' n : ℕ, primeTerm S 0 n * |Real.sin (t * Real.log n)|) := by
    rw [abs_mul, abs_of_nonneg hq]; exact hmul
  have e2 : 2 * S / Real.sqrt Real.pi * ∑' n : ℕ, primeTerm S 0 n * |Real.sin (t * Real.log n)|
      = S / Real.sqrt Real.pi * (2 * ∑' n : ℕ, primeTerm S 0 n * |Real.sin (t * Real.log n)|) := by
    ring
  rw [e2]
  have t1 := abs_add_le (poleTerm S (c + t) - poleTerm S (c - t) + (archTerm S (c + t) - archTerm S (c - t)))
    (-(S / Real.sqrt Real.pi * (primeSum S (c + t) - primeSum S (c - t))))
  rw [abs_neg, ← sub_eq_add_neg] at t1
  have t2 := abs_add_le (poleTerm S (c + t) - poleTerm S (c - t)) (archTerm S (c + t) - archTerm S (c - t))
  linarith

/-! ## Clause (c): the poles -/

theorem abs_poleTerm_le (S c : ℝ) : |poleTerm S c| ≤ 2 * Real.exp ((1 / 4 - c ^ 2) / S ^ 2) := by
  unfold poleTerm
  rw [Complex.exp_re]
  have hre : (-(((Complex.I / 2 : ℂ) - c) / S) ^ 2).re = (1 / 4 - c ^ 2) / S ^ 2 := by
    rw [div_pow, ← neg_div, ← Complex.ofReal_pow, Complex.div_ofReal_re]
    congr 1
    simp [sq]
    ring
  rw [hre, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_two]
  have h := Real.abs_cos_le_one ((-(((Complex.I / 2 : ℂ) - c) / S) ^ 2).im)
  have hp := Real.exp_pos ((1 / 4 - c ^ 2) / S ^ 2)
  nlinarith [abs_nonneg (Real.cos ((-(((Complex.I / 2 : ℂ) - c) / S) ^ 2).im))]

theorem pole_variation (S : ℝ) {c t : ℝ} (ht : 0 < t) (hc : t < c) :
    |poleTerm S (c + t) - poleTerm S (c - t)| ≤ 4 * Real.exp ((1 / 4 - (c - t) ^ 2) / S ^ 2) := by
  have h1 := abs_poleTerm_le S (c + t)
  have h2 := abs_poleTerm_le S (c - t)
  have hmono : Real.exp ((1 / 4 - (c + t) ^ 2) / S ^ 2) ≤ Real.exp ((1 / 4 - (c - t) ^ 2) / S ^ 2) := by
    apply Real.exp_le_exp.mpr
    apply div_le_div_of_nonneg_right _ (sq_nonneg S)
    nlinarith
  have := abs_sub (poleTerm S (c + t)) (poleTerm S (c - t))
  linarith

/-! ## The digamma function on the line `¼ + iy`, proved from Mathlib -/

/-! ### The Gamma sequence is bounded by Gamma -/

lemma realGammaSeq_le {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : n ≠ 0) :
    Real.GammaSeq x n ≤ Real.Gamma x := by
  have h := Real.BohrMollerup.ge_logGammaSeq (f := Real.log ∘ Real.Gamma) Real.convexOn_log_Gamma
    (fun {y} hy => by
      simp only [Function.comp]
      rw [Real.Gamma_add_one hy.ne', Real.log_mul hy.ne' (Real.Gamma_pos_of_pos hy).ne', add_comm])
    hx hn
  simp only [Function.comp, Real.Gamma_one, Real.log_one, zero_add] at h
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have e : Real.GammaSeq x n = Real.exp (Real.BohrMollerup.logGammaSeq x n) := by
    unfold Real.GammaSeq Real.BohrMollerup.logGammaSeq
    rw [Real.exp_sub, Real.exp_add, Real.exp_sum, Real.rpow_def_of_pos hnpos, mul_comm x,
      Real.exp_log (by exact_mod_cast Nat.factorial_pos n)]
    congr 1
    refine Finset.prod_congr rfl fun j _ => (Real.exp_log ?_).symm
    positivity
  rw [e]
  exact (Real.le_log_iff_exp_le (Real.Gamma_pos_of_pos hx)).mp h

lemma norm_GammaSeq_le {s : ℂ} (hs : 0 < s.re) {n : ℕ} (hn : n ≠ 0) :
    ‖Complex.GammaSeq s n‖ ≤ Real.Gamma s.re := by
  refine le_trans ?_ (realGammaSeq_le hs hn)
  unfold Complex.GammaSeq Real.GammaSeq
  rw [norm_div, norm_mul, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), Complex.norm_natCast,
    norm_prod]
  refine div_le_div_of_nonneg_left (by positivity)
    (Finset.prod_pos fun j _ => by positivity) (Finset.prod_le_prod (fun j _ => by positivity) ?_)
  intro j _
  have := Complex.re_le_norm (s + (j : ℂ))
  simpa using this

/-! ### Differentiability and the logarithmic derivative -/

lemma add_nat_ne_zero {s : ℂ} (hs : 0 < s.re) (j : ℕ) : s + (j : ℂ) ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  linarith

lemma differentiableAt_prod (s : ℂ) (m : ℕ) :
    DifferentiableAt ℂ (fun w : ℂ => ∏ j ∈ Finset.range m, (w + (j : ℂ))) s := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [Finset.prod_range_succ]
    exact ih.mul (by fun_prop)

lemma differentiableAt_cpowN {n : ℕ} (hn : n ≠ 0) (s : ℂ) :
    DifferentiableAt ℂ (fun w : ℂ => (n : ℂ) ^ w) s :=
  (differentiableAt_id).const_cpow (Or.inl (Nat.cast_ne_zero.mpr hn))

lemma differentiableAt_GammaSeq {n : ℕ} (hn : n ≠ 0) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (fun w => Complex.GammaSeq w n) s := by
  unfold Complex.GammaSeq
  exact ((differentiableAt_cpowN hn s).mul_const _).div (differentiableAt_prod s _)
    (Finset.prod_ne_zero_iff.mpr fun j _ => add_nat_ne_zero hs j)

lemma logDeriv_GammaSeq {n : ℕ} (hn : n ≠ 0) {z : ℂ} (hz : 0 < z.re) :
    logDeriv (fun w => Complex.GammaSeq w n) z
      = (Real.log n : ℂ) - ∑ j ∈ Finset.range (n + 1), (z + (j : ℂ))⁻¹ := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hfac : ((n.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hcp : (n : ℂ) ^ z ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hn0]; exact Complex.exp_ne_zero _
  have hN : (n : ℂ) ^ z * ((n.factorial : ℕ) : ℂ) ≠ 0 := mul_ne_zero hcp hfac
  have hD : ∏ j ∈ Finset.range (n + 1), (z + (j : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => add_nat_ne_zero hz j
  have e : (fun w => Complex.GammaSeq w n)
      = fun w => ((n : ℂ) ^ w * ((n.factorial : ℕ) : ℂ)) / ∏ j ∈ Finset.range (n + 1), (w + (j : ℂ)) := by
    funext w; rfl
  rw [e, logDeriv_div z hN hD ((differentiableAt_cpowN hn z).mul_const _) (differentiableAt_prod z _),
    logDeriv_mul_const z _ hfac]
  have h1 : logDeriv (fun w : ℂ => (n : ℂ) ^ w) z = (Real.log n : ℂ) := by
    have hd : HasDerivAt (fun w : ℂ => (n : ℂ) ^ w) ((n : ℂ) ^ z * Complex.log n * 1) z :=
      (hasDerivAt_id z).const_cpow (Or.inl hn0)
    rw [logDeriv_apply, hd.deriv, Complex.natCast_log]
    field_simp
  have h2 : logDeriv (fun w : ℂ => ∏ j ∈ Finset.range (n + 1), (w + (j : ℂ))) z
      = ∑ j ∈ Finset.range (n + 1), (z + (j : ℂ))⁻¹ := by
    rw [logDeriv_prod (f := fun (j : ℕ) (w : ℂ) => w + (j : ℂ))
      (fun j _ => add_nat_ne_zero hz j) (fun j _ => by fun_prop)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [logDeriv_apply]
    have hd : HasDerivAt (fun w : ℂ => w + (j : ℂ)) 1 z := (hasDerivAt_id z).add_const _
    rw [hd.deriv, one_div]
  rw [h1, h2]

/-! ### The derivative of the sequence converges, by Cauchy's formula -/

lemma tendsto_deriv_GammaSeq {z : ℂ} {R : ℝ} (hR : 0 < R) (hzR : R < z.re) :
    Tendsto (fun n => deriv (fun w => Complex.GammaSeq w n) z) atTop
      (𝓝 (deriv Complex.Gamma z)) := by
  have hre : ∀ w ∈ Metric.closedBall z R, z.re - R ≤ w.re ∧ w.re ≤ z.re + R := by
    intro w hw
    have h1 : ‖w - z‖ ≤ R := by simpa [dist_eq_norm] using hw
    have h2 := Complex.abs_re_le_norm (w - z)
    have h3 := abs_le.mp (h2.trans h1)
    simp only [Complex.sub_re] at h3
    constructor <;> linarith [h3.1, h3.2]
  have hpos : ∀ w ∈ Metric.closedBall z R, 0 < w.re := fun w hw => by
    linarith [(hre w hw).1]
  have hG : DifferentiableOn ℂ Complex.Gamma (Metric.closedBall z R) := fun w hw =>
    (Complex.differentiableAt_Gamma w (fun m hm => by
      have := hpos w hw
      rw [hm] at this
      simp at this
      linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])).differentiableWithinAt
  have hS : ∀ n, n ≠ 0 → DifferentiableOn ℂ (fun w => Complex.GammaSeq w n) (Metric.closedBall z R) :=
    fun n hn w hw => (differentiableAt_GammaSeq hn (hpos w hw)).differentiableWithinAt
  -- a uniform bound for `Real.Gamma` on the real parts
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := z.re - R) (b := z.re + R)).exists_bound_of_continuousOn
    (f := Real.Gamma) (fun x hx => by
      have hx0 : 0 < x := by linarith [hx.1]
      exact (Real.differentiableAt_Gamma (fun m hm => by
        rw [hm] at hx0
        simp at hx0
        linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])).continuousAt.continuousWithinAt)
  have hsph : ∀ θ : ℝ, circleMap z R θ ∈ Metric.closedBall z R := fun θ =>
    Metric.sphere_subset_closedBall (circleMap_mem_sphere z hR.le θ)
  have hne : ∀ θ : ℝ, circleMap z R θ - z ≠ 0 := fun θ =>
    sub_ne_zero.mpr (circleMap_ne_center hR.ne')
  have hcont : ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (Metric.closedBall z R) →
      Continuous fun θ : ℝ => deriv (circleMap z R) θ
        • ((1 / (circleMap z R θ - z) ^ 2) • f (circleMap z R θ)) := by
    intro f hf
    have h1 : Continuous fun θ : ℝ => f (circleMap z R θ) :=
      hf.continuousOn.comp_continuous (continuous_circleMap z R) hsph
    have h2 : Continuous fun θ : ℝ => 1 / (circleMap z R θ - z) ^ 2 :=
      continuous_const.div (((continuous_circleMap z R).sub continuous_const).pow 2)
        (fun θ => pow_ne_zero 2 (hne θ))
    have h3 : Continuous fun θ : ℝ => deriv (circleMap z R) θ := by
      simp only [deriv_circleMap]
      exact (continuous_circleMap 0 R).mul continuous_const
    exact h3.smul (h2.smul h1)
  have hint : Tendsto (fun n => ∮ w in C(z, R), (1 / (w - z) ^ 2) • Complex.GammaSeq w n) atTop
      (𝓝 (∮ w in C(z, R), (1 / (w - z) ^ 2) • Complex.Gamma w)) := by
    unfold circleIntegral
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => R * (1 / R ^ 2) * C) ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [eventually_ne_atTop 0] with n hn
      exact (hcont _ (hS n hn)).aestronglyMeasurable
    · filter_upwards [eventually_ne_atTop 0] with n hn
      refine Eventually.of_forall fun θ _ => ?_
      have hsub : circleMap z R θ - z = circleMap 0 R θ := by
        simp [circleMap]
      have hn1 : ‖circleMap 0 R θ‖ = R := by
        rw [norm_circleMap_zero, abs_of_pos hR]
      have hbound : ‖Complex.GammaSeq (circleMap z R θ) n‖ ≤ C := by
        refine (norm_GammaSeq_le (hpos _ (hsph θ)) hn).trans ?_
        have := hC _ (Set.mem_Icc.mpr (hre _ (hsph θ)))
        exact (le_abs_self _).trans this
      rw [norm_smul, norm_smul, deriv_circleMap, norm_mul, Complex.norm_I, mul_one, hn1, hsub,
        norm_div, norm_one, norm_pow, hn1, mul_assoc]
      gcongr
    · refine Eventually.of_forall fun θ _ => ?_
      exact ((Complex.GammaSeq_tendsto_Gamma _).const_smul _).const_smul _
  have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := Complex.two_pi_I_ne_zero
  have hlim := hint.const_mul (2 * (Real.pi : ℂ) * Complex.I)⁻¹
  have hgam := hG.deriv_eq_smul_circleIntegral hR
  rw [hgam, smul_eq_mul, inv_mul_cancel_left₀ h2pi] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have := (hS n hn).deriv_eq_smul_circleIntegral hR
  rw [this, smul_eq_mul, inv_mul_cancel_left₀ h2pi]

/-- **The series of the digamma function.** -/
theorem tendsto_digamma_series {z : ℂ} (hz : 0 < z.re) :
    Tendsto (fun n : ℕ => (Real.log n : ℂ) - ∑ j ∈ Finset.range (n + 1), (z + (j : ℂ))⁻¹) atTop
      (𝓝 (digammaC z)) := by
  have hd := tendsto_deriv_GammaSeq (z := z) (R := z.re / 2) (by positivity) (by linarith)
  have hF := Complex.GammaSeq_tendsto_Gamma z
  have hne := Complex.Gamma_ne_zero_of_re_pos hz
  refine (hd.div hF hne).congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  simp only [Pi.div_apply]
  rw [← logDeriv_GammaSeq hn hz, logDeriv_apply]

/-! ### On the line `¼ + iy` -/

/-- `u_j = j + ¼`. -/
noncomputable def au (j : ℕ) : ℝ := (j : ℝ) + 1 / 4

lemma au_pos (j : ℕ) : 0 < au j := by
  unfold au; positivity

lemma re_term (j : ℕ) (y : ℝ) :
    ((1 / 4 + Complex.I * (y : ℂ) + (j : ℂ))⁻¹).re = au j / (au j ^ 2 + y ^ 2) := by
  have e : (1 / 4 + Complex.I * (y : ℂ) + (j : ℂ)) = ((au j : ℝ) : ℂ) + Complex.I * (y : ℂ) := by
    unfold au; push_cast; ring
  rw [e, Complex.inv_re, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im]
  ring_nf

lemma tendsto_binetG (y : ℝ) :
    Tendsto (fun n : ℕ => Real.log n - ∑ j ∈ Finset.range (n + 1), au j / (au j ^ 2 + y ^ 2)) atTop
      (𝓝 (binetG y)) := by
  have hz : 0 < (1 / 4 + Complex.I * (y : ℂ)).re := by simp
  have h := (Complex.continuous_re.tendsto _).comp (tendsto_digamma_series hz)
  refine h.congr fun n => ?_
  simp only [Function.comp, Complex.sub_re, Complex.ofReal_re, Complex.re_sum, re_term]

/-! ### The sum against a telescope -/

lemma step_up {a y : ℝ} (ha : 0 ≤ a) (hy : 0 < y) (hC : a ^ 2 + 2 * a * (a + 1) ≤ y ^ 2) :
    2 * a * y / (a ^ 2 + y ^ 2) ^ 2 ≤ y / (a ^ 2 + y ^ 2) - y / ((a + 1) ^ 2 + y ^ 2) := by
  have hA : 0 < a ^ 2 + y ^ 2 := by positivity
  have hB : 0 < (a + 1) ^ 2 + y ^ 2 := by positivity
  have e : y / (a ^ 2 + y ^ 2) - y / ((a + 1) ^ 2 + y ^ 2) - 2 * a * y / (a ^ 2 + y ^ 2) ^ 2
      = y * (y ^ 2 - (a ^ 2 + 2 * a * (a + 1))) / ((a ^ 2 + y ^ 2) ^ 2 * ((a + 1) ^ 2 + y ^ 2)) := by
    field_simp; ring
  have : 0 ≤ y * (y ^ 2 - (a ^ 2 + 2 * a * (a + 1))) / ((a ^ 2 + y ^ 2) ^ 2 * ((a + 1) ^ 2 + y ^ 2)) :=
    div_nonneg (mul_nonneg hy.le (by linarith)) (by positivity)
  linarith

lemma step_down {a y : ℝ} (ha : 0 ≤ a) (hy : 0 < y) (hD : y ^ 2 ≤ 2 * a * (a + 1) + (a + 1) ^ 2) :
    2 * (a + 1) * y / ((a + 1) ^ 2 + y ^ 2) ^ 2 ≤ y / (a ^ 2 + y ^ 2) - y / ((a + 1) ^ 2 + y ^ 2) := by
  have hA : 0 < a ^ 2 + y ^ 2 := by positivity
  have hB : 0 < (a + 1) ^ 2 + y ^ 2 := by positivity
  have e : y / (a ^ 2 + y ^ 2) - y / ((a + 1) ^ 2 + y ^ 2) - 2 * (a + 1) * y / ((a + 1) ^ 2 + y ^ 2) ^ 2
      = y * (2 * a * (a + 1) + (a + 1) ^ 2 - y ^ 2) / ((a ^ 2 + y ^ 2) * ((a + 1) ^ 2 + y ^ 2) ^ 2) := by
    field_simp; ring
  have : 0 ≤ y * (2 * a * (a + 1) + (a + 1) ^ 2 - y ^ 2) / ((a ^ 2 + y ^ 2) * ((a + 1) ^ 2 + y ^ 2) ^ 2) :=
    div_nonneg (mul_nonneg hy.le (by linarith)) (by positivity)
  linarith

lemma peak_le {a y : ℝ} (ha : 0 ≤ a) (hy : 0 < y) :
    2 * a * y / (a ^ 2 + y ^ 2) ^ 2 ≤ 3 * Real.sqrt 3 / 8 / y ^ 2 := by
  set s := Real.sqrt 3 with hsdef
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hs2 : s * s = 3 := Real.mul_self_sqrt (by norm_num)
  have hA : 0 < a ^ 2 + y ^ 2 := by positivity
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hv0 : 0 ≤ s * a := mul_nonneg hs0.le ha
  have hfac : 0 ≤ (s * a) ^ 2 + 2 * (s * a) * y + 9 * y ^ 2 := by positivity
  have h1 := mul_nonneg (sq_nonneg (s * a - y)) hfac
  have h2 : (s * a - y) ^ 2 * ((s * a) ^ 2 + 2 * (s * a) * y + 9 * y ^ 2)
      = ((s * a) ^ 2 + 3 * y ^ 2) ^ 2 - 16 * (s * a) * y ^ 3 := by ring
  have h3 : (s * a) ^ 2 = 3 * a ^ 2 := by
    calc (s * a) ^ 2 = (s * s) * a ^ 2 := by ring
      _ = 3 * a ^ 2 := by rw [hs2]
  rw [h2, h3] at h1
  have h4 := mul_nonneg hs0.le h1
  have h5 : s * ((3 * a ^ 2 + 3 * y ^ 2) ^ 2 - 16 * (s * a) * y ^ 3)
      = 9 * s * (a ^ 2 + y ^ 2) ^ 2 - 16 * (s * s) * a * y ^ 3 := by ring
  rw [h5, hs2] at h4
  nlinarith

/-- `Σ 2u_j y/(u_j² + y²)² ≤ 1/y + (3√3/8)/y²`. -/
theorem sum_bound {y : ℝ} (hy : 0 < y) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), 2 * au j * y / (au j ^ 2 + y ^ 2) ^ 2
      ≤ 1 / y + 3 * Real.sqrt 3 / 8 / y ^ 2 := by
  set M := 3 * Real.sqrt 3 / 8 / y ^ 2 with hM
  have hsucc : ∀ j, au (j + 1) = au j + 1 := fun j => by unfold au; push_cast; ring
  have hinv : ∀ n : ℕ,
      (∑ j ∈ Finset.range (n + 1), 2 * au j * y / (au j ^ 2 + y ^ 2) ^ 2
        ≤ 1 / y - y / (au n ^ 2 + y ^ 2) + 2 * au n * y / (au n ^ 2 + y ^ 2) ^ 2) ∨
      (∑ j ∈ Finset.range (n + 1), 2 * au j * y / (au j ^ 2 + y ^ 2) ^ 2
        ≤ 1 / y - y / (au n ^ 2 + y ^ 2) + M ∧
        y ^ 2 ≤ 2 * au n * (au n + 1) + (au n + 1) ^ 2) := by
    intro n
    induction n with
    | zero =>
      left
      rw [Finset.sum_range_one]
      have : y / (au 0 ^ 2 + y ^ 2) ≤ 1 / y := by
        rw [div_le_div_iff₀ (by have := au_pos 0; positivity) hy]
        nlinarith [sq_nonneg (au 0)]
      linarith
    | succ n ih =>
      have ha := (au_pos n).le
      rw [Finset.sum_range_succ, hsucc n]
      have hmono : y ^ 2 ≤ 2 * au n * (au n + 1) + (au n + 1) ^ 2 →
          y ^ 2 ≤ 2 * (au n + 1) * (au n + 1 + 1) + (au n + 1 + 1) ^ 2 := fun h => by nlinarith
      rcases ih with ih | ⟨ih, hD⟩
      · by_cases hC : au n ^ 2 + 2 * au n * (au n + 1) ≤ y ^ 2
        · left
          have := step_up ha hy hC
          linarith
        · right
          have hD : y ^ 2 ≤ 2 * au n * (au n + 1) + (au n + 1) ^ 2 := by nlinarith
          have h1 := step_down ha hy hD
          have h2 := peak_le ha hy
          exact ⟨by linarith, hmono hD⟩
      · right
        have h1 := step_down ha hy hD
        exact ⟨by linarith, hmono hD⟩
  have hpos : 0 ≤ y / (au n ^ 2 + y ^ 2) := by have := au_pos n; positivity
  rcases hinv n with h | ⟨h, _⟩
  · have := peak_le (au_pos n).le hy
    linarith
  · linarith

lemma hasDerivAt_term (u y : ℝ) (hu : 0 < u) :
    HasDerivAt (fun y : ℝ => -(u / (u ^ 2 + y ^ 2))) (2 * u * y / (u ^ 2 + y ^ 2) ^ 2) y := by
  have hne : u ^ 2 + y ^ 2 ≠ 0 := by positivity
  have d : HasDerivAt (fun y : ℝ => u ^ 2 + y ^ 2) (2 * y) y := by
    have := (hasDerivAt_pow 2 y).const_add (u ^ 2)
    simpa using this
  have h := ((hasDerivAt_const y u).fun_div d hne).fun_neg
  exact h.congr_deriv (by ring)

/-- **The slope of `Re ψ` on the line `¼ + iy`.** -/
theorem digamma_slope {y₁ y₂ : ℝ} (h0 : 0 < y₁) (h12 : y₁ ≤ y₂) :
    0 ≤ binetG y₂ - binetG y₁ ∧
      binetG y₂ - binetG y₁ ≤ (y₂ - y₁) * (1 / y₁ + 3 * Real.sqrt 3 / 8 / y₁ ^ 2) := by
  have hlim := ((tendsto_binetG y₂).sub (tendsto_binetG y₁)).congr (fun n => by
    show _ = ∑ j ∈ Finset.range (n + 1), (au j / (au j ^ 2 + y₁ ^ 2) - au j / (au j ^ 2 + y₂ ^ 2))
    rw [Finset.sum_sub_distrib]; ring)
  constructor
  · refine ge_of_tendsto' hlim fun n => Finset.sum_nonneg fun j _ => ?_
    have hu := au_pos j
    have : au j / (au j ^ 2 + y₂ ^ 2) ≤ au j / (au j ^ 2 + y₁ ^ 2) := by
      apply div_le_div_of_nonneg_left hu.le (by positivity)
      nlinarith
    linarith
  · refine le_of_tendsto' hlim fun n => ?_
    rcases h12.eq_or_lt with rfl | hlt
    · simp
    · have hder : ∀ y : ℝ, HasDerivAt
          (fun y : ℝ => ∑ j ∈ Finset.range (n + 1), -(au j / (au j ^ 2 + y ^ 2)))
          (∑ j ∈ Finset.range (n + 1), 2 * au j * y / (au j ^ 2 + y ^ 2) ^ 2) y := fun y =>
        HasDerivAt.fun_sum fun j _ => hasDerivAt_term (au j) y (au_pos j)
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope _ _ hlt
        (fun y _ => (hder y).continuousAt.continuousWithinAt) (fun y _ => hder y)
      have hc0 : 0 < c := h0.trans hc.1
      have hgap : 0 < y₂ - y₁ := sub_pos.mpr hlt
      have hsb := sum_bound hc0 n
      have hB : 1 / c + 3 * Real.sqrt 3 / 8 / c ^ 2 ≤ 1 / y₁ + 3 * Real.sqrt 3 / 8 / y₁ ^ 2 := by
        have h1 : 1 / c ≤ 1 / y₁ := one_div_le_one_div_of_le h0 hc.1.le
        have h2 : 3 * Real.sqrt 3 / 8 / c ^ 2 ≤ 3 * Real.sqrt 3 / 8 / y₁ ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (pow_le_pow_left₀ h0.le hc.1.le 2)
        linarith
      rw [eq_div_iff hgap.ne'] at hslope
      have hsum : (∑ j ∈ Finset.range (n + 1), (au j / (au j ^ 2 + y₁ ^ 2) - au j / (au j ^ 2 + y₂ ^ 2)))
          = (∑ j ∈ Finset.range (n + 1), -(au j / (au j ^ 2 + y₂ ^ 2)))
            - ∑ j ∈ Finset.range (n + 1), -(au j / (au j ^ 2 + y₁ ^ 2)) := by
        rw [Finset.sum_neg_distrib, Finset.sum_neg_distrib, Finset.sum_sub_distrib]; ring
      rw [hsum, ← hslope, mul_comm]
      exact mul_le_mul_of_nonneg_left (hsb.trans hB) hgap.le

/-! ### Binet's bound, proved from the series -/

lemma g_le_of_up {a x y : ℝ} (_ha : 0 ≤ a) (hax : a ≤ x) (hxy : a * x ≤ y ^ 2) (hy : 0 < y) :
    a / (a ^ 2 + y ^ 2) ≤ x / (x ^ 2 + y ^ 2) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hax) (sub_nonneg.mpr hxy)]

lemma g_le_of_down {x b y : ℝ} (hxb : x ≤ b) (hxy : y ^ 2 ≤ x * b) (hy : 0 < y) :
    b / (b ^ 2 + y ^ 2) ≤ x / (x ^ 2 + y ^ 2) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hxb) (sub_nonneg.mpr hxy)]

lemma g_le_peak (u : ℝ) {y : ℝ} (hy : 0 < y) : u / (u ^ 2 + y ^ 2) ≤ 1 / (2 * y) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (u - y)]

/-- The mean value step for `H(u) = ½ log(u² + y²)`. -/
lemma exists_step (a : ℝ) {y : ℝ} (hy : 0 < y) :
    ∃ ξ, a < ξ ∧ ξ < a + 1 ∧ ξ / (ξ ^ 2 + y ^ 2)
      = Real.log ((a + 1) ^ 2 + y ^ 2) / 2 - Real.log (a ^ 2 + y ^ 2) / 2 := by
  have hder : ∀ u : ℝ, HasDerivAt (fun u : ℝ => Real.log (u ^ 2 + y ^ 2) / 2) (u / (u ^ 2 + y ^ 2)) u := by
    intro u
    have hne : u ^ 2 + y ^ 2 ≠ 0 := by positivity
    have d : HasDerivAt (fun u : ℝ => u ^ 2 + y ^ 2) (2 * u) u := by
      have := (hasDerivAt_pow 2 u).add_const (y ^ 2)
      simpa using this
    have h := (d.log hne).div_const 2
    exact h.congr_deriv (by field_simp)
  obtain ⟨ξ, hξ, h⟩ := exists_hasDerivAt_eq_slope _ _ (show a < a + 1 by linarith)
    (fun u _ => (hder u).continuousAt.continuousWithinAt) (fun u _ => hder u)
  refine ⟨ξ, hξ.1, hξ.2, ?_⟩
  rw [h]
  simp

lemma au_succ (j : ℕ) : au (j + 1) = au j + 1 := by unfold au; push_cast; ring

/-- The sum lies under the telescope, up to the peak. -/
lemma sum_le_telescope {y : ℝ} (hy : 0 < y) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), au j / (au j ^ 2 + y ^ 2)
      ≤ Real.log (au n ^ 2 + y ^ 2) / 2 - Real.log y + 1 / (2 * y) := by
  have hinv : ∀ n : ℕ,
      (∑ j ∈ Finset.range (n + 1), au j / (au j ^ 2 + y ^ 2)
        ≤ Real.log (au n ^ 2 + y ^ 2) / 2 - Real.log y + au n / (au n ^ 2 + y ^ 2)) ∨
      (∑ j ∈ Finset.range (n + 1), au j / (au j ^ 2 + y ^ 2)
        ≤ Real.log (au n ^ 2 + y ^ 2) / 2 - Real.log y + 1 / (2 * y) ∧ y ≤ au n) := by
    intro n
    induction n with
    | zero =>
      left
      rw [Finset.sum_range_one]
      have h : Real.log y ≤ Real.log (au 0 ^ 2 + y ^ 2) / 2 := by
        have h1 : Real.log (y ^ 2) ≤ Real.log (au 0 ^ 2 + y ^ 2) :=
          Real.log_le_log (by positivity) (by nlinarith [sq_nonneg (au 0)])
        rw [Real.log_pow] at h1
        push_cast at h1
        linarith
      linarith
    | succ n ih =>
      have ha := (au_pos n).le
      obtain ⟨ξ, h1, h2, hξ⟩ := exists_step (au n) hy
      have hξ0 : 0 ≤ ξ := by linarith
      rw [Finset.sum_range_succ, au_succ n]
      rcases ih with ih | ⟨ih, hyn⟩
      · by_cases hc : ξ ≤ y
        · left
          have := g_le_of_up ha h1.le (by nlinarith) hy
          linarith
        · right
          push Not at hc
          have := g_le_of_down h2.le (by nlinarith) hy
          have hp := g_le_peak (au n) hy
          exact ⟨by linarith, by linarith⟩
      · right
        have := g_le_of_down h2.le (by nlinarith) hy
        exact ⟨by linarith, by linarith⟩
  rcases hinv n with h | ⟨h, _⟩
  · have := g_le_peak (au n) hy
    linarith
  · exact h

/-- The sum lies over the telescope, up to the peak (`y ≥ ¼`). -/
lemma telescope_le_sum {y : ℝ} (hy : 1 / 4 ≤ y) (n : ℕ) :
    Real.log (au n ^ 2 + y ^ 2) / 2 - Real.log (au 0 ^ 2 + y ^ 2) / 2 - 1 / (2 * y)
      ≤ ∑ j ∈ Finset.range (n + 1), au j / (au j ^ 2 + y ^ 2) := by
  have hy0 : 0 < y := by linarith
  have hinv : ∀ n : ℕ,
      (Real.log (au n ^ 2 + y ^ 2) / 2 - Real.log (au 0 ^ 2 + y ^ 2) / 2
          ≤ ∑ j ∈ Finset.range (n + 1), au j / (au j ^ 2 + y ^ 2) ∧ au n ≤ y) ∨
      (Real.log (au n ^ 2 + y ^ 2) / 2 - Real.log (au 0 ^ 2 + y ^ 2) / 2 - 1 / (2 * y)
          ≤ ∑ j ∈ Finset.range n, au j / (au j ^ 2 + y ^ 2) ∧ y ≤ au n) := by
    intro n
    induction n with
    | zero =>
      left
      rw [Finset.sum_range_one]
      have := au_pos 0
      refine ⟨?_, ?_⟩
      · have : 0 ≤ au 0 / (au 0 ^ 2 + y ^ 2) := by positivity
        linarith
      · simpa [au] using hy
    | succ n ih =>
      have ha := (au_pos n).le
      obtain ⟨ξ, h1, h2, hξ⟩ := exists_step (au n) hy0
      have hξ0 : 0 ≤ ξ := by linarith
      rcases ih with ⟨ih, hny⟩ | ⟨ih, hyn⟩
      · by_cases hc : au n + 1 ≤ y
        · left
          rw [Finset.sum_range_succ, au_succ n]
          have := g_le_of_up hξ0 h2.le (by nlinarith) hy0
          exact ⟨by linarith, hc⟩
        · right
          push Not at hc
          rw [au_succ n]
          have hp := g_le_peak ξ hy0
          exact ⟨by linarith, hc.le⟩
      · right
        rw [Finset.sum_range_succ, au_succ n]
        have := g_le_of_down h1.le (by nlinarith) hy0
        exact ⟨by linarith, by linarith⟩
  have hp : 0 ≤ 1 / (2 * y) := by positivity
  rcases hinv n with ⟨h, _⟩ | ⟨h, _⟩
  · linarith
  · rw [Finset.sum_range_succ]
    have : 0 ≤ au n / (au n ^ 2 + y ^ 2) := by have := au_pos n; positivity
    linarith

lemma tendsto_log_sub_telescope (y : ℝ) :
    Tendsto (fun n : ℕ => Real.log n - Real.log (au n ^ 2 + y ^ 2) / 2) atTop (𝓝 0) := by
  have hx : Tendsto (fun n : ℕ => ((n : ℝ))⁻¹) atTop (𝓝 0) := by
    simpa [one_div] using tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hin : Tendsto (fun n : ℕ => (1 + 1 / 4 * ((n : ℝ))⁻¹) ^ 2 + y ^ 2 * ((n : ℝ))⁻¹ ^ 2) atTop (𝓝 1) := by
    have h := (((tendsto_const_nhds (x := (1 : ℝ))).add (hx.const_mul (1 / 4))).pow 2).add
      ((hx.pow 2).const_mul (y ^ 2))
    simpa using h
  have hlog := (Real.continuousAt_log (one_ne_zero)).tendsto.comp hin
  rw [Real.log_one] at hlog
  have h := hlog.const_mul (-(1 / 2 : ℝ))
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have e : (1 + 1 / 4 * ((n : ℝ))⁻¹) ^ 2 + y ^ 2 * ((n : ℝ))⁻¹ ^ 2 = (au n ^ 2 + y ^ 2) / (n : ℝ) ^ 2 := by
    unfold au; field_simp
  simp only [Function.comp]
  have hA : 0 < au n ^ 2 + y ^ 2 := by have := au_pos n; positivity
  rw [e, Real.log_div hA.ne' (pow_ne_zero 2 hn0), Real.log_pow]
  push_cast
  ring

/-- `log y − 1/(2y) ≤ Re ψ(¼ + iy)` for every `y > 0`. -/
theorem binetG_lower {y : ℝ} (hy : 0 < y) : Real.log y - 1 / (2 * y) ≤ binetG y := by
  have hl := (tendsto_log_sub_telescope y).add_const (Real.log y - 1 / (2 * y))
  rw [zero_add] at hl
  refine le_of_tendsto_of_tendsto' hl (tendsto_binetG y) fun n => ?_
  have := sum_le_telescope hy n
  linarith

/-- `Re ψ(¼ + iy) ≤ ½ log(1/16 + y²) + 1/(2y)` for `y ≥ ¼`. -/
theorem binetG_upper {y : ℝ} (hy : 1 / 4 ≤ y) :
    binetG y ≤ Real.log (au 0 ^ 2 + y ^ 2) / 2 + 1 / (2 * y) := by
  have hl := (tendsto_log_sub_telescope y).add_const (Real.log (au 0 ^ 2 + y ^ 2) / 2 + 1 / (2 * y))
  rw [zero_add] at hl
  refine le_of_tendsto_of_tendsto' (tendsto_binetG y) hl fun n => ?_
  have := telescope_le_sum hy n
  linarith

/-- **Binet's bound holds.** The named hypothesis of `T01_01_Foundation` is a theorem. -/
theorem binetBound : BinetBound where
  lower := fun y hy => binetG_lower (by linarith : 0 < y)
  upper := fun y hy => by
    have hy0 : 0 < y := by linarith
    have h := binetG_upper (by linarith : 1 / 4 ≤ y)
    have h1 : Real.log (au 0 ^ 2 + y ^ 2) ≤ Real.log ((1 + y) ^ 2) :=
      Real.log_le_log (by have := au_pos 0; positivity) (by
        have : au 0 = 1 / 4 := by simp [au]
        rw [this]; nlinarith)
    rw [Real.log_pow] at h1
    push_cast at h1
    have h2 : 1 / (2 * y) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    show binetG y ≤ _
    linarith

/-! ## Clause (c): the archimedean variation -/

/-- `V(S, t, c, κ)` of clause (c). -/
noncomputable def V (a e S t c κ : ℝ) : ℝ :=
  2 * t / (c - t - κ * S) * (1 + 3 * Real.sqrt 3 / (4 * (c - t - κ * S)))
    + 2 * e * (a + 1 + Real.log (1 + (c + t) / 2))
    + 2 * S * Real.exp (-κ ^ 2) / (Real.sqrt Real.pi * (2 + c + t))

lemma abs_binetG_le (y : ℝ) :
    |binetG y| ≤ aPsi + 1 + Real.log (1 + |y|) := by
  have hB := binetBound
  have ha := binet_aPsi_nonneg
  have hlog : 0 ≤ Real.log (1 + |y|) := Real.log_nonneg (by linarith [abs_nonneg y])
  rw [abs_le]
  constructor
  · linarith [binetG_ge hB y]
  · rcases le_total |y| 1 with h | h
    · have := (abs_le.mp (binet_aPsi_le h)).2
      unfold binetG; linarith
    · rw [← binetG_abs]
      have hu := hB.upper |y| h
      unfold binetG; linarith

/-- The Gaussian weight at distance `v`. -/
noncomputable def ew (S v : ℝ) : ℝ := Real.exp (-(v / S) ^ 2)

lemma ew_pos (S v : ℝ) : 0 < ew S v := Real.exp_pos _

lemma ew_eq (S v : ℝ) : ew S v = Real.exp (-(S ^ 2)⁻¹ * v ^ 2) := by
  unfold ew; rw [div_pow]; ring_nf

lemma integrable_ew {S : ℝ} (hS : 0 < S) : Integrable (ew S) := by
  have hb : 0 < (S ^ 2)⁻¹ := by positivity
  simp_rw [funext (ew_eq S)]
  exact integrable_exp_neg_mul_sq hb

lemma integrable_mom {S : ℝ} (hS : 0 < S) : Integrable (fun v => |v| * ew S v) := by
  have hb : 0 < (S ^ 2)⁻¹ := by positivity
  have := (integrable_mul_exp_neg_mul_sq hb).norm
  refine this.congr (Eventually.of_forall fun v => ?_)
  simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), ew_eq]

lemma integral_ew {S : ℝ} (hS : 0 < S) : ∫ v, ew S v = S * Real.sqrt Real.pi := by
  have := binet_int_h hS 0
  simpa [ew] using this

lemma integral_tail {S κ : ℝ} (hS : 0 < S) (hκ : 0 < κ) :
    ∫ v, Set.indicator {v : ℝ | κ * S ≤ |v|} (ew S) v = S * Real.sqrt Real.pi * erfcR κ := by
  have := binet_int_tail hS hκ 0
  simpa [ew, Fine.erfcB_eq_erfcR] using this

/-- The first moment beyond the window. -/
lemma integral_tail_mom {S κ : ℝ} (hS : 0 < S) (hκ : 0 < κ) :
    ∫ v, Set.indicator {v : ℝ | κ * S ≤ |v|} (fun v => |v| * ew S v) v
      = S ^ 2 * Real.exp (-κ ^ 2) := by
  set G : ℝ → ℝ := fun x => Set.indicator (Set.Ici κ) (fun u => u * Real.exp (-u ^ 2)) x with hG
  have e1 : ∀ v : ℝ, Set.indicator {v : ℝ | κ * S ≤ |v|} (fun v => |v| * ew S v) v
      = S * G |v / S| := by
    intro v
    have hiff : (κ * S ≤ |v|) ↔ κ ≤ |v / S| := by
      rw [abs_div, abs_of_pos hS, le_div_iff₀ hS]
    simp only [hG, Set.indicator_apply, Set.mem_setOf_eq, Set.mem_Ici, hiff, ew, sq_abs]
    split_ifs
    · rw [abs_div, abs_of_pos hS]; field_simp
    · simp
  simp_rw [e1]
  rw [integral_const_mul, Measure.integral_comp_div (fun x => G |x|) S, abs_of_pos hS, smul_eq_mul,
    integral_comp_abs (f := G), hG, setIntegral_indicator measurableSet_Ici]
  have e5 : Set.Ioi (0 : ℝ) ∩ Set.Ici κ = Set.Ici κ := by
    ext u; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ici]
    exact ⟨fun h => h.2, fun h => ⟨by linarith, h⟩⟩
  rw [e5, integral_Ici_eq_integral_Ioi, integral_Ioi_mul_exp_neg_sq]
  ring

lemma continuous_gr : Continuous fun r : ℝ => binetG (r / 2) := by
  unfold binetG
  exact binet_cont.comp (continuous_id.div_const 2)

/-- `e · g(· + b)` is integrable. -/
lemma integrable_ew_shift {S : ℝ} (hS : 0 < S) (b : ℝ) :
    Integrable (fun v => ew S v * binetG ((v + b) / 2)) := by
  refine Integrable.mono'
    (((integrable_ew hS).const_mul (aPsi + 1 + |b| / 2)).add ((integrable_mom hS).const_mul (1 / 2)))
    (Continuous.aestronglyMeasurable (by
      have h1 : Continuous (ew S) := by unfold ew; fun_prop
      have h2 : Continuous fun v : ℝ => binetG ((v + b) / 2) :=
        continuous_gr.comp (continuous_id.add continuous_const)
      exact h1.mul h2)) (Eventually.of_forall fun v => ?_)
  have hB := binetBound
  have hp := ew_pos S v
  have hg : |binetG ((v + b) / 2)| ≤ aPsi + 1 + |b| / 2 + |v| / 2 := by
    have h1 := binetG_ge hB ((v + b) / 2)
    have h2 := binetG_le hB ((v + b) / 2)
    have h3 : |(v + b) / 2| ≤ |b| / 2 + |v| / 2 := by
      rw [abs_div, abs_two]
      have := abs_add_le v b
      linarith
    have ha := binet_aPsi_nonneg
    rw [abs_le]; constructor <;> linarith [abs_nonneg b, abs_nonneg v, abs_nonneg ((v + b) / 2)]
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hp]
  simp only [Pi.add_apply]
  nlinarith [mul_le_mul_of_nonneg_left hg hp.le]

/-- `archTerm` written around its centre. -/
lemma archTerm_shift (S c : ℝ) :
    archTerm S c = 1 / (2 * Real.pi) * ∫ v, ew S v * binetG ((v + c) / 2) := by
  unfold archTerm
  simp_rw [binet_integrand]
  congr 1
  have := integral_add_right_eq_self (μ := volume)
    (fun r : ℝ => Real.exp (-((r - c) / S) ^ 2) * binetG (r / 2)) c
  rw [← this]
  simp [ew]

/-- The pointwise bound on the difference, inside and outside the window. -/
lemma pointwise_variation {S t c κ : ℝ}
    (hS : 0 < S) (ht : 0 < t) (hκ : 0 < κ) (hx : 0 < c - t - κ * S) (v : ℝ) :
    |binetG ((v + (c + t)) / 2) - binetG ((v + (c - t)) / 2)|
      ≤ 2 * t / (c - t - κ * S) * (1 + 3 * Real.sqrt 3 / (4 * (c - t - κ * S)))
        + Set.indicator {v : ℝ | κ * S ≤ |v|}
            (fun _ => 2 * (aPsi + 1 + Real.log (1 + (c + t) / 2))) v
        + Set.indicator {v : ℝ | κ * S ≤ |v|} (fun v => 2 / (2 + c + t) * |v|) v := by
  set x := c - t - κ * S with hxdef
  have hκS : 0 < κ * S := by positivity
  have hct : 0 < c - t := by linarith
  have hc : 0 < c + t := by linarith
  have hsq : 0 ≤ 3 * Real.sqrt 3 := by positivity
  have hW : 0 ≤ 2 * t / x * (1 + 3 * Real.sqrt 3 / (4 * x)) := by positivity
  by_cases hv : κ * S ≤ |v|
  · rw [Set.indicator_of_mem (show v ∈ {v : ℝ | κ * S ≤ |v|} from hv),
      Set.indicator_of_mem (show v ∈ {v : ℝ | κ * S ≤ |v|} from hv)]
    have hlogb : ∀ b : ℝ, |b| ≤ c + t →
        |binetG ((v + b) / 2)| ≤ aPsi + 1 + Real.log (1 + (c + t) / 2) + 1 / (2 + c + t) * |v| := by
      intro b hb
      refine (abs_binetG_le _).trans ?_
      have hy : |(v + b) / 2| ≤ (|v| + (c + t)) / 2 := by
        rw [abs_div, abs_two]
        have := abs_add_le v b
        linarith
      have hA : 0 < 2 + c + t := by linarith
      have h1 : Real.log (1 + |(v + b) / 2|) ≤ Real.log (1 + (|v| + (c + t)) / 2) :=
        Real.log_le_log (by positivity) (by linarith)
      have h2 : 1 + (|v| + (c + t)) / 2 = (1 + (c + t) / 2) * (1 + |v| / (2 + c + t)) := by
        field_simp; ring
      have h3 : Real.log (1 + |v| / (2 + c + t)) ≤ |v| / (2 + c + t) := by
        have := Real.log_le_sub_one_of_pos (show 0 < 1 + |v| / (2 + c + t) by positivity)
        linarith
      rw [h2, Real.log_mul (by positivity) (by positivity)] at h1
      have h4 : |v| / (2 + c + t) = 1 / (2 + c + t) * |v| := by ring
      linarith
    have h1 := hlogb (c + t) (by rw [abs_of_pos hc])
    have h2 := hlogb (c - t) (by rw [abs_of_pos hct]; linarith)
    have h3 := abs_sub (binetG ((v + (c + t)) / 2)) (binetG ((v + (c - t)) / 2))
    have h4 : 2 / (2 + c + t) * |v| = 2 * (1 / (2 + c + t) * |v|) := by ring
    linarith
  · rw [Set.indicator_of_notMem (show v ∉ {v : ℝ | κ * S ≤ |v|} from hv),
      Set.indicator_of_notMem (show v ∉ {v : ℝ | κ * S ≤ |v|} from hv), add_zero, add_zero]
    push Not at hv
    have hlow : x ≤ v + (c - t) := by
      have := neg_abs_le v
      linarith
    have hy1 : x / 2 ≤ (v + (c - t)) / 2 := by linarith
    have hx2 : 0 < x / 2 := by positivity
    have hy0 : 0 < (v + (c - t)) / 2 := by linarith
    obtain ⟨hd0, hd1⟩ := digamma_slope (y₁ := (v + (c - t)) / 2) (y₂ := (v + (c + t)) / 2) hy0 (by linarith)
    rw [abs_of_nonneg hd0]
    refine hd1.trans ?_
    have hgap : (v + (c + t)) / 2 - (v + (c - t)) / 2 = t := by ring
    rw [hgap]
    have hsq0 : 0 ≤ 3 * Real.sqrt 3 / 8 := by positivity
    have hi1 : 1 / ((v + (c - t)) / 2) ≤ 1 / (x / 2) := one_div_le_one_div_of_le hx2 hy1
    have hi2 : 3 * Real.sqrt 3 / 8 / ((v + (c - t)) / 2) ^ 2 ≤ 3 * Real.sqrt 3 / 8 / (x / 2) ^ 2 := by
      apply div_le_div_of_nonneg_left hsq0 (by positivity)
      exact pow_le_pow_left₀ hx2.le hy1 2
    have e : 2 * t / x * (1 + 3 * Real.sqrt 3 / (4 * x))
        = t * (1 / (x / 2) + 3 * Real.sqrt 3 / 8 / (x / 2) ^ 2) := by
      field_simp; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (by linarith) ht.le

/-- **The archimedean variation.** -/
theorem arch_variation {S t c κ : ℝ}
    (hS : 0 < S) (ht : 0 < t) (hκ : 0 < κ) (hx : 0 < c - t - κ * S) :
    |archTerm S (c + t) - archTerm S (c - t)|
      ≤ S / (2 * Real.sqrt Real.pi) * V aPsi (erfcR κ) S t c κ := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr hpi
  have hκS : 0 < κ * S := by positivity
  have hct : 0 < c - t := by linarith
  have hmeas : MeasurableSet {v : ℝ | κ * S ≤ |v|} :=
    measurableSet_le measurable_const (by fun_prop)
  have iE := integrable_ew hS
  have iM := integrable_mom hS
  have i1 := integrable_ew_shift hS (c + t)
  have i2 := integrable_ew_shift hS (c - t)
  rw [archTerm_shift, archTerm_shift, ← mul_sub, ← integral_sub i1 i2, abs_mul,
    abs_of_pos (show 0 < 1 / (2 * Real.pi) by positivity)]
  set W := 2 * t / (c - t - κ * S) * (1 + 3 * Real.sqrt 3 / (4 * (c - t - κ * S))) with hW
  set Lg := aPsi + 1 + Real.log (1 + (c + t) / 2) with hLg
  have hA : 0 < 2 + c + t := by linarith
  have iRHS : Integrable (fun v => W * ew S v
      + 2 * Lg * Set.indicator {v : ℝ | κ * S ≤ |v|} (ew S) v
      + 2 / (2 + c + t) * Set.indicator {v : ℝ | κ * S ≤ |v|} (fun v => |v| * ew S v) v) :=
    ((iE.const_mul W).add ((iE.indicator hmeas).const_mul _)).add ((iM.indicator hmeas).const_mul _)
  have hpt : ∀ v, |ew S v * binetG ((v + (c + t)) / 2) - ew S v * binetG ((v + (c - t)) / 2)|
      ≤ W * ew S v + 2 * Lg * Set.indicator {v : ℝ | κ * S ≤ |v|} (ew S) v
        + 2 / (2 + c + t) * Set.indicator {v : ℝ | κ * S ≤ |v|} (fun v => |v| * ew S v) v := by
    intro v
    have h := pointwise_variation hS ht hκ hx v
    have hp := ew_pos S v
    rw [← mul_sub, abs_mul, abs_of_pos hp]
    have := mul_le_mul_of_nonneg_left h hp.le
    refine this.trans (le_of_eq ?_)
    by_cases hv : κ * S ≤ |v|
    · simp only [Set.indicator_of_mem (show v ∈ {v : ℝ | κ * S ≤ |v|} from hv)]
      ring
    · simp only [Set.indicator_of_notMem (show v ∉ {v : ℝ | κ * S ≤ |v|} from hv)]
      ring
  have hint : |∫ v, (ew S v * binetG ((v + (c + t)) / 2) - ew S v * binetG ((v + (c - t)) / 2))|
      ≤ ∫ v, (W * ew S v + 2 * Lg * Set.indicator {v : ℝ | κ * S ≤ |v|} (ew S) v
        + 2 / (2 + c + t) * Set.indicator {v : ℝ | κ * S ≤ |v|} (fun v => |v| * ew S v) v) :=
    (abs_integral_le_integral_abs).trans (integral_mono (i1.sub i2).abs iRHS hpt)
  have a1 : Integrable (fun v => W * ew S v) := iE.const_mul W
  have a2 : Integrable (fun v => 2 * Lg * Set.indicator {v : ℝ | κ * S ≤ |v|} (ew S) v) :=
    (iE.indicator hmeas).const_mul _
  have a3 : Integrable (fun v => 2 / (2 + c + t)
      * Set.indicator {v : ℝ | κ * S ≤ |v|} (fun v => |v| * ew S v) v) :=
    (iM.indicator hmeas).const_mul _
  have a12 : Integrable (fun v => W * ew S v
      + 2 * Lg * Set.indicator {v : ℝ | κ * S ≤ |v|} (ew S) v) := a1.add a2
  rw [integral_add a12 a3, integral_add a1 a2,
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_ew hS, integral_tail hS hκ, integral_tail_mom hS hκ] at hint
  have hfin := mul_le_mul_of_nonneg_left hint (show 0 ≤ 1 / (2 * Real.pi) by positivity)
  refine hfin.trans (le_of_eq ?_)
  unfold V
  rw [← hW, ← hLg]
  have hpi2 : Real.pi = Real.sqrt Real.pi ^ 2 := (Real.sq_sqrt hpi.le).symm
  rw [show (2 * Real.pi) = 2 * Real.sqrt Real.pi ^ 2 by rw [← hpi2]]
  field_simp

/-- **Clause (c) of the Hand**, for every centre with `c − t − κS > 0`, under the explicit formula. -/
theorem clause_c {ι : Type*} (Z : Spectrum ι) (hEF : ExplicitFormula Z)
    {S t c κ : ℝ} (hS : 0 < S) (ht : 0 < t) (hκ : 1 ≤ κ)
    (hx : 0 < c - t - κ * S) :
    |k Z.γ S (c + t) - k Z.γ S (c - t)|
      ≤ 2 * S / Real.sqrt Real.pi * ∑' n : ℕ, primeTerm S 0 n * |Real.sin (t * Real.log n)|
        + S / (2 * Real.sqrt Real.pi) * V aPsi (erfcR κ) S t c κ
        + 4 * Real.exp ((1 / 4 - (c - t) ^ 2) / S ^ 2) := by
  have hκ0 : 0 < κ := by linarith
  have hκS : 0 < κ * S := by positivity
  have h1 := clause_c_reduced Z hEF hS c t
  have h2 := arch_variation hS ht hκ0 hx
  have h3 := pole_variation S ht (by linarith : t < c)
  linarith

/-! ## The rate at fixed `S` -/

/-- `O(1/(log T)²)`: the rate the paper states, with the bracket of the density theorem. -/
theorem bad_centres_rate {ι : Type*} (Z : Spectrum ι) (hEF : ExplicitFormula Z)
    {C₁ : ℝ} (hC : 0 ≤ C₁) (hH : WeightedHilbert C₁) (hB : BinetBound)
    {κ : ℝ} (hκ : 1 ≤ κ) {S : ℝ} (hS : 0 < S) :
    ∃ K : ℝ, ∀ᶠ T in atTop,
      (volume {c : ℝ | c ∈ Set.Icc T (2 * T) ∧ k Z.γ S c ≤ 0}).toReal / T ≤ K / Real.log T ^ 2 := by
  have hσ : 0 ≤ sigma2 S := mul_nonneg (by norm_num) (tsum_nonneg fun n => sq_nonneg _)
  have hQ : 0 ≤ Qw S := tsum_nonneg fun n => by
    have := primeTerm_zero_nonneg S n; positivity
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hB2 : 0 ≤ primeB S ^ 2 / (2 * Real.log 2) := by positivity
  set M0 := sigma2 S * (1 + C₁) + C₁ * Qw S + primeB S ^ 2 / (2 * Real.log 2) with hM0
  have hM0nn : 0 ≤ M0 := by
    have := mul_nonneg hσ (by linarith : 0 ≤ 1 + C₁)
    have := mul_nonneg hC hQ
    rw [hM0]; linarith
  set θ := 1 - 2 * erfcR κ with hθdef
  have hθ : 0 < θ := by
    have := erfcR_le_exp_neg_one hκ
    have := exp_neg_one_lt_half
    rw [hθdef]; linarith
  have hκS : 0 < κ * S := by have : 0 < κ := by linarith
                             positivity
  set R := (θ * Real.log 2 + KD aPsi κ S) * (2 / θ) with hR
  refine ⟨16 * M0 / θ ^ 2, ?_⟩
  filter_upwards [eventually_ge_atTop (max 1 (max (3 * (κ * S) + 2) (2 * (κ * S)))),
    Real.tendsto_log_atTop.eventually_ge_atTop (max 1 R)] with T hT hlog
  have hT1 : 1 ≤ T := le_of_max_le_left hT
  have hT2 : 3 * (κ * S) + 2 ≤ T := (le_max_left _ _).trans (le_of_max_le_right hT)
  have hT3 : 2 * (κ * S) ≤ T := (le_max_right _ _).trans (le_of_max_le_right hT)
  have hT0 : 0 < T := by linarith
  have hTκ : 2 ≤ T - κ * S := by linarith
  have hlog1 : 1 ≤ Real.log T := le_of_max_le_left hlog
  have hlogR : R ≤ Real.log T := le_of_max_le_right hlog
  -- `D ≥ (θ/2) log T`
  have hDge := Dgap_ge (aψ := aPsi) hκ hS hT2
  have hlogx : Real.log T - Real.log 2 ≤ Real.log (T - κ * S) := by
    rw [← Real.log_div hT0.ne' (by norm_num)]
    exact Real.log_le_log (by positivity) (by linarith)
  have hRuse : θ * Real.log 2 + KD aPsi κ S ≤ θ / 2 * Real.log T := by
    have := mul_le_mul_of_nonneg_left hlogR (by positivity : 0 ≤ θ / 2)
    have e : θ / 2 * R = θ * Real.log 2 + KD aPsi κ S := by rw [hR]; field_simp
    linarith
  set D := Dgap (Akappa aPsi κ) S T with hDdef
  have hDlow : θ / 2 * Real.log T ≤ D := by
    have := mul_le_mul_of_nonneg_left hlogx hθ.le
    linarith
  have hlpos : 0 < Real.log T := by linarith
  have hD0 : 0 < D := lt_of_lt_of_le (by positivity) hDlow
  obtain ⟨_, hvol⟩ := almost_all_centres_binet Z hEF hC hH hB hκ hS hT0 hTκ hD0
  have hMnn : 0 ≤ meanSqBound C₁ S T := by
    unfold meanSqBound
    have := mul_nonneg hσ (by linarith : 0 ≤ T + C₁)
    have := mul_nonneg hC hQ
    linarith
  have hv := ENNReal.toReal_le_of_le_ofReal (by positivity) hvol
  have hMT : meanSqBound C₁ S T ≤ M0 * T := by
    unfold meanSqBound
    have a1 := mul_le_mul_of_nonneg_left hT1 (mul_nonneg hσ hC)
    have a2 := mul_le_mul_of_nonneg_left hT1 (mul_nonneg hC hQ)
    have a3 := mul_le_mul_of_nonneg_left hT1 hB2
    rw [hM0]
    nlinarith
  rw [div_le_iff₀ hT0]
  have hsq : (θ / 2 * Real.log T) ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (by positivity) hDlow 2
  calc _ ≤ 4 * meanSqBound C₁ S T / D ^ 2 := hv
    _ ≤ 4 * (M0 * T) / (θ / 2 * Real.log T) ^ 2 := by
        apply div_le_div₀ (by positivity) (by linarith) (by positivity) hsq
    _ = 16 * M0 / θ ^ 2 / Real.log T ^ 2 * T := by field_simp; ring

/-- **Proposition 5.4.a without `BinetBound`.** -/
theorem almost_all_centres_final {ι : Type*} (Z : Spectrum ι) (hEF : ExplicitFormula Z)
    {C₁ : ℝ} (hC : 0 ≤ C₁) (hH : WeightedHilbert C₁)
    {κ : ℝ} (hκ : 1 ≤ κ) {S T : ℝ} (hS : 0 < S) (hT : 0 < T) (hTκ : 2 ≤ T - κ * S)
    (hD : 0 < Dgap (fun S c => Fine.fine aPsi (erfcR κ) (c - κ * S)) S T) :
    (∫ c in T..2 * T, primeSum S c ^ 2 ≤ meanSqBound C₁ S T) ∧
      volume {c : ℝ | c ∈ Set.Icc T (2 * T) ∧ k Z.γ S c ≤ 0}
        ≤ ENNReal.ofReal (4 * meanSqBound C₁ S T /
            Dgap (fun S c => Fine.fine aPsi (erfcR κ) (c - κ * S)) S T ^ 2) :=
  almost_all_centres_fine Z hEF hC hH binetBound hκ hS hT hTκ hD

/-! ## The interval `[T, T + L]`: the 2 of `[T, 2T]` plays no role -/

section FreeLength

lemma integral_cos_mul_L (T L α : ℝ) (hα : α ≠ 0) :
    ∫ c in T..T + L, Real.cos (c * α) = (Real.sin ((T + L) * α) - Real.sin (T * α)) / α := by
  rw [intervalIntegral.integral_comp_mul_right (fun x => Real.cos x) hα, integral_cos,
    smul_eq_mul]
  field_simp

lemma abs_integral_cos_mul_le_L (T L α : ℝ) (hα : α ≠ 0) :
    |∫ c in T..T + L, Real.cos (c * α)| ≤ 2 / |α| := by
  rw [integral_cos_mul_L T L α hα, abs_div]
  gcongr
  calc |Real.sin ((T + L) * α) - Real.sin (T * α)|
      ≤ |Real.sin ((T + L) * α)| + |Real.sin (T * α)| := abs_sub _ _
    _ ≤ 1 + 1 := add_le_add (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
    _ = 2 := by norm_num

lemma finite_mean_square_L {C : ℝ} (hH : WeightedHilbert C) (s : Finset ℕ) (hs : ∀ n ∈ s, 2 ≤ n)
    (x : ℕ → ℝ) (hx : ∀ n, 0 ≤ x n) (T L : ℝ) :
    ∫ c in T..T + L, (∑ n ∈ s, x n * Real.cos (c * Real.log n)) ^ 2
      ≤ L / 2 * ∑ n ∈ s, x n ^ 2 + C * ∑ n ∈ s, x n ^ 2 * ((n : ℝ) + 1 / 2)
        + (∑ n ∈ s, x n) ^ 2 / (2 * Real.log 2) := by
  set J : ℝ → ℝ := fun α => ∫ c in T..T + L, Real.cos (c * α) with hJ
  have hexp : ∀ c : ℝ, (∑ n ∈ s, x n * Real.cos (c * Real.log n)) ^ 2
      = ∑ m ∈ s, ∑ n ∈ s, (x m * x n / 2 * Real.cos (c * (Real.log m - Real.log n))
          + x m * x n / 2 * Real.cos (c * (Real.log m + Real.log n))) := by
    intro c
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun m _ => Finset.sum_congr rfl (fun n _ => ?_))
    rw [mul_sub, mul_add, Real.cos_sub, Real.cos_add]; ring
  have hint : ∫ c in T..T + L, (∑ n ∈ s, x n * Real.cos (c * Real.log n)) ^ 2
      = ∑ m ∈ s, ∑ n ∈ s, (x m * x n / 2 * J (Real.log m - Real.log n)
          + x m * x n / 2 * J (Real.log m + Real.log n)) := by
    simp_rw [hexp]
    rw [intervalIntegral.integral_finset_sum (fun m _ => by
      exact (Continuous.intervalIntegrable (by fun_prop) _ _))]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [intervalIntegral.integral_finset_sum (fun n _ => by
      exact (Continuous.intervalIntegrable (by fun_prop) _ _))]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [hint]
  simp only [Finset.sum_add_distrib]
  have hlogne : ∀ m ∈ s, ∀ n ∈ s, m ≠ n → Real.log m - Real.log n ≠ 0 := by
    intro m hm n hn hmn h0
    have := log_sep m n (by linarith [hs m hm]) (by linarith [hs n hn]) hmn
    rw [h0, abs_zero] at this
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1 / 2) := by positivity
    linarith
  have hdiff : ∑ m ∈ s, ∑ n ∈ s, x m * x n / 2 * J (Real.log m - Real.log n)
      = L / 2 * ∑ n ∈ s, x n ^ 2
        + (∑ m ∈ s, ∑ n ∈ s.erase m, x m * x n
            * Real.sin ((T + L) * (Real.log m - Real.log n)) / (Real.log m - Real.log n)) / 2
        - (∑ m ∈ s, ∑ n ∈ s.erase m, x m * x n
            * Real.sin (T * (Real.log m - Real.log n)) / (Real.log m - Real.log n)) / 2 := by
    have hrow : ∀ m ∈ s, ∑ n ∈ s, x m * x n / 2 * J (Real.log m - Real.log n)
        = L / 2 * x m ^ 2
          + (∑ n ∈ s.erase m, x m * x n
              * Real.sin ((T + L) * (Real.log m - Real.log n)) / (Real.log m - Real.log n)) / 2
          - (∑ n ∈ s.erase m, x m * x n
              * Real.sin (T * (Real.log m - Real.log n)) / (Real.log m - Real.log n)) / 2 := by
      intro m hm
      rw [← Finset.add_sum_erase s _ hm, sub_self]
      have hd : J 0 = L := by simp [hJ]
      rw [hd]
      have hoff : ∑ n ∈ s.erase m, x m * x n / 2 * J (Real.log m - Real.log n)
          = (∑ n ∈ s.erase m, x m * x n
              * Real.sin ((T + L) * (Real.log m - Real.log n)) / (Real.log m - Real.log n)) / 2
            - (∑ n ∈ s.erase m, x m * x n
              * Real.sin (T * (Real.log m - Real.log n)) / (Real.log m - Real.log n)) / 2 := by
        rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun n hn => ?_)
        have hne := hlogne m hm n (Finset.mem_of_mem_erase hn) (Finset.ne_of_mem_erase hn).symm
        simp only [hJ]
        rw [integral_cos_mul_L T L _ hne]
        field_simp
      rw [hoff]; ring
    rw [Finset.sum_congr rfl hrow, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.sum_div, ← Finset.sum_div]
  have hF1 := offdiag_bound hH s (fun n hn => by linarith [hs n hn]) x (T + L)
  have hF2 := offdiag_bound hH s (fun n hn => by linarith [hs n hn]) x T
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsum_part : ∑ m ∈ s, ∑ n ∈ s, x m * x n / 2 * J (Real.log m + Real.log n)
      ≤ (∑ n ∈ s, x n) ^ 2 / (2 * Real.log 2) := by
    have hterm : ∀ m ∈ s, ∀ n ∈ s, x m * x n / 2 * J (Real.log m + Real.log n)
        ≤ x m * x n / (2 * Real.log 2) := by
      intro m hm n hn
      have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hs m hm
      have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hs n hn
      have hlm : Real.log 2 ≤ Real.log m := Real.log_le_log (by norm_num) hm2
      have hln : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) hn2
      have hpos : 0 < Real.log m + Real.log n := by linarith
      have hJb := abs_integral_cos_mul_le_L T L _ hpos.ne'
      rw [abs_of_pos hpos] at hJb
      have hJb' : J (Real.log m + Real.log n) ≤ 2 / (2 * Real.log 2) :=
        le_trans (le_abs_self _) (hJb.trans (div_le_div_of_nonneg_left (by norm_num)
          (by positivity) (by linarith)))
      have hxx : 0 ≤ x m * x n / 2 := by have := hx m; have := hx n; positivity
      calc x m * x n / 2 * J (Real.log m + Real.log n)
          ≤ x m * x n / 2 * (2 / (2 * Real.log 2)) := mul_le_mul_of_nonneg_left hJb' hxx
        _ = x m * x n / (2 * Real.log 2) := by field_simp
    calc ∑ m ∈ s, ∑ n ∈ s, x m * x n / 2 * J (Real.log m + Real.log n)
        ≤ ∑ m ∈ s, ∑ n ∈ s, x m * x n / (2 * Real.log 2) :=
          Finset.sum_le_sum (fun m hm => Finset.sum_le_sum (fun n hn => hterm m hm n hn))
      _ = (∑ n ∈ s, x n) ^ 2 / (2 * Real.log 2) := by
          rw [sq, Finset.sum_mul_sum, Finset.sum_div]
          refine Finset.sum_congr rfl (fun m _ => ?_)
          rw [Finset.sum_div]
  rw [hdiff]
  have h1 := le_abs_self (∑ m ∈ s, ∑ n ∈ s.erase m, x m * x n
            * Real.sin ((T + L) * (Real.log m - Real.log n)) / (Real.log m - Real.log n))
  have h2 := neg_abs_le (∑ m ∈ s, ∑ n ∈ s.erase m, x m * x n
            * Real.sin (T * (Real.log m - Real.log n)) / (Real.log m - Real.log n))
  linarith

lemma partial_mean_square_L {C : ℝ} (hC : 0 ≤ C) (hH : WeightedHilbert C) {S L : ℝ} (hS : 0 < S)
    (hL : 0 < L) (T : ℝ) (N : ℕ) :
    ∫ c in T..T + L, (∑ n ∈ Finset.range N, primeTerm S c n) ^ 2 ≤ meanSqBound C S L := by
  set s := (Finset.range N).filter (fun n => 2 ≤ n)
  have hs : ∀ n ∈ s, 2 ≤ n := fun n hn => (Finset.mem_filter.mp hn).2
  simp_rw [partial_eq_filter S _ N]
  refine le_trans (finite_mean_square_L hH s hs (primeTerm S 0) (primeTerm_zero_nonneg S) T L) ?_
  have hx := primeTerm_zero_nonneg S
  have h1 : ∑ n ∈ s, primeTerm S 0 n ^ 2 ≤ ∑' n, primeTerm S 0 n ^ 2 :=
    (summable_sq_primeTerm hS).sum_le_tsum _ (fun n _ => sq_nonneg _)
  have h2 : ∑ n ∈ s, (n : ℝ) * primeTerm S 0 n ^ 2 ≤ Qw S :=
    (summable_nsq_primeTerm hS).sum_le_tsum _ (fun n _ => by have := hx n; positivity)
  have h3 : ∑ n ∈ s, primeTerm S 0 n ≤ primeB S :=
    (summable_primeTerm_zero hS).sum_le_tsum _ (fun n _ => hx n)
  have h30 : 0 ≤ ∑ n ∈ s, primeTerm S 0 n := Finset.sum_nonneg (fun n _ => hx n)
  have h4 : ∑ n ∈ s, primeTerm S 0 n ^ 2 * ((n : ℝ) + 1 / 2)
      = ∑ n ∈ s, (n : ℝ) * primeTerm S 0 n ^ 2 + (1 / 2) * ∑ n ∈ s, primeTerm S 0 n ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun n _ => by ring)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h5 : (∑ n ∈ s, primeTerm S 0 n) ^ 2 / (2 * Real.log 2) ≤ primeB S ^ 2 / (2 * Real.log 2) := by
    gcongr
  rw [h4]
  unfold meanSqBound sigma2
  have h6 : C * (∑ n ∈ s, (n : ℝ) * primeTerm S 0 n ^ 2 + 1 / 2 * ∑ n ∈ s, primeTerm S 0 n ^ 2)
      ≤ C * (Qw S + 1 / 2 * ∑' n, primeTerm S 0 n ^ 2) := by
    gcongr
  nlinarith

/-- **The mean square on `[T, T + L]`**: `∫ P_S² ≤ M_L = σ²(L + C₁) + C₁Q + B²/(2 log 2)`. -/
theorem mean_square_primeSum_L {C : ℝ} (hC : 0 ≤ C) (hH : WeightedHilbert C) {S L : ℝ}
    (hS : 0 < S) (hL : 0 < L) (T : ℝ) :
    ∫ c in T..T + L, primeSum S c ^ 2 ≤ meanSqBound C S L := by
  have hlim : Tendsto (fun N : ℕ => ∫ c in T..T + L, (∑ n ∈ Finset.range N, primeTerm S c n) ^ 2)
      atTop (𝓝 (∫ c in T..T + L, primeSum S c ^ 2)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => primeB S ^ 2) ?_ ?_ ?_ ?_
    · refine Eventually.of_forall (fun N => ?_)
      have : Continuous (fun c : ℝ => (∑ n ∈ Finset.range N, primeTerm S c n) ^ 2) := by
        unfold primeTerm; fun_prop
      exact this.aestronglyMeasurable
    · refine Eventually.of_forall (fun N => Eventually.of_forall (fun c _ => ?_))
      rw [Real.norm_eq_abs, abs_pow]
      have hb : |∑ n ∈ Finset.range N, primeTerm S c n| ≤ primeB S := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine le_trans (Finset.sum_le_sum (fun n _ => abs_primeTerm_le S c n)) ?_
        exact (summable_primeTerm_zero hS).sum_le_tsum _ (fun n _ => primeTerm_zero_nonneg S n)
      exact pow_le_pow_left₀ (abs_nonneg _) hb 2
    · exact intervalIntegrable_const
    · refine Eventually.of_forall (fun c _ => ?_)
      exact ((summable_primeTerm hS c).hasSum.tendsto_sum_nat).pow 2
  exact le_of_tendsto' hlim (fun N => partial_mean_square_L hC hH hS hL T N)

/-- **Proposition 5.4.a on `[T, T + L]`**, fine bracket, without `BinetBound`. -/
theorem almost_all_centres_L {ι : Type*} (Z : Spectrum ι) (hEF : ExplicitFormula Z)
    {C₁ : ℝ} (hC : 0 ≤ C₁) (hH : WeightedHilbert C₁)
    {κ : ℝ} (hκ : 1 ≤ κ) {S T L : ℝ} (hS : 0 < S) (hT : 0 < T) (hL : 0 < L) (hTκ : 2 ≤ T - κ * S)
    (hD : 0 < Dgap (fun S c => Fine.fine aPsi (erfcR κ) (c - κ * S)) S T) :
    (∫ c in T..T + L, primeSum S c ^ 2 ≤ meanSqBound C₁ S L) ∧
      volume {c : ℝ | c ∈ Set.Icc T (T + L) ∧ k Z.γ S c ≤ 0}
        ≤ ENNReal.ofReal (4 * meanSqBound C₁ S L /
            Dgap (fun S c => Fine.fine aPsi (erfcR κ) (c - κ * S)) S T ^ 2) := by
  have he : erfcR κ < 1 := by
    have h1 := erfcR_le_exp_neg_one hκ
    have h2 : Real.exp (-1) < 1 := by
      rw [Real.exp_lt_one_iff]; norm_num
    linarith
  have hArch := archBound_fine binetBound (κ := κ) (by linarith)
  set A : ℝ → ℝ → ℝ := fun S c => Fine.fine aPsi (erfcR κ) (c - κ * S) with hA
  have hAmono : ∀ c, T ≤ c → A S T ≤ A S c := by
    intro c hc
    rcases hc.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact (Fine.fine_strict_mono aPsi he (by linarith) (by linarith)).le
  have hM := mean_square_primeSum_L hC hH hS hL T
  refine ⟨hM, ?_⟩
  set D := Dgap A S T with hDdef
  set ε := D ^ 2 / 4 with hε
  have hεpos : 0 < ε := by positivity
  have hcont := continuous_primeSum hS
  have hcont2 : Continuous (fun c => primeSum S c ^ 2) := hcont.pow 2
  have hsub : {c : ℝ | c ∈ Set.Icc T (T + L) ∧ k Z.γ S c ≤ 0}
      ⊆ {c : ℝ | ε ≤ primeSum S c ^ 2} := by
    intro c ⟨hc, hk⟩
    obtain ⟨hTc, _⟩ := hc
    have hP := primeSum_ge_of_k_nonpos Z hEF hArch S c hS (by linarith) hk
    have hAc := hAmono c hTc
    have hexp : Real.exp ((1 / 4 - c ^ 2) / S ^ 2) ≤ Real.exp ((1 / 4 - T ^ 2) / S ^ 2) := by
      apply Real.exp_le_exp.mpr
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith
    have hfac : 0 ≤ 2 * Real.sqrt Real.pi / S := by positivity
    have hP' : D / 2 ≤ primeSum S c := by
      have := mul_le_mul_of_nonneg_left hexp hfac
      simp only [hDdef, Dgap]
      have e : 4 * Real.sqrt Real.pi / S = 2 * (2 * Real.sqrt Real.pi / S) := by ring
      rw [e]
      linarith
    show ε ≤ primeSum S c ^ 2
    rw [hε]
    have hD2 : 0 ≤ D / 2 := by linarith
    have := pow_le_pow_left₀ hD2 hP' 2
    linarith [show (D / 2) ^ 2 = D ^ 2 / 4 by ring]
  set μ := volume.restrict (Set.Ioc T (T + L)) with hμ
  have hint : Integrable (fun c => primeSum S c ^ 2) μ := by
    have := (hcont2.intervalIntegrable (μ := volume) T (T + L))
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp this
  have hcheb := mul_meas_ge_le_integral_of_nonneg (μ := μ)
    (Eventually.of_forall (fun c => sq_nonneg (primeSum S c))) hint ε
  have hII : ∫ c, primeSum S c ^ 2 ∂μ = ∫ c in T..T + L, primeSum S c ^ 2 := by
    rw [intervalIntegral.integral_of_le (by linarith)]
  rw [hII] at hcheb
  have hmeasSet : MeasurableSet {c : ℝ | ε ≤ primeSum S c ^ 2} :=
    measurableSet_le measurable_const hcont2.measurable
  have hfin : μ {c : ℝ | ε ≤ primeSum S c ^ 2} ≠ ⊤ := by
    rw [hμ, Measure.restrict_apply hmeasSet]
    exact (measure_mono Set.inter_subset_right).trans_lt (by simp) |>.ne
  have hreal : μ.real {c : ℝ | ε ≤ primeSum S c ^ 2} ≤ meanSqBound C₁ S L / ε := by
    rw [le_div_iff₀ hεpos]; linarith
  have hsub2 : {c : ℝ | c ∈ Set.Icc T (T + L) ∧ k Z.γ S c ≤ 0}
      ⊆ {T} ∪ (Set.Ioc T (T + L) ∩ {c : ℝ | ε ≤ primeSum S c ^ 2}) := by
    intro c hc
    by_cases hcT : c = T
    · left; exact hcT
    · right
      exact ⟨⟨lt_of_le_of_ne hc.1.1 (Ne.symm hcT), hc.1.2⟩, hsub hc⟩
  calc volume {c : ℝ | c ∈ Set.Icc T (T + L) ∧ k Z.γ S c ≤ 0}
      ≤ volume ({T} ∪ (Set.Ioc T (T + L) ∩ {c : ℝ | ε ≤ primeSum S c ^ 2})) := measure_mono hsub2
    _ ≤ volume ({T} : Set ℝ) + volume (Set.Ioc T (T + L) ∩ {c : ℝ | ε ≤ primeSum S c ^ 2}) :=
        measure_union_le _ _
    _ = μ {c : ℝ | ε ≤ primeSum S c ^ 2} := by
        rw [hμ, Measure.restrict_apply hmeasSet, Set.inter_comm]; simp
    _ ≤ ENNReal.ofReal (meanSqBound C₁ S L / ε) := by
        rw [← ENNReal.ofReal_toReal hfin]
        exact ENNReal.ofReal_le_ofReal hreal
    _ = ENNReal.ofReal (4 * meanSqBound C₁ S L / D ^ 2) := by
        congr 1
        rw [hε]
        field_simp

end FreeLength

/-! ## The published form of the weighted Hilbert inequality implies the bilinear one -/

/-- **The weighted Hilbert inequality as published** (Montgomery–Vaughan 1974, Preissmann 1984):
the quadratic form, one sequence. -/
structure WeightedHilbertQ (C : ℝ) : Prop where
  ineq : ∀ (s : Finset ℕ) (lam δ : ℕ → ℝ) (a : ℕ → ℂ),
    (∀ n ∈ s, 0 < δ n) → (∀ m ∈ s, ∀ n ∈ s, m ≠ n → δ n ≤ |lam m - lam n|) →
    ‖∑ m ∈ s, ∑ n ∈ s.erase m, a m * (starRingEnd ℂ) (a n) / ((lam m - lam n : ℝ) : ℂ)‖
      ≤ C * ∑ n ∈ s, ‖a n‖ ^ 2 / δ n

/-- The sesquilinear form, diagonal included: the diagonal terms divide by `0`. -/
noncomputable def Tf (s : Finset ℕ) (lam : ℕ → ℝ) (a b : ℕ → ℂ) : ℂ :=
  ∑ m ∈ s, ∑ n ∈ s, a m * (starRingEnd ℂ) (b n) / ((lam m - lam n : ℝ) : ℂ)

/-- The weighted norm. -/
noncomputable def Nf (s : Finset ℕ) (δ : ℕ → ℝ) (a : ℕ → ℂ) : ℝ := ∑ n ∈ s, ‖a n‖ ^ 2 / δ n

lemma Tf_eq_erase (s : Finset ℕ) (lam : ℕ → ℝ) (a b : ℕ → ℂ) :
    ∑ m ∈ s, ∑ n ∈ s.erase m, a m * (starRingEnd ℂ) (b n) / ((lam m - lam n : ℝ) : ℂ)
      = Tf s lam a b := by
  unfold Tf
  refine Finset.sum_congr rfl fun m _ => ?_
  exact Finset.sum_erase s (by simp)

lemma Tf_swap (s : Finset ℕ) (lam : ℕ → ℝ) (a b : ℕ → ℂ) :
    Tf s lam b a = -(starRingEnd ℂ) (Tf s lam a b) := by
  unfold Tf
  simp only [map_sum, map_div₀, map_mul, Complex.conj_conj, Complex.conj_ofReal]
  rw [Finset.sum_comm (s := s) (t := s) (f := fun m n =>
    (starRingEnd ℂ) (a m) * b n / ((lam m - lam n : ℝ) : ℂ)), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← neg_sub (lam n) (lam m), Complex.ofReal_neg, div_neg, mul_comm (b m)]

lemma Tf_polar (s : Finset ℕ) (lam : ℕ → ℝ) (a b : ℕ → ℂ) :
    Tf s lam (fun n => a n + b n) (fun n => a n + b n)
        - Tf s lam (fun n => a n - b n) (fun n => a n - b n)
      = 2 * Tf s lam a b + 2 * Tf s lam b a := by
  unfold Tf
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
  simp only [map_add, map_sub]
  ring

lemma Nf_parallelogram (s : Finset ℕ) (δ : ℕ → ℝ) (a b : ℕ → ℂ) :
    Nf s δ (fun n => a n + b n) + Nf s δ (fun n => a n - b n) = 2 * Nf s δ a + 2 * Nf s δ b := by
  unfold Nf
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  have pl := parallelogram_law_with_norm ℝ (a n) (b n)
  have e : ‖a n + b n‖ ^ 2 + ‖a n - b n‖ ^ 2 = 2 * ‖a n‖ ^ 2 + 2 * ‖b n‖ ^ 2 := by
    simp only [sq]; linarith
  rw [← add_div, e]
  ring

lemma Nf_nonneg {s : Finset ℕ} {δ : ℕ → ℝ} (hδ : ∀ n ∈ s, 0 < δ n) (a : ℕ → ℂ) : 0 ≤ Nf s δ a :=
  Finset.sum_nonneg fun n hn => div_nonneg (sq_nonneg _) (hδ n hn).le

/-- The imaginary part is bounded, by polarisation. -/
lemma im_bound {C : ℝ} (hQ : WeightedHilbertQ C) {s : Finset ℕ} {lam δ : ℕ → ℝ}
    (hδ : ∀ n ∈ s, 0 < δ n) (hsep : ∀ m ∈ s, ∀ n ∈ s, m ≠ n → δ n ≤ |lam m - lam n|)
    (a b : ℕ → ℂ) :
    (Tf s lam a b).im ≤ C / 2 * (Nf s δ a + Nf s δ b) := by
  have h1 := hQ.ineq s lam δ (fun n => a n + b n) hδ hsep
  have h2 := hQ.ineq s lam δ (fun n => a n - b n) hδ hsep
  rw [Tf_eq_erase] at h1 h2
  have hp := Tf_polar s lam a b
  rw [Tf_swap s lam a b] at hp
  have him : (2 * Tf s lam a b + 2 * -(starRingEnd ℂ) (Tf s lam a b)).im = 4 * (Tf s lam a b).im := by
    simp [Complex.mul_im]
    ring
  have hle : |(Tf s lam (fun n => a n + b n) (fun n => a n + b n)
      - Tf s lam (fun n => a n - b n) (fun n => a n - b n)).im|
      ≤ C * Nf s δ (fun n => a n + b n) + C * Nf s δ (fun n => a n - b n) :=
    (Complex.abs_im_le_norm _).trans ((norm_sub_le _ _).trans (add_le_add h1 h2))
  rw [hp, him] at hle
  have hpar := Nf_parallelogram s δ a b
  have h4 : 4 * (Tf s lam a b).im ≤ C * (2 * Nf s δ a + 2 * Nf s δ b) := by
    rw [← hpar]
    have := (le_abs_self _).trans hle
    linarith
  linarith

/-- The norm is bounded, by a rotation and a scaling. -/
lemma norm_bound {C : ℝ} (hC : 0 ≤ C) (hQ : WeightedHilbertQ C) {s : Finset ℕ} {lam δ : ℕ → ℝ}
    (hδ : ∀ n ∈ s, 0 < δ n) (hsep : ∀ m ∈ s, ∀ n ∈ s, m ≠ n → δ n ≤ |lam m - lam n|)
    (a b : ℕ → ℂ) {r : ℝ} (hr : 0 < r) :
    ‖Tf s lam a b‖ ≤ C / 2 * (r ^ 2 * Nf s δ a + Nf s δ b / r ^ 2) := by
  set T := Tf s lam a b with hT
  have hA := Nf_nonneg hδ a
  have hB := Nf_nonneg hδ b
  by_cases h0 : T = 0
  · rw [h0, norm_zero]
    positivity
  have hnT : (‖T‖ : ℝ) ≠ 0 := norm_ne_zero_iff.mpr h0
  set w : ℂ := Complex.I * (starRingEnd ℂ) T / (‖T‖ : ℂ) with hw
  have hwn : ‖w‖ = 1 := by
    rw [hw, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_conj, Complex.norm_real,
      norm_norm, div_self hnT]
  have hwT : w * T = Complex.I * (‖T‖ : ℂ) := by
    have hc : (‖T‖ : ℂ) ≠ 0 := by exact_mod_cast hnT
    have := Complex.conj_mul' T
    rw [hw]
    field_simp
    exact this
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  set a' : ℕ → ℂ := fun m => w * (r : ℂ) * a m with ha'
  set b' : ℕ → ℂ := fun n => (r : ℂ)⁻¹ * b n with hb'
  have hTs : Tf s lam a' b' = w * T := by
    rw [hT]
    unfold Tf
    simp only [Finset.mul_sum, ha', hb']
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    simp only [map_mul, map_inv₀, Complex.conj_ofReal]
    field_simp
  have hNa : Nf s δ a' = r ^ 2 * Nf s δ a := by
    unfold Nf
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [ha', norm_mul, hwn, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    ring
  have hNb : Nf s δ b' = Nf s δ b / r ^ 2 := by
    unfold Nf
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [hb', norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    field_simp
  have him := im_bound hQ hδ hsep a' b'
  rw [hTs, hwT, hNa, hNb] at him
  simpa using him

/-- **The published form implies the form the project assumes, with the same constant.** -/
theorem weightedHilbert_of_quadratic {C : ℝ} (hC : 0 ≤ C) (hQ : WeightedHilbertQ C) :
    WeightedHilbert C where
  ineq := by
    intro s lam δ a b hδ hsep
    rw [Tf_eq_erase]
    change ‖Tf s lam a b‖ ≤ C * Real.sqrt (Nf s δ a) * Real.sqrt (Nf s δ b)
    have hA := Nf_nonneg hδ a
    have hB := Nf_nonneg hδ b
    have hlim : Tendsto (fun ε : ℝ => C * Real.sqrt (Nf s δ a + ε) * Real.sqrt (Nf s δ b + ε))
        (𝓝[>] 0) (𝓝 (C * Real.sqrt (Nf s δ a) * Real.sqrt (Nf s δ b))) := by
      have hc : Continuous (fun ε : ℝ => C * Real.sqrt (Nf s δ a + ε) * Real.sqrt (Nf s δ b + ε)) := by
        fun_prop
      have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa using this
    refine ge_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε0 : 0 < ε := hε
    set p := Real.sqrt (Nf s δ a + ε) with hp
    set q := Real.sqrt (Nf s δ b + ε) with hq
    have hp0 : 0 < p := Real.sqrt_pos.mpr (by linarith)
    have hq0 : 0 < q := Real.sqrt_pos.mpr (by linarith)
    have hp2 : p ^ 2 = Nf s δ a + ε := Real.sq_sqrt (by linarith)
    have hq2 : q ^ 2 = Nf s δ b + ε := Real.sq_sqrt (by linarith)
    have hr : 0 < Real.sqrt (q / p) := Real.sqrt_pos.mpr (by positivity)
    have h := norm_bound hC hQ hδ hsep a b hr
    rw [Real.sq_sqrt (by positivity)] at h
    refine h.trans ?_
    have h1 : q / p * Nf s δ a ≤ q / p * p ^ 2 := by
      apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : Nf s δ b / (q / p) ≤ q ^ 2 / (q / p) := by
      apply div_le_div_of_nonneg_right (by linarith) (by positivity)
    have e1 : q / p * p ^ 2 = p * q := by field_simp
    have e2 : q ^ 2 / (q / p) = p * q := by field_simp
    have : C / 2 * (q / p * Nf s δ a + Nf s δ b / (q / p)) ≤ C / 2 * (p * q + p * q) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith
    calc _ ≤ C / 2 * (p * q + p * q) := this
      _ = C * p * q := by ring

/-! ## Controls: the hypotheses are not empty -/


end Topimatic.ClauseC

