/- Principal attachment: T16; location: Proof.
Used by the 33 anchors: none; support of T16, imported by its link T16_47_Link (not a proved step of the path). -/
import Proof.«2_Emergence».T16_03_CertifiedBounds
import Proof.«5_The_P_cycle».«54_Almost_all_centres».A04_01_AnalyticBounds
import Proof.«5_The_P_cycle».«51_Barrier_for_upper_bounds».T04_01_PropositionN

/-! Corollary H.1, strict: `k_S > 0`, under the explicit formula. `ClauseC.binetBound` removes Binet's bound. -/

open Topimatic Topimatic.Fine Topimatic.EmergenceBound

namespace Topimatic.EmergenceStrict


variable {ι : Type*}

/-- The termwise bounds of Lemma H, extracted from the proof of `emergence_semigroup`. -/
lemma term_bounds (Z : Spectrum ι) (S₁ σ c : ℝ) (h₁ : 0 < S₁) (hσ : 0 < σ) :
    (∀ i, MeasureTheory.Integrable
      (fun x : ℝ => kterm Z.γ S₁ x i * Real.exp (-((x - c) ^ 2) / σ ^ 2))) ∧
    Summable fun i => ∫ x : ℝ, ‖kterm Z.γ S₁ x i * Real.exp (-((x - c) ^ 2) / σ ^ 2)‖ := by
  haveI := countable_index Z
  have hS₂ : 0 < Real.sqrt (S₁ ^ 2 + σ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hFrG : ∀ i (x : ℝ), kterm Z.γ S₁ x i * Real.exp (-((x - c) ^ 2) / σ ^ 2)
      = (Complex.exp (-((Z.γ i - x) ^ 2) / (S₁ : ℂ) ^ 2)
          * ((Real.exp (-((x - c) ^ 2) / σ ^ 2) : ℝ) : ℂ)).re := by
    intro i x; rw [Complex.re_mul_ofReal]; rfl
  have hFint : ∀ i, MeasureTheory.Integrable
      (fun x : ℝ => kterm Z.γ S₁ x i * Real.exp (-((x - c) ^ 2) / σ ^ 2)) := fun i =>
    (gauss_integrable S₁ σ c h₁ hσ (Z.γ i)).re.congr
      (Filter.Eventually.of_forall fun x => by simp only [RCLike.re_to_complex]; exact (hFrG i x).symm)
  have hFi : ∀ i, ∫ x : ℝ, kterm Z.γ S₁ x i * Real.exp (-((x - c) ^ 2) / σ ^ 2)
      = (Real.sqrt Real.pi * S₁ * σ / Real.sqrt (S₁ ^ 2 + σ ^ 2))
        * kterm Z.γ (Real.sqrt (S₁ ^ 2 + σ ^ 2)) c i := by
    intro i
    have hre := integral_re (gauss_integrable S₁ σ c h₁ hσ (Z.γ i))
    simp only [RCLike.re_to_complex] at hre
    have hval := hre.trans (congrArg Complex.re (gauss_conv S₁ σ c h₁ hσ (Z.γ i)))
    rw [Complex.re_ofReal_mul] at hval
    refine Eq.trans ?_ hval
    congr 1; funext x; exact hFrG i x
  -- absolute convergence
  have hnorm : ∀ i (x : ℝ), ‖kterm Z.γ S₁ x i * Real.exp (-((x - c) ^ 2) / σ ^ 2)‖
      ≤ Real.exp (1 / (4 * S₁ ^ 2)) * ((Complex.exp (-((((Z.γ i).re : ℝ) : ℂ) - x) ^ 2
          / (S₁ : ℂ) ^ 2) * ((Real.exp (-((x - c) ^ 2) / σ ^ 2) : ℝ) : ℂ)).re) := by
    intro i x
    have hw := Real.exp_pos (-((x - c) ^ 2) / σ ^ 2)
    have hr : (Complex.exp (-((((Z.γ i).re : ℝ) : ℂ) - x) ^ 2 / (S₁ : ℂ) ^ 2)
        * ((Real.exp (-((x - c) ^ 2) / σ ^ 2) : ℝ) : ℂ)).re
        = Real.exp (-((Z.γ i).re - x) ^ 2 / S₁ ^ 2) * Real.exp (-((x - c) ^ 2) / σ ^ 2) := by
      rw [Complex.re_mul_ofReal]
      congr 1
      rw [show -((((Z.γ i).re : ℝ) : ℂ) - x) ^ 2 / (S₁ : ℂ) ^ 2
          = ((-((Z.γ i).re - x) ^ 2 / S₁ ^ 2 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_exp, Complex.ofReal_re]
    rw [hr, Real.norm_eq_abs, abs_mul, abs_of_pos hw, kterm_eq _ _ _ h₁.ne', abs_mul,
      abs_of_pos (Real.exp_pos _)]
    have hc := Real.abs_cos_le_one (2 * ((Z.γ i).re - x) * (Z.γ i).im / S₁ ^ 2)
    have he : Real.exp (ex Z.γ x i / S₁ ^ 2)
        ≤ Real.exp (1 / (4 * S₁ ^ 2)) * Real.exp (-((Z.γ i).re - x) ^ 2 / S₁ ^ 2) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      have hb := abs_lt.mp (Z.strip i)
      have hS : 0 < S₁ ^ 2 := by positivity
      have hex : ex Z.γ x i ≤ 1 / 4 - ((Z.γ i).re - x) ^ 2 := by unfold ex; nlinarith
      calc ex Z.γ x i / S₁ ^ 2 ≤ (1 / 4 - ((Z.γ i).re - x) ^ 2) / S₁ ^ 2 :=
            div_le_div_of_nonneg_right hex hS.le
        _ = 1 / (4 * S₁ ^ 2) + -((Z.γ i).re - x) ^ 2 / S₁ ^ 2 := by field_simp; ring
    calc Real.exp (ex Z.γ x i / S₁ ^ 2) * |Real.cos _| * Real.exp (-((x - c) ^ 2) / σ ^ 2)
        ≤ Real.exp (ex Z.γ x i / S₁ ^ 2) * Real.exp (-((x - c) ^ 2) / σ ^ 2) := by
          gcongr; exact mul_le_of_le_one_right (Real.exp_pos _).le hc
      _ ≤ _ := by rw [← mul_assoc]; gcongr
  have hsum : Summable fun i => ∫ x : ℝ,
      ‖kterm Z.γ S₁ x i * Real.exp (-((x - c) ^ 2) / σ ^ 2)‖ := by
    refine Summable.of_nonneg_of_le (fun i => MeasureTheory.integral_nonneg fun x => norm_nonneg _)
      (fun i => ?_) ((summable_gauss Z ((Real.sqrt (S₁ ^ 2 + σ ^ 2)) ^ 2)⁻¹ c
        (by positivity)).mul_left (Real.exp (1 / (4 * S₁ ^ 2))
          * (Real.sqrt Real.pi * S₁ * σ / Real.sqrt (S₁ ^ 2 + σ ^ 2))))
    have hint := gauss_integrable S₁ σ c h₁ hσ (((Z.γ i).re : ℝ) : ℂ)
    refine (MeasureTheory.integral_mono (hFint i).norm
      ((hint.re.congr (Filter.Eventually.of_forall fun x => by
        simp only [RCLike.re_to_complex])).const_mul _) (hnorm i)).trans (le_of_eq ?_)
    rw [MeasureTheory.integral_const_mul]
    have h2 : ∫ x : ℝ, (Complex.exp (-((((Z.γ i).re : ℝ) : ℂ) - x) ^ 2 / (S₁ : ℂ) ^ 2)
          * ((Real.exp (-((x - c) ^ 2) / σ ^ 2) : ℝ) : ℂ)).re
        = (Real.sqrt Real.pi * S₁ * σ / Real.sqrt (S₁ ^ 2 + σ ^ 2))
          * Real.exp (-(((Z.γ i).re - c) ^ 2) * ((Real.sqrt (S₁ ^ 2 + σ ^ 2)) ^ 2)⁻¹) := by
      have hre := integral_re hint
      simp only [RCLike.re_to_complex] at hre
      have hval := hre.trans (congrArg Complex.re (gauss_conv S₁ σ c h₁ hσ _))
      rw [Complex.re_ofReal_mul] at hval
      rw [hval]
      congr 1
      rw [show -((((Z.γ i).re : ℝ) : ℂ) - (c : ℂ)) ^ 2
          / ((Real.sqrt (S₁ ^ 2 + σ ^ 2) : ℝ) : ℂ) ^ 2
          = ((-(((Z.γ i).re - c) ^ 2) * ((Real.sqrt (S₁ ^ 2 + σ ^ 2)) ^ 2)⁻¹ : ℝ) : ℂ) by
            push_cast; ring,
        ← Complex.ofReal_exp, Complex.ofReal_re]
    rw [h2]; ring
  -- Fubini–Tonelli and the closed form
  exact ⟨hFint, hsum⟩

/-- The weighted smoothed density of Lemma H is integrable. -/
theorem integrable_k_gauss (Z : Spectrum ι) (S₁ σ c : ℝ) (h₁ : 0 < S₁) (hσ : 0 < σ) :
    MeasureTheory.Integrable (fun x : ℝ => k Z.γ S₁ x * Real.exp (-((x - c) ^ 2) / σ ^ 2)) := by
  haveI := countable_index Z
  obtain ⟨hFint, hsum⟩ := term_bounds Z S₁ σ c h₁ hσ
  set F : ι → ℝ → ℝ := fun i x => kterm Z.γ S₁ x i * Real.exp (-((x - c) ^ 2) / σ ^ 2) with hF
  have htsum : (fun x : ℝ => k Z.γ S₁ x * Real.exp (-((x - c) ^ 2) / σ ^ 2)) = fun x => ∑' i, F i x := by
    funext x
    simp only [hF]
    rw [tsum_mul_right, ← k_eq_tsum_kterm]
  rw [htsum]
  have hlin : ∀ i, ∫⁻ a, ‖F i a‖ₑ = ENNReal.ofReal (∫ a, ‖F i a‖) := fun i =>
    (MeasureTheory.ofReal_integral_norm_eq_lintegral_enorm (hFint i)).symm
  have hfin : ∑' i, ∫⁻ a, ‖F i a‖ₑ ≠ ⊤ := by
    rw [funext hlin]
    first
      | exact hsum.tsum_ofReal_ne_top
  have hm : ∀ i, AEMeasurable (fun a => ‖F i a‖ₑ) := fun i => (hFint i).1.enorm
  have hae : ∀ᵐ a : ℝ, Summable fun i => (‖F i a‖₊ : ℝ) := by
    rw [← MeasureTheory.lintegral_tsum hm] at hfin
    refine (MeasureTheory.ae_lt_top' (AEMeasurable.ennreal_tsum hm) hfin).mono ?_
    intro x hx
    rw [← ENNReal.tsum_coe_ne_top_iff_summable_coe]
    exact hx.ne
  refine ⟨?_, ?_⟩
  · refine aestronglyMeasurable_of_tendsto_ae Filter.atTop
      (f := fun (s : Finset ι) a => ∑ i ∈ s, F i a)
      (fun s => s.aestronglyMeasurable_fun_sum fun i _ => (hFint i).1) ?_
    filter_upwards [hae] with a ha
    exact (Summable.of_norm ha).hasSum
  · have hle : ∫⁻ a, ‖∑' i, F i a‖ₑ ≤ ∫⁻ a, ∑' i, ‖F i a‖ₑ :=
      MeasureTheory.lintegral_mono fun a => enorm_tsum_le_tsum_enorm
    rw [MeasureTheory.hasFiniteIntegral_iff_enorm]
    refine hle.trans_lt ?_
    rw [MeasureTheory.lintegral_tsum hm, lt_top_iff_ne_top]
    exact hfin

/-- Under the explicit formula, every width has a positive translate, at large height. -/
theorem exists_k_pos (Z : Spectrum ι) (hEF : ExplicitFormula Z) (hB : BinetBound) {S : ℝ}
    (hS : 0 < S) : ∃ c, 0 < k Z.γ S c := by
  have hκ : (1 : ℝ) ≤ 1 := le_rfl
  have he := asymB_erfcB_lt_half hκ
  have he0 := erfcB_nonneg 1
  set e := erfcB 1
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  set p := 4 * Real.sqrt Real.pi / S * Real.exp ((1 / 4) / S ^ 2) with hp
  have hp0 : 0 ≤ p := by positivity
  set Q := 2 * primeB S + Real.log Real.pi + (aPsi + 1) * e + p with hQ
  set M := max 1 (2 * (|Q| + 1) + 1) with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM2 : 2 * (|Q| + 1) + 1 ≤ M := le_max_right _ _
  set x := 2 * Real.exp M with hx
  have hxpos : 0 < x := by positivity
  have hx2 : 2 ≤ x := by
    have := Real.add_one_le_exp M
    rw [hx]; linarith
  refine ⟨x + 1 * S, ?_⟩
  have hc₀ : 2 ≤ (x + 1 * S) - 1 * S := by linarith
  refine k_pos_of_bracket Z hEF hB hS hκ hc₀ le_rfl ?_
  unfold bracket
  rw [show x + 1 * S - 1 * S = x by ring, fine_eq _ _ hxpos]
  have hlog : Real.log (x / 2) = M := by
    rw [hx, mul_div_cancel_left₀ _ (two_ne_zero), Real.log_exp]
  have hinv : 1 / x ≤ 1 := by rw [div_le_one hxpos]; linarith
  have hexp : Real.exp ((1 / 4 - (x + 1 * S) ^ 2) / S ^ 2) ≤ Real.exp ((1 / 4) / S ^ 2) := by
    apply Real.exp_le_exp.mpr
    exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (x + 1 * S)]) (by positivity)
  have hcoef : 0 ≤ 4 * Real.sqrt Real.pi / S := by positivity
  have hpole := mul_le_mul_of_nonneg_left hexp hcoef
  rw [hlog]
  have hQabs := le_abs_self Q
  have : (1 / 2 : ℝ) * (M - 1) ≤ (1 - e) * (M - 1 / x) := by
    have h1 : 0 ≤ M - 1 := by linarith
    nlinarith
  rw [hp, hQ] at *
  nlinarith

/-- **Corollary H.1, strict.** Under the explicit formula and Binet's bound. -/
theorem propagation_strict_of_binet (Z : Spectrum ι) (hEF : ExplicitFormula Z) (hB : BinetBound)
    {S₁ S₂ : ℝ} (h₁ : 0 < S₁) (h₁₂ : S₁ < S₂) (hpos : ∀ c, 0 ≤ k Z.γ S₁ c) :
    ∀ c, 0 < k Z.γ S₂ c := by
  intro c
  have hS₂0 : 0 < S₂ := h₁.trans h₁₂
  have hσsq : 0 < S₂ ^ 2 - S₁ ^ 2 := by nlinarith
  have hσ : 0 < Real.sqrt (S₂ ^ 2 - S₁ ^ 2) := Real.sqrt_pos.mpr hσsq
  have hS₂ : Real.sqrt (S₁ ^ 2 + (Real.sqrt (S₂ ^ 2 - S₁ ^ 2)) ^ 2) = S₂ := by
    rw [Real.sq_sqrt hσsq.le, add_sub_cancel, Real.sqrt_sq hS₂0.le]
  set σ := Real.sqrt (S₂ ^ 2 - S₁ ^ 2) with hσdef
  have hsemi : ∀ c, k Z.γ S₂ c = S₂ / (Real.sqrt Real.pi * S₁ * σ)
      * ∫ c' : ℝ, k Z.γ S₁ c' * Real.exp (-((c' - c) ^ 2) / σ ^ 2) := fun c => by
    have := emergence_semigroup Z S₁ σ c h₁ hσ
    rwa [hS₂] at this
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hcoef : 0 < S₂ / (Real.sqrt Real.pi * S₁ * σ) := by positivity
  have hnn : ∀ c x : ℝ, 0 ≤ k Z.γ S₁ x * Real.exp (-((x - c) ^ 2) / σ ^ 2) := fun c x =>
    mul_nonneg (hpos x) (Real.exp_pos _).le
  rw [hsemi c]
  refine mul_pos hcoef (lt_of_le_of_ne (MeasureTheory.integral_nonneg (hnn c)) fun h0 => ?_)
  have hae := (MeasureTheory.integral_eq_zero_iff_of_nonneg (hnn c)
    (integrable_k_gauss Z S₁ σ c h₁ hσ)).mp h0.symm
  obtain ⟨c₀, hc₀⟩ := exists_k_pos Z hEF hB hS₂0
  rw [hsemi c₀] at hc₀
  have hzero : ∫ c' : ℝ, k Z.γ S₁ c' * Real.exp (-((c' - c₀) ^ 2) / σ ^ 2) = 0 := by
    rw [MeasureTheory.integral_eq_zero_of_ae]
    filter_upwards [hae] with x hx
    have hx' : k Z.γ S₁ x * Real.exp (-((x - c) ^ 2) / σ ^ 2) = 0 := hx
    have hk : k Z.γ S₁ x = 0 := by
      rcases mul_eq_zero.mp hx' with h | h
      · exact h
      · exact absurd h (Real.exp_pos _).ne'
    simp [hk]
  rw [hzero, mul_zero] at hc₀
  exact lt_irrefl _ hc₀

/-- **Corollary H.1, strict**, Binet's bound being a theorem. -/
theorem propagation_strict (Z : Spectrum ι) (hEF : ExplicitFormula Z)
    {S₁ S₂ : ℝ} (h₁ : 0 < S₁) (h₁₂ : S₁ < S₂) (hpos : ∀ c, 0 ≤ k Z.γ S₁ c) :
    ∀ c, 0 < k Z.γ S₂ c :=
  propagation_strict_of_binet Z hEF ClauseC.binetBound h₁ h₁₂ hpos

end Topimatic.EmergenceStrict

