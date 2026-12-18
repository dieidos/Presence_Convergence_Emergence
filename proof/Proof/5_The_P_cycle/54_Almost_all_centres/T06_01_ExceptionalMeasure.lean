/- Principal attachment: T6; location: Proof.
Used by the 33 anchors: A4, T6. -/
import Proof.«5_The_P_cycle».«54_Almost_all_centres».A04_01_AnalyticBounds
import Proof.«5_The_P_cycle».«51_Barrier_for_upper_bounds».T04_01_PropositionN

/-!
# Aligning Proposition 5.4.a and clause (c) with the text

The statements of the text, in the form the text gives them.
No `sorry`, no `axiom`. Named hypotheses: `ExplicitFormula`, `WeightedHilbert` or
its published form `WeightedHilbertQ`.
-/

open Topimatic MeasureTheory Filter Topology

namespace Topimatic.AlmostAllAlign

open Topimatic.ClauseC

/-- The fine bracket `A_κ(S, c)`. -/
noncomputable abbrev fineA (κ : ℝ) : ℝ → ℝ → ℝ :=
  fun S c => Fine.fine aPsi (erfcR κ) (c - κ * S)

lemma erfcR_lt_one {κ : ℝ} (hκ : 1 ≤ κ) : erfcR κ < 1 := by
  have h1 := erfcR_le_exp_neg_one hκ
  have h2 : Real.exp (-1) < 1 := by
    rw [Real.exp_lt_one_iff]; norm_num
  linarith

/-! ## Admissible constants are at least 1, so `0 ≤ C₁` need not be assumed -/

theorem one_le_of_weightedHilbert {C : ℝ} (h : WeightedHilbert C) : 1 ≤ C := by
  have := h.ineq {0, 1} (fun n => (n : ℝ)) (fun _ => 1) (fun n => if n = 0 then 1 else 0)
    (fun n => if n = 1 then 1 else 0) (by simp) (by
      intro m hm n hn hmn
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm hn
      rcases hm with rfl | rfl <;> rcases hn with rfl | rfl <;> simp_all)
  have e : ({0, 1} : Finset ℕ).erase 0 = {1} := by decide
  have e' : ({0, 1} : Finset ℕ).erase 1 = {0} := by decide
  simpa [Finset.sum_insert, e, e'] using this

/-- **Proposition 5.4.a, with exactly the hypotheses of the text.** -/
theorem almost_all_centres_text {ι : Type*} (Z : Spectrum ι) (hEF : ExplicitFormula Z)
    {C₁ : ℝ} (hH : WeightedHilbert C₁) {κ : ℝ} (hκ : 1 ≤ κ) {S T : ℝ} (hS : 0 < S)
    (hT : 0 < T) (hTκ : 2 ≤ T - κ * S) (hD : 0 < Dgap (fineA κ) S T) :
    (∫ c in T..2 * T, primeSum S c ^ 2 ≤ meanSqBound C₁ S T) ∧
      volume {c : ℝ | c ∈ Set.Icc T (2 * T) ∧ k Z.γ S c ≤ 0}
        ≤ ENNReal.ofReal (4 * meanSqBound C₁ S T / Dgap (fineA κ) S T ^ 2) :=
  almost_all_centres_final Z hEF (by linarith [one_le_of_weightedHilbert hH]) hH hκ hS hT hTκ hD

/-- The same on `[T, T + L]`. -/
theorem almost_all_centres_L_text {ι : Type*} (Z : Spectrum ι) (hEF : ExplicitFormula Z)
    {C₁ : ℝ} (hH : WeightedHilbert C₁) {κ : ℝ} (hκ : 1 ≤ κ) {S T L : ℝ} (hS : 0 < S)
    (hT : 0 < T) (hL : 0 < L) (hTκ : 2 ≤ T - κ * S) (hD : 0 < Dgap (fineA κ) S T) :
    (∫ c in T..T + L, primeSum S c ^ 2 ≤ meanSqBound C₁ S L) ∧
      volume {c : ℝ | c ∈ Set.Icc T (T + L) ∧ k Z.γ S c ≤ 0}
        ≤ ENNReal.ofReal (4 * meanSqBound C₁ S L / Dgap (fineA κ) S T ^ 2) :=
  almost_all_centres_L Z hEF (by linarith [one_le_of_weightedHilbert hH]) hH hκ hS hT hL hTκ hD

/-- **With Preissmann's constant, assumed in its published, quadratic form.** -/
theorem almost_all_centres_publishedQ {ι : Type*} (Z : Spectrum ι) (hEF : ExplicitFormula Z)
    (hQ : WeightedHilbertQ C1Pre) {κ : ℝ} (hκ : 1 ≤ κ) {S T : ℝ} (hS : 0 < S)
    (hT : 0 < T) (hTκ : 2 ≤ T - κ * S) (hD : 0 < Dgap (fineA κ) S T) :
    (∫ c in T..2 * T, primeSum S c ^ 2 ≤ meanSqBound C1Pre S T) ∧
      volume {c : ℝ | c ∈ Set.Icc T (2 * T) ∧ k Z.γ S c ≤ 0}
        ≤ ENNReal.ofReal (4 * meanSqBound C1Pre S T / Dgap (fineA κ) S T ^ 2) :=
  almost_all_centres_text Z hEF (weightedHilbert_of_quadratic C1Pre_pos.le hQ) hκ hS hT hTκ hD

/-! ## Density and rate without `BinetBound` -/

theorem bad_centres_density_zero_text {ι : Type*} (Z : Spectrum ι) (hEF : ExplicitFormula Z)
    {C₁ : ℝ} (hH : WeightedHilbert C₁) {κ : ℝ} (hκ : 1 ≤ κ) {S : ℝ} (hS : 0 < S) :
    Tendsto (fun T => (volume {c : ℝ | c ∈ Set.Icc T (2 * T) ∧ k Z.γ S c ≤ 0}).toReal / T)
      atTop (𝓝 0) :=
  bad_centres_density_zero Z hEF (by linarith [one_le_of_weightedHilbert hH]) hH binetBound hκ hS

theorem bad_centres_rate_text {ι : Type*} (Z : Spectrum ι) (hEF : ExplicitFormula Z)
    {C₁ : ℝ} (hH : WeightedHilbert C₁) {κ : ℝ} (hκ : 1 ≤ κ) {S : ℝ} (hS : 0 < S) :
    ∃ K : ℝ, ∀ᶠ T in atTop,
      (volume {c : ℝ | c ∈ Set.Icc T (2 * T) ∧ k Z.γ S c ≤ 0}).toReal / T ≤ K / Real.log T ^ 2 :=
  bad_centres_rate Z hEF (by linarith [one_le_of_weightedHilbert hH]) hH binetBound hκ hS

/-! ## `m_T ≥ (1 − erfc κ) log T − O(1)`, for the fine bracket -/

/-- The constant of the lower bound. -/
noncomputable def KFine (κ S : ℝ) : ℝ :=
  (1 - erfcR κ) * (2 * Real.log 2 + 1) + Real.log Real.pi + (aPsi + 1) * erfcR κ
    + 4 * Real.sqrt Real.pi / S * Real.exp ((1 / 4) / S ^ 2)

theorem Dgap_fine_ge {κ S T : ℝ} (hκ : 1 ≤ κ) (hS : 0 < S) (hT : 2 * (κ * S) + 2 ≤ T) :
    (1 - erfcR κ) * Real.log T - KFine κ S ≤ Dgap (fineA κ) S T := by
  have hκS : 0 < κ * S := mul_pos (by linarith) hS
  have he := erfcR_lt_one hκ
  have hT0 : 0 < T := by linarith
  set x := T - κ * S with hxdef
  have hx2 : 2 ≤ x := by rw [hxdef]; linarith
  have hx0 : 0 < x := by linarith
  have hTx : T / 4 ≤ x / 2 := by rw [hxdef]; linarith
  have hlog4 : Real.log (T / 4) = Real.log T - 2 * Real.log 2 := by
    rw [Real.log_div hT0.ne' (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    ring
  have hlog : Real.log T - 2 * Real.log 2 ≤ Real.log (x / 2) := by
    rw [← hlog4]
    exact Real.log_le_log (by positivity) hTx
  have hinv : 1 / x ≤ 1 := by
    rw [div_le_one hx0]; linarith
  have h1 := mul_le_mul_of_nonneg_left
    (show Real.log T - 2 * Real.log 2 - 1 ≤ Real.log (x / 2) - 1 / x by linarith)
    (show (0 : ℝ) ≤ 1 - erfcR κ by linarith)
  have hexp : Real.exp ((1 / 4 - T ^ 2) / S ^ 2) ≤ Real.exp ((1 / 4) / S ^ 2) := by
    apply Real.exp_le_exp.mpr
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith
  have h2 := mul_le_mul_of_nonneg_left hexp (by positivity : 0 ≤ 4 * Real.sqrt Real.pi / S)
  have e : Dgap (fineA κ) S T = Fine.fine aPsi (erfcR κ) x
      - 4 * Real.sqrt Real.pi / S * Real.exp ((1 / 4 - T ^ 2) / S ^ 2) := rfl
  rw [e, Fine.fine_eq _ _ hx0]
  unfold KFine
  linarith

/-! ## The inclusion, in the words of the text -/

/-- **`k_S(c) ≤ 0` forces `P_S(c) ≥ m_T/2`, for every `c ≥ T`.** -/
theorem inclusion_text {ι : Type*} (Z : Spectrum ι) (hEF : ExplicitFormula Z)
    {κ S T c : ℝ} (hκ : 1 ≤ κ) (hS : 0 < S) (hT : 0 < T) (hTκ : 2 ≤ T - κ * S) (hc : T ≤ c)
    (hk : k Z.γ S c ≤ 0) :
    Dgap (fineA κ) S T / 2 ≤ primeSum S c := by
  have he := erfcR_lt_one hκ
  have hP : Fine.fine aPsi (erfcR κ) (c - κ * S) / 2
        - 2 * Real.sqrt Real.pi / S * Real.exp ((1 / 4 - c ^ 2) / S ^ 2) ≤ primeSum S c :=
    primeSum_ge_of_k_nonpos Z hEF (archBound_fine binetBound (κ := κ) (by linarith)) S c hS
      (by linarith) hk
  have hA : Fine.fine aPsi (erfcR κ) (T - κ * S) ≤ Fine.fine aPsi (erfcR κ) (c - κ * S) := by
    rcases hc.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact (Fine.fine_strict_mono aPsi he (by linarith) (by linarith)).le
  have hexp : Real.exp ((1 / 4 - c ^ 2) / S ^ 2) ≤ Real.exp ((1 / 4 - T ^ 2) / S ^ 2) := by
    apply Real.exp_le_exp.mpr
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith
  have hm := mul_le_mul_of_nonneg_left hexp (by positivity : 0 ≤ 2 * Real.sqrt Real.pi / S)
  have e : Dgap (fineA κ) S T = Fine.fine aPsi (erfcR κ) (T - κ * S)
      - 4 * Real.sqrt Real.pi / S * Real.exp ((1 / 4 - T ^ 2) / S ^ 2) := rfl
  have e4 : 4 * Real.sqrt Real.pi / S = 2 * (2 * Real.sqrt Real.pi / S) := by ring
  rw [e, e4]
  linarith

/-! ## At fixed `S`, Theorem W gives more -/

/-- **`k_S(c) > 0` once `c` is large enough, at fixed `S`.** -/
theorem k_pos_eventually {ι : Type*} (Z : Spectrum ι) (hEF : ExplicitFormula Z)
    {κ S : ℝ} (hκ : 1 ≤ κ) (hS : 0 < S) : ∀ᶠ c in atTop, 0 < k Z.γ S c := by
  have he := erfcR_lt_one hκ
  have hκ0 : 0 < κ := by linarith
  have hlim : Tendsto (fun c : ℝ => (1 - erfcR κ) * Real.log c) atTop atTop :=
    Tendsto.const_mul_atTop (by linarith) Real.tendsto_log_atTop
  filter_upwards [hlim.eventually_gt_atTop (KFine κ S + 2 * primeB S),
    eventually_ge_atTop (2 * (κ * S) + 2)] with c hbig hc
  have hκS : 0 < κ * S := mul_pos hκ0 hS
  have hD := Dgap_fine_ge hκ hS hc
  have hW : S / (2 * Real.sqrt Real.pi) * (Fine.fine aPsi (erfcR κ) (c - κ * S) - 2 * primeB S)
      - 2 * Real.exp ((1 / 4 - c ^ 2) / S ^ 2) ≤ k Z.γ S c :=
    Fine.theorem_W_fine Z hEF binetBound hS hκ0 (by linarith)
  have hsp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hq : 0 < S / (2 * Real.sqrt Real.pi) := by positivity
  have e : Dgap (fineA κ) S c = Fine.fine aPsi (erfcR κ) (c - κ * S)
      - 4 * Real.sqrt Real.pi / S * Real.exp ((1 / 4 - c ^ 2) / S ^ 2) := rfl
  have h4 : S / (2 * Real.sqrt Real.pi) * (4 * Real.sqrt Real.pi / S) = 2 := by
    first
      | (field_simp; done)
      | (field_simp; ring)
  have hpos : 0 < Dgap (fineA κ) S c - 2 * primeB S := by linarith
  have hprod := mul_pos hq hpos
  rw [e] at hprod
  have hexpand : S / (2 * Real.sqrt Real.pi) * (Fine.fine aPsi (erfcR κ) (c - κ * S)
        - 4 * Real.sqrt Real.pi / S * Real.exp ((1 / 4 - c ^ 2) / S ^ 2) - 2 * primeB S)
      = S / (2 * Real.sqrt Real.pi) * (Fine.fine aPsi (erfcR κ) (c - κ * S) - 2 * primeB S)
        - (S / (2 * Real.sqrt Real.pi) * (4 * Real.sqrt Real.pi / S))
          * Real.exp ((1 / 4 - c ^ 2) / S ^ 2) := by ring
  rw [hexpand, h4] at hprod
  linarith

/-! ## Clause (c): the pair and the single zero -/

/-- **The pair weighs 0 in the difference**, as a statement on the smoothed density kernel. -/
theorem pair_weighs_zero (S t δ : ℝ) (hS : S ≠ 0) :
    (TwoLevels.kk S ((δ : ℂ) * Complex.I - t) - TwoLevels.kk S ((δ : ℂ) * Complex.I + t))
      + (TwoLevels.kk S (((-δ : ℝ) : ℂ) * Complex.I - t)
          - TwoLevels.kk S (((-δ : ℝ) : ℂ) * Complex.I + t)) = 0 := by
  rw [TwoLevels.diff_eq_cross S t hS, TwoLevels.diff_eq_cross S t hS]
  exact TwoLevels.cross_vanishes_on_pair S t δ hS

/-- **A single zero would weigh `2 M_S(t) sin 2θ` in modulus**: the 0 comes from the mirror. -/
theorem single_zero_weight (S t δ : ℝ) (hS : S ≠ 0) :
    TwoLevels.kk S ((δ : ℂ) * Complex.I - t) - TwoLevels.kk S ((δ : ℂ) * Complex.I + t)
      = ((2 * Real.exp ((δ ^ 2 - t ^ 2) / S ^ 2) * Real.sin (2 * (t * δ / S ^ 2)) : ℝ) : ℂ)
        * Complex.I := by
  rw [TwoLevels.diff_eq_cross S t hS, TwoLevels.Gp_on_pair S t δ hS, TwoLevels.Gm_on_pair S t δ hS,
    ← mul_assoc, ← Complex.ofReal_mul]
  congr 2
  have hE : Real.exp ((δ ^ 2 - t ^ 2) / (2 * S ^ 2)) * Real.exp ((δ ^ 2 - t ^ 2) / (2 * S ^ 2))
      = Real.exp ((δ ^ 2 - t ^ 2) / S ^ 2) := by
    rw [← Real.exp_add]
    congr 1
    first
      | (field_simp; done)
      | (field_simp; ring)
  rw [Real.sin_two_mul, ← hE]
  ring

end Topimatic.AlmostAllAlign

