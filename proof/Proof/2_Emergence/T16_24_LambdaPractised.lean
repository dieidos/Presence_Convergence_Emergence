/- Principal attachment: T16; location: Proof.
Used by the 33 anchors: none (outside the closure of the 33 anchors).
Role: support of T16, attached to its link of the schema path; not a proved step of the path. -/
import Proof.«2_Emergence».T16_04_StrictPropagation
import Proof.«2_Emergence».T16_18_Zones
import Proof.«5_The_P_cycle».«54_Almost_all_centres».T06_02_KContinuity
import Proof.«5_The_P_cycle».«54_Almost_all_centres».T06_03_LipschitzK
import Proof.«5_The_P_cycle».«51_Barrier_for_upper_bounds».T04_01_PropositionN

/-! No hypothesis on the zeros.
`Λ_R` is read from both sides by statements that a finite computation can establish.

  * `k_ge_one_eventually`: at fixed width, `1 < k_S(c)` once `c` is large enough (theorem W,
    with a margin).
  * `margin_of_gt`: if `Λ_R < S`, there is `μ > 0` with `μ ≤ k_S(c)` at **every** centre.
    Above `Λ_R` positivity is strict (strict lemma H); far out, theorem W gives the margin;
    on the remaining compact set, `k_S` is continuous and attains its minimum.
  * `neg_rational_of_lt`: if `0 < S < Λ_R`, there is a **rational** centre where `k_S < 0`.
  * `rh_iff_margins`: RH `⇔` every width carries a strictly positive uniform margin.
  * `finite_certificate`: at each width `S`, two constants `C` and `L` (the zone and the
    Lipschitz constant of `k_S`) such that: (a) a finite mesh of `[−C, C]` of step `η`
    on which `k_S ≥ μ` with `L η < μ` gives `k_S ≥ min(μ − Lη, 1)` everywhere, hence
    `Λ_R ≤ S`; (b) if `Λ_R < S`, such a mesh exists.

Reading: for a given width, "`S` is above `Λ_R`" and "`S` is below" are each witnessed by
finite data when true: a margin on a compact set on one side, a negative rational centre on the
other. Practice therefore brackets `Λ_R`; RH says `Λ_R = 0`.
Not stated here: that the values of `k_S` at the nodes are computed from the primes with a
proved radius (proposition of practice, (i); on paper), nor that `Λ_R = 0`. -/

noncomputable section

open Filter Topology

namespace Topimatic.LambdaPractised

open Topimatic.ClauseC Topimatic.AlmostAllAlign

variable {ι : Type*}

/-- At fixed width, `1 < k_S(c)` once `c` is large enough. -/
theorem k_ge_one_eventually (Z : Spectrum ι) (hEF : ExplicitFormula Z) {S : ℝ} (hS : 0 < S) :
    ∀ᶠ c in atTop, 1 < k Z.γ S c := by
  have hκ : (1 : ℝ) ≤ 1 := le_rfl
  have he := erfcR_lt_one hκ
  have hsp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hlim : Tendsto (fun c : ℝ => (1 - erfcR 1) * Real.log c) atTop atTop :=
    Tendsto.const_mul_atTop (by linarith) Real.tendsto_log_atTop
  filter_upwards [hlim.eventually_gt_atTop
      (KFine 1 S + 2 * primeB S + 2 * Real.sqrt Real.pi / S),
    eventually_ge_atTop (2 * (1 * S) + 2)] with c hbig hc
  have hD := Dgap_fine_ge hκ hS hc
  have hW : S / (2 * Real.sqrt Real.pi) * (Fine.fine aPsi (erfcR 1) (c - 1 * S) - 2 * primeB S)
      - 2 * Real.exp ((1 / 4 - c ^ 2) / S ^ 2) ≤ k Z.γ S c :=
    Fine.theorem_W_fine Z hEF binetBound hS one_pos (by linarith)
  have hq : 0 < S / (2 * Real.sqrt Real.pi) := by positivity
  have e : Dgap (fineA 1) S c = Fine.fine aPsi (erfcR 1) (c - 1 * S)
      - 4 * Real.sqrt Real.pi / S * Real.exp ((1 / 4 - c ^ 2) / S ^ 2) := rfl
  have h4 : S / (2 * Real.sqrt Real.pi) * (4 * Real.sqrt Real.pi / S) = 2 := by
    field_simp
    norm_num
  have h1 : S / (2 * Real.sqrt Real.pi) * (2 * Real.sqrt Real.pi / S) = 1 := by
    field_simp
  have hpos : 2 * Real.sqrt Real.pi / S < Dgap (fineA 1) S c - 2 * primeB S := by linarith
  have hprod := mul_lt_mul_of_pos_left hpos hq
  rw [h1, e] at hprod
  have hexpand : S / (2 * Real.sqrt Real.pi) * (Fine.fine aPsi (erfcR 1) (c - 1 * S)
        - 4 * Real.sqrt Real.pi / S * Real.exp ((1 / 4 - c ^ 2) / S ^ 2) - 2 * primeB S)
      = S / (2 * Real.sqrt Real.pi) * (Fine.fine aPsi (erfcR 1) (c - 1 * S) - 2 * primeB S)
        - (S / (2 * Real.sqrt Real.pi) * (4 * Real.sqrt Real.pi / S))
          * Real.exp ((1 / 4 - c ^ 2) / S ^ 2) := by ring
  rw [hexpand, h4] at hprod
  linarith

/-- **Above `Λ_R`, a uniform margin.** -/
theorem margin_of_gt (Z : Spectrum ι) {S : ℝ} (hS : LambdaR Z.γ < S) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ c, μ ≤ k Z.γ S c := by
  have hEF := HandChain.explicitFormula_all Z
  have h0 : 0 ≤ LambdaR Z.γ := Real.sInf_nonneg fun S hS => hS.1.le
  have hS0 : 0 < S := lt_of_le_of_lt h0 hS
  -- an intermediate, admissible width
  set S' := (LambdaR Z.γ + S) / 2 with hS'
  have hS'lt : S' < S := by rw [hS']; linarith
  have hS'gt : LambdaR Z.γ < S' := by rw [hS']; linarith
  have hS'0 : 0 < S' := lt_of_le_of_lt h0 hS'gt
  have hadm := EmergenceBound.admissible_of_gt Z (AdmissibleWidth.admissible_nonempty Z) hS'gt
  have hstrict := EmergenceStrict.propagation_strict Z hEF hS'0 hS'lt hadm
  -- far out: theorem W
  obtain ⟨C, hC⟩ := eventually_atTop.mp (k_ge_one_eventually Z hEF hS0)
  set R := max C 0 with hR
  -- on the compact set: the minimum is attained
  have hcont := (KContinuity.continuous_k Z hS0).continuousOn (s := Set.Icc (-R) R)
  obtain ⟨c₀, -, hmin⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (by have : 0 ≤ R := le_max_right _ _; linarith)) hcont
  refine ⟨min (k Z.γ S c₀) 1, lt_min (hstrict c₀) one_pos, fun c => ?_⟩
  by_cases hc : |c| ≤ R
  · exact (min_le_left _ _).trans (hmin (Set.mem_Icc.mpr (abs_le.mp hc)))
  · have hlt : R < |c| := not_le.mp hc
    have h1 : 1 < k Z.γ S |c| := hC |c| ((le_max_left _ _).trans hlt.le)
    have : k Z.γ S |c| = k Z.γ S c := by
      rcases abs_cases c with ⟨e, -⟩ | ⟨e, -⟩
      · rw [e]
      · rw [e, EmergenceBound.k_even Z hEF hS0]
    rw [this] at h1
    exact (min_le_right _ _).trans h1.le

/-- **Below `Λ_R`, a negative rational centre.** -/
theorem neg_rational_of_lt (Z : Spectrum ι) {S : ℝ} (hS : 0 < S) (hlt : S < LambdaR Z.γ) :
    ∃ q : ℚ, k Z.γ S (q : ℝ) < 0 := by
  have hex : ∃ c, k Z.γ S c < 0 := by
    by_contra hno
    exact absurd (EmergenceBound.lambdaR_le hS fun c => not_lt.mp fun h => hno ⟨c, h⟩)
      (not_le.mpr hlt)
  obtain ⟨c, hc⟩ := hex
  have hopen : IsOpen {x : ℝ | k Z.γ S x < 0} :=
    isOpen_lt (KContinuity.continuous_k Z hS) continuous_const
  obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open hopen ⟨c, hc⟩
  exact ⟨q, hq⟩


/-- **RH: a margin at every width.** -/
theorem rh_iff_margins (Z : Spectrum ι) :
    RiemannHypothesis ↔ ∀ S : ℝ, 0 < S → ∃ μ : ℝ, 0 < μ ∧ ∀ c, μ ≤ k Z.γ S c := by
  rw [← AdmissibleWidth.lambdaR_eq_zero_iff_RH Z]
  have h0 : 0 ≤ LambdaR Z.γ := Real.sInf_nonneg fun S hS => hS.1.le
  constructor
  · intro h S hS
    exact margin_of_gt Z (by rw [h]; exact hS)
  · intro h
    apply le_antisymm _ h0
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨μ, hμ, hk⟩ := h ε hε
    have := EmergenceBound.lambdaR_le (γ := Z.γ) hε fun c => hμ.le.trans (hk c)
    linarith

/-- **The finite certificate.** -/
theorem finite_certificate (Z : Spectrum ι) {S : ℝ} (hS : 0 < S) :
    ∃ C L : ℝ, 0 ≤ C ∧ 0 ≤ L ∧
      (∀ (F : Finset ℝ) (μ η : ℝ), L * η < μ →
        (∀ c, |c| ≤ C → ∃ q ∈ F, |q| ≤ C ∧ |c - q| ≤ η) → (∀ q ∈ F, μ ≤ k Z.γ S q) →
          (∀ c, min (μ - L * η) 1 ≤ k Z.γ S c) ∧ LambdaR Z.γ ≤ S) ∧
      (LambdaR Z.γ < S → ∃ (F : Finset ℝ) (μ η : ℝ), L * η < μ ∧
        (∀ c, |c| ≤ C → ∃ q ∈ F, |q| ≤ C ∧ |c - q| ≤ η) ∧ ∀ q ∈ F, μ ≤ k Z.γ S q) := by
  have hEF := HandChain.explicitFormula_all Z
  obtain ⟨C₀, hC₀⟩ := eventually_atTop.mp (k_ge_one_eventually Z hEF hS)
  set C := max C₀ 0 with hC
  have hCnn : 0 ≤ C := le_max_right _ _
  obtain ⟨L, hL, hlip⟩ := LipschitzK.lipschitz_k Z hS C
  have hfar : ∀ c, ¬ |c| ≤ C → 1 < k Z.γ S c := by
    intro c hc
    have hlt : C < |c| := not_le.mp hc
    have h1 : 1 < k Z.γ S |c| := hC₀ |c| ((le_max_left _ _).trans hlt.le)
    rcases abs_cases c with ⟨e, -⟩ | ⟨e, -⟩
    · rwa [e] at h1
    · rwa [e, EmergenceBound.k_even Z hEF hS] at h1
  refine ⟨C, L, hCnn, hL, ?_, ?_⟩
  · intro F μ η hlt hnet hval
    have hall : ∀ c, min (μ - L * η) 1 ≤ k Z.γ S c := by
      intro c
      by_cases hc : |c| ≤ C
      · obtain ⟨q, hq, hqC, hcq⟩ := hnet c hc
        have h1 := hlip c q hc hqC
        have h2 : L * |c - q| ≤ L * η := mul_le_mul_of_nonneg_left hcq hL
        have h3 := (abs_le.mp h1).1
        have h4 := hval q hq
        exact (min_le_left _ _).trans (by linarith)
      · exact (min_le_right _ _).trans (hfar c hc).le
    refine ⟨hall, EmergenceBound.lambdaR_le hS fun c => ?_⟩
    exact (le_min (by linarith) zero_le_one).trans (hall c)
  · intro hlt
    obtain ⟨μ, hμ, hk⟩ := margin_of_gt Z hlt
    have hη : 0 < μ / (2 * (L + 1)) := by positivity
    obtain ⟨t, hts, htfin, hcov⟩ :=
      (isCompact_Icc (a := -C) (b := C)).finite_cover_balls hη
    refine ⟨htfin.toFinset, μ, μ / (2 * (L + 1)), ?_, ?_, fun q _ => hk q⟩
    · have : L * (μ / (2 * (L + 1))) = μ * (L / (2 * (L + 1))) := by ring
      rw [this]
      have h1 : L / (2 * (L + 1)) < 1 := by
        rw [div_lt_one (by positivity)]; linarith
      nlinarith
    · intro c hc
      have hmem : c ∈ Set.Icc (-C) C := Set.mem_Icc.mpr (abs_le.mp hc)
      obtain ⟨q, hq, hcq⟩ := Set.mem_iUnion₂.mp (hcov hmem)
      refine ⟨q, htfin.mem_toFinset.mpr hq, abs_le.mpr ⟨(hts hq).1, (hts hq).2⟩, ?_⟩
      have := Metric.mem_ball.mp hcq
      rw [Real.dist_eq] at this
      exact this.le

end Topimatic.LambdaPractised


