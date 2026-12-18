/- Principal attachment: T4; location: Proof.
Used by the 33 anchors: none (Corollary N′, class (B), at the asymptotic index of Theorem W). -/
import Proof.«5_The_P_cycle».«51_Barrier_for_upper_bounds».T04_09_ExactNotch

/-! # Class (B) at the asymptotic index `asymB_S0`

* `asymB_lower`: for `c` large, positivity of the bound of Theorem W at a width `S ≤ 1` forces
  `S ≥ (1 − ε)/(2√(log log c))`.
* `asymB_index`: `asymB_S0 κ c · 2√(log log c) → 1` for `κ ≥ 1` (prime number theorem).
* `classB_floor_asymB`: the barrier of class (B) holds at the width `2δ asymB_S0 κ c`.
No `sorry`, no `axiom`. -/

open Filter Topology

namespace Topimatic

/-- **The index is at least `(1 − ε)/(2√(log log c))`** (Proposition N, first claim, via
`propN_thmW_bracket`): positivity of the bound at a width `S ≤ 1` forces it. -/
theorem asymB_lower (hP : PrimeNumberTheorem) {κ : ℝ} (hκ : 1 ≤ κ) (ε : ℝ) (hε : 0 < ε) :
    ∃ c₀ : ℝ, ∀ c, c₀ ≤ c → ∀ S, 0 < S → S ≤ 1 → 0 < asymB_bracket κ S c →
      (1 - ε) / (2 * Real.sqrt (Real.log (Real.log c))) ≤ S := by
  obtain ⟨c₀, hc₀⟩ := propN_thmW_bracket hP ε hε
  refine ⟨max c₀ (κ + 1), fun c hc S hS hS1 hbr => ?_⟩
  have hcκ1 : κ + 1 ≤ c := le_trans (le_max_right _ _) hc
  have hκS : κ * S ≤ κ := by nlinarith
  have hcκ : 0 < c - κ * S := by linarith
  have hE : 0 ≤ 2 / (c - κ * S) + epsK κ S c :=
    add_nonneg (div_nonneg (by norm_num) hcκ.le) (asymB_epsK_nonneg (by linarith) hS.le (by linarith))
  refine hc₀ c (le_trans (le_max_left _ _) hc) S κ (2 / (c - κ * S) + epsK κ S c) hS (by linarith)
    hcκ hE ?_
  unfold asymB_bracket at hbr
  have hpole : 0 ≤ 2 * Real.exp ((1 / 4 - c ^ 2) / S ^ 2) := by positivity
  have hq : 0 ≤ S / (2 * Real.sqrt Real.pi) := div_nonneg hS.le (by positivity)
  have hX : 0 < Real.log ((c - κ * S) / (2 * Real.pi)) - 2 * primeB S - 2 / (c - κ * S)
      - epsK κ S c := by
    by_contra hneg
    have := mul_le_mul_of_nonneg_left (not_lt.mp hneg) hq
    rw [mul_zero] at this
    linarith
  linarith

/-- **Proposition N with Theorem W: the equivalent of the index.** Under the prime number
theorem, for every `κ ≥ 1`, `S₀(c) ~ 1/(2√(log log c))`, i.e.
`S₀(c) · 2√(log log c) → 1` as `c → ∞`. -/
theorem asymB_index (hP : PrimeNumberTheorem) {κ : ℝ} (hκ : 1 ≤ κ) :
    Tendsto (fun c => asymB_S0 κ c * (2 * Real.sqrt (Real.log (Real.log c)))) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨c₁, hc₁⟩ := asymB_upper hP hκ (δ / 2) (by positivity)
  obtain ⟨c₂, hc₂⟩ := asymB_lower hP hκ (δ / 2) (by positivity)
  refine ⟨max (max c₁ c₂) (Real.exp (Real.exp 1)), fun c hc => ?_⟩
  obtain ⟨hpos, hle1, hbr⟩ := hc₁ c (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc)
  have hlow := hc₂ c (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc)
  have hce : Real.exp (Real.exp 1) ≤ c := le_trans (le_max_right _ _) hc
  have hc0 : 0 < c := lt_of_lt_of_le (Real.exp_pos _) hce
  have hlc : Real.exp 1 ≤ Real.log c := by rw [Real.le_log_iff_exp_le hc0]; exact hce
  have hlc0 : 0 < Real.log c := lt_of_lt_of_le (Real.exp_pos _) hlc
  have hℓ1 : 1 ≤ Real.log (Real.log c) := by rw [Real.le_log_iff_exp_le hlc0]; exact hlc
  have hsq1 : 1 ≤ Real.sqrt (Real.log (Real.log c)) := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hℓ1
  obtain ⟨q, hq⟩ : ∃ q, q = 2 * Real.sqrt (Real.log (Real.log c)) := ⟨_, rfl⟩
  rw [← hq] at hpos hle1 hbr hlow ⊢
  have hq2 : 2 ≤ q := by rw [hq]; linarith
  have hq0 : 0 < q := by linarith
  have hmem : (1 + δ / 2) / q ∈
      {S : ℝ | 0 < S ∧ ∀ S' ∈ Set.Icc S 1, 0 < asymB_bracket κ S' c} := ⟨hpos, hbr⟩
  have hbdd : BddBelow {S : ℝ | 0 < S ∧ ∀ S' ∈ Set.Icc S 1, 0 < asymB_bracket κ S' c} :=
    ⟨0, fun S hS => hS.1.le⟩
  have hup : asymB_S0 κ c ≤ (1 + δ / 2) / q := csInf_le hbdd hmem
  have hlo : (1 - δ / 2) / q ≤ asymB_S0 κ c := by
    apply le_csInf ⟨_, hmem⟩
    intro S hS
    by_cases hS1 : S ≤ 1
    · exact hlow S hS.1 hS1 (hS.2 S ⟨le_rfl, hS1⟩)
    · have : (1 - δ / 2) / q ≤ 1 := by
        rw [div_le_one hq0]; linarith
      linarith [not_le.mp hS1]
  have h1 : asymB_S0 κ c * q ≤ 1 + δ / 2 := by
    have := mul_le_mul_of_nonneg_right hup hq0.le
    rwa [div_mul_cancel₀ _ hq0.ne'] at this
  have h2 : 1 - δ / 2 ≤ asymB_S0 κ c * q := by
    have := mul_le_mul_of_nonneg_right hlo hq0.le
    rwa [div_mul_cancel₀ _ hq0.ne'] at this
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

namespace NPrimeExact

/-- **Class (B), at the asymptotic index of Theorem W.** For `κ ≥ 1` and `0 < δ < ½`, for `c`
large, no criterion of the shape of Theorem W fed by a bound `β` of the prime sum uniform in the
centre holds at the width `2δ asymB_S0 κ c` (prime number theorem). -/
theorem classB_floor_asymB (hP : PrimeNumberTheorem) {κ : ℝ} (hκ : 1 ≤ κ) {δ : ℝ} (hδ : 0 < δ)
    (hδ2 : δ < 1 / 2) :
    ∃ c₀ : ℝ, ∀ (β : ℝ → ℝ) (H : ℝ), (∀ S : ℝ, 0 < S → ∀ c, H ≤ c → primeSum S c ≤ β S) →
      ∀ c : ℝ, c₀ ≤ c → ∀ c' E : ℝ, 0 < c' → c' ≤ c → 0 ≤ E →
        ¬ (0 ≤ Real.log (c' / (2 * Real.pi)) - 2 * β (2 * δ * asymB_S0 κ c) - E) := by
  obtain ⟨hη, hδη⟩ := eta_of_delta hδ hδ2
  have hev := (asymB_index hP hκ).eventually
    (Ioo_mem_nhds (show (0 : ℝ) < 1 by norm_num) (show (1 : ℝ) < 1 + (1 - 2 * δ) / (4 * δ) by linarith))
  obtain ⟨c₁, hc₁⟩ := eventually_atTop.mp hev
  refine NPrime.classB_floor hP hδ hδη (c₁ := max c₁ 3) fun c hc => ?_
  obtain ⟨h0, h1⟩ := hc₁ c (le_trans (le_max_left _ _) hc)
  have hr := NPrime.sqrt_loglog_pos (le_trans (le_max_right _ _) hc)
  refine ⟨?_, h1.le⟩
  by_contra hle
  push Not at hle
  nlinarith [mul_nonneg (neg_nonneg.mpr hle) (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt (Real.log (Real.log c)))]


end NPrimeExact

end Topimatic
