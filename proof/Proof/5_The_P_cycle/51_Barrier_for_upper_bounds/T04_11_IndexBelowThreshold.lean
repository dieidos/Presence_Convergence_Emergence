/- Principal attachment: T4; location: Proof.
Used by the 33 anchors: none (Proposition 5.1.a: S₀⁰(c) < S₀(c); the limit 4(1 − erfc κ) is never 4
and tends to 4). -/
import Proof.«5_The_P_cycle».«51_Barrier_for_upper_bounds».T04_08_WidthSign

/-! # Proposition 5.1.a: the root without the pole term, and the limit `4(1 − erfc κ)`

* `S0zero_lt_S0W`: for `c ≥ 10³`, the bracket of Theorem W without the pole term has a unique root
  `S₀⁰(c)` in `[1/log c, 6]`, and `S₀⁰(c) < S₀(c)` (at `κ = 6`, the setting of `S0W`).
* `erfcR_pos`, `erfcR_tendsto_zero`, `four_one_sub_erfc`: `erfc κ > 0` and `erfc κ → 0`, so the
  limit `4(1 − erfc κ)` of `index_limit` is never `4` and tends to `4` as `κ → ∞`.
No `sorry`, no `axiom`. -/

open Filter Topology MeasureTheory

namespace Topimatic.SignW

open Topimatic.Fine Topimatic.EmergenceBound Topimatic.EmergenceWPrime Topimatic.EmergenceWSmall

/-- **Proposition 5.1.a (i), the comparison.** The root `S₀⁰(c)` of the bracket without the pole
term exists in `[1/log c, 6]` strictly below `S₀(c)`, and is the only such root there. -/
theorem S0zero_lt_S0W {c : ℝ} (hc : 1000 ≤ c) :
    ∃! S, S ∈ Set.Icc (1 / Real.log c) 6 ∧ Phi aPsi (erfcB 6) c S = 0 ∧ S < S0W c := by
  have hL : 0 < Real.log c := by linarith [six_lt_log hc]
  obtain ⟨hmem, hW⟩ := S0W_spec hc
  have hneg : Phi aPsi (erfcB 6) c (1 / Real.log c) < 0 :=
    Phi_neg_small binet_aPsi_nonneg (erfcB_nonneg 6) hc (inv_log_pos hc)
      (le_of_eq (by rw [one_div, inv_mul_cancel₀ hL.ne']))
  have heta := etaW_pos hc
  have hcont : ContinuousOn (Phi aPsi (erfcB 6) c) (Set.Icc (1 / Real.log c) (S0W c)) :=
    (Phi_continuousOn_Icc (a := aPsi) (e := erfcB 6) hc (inv_log_pos hc)).mono
      (Set.Icc_subset_Icc le_rfl hmem.2)
  obtain ⟨S, hS, hS0⟩ := intermediate_value_Icc hmem.1 hcont
    (show (0 : ℝ) ∈ Set.Icc (Phi aPsi (erfcB 6) c (1 / Real.log c)) (Phi aPsi (erfcB 6) c (S0W c))
      from ⟨hneg.le, by rw [hW]; exact heta.le⟩)
  have hSmem : S ∈ Set.Icc (1 / Real.log c) 6 := ⟨hS.1, hS.2.trans hmem.2⟩
  have hlt : S < S0W c := by
    refine lt_of_le_of_ne hS.2 ?_
    intro h
    rw [h, hW] at hS0
    linarith
  refine ⟨S, ⟨hSmem, hS0, hlt⟩, ?_⟩
  rintro S' ⟨hS', hS'0, _⟩
  exact (Phi_strictMonoOn_inv_log hc).injOn hS' hSmem (hS'0.trans hS0.symm)

/-- `erfc κ ≤ e^{−κ²}/√π` for `κ ≥ 1`. -/
lemma erfcR_le_exp_neg_sq {κ : ℝ} (hκ : 1 ≤ κ) :
    erfcR κ ≤ Real.exp (-κ ^ 2) / Real.sqrt Real.pi := by
  have hint1 : IntegrableOn (fun t : ℝ => Real.exp (-t ^ 2)) (Set.Ioi κ) := by
    have := (integrable_exp_neg_mul_sq (b := 1) one_pos).integrableOn (s := Set.Ioi κ)
    simpa using this
  have hint2 : IntegrableOn (fun t : ℝ => t * Real.exp (-t ^ 2)) (Set.Ioi κ) := by
    have := (integrable_mul_exp_neg_mul_sq (b := 1) one_pos).integrableOn (s := Set.Ioi κ)
    simpa using this
  have hmono : ∫ t in Set.Ioi κ, Real.exp (-t ^ 2) ≤ ∫ t in Set.Ioi κ, t * Real.exp (-t ^ 2) :=
    setIntegral_mono_on hint1 hint2 measurableSet_Ioi (fun t ht => by
      have : 1 ≤ t := hκ.trans (le_of_lt ht)
      have := Real.exp_pos (-t ^ 2)
      nlinarith)
  rw [integral_Ioi_mul_exp_neg_sq] at hmono
  unfold erfcR
  calc 2 / Real.sqrt Real.pi * ∫ t in Set.Ioi κ, Real.exp (-t ^ 2)
      ≤ 2 / Real.sqrt Real.pi * (Real.exp (-κ ^ 2) / 2) := by gcongr
    _ = Real.exp (-κ ^ 2) / Real.sqrt Real.pi := by field_simp

/-- `erfc κ > 0`. -/
lemma erfcR_pos (κ : ℝ) : 0 < erfcR κ := by
  unfold erfcR
  haveI : NeZero (volume.restrict (Set.Ioi κ)) :=
    ⟨by rw [Ne, Measure.restrict_eq_zero, Real.volume_Ioi]; exact ENNReal.top_ne_zero⟩
  have hint : Integrable (fun t : ℝ => Real.exp (-t ^ 2)) (volume.restrict (Set.Ioi κ)) := by
    have := (integrable_exp_neg_mul_sq (b := 1) one_pos).integrableOn (s := Set.Ioi κ)
    simpa using this
  exact mul_pos (by positivity) (integral_exp_pos hint)

/-- `erfc κ → 0` as `κ → ∞`. -/
lemma erfcR_tendsto_zero : Tendsto erfcR atTop (𝓝 0) := by
  have hexp : Tendsto (fun κ : ℝ => Real.exp (-κ ^ 2) / Real.sqrt Real.pi) atTop (𝓝 0) := by
    have h1 : Tendsto (fun κ : ℝ => -κ ^ 2) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop two_ne_zero)
    simpa using (Real.tendsto_exp_atBot.comp h1).div_const (Real.sqrt Real.pi)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp
    (Eventually.of_forall fun κ => (erfcR_pos κ).le) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with κ hκ
  exact erfcR_le_exp_neg_sq hκ

/-- **Proposition 5.1.a (i), the limit.** `4(1 − erfc κ)` is never `4` and tends to `4` as
`κ → ∞`. -/
theorem four_one_sub_erfc :
    (∀ κ : ℝ, 4 * (1 - erfcB κ) ≠ 4) ∧ Tendsto (fun κ : ℝ => 4 * (1 - erfcB κ)) atTop (𝓝 4) := by
  refine ⟨fun κ h => ?_, ?_⟩
  · have := erfcR_pos κ
    rw [erfcR_eq_erfcB] at this
    linarith
  · have h := (erfcR_tendsto_zero.const_sub 1).const_mul 4
    simpa [erfcR_eq_erfcB] using h


end Topimatic.SignW
