/- Principal attachment: T1; location: Proof.
Used by the 33 anchors: none; support of T1, imported by its link T01_16_Link (not a proved step of the path). -/
import Proof.«1_Framework».T01_10_Equivalences

/-!
# FalseWorldBand: the false world at every off-line distance δ > 0

`HandChain.false_world` exhibits the pair `x₁ ± iδ` with `δ = 1`. This module gives the same
conclusions for every `δ > 0`, in particular for `0 < δ < ½`, inside the critical strip.
The count is blind (`∫ k = 2S√π`), the notches are monotone, a translate at the Thumb is negative,
and the Hand is open at some notch. (The product–heat identity of `false_world` is the real identity
`productHeat_width`, which involves no `γ`; it is not repeated here.)
-/

open Topimatic

namespace Topimatic.FalseWorldBand

theorem false_world_delta {δ : ℝ} (hδ : 0 < δ) :
    ¬ Pure (HandChain.falseWorld 0 δ) ∧
      (∀ S : ℝ, 0 < S → ∫ c : ℝ, k (HandChain.falseWorld 0 δ) S c = 2 * (S * Real.sqrt Real.pi)) ∧
      (∀ (S₀ : ℝ → ℝ), (∀ c, 0 ≤ S₀ c) → ∀ H d d' : ℝ, d ≤ d' →
        HandClosedAt (HandChain.falseWorld 0 δ) S₀ H d → HandClosedAt (HandChain.falseWorld 0 δ) S₀ H d') ∧
      (∃ S c : ℝ, 0 < S ∧ k (HandChain.falseWorld 0 δ) S c < 0) ∧
      (∀ S₀ : ℝ → ℝ, (∀ c, 0 < S₀ c) → ∀ H : ℝ, ∃ d' : ℝ, 0 < d' ∧
        ¬ HandClosedAt (HandChain.falseWorld 0 δ) S₀ H d') := by
  refine ⟨HandChain.falseWorld_not_pure hδ.ne', fun S hS => HandChain.falseWorld_count_blind 0 δ hS,
    fun S₀ hS₀ H d d' h hc => HalfNotch.handClosed_mono _ hS₀ H h hc, ?_, ?_⟩
  · refine ⟨Real.sqrt (2 * 1 * δ / Real.pi), 0 - 1, Real.sqrt_pos.mpr (by positivity), ?_⟩
    exact HandChain.falseWorld_thumb (x₁ := 0) hδ one_pos (Real.sqrt_pos.mpr (by positivity))
      (by rw [Real.sq_sqrt (by positivity)])
  · intro S₀ hS₀ H
    set t := max H 1 with ht_def
    have ht : 0 < t := lt_of_lt_of_le one_pos (le_max_right _ _)
    set S := Real.sqrt (2 * t * δ / Real.pi) with hS_def
    have hS : 0 < S := Real.sqrt_pos.mpr (by positivity)
    have hneg := HandChain.falseWorld_thumb (x₁ := 0) hδ ht hS (by rw [hS_def, Real.sq_sqrt (by positivity)])
    have hc : |(0 : ℝ) - t| = t := by rw [zero_sub, abs_neg, abs_of_pos ht]
    have hS₀t := hS₀ t
    refine ⟨S / (2 * S₀ t), by positivity, fun hclosed => ?_⟩
    have hH : H ≤ |(0 : ℝ) - t| := by rw [hc]; exact le_max_left _ _
    have hw : 2 * (S / (2 * S₀ t)) * S₀ |(0 : ℝ) - t| ≤ S := by
      rw [hc]; apply le_of_eq; field_simp
    exact absurd (hclosed _ hH S hw) (not_le.mpr hneg)


end Topimatic.FalseWorldBand

