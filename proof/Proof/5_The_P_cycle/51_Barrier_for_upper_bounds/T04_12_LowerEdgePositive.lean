/- Principal attachment: T4; location: Proof.
Used by the 33 anchors: none (Lemma W′: the lower edge S_min(c) of the domain is strictly positive). -/
import Proof.«5_The_P_cycle».«51_Barrier_for_upper_bounds».T04_06_MonotonicityDomain

/-! # Lemma W′: the lower edge of the domain is strictly positive

For `κ > 0`, `e < 1` and `c > 0`, there is `s > 0` such that no width `S < s` lies in the domain
`D(c)` of Lemma W′: at `S = 0` the gain vanishes while the loss is `(1 − e)κ(1/c + 1/c²) > 0`, and
both are continuous there; for `S ≤ 0` the gain is not positive. Hence `D(c) ⊂ [s, ∞)` and
`S_min(c) ≥ s > 0`. No `sorry`, no `axiom`. -/

open Filter Topology

namespace Topimatic.EmergenceWDomain

/-- **Lemma W′, the lower edge.** -/
theorem lower_edge_pos {κ e c : ℝ} (hκ : 0 < κ) (he : e < 1) (hc : 0 < c) :
    ∃ s > 0, ∀ S, S < s → ¬ WDom κ e c S := by
  have hl0 : gain 0 < loss κ e c 0 := by
    have hg : gain 0 = 0 := by simp [gain]
    rw [hg]
    unfold loss
    simp only [mul_zero, sub_zero]
    have : 0 < 1 / c + 1 / c ^ 2 := by positivity
    exact mul_pos (mul_pos (by linarith) hκ) this
  have hgc : Continuous gain := by unfold gain; fun_prop
  have hlc : ContinuousAt (loss κ e c) 0 := by
    unfold loss
    have hx : c - κ * 0 ≠ 0 := by simpa using hc.ne'
    have hx2 : (c - κ * 0) ^ 2 ≠ 0 := pow_ne_zero 2 hx
    fun_prop (disch := assumption)
  have hev : ∀ᶠ S in 𝓝 (0 : ℝ), gain S < loss κ e c S :=
    hgc.continuousAt.eventually_lt hlc hl0
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨ε, hε, fun S hS hdom => ?_⟩
  obtain ⟨hx, hlt⟩ := hdom
  by_cases hS0 : S ≤ 0
  · have hg : gain S ≤ 0 := by
      unfold gain
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hS0 (by positivity))
        (Real.exp_pos _).le
    have hl : 0 ≤ loss κ e c S := by
      unfold loss
      have h1 : 0 ≤ 1 / (c - κ * S) := (one_div_pos.mpr hx).le
      have h2 : 0 ≤ 1 / (c - κ * S) ^ 2 := by positivity
      exact mul_nonneg (mul_nonneg (by linarith) hκ.le) (add_nonneg h1 h2)
    linarith
  · push Not at hS0
    have hd : dist S 0 < ε := by rw [Real.dist_eq, sub_zero, abs_of_pos hS0]; exact hS
    linarith [hball hd]


end Topimatic.EmergenceWDomain
