/- Second Hand (cycle C, reception); edge served: A10 (soundness of a checked reading), with T15 for
the panels of Alicia's Hand.
Principal attachment: A10; location: Proof.
Used by the 33 anchors: none.
Box check, step 6: the exact image of a quadratic `r₁ u + r₂ u²` on `u ∈ [-1/2, 1/2]`. -/
import Mathlib

namespace Topimatic.BoxCheck

/-- The maximum of `r₁ u + r₂ u²` over `u ∈ [-1/2, 1/2]`. -/
noncomputable def qmax (r₁ r₂ : ℝ) : ℝ :=
  if 0 ≤ r₂ ∨ |r₂| ≤ |r₁| then |r₁| / 2 + r₂ / 4 else r₁ ^ 2 / (4 * |r₂|)

theorem quad_le_qmax {r₁ r₂ u : ℝ} (hu : u ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
    r₁ * u + r₂ * u ^ 2 ≤ qmax r₁ r₂ := by
  obtain ⟨hlo, hhi⟩ := hu
  have hu2 : u ^ 2 ≤ 1 / 4 := by nlinarith
  have hau : |u| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h1 : r₁ * u ≤ |r₁| * |u| := by
    calc r₁ * u ≤ |r₁ * u| := le_abs_self _
      _ = |r₁| * |u| := abs_mul _ _
  unfold qmax
  split_ifs with h
  · rcases h with h | h
    · -- convex: the maximum is at an end
      have : r₂ * u ^ 2 ≤ r₂ / 4 := by nlinarith
      nlinarith [abs_nonneg r₁]
    · -- concave with the vertex outside: still at an end
      rcases le_total 0 r₂ with h2 | h2
      · have : r₂ * u ^ 2 ≤ r₂ / 4 := by nlinarith
        nlinarith [abs_nonneg r₁]
      · -- r₂ ≤ 0 and |r₂| ≤ |r₁|: f(u) ≤ |r₁||u| - |r₂| u² ≤ |r₁|/2 - |r₂|/4
        have ha2 : |r₂| = -r₂ := abs_of_nonpos h2
        have key : |r₁| * |u| + r₂ * u ^ 2 ≤ |r₁| / 2 + r₂ / 4 := by
          have hsq : u ^ 2 = |u| ^ 2 := (sq_abs u).symm
          rw [hsq]
          have k1 : 0 ≤ 1 / 2 - |u| := by linarith
          have k2 : |r₂| * (1 / 2 + |u|) ≤ |r₁| := by nlinarith [abs_nonneg r₂, abs_nonneg u]
          have k3 := mul_nonneg k1 (sub_nonneg.2 k2)
          have hr : r₂ = -|r₂| := by rw [ha2]; ring
          rw [hr]
          nlinarith [k3]
        linarith
  · -- concave with the vertex inside: the maximum is at the vertex
    push Not at h
    obtain ⟨h2, h12⟩ := h
    have hr2 : 0 < |r₂| := lt_of_le_of_lt (abs_nonneg _) h12
    have ha2 : |r₂| = -r₂ := abs_of_neg h2
    rw [le_div_iff₀ (by positivity)]
    have hsq : 0 ≤ (2 * |r₂| * u - r₁) ^ 2 := sq_nonneg _
    rw [ha2] at hsq ⊢
    nlinarith [hsq]

end Topimatic.BoxCheck
