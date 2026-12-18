/- Principal attachment: T16; location: Proof.
Used by the 33 anchors: none; support of T16, imported by its link T16_47_Link (not a proved step of the path). -/
import Proof.«2_Emergence».T16_08_ZeroGap

/-!
# The slope of the Riemann–Siegel `ϑ` (T5)

`rsTheta′(t) = ½ Re ψ(¼ + it/2) − ½ log π`. `Re ψ(¼ + iy)` grows in `y` (`binetG_mono`) and lies under
`½ log(1/16 + y²) + 1/(2y)` (`binetG_upper`). So on `[u, v] ⊂ (0, b]`,
`ϑ(v) − ϑ(u) ≤ π·D(b)·(v − u)` with `D(b) = (½ log(1/16 + b²/4) + 1/b − log π)/(2π)`, about
`(1/2π) log(b/2π)`. This is the slope hypothesis `hϑ` of `trudgianCount_of_S`, proved for `rsTheta`.
No `sorry`, no `axiom`.
-/

open Real

namespace Topimatic.ThetaSlope

open Topimatic Topimatic.ThetaGap Topimatic.ClauseC Topimatic.EmergenceLink

/-- The slope `D(b) = (½ log(1/16 + b²/4) + 1/b − log π)/(2π)`. -/
noncomputable def slopeD (b : ℝ) : ℝ :=
  (Real.log (1 / 16 + b ^ 2 / 4) / 2 + 1 / b - Real.log Real.pi) / (2 * Real.pi)

lemma pi_mul_slopeD (b : ℝ) :
    Real.pi * slopeD b = (Real.log (1 / 16 + b ^ 2 / 4) / 2 + 1 / b - Real.log Real.pi) / 2 := by
  have hπ := Real.pi_pos
  rw [slopeD, mul_div_assoc', show 2 * Real.pi = Real.pi * 2 by ring,
    mul_div_mul_left _ _ hπ.ne']

/-- The derivative of `rsTheta` on `[0, b]` lies under `π·D(b)`. -/
lemma deriv_le {t b : ℝ} (ht0 : 0 ≤ t) (htb : t ≤ b) (hb : 1 / 2 ≤ b) :
    binetG (t / 2) / 2 - Real.log Real.pi / 2 ≤ Real.pi * slopeD b := by
  have hmono : binetG (t / 2) ≤ binetG (b / 2) :=
    binetG_mono (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (by linarith)) (by linarith)
  have hup := binetG_upper (y := b / 2) (by linarith)
  have e1 : au 0 ^ 2 + (b / 2) ^ 2 = 1 / 16 + b ^ 2 / 4 := by
    rw [show au 0 = 1 / 4 by simp [au]]; ring
  have e2 : 1 / (2 * (b / 2)) = 1 / b := by rw [show 2 * (b / 2) = b by ring]
  rw [e1, e2] at hup
  rw [pi_mul_slopeD]
  linarith

/-- **The slope of `ϑ`.** The hypothesis `hϑ` of `trudgianCount_of_S`, for the Riemann–Siegel `ϑ`. -/
theorem rsTheta_slope {a b ε₀ : ℝ} (ha0 : ε₀ < a) (hb : 1 / 2 ≤ b) :
    ∀ u v, a - ε₀ ≤ u → u ≤ v → v ≤ b →
      rsTheta v - rsTheta u ≤ Real.pi * (slopeD b * (v - u)) := by
  intro u v hu huv hv
  have hd := fun t => rsTheta_hasDeriv t
  have key := (convex_Icc u v).image_sub_le_mul_sub_of_deriv_le (f := rsTheta)
    (C := Real.pi * slopeD b)
    (fun t _ => (hd t).continuousAt.continuousWithinAt)
    (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      rw [(hd t).deriv]
      have ht' := interior_subset ht
      exact deriv_le (by linarith [ht'.1]) (by linarith [ht'.2]) hb)
    u ⟨le_rfl, huv⟩ v ⟨huv, le_rfl⟩ huv
  rw [← mul_assoc]
  exact key

/-- `D(b) ≥ 0` for `b ≥ 2π`. -/
lemma slopeD_nonneg {b : ℝ} (hb : 2 * Real.pi ≤ b) : 0 ≤ slopeD b := by
  have hπ := Real.pi_pos
  have hb0 : 0 < b := by linarith
  have h1 : Real.log (Real.pi ^ 2) ≤ Real.log (1 / 16 + b ^ 2 / 4) :=
    Real.log_le_log (by positivity) (by nlinarith)
  rw [Real.log_pow] at h1
  push_cast at h1
  have h2 : 0 ≤ 1 / b := by positivity
  unfold slopeD
  apply div_nonneg _ (by positivity)
  linarith

end Topimatic.ThetaSlope

