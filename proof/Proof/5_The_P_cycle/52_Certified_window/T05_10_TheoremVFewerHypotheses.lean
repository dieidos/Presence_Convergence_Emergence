/- Principal attachment: T5; location: Proof.
Used by the 33 anchors: none (Theorem V of T5 with `LowZeros` and `ThetaIncrement` discharged). -/
import Proof.«5_The_P_cycle».«52_Certified_window».T05_06_PublishedHypotheses

/-! # Theorem V with fewer named hypotheses

`TrudgianWindow.thmQV_theoremV_rs` (Theorem V) takes `LowZeros`, `ThetaIncrement` and `hGt` as
hypotheses. At `t_G = 28`, `G = trudG` and `γ₁ = 62` the three are theorems:
`LambdaHyp.lowZeros_of_gap`, `thetaIncrement_rs` and `LambdaHyp.trudG_28_le`. `theoremV_noLow` is
Theorem V with these three removed, as `WindowHyp.pos_at_SW_noLow` does for Corollary Λ.

Left: `PlattTrudgian`, `TrudgianS`, and the numerical arguments `hstart`, `hG₁`, `hd₁`, `hμs`.
No `sorry`, no `axiom`. -/

open Set
open Topimatic Topimatic.Fine Topimatic.EmergenceBound Topimatic.EmergenceWPrime
  Topimatic.EmergenceAlign Topimatic.ThetaGap Topimatic.ThetaSlope Topimatic.TrudgianWindow

noncomputable section

namespace Topimatic.WindowHyp

variable {ι : Type*}

/-- **Theorem V without `LowZeros`, `ThetaIncrement` or `hGt`** (`γ₁ = 62`, `t_G = 28`, `G = trudG`):
`TrudgianWindow.thmQV_theoremV_rs` with `hlow` given by `LambdaHyp.lowZeros_of_gap`, `hGt` by
`LambdaHyp.trudG_28_le` and `hθ` by `thetaIncrement_rs`. Left: `PlattTrudgian`, `TrudgianS`, and the
numerical arguments `hstart`, `hG₁`, `hd₁`, `hμs`. -/
theorem theoremV_noLow (Z : Spectrum ι) {H σ d₁ G₁ μs : ℝ} (hH : 2 * Real.pi ≤ H)
    (hPT : PlattTrudgian Z H) (hTS : TrudgianS Z rsTheta trudE 28)
    (hstart : 28 ≤ H - d₁ - G₁ - 1) (hG₁ : trudG (H - d₁ - G₁ - 1) ≤ G₁)
    (hσ : 0 < σ) (hd₁0 : 0 ≤ d₁) (hμs0 : 0 ≤ μs)
    (hd₁ : thmQV_R nuTrudgian H d₁ 62 σ < 1)
    (hμs : thmQV_R nuTrudgian H μs (thmQV_Dmu G₁ μs) σ < 1)
    (c : ℝ) (hc : |c| ≤ H - μs) (S : ℝ) (hS : 0 < S) (hSσ : S ≤ σ) : 0 < k Z.γ S c := by
  have hG₁0 : 0 ≤ G₁ := (trudG_pos (lt_of_lt_of_le two_pi_lt hstart)).le.trans hG₁
  have hH0 : 0 ≤ H := by linarith [Real.pi_pos]
  have hν1' : ∀ j : ℕ, 1 ≤ nuTrudgian (H + j) := fun j =>
    nuTrudgian_ge_one (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
  have hν0 : ∀ j : ℕ, 0 ≤ nuTrudgian (H + j) := fun j => by linarith [hν1' j]
  have hRs := thmQV_R_summable nuTrudgian (μ := d₁) (D := 62) hσ hν0 (nuTrudgian_growth hH0)
  have h62 := (thmQV_R_terms nuTrudgian hσ hRs hν1' hd₁ 0).1
  simp only [Nat.cast_zero, add_zero] at h62
  have hd62 : 62 ≤ d₁ := by nlinarith
  exact TrudgianWindow.thmQV_theoremV_rs Z hH hPT hTS le_rfl (by linarith) (thetaIncrement_rs H)
    (fun T hT => (trudG_pos (lt_of_lt_of_le two_pi_lt hT)).le) (trudG_antitone two_pi_lt)
    (by norm_num) (by linarith [LambdaHyp.trudG_28_le])
    (LambdaHyp.lowZeros_of_gap Z hTS (by linarith) le_rfl) hstart hG₁ hσ (by norm_num) hd₁0 hμs0
    hd₁ hμs c hc S hS hSσ

end Topimatic.WindowHyp

