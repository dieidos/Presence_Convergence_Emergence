/- Principal attachment: T5; location: Proof.
Used by the 33 anchors: none; support of T5, imported by its link T05_08_Link (not a proved step of the path). -/
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_05_ExclusionAndVoid
import Proof.«5_The_P_cycle».«52_Certified_window».T05_03_TrudgianCounts
import Proof.«2_Emergence».T16_04_StrictPropagation
import Proof.«5_The_P_cycle».«52_Certified_window».T05_02_PublishedInstances

/-!
# Theorem 5.2.c in one piece: the window for every width `S ≥ S*`

`HandClauses.window_of_certificate` gives `k_S(c) > 0` on `[H, H + L]` for the certified widths
`[S*, S_top]` only. Corollary Λ, in the form of `TrudgianWindow.lambdaR_le_S_W_rs`, has hypotheses that
give more than `Λ_R ≤ S_W`: at `S = S_W` they give `k_{S_W}(c) > 0` at every centre (Theorem V on
`|c| ≤ H − μ*`, the bracket beyond, `k` even), and strict propagation (`EmergenceStrict.propagation_strict`)
carries it to every `S > S_W`. If `S_W ≤ S_top`, the two ranges of widths cover `[S*, ∞[`.

At the published values, `S_W = 0.5384307013639258` and `S_top = 0.5384307013639287`, the top of the
chain of widths computed outside Lean: `S_W ≤ S_top`, no gap. The certificates stay hypotheses.

No `sorry`, no `axiom`.
-/

open Set
open Topimatic Topimatic.EmergenceBound Topimatic.ThetaGap

noncomputable section

namespace Topimatic.WindowFull

variable {ι : Type*}

/-- **The hypotheses of Corollary Λ at `S = S_W` give `k_{S_W} > 0` at every centre.** The hypotheses
are those of `TrudgianWindow.lambdaR_le_S_W_rs`. -/
theorem pos_at_SW (Z : Spectrum ι) (hEF : ExplicitFormula Z)
    {H SW κ γ₁ d₁ G₁ μs : ℝ} (hH : 2 * Real.pi ≤ H)
    (hPT : PlattTrudgian Z H)
    (hTS : TrudgianS Z rsTheta trudE 28)
    (hGt : trudG 28 / 2 ≤ γ₁) (hlow : LowZeros Z H γ₁ (28 + trudG 28 / 2))
    (hstart : 28 ≤ H - d₁ - G₁ - 1) (hG₁ : trudG (H - d₁ - G₁ - 1) ≤ G₁)
    (hSW : 0 < SW) (hγ₁ : 0 ≤ γ₁) (hd₁0 : 0 ≤ d₁) (hμs0 : 0 ≤ μs)
    (hd₁ : thmQV_R nuTrudgian H d₁ γ₁ SW < 1)
    (hμs : thmQV_R nuTrudgian H μs (thmQV_Dmu G₁ μs) SW < 1)
    (hκ : 1 ≤ κ) (hdom : 2 ≤ (H - μs) - κ * SW)
    (hbr : 0 < bracket SW κ (H - μs) - 2 * primeB SW) :
    ∀ c, 0 < k Z.γ SW c := by
  have hG0 : 0 < trudG (H - d₁ - G₁ - 1) := trudG_pos (lt_of_lt_of_le two_pi_lt hstart)
  have hH1 : (28 : ℝ) + 1 ≤ H := by linarith
  have hV : ∀ c, |c| ≤ H - μs → 0 < k Z.γ SW c := fun c hc =>
    TrudgianWindow.thmQV_theoremV_rs Z hH hPT hTS le_rfl hH1 (thetaIncrement_rs H)
      (fun T hT => (trudG_pos (lt_of_lt_of_le two_pi_lt hT)).le) (trudG_antitone two_pi_lt)
      (by norm_num) hGt hlow hstart hG₁ hSW hγ₁ hd₁0 hμs0 hd₁ hμs c hc SW hSW le_rfl
  intro c
  by_cases h : |c| ≤ H - μs
  · exact hV c h
  · push Not at h
    rcases le_total 0 c with h0 | h0
    · rw [abs_of_nonneg h0] at h
      exact k_pos_of_bracket Z hEF ClauseC.binetBound hSW hκ hdom h.le hbr
    · rw [abs_of_nonpos h0] at h
      rw [← neg_neg c, k_even Z hEF hSW]
      exact k_pos_of_bracket Z hEF ClauseC.binetBound hSW hκ hdom h.le hbr



/-! ## At the published values -/

/-- `S*`, the bottom of the chain of widths computed outside Lean (X = 10⁸, L = 10), as a double. -/
def Sstar : ℝ := 0.3122344123014287

/-- `S_top`, the top of the chain, its starting width. -/
def Stop : ℝ := 0.5384307013639287

/-- `S_W`, the certified fixed point of Theorem W, as published. -/
def SW : ℝ := 0.5384307013639258

/-- **No gap**: `S_W ≤ S_top` at the published values. -/
lemma SW_le_Stop : SW ≤ Stop := by unfold SW Stop; norm_num

lemma Sstar_pos : 0 < Sstar := by unfold Sstar; norm_num

lemma SW_pos : 0 < SW := by unfold SW; norm_num


end Topimatic.WindowFull

