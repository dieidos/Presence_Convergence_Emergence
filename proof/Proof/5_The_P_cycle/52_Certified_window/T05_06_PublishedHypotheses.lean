/- Principal attachment: T5; location: Proof.
Used by the 33 anchors: none; support of T5, imported by its link T05_08_Link (not a proved step of the path). -/
import Proof.«5_The_P_cycle».«52_Certified_window».T05_05_AllLargerWidths
import Proof.«5_The_P_cycle».«52_Certified_window».T05_04_AdmissibilityBounds

/-!
# Theorem 5.2.c with fewer named hypotheses

`WindowFull.pos_at_SW` takes the hypotheses
of `TrudgianWindow.lambdaR_le_S_W_rs` above `S_W`. As in `LambdaHyp.lambdaR_le_S_W_cert`, this module
removes what can be removed.

* `ExplicitFormula` is `HandChain.explicitFormula_all`.
* `LowZeros` and `hGt` are `LambdaHyp.lowZeros_of_gap` and `LambdaHyp.trudG_28_le`, at `γ₁ = 62`.
* At the published height `H = 3 000 175 332 800`, with `d₁ = 100`: `hd₁` is `LambdaHyp.R_lt_one`,
  `hstart` and `hdom` are `norm_num`.

Left: `PlattTrudgian`, `TrudgianS`, the window certificate, and the three certified numbers of the paper,
`hG₁`, `hμs` and the bracket `hbr` at `H − μ*`.

No `sorry`, no `axiom`.
-/

open Set
open Topimatic Topimatic.Fine Topimatic.EmergenceBound Topimatic.EmergenceWPrime
  Topimatic.EmergenceAlign Topimatic.ThetaGap Topimatic.ThetaSlope Topimatic.TrudgianWindow

noncomputable section

namespace Topimatic.WindowHyp

variable {ι : Type*}

/-- **`k_{S_W} > 0` at every centre, without `ExplicitFormula`, `LowZeros` or `hGt`** (`γ₁ = 62`). -/
theorem pos_at_SW_noLow (Z : Spectrum ι)
    {H SW κ d₁ G₁ μs : ℝ} (hH : 2 * Real.pi ≤ H)
    (hPT : PlattTrudgian Z H)
    (hTS : TrudgianS Z rsTheta trudE 28)
    (hstart : 28 ≤ H - d₁ - G₁ - 1) (hG₁ : trudG (H - d₁ - G₁ - 1) ≤ G₁)
    (hSW : 0 < SW) (hd₁0 : 0 ≤ d₁) (hμs0 : 0 ≤ μs)
    (hd₁ : thmQV_R nuTrudgian H d₁ 62 SW < 1)
    (hμs : thmQV_R nuTrudgian H μs (thmQV_Dmu G₁ μs) SW < 1)
    (hκ : 1 ≤ κ) (hdom : 2 ≤ (H - μs) - κ * SW)
    (hbr : 0 < bracket SW κ (H - μs) - 2 * primeB SW) :
    ∀ c, 0 < k Z.γ SW c := by
  have hG₁0 : 0 ≤ G₁ := (trudG_pos (lt_of_lt_of_le two_pi_lt hstart)).le.trans hG₁
  have hH0 : 0 ≤ H := by linarith [Real.pi_pos]
  have hν1' : ∀ j : ℕ, 1 ≤ nuTrudgian (H + j) := fun j =>
    nuTrudgian_ge_one (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
  have hν0 : ∀ j : ℕ, 0 ≤ nuTrudgian (H + j) := fun j => by linarith [hν1' j]
  have hRs := thmQV_R_summable nuTrudgian (μ := d₁) (D := 62) hSW hν0 (nuTrudgian_growth hH0)
  have h62 := (thmQV_R_terms nuTrudgian hSW hRs hν1' hd₁ 0).1
  simp only [Nat.cast_zero, add_zero] at h62
  have hd62 : 62 ≤ d₁ := by nlinarith
  exact WindowFull.pos_at_SW Z (HandChain.explicitFormula_all Z) hH hPT hTS
    (by linarith [LambdaHyp.trudG_28_le]) (LambdaHyp.lowZeros_of_gap Z hTS (by linarith) le_rfl)
    hstart hG₁ hSW (by norm_num) hd₁0 hμs0 hd₁ hμs hκ hdom hbr

/-- **`k_{S_W} > 0` at every centre, at the published height, with the paper's `μ*` and `G₁`.**
`d₁ = 100`, `γ₁ = 62`. Left: `PlattTrudgian`, `TrudgianS`, `hG₁`, `hμs` and `hbr` (at `H − μ*`). -/
theorem pos_at_SW_cert (Z : Spectrum ι)
    (hPT : PlattTrudgian Z Published.H) (hTS : TrudgianS Z rsTheta trudE 28)
    {SW κ G₁ μs : ℝ} (hSW : 0 < SW) (hSW1 : SW ≤ 1) (hκ : 1 ≤ κ) (hκ10 : κ ≤ 10)
    (hμs0 : 0 ≤ μs) (hμs10 : μs ≤ 10) (hG₁10 : G₁ ≤ 10)
    (hG₁ : trudG (Published.H - 100 - G₁ - 1) ≤ G₁)
    (hμs : thmQV_R nuTrudgian Published.H μs (thmQV_Dmu G₁ μs) SW < 1)
    (hbr : 0 < bracket SW κ (Published.H - μs) - 2 * primeB SW) :
    ∀ c, 0 < k Z.γ SW c := by
  have hκS : κ * SW ≤ 10 := by nlinarith
  exact pos_at_SW_noLow Z (d₁ := 100) Published.two_pi_le_H hPT hTS
    (by rw [LambdaHyp.H_eq]; linarith) hG₁ hSW (by norm_num) hμs0
    (LambdaHyp.R_lt_one (by rw [LambdaHyp.H_eq]; norm_num) le_rfl
      (by rw [LambdaHyp.H_eq]; norm_num) (by norm_num) le_rfl hSW hSW1)
    hμs hκ (by rw [LambdaHyp.H_eq]; linarith) hbr

/-- **`k_S > 0` at every width `S ≥ S_W` and every centre**, same hypotheses as `pos_at_SW_cert`. -/
theorem pos_above_SW_cert (Z : Spectrum ι)
    (hPT : PlattTrudgian Z Published.H) (hTS : TrudgianS Z rsTheta trudE 28)
    {SW κ G₁ μs : ℝ} (hSW : 0 < SW) (hSW1 : SW ≤ 1) (hκ : 1 ≤ κ) (hκ10 : κ ≤ 10)
    (hμs0 : 0 ≤ μs) (hμs10 : μs ≤ 10) (hG₁10 : G₁ ≤ 10)
    (hG₁ : trudG (Published.H - 100 - G₁ - 1) ≤ G₁)
    (hμs : thmQV_R nuTrudgian Published.H μs (thmQV_Dmu G₁ μs) SW < 1)
    (hbr : 0 < bracket SW κ (Published.H - μs) - 2 * primeB SW) :
    ∀ S, SW ≤ S → ∀ c, 0 < k Z.γ S c := by
  have h0 := pos_at_SW_cert Z hPT hTS hSW hSW1 hκ hκ10 hμs0 hμs10 hG₁10 hG₁ hμs hbr
  intro S hS
  rcases eq_or_lt_of_le hS with e | l
  · exact e ▸ h0
  · exact EmergenceStrict.propagation_strict Z (HandChain.explicitFormula_all Z) hSW l
      (fun c => (h0 c).le)

/-- **Theorem 5.2.c (the window), with fewer named hypotheses.** Under the window certificate on
`[S*, S_top]`, `PlattTrudgian` at the published height, `TrudgianS`, the three certified numbers of
Corollary Λ (`hG₁`, `hμs`, the bracket at `H − μ*`), and `S_W ≤ S_top`: for every centre
`c ∈ [H_w, H_w + L]` and every width `S ≥ S*`, `k_S(c) > 0`. -/
theorem window_full_cert (Z : Spectrum ι)
    {Hw L Sstar Stop SW κ G₁ μs : ℝ}
    (hSstar : 0 < Sstar) (hcert : HandClauses.WindowCertificate Hw L Sstar Stop) (hgap : SW ≤ Stop)
    (hPT : PlattTrudgian Z Published.H) (hTS : TrudgianS Z rsTheta trudE 28)
    (hSW : 0 < SW) (hSW1 : SW ≤ 1) (hκ : 1 ≤ κ) (hκ10 : κ ≤ 10)
    (hμs0 : 0 ≤ μs) (hμs10 : μs ≤ 10) (hG₁10 : G₁ ≤ 10)
    (hG₁ : trudG (Published.H - 100 - G₁ - 1) ≤ G₁)
    (hμs : thmQV_R nuTrudgian Published.H μs (thmQV_Dmu G₁ μs) SW < 1)
    (hbr : 0 < bracket SW κ (Published.H - μs) - 2 * primeB SW) :
    ∀ S, Sstar ≤ S → ∀ c ∈ Icc Hw (Hw + L), 0 < k Z.γ S c := by
  intro S hS c hc
  by_cases hT : S ≤ Stop
  · exact HandClauses.window_of_certificate Z (HandChain.explicitFormula_all Z) ClauseC.binetBound
      Hw L Sstar Stop hSstar hcert S ⟨hS, hT⟩ c hc
  · push Not at hT
    exact pos_above_SW_cert Z hPT hTS hSW hSW1 hκ hκ10 hμs0 hμs10 hG₁10 hG₁ hμs hbr
      S (hgap.trans hT.le) c

/-- **Theorem 5.2.c at the published values, with fewer named hypotheses.** `H` the height of Platt
and Trudgian, `L = 10`, `S*`, `S_top`, `S_W` as in `WindowFull`. Left: the window certificate,
`PlattTrudgian`, `TrudgianS`, and `hG₁`, `hμs`, `hbr` (at `H − μ*`). -/
theorem window_full_published_cert (Z : Spectrum ι) {κ G₁ μs : ℝ}
    (hcert : HandClauses.WindowCertificate Published.H 10 WindowFull.Sstar WindowFull.Stop)
    (hPT : PlattTrudgian Z Published.H) (hTS : TrudgianS Z rsTheta trudE 28)
    (hκ : 1 ≤ κ) (hκ10 : κ ≤ 10) (hμs0 : 0 ≤ μs) (hμs10 : μs ≤ 10) (hG₁10 : G₁ ≤ 10)
    (hG₁ : trudG (Published.H - 100 - G₁ - 1) ≤ G₁)
    (hμs : thmQV_R nuTrudgian Published.H μs (thmQV_Dmu G₁ μs) WindowFull.SW < 1)
    (hbr : 0 < bracket WindowFull.SW κ (Published.H - μs) - 2 * primeB WindowFull.SW) :
    ∀ S, WindowFull.Sstar ≤ S → ∀ c ∈ Icc Published.H (Published.H + 10), 0 < k Z.γ S c :=
  window_full_cert Z WindowFull.Sstar_pos hcert WindowFull.SW_le_Stop hPT hTS WindowFull.SW_pos
    (by unfold WindowFull.SW; norm_num) hκ hκ10 hμs0 hμs10 hG₁10 hG₁ hμs hbr

end Topimatic.WindowHyp

