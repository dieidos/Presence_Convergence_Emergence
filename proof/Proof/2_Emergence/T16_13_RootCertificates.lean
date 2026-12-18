/- Principal attachment: T16; location: Proof.
Used by the 33 anchors: T4. -/
import Proof.«2_Emergence».T16_11_WidthRoot

/-!
# Two seams of Theorem W

* `S0_existsUnique_paper`: the existence and uniqueness of `S₀(c)` on `[0.03, 10]`, instantiated at the
  paper's constants `a = a_ψ` and `e = erfc 6`. The one sign left to the balls is `Φ(S_lo, c) ≤ 0`.
* `lambdaR_le_S_W_Bbar`: `Λ_R ≤ S` with the certified bracket stated with the majorant `B̄`
  (`θ = θ_N`, `ψ̲ = ψ(N)`, `N ≥ 8`), the quantity the balls actually compute, instead of the true sum `B`.

No `sorry`, no `axiom`.
-/

open Topimatic Topimatic.Fine Topimatic.EmergenceBound Topimatic.EmergenceWPrime Topimatic.EmergenceAlign

noncomputable section

namespace Topimatic.WSeams

variable {ι : Type*}

/-- `a_ψ ≤ 9/2`, from its closed form `γ + π/2 + 3 log 2`. -/
lemma aPsi_le : aPsi ≤ 9 / 2 := by
  rw [EmergenceLink.aPsi_closed]
  unfold closeA
  have h1 := Real.eulerMascheroniConstant_lt_two_thirds
  have h2 := Real.pi_lt_d2
  have h3 := log2_hi
  linarith

/-- **`S₀(c)` exists and is unique, at the paper's constants.** -/
theorem S0_existsUnique_paper {c S_lo : ℝ} (hc : 1000 ≤ c) (hlo : S_lo ∈ Set.Icc (0.03 : ℝ) 6)
    (hneg : Phi aPsi (erfcB 6) c S_lo ≤ 0) :
    ∃! S, S ∈ Set.Icc (0.03 : ℝ) 10 ∧ Phi aPsi (erfcB 6) c S = 0 :=
  S0_existsUnique (erfcB_nonneg 6) erfcB_six_le aPsi_le hc hlo hneg

/-- **`Λ_R ≤ S`, with the bracket certified on `B̄`.** Same inputs as `lambdaR_le_S_W`, except that the
certified sign is `0 < bracket − 2B̄(S)`; `B ≤ B̄` (`primeB_le_Bbar_thetaX`) gives the sign on `B`. -/
theorem lambdaR_le_S_W_Bbar (Z : Spectrum ι) (hEF : ExplicitFormula Z) (hB : BinetBound)
    {ϑ : ℝ → ℝ} {H S κ γ₁ d₁ G₁ μs tG : ℝ} {N : ℕ} (hH : 2 * Real.pi ≤ H)
    (hPT : PlattTrudgian Z H) (hC : TrudgianWindowCount Z nuTrudgian H)
    (hTS : TrudgianS Z ϑ trudE tG) (hθ : ThetaIncrement ϑ trudE trudG tG H)
    (htG : 2 * Real.pi < tG)
    (hGt : trudG tG / 2 ≤ γ₁) (hlow : LowZeros Z H γ₁ (tG + trudG tG / 2))
    (hstart : tG ≤ H - d₁ - G₁ - 1) (hG₁ : trudG (H - d₁ - G₁ - 1) ≤ G₁)
    (hS : 0 < S) (hγ₁ : 0 ≤ γ₁) (hd₁0 : 0 ≤ d₁) (hμs0 : 0 ≤ μs)
    (hd₁ : thmQV_R nuTrudgian H d₁ γ₁ S < 1)
    (hμs : thmQV_R nuTrudgian H μs (thmQV_Dmu G₁ μs) S < 1)
    (hκ : 1 ≤ κ) (hdom : 2 ≤ (H - μs) - κ * S) (hN : 8 ≤ N)
    (hbrBar : 0 < bracket S κ (H - μs) - 2 * Bbar N (thetaXe N) (Chebyshev.psi N) S) :
    LambdaR Z.γ ≤ S := by
  have hBB := primeB_le_Bbar_thetaX (S := S) hS hN
  exact lambdaR_le_S_W Z hEF hB hH hPT hC hTS hθ htG hGt hlow hstart hG₁ hS hγ₁ hd₁0 hμs0 hd₁ hμs
    hκ hdom (by linarith)

end Topimatic.WSeams

