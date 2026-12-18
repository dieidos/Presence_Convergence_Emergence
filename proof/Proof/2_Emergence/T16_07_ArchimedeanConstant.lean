/- Principal attachment: T16; location: Proof.
Used by the 33 anchors: T4. -/
import Proof.«2_Emergence».T16_03_CertifiedBounds
import Proof.«5_The_P_cycle».«54_Almost_all_centres».A04_01_AnalyticBounds

/-!
# Theorem E, closed with `ClauseC`

`ClauseC.binetBound` removes `BinetBound`; `ClauseC.digamma_slope` gives the growth of `Re ψ(¼ + iy)`.
So `a_ψ` is the closed form, without any hypothesis.
-/

open Topimatic Topimatic.Fine Topimatic.EmergenceBound

namespace Topimatic.EmergenceLink

variable {ι : Type*}

/-- `y ↦ Re ψ(¼ + iy)` grows on `[0, ∞)`, including at `0`, by continuity. -/
theorem binetG_mono : MonotoneOn binetG (Set.Ici 0) := by
  have hcont : Continuous binetG := binet_cont
  intro y₁ h1 y₂ h2 h12
  have h1' : (0 : ℝ) ≤ y₁ := h1
  rcases eq_or_lt_of_le h1' with h0 | h0
  · subst h0
    rcases eq_or_lt_of_le h12 with h | h
    · rw [← h]
    · have hnear : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), binetG ε ≤ binetG y₂ := by
        filter_upwards [Ioo_mem_nhdsGT h] with ε hε
        have := (ClauseC.digamma_slope hε.1 hε.2.le).1
        linarith
      exact le_of_tendsto (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hnear
  · have := (ClauseC.digamma_slope h0 h12).1
    linarith

/-- **`a_ψ = γ + π/2 + 3 log 2`**, without hypothesis. -/
theorem aPsi_closed : aPsi = closeA :=
  aPsi_eq_closeA ClauseC.binetBound (binetG_mono.mono Set.Icc_subset_Ici_self)

/-- `Λ_R ≤ S_W`, `BinetBound` removed. -/
theorem lambdaR_le_S_W' (Z : Spectrum ι) (hEF : ExplicitFormula Z)
    {ϑ : ℝ → ℝ} {H S κ γ₁ d₁ G₁ μs tG : ℝ} (hH : 2 * Real.pi ≤ H)
    (hPT : PlattTrudgian Z H) (hC : TrudgianWindowCount Z nuTrudgian H)
    (hTS : TrudgianS Z ϑ trudE tG) (hθ : ThetaIncrement ϑ trudE trudG tG H)
    (htG : 2 * Real.pi < tG)
    (hGt : trudG tG / 2 ≤ γ₁) (hlow : LowZeros Z H γ₁ (tG + trudG tG / 2))
    (hstart : tG ≤ H - d₁ - G₁ - 1) (hG₁ : trudG (H - d₁ - G₁ - 1) ≤ G₁)
    (hS : 0 < S) (hγ₁ : 0 ≤ γ₁) (hd₁0 : 0 ≤ d₁) (hμs0 : 0 ≤ μs)
    (hd₁ : thmQV_R nuTrudgian H d₁ γ₁ S < 1)
    (hμs : thmQV_R nuTrudgian H μs (thmQV_Dmu G₁ μs) S < 1)
    (hκ : 1 ≤ κ) (hdom : 2 ≤ (H - μs) - κ * S)
    (hbr : 0 < bracket S κ (H - μs) - 2 * primeB S) : LambdaR Z.γ ≤ S :=
  lambdaR_le_S_W Z hEF ClauseC.binetBound hH hPT hC hTS hθ htG hGt hlow hstart hG₁ hS hγ₁ hd₁0 hμs0
    hd₁ hμs hκ hdom hbr

/-- `Λ_R ≤ S_N`, `BinetBound` removed. -/
theorem lambdaR_le_S_N' (Z : Spectrum ι) (hEF : ExplicitFormula Z)
    {ϑ : ℝ → ℝ} {H S κ γ₁ d₁ G₁ μs tG C : ℝ} (hH : 2 * Real.pi ≤ H)
    (hPT : PlattTrudgian Z H) (hC : TrudgianWindowCount Z nuTrudgian H)
    (hTS : TrudgianS Z ϑ trudE tG) (hθ : ThetaIncrement ϑ trudE trudG tG H)
    (htG : 2 * Real.pi < tG)
    (hGt : trudG tG / 2 ≤ γ₁) (hlow : LowZeros Z H γ₁ (tG + trudG tG / 2))
    (hstart : tG ≤ H - d₁ - G₁ - 1) (hG₁ : trudG (H - d₁ - G₁ - 1) ≤ G₁)
    (hS : 0 < S) (hγ₁ : 0 ≤ γ₁) (hd₁0 : 0 ≤ d₁) (hμs0 : 0 ≤ μs)
    (hd₁ : thmQV_R nuTrudgian H d₁ γ₁ S < 1)
    (hμs : thmQV_R nuTrudgian H μs (thmQV_Dmu G₁ μs) S < 1)
    (hκ : 1 ≤ κ) (hdom : 2 ≤ (H - μs) - κ * S) (horder : H - μs ≤ C)
    (htop : 0 < bracket S κ C - 2 * primeB S)
    (hslices : ∀ c, H - μs ≤ c → c ≤ C → ∃ lo : ℝ, H - μs ≤ lo ∧ lo ≤ c ∧ ∃ P : Finset ℕ,
      0 < bracket S κ lo - 2 * primeB S
        + 2 * ∑ n ∈ P, primeTerm S 0 n * (1 - Real.cos (c * Real.log n))) :
    LambdaR Z.γ ≤ S :=
  lambdaR_le_S_N Z hEF ClauseC.binetBound hH hPT hC hTS hθ htG hGt hlow hstart hG₁ hS hγ₁ hd₁0 hμs0
    hd₁ hμs hκ hdom horder htop hslices

end Topimatic.EmergenceLink

