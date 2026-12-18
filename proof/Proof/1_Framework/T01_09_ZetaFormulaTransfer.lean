/- Principal attachment: T1; location: Proof.
Used by the 33 anchors: none; support of T1, imported by its link T01_16_Link (not a proved step of the path). -/
import Proof.«6_The_C_cycle».«64_Collective_reception».A12_11_ZetaExplicitFormula
import Proof.«2_Emergence».T16_06_HalfNotchCriteria
import Proof.«2_Emergence».T16_05_VariableNotch

/-!
# The explicit formula for ζ, and what it unconditions

`EF8.explicitFormula_zeta : ExplicitFormula ZetaSpectrum.spectrum` (steps E0–E8): Weil's
explicit formula for the Gaussian translates holds for the true non-trivial zeros of `riemannZeta`, with
multiplicities. Every statement of the project stated under `hEF : ExplicitFormula Z` therefore holds for ζ
with no named hypothesis left on that side. A few, instantiated:

* `explicitFormula_zeta`: the formula itself.
* `half_notch_var_zeta`, `empty_palm_zeta`: the notch ½ for ζ, variable index, above `H(1) ≤ 10¹⁸`
  (the bound `H(1) ≤ 10¹⁸` is proved in Lean, `HeightOne.Hhalf_one_le`; an interval certificate
  computed outside Lean gives `log₁₀ H(1) < 16.742`).

No `sorry`, no `axiom`.
-/

open Topimatic

noncomputable section

namespace Topimatic.ZetaUnconditional

/-- **Weil's explicit formula holds for ζ.** -/
theorem explicitFormula_zeta : ExplicitFormula ZetaSpectrum.spectrum :=
  EF8.explicitFormula_zeta


/-- **The notch ½ for ζ, variable index, unconditionally.** -/
theorem half_notch_var_zeta :
    IsIndex ZetaSpectrum.spectrum.γ HalfNotchThreshold.S0var (HalfNotchBound.Hhalf 1) :=
  HalfNotchThreshold.half_notch_var_index ZetaSpectrum.spectrum explicitFormula_zeta

/-- **The empty palm for ζ**: the Hand is closed at notch ½, above `H(1)`, with no hypothesis. -/
theorem empty_palm_zeta :
    HandClosedAt ZetaSpectrum.spectrum.γ HalfNotchThreshold.S0var (HalfNotchBound.Hhalf 1) (1 / 2) :=
  HalfNotch.empty_palm ZetaSpectrum.spectrum explicitFormula_zeta

end Topimatic.ZetaUnconditional

