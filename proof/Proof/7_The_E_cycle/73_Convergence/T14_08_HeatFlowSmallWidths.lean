/- Principal attachment: T14; location: Proof.
Used by the 33 anchors: none (Implication II as a heat-flow identity; Theorem T (ii) for every small
width). -/
import Proof.«7_The_E_cycle».«73_Convergence».T14_02_NegativeWitness

/-! # Implication II as a heat flow, and Theorem T (ii) for every small width

* `implication_II_flow`: for `k ≥ 2`, `k_S = E_σ k_{S/√k}` with `σ² = S²(1 − 1/k)`, whatever the real
  parts of the zeros.
* `convergence_small_widths`: if the largest deviation `δ > 0` is attained at `γ₀ − iδ`, `γ₀ ≠ 0`, then
  `Q_S(D_S) < 0` for every `S` small enough. No `sorry`, no `axiom`. -/

open Filter Topology

namespace Topimatic.ConvergenceFull

variable {ι : Type*}

/-- **Implication II, the heat flow.** For `k ≥ 2`, the emergence semigroup of squared
width `σ² = S²(1 − 1/k)` (variance `σ²/2`), applied to `k_{S/√k}`, gives back exactly `k_S`. -/
theorem implication_II_flow (Z : Spectrum ι) (S : ℝ) (hS : 0 < S) (m : ℕ) (hm : 2 ≤ m) (c : ℝ) :
    k Z.γ S c
      = S / (Real.sqrt Real.pi * (S / Real.sqrt m) * (S * Real.sqrt (1 - 1 / (m : ℝ))))
        * ∫ c' : ℝ, k Z.γ (S / Real.sqrt m) c'
            * Real.exp (-((c' - c) ^ 2) / (S * Real.sqrt (1 - 1 / (m : ℝ))) ^ 2) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hfrac : 0 < 1 - 1 / (m : ℝ) := by
    have : 1 / (m : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hm2
    linarith
  have hS1 : 0 < S / Real.sqrt m := div_pos hS (Real.sqrt_pos.mpr hm0)
  have hσ : 0 < S * Real.sqrt (1 - 1 / (m : ℝ)) := mul_pos hS (Real.sqrt_pos.mpr hfrac)
  have h := emergence_semigroup Z (S / Real.sqrt m) (S * Real.sqrt (1 - 1 / (m : ℝ))) c hS1 hσ
  have hw : Real.sqrt ((S / Real.sqrt m) ^ 2 + (S * Real.sqrt (1 - 1 / (m : ℝ))) ^ 2) = S := by
    rw [mul_pow, Real.sq_sqrt hfrac.le, productHeat_width S m (by omega), Real.sqrt_sq hS.le]
  rw [hw] at h
  exact h

/-- **Theorem T (ii), for every small width.** If the largest deviation `δ > 0` is attained at
`γ₀ − iδ` with `γ₀ ≠ 0`, then `Q_S(D_S) < 0` for every `S > 0` small enough, with
`η = πS²/(2δ)`. -/
theorem convergence_small_widths (Z : Spectrum ι) (δ γ₀ : ℝ) (hδ : 0 < δ) (hγ₀ : γ₀ ≠ 0)
    (hmax : ∀ i, |(Z.γ i).im| ≤ δ) (hatt : ∃ i, Z.γ i = (γ₀ : ℂ) - (δ : ℂ) * Complex.I) :
    ∀ᶠ S in 𝓝[>] (0 : ℝ), Q Z.γ (D S γ₀ (Real.pi * S ^ 2 / (2 * δ))) < 0 := by
  classical
  have hT := witness_multiplicity_asymptotic Z δ γ₀ hδ hγ₀ hmax hatt
  obtain ⟨i₀, hi₀⟩ := hatt
  set w : ℂ := (γ₀ : ℂ) - (δ : ℂ) * Complex.I with hw
  have hfin : {i | Z.γ i = w}.Finite := by
    refine (finite_re_le Z |w.re|).subset fun i hi => ?_
    simp only [Set.mem_setOf_eq] at hi ⊢
    rw [hi]
  haveI : Finite {i // Z.γ i = w} := hfin.to_subtype
  haveI : Nonempty {i // Z.γ i = w} := ⟨⟨i₀, hi₀⟩⟩
  have hcard : (0 : ℝ) < (Nat.card {i // Z.γ i = w} : ℝ) := by exact_mod_cast Nat.card_pos
  have hL : -16 * (Nat.card {i // Z.γ i = w} : ℝ) < 0 := by linarith
  filter_upwards [hT.eventually (Iio_mem_nhds hL)] with S hS
  by_contra hQ
  push Not at hQ
  have : 0 ≤ Q Z.γ (D S γ₀ (Real.pi * S ^ 2 / (2 * δ)))
      / Real.exp ((δ ^ 2 - (Real.pi * S ^ 2 / (2 * δ)) ^ 2) / S ^ 2) :=
    div_nonneg hQ (Real.exp_pos _).le
  exact absurd hS (not_lt.mpr this)


end Topimatic.ConvergenceFull
