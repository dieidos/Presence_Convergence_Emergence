/- Principal attachment: T15; location: Proof.
Used by the 33 anchors: none; support of T15, imported by its link T15_24_Link (not a proved step of the path). -/
import Proof.«1_Framework».T01_01_Foundation
import Proof.«7_The_E_cycle».«73_Convergence».T14_02_NegativeWitness
import Proof.«2_Emergence».T16_03_CertifiedBounds

/-!
# Closure: the closure form of Implication III

A module of the `Proof` library, imported by `AF_11_AdmissibleWidth.lean`.

* `rh_iff_descent_nonneg` (P): at a fixed width `S`, RH ⇔ `k (S/√n) c ≥ 0` for every `n ≥ 1`
  and every `c`. It uses neither Corollary H.1 nor the non-emptiness of the admissible set.
  The direction ⇐ is Theorem R in the form `exists_k_neg_frequently`.
* `admissible_descent_iff`: the admissible set being nonempty, Implication III ⇔ the
  admissible set is stable under `S ↦ S/√2`. It uses `admissible_upset` (Corollary H.1).
* `rh_iff_halving_stable`: the same, read through `implicationIII_iff_RH`.

None of these proves RH: they say what Implication III is.
-/

open Topimatic Filter

noncomputable section

namespace Topimatic.Closure

variable {ι : Type*}

/-- **(P) Descent at one width.** At a fixed width `S > 0`, RH holds iff every smoothed density at the
widths `S/√n`, `n ≥ 1`, is nonnegative. `k γ (S/√n) c` is the Weil sum of the product of `2n`
copies of the translate `g_S(· − c)`. -/
theorem rh_iff_descent_nonneg (Z : Spectrum ι) {S : ℝ} (hS : 0 < S) :
    RiemannHypothesis ↔ ∀ n : ℕ, 1 ≤ n → ∀ c : ℝ, 0 ≤ k Z.γ (S / Real.sqrt n) c := by
  constructor
  · intro h n _ c
    exact k_nonneg_of_pure Z.γ (pure_of_RH Z h) _ c
  · intro h
    apply RH_of_pure Z
    intro i
    by_contra hi
    obtain ⟨c, hc⟩ := ConvergenceFull.exists_k_neg_frequently Z i hi S hS
    obtain ⟨n, hneg, hn1⟩ := (hc.and_eventually (eventually_ge_atTop 1)).exists
    exact absurd (h n hn1 c) (not_le.mpr hneg)

/-- **Closure form.** If some width is admissible, Implication III holds iff the admissible
set is stable under `S ↦ S/√2`. -/
theorem admissible_descent_iff (Z : Spectrum ι)
    (hne : ({S : ℝ | 0 < S ∧ ∀ c, 0 ≤ k Z.γ S c}).Nonempty) :
    ImplicationIII Z.γ ↔
      ∀ S : ℝ, 0 < S → (∀ c, 0 ≤ k Z.γ S c) → ∀ c, 0 ≤ k Z.γ (S / Real.sqrt 2) c := by
  constructor
  · intro h S hS _ c
    exact h _ (div_pos hS (Real.sqrt_pos.mpr (by norm_num))) c
  · intro hstep
    obtain ⟨S₁, hS₁, hpos₁⟩ := hne
    have h2pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hiter : ∀ n : ℕ, ∀ c, 0 ≤ k Z.γ (S₁ / Real.sqrt 2 ^ n) c := by
      intro n
      induction n with
      | zero => simpa using hpos₁
      | succ n ih =>
        have hpos : 0 < S₁ / Real.sqrt 2 ^ n := div_pos hS₁ (pow_pos h2pos n)
        have := hstep _ hpos ih
        simpa [pow_succ, div_div] using this
    intro S hS c
    have h2 : (1 : ℝ) < Real.sqrt 2 := by
      have : Real.sqrt 1 < Real.sqrt 2 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      simpa using this
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (S₁ / S) h2
    have hn' : S₁ < Real.sqrt 2 ^ n * S := (div_lt_iff₀ hS).mp hn
    have hle : S₁ / Real.sqrt 2 ^ n ≤ S := by
      rw [div_le_iff₀ (pow_pos h2pos n)]
      nlinarith [mul_comm S (Real.sqrt 2 ^ n)]
    exact EmergenceBound.admissible_upset Z (div_pos hS₁ (pow_pos h2pos n)) hle (hiter n) c

/-- **The closure form, read through RH.** -/
theorem rh_iff_halving_stable (Z : Spectrum ι)
    (hne : ({S : ℝ | 0 < S ∧ ∀ c, 0 ≤ k Z.γ S c}).Nonempty) :
    RiemannHypothesis ↔
      ∀ S : ℝ, 0 < S → (∀ c, 0 ≤ k Z.γ S c) → ∀ c, 0 ≤ k Z.γ (S / Real.sqrt 2) c :=
  (implicationIII_iff_RH Z).symm.trans (admissible_descent_iff Z hne)

end Topimatic.Closure

