/- Principal attachment: T15; location: Proof.
Used by the 33 anchors: none (Hand Theorem, clause (a): the lower bound of max(k₋, k₊)). -/
import Proof.«2_Emergence».T16_01_FineBracket
import Proof.«5_The_P_cycle».«51_Barrier_for_upper_bounds».T04_01_PropositionN

/-! # Hand Theorem, clause (a): the lower bound of `max(k₋, k₊)`, with no hypothesis on the neighbours

Let `k_± = k_S(x₁ ± t)`, `c = x₁ − t`, `κ ≥ 1` and `c − κS ≥ 2`. Under the explicit formula and
Binet's bound,
`max(k₋, k₊) ≥ (S/2√π)(A_κ(S, c) − 2B̃(S, t)) − 2e^{(1/4 − (x₁−t)²)/S²} − 2e^{(1/4 − (x₁+t)²)/S²}`,
with `B̃(S, t) = Σ a_n |cos(t log n)|`. Proof: `max ≥` the mean; the two prime sums add up to
`2 Σ a_n cos(x₁ log n) cos(t log n)`; the archimedean term is bounded by Theorem W and grows with the
centre; the poles are bounded separately. No `sorry`, no `axiom`. -/

open Topimatic Topimatic.Fine

namespace Topimatic.HandClauses

variable {ι : Type*}

/-- `B̃(S, t) = Σ a_n |cos(t log n)|`. -/
noncomputable def primeCosWeight (S t : ℝ) : ℝ := ∑' n : ℕ, primeTerm S 0 n * |Real.cos (t * Real.log n)|

lemma summable_primeCosWeight {S : ℝ} (hS : 0 < S) (t : ℝ) :
    Summable (fun n : ℕ => primeTerm S 0 n * |Real.cos (t * Real.log n)|) :=
  Summable.of_nonneg_of_le (fun n => mul_nonneg (primeTerm_zero_nonneg S n) (abs_nonneg _))
    (fun n => by
      have := primeTerm_zero_nonneg S n
      have hc := Real.abs_cos_le_one (t * Real.log n)
      nlinarith)
    (summable_primeTerm_zero hS)

/-- The mean of the two prime sums is at most `B̃(S, t)`. -/
lemma prime_mean_le {S : ℝ} (hS : 0 < S) (x₁ t : ℝ) :
    (∑' n : ℕ, primeTerm S (x₁ - t) n + ∑' n : ℕ, primeTerm S (x₁ + t) n) / 2
      ≤ primeCosWeight S t := by
  have h1 := summable_primeTerm hS (x₁ - t)
  have h2 := summable_primeTerm hS (x₁ + t)
  rw [← h1.tsum_add h2, ← tsum_div_const]
  refine (h1.add h2).div_const 2 |>.tsum_le_tsum (fun n => ?_) (summable_primeCosWeight hS t)
  rw [primeTerm_eq_mul_cos S (x₁ - t) n, primeTerm_eq_mul_cos S (x₁ + t) n]
  have ha := primeTerm_zero_nonneg S n
  have hsum : Real.cos ((x₁ - t) * Real.log n) + Real.cos ((x₁ + t) * Real.log n)
      = 2 * Real.cos (x₁ * Real.log n) * Real.cos (t * Real.log n) := by
    rw [sub_mul, add_mul, Real.cos_sub, Real.cos_add]; ring
  have hb : Real.cos (x₁ * Real.log n) * Real.cos (t * Real.log n) ≤ |Real.cos (t * Real.log n)| := by
    calc Real.cos (x₁ * Real.log n) * Real.cos (t * Real.log n)
        ≤ |Real.cos (x₁ * Real.log n) * Real.cos (t * Real.log n)| := le_abs_self _
      _ = |Real.cos (x₁ * Real.log n)| * |Real.cos (t * Real.log n)| := abs_mul _ _
      _ ≤ 1 * |Real.cos (t * Real.log n)| :=
          mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _)
      _ = _ := one_mul _
  have : (primeTerm S 0 n * Real.cos ((x₁ - t) * Real.log n)
      + primeTerm S 0 n * Real.cos ((x₁ + t) * Real.log n)) / 2
      = primeTerm S 0 n * (Real.cos (x₁ * Real.log n) * Real.cos (t * Real.log n)) := by
    rw [← mul_add, hsum]; ring
  rw [this]
  exact mul_le_mul_of_nonneg_left hb ha

/-- **Hand Theorem, clause (a): the lower bound of `max(k₋, k₊)`**, with no hypothesis on the
neighbours. -/
theorem hand_max_lower (Z : Spectrum ι) (hEF : ExplicitFormula Z) (hB : BinetBound)
    {S x₁ t κ : ℝ} (hS : 0 < S) (ht : 0 < t) (hκ : 1 ≤ κ) (hc : 2 ≤ x₁ - t - κ * S) :
    S / (2 * Real.sqrt Real.pi) * (fine aPsi (erfcB κ) (x₁ - t - κ * S) - 2 * primeCosWeight S t)
        - 2 * Real.exp ((1 / 4 - (x₁ - t) ^ 2) / S ^ 2) - 2 * Real.exp ((1 / 4 - (x₁ + t) ^ 2) / S ^ 2)
      ≤ max (k Z.γ S (x₁ - t)) (k Z.γ S (x₁ + t)) := by
  have hκ0 : 0 < κ := by linarith
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  set q := S / (2 * Real.sqrt Real.pi) with hq
  have hq0 : 0 < q := by positivity
  have hm := smoothedDensity_by_primes Z hEF S hS (x₁ - t)
  have hp := smoothedDensity_by_primes Z hEF S hS (x₁ + t)
  -- the archimedean terms, through Theorem W
  have hcp : 2 ≤ x₁ + t - κ * S := by linarith
  have am := binet_arch_ge hB hS hκ0 hc
  have ap := binet_arch_ge hB hS hκ0 hcp
  have hfine : ∀ x : ℝ, 0 < x →
      fine aPsi (erfcB κ) x = (Real.log (x / 2) - 1 / x)
        - (Real.log (x / 2) - 1 / x + aPsi + 1) * erfcB κ - Real.log Real.pi := by
    intro x hx
    unfold fine
    rw [show x / (2 * Real.pi) = (x / 2) / Real.pi by ring,
      Real.log_div (by positivity) Real.pi_pos.ne']
    ring
  have hxm : 0 < x₁ - t - κ * S := by linarith
  have hxp : 0 < x₁ + t - κ * S := by linarith
  rw [show x₁ - t - κ * S = x₁ - t - κ * S from rfl] at am
  have hmono : fine aPsi (erfcB κ) (x₁ - t - κ * S) ≤ fine aPsi (erfcB κ) (x₁ + t - κ * S) :=
    (fine_strict_mono aPsi (by linarith [asymB_erfcB_lt_half hκ]) hxm (by linarith)).le
  have harch_m : q * fine aPsi (erfcB κ) (x₁ - t - κ * S) ≤ archTerm S (x₁ - t) - q * Real.log Real.pi := by
    rw [hfine _ hxm]; nlinarith [am]
  have harch_p : q * fine aPsi (erfcB κ) (x₁ - t - κ * S) ≤ archTerm S (x₁ + t) - q * Real.log Real.pi := by
    have : q * fine aPsi (erfcB κ) (x₁ + t - κ * S) ≤ archTerm S (x₁ + t) - q * Real.log Real.pi := by
      rw [hfine _ hxp]; nlinarith [ap]
    nlinarith [mul_le_mul_of_nonneg_left hmono hq0.le]
  -- the poles
  have pm := binet_pole_ge S (x₁ - t)
  have pp := binet_pole_ge S (x₁ + t)
  -- the primes
  have hpr := prime_mean_le hS x₁ t
  have hS2 : S / Real.sqrt Real.pi = 2 * q := by rw [hq]; field_simp
  rw [hS2] at hm hp
  have hmean : (k Z.γ S (x₁ - t) + k Z.γ S (x₁ + t)) / 2 ≤ max (k Z.γ S (x₁ - t)) (k Z.γ S (x₁ + t)) := by
    have := le_max_left (k Z.γ S (x₁ - t)) (k Z.γ S (x₁ + t))
    have := le_max_right (k Z.γ S (x₁ - t)) (k Z.γ S (x₁ + t))
    linarith
  refine le_trans ?_ hmean
  rw [hm, hp]
  have hpq := mul_le_mul_of_nonneg_left hpr (by positivity : (0 : ℝ) ≤ 2 * q)
  have hpq' : q * (∑' n : ℕ, primeTerm S (x₁ - t) n + ∑' n : ℕ, primeTerm S (x₁ + t) n)
      ≤ 2 * q * primeCosWeight S t := by
    have e : 2 * q * ((∑' n : ℕ, primeTerm S (x₁ - t) n + ∑' n : ℕ, primeTerm S (x₁ + t) n) / 2)
        = q * (∑' n : ℕ, primeTerm S (x₁ - t) n + ∑' n : ℕ, primeTerm S (x₁ + t) n) := by ring
    linarith
  have e1 := Real.exp_pos ((1 / 4 - (x₁ - t) ^ 2) / S ^ 2)
  have e2 := Real.exp_pos ((1 / 4 - (x₁ + t) ^ 2) / S ^ 2)
  linarith [hpq', harch_m, harch_p, pm, pp]


end Topimatic.HandClauses
