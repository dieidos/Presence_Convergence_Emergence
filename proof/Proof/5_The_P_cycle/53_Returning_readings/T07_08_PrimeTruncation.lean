/- Principal attachment: T7; location: Proof.
Used by the 33 anchors: none (outside the closure of the 33 anchors).
Role: support of T7, attached to its link of the schema path; not a proved step of the path. -/
import Proof.«2_Emergence».T16_24_LambdaPractised
import Proof.«2_Emergence».T16_11_WidthRoot
import Proof.«5_The_P_cycle».«51_Barrier_for_upper_bounds».T04_01_PropositionN

/-! Point (i) of the proposition of practice: the smoothed density is computed from the primes, with a proved
radius, and this radius tends to 0.

  * `truncK S c N`: the smoothed density truncated to prime powers `n < N` (poles, archimedean place,
    `log π`, primes).
  * `trunc_error`: `|k_S(c) − truncK S c N| ≤ (S/√π) · tailB S N`, uniformly in `c`, where
    `tailB S N = Σ_{n ≥ N} Λ(n) n^{−1/2} e^{−S² log² n/4}` does not depend on `c`.
  * `tailB_tendsto`: `tailB S N → 0`.
  * `tailB_le_explicit`: for `N ≥ 8`, `tailB S (N + 1) ≤ −ψ(N) f_N(S) + θ_N (N f_N(S) + I_N(S))`,
    an explicit radius (Chebyshev, `EmergenceAlign.tail_le`).
  * `prime_certificate`: the finite certificate of `LambdaPractised`, with its node values
    replaced by the truncated values minus the radius. It witnesses `Λ_R ≤ S`; conversely, if
    `Λ_R < S`, such a certificate exists, with a finite truncation.

The archimedean place remains an exact integral (`archTerm`); its numerical evaluation is not
in this file. -/

noncomputable section

open Filter Topology

namespace Topimatic.PrimeTruncation

variable {ι : Type*}

/-- The smoothed density truncated to prime powers `n < N`. -/
def truncK (S c : ℝ) (N : ℕ) : ℝ :=
  poleTerm S c + archTerm S c - S / (2 * Real.sqrt Real.pi) * Real.log Real.pi
    - S / Real.sqrt Real.pi * ∑ n ∈ Finset.range N, primeTerm S c n

/-- The tail of `B(S)` beyond `N`. -/
def tailB (S : ℝ) (N : ℕ) : ℝ := ∑' n : ℕ, primeTerm S 0 (n + N)

lemma tailB_nonneg (S : ℝ) (N : ℕ) : 0 ≤ tailB S N :=
  tsum_nonneg fun _ => primeTerm_zero_nonneg S _

lemma tailB_eq {S : ℝ} (hS : 0 < S) (N : ℕ) :
    tailB S N = primeB S - ∑ n ∈ Finset.range N, primeTerm S 0 n := by
  have h := (summable_primeTerm_zero hS).sum_add_tsum_nat_add N
  unfold tailB primeB
  linarith

/-- **The truncation radius, uniform in the centre.** -/
theorem trunc_error (Z : Spectrum ι) {S : ℝ} (hS : 0 < S) (c : ℝ) (N : ℕ) :
    |k Z.γ S c - truncK S c N| ≤ S / Real.sqrt Real.pi * tailB S N := by
  have hEF := HandChain.explicitFormula_all Z
  have hs := summable_primeTerm hS c
  have hsplit := hs.sum_add_tsum_nat_add N
  have hsN : Summable (fun n : ℕ => primeTerm S c (n + N)) := (summable_nat_add_iff N).mpr hs
  have hs0N : Summable (fun n : ℕ => primeTerm S 0 (n + N)) :=
    (summable_nat_add_iff N).mpr (summable_primeTerm_zero hS)
  have habs : |∑' n : ℕ, primeTerm S c (n + N)| ≤ tailB S N := by
    have h1 : |∑' n : ℕ, primeTerm S c (n + N)| ≤ ∑' n : ℕ, |primeTerm S c (n + N)| := by
      have := norm_tsum_le_tsum_norm (f := fun n : ℕ => primeTerm S c (n + N))
        (by simpa [Real.norm_eq_abs] using hsN.abs)
      simpa [Real.norm_eq_abs] using this
    exact h1.trans (Summable.tsum_le_tsum (fun n => abs_primeTerm_le S c (n + N)) hsN.abs hs0N)
  have hk := smoothedDensity_by_primes Z hEF S hS c
  have e : k Z.γ S c - truncK S c N
      = -(S / Real.sqrt Real.pi) * ∑' n : ℕ, primeTerm S c (n + N) := by
    rw [hk]; unfold truncK; rw [← hsplit]; ring
  have hq : 0 ≤ S / Real.sqrt Real.pi := by positivity
  rw [e, abs_mul, abs_neg, abs_of_nonneg hq]
  exact mul_le_mul_of_nonneg_left habs hq

/-- **The radius tends to 0.** -/
theorem tailB_tendsto {S : ℝ} (hS : 0 < S) : Tendsto (tailB S) atTop (𝓝 0) := by
  have h := (summable_primeTerm_zero hS).tendsto_sum_tsum_nat
  have h2 : Tendsto (fun N => primeB S - ∑ n ∈ Finset.range N, primeTerm S 0 n) atTop
      (𝓝 (primeB S - primeB S)) := tendsto_const_nhds.sub h
  rw [sub_self] at h2
  exact h2.congr fun N => (tailB_eq hS N).symm

/-- **The explicit radius** (Chebyshev). -/
theorem tailB_le_explicit {S : ℝ} (hS : 0 < S) {N : ℕ} (hN : 8 ≤ N) :
    tailB S (N + 1)
      ≤ -(Chebyshev.psi N) * EmergenceAlign.fX N S
        + EmergenceAlign.thetaXe N * (N * EmergenceAlign.fX N S + EmergenceAlign.tailI N S) := by
  have hN8 : (8 : ℝ) ≤ N := by exact_mod_cast hN
  have hθ : ∀ t : ℝ, (N : ℝ) ≤ t → Chebyshev.psi t ≤ EmergenceAlign.thetaXe N * t :=
    fun t ht => EmergenceAlign.psi_le_thetaX (EmergenceAlign.exp_two_le_eight.trans hN8) ht
  have hs0N : Summable (fun n : ℕ => primeTerm S 0 (n + (N + 1))) :=
    (summable_nat_add_iff (N + 1)).mpr (summable_primeTerm_zero hS)
  apply Real.tsum_le_of_sum_range_le (fun n => primeTerm_zero_nonneg S _)
  intro m
  have hIoc : ∑ i ∈ Finset.range m, primeTerm S 0 (i + (N + 1))
      = ∑ k ∈ Finset.Ioc N (N + m), primeTerm S 0 k := by
    have : Finset.Ioc N (N + m) = Finset.Ico (N + 1) (N + 1 + m) := by
      ext k; simp [Finset.mem_Ioc, Finset.mem_Ico]; omega
    rw [this, Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel_left]
    exact Finset.sum_congr rfl fun i _ => by rw [add_comm]
  rw [hIoc]
  exact EmergenceAlign.tail_le hS (by omega) (by omega) hθ

/-- **The finite certificate from the primes.** -/
theorem prime_certificate (Z : Spectrum ι) {S : ℝ} (hS : 0 < S) :
    ∃ C L : ℝ, 0 ≤ C ∧ 0 ≤ L ∧
      (∀ (F : Finset ℝ) (N : ℕ) (μ η : ℝ), L * η < μ →
        (∀ c, |c| ≤ C → ∃ q ∈ F, |q| ≤ C ∧ |c - q| ≤ η) →
        (∀ q ∈ F, μ ≤ truncK S q N - S / Real.sqrt Real.pi * tailB S N) →
          LambdaR Z.γ ≤ S) ∧
      (LambdaR Z.γ < S → ∃ (F : Finset ℝ) (N : ℕ) (μ η : ℝ), L * η < μ ∧
        (∀ c, |c| ≤ C → ∃ q ∈ F, |q| ≤ C ∧ |c - q| ≤ η) ∧
        ∀ q ∈ F, μ ≤ truncK S q N - S / Real.sqrt Real.pi * tailB S N) := by
  obtain ⟨C, L, hC, hL, hcert, hexist⟩ := LambdaPractised.finite_certificate Z hS
  refine ⟨C, L, hC, hL, fun F N μ η hlt hnet hval => ?_, fun hlt => ?_⟩
  · refine (hcert F μ η hlt hnet fun q hq => ?_).2
    have he := abs_le.mp (trunc_error Z hS q N)
    linarith [hval q hq]
  · obtain ⟨F, μ, η, hLη, hnet, hval⟩ := hexist hlt
    -- half the margin, gained by truncating far enough
    set μ' : ℝ := (μ + L * η) / 2 with hμ'
    have hq : 0 < S / Real.sqrt Real.pi := by positivity
    have hgap : 0 < (μ - L * η) / 2 := by linarith
    have hev := (tailB_tendsto hS).eventually
      (gt_mem_nhds (show (0 : ℝ) < ((μ - L * η) / 2) / (2 * (S / Real.sqrt Real.pi)) by positivity))
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    refine ⟨F, N, μ', η, by rw [hμ']; linarith, hnet, fun q hq' => ?_⟩
    have ht := hN N le_rfl
    have hrad : 2 * (S / Real.sqrt Real.pi * tailB S N) < (μ - L * η) / 2 := by
      have := mul_lt_mul_of_pos_left ht (show 0 < 2 * (S / Real.sqrt Real.pi) by positivity)
      rw [mul_div_cancel₀ _ (by positivity)] at this
      linarith
    have he := abs_le.mp (trunc_error Z hS q N)
    have hv := hval q hq'
    rw [hμ']
    linarith

end Topimatic.PrimeTruncation

