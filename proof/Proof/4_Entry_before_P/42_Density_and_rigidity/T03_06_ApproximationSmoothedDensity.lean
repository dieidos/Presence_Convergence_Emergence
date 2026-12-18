/- Principal attachment: T3; location: Proof.
Used by the 33 anchors: none (Lemma T.2, consequence: the smoothed densities converge). -/
import Proof.«4_Entry_before_P».«42_Density_and_rigidity».T03_01_OneWidthDensity

/-! # Lemma T.2, consequence: the smoothed densities converge

Fix `S > 0` and an even, real, smooth, compactly supported `f`, with transform `f̂ = PW f`. There are
finite combinations `G_n` of the wheels `F_{S,c}` with real coefficients such that
`Σ_ρ G_n(γ_ρ)² → Σ_ρ f̂(γ_ρ)²`, for every spectrum. Hence, if the smoothed density is non-negative on
every combination of wheels at the width `S`, then `Σ_ρ f̂(γ_ρ)² ≥ 0`.
Proof: Lemma T.2 (`approximation`) with the weight `(1 + |z|)²`, the bound
`|G_n² − f̂²| ≤ ε_n (1 + |γ|)^{−2} (2|f̂(γ)| + ε_n)` (`Q_le_of_close`, both ways), and
`Σ_ρ (1 + |γ_ρ|)^{−4} < ∞` (`zeroCount`). No `sorry`, no `axiom`. -/

open Complex Filter Topology

namespace Topimatic

variable {ι : Type*}

/-- A finite combination of wheels decays like `(1 + |z|)^{−2}` on the strip. -/
lemma comb_decay (S : ℝ) (hS : 0 < S) (cs : Finset ℝ) (a : ℝ → ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ z : ℂ, |z.im| ≤ 1 / 2 → (1 + ‖z‖) ^ 2 * ‖comb S cs a z‖ ≤ C := by
  choose Cw hCw0 hCw using fun c : ℝ => wheel_decay S c hS
  refine ⟨∑ c ∈ cs, |a c| * Cw c, Finset.sum_nonneg fun c _ => mul_nonneg (abs_nonneg _) (hCw0 c), fun z hz => ?_⟩
  unfold comb
  calc (1 + ‖z‖) ^ 2 * ‖∑ c ∈ cs, (a c : ℂ) * F S c z‖
      ≤ (1 + ‖z‖) ^ 2 * ∑ c ∈ cs, ‖(a c : ℂ) * F S c z‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ = ∑ c ∈ cs, |a c| * ((1 + ‖z‖) ^ 2 * ‖F S c z‖) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]; ring
    _ ≤ ∑ c ∈ cs, |a c| * Cw c :=
        Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hCw c z hz) (abs_nonneg _)

/-- The transform of an even, real, smooth, compactly supported `f` decays like `(1 + |z|)^{−2}`
on the strip (through Lemma T.2 at `ε = 1`). -/
lemma PW_decay_of_smooth (S : ℝ) (hS : 0 < S) (f : ℝ → ℝ) (hf : ∀ n : ℕ, ContDiff ℝ n f)
    (hc : HasCompactSupport f) (heven : ∀ ξ, f (-ξ) = f ξ) :
    ∃ C, 0 ≤ C ∧ ∀ z : ℂ, |z.im| ≤ 1 / 2 →
      (1 + ‖z‖) ^ 2 * ‖PW (fun ξ => (f ξ : ℂ)) z‖ ≤ C := by
  obtain ⟨cs, a, ha⟩ := approximation S hS f hf hc heven 1 one_pos
  obtain ⟨C, hC0, hC⟩ := comb_decay S hS cs a
  refine ⟨C + 1, by linarith, fun z hz => ?_⟩
  have h1 := ha z hz
  have h2 := hC z hz
  have htri : ‖PW (fun ξ => (f ξ : ℂ)) z‖
      ≤ ‖comb S cs a z‖ + ‖comb S cs a z - PW (fun ξ => (f ξ : ℂ)) z‖ := by
    have := norm_sub_le (comb S cs a z) (comb S cs a z - PW (fun ξ => (f ξ : ℂ)) z)
    rwa [sub_sub_cancel] at this
  have hW : 0 ≤ (1 + ‖z‖) ^ 2 := by positivity
  have := mul_le_mul_of_nonneg_left htri hW
  linarith

/-- **Lemma T.2, consequence: the smoothed densities converge.** -/
theorem approximation_smoothedDensity_tendsto (Z : Spectrum ι) (S : ℝ) (hS : 0 < S) (f : ℝ → ℝ)
    (hf : ∀ n : ℕ, ContDiff ℝ n f) (hc : HasCompactSupport f) (heven : ∀ ξ, f (-ξ) = f ξ) :
    ∃ cs : ℕ → Finset ℝ, ∃ a : ℕ → ℝ → ℝ,
      Tendsto (fun n => Q Z.γ (comb S (cs n) (a n))) atTop
        (𝓝 (Q Z.γ (PW (fun ξ => (f ξ : ℂ))))) := by
  set H : ℂ → ℂ := PW (fun ξ => (f ξ : ℂ)) with hH
  choose cs a ha using fun n : ℕ =>
    approximation S hS f hf hc heven (1 / ((n : ℝ) + 1)) (by positivity)
  refine ⟨cs, a, ?_⟩
  -- the weights `u_ρ = (1 + |γ_ρ|)^{−2}`
  set u : ι → ℝ := fun i => ((1 + ‖Z.γ i‖) ^ 2)⁻¹ with hu
  have hu0 : ∀ i, 0 ≤ u i := fun i => by simp only [hu]; positivity
  have hus : Summable (fun i => u i ^ 2) := by
    refine Summable.of_nonneg_of_le (fun i => sq_nonneg _) (fun i => ?_) (zeroCount Z)
    have e : u i ^ 2 = (((1 + ‖Z.γ i‖) ^ 2) ^ 2)⁻¹ := by simp only [hu, inv_pow]
    rw [e]
    apply inv_anti₀ (by positivity)
    have : 1 + ‖Z.γ i‖ ^ 2 ≤ (1 + ‖Z.γ i‖) ^ 2 := by nlinarith [norm_nonneg (Z.γ i)]
    exact pow_le_pow_left₀ (by positivity) this 2
  set W := ∑' i, u i ^ 2 with hW
  have hW0 : 0 ≤ W := tsum_nonneg fun i => sq_nonneg _
  have hstrip : ∀ i, |(Z.γ i).im| ≤ 1 / 2 := fun i => (Z.strip i).le
  have hpow : ∀ i, 0 < (1 + ‖Z.γ i‖) ^ 2 := fun i => by positivity
  -- the decay of `f̂`
  obtain ⟨C, hC0, hC⟩ := PW_decay_of_smooth S hS f hf hc heven
  have hHu : ∀ i, ‖H (Z.γ i)‖ ≤ C * u i := fun i => by
    simp only [hu]
    rw [← div_eq_mul_inv, le_div_iff₀ (hpow i), mul_comm]
    exact hC _ (hstrip i)
  -- closeness on the zeros
  set ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hε
  have hε0 : ∀ n, 0 ≤ ε n := fun n => by simp only [hε]; positivity
  have hε1 : ∀ n, ε n ≤ 1 := fun n => by
    simp only [hε]; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hclose : ∀ n i, ‖comb S (cs n) (a n) (Z.γ i) - H (Z.γ i)‖ ≤ ε n * u i := fun n i => by
    simp only [hu]
    rw [← div_eq_mul_inv, le_div_iff₀ (hpow i), mul_comm]
    exact ha n _ (hstrip i)
  have hGu : ∀ n i, ‖comb S (cs n) (a n) (Z.γ i)‖ ≤ (C + 1) * u i := fun n i => by
    have h1 := hclose n i
    have h2 := hHu i
    have h3 : ‖comb S (cs n) (a n) (Z.γ i)‖
        ≤ ‖H (Z.γ i)‖ + ‖comb S (cs n) (a n) (Z.γ i) - H (Z.γ i)‖ := by
      have := norm_add_le (H (Z.γ i)) (comb S (cs n) (a n) (Z.γ i) - H (Z.γ i))
      rwa [add_sub_cancel] at this
    nlinarith [hε1 n, hu0 i]
  have hup : ∀ n, Q Z.γ (comb S (cs n) (a n)) ≤ Q Z.γ H + ε n * (2 * C + ε n) * W := fun n =>
    Q_le_of_close Z.γ H (comb S (cs n) (a n)) u hu0 hus C (ε n) (hε0 n) hHu (hclose n)
  have hlo : ∀ n, Q Z.γ H ≤ Q Z.γ (comb S (cs n) (a n)) + ε n * (2 * (C + 1) + ε n) * W :=
    fun n => Q_le_of_close Z.γ (comb S (cs n) (a n)) H u hu0 hus (C + 1) (ε n) (hε0 n) (hGu n)
      (fun i => by rw [norm_sub_rev]; exact hclose n i)
  -- the bound tends to `0`
  have hεt : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hb : Tendsto (fun n => ε n * (2 * (C + 1) + ε n) * W) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => 2 * (C + 1) + ε n) atTop (𝓝 (2 * (C + 1) + 0)) :=
      (tendsto_const_nhds (x := 2 * (C + 1))).add hεt
    have h2 := (hεt.mul h1).mul_const W
    simpa using h2
  have hb' : ∀ n, ε n * (2 * C + ε n) * W ≤ ε n * (2 * (C + 1) + ε n) * W := fun n => by
    have := hε0 n
    have : ε n * (2 * C + ε n) ≤ ε n * (2 * (C + 1) + ε n) := by nlinarith
    exact mul_le_mul_of_nonneg_right this hW0
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hb
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · linarith [hlo n]
  · linarith [hup n, hb' n]

/-- **Lemma T.2, consequence: positivity on the wheels gives positivity on the even real class.**
If `Σ_ρ G(γ_ρ)² ≥ 0` for every combination of wheels at the width `S`, then `Σ_ρ f̂(γ_ρ)² ≥ 0`. -/
theorem smoothedDensity_nonneg_of_wheels (Z : Spectrum ι) (S : ℝ) (hS : 0 < S)
    (hpos : ∀ (cs : Finset ℝ) (a : ℝ → ℝ), 0 ≤ Q Z.γ (comb S cs a)) (f : ℝ → ℝ)
    (hf : ∀ n : ℕ, ContDiff ℝ n f) (hc : HasCompactSupport f) (heven : ∀ ξ, f (-ξ) = f ξ) :
    0 ≤ Q Z.γ (PW (fun ξ => (f ξ : ℂ))) := by
  obtain ⟨cs, a, ht⟩ := approximation_smoothedDensity_tendsto Z S hS f hf hc heven
  exact ge_of_tendsto' ht fun n => hpos (cs n) (a n)


end Topimatic
