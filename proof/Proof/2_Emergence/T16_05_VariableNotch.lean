/- Principal attachment: T16; location: Proof.
Used by the 33 anchors: none; support of T16, imported by its link T16_47_Link (not a proved step of the path). -/
import Proof.«2_Emergence».T16_02_HalfNotchBound
import Proof.«5_The_P_cycle».«51_Barrier_for_upper_bounds».T04_05_WidthMonotonicity
import Proof.«5_The_P_cycle».«51_Barrier_for_upper_bounds».T04_01_PropositionN

/-!
# The notch ½ with a variable index

No `sorry`, no `axiom`, no
`native_decide`. One named hypothesis for the analytic part: `ExplicitFormula`. The signs computed
in balls enter as the named hypothesis `SignCertificate`, never as an axiom.

## a. A variable index from `HalfNotchBound`

`half_notch_index` gives, for each constant `S₁ > 0`, an index above `H(S₁) = Hhalf S₁`.
On the grid `S₁ = 1/(n+1)`, take for each `x` the finest grid width whose height is `≤ x`:
`S0var x = 1/(nIdx x + 1)`, `nIdx x = max {n ≤ ⌊x⌋ : H(1/(n+1)) ≤ x}`.

* `half_notch_var_index`: `IsIndex Z.γ S0var (Hhalf 1)` under `ExplicitFormula` only;
* `S0var_pos`;

## b. Gluing with W′ and `k_pos_above`

`k_pos_above` (EmergenceWPrime) uses `hS_a : ∀ x, 0 ≤ k Z.γ S_a x` only for the widths `S' > 6`,
through the heat propagation `propagation_strict`, which needs positivity at *every* centre.
The notch ½ cannot give `hS_a`: it says nothing for `|x| < H(S_a)`. But at the one centre `c`
that `k_pos_above` speaks about, the widths `S' ≥ 6` are given directly by the notch ½ at the
constant index `6`, as soon as `c ≥ H(6)`:

* `half_notch_pos`: the strict notch ½ (`0 < k`);
* `k_pos_above_cran`: `k_pos_above` without `hS_a`, for `c ≥ max(10³, H(6))`;
* `index_W_cran`: any index `S₀` that satisfies `SignCertificate` is an `IsIndex` above
  `max(10³, H(6))`, under `ExplicitFormula` only. Nothing in Lean ties that `S₀` to the `S₀(c)` of
  Theorem W (a constant `S₀ ≡ 6` would do, if `Φ(c, 6)` beats the poles).

For `10³ ≤ c < H(6)` the fact `hS_a` is still needed.
-/

open Topimatic Topimatic.HalfNotchBound Topimatic.Fine Topimatic.EmergenceBound
  Topimatic.EmergenceWPrime MeasureTheory Filter Topology

namespace Topimatic.HalfNotchThreshold

variable {ι : Type*}

/-! ## The decrease of `B` and of `H`, without the explicit formula -/

/-- `B(S) ≤ B(S₁)` for `S ≥ S₁ > 0` (summability is unconditional). -/
lemma primeB_anti' {S₁ S : ℝ} (hS₁ : 0 < S₁) (h : S₁ ≤ S) : primeB S ≤ primeB S₁ := by
  unfold primeB
  refine Summable.tsum_le_tsum (fun n => ?_) (summable_primeTerm_zero (by linarith))
    (summable_primeTerm_zero hS₁)
  unfold primeTerm
  rw [zero_mul, Real.cos_zero, mul_one, mul_one]
  apply mul_le_mul_of_nonneg_left _
    (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _))
  rw [Real.exp_le_exp]
  have h2 : S₁ ^ 2 ≤ S ^ 2 := by nlinarith
  have := sq_nonneg (Real.log n)
  nlinarith



/-! ## Chebyshev's bound on `B(S)` -/




/-! ## a. The variable index -/

section VarIndex

open Classical

/-- The finest grid width `1/(n+1)`, `n ≤ ⌊x⌋`, whose height is at most `x`. -/
noncomputable def nIdx (x : ℝ) : ℕ :=
  Nat.findGreatest (fun n : ℕ => Hhalf (1 / ((n : ℝ) + 1)) ≤ x) ⌊x⌋₊

/-- **The variable index**: `S0var x = 1/(nIdx x + 1)`. -/
noncomputable def S0var (x : ℝ) : ℝ := 1 / ((nIdx x : ℝ) + 1)

lemma S0var_pos (x : ℝ) : 0 < S0var x := by
  unfold S0var; positivity



/-- The height at the variable index: `H(S0var x) ≤ x` for `x ≥ H(1)`. -/
lemma Hhalf_S0var_le {x : ℝ} (hx : Hhalf 1 ≤ x) : Hhalf (S0var x) ≤ x := by
  unfold S0var nIdx
  exact Nat.findGreatest_spec (P := fun n : ℕ => Hhalf (1 / ((n : ℝ) + 1)) ≤ x) (m := 0)
    (Nat.zero_le _) (by simpa using hx)

/-- **The notch ½ with a variable index** (under the explicit formula only):
`k_S(c) ≥ 0` for `|c| ≥ H(1)` and `S ≥ S0var |c|`. -/
theorem half_notch_var_index (Z : Spectrum ι) (hEF : ExplicitFormula Z) :
    IsIndex Z.γ S0var (Hhalf 1) := by
  intro c hc S hS
  exact half_notch_index Z hEF (S0var_pos |c|) c (Hhalf_S0var_le hc) S hS

/-- The Hand closed at notch ½ with the variable index. -/
theorem half_notch_var (Z : Spectrum ι) (hEF : ExplicitFormula Z) :
    PincerAt Z.γ S0var (Hhalf 1) (1 / 2) :=
  (pincer_half_iff_index _ _ _).mpr (half_notch_var_index Z hEF)




end VarIndex

/-! ## b. The gluing with W′: `k_pos_above` without `hS_a` above `H(6)` -/

/-- **The strict notch ½** at a constant index: `0 < k_S(c)` for `|c| ≥ H(S₁)`, `S ≥ S₁`. -/
theorem half_notch_pos (Z : Spectrum ι) (hEF : ExplicitFormula Z) {S₁ : ℝ} (hS₁ : 0 < S₁)
    {c : ℝ} (hc : Hhalf S₁ ≤ |c|) {S : ℝ} (hS : S₁ ≤ S) : 0 < k Z.γ S c := by
  have hSpos : 0 < S := lt_of_lt_of_le hS₁ hS
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hA : 0 < Ahalf S₁ := by
    unfold Ahalf
    have := Cpsi_pos
    have := Real.log_pos (by linarith [Real.pi_gt_three] : (1 : ℝ) < Real.pi)
    have := primeB_nonneg S₁
    have : 0 < 4 * Real.sqrt Real.pi / S₁ := by positivity
    linarith
  have hc1 : 1 ≤ |c| := by
    have := Real.add_one_le_exp (2 * Ahalf S₁)
    unfold Hhalf at hc
    linarith
  have hlog : 2 * Ahalf S₁ ≤ Real.log (1 + |c|) := by
    have h := Real.log_le_log (Real.exp_pos _) hc
    rw [Real.log_exp] at h
    exact h.trans (Real.log_le_log (by linarith) (by linarith))
  have hpole : Real.exp ((1 / 4 - c ^ 2) / S ^ 2) < 1 := by
    have : 1 ≤ c ^ 2 := by rw [← sq_abs]; nlinarith
    have hneg : (1 / 4 - c ^ 2) / S ^ 2 < 0 :=
      div_neg_of_neg_of_pos (by linarith) (by positivity)
    have := Real.exp_lt_exp.mpr hneg
    rwa [Real.exp_zero] at this
  have hB := primeB_anti' hS₁ hS
  have hX : 4 * Real.sqrt Real.pi / S₁
      ≤ Real.log (1 + |c|) / 2 - Cpsi - Real.log Real.pi - 2 * primeB S := by
    unfold Ahalf at hlog; linarith
  have hq : 0 ≤ S / (2 * Real.sqrt Real.pi) := by positivity
  have hqX := mul_le_mul_of_nonneg_left hX hq
  have h2 : S / (2 * Real.sqrt Real.pi) * (4 * Real.sqrt Real.pi / S₁) = 2 * (S / S₁) := by
    field_simp
    ring
  have h3 : 1 ≤ S / S₁ := by rw [le_div_iff₀ hS₁]; linarith
  have hk := k_ge_cran Z hEF hSpos c
  linarith

/-- **`k_pos_above` without the positivity at all centres**, for `c ≥ max(10³, H(6))`.
On `[S, 6]` by Lemma W′ (as in `k_pos_above`); above `6` by the strict notch ½ at the constant
index `6`. The only number left from balls is `hcert`. -/
theorem k_pos_above_cran (Z : Spectrum ι) (hEF : ExplicitFormula Z)
    {c S : ℝ} (hc : 1000 ≤ c) (hcH : Hhalf 6 ≤ c) (h1 : 0.03 ≤ S) (h2 : S ≤ 6)
    (hcert : 4 * Real.sqrt Real.pi / 0.03 * Real.exp ((1 / 4 - c ^ 2) / 36)
      < Phi aPsi (erfcB 6) c S) :
    ∀ S', S ≤ S' → 0 < k Z.γ S' c := by
  intro S' hS'
  by_cases h6 : S' ≤ 6
  · have he0 := erfcB_nonneg 6
    have he1 : erfcB 6 < 1 := by linarith [asymB_erfcB_lt_half (by norm_num : (1 : ℝ) ≤ 6)]
    have hm := (Phi_strictMono (a := aPsi) he0 he1 hc).monotoneOn ⟨h1, h2⟩
      ⟨h1.trans hS', h6⟩ hS'
    exact k_pos_of_Phi Z hEF ClauseC.binetBound (by linarith) (by linarith)
      (lt_of_le_of_lt (poles_le hc (h1.trans hS') h6) (lt_of_lt_of_le hcert hm))
  · push Not at h6
    have hc0 : 0 ≤ c := by linarith
    exact half_notch_pos Z hEF (by norm_num) (by rwa [abs_of_nonneg hc0]) h6.le

/-- **The signs, for every centre above `H`**: the width `S₀(c)` lies in `[0.03, 6]` and the bracket `Φ`
beats the poles there. A named hypothesis, not an axiom. It is an INFINITE family of facts (one per centre
`c ≥ H`): a ball computation covers finitely many centres, and certifying it needs an argument in `c` (for
instance a monotonicity) that Lean does not provide here. -/
def SignCertificate (S₀ : ℝ → ℝ) (H : ℝ) : Prop :=
  ∀ c : ℝ, H ≤ c → 0.03 ≤ S₀ c ∧ S₀ c ≤ 6 ∧
    4 * Real.sqrt Real.pi / 0.03 * Real.exp ((1 / 4 - c ^ 2) / 36) < Phi aPsi (erfcB 6) c (S₀ c)

/-- **An index that satisfies `SignCertificate` is an index** above `max(10³, H(6))`, under the explicit
formula only: the positivity at a width `S_a` for all centres is not used. Whether the `S₀(c)` of Theorem W
satisfies `SignCertificate` is not proved here. -/
theorem index_W_cran (Z : Spectrum ι) (hEF : ExplicitFormula Z) {S₀ : ℝ → ℝ} {H : ℝ}
    (hH : 1000 ≤ H) (hH6 : Hhalf 6 ≤ H) (hcert : SignCertificate S₀ H) :
    IsIndex Z.γ S₀ H := by
  intro c hc S hS
  obtain ⟨h1, h2, h3⟩ := hcert |c| hc
  have hpos := k_pos_above_cran Z hEF (hH.trans hc) (hH6.trans hc) h1 h2 h3 S hS
  have hS0 : 0 < S := by linarith
  rcases le_total 0 c with h | h
  · rw [abs_of_nonneg h] at hpos
    exact hpos.le
  · rw [abs_of_nonpos h, k_even Z hEF hS0] at hpos
    exact hpos.le


end Topimatic.HalfNotchThreshold

