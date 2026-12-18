/- Principal attachment: T4; location: Proof.
Used by the 33 anchors: T4. -/
import Proof.«1_Framework».T01_10_Equivalences
import Proof.«5_The_P_cycle».«51_Barrier_for_upper_bounds».T04_01_PropositionN

/-!
# Corollary N′: two classes of arguments that do not close the Hand below the notch ½

The Hand is closed at notch `δ` above `H` (`HandClosedAt γ S₀ H δ`) when `k_S(c) ≥ 0` for `|c| ≥ H` and
every `S ≥ 2δ S₀(|c|)`. Below the notch ½ means `0 < δ < ½`. Two classes of arguments are defined and
shown not to establish it.

* **Class (A), the count.** A criterion that sees the zeros only through the count data
  `S ↦ ∫_ℝ k_S(c) dc` (`countData`), i.e. a predicate `C` on that function. `classA_blind`: if `C` is
  sound on the worlds of two zeros, it rejects the count data of two zeros on the line, a world that is
  closed at every notch (`pure_world_closed`). The reason is `HandChain.falseWorld_count_blind`: a pair
  `x₁ ± iδ` has count data `2S√π` for every `δ`, and a pair of deviation `¼` opens the Hand at any notch
  (`HandChain.falseWorld_thumb`).
* **Class (B), the uniform bound.** A lower bound of the shape of Theorem W,
  `log(c′/2π) − 2β(S) − E ≥ 0` with `c′ ≤ c`, `E ≥ 0`, where `β(S)` bounds the signed prime sum
  `P_S(c)` uniformly in `c ≥ H`. `classB_floor`: if the index satisfies `S₀(c) · 2√(log log c) ≤ 1 + η`
  for large `c`, with `2δ(1 + η) < 1`, the criterion fails at the width `2δ S₀(c)` for all large `c`.
  The reason is Proposition N (`HalfNotch.uniform_bound_floor`, Kronecker proved).
* `classB_contra`: the contrapositive. A criterion of that shape that holds at `(2δ S₀(c), c)`, `c` large,
  has a `β` that is not a bound of `P_S` uniform in `c ≥ H`.

Named hypothesis: `PrimeNumberTheorem`, for (B) only. Class (A) is proved without hypothesis.
These statements bound two classes of arguments; they prove no notch below ½ and say nothing of RH.
No `sorry`, no `axiom`.
-/

open Topimatic MeasureTheory Filter Topology

noncomputable section

namespace Topimatic.NPrime

variable {ι : Type*}

/-! ## Class (A): the count -/

/-- **The count data** of a world: `S ↦ ∫_ℝ k_S(c) dc` for `S > 0`, and `0` otherwise. A criterion of
class (A) is a predicate on this function. -/
def countData (γ : ι → ℂ) (S : ℝ) : ℝ := if 0 < S then ∫ c : ℝ, k γ S c else 0

/-- Every pair `x₁ ± iδ` has the same count data, whatever `x₁` and `δ`. -/
theorem countData_falseWorld (x₁ δ : ℝ) :
    countData (HandChain.falseWorld x₁ δ) = fun S => if 0 < S then 2 * (S * Real.sqrt Real.pi) else 0 := by
  funext S
  unfold countData
  split_ifs with h
  · exact HandChain.falseWorld_count_blind x₁ δ h
  · rfl

/-- Two zeros on the line at `x₁` form a pure world. -/
theorem pure_world_pure (x₁ : ℝ) : Pure (HandChain.falseWorld x₁ 0) := by
  intro i
  fin_cases i <;> simp [HandChain.falseWorld]

/-- Two zeros on the line close the Hand at every notch. -/
theorem pure_world_closed (x₁ : ℝ) (S₀ : ℝ → ℝ) (H δ : ℝ) :
    HandClosedAt (HandChain.falseWorld x₁ 0) S₀ H δ :=
  fun c _ S _ => k_nonneg_of_pure _ (pure_world_pure x₁) S c

/-- **A pair of deviation `¼` opens the Hand at every notch.** For every index `S₀`, height `H` and notch
`δ`, some pair `x₁ ± i/4` has `k_S(c) < 0` at a centre `|c| ≥ H` and a width `S ≥ 2δ S₀(|c|)`. -/
theorem quarter_pair_opens (S₀ : ℝ → ℝ) (H δ : ℝ) :
    ∃ x₁ : ℝ, ¬ HandClosedAt (HandChain.falseWorld x₁ (1 / 4)) S₀ H δ := by
  set c := |H| with hc_def
  have hc0 : 0 ≤ c := abs_nonneg H
  set a := 2 * δ * S₀ |c| with ha_def
  set t := Real.pi * a ^ 2 / (2 * (1 / 4)) + 1 with ht_def
  have hpi := Real.pi_pos
  have ht : 0 < t := by positivity
  set S := Real.sqrt (2 * t * (1 / 4) / Real.pi) with hS_def
  have hS : 0 < S := Real.sqrt_pos.mpr (by positivity)
  have hS2 : S ^ 2 = 2 * t * (1 / 4) / Real.pi := Real.sq_sqrt (by positivity)
  have hneg := HandChain.falseWorld_thumb (x₁ := c + t) (δ := 1 / 4) (by norm_num) ht hS hS2
  rw [add_sub_cancel_right] at hneg
  refine ⟨c + t, fun hclosed => ?_⟩
  have hH : H ≤ |c| := by rw [hc_def, abs_abs]; exact le_abs_self H
  have haS : a ≤ S := by
    refine le_trans (le_abs_self a) (Real.abs_le_sqrt ?_)
    have : 2 * t * (1 / 4) / Real.pi = a ^ 2 + 1 / (2 * Real.pi) := by
      rw [ht_def]; field_simp; ring
    rw [this]
    have : 0 < 1 / (2 * Real.pi) := by positivity
    linarith
  exact absurd (hclosed c hH S haS) (not_le.mpr hneg)

/-- **Class (A) is blind** (Corollary N′, part A). Let `C` be any predicate on count data. If `C` is
sound on the worlds of two zeros — `C (countData γ)` implies the Hand closed at notch `δ` — then `C`
rejects the count data of two zeros on the line, a world closed at every notch. No criterion of class (A)
establishes the Hand at any notch for any world with that count data. -/
theorem classA_blind (S₀ : ℝ → ℝ) (H δ : ℝ) (C : (ℝ → ℝ) → Prop)
    (hsound : ∀ γ : Fin 2 → ℂ, C (countData γ) → HandClosedAt γ S₀ H δ) (x₀ : ℝ) :
    ¬ C (countData (HandChain.falseWorld x₀ 0)) := by
  intro hC
  obtain ⟨x₁, hopen⟩ := quarter_pair_opens S₀ H δ
  refine hopen (hsound _ ?_)
  rw [countData_falseWorld] at hC ⊢
  exact hC

/-! ## Class (B): the bound uniform in the centre -/

lemma sqrt_loglog_pos {c : ℝ} (hc : 3 ≤ c) : 0 < Real.sqrt (Real.log (Real.log c)) := by
  have hc0 : 0 < c := by linarith
  have h1 : 1 < Real.log c := by
    rw [Real.lt_log_iff_exp_lt hc0]
    linarith [Real.exp_one_lt_d9]
  exact Real.sqrt_pos.mpr (Real.log_pos h1)

/-- **Class (B) stops at the notch ½** (Corollary N′, part B; prime number theorem). Let the index
satisfy `0 < S₀(c)` and `S₀(c) · 2√(log log c) ≤ 1 + η` for `c ≥ c₁`, with `0 < δ` and `2δ(1 + η) < 1`.
Then for all large `c`, no criterion of the shape of Theorem W fed by a bound `β` of the prime sum uniform
in the centre holds at the width `2δ S₀(c)`: `log(c′/2π) − 2β(2δS₀(c)) − E < 0` for every `c′ ≤ c`,
`E ≥ 0`. -/
theorem classB_floor (hP : PrimeNumberTheorem) {δ η : ℝ} (hδ : 0 < δ) (hδη : 2 * δ * (1 + η) < 1)
    {S₀ : ℝ → ℝ} {c₁ : ℝ}
    (hS₀ : ∀ c, c₁ ≤ c → 0 < S₀ c ∧ S₀ c * (2 * Real.sqrt (Real.log (Real.log c))) ≤ 1 + η) :
    ∃ c₀ : ℝ, ∀ (β : ℝ → ℝ) (H : ℝ), (∀ S : ℝ, 0 < S → ∀ c, H ≤ c → primeSum S c ≤ β S) →
      ∀ c : ℝ, c₀ ≤ c → ∀ c' E : ℝ, 0 < c' → c' ≤ c → 0 ≤ E →
        ¬ (0 ≤ Real.log (c' / (2 * Real.pi)) - 2 * β (2 * δ * S₀ c) - E) := by
  set ε := (1 - 2 * δ * (1 + η)) / 2 with hε_def
  have hε : 0 < ε := by rw [hε_def]; linarith
  obtain ⟨c₂, hc₂⟩ := HalfNotch.uniform_bound_floor hP ε hε
  refine ⟨max (max c₂ c₁) 3, fun β H hβ c hc c' E hc' hc'c hE hcrit => ?_⟩
  have hc2 : c₂ ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc
  have hc1 : c₁ ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have hc3 : 3 ≤ c := le_trans (le_max_right _ _) hc
  obtain ⟨hpos, hup⟩ := hS₀ c hc1
  have hr := sqrt_loglog_pos hc3
  set r := Real.sqrt (Real.log (Real.log c)) with hr_def
  have hSpos : 0 < 2 * δ * S₀ c := by positivity
  have hlow := hc₂ β H hβ c hc2 (2 * δ * S₀ c) hSpos c' E hc' hc'c hE hcrit
  rw [div_le_iff₀ (by positivity)] at hlow
  have hmul : 2 * δ * (S₀ c * (2 * r)) ≤ 2 * δ * (1 + η) :=
    mul_le_mul_of_nonneg_left hup (by positivity)
  have : 2 * δ * S₀ c * (2 * r) = 2 * δ * (S₀ c * (2 * r)) := by ring
  rw [hε_def] at hlow
  linarith


/-- **The contrapositive of (B).** Under the hypotheses of `classB_floor`, for large `c`, a criterion of the
shape of Theorem W that holds at the width `2δ S₀(c)` has a `β` that does not bound `P_S` uniformly in
`c ≥ H`: at some width `S > 0` and centre `c″ ≥ H`, `P_S(c″) > β(S)`. -/
theorem classB_contra (hP : PrimeNumberTheorem) {δ η : ℝ} (hδ : 0 < δ) (hδη : 2 * δ * (1 + η) < 1)
    {S₀ : ℝ → ℝ} {c₁ : ℝ}
    (hS₀ : ∀ c, c₁ ≤ c → 0 < S₀ c ∧ S₀ c * (2 * Real.sqrt (Real.log (Real.log c))) ≤ 1 + η) :
    ∃ c₀ : ℝ, ∀ (β : ℝ → ℝ) (H c c' E : ℝ), c₀ ≤ c → 0 < c' → c' ≤ c → 0 ≤ E →
      0 ≤ Real.log (c' / (2 * Real.pi)) - 2 * β (2 * δ * S₀ c) - E →
        ∃ S : ℝ, 0 < S ∧ ∃ c'' : ℝ, H ≤ c'' ∧ β S < primeSum S c'' := by
  obtain ⟨c₀, hc₀⟩ := classB_floor hP hδ hδη hS₀
  refine ⟨c₀, fun β H c c' E hc hc' hc'c hE hcrit => ?_⟩
  by_contra hno
  push Not at hno
  exact hc₀ β H (fun S hS c'' hc'' => hno S hS c'' hc'') c hc c' E hc' hc'c hE hcrit

/-! ## Corollary N′ -/


end Topimatic.NPrime

