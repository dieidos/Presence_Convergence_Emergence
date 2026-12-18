/- Principal attachment: T4; location: Proof.
Used by the 33 anchors: T4. -/
import Proof.«2_Emergence».T16_03_CertifiedBounds
import Proof.«2_Emergence».T16_04_StrictPropagation
import Proof.«5_The_P_cycle».«54_Almost_all_centres».A04_01_AnalyticBounds
import Proof.«5_The_P_cycle».«51_Barrier_for_upper_bounds».T04_01_PropositionN

/-!
# Theorem E: the instance of Lemma W′ and the enclosure of `S₀`

No `sorry`, no `axiom`.
Lemma W′ at `κ = 6`, `c ≥ 10³`, `0.03 ≤ S ≤ 6` is proved outright. The values of `S₀(c)` remain
computed in balls: they enter as hypotheses of `S0_enclosure`.
-/

open Topimatic Topimatic.Fine Topimatic.EmergenceBound

namespace Topimatic.EmergenceWPrime

lemma log2_lo : (0.6931 : ℝ) < Real.log 2 := by
  have := Real.log_two_gt_d9; linarith

lemma log2_hi : Real.log 2 < 0.6932 := by
  have := Real.log_two_lt_d9; linarith

/-- The coefficient of the gain: `(log 2)³/√2 ≥ 0.235`. -/
lemma coef_ge : (0.235 : ℝ) ≤ Real.log 2 ^ 3 / Real.sqrt 2 := by
  have h1 := log2_lo
  have hs : Real.sqrt 2 ≤ 1.4143 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hs0 : 0 < Real.sqrt 2 := by positivity
  rw [le_div_iff₀ hs0]
  have h3 : (0.6931 : ℝ) ^ 3 ≤ Real.log 2 ^ 3 := pow_le_pow_left₀ (by norm_num) h1.le 3
  nlinarith

lemma exp_neg_nat_ge (n : ℕ) : 1 / (2.7183 : ℝ) ^ n ≤ Real.exp (-(n : ℝ)) := by
  rw [Real.exp_neg, ← Real.exp_one_pow n, ← one_div]
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  apply pow_le_pow_left₀ (Real.exp_pos _).le
  have := Real.exp_one_lt_d9
  linarith

/-- The gain exceeds `0.0065` on `[0.03, 6]`. -/
theorem gain_ge {S : ℝ} (h1 : 0.03 ≤ S) (h2 : S ≤ 6) :
    (0.0065 : ℝ) < S * (Real.log 2 ^ 3 / Real.sqrt 2) * Real.exp (-(S ^ 2 * Real.log 2 ^ 2) / 4) := by
  have hc := coef_ge
  have hL2 : Real.log 2 ^ 2 ≤ 0.4806 := by
    have h := pow_le_pow_left₀ (by linarith [log2_lo]) log2_hi.le 2
    norm_num at h ⊢
    linarith
  have hL0 : 0 ≤ Real.log 2 ^ 2 := by positivity
  have hS0 : 0 < S := by linarith
  have hsq0 : 0 ≤ S ^ 2 := by positivity
  -- a lower bound `E` of the exponential on a piece, with `S ≥ s₀`, closes the piece
  have close : ∀ s₀ E : ℝ, 0 < s₀ → 0 < E → s₀ ≤ S → 0.0065 < s₀ * 0.235 * E →
      E ≤ Real.exp (-(S ^ 2 * Real.log 2 ^ 2) / 4) →
      (0.0065 : ℝ) < S * (Real.log 2 ^ 3 / Real.sqrt 2) * Real.exp (-(S ^ 2 * Real.log 2 ^ 2) / 4) := by
    intro s₀ E hs hE hsS hnum hEe
    have a1 : s₀ * 0.235 ≤ S * (Real.log 2 ^ 3 / Real.sqrt 2) :=
      mul_le_mul hsS hc (by norm_num) hS0.le
    have a2 := mul_le_mul a1 hEe hE.le (by positivity)
    linarith
  -- the exponent, against an integer
  have byNat : ∀ n : ℕ, S ^ 2 * Real.log 2 ^ 2 / 4 ≤ n →
      1 / (2.7183 : ℝ) ^ n ≤ Real.exp (-(S ^ 2 * Real.log 2 ^ 2) / 4) := by
    intro n hn
    refine (exp_neg_nat_ge n).trans (Real.exp_le_exp.mpr ?_)
    linarith [neg_div (4 : ℝ) (S ^ 2 * Real.log 2 ^ 2)]
  have hprod : ∀ B : ℝ, S ^ 2 ≤ B → S ^ 2 * Real.log 2 ^ 2 / 4 ≤ B * 0.4806 / 4 := by
    intro B hB
    have := mul_le_mul hB hL2 hL0 (by linarith)
    linarith
  by_cases c1 : S ≤ 0.1
  · refine close 0.03 0.99 (by norm_num) (by norm_num) h1 (by norm_num) ?_
    have ht := hprod 0.01 (by nlinarith)
    have := Real.add_one_le_exp (-(S ^ 2 * Real.log 2 ^ 2) / 4)
    have e : -(S ^ 2 * Real.log 2 ^ 2) / 4 = -(S ^ 2 * Real.log 2 ^ 2 / 4) := by ring
    rw [e] at this ⊢
    norm_num at ht
    linarith
  push Not at c1
  by_cases c2 : S ≤ 2
  · refine close 0.1 (1 / 2.7183 ^ 1) (by norm_num) (by norm_num) c1.le (by norm_num) ?_
    exact byNat 1 (by have := hprod 4 (by nlinarith); norm_num at this ⊢; linarith)
  push Not at c2
  by_cases c3 : S ≤ 3
  · refine close 2 (1 / 2.7183 ^ 2) (by norm_num) (by norm_num) c2.le (by norm_num) ?_
    exact byNat 2 (by have := hprod 9 (by nlinarith); norm_num at this ⊢; linarith)
  push Not at c3
  by_cases c4 : S ≤ 5
  · refine close 3 (1 / 2.7183 ^ 4) (by norm_num) (by norm_num) c3.le (by norm_num) ?_
    exact byNat 4 (by have := hprod 25 (by nlinarith); norm_num at this ⊢; linarith)
  push Not at c4
  refine close 5 (1 / 2.7183 ^ 5) (by norm_num) (by norm_num) c4.le (by norm_num) ?_
  exact byNat 5 (by have := hprod 36 (by nlinarith); norm_num at this ⊢; linarith)

/-- The loss stays under `0.0065` for `κ = 6`, `c ≥ 10³`, `S ≤ 6`. -/
theorem loss_lt {e c S : ℝ} (he0 : 0 ≤ e) (_he1 : e < 1) (hc : 1000 ≤ c) (hS : S ≤ 6) :
    (1 - e) * 6 * (1 / (c - 6 * S) + 1 / (c - 6 * S) ^ 2) < 0.0065 := by
  set x := c - 6 * S with hx
  have hx0 : (964 : ℝ) ≤ x := by rw [hx]; linarith
  have hxp : 0 < x := by linarith
  have h1 : 1 / x ≤ 1 / 964 := one_div_le_one_div_of_le (by norm_num) hx0
  have h2 : 1 / x ^ 2 ≤ 1 / 964 ^ 2 :=
    one_div_le_one_div_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) hx0 2)
  have hs : 0 ≤ 1 / x + 1 / x ^ 2 := by positivity
  have hb : 1 / x + 1 / x ^ 2 ≤ 0.00104 := by norm_num at h1 h2 ⊢; linarith
  have : (1 - e) * 6 * (1 / x + 1 / x ^ 2) ≤ 6 * (1 / x + 1 / x ^ 2) := by
    apply mul_le_mul_of_nonneg_right _ hs
    nlinarith
  linarith

/-- The bracket of Lemma W′, with the true `B(S)`. -/
noncomputable def Phi (a e c S : ℝ) : ℝ := fine a e (c - 6 * S) - 2 * primeB S

/-- **Lemma W′, at `κ = 6`, `c ≥ 10³`, `0.03 ≤ S ≤ 6`.** No hypothesis beyond `0 ≤ e < 1`. -/
theorem Phi_strictMono {a e c : ℝ} (he0 : 0 ≤ e) (he1 : e < 1) (hc : 1000 ≤ c) :
    StrictMonoOn (Phi a e c) (Set.Icc 0.03 6) := by
  intro S₁ h1 S₂ h2 h12
  unfold Phi
  refine lemma_W_prime he1 (by linarith [h1.1]) h12 (fun S hS => ?_) (fun S hS => ?_)
  · have := hS.2.trans h2.2
    linarith
  · have hS0 : (0.03 : ℝ) ≤ S := h1.1.trans hS.1
    have hS6 : S ≤ 6 := hS.2.trans h2.2
    exact (loss_lt he0 he1 hc hS6).trans (gain_ge hS0 hS6)

/-- **`S₀(c)`, as an implication.** Two certified signs enclose it, and there is at most one root:
`Φ` is positive above `S_up` and non-positive below `S_lo`. The two signs are computed in balls. -/
theorem S0_enclosure {a e c S_lo S_up : ℝ} (he0 : 0 ≤ e) (he1 : e < 1) (hc : 1000 ≤ c)
    (hlo : S_lo ∈ Set.Icc (0.03 : ℝ) 6) (hup : S_up ∈ Set.Icc (0.03 : ℝ) 6)
    (hneg : Phi a e c S_lo ≤ 0) (hpos : 0 < Phi a e c S_up) :
    S_lo < S_up ∧
      (∀ S ∈ Set.Icc S_up 6, 0 < Phi a e c S) ∧
      (∀ S ∈ Set.Icc (0.03 : ℝ) S_lo, Phi a e c S ≤ 0) ∧
      (∀ S ∈ Set.Icc (0.03 : ℝ) 6, ∀ S' ∈ Set.Icc (0.03 : ℝ) 6,
        Phi a e c S = 0 → Phi a e c S' = 0 → S = S') := by
  have hm := Phi_strictMono (a := a) he0 he1 hc
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_contra h
    push Not at h
    have := hm.monotoneOn hup hlo h
    linarith
  · intro S hS
    have := hm.monotoneOn hup ⟨hup.1.trans hS.1, hS.2⟩ hS.1
    linarith
  · intro S hS
    have := hm.monotoneOn ⟨hS.1, hS.2.trans hlo.2⟩ hlo hS.2
    linarith
  · intro S hS S' hS' h h'
    exact hm.injOn hS hS' (h.trans h'.symm)

/-- A positive `Φ` beating the poles gives a positive translate, at `κ = 6`. -/
theorem k_pos_of_Phi {ι : Type*} (Z : Spectrum ι) (hEF : ExplicitFormula Z) (hB : BinetBound)
    {c S : ℝ} (hS : 0 < S) (hc : 2 ≤ c - 6 * S)
    (h : 4 * Real.sqrt Real.pi / S * Real.exp ((1 / 4 - c ^ 2) / S ^ 2)
      < Phi aPsi (erfcB 6) c S) : 0 < k Z.γ S c := by
  refine k_pos_of_bracket Z hEF hB hS (by norm_num : (1 : ℝ) ≤ 6) hc le_rfl ?_
  unfold bracket
  unfold Phi at h
  linarith

/-! ## `S₀(c)` as an implication, all larger widths -/

/-- The poles on `[0.03, 6]`, by one number. -/
lemma poles_le {c S : ℝ} (hc : 1000 ≤ c) (h1 : 0.03 ≤ S) (h2 : S ≤ 6) :
    4 * Real.sqrt Real.pi / S * Real.exp ((1 / 4 - c ^ 2) / S ^ 2)
      ≤ 4 * Real.sqrt Real.pi / 0.03 * Real.exp ((1 / 4 - c ^ 2) / 36) := by
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hS0 : 0 < S := by linarith
  have hneg : 1 / 4 - c ^ 2 ≤ 0 := by nlinarith
  have hsq : S ^ 2 ≤ 36 := by nlinarith
  have hexp : Real.exp ((1 / 4 - c ^ 2) / S ^ 2) ≤ Real.exp ((1 / 4 - c ^ 2) / 36) := by
    apply Real.exp_le_exp.mpr
    have hS2 : 0 < S ^ 2 := by positivity
    rw [div_le_div_iff₀ hS2 (by norm_num)]
    nlinarith
  have hfac : 4 * Real.sqrt Real.pi / S ≤ 4 * Real.sqrt Real.pi / 0.03 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) h1
  exact mul_le_mul hfac hexp (Real.exp_pos _).le (by positivity)

/-- **The certificate at `(S, c)` gives every larger width.** On `[S, 6]` by Lemma W′; above the
admissible width `S_a` by the strict Corollary H.1. The numbers `hcert` and `hS_a` come from balls. -/
theorem k_pos_above {ι : Type*} (Z : Spectrum ι) (hEF : ExplicitFormula Z)
    {c S S_a : ℝ} (hc : 1000 ≤ c) (h1 : 0.03 ≤ S) (h2 : S ≤ 6) (hSa0 : 0 < S_a) (hSa6 : S_a ≤ 6)
    (hS_a : ∀ x, 0 ≤ k Z.γ S_a x)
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
    exact EmergenceStrict.propagation_strict Z hEF hSa0 (by linarith) hS_a c

/-! ## The remainder of `R` -/

/-! ## Controls: what fails without a hypothesis -/

/-- `gain_ge` needs `0.03 ≤ S`: at `S = 0` the gain vanishes. -/
example : ¬ ∀ S : ℝ, S ≤ 6 → (0.0065 : ℝ)
    < S * (Real.log 2 ^ 3 / Real.sqrt 2) * Real.exp (-(S ^ 2 * Real.log 2 ^ 2) / 4) := by
  intro h
  have := h 0 (by norm_num)
  norm_num at this

/-- `loss_lt` needs `c ≥ 10³`: at `c = 7`, `S = 1`, `e = 0`, the loss is `12`. -/
example : ¬ ∀ c S e : ℝ, 0 ≤ e → e < 1 → S ≤ 6 →
    (1 - e) * 6 * (1 / (c - 6 * S) + 1 / (c - 6 * S) ^ 2) < 0.0065 := by
  intro h
  have := h 7 1 0 le_rfl (by norm_num) (by norm_num)
  norm_num at this

/-- The domination is needed: a single mass after `N = 0`, with `t = 0`. -/
example : ¬ ∀ f : ℕ → ℝ, (∀ j, 0 ≤ f j) → Summable f →
    ∑' j, f j ≤ ∑ j ∈ Finset.range 1, f j + 0 * ((0 : ℝ) * (2 - 0) / (1 - 0) ^ 2) := by
  intro h
  have hf := h (fun j => if j = 1 then 1 else 0)
    (fun j => by dsimp only; split_ifs <;> norm_num)
    (summable_of_ne_finset_zero (s := {1}) (fun j hj => by simpa using hj))
  rw [tsum_ite_eq] at hf
  norm_num at hf

end Topimatic.EmergenceWPrime

