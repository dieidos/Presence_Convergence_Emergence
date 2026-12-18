/- Principal attachment: T4; location: Proof.
Used by the 33 anchors: T4. -/
import Proof.«5_The_P_cycle».«51_Barrier_for_upper_bounds».T04_05_WidthMonotonicity
import Proof.«5_The_P_cycle».«51_Barrier_for_upper_bounds».T04_01_PropositionN

/-!
# Lemma W′ by its law: the domain where the gain beats the loss

No `sorry`, no `axiom`.

Lemma W′ is stated in `EmergenceBound.lemma_W_prime` on any interval of widths where the gain of
`n = 2` beats the loss of the bracket. This file names that condition, the domain `WDom κ e c S`,
and derives from it what `EmergenceWPrime` states on the fixed rectangle `[0.03, 6] × [10³, ∞)`:

* `W_prime_of_dom`: the bracket grows strictly on every interval inside the domain;
* `dom_mono_c`: the domain grows with the centre `c` (the loss decreases in `c`);
* `not_dom_zero`: the width `0` is never in the domain (the gain vanishes there), so its lower
  edge, `S_min(c)`, is strictly positive;
* `dom_witness`: at `κ = 6`, `[0.03, 6]` lies in the domain at `c = 10³`. Since
  `S_min(10³) < 0.0256 < 0.03`, the numbers `0.03, 6, 10³` are a certified witness of the law, not
  hypotheses of the theory;
* `Phi_strictMono_derived`: `EmergenceWPrime.Phi_strictMono`, recovered from the law;
* `k_pos_above_dom`: `EmergenceWPrime.k_pos_above` on any interval `[s₁, s₂]` inside the domain.
-/

open Topimatic Topimatic.Fine Topimatic.EmergenceBound Topimatic.EmergenceWPrime

namespace Topimatic.EmergenceWDomain

/-- The gain of `n = 2`: `S (log 2)³ 2^{−1/2} e^{−S²(log 2)²/4}`. -/
noncomputable def gain (S : ℝ) : ℝ :=
  S * (Real.log 2 ^ 3 / Real.sqrt 2) * Real.exp (-(S ^ 2 * Real.log 2 ^ 2) / 4)

/-- The loss of the bracket: `(1 − e) κ (1/x + 1/x²)`, `x = c − κS`. -/
noncomputable def loss (κ e c S : ℝ) : ℝ :=
  (1 - e) * κ * (1 / (c - κ * S) + 1 / (c - κ * S) ^ 2)

/-- **The domain of Lemma W′**, its law: the window fits, and the gain beats the loss. -/
def WDom (κ e c S : ℝ) : Prop := 0 < c - κ * S ∧ loss κ e c S < gain S

/-- **Lemma W′ by its law.** On every interval of widths inside the domain, the bracket grows
strictly. -/
theorem W_prime_of_dom {a e κ c s₁ s₂ : ℝ} (he : e < 1) (hs : 0 < s₁)
    (hdom : ∀ S ∈ Set.Icc s₁ s₂, WDom κ e c S) :
    StrictMonoOn (fun S => fine a e (c - κ * S) - 2 * primeB S) (Set.Icc s₁ s₂) := by
  intro S₁ h1 S₂ h2 h12
  have sub : ∀ S ∈ Set.Icc S₁ S₂, S ∈ Set.Icc s₁ s₂ :=
    fun S hS => ⟨h1.1.trans hS.1, hS.2.trans h2.2⟩
  exact lemma_W_prime he (lt_of_lt_of_le hs h1.1) h12 (fun S hS => (hdom S (sub S hS)).1)
    (fun S hS => (hdom S (sub S hS)).2)

/-- **The domain grows with the centre.** The loss decreases in `c`. -/
theorem dom_mono_c {κ e c c' S : ℝ} (hκ : 0 ≤ κ) (he : e ≤ 1) (hcc : c ≤ c')
    (h : WDom κ e c S) : WDom κ e c' S := by
  obtain ⟨hx, hl⟩ := h
  have hle : c - κ * S ≤ c' - κ * S := by linarith
  have hx' : 0 < c' - κ * S := lt_of_lt_of_le hx hle
  refine ⟨hx', lt_of_le_of_lt ?_ hl⟩
  unfold loss
  have h1 : 1 / (c' - κ * S) ≤ 1 / (c - κ * S) := one_div_le_one_div_of_le hx hle
  have h2 : 1 / (c' - κ * S) ^ 2 ≤ 1 / (c - κ * S) ^ 2 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hx.le hle 2)
  have hk : 0 ≤ (1 - e) * κ := mul_nonneg (by linarith) hκ
  exact mul_le_mul_of_nonneg_left (add_le_add h1 h2) hk

/-- **The lower edge is strictly positive.** At `S = 0` the gain vanishes and the loss does not
go negative. -/
theorem not_dom_zero {κ e c : ℝ} (hκ : 0 ≤ κ) (he : e ≤ 1) : ¬ WDom κ e c 0 := by
  rintro ⟨hx, hl⟩
  have hg : gain 0 = 0 := by simp [gain]
  have hl0 : 0 ≤ loss κ e c 0 := by
    unfold loss
    have h1 : 0 ≤ 1 / (c - κ * 0) := (one_div_pos.mpr hx).le
    have h2 : 0 ≤ 1 / (c - κ * 0) ^ 2 := by positivity
    exact mul_nonneg (mul_nonneg (by linarith) hκ) (add_nonneg h1 h2)
  linarith

/-- **The certified witness.** At `κ = 6`, `[0.03, 6]` lies in the domain at `c = 10³`. -/
theorem dom_witness {e S : ℝ} (he0 : 0 ≤ e) (he1 : e < 1) (h1 : 0.03 ≤ S) (h2 : S ≤ 6) :
    WDom 6 e 1000 S :=
  ⟨by linarith, (loss_lt he0 he1 le_rfl h2).trans (gain_ge h1 h2)⟩

/-- The witness, carried to every centre `c ≥ 10³` by `dom_mono_c`. -/
theorem dom_rect {e c S : ℝ} (he0 : 0 ≤ e) (he1 : e < 1) (hc : 1000 ≤ c) (h1 : 0.03 ≤ S)
    (h2 : S ≤ 6) : WDom 6 e c S :=
  dom_mono_c (by norm_num) he1.le hc (dom_witness he0 he1 h1 h2)

/-- At `κ = 6`, Lemma W′ by its law, for the bracket `Phi`. -/
theorem Phi_strictMono_of_dom {a e c s₁ s₂ : ℝ} (he : e < 1) (hs : 0 < s₁)
    (hdom : ∀ S ∈ Set.Icc s₁ s₂, WDom 6 e c S) :
    StrictMonoOn (Phi a e c) (Set.Icc s₁ s₂) :=
  W_prime_of_dom (a := a) he hs hdom

/-- **`Phi_strictMono`, derived.** The fixed rectangle is the law at its certified witness. -/
theorem Phi_strictMono_derived {a e c : ℝ} (he0 : 0 ≤ e) (he1 : e < 1) (hc : 1000 ≤ c) :
    StrictMonoOn (Phi a e c) (Set.Icc 0.03 6) :=
  Phi_strictMono_of_dom he1 (by norm_num) (fun S hS => dom_rect he0 he1 hc hS.1 hS.2)

/-- The poles on any interval `[s₁, s₂]` of positive widths, by one number. -/
lemma poles_le_gen {c s₁ s₂ S : ℝ} (hc : 1 / 4 ≤ c ^ 2) (hs : 0 < s₁) (h1 : s₁ ≤ S)
    (h2 : S ≤ s₂) :
    4 * Real.sqrt Real.pi / S * Real.exp ((1 / 4 - c ^ 2) / S ^ 2)
      ≤ 4 * Real.sqrt Real.pi / s₁ * Real.exp ((1 / 4 - c ^ 2) / s₂ ^ 2) := by
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hS0 : 0 < S := lt_of_lt_of_le hs h1
  have hneg : 1 / 4 - c ^ 2 ≤ 0 := by linarith
  have hsq : S ^ 2 ≤ s₂ ^ 2 := pow_le_pow_left₀ hS0.le h2 2
  have hexp : Real.exp ((1 / 4 - c ^ 2) / S ^ 2) ≤ Real.exp ((1 / 4 - c ^ 2) / s₂ ^ 2) := by
    apply Real.exp_le_exp.mpr
    have hS2 : 0 < S ^ 2 := by positivity
    have hs2 : 0 < s₂ ^ 2 := lt_of_lt_of_le hS2 hsq
    rw [div_le_div_iff₀ hS2 hs2]
    have := mul_le_mul_of_nonpos_left hsq hneg
    linarith
  have hfac : 4 * Real.sqrt Real.pi / S ≤ 4 * Real.sqrt Real.pi / s₁ :=
    div_le_div_of_nonneg_left (by positivity) hs h1
  exact mul_le_mul hfac hexp (Real.exp_pos _).le (by positivity)

/-- **`k_pos_above` by the law.** A certificate at `(S, c)`, with `S` in an interval `[s₁, s₂]`
inside the domain, gives every larger width: on `[S, s₂]` by Lemma W′, above `s₂` by the strict
Corollary H.1 at an admissible width `S_a ≤ s₂`. -/
theorem k_pos_above_dom {ι : Type*} (Z : Spectrum ι) (hEF : ExplicitFormula Z)
    {c s₁ s₂ S S_a : ℝ} (hs : 0 < s₁) (hc4 : 1 / 4 ≤ c ^ 2) (hc2 : 2 ≤ c - 6 * s₂)
    (hdom : ∀ S ∈ Set.Icc s₁ s₂, WDom 6 (erfcB 6) c S)
    (h1 : s₁ ≤ S) (h2 : S ≤ s₂) (hSa0 : 0 < S_a) (hSa : S_a ≤ s₂)
    (hS_a : ∀ x, 0 ≤ k Z.γ S_a x)
    (hcert : 4 * Real.sqrt Real.pi / s₁ * Real.exp ((1 / 4 - c ^ 2) / s₂ ^ 2)
      < Phi aPsi (erfcB 6) c S) :
    ∀ S', S ≤ S' → 0 < k Z.γ S' c := by
  intro S' hS'
  by_cases h6 : S' ≤ s₂
  · have he1 : erfcB 6 < 1 := by linarith [asymB_erfcB_lt_half (by norm_num : (1 : ℝ) ≤ 6)]
    have hm := (Phi_strictMono_of_dom (a := aPsi) he1 hs hdom).monotoneOn ⟨h1, h2⟩
      ⟨h1.trans hS', h6⟩ hS'
    have hS'0 : 0 < S' := lt_of_lt_of_le hs (h1.trans hS')
    exact k_pos_of_Phi Z hEF ClauseC.binetBound hS'0 (by linarith)
      (lt_of_le_of_lt (poles_le_gen hc4 hs (h1.trans hS') h6) (lt_of_lt_of_le hcert hm))
  · push Not at h6
    exact EmergenceStrict.propagation_strict Z hEF hSa0 (by linarith) hS_a c

/-! ## Controls: what fails without a hypothesis -/

/-- The domain is a real condition: at `κ = 6`, `c = 7`, `S = 1`, `e = 0`, the loss is `12` and
the gain at most `1`, so `S = 1` is outside it. -/
example : ¬ WDom 6 0 7 1 := by
  rintro ⟨_, hl⟩
  have hL : loss 6 0 7 1 = 12 := by norm_num [loss]
  have hl0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl2 : Real.log 2 < 1 := by linarith [log2_hi]
  have hs : 1 ≤ Real.sqrt 2 := by simp
  have hc : Real.log 2 ^ 3 / Real.sqrt 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : Real.log 2 ^ 3 ≤ 1 := pow_le_one₀ hl0.le hl2.le
    linarith
  have he : Real.exp (-((1 : ℝ) ^ 2 * Real.log 2 ^ 2) / 4) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (Real.log 2)])
  have hg : gain 1 ≤ 1 := by
    unfold gain
    nlinarith [mul_le_mul hc he (Real.exp_pos _).le zero_le_one]
  linarith

end Topimatic.EmergenceWDomain

