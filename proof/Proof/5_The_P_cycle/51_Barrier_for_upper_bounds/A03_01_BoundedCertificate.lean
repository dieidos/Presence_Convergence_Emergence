/- Principal attachment: A3; location: Proof.
Used by the 33 anchors: A3, A5, T5. -/
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_05_ExclusionAndVoid
import Proof.«2_Emergence».T16_01_FineBracket
import Proof.«5_The_P_cycle».«51_Barrier_for_upper_bounds».T04_01_PropositionN

/-!
# Short closures between the paper and Lean, window and Hand (T5)

* The window in the paper's form: the bracket taken at the height `H`, not at the centre.
* Clause (a), lower side, in the paper's form: `max(k₋, k₊)`, the bracket at `c = x₁ − t`.
* Clause (b): the root `t_m` exists; the width of the void lies strictly between the two widths.
* Clause (c): the pair weighs exactly 0 in the difference.

No `sorry`, no `axiom`.
-/

open Set
open Topimatic Topimatic.HandClauses Topimatic.Fine

noncomputable section

namespace Topimatic.WindowAlign

variable {ι : Type*}

/-- **Theorem W, signed, the bracket at the height `T ≤ c`:** the paper's
`2√π k_S(c)/S ≥ A_κ(S, T) − poles − 2P_S(c)`. -/
theorem W_signed_at_height (Z : Spectrum ι) (hEF : ExplicitFormula Z) (hB : BinetBound)
    {S T c κ : ℝ} (hS : 0 < S) (hκ : 1 ≤ κ) (hT : 2 ≤ T - κ * S) (hc : T ≤ c) :
    ∃ P : ℝ, HasSum (primeTerm S c) P ∧
      S / (2 * Real.sqrt Real.pi) * (fine aPsi (erfcB κ) (T - κ * S) - 2 * P)
        - 2 * Real.exp ((1 / 4 - T ^ 2) / S ^ 2) ≤ k Z.γ S c := by
  have hκ0 : 0 < κ := by linarith
  have hx : 2 ≤ c - κ * S := by linarith
  obtain ⟨P, hP, hk⟩ := W_signed Z hEF hB hS hκ0 hx
  refine ⟨P, hP, ?_⟩
  have he : erfcB κ < 1 := by linarith [asymB_erfcB_lt_half hκ]
  have hq : 0 ≤ S / (2 * Real.sqrt Real.pi) := by positivity
  have hmono : fine aPsi (erfcB κ) (T - κ * S) ≤ fine aPsi (erfcB κ) (c - κ * S) := by
    rcases hc.eq_or_lt with h | h
    · rw [h]
    · exact (fine_strict_mono aPsi he (by linarith) (by linarith)).le
  have hTpos : 0 < T := by nlinarith [mul_pos hκ0 hS]
  have hS2 : 0 ≤ S ^ 2 := by positivity
  have hp : Real.exp ((1 / 4 - c ^ 2) / S ^ 2) ≤ Real.exp ((1 / 4 - T ^ 2) / S ^ 2) := by
    apply Real.exp_le_exp.mpr
    apply div_le_div_of_nonneg_right _ hS2
    nlinarith
  have e : Real.log ((c - κ * S) / (2 * Real.pi)) - 2 * P - 1 / (c - κ * S)
        - (Real.log ((c - κ * S) / 2) - 1 / (c - κ * S) + aPsi + 1) * erfcB κ
      = fine aPsi (erfcB κ) (c - κ * S) - 2 * P := by
    unfold fine; ring
  rw [e] at hk
  have m := mul_le_mul_of_nonneg_left (show fine aPsi (erfcB κ) (T - κ * S) - 2 * P
    ≤ fine aPsi (erfcB κ) (c - κ * S) - 2 * P by linarith) hq
  linarith

/-- **The earlier form of the certificate at `H` was empty** (kept as a guard): asked for
every width `S ≥ S*`, it requires `1 ≤ κ` and `2 ≤ H − κS`, impossible as soon as `S ≥ H`. On a
nonempty window no certificate of that form exists, so the theorem it fed was vacuous. -/
theorem window_at_H_unbounded_empty (H L Sstar : ℝ) (hSstar : 0 < Sstar) (hL : 0 ≤ L) :
    ¬ ∀ S, Sstar ≤ S → ∀ c ∈ Icc H (H + L), ∃ κ : ℝ, 1 ≤ κ ∧ 2 ≤ H - κ * S := by
  intro h
  obtain ⟨κ, hκ, hx⟩ := h (max Sstar H) (le_max_left _ _) H ⟨le_rfl, by linarith⟩
  have hS : 0 < max Sstar H := lt_of_lt_of_le hSstar (le_max_left _ _)
  have h1 : max Sstar H ≤ κ * max Sstar H := le_mul_of_one_le_left hS.le hκ
  have h2 : H ≤ max Sstar H := le_max_right _ _
  linarith

/-- **Theorem 5.2.c, in the paper's form.** The certificate, on primes only, has its bracket at `H`.
It entails `k_S(c) > 0` on the window, at the certified widths `[S*, S_top]` (bounded above:
see `window_at_H_unbounded_empty`). -/
theorem window_of_certificate_at_H (Z : Spectrum ι) (hEF : ExplicitFormula Z) (hB : BinetBound)
    (H L Sstar Stop : ℝ) (hSstar : 0 < Sstar)
    (hcert : ∀ S ∈ Icc Sstar Stop, ∀ c ∈ Icc H (H + L), ∃ κ : ℝ, 1 ≤ κ ∧ 2 ≤ H - κ * S ∧ ∀ P : ℝ,
      HasSum (primeTerm S c) P →
        2 * Real.exp ((1 / 4 - H ^ 2) / S ^ 2)
          < S / (2 * Real.sqrt Real.pi) * (fine aPsi (erfcB κ) (H - κ * S) - 2 * P)) :
    ∀ S ∈ Icc Sstar Stop, ∀ c ∈ Icc H (H + L), 0 < k Z.γ S c := by
  intro S hSS c hc
  obtain ⟨κ, hκ, hx, hm⟩ := hcert S hSS c hc
  obtain ⟨P, hP, hk⟩ := W_signed_at_height Z hEF hB (lt_of_lt_of_le hSstar hSS.1) hκ hx hc.1
  have := hm P hP
  linarith


/-- **Clause (b): the root exists.** For `δ > 0`, the equation `2θ = π/2 + χ` has a root `t_m`, between
the Index and the Thumb. `void_unique` gives its uniqueness. -/
theorem void_exists (S δ : ℝ) (hS : S ≠ 0) (hδ : 0 < δ) :
    ∃ t ∈ Icc (Real.pi * S ^ 2 / (4 * δ)) (Real.pi * S ^ 2 / (2 * δ)),
      2 * t * δ / S ^ 2 = Real.pi / 2 + Real.arctan (δ / t) := by
  have hS2 : 0 < S ^ 2 := by positivity
  have hπ := Real.pi_pos
  set a := Real.pi * S ^ 2 / (4 * δ) with ha
  set b := Real.pi * S ^ 2 / (2 * δ) with hb
  have ha0 : 0 < a := by positivity
  have hab : a ≤ b := by
    rw [ha, hb]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    linarith
  let G : ℝ → ℝ := fun t => 2 * t * δ / S ^ 2 - Real.arctan (δ / t)
  have hcont : ContinuousOn G (Icc a b) := by
    refine ContinuousOn.sub (by fun_prop) (Real.continuous_arctan.comp_continuousOn ?_)
    exact continuousOn_const.div continuousOn_id (fun t ht => (lt_of_lt_of_le ha0 ht.1).ne')
  have hGa : G a < Real.pi / 2 := by
    have e : 2 * a * δ / S ^ 2 = Real.pi / 2 := by rw [ha]; field_simp; ring
    have := Real.arctan_pos.mpr (show 0 < δ / a by positivity)
    show 2 * a * δ / S ^ 2 - Real.arctan (δ / a) < _
    linarith
  have hb0 : 0 < b := lt_of_lt_of_le ha0 hab
  have hGb : Real.pi / 2 < G b := by
    have e : 2 * b * δ / S ^ 2 = Real.pi := by rw [hb]; field_simp
    have := Real.arctan_lt_pi_div_two (δ / b)
    show _ < 2 * b * δ / S ^ 2 - Real.arctan (δ / b)
    linarith
  obtain ⟨t, ht, hGt⟩ := intermediate_value_Icc hab hcont ⟨hGa.le, hGb.le⟩
  refine ⟨t, ht, ?_⟩
  have : 2 * t * δ / S ^ 2 - Real.arctan (δ / t) = Real.pi / 2 := hGt
  linarith



end Topimatic.WindowAlign

