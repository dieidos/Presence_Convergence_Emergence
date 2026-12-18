/- Principal attachment: T4; location: Proof.
Used by the 33 anchors: none (Theorem W: the threshold `S₀(c)` is decreasing). -/
import Proof.«5_The_P_cycle».«51_Barrier_for_upper_bounds».T04_08_WidthSign

/-! # Theorem W: the threshold `S₀(c)` is decreasing

For `10³ ≤ c < c'`, `S₀(c') < S₀(c)`. The bracket `Φ(S, c) = A_κ(c − 6S) − 2B(S)` grows strictly with
`c` (`fine_strict_mono`), the bound `η_c = 4√π log c e^{(1/4 − c²)/36}` of the pole term decreases in `c`,
and `Φ(·, c')` is strictly increasing on `[1/log c', 6]` (Lemmas W′ and W″), which contains
`[1/log c, 6]`. No implicit function theorem is needed. No `sorry`, no `axiom`. -/

open Topimatic Topimatic.Fine Topimatic.EmergenceBound Topimatic.EmergenceWPrime
  Topimatic.EmergenceWDomain Topimatic.EmergenceWSmall

namespace Topimatic.SignW

/-- `η_c` decreases in `c` for `c ≥ 10³`. -/
theorem etaW_antitone {c c' : ℝ} (hc : 1000 ≤ c) (hcc : c ≤ c') : etaW c' ≤ etaW c := by
  have hc0 : 0 < c := by linarith
  have hL : 6 < Real.log c := six_lt_log hc
  set u := c' - c with hu
  have hu0 : 0 ≤ u := by linarith
  -- `log c' ≤ log c + u`
  have hlog : Real.log c' ≤ Real.log c + u := by
    have h1 : Real.log (c' / c) ≤ c' / c - 1 := Real.log_le_sub_one_of_pos (div_pos (by linarith) hc0)
    rw [Real.log_div (by linarith) hc0.ne'] at h1
    have h2 : c' / c - 1 ≤ u := by
      rw [div_sub_one hc0.ne', div_le_iff₀ hc0]; nlinarith
    linarith
  -- `exp(−(c'² − c²)/36) · (1 + 55u) ≤ 1`
  set v := (c' ^ 2 - c ^ 2) / 36 with hv
  have hv55 : 55 * u ≤ v := by rw [hv]; nlinarith
  have hexp : Real.exp (-v) * (1 + v) ≤ 1 := by
    have := Real.add_one_le_exp v
    have hpos := Real.exp_pos v
    rw [Real.exp_neg]
    rw [inv_mul_le_iff₀ hpos]; linarith
  have hsplit : Real.exp ((1 / 4 - c' ^ 2) / 36) = Real.exp ((1 / 4 - c ^ 2) / 36) * Real.exp (-v) := by
    rw [← Real.exp_add]; congr 1; rw [hv]; ring
  have hE := Real.exp_pos ((1 / 4 - c ^ 2) / 36)
  have hEv := Real.exp_pos (-v)
  -- `log c' · exp(−v) ≤ log c`
  have hkey : Real.log c' * Real.exp (-v) ≤ Real.log c := by
    have h1 : Real.log c' * Real.exp (-v) ≤ (Real.log c + u) * Real.exp (-v) :=
      mul_le_mul_of_nonneg_right hlog hEv.le
    have h2 : (Real.log c + u) ≤ Real.log c * (1 + v) := by nlinarith
    have h3 : (Real.log c + u) * Real.exp (-v) ≤ Real.log c * ((1 + v) * Real.exp (-v)) := by
      have := mul_le_mul_of_nonneg_right h2 hEv.le
      linarith [show Real.log c * (1 + v) * Real.exp (-v) = Real.log c * ((1 + v) * Real.exp (-v)) by ring]
    have h4 : Real.log c * ((1 + v) * Real.exp (-v)) ≤ Real.log c := by
      have : (1 + v) * Real.exp (-v) ≤ 1 := by linarith [hexp, mul_comm (Real.exp (-v)) (1 + v)]
      nlinarith
    linarith
  unfold etaW
  rw [hsplit]
  have hpi : 0 < 4 * Real.sqrt Real.pi := by positivity
  have := mul_le_mul_of_nonneg_left hkey (mul_pos hpi hE).le
  nlinarith [this]

/-- **Theorem W: the threshold `S₀(c)` is decreasing.** For `10³ ≤ c < c'`, `S₀(c') < S₀(c)`. -/
theorem S0W_strictAntiOn {c c' : ℝ} (hc : 1000 ≤ c) (hcc : c < c') : S0W c' < S0W c := by
  have hc' : 1000 ≤ c' := by linarith
  obtain ⟨hS, hΦ⟩ := S0W_spec hc
  obtain ⟨hS', hΦ'⟩ := S0W_spec hc'
  have hLc : 0 < Real.log c := by linarith [six_lt_log hc]
  have hlog : Real.log c ≤ Real.log c' := Real.log_le_log (by linarith) hcc.le
  have hinv : 1 / Real.log c' ≤ 1 / Real.log c := one_div_le_one_div_of_le hLc hlog
  have hS1 : S0W c ∈ Set.Icc (1 / Real.log c') 6 := ⟨hinv.trans hS.1, hS.2⟩
  -- `Φ(S₀(c), c') > Φ(S₀(c), c) = η_c ≥ η_{c'}`
  have hgrow : Phi aPsi (erfcB 6) c (S0W c) < Phi aPsi (erfcB 6) c' (S0W c) := by
    unfold Phi
    have hx : 0 < c - 6 * S0W c := by linarith [hS.2]
    have := fine_strict_mono aPsi erfcB6_lt_one hx (show c - 6 * S0W c < c' - 6 * S0W c by linarith)
    linarith
  have heta := etaW_antitone hc hcc.le
  have hlt : Phi aPsi (erfcB 6) c' (S0W c') < Phi aPsi (erfcB 6) c' (S0W c) := by
    rw [hΦ']; linarith
  exact ((Phi_strictMonoOn_inv_log hc').lt_iff_lt hS' hS1).mp hlt


end Topimatic.SignW
