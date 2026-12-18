/- Principal attachment: T4; location: Proof.
Used by the 33 anchors: T4. -/
import Proof.«5_The_P_cycle».«51_Barrier_for_upper_bounds».T04_07_SmallWidthDomain
import Proof.«2_Emergence».T16_13_RootCertificates
import Proof.«1_Framework».T01_09_ZetaFormulaTransfer
import Proof.«5_The_P_cycle».«51_Barrier_for_upper_bounds».T04_01_PropositionN

/-!
# The sign fact of Theorem W, for every `c ≥ 10³`

No `sorry`, no `axiom`, no `native_decide`, no ball computation.

`EmergenceWSmall.SignCertificate'` asks, for every `c ≥ H`, `0 < S₀(c) ≤ 6` and
`4√π/S₀(c) · e^{(1/4 − c²)/36} < Φ(S₀(c), c)`. With the index of Theorem W defined as the root of
`Φ(·, c) − η_c` on `[1/log c, 6]`, `η_c = 4√π · log c · e^{(1/4 − c²)/36}`, the fact is a consequence
of the definition and of Lemma W″:

* `Φ(S₀) = η_c > 0`, so `S₀ · log c > 1` (Lemma W″ (b), `inv_log_lt_of_Phi_pos`);
* hence `4√π/S₀ < 4√π · log c`, and the poles are beaten strictly.

What has to be proved is the existence of the root, for every `c ≥ 10³`:

* `etaW_lt_half`: `η_c < 1/2` (from `e^{−y}(1 + y) ≤ 1`);
* `Phi_six_gt_half`: `Φ(6, c) > 1/2` (the bounds of `Phi_pos_of_ge_six`, with their margin);
* `Phi_neg_small`: `Φ(1/log c, c) < 0` (Lemma W″ (b));
* `Phi_continuousOn_Icc`: `Φ(·, c)` is continuous on `[s, 6]`, `s > 0`;
* `Phi_strictMonoOn_inv_log`: `Φ(·, c)` is strictly increasing on `[1/log c, 6]` (Lemma W″ (a) and W′).

Then:

* `S0W_existsUnique`: the root exists and is unique in `[1/log c, 6]`;
* `S0W`: the index of Theorem W (the root for `c ≥ 10³`, `6` below);
* `signCertificate_W`: `SignCertificate' S0W 1000`;
* `index_W_root`: `IsIndex Z.γ S0W H` under `ExplicitFormula` only, for `H ≥ max(10³, H(6))`;
* `Hhalf_six_le`: `H(6) ≤ 3 000 175 332 800`;
* `index_W_zeta`: for ζ, with no hypothesis, the index of Theorem W is an index above the
  verified height (Theorem 7.2.d (a)).
-/

open Topimatic Topimatic.Fine Topimatic.EmergenceBound Topimatic.EmergenceWPrime
  Topimatic.EmergenceWDomain Topimatic.EmergenceAlign Topimatic.HalfNotchBound Topimatic.HalfNotchThreshold
  Topimatic.EmergenceWSmall

noncomputable section

namespace Topimatic.SignW

variable {ι : Type*}

/-- `η_c = 4√π · log c · e^{(1/4 − c²)/36}`: the poles on `[1/log c, 6]`, by one number. -/
def etaW (c : ℝ) : ℝ := 4 * Real.sqrt Real.pi * Real.log c * Real.exp ((1 / 4 - c ^ 2) / 36)

lemma sqrt_pi_le_two : Real.sqrt Real.pi ≤ 2 := by
  rw [show (2 : ℝ) = Real.sqrt 4 by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_le_sqrt (by linarith [Real.pi_lt_d2])

lemma etaW_pos {c : ℝ} (hc : 1000 ≤ c) : 0 < etaW c := by
  have hL : 0 < Real.log c := Real.log_pos (by linarith)
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  unfold etaW
  exact mul_pos (mul_pos (mul_pos (by norm_num) hpi) hL) (Real.exp_pos _)

/-- **`η_c < 1/2`** for `c ≥ 10³`. -/
theorem etaW_lt_half {c : ℝ} (hc : 1000 ≤ c) : etaW c < 1 / 2 := by
  set y := (c ^ 2 - 1 / 4) / 36 with hy
  set E := Real.exp ((1 / 4 - c ^ 2) / 36) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hEy : E * (1 + y) ≤ 1 := by
    have h1 := Real.add_one_le_exp y
    have h2 : E * Real.exp y = 1 := by
      rw [hE, ← Real.exp_add, show (1 / 4 - c ^ 2) / 36 + y = 0 by rw [hy]; ring, Real.exp_zero]
    calc E * (1 + y) ≤ E * Real.exp y := mul_le_mul_of_nonneg_left (by linarith) hE0.le
      _ = 1 := h2
  have hy27 : 27 * c ≤ 1 + y := by
    rw [hy]
    nlinarith
  have hcE : 27 * (c * E) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hy27 hE0.le
    nlinarith
  have hL : Real.log c ≤ c := by linarith [log_le_lin hc]
  have hL0 : 0 < Real.log c := Real.log_pos (by linarith)
  have hpi := sqrt_pi_le_two
  have hpi0 : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  unfold etaW
  rw [← hE]
  have h1 : 4 * Real.sqrt Real.pi * Real.log c * E ≤ 8 * c * E := by
    have := mul_le_mul hpi hL hL0.le (by norm_num)
    nlinarith
  nlinarith

/-- **`Φ > 1/2` on `[6, 10]`**, for `c ≥ 10³`: the bounds of `Phi_pos_of_ge_six`, with their margin. -/
theorem Phi_gt_half_of_ge_six {a e c S : ℝ} (he0 : 0 ≤ e) (he : e ≤ 1 / 20) (ha : a ≤ 9 / 2)
    (hc : 1000 ≤ c) (h6 : 6 ≤ S) (h10 : S ≤ 10) : 1 / 2 < Phi a e c S := by
  have hpi3 := Real.pi_gt_three
  have hpi4 := Real.pi_lt_d4
  set x := c - 6 * S with hx
  have hx940 : (940 : ℝ) ≤ x := by rw [hx]; linarith
  have hxp : 0 < x := by linarith
  have hB : primeB S ≤ Real.pi ^ 2 / 6 :=
    (asymB_primeB_anti (by norm_num) h6).trans primeB_six_le
  have hpisq : Real.pi ^ 2 / 6 ≤ 1.65 := by nlinarith [Real.pi_pos]
  have hlog : (6 : ℝ) ≤ Real.log (x / 2) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have h := Real.exp_one_lt_d9
    have hp := Real.exp_one_pow 6
    have h4 : Real.exp 1 ^ 6 ≤ (2.7183 : ℝ) ^ 6 :=
      pow_le_pow_left₀ (Real.exp_pos _).le (by linarith) 6
    rw [hp] at h4
    norm_num at h4 ⊢
    linarith
  have hinv : 1 / x ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hlogpi : Real.log Real.pi ≤ 1.39 := by
    have h1 : Real.log Real.pi ≤ Real.log 4 := Real.log_le_log (by positivity) (by linarith)
    have h2 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have := log2_hi
    linarith
  unfold Phi
  rw [← hx, fine_eq a e hxp]
  have hL : (5.99 : ℝ) ≤ Real.log (x / 2) - 1 / x := by norm_num at hinv ⊢; linarith
  have hm1 : (0.95 : ℝ) * 5.99 ≤ (1 - e) * (Real.log (x / 2) - 1 / x) :=
    mul_le_mul (by norm_num at he ⊢; linarith) hL (by norm_num) (by norm_num at he ⊢; linarith)
  have hm2 : (a + 1) * e ≤ 5.5 * (1 / 20) :=
    (mul_le_mul_of_nonneg_right (by linarith) he0).trans
      (mul_le_mul_of_nonneg_left he (by norm_num))
  norm_num at hm1 hm2 hpisq hlogpi ⊢
  linarith

/-- **`Φ(6, c) > 1/2`** at the paper's constants, for `c ≥ 10³`. -/
theorem Phi_six_gt_half {c : ℝ} (hc : 1000 ≤ c) : 1 / 2 < Phi aPsi (erfcB 6) c 6 :=
  Phi_gt_half_of_ge_six (erfcB_nonneg 6) erfcB_six_le WSeams.aPsi_le hc le_rfl (by norm_num)

/-- `Φ(·, c)` is continuous on `[s, 6]` for every `s > 0`. -/
theorem Phi_continuousOn_Icc {a e c s : ℝ} (hc : 1000 ≤ c) (hs : 0 < s) :
    ContinuousOn (Phi a e c) (Set.Icc s 6) := by
  have hpi := Real.pi_pos
  have hxp : ∀ S ∈ Set.Icc s 6, 0 < c - 6 * S := fun S hS => by linarith [hS.2]
  have hX : ContinuousOn (fun S : ℝ => c - 6 * S) (Set.Icc s 6) := by fun_prop
  have hL1 : ContinuousOn (fun S : ℝ => Real.log ((c - 6 * S) / (2 * Real.pi))) (Set.Icc s 6) :=
    (hX.div_const _).log fun S hS => (div_pos (hxp S hS) (by positivity)).ne'
  have hL2 : ContinuousOn (fun S : ℝ => Real.log ((c - 6 * S) / 2)) (Set.Icc s 6) :=
    (hX.div_const _).log fun S hS => (div_pos (hxp S hS) (by positivity)).ne'
  have hI : ContinuousOn (fun S : ℝ => 1 / (c - 6 * S)) (Set.Icc s 6) :=
    continuousOn_const.div hX fun S hS => (hxp S hS).ne'
  have hB : ContinuousOn primeB (Set.Icc s 6) :=
    (primeB_continuousOn hs).mono fun S hS => hS.1
  unfold Phi fine
  exact ((hL1.sub hI).sub (((((hL2.sub hI).add continuousOn_const).add continuousOn_const)).mul
    continuousOn_const)).sub (continuousOn_const.mul hB)

lemma inv_log_pos {c : ℝ} (hc : 1000 ≤ c) : 0 < 1 / Real.log c := by
  have := six_lt_log hc
  exact one_div_pos.mpr (by linarith)

lemma inv_log_lt_six {c : ℝ} (hc : 1000 ≤ c) : 1 / Real.log c < 6 := by
  have h := six_lt_log hc
  rw [div_lt_iff₀ (by linarith)]
  nlinarith

/-- **Lemmas W′ and W″ (a).** `Φ(·, c)` is strictly increasing on `[1/log c, 6]`. -/
theorem Phi_strictMonoOn_inv_log {c : ℝ} (hc : 1000 ≤ c) :
    StrictMonoOn (Phi aPsi (erfcB 6) c) (Set.Icc (1 / Real.log c) 6) := by
  have hL : 0 < Real.log c := by linarith [six_lt_log hc]
  refine Phi_strictMono_of_dom erfcB6_lt_one (inv_log_pos hc) (fun S hS => ?_)
  refine dom_of_inv_log (erfcB_nonneg 6) erfcB6_lt_one hc ?_ hS.2
  have := mul_le_mul_of_nonneg_right hS.1 hL.le
  rwa [one_div, inv_mul_cancel₀ hL.ne'] at this

/-- **The index of Theorem W exists and is unique.** For `c ≥ 10³`, `Φ(·, c) − η_c` has exactly one
root in `[1/log c, 6]`. -/
theorem S0W_existsUnique {c : ℝ} (hc : 1000 ≤ c) :
    ∃! S, S ∈ Set.Icc (1 / Real.log c) 6 ∧ Phi aPsi (erfcB 6) c S = etaW c := by
  have hL : 0 < Real.log c := by linarith [six_lt_log hc]
  have hlo := inv_log_lt_six hc
  have hneg : Phi aPsi (erfcB 6) c (1 / Real.log c) < 0 :=
    Phi_neg_small binet_aPsi_nonneg (erfcB_nonneg 6) hc (inv_log_pos hc)
      (le_of_eq (by rw [one_div, inv_mul_cancel₀ hL.ne']))
  have heta := etaW_pos hc
  have hsix := Phi_six_gt_half hc
  have heta2 := etaW_lt_half hc
  obtain ⟨S, hS, hS0⟩ := intermediate_value_Icc hlo.le
    (Phi_continuousOn_Icc (a := aPsi) (e := erfcB 6) hc (inv_log_pos hc))
    (show etaW c ∈ Set.Icc (Phi aPsi (erfcB 6) c (1 / Real.log c)) (Phi aPsi (erfcB 6) c 6) from
      ⟨by linarith, by linarith⟩)
  refine ⟨S, ⟨hS, hS0⟩, ?_⟩
  rintro S' ⟨hS', hS'0⟩
  exact (Phi_strictMonoOn_inv_log hc).injOn hS' hS (hS'0.trans hS0.symm)

/-- **The index of Theorem W**: the root of `Φ(·, c) − η_c` in `[1/log c, 6]` for `c ≥ 10³`, and `6`
below `10³` (where it is never used). -/
def S0W (c : ℝ) : ℝ :=
  if hc : 1000 ≤ c then Classical.choose (S0W_existsUnique hc).exists else 6

theorem S0W_spec {c : ℝ} (hc : 1000 ≤ c) :
    S0W c ∈ Set.Icc (1 / Real.log c) 6 ∧ Phi aPsi (erfcB 6) c (S0W c) = etaW c := by
  unfold S0W
  rw [dif_pos hc]
  exact Classical.choose_spec (S0W_existsUnique hc).exists


/-- **The sign fact, at the root.** If `S₀(c) ∈ (0, 6]` and `Φ(S₀(c), c) ≥ η_c`, then the bracket
beats the poles strictly at `S₀(c)`: `S₀(c) · log c > 1` by Lemma W″ (b). -/
theorem sign_of_ge_eta {c S : ℝ} (hc : 1000 ≤ c) (hS0 : 0 < S)
    (h : etaW c ≤ Phi aPsi (erfcB 6) c S) :
    4 * Real.sqrt Real.pi / S * Real.exp ((1 / 4 - c ^ 2) / 36) < Phi aPsi (erfcB 6) c S := by
  have hpos : 0 < Phi aPsi (erfcB 6) c S := lt_of_lt_of_le (etaW_pos hc) h
  have h1 := inv_log_lt_of_Phi_pos binet_aPsi_nonneg (erfcB_nonneg 6) hc hS0 hpos
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hE : 0 < Real.exp ((1 / 4 - c ^ 2) / 36) := Real.exp_pos _
  have h2 : 4 * Real.sqrt Real.pi / S < 4 * Real.sqrt Real.pi * Real.log c := by
    rw [div_lt_iff₀ hS0]
    have : 0 < 4 * Real.sqrt Real.pi := by positivity
    nlinarith
  have h3 := mul_lt_mul_of_pos_right h2 hE
  unfold etaW at h
  linarith

/-- **`signCertificate_W`: the sign fact of Theorem W holds for every `c ≥ 10³`**, with no
certificate. -/
theorem signCertificate_W : SignCertificate' S0W 1000 := by
  intro c hc
  obtain ⟨hS, hΦ⟩ := S0W_spec hc
  have hS0 : 0 < S0W c := lt_of_lt_of_le (inv_log_pos hc) hS.1
  exact ⟨hS0, hS.2, sign_of_ge_eta hc hS0 hΦ.symm.le⟩

/-- The sign fact above any height `H ≥ 10³`. -/
theorem signCertificate_W_of_le {H : ℝ} (hH : 1000 ≤ H) : SignCertificate' S0W H :=
  fun c hc => signCertificate_W c (hH.trans hc)


/-- **The index of Theorem W is an index**, above `max(10³, H(6))`, under `ExplicitFormula` only. -/
theorem index_W_root (Z : Spectrum ι) (hEF : ExplicitFormula Z) {H : ℝ}
    (hH : 1000 ≤ H) (hH6 : Hhalf 6 ≤ H) : IsIndex Z.γ S0W H :=
  index_W_small Z hEF hH hH6 (signCertificate_W_of_le hH)

/-! ## The height `H(6)` -/

/-- **`H(6) ≤ e²⁴`**: `2A(6) ≤ 24`. -/
theorem Hhalf_six_le_exp : Hhalf 6 ≤ Real.exp 24 := by
  unfold Hhalf Ahalf Cpsi
  have ha := WSeams.aPsi_le
  have hl2 := log2_hi
  have hpi4 := Real.pi_lt_d4
  have hpi3 := Real.pi_gt_three
  have hlogpi : Real.log Real.pi ≤ 1.39 := by
    have h1 : Real.log Real.pi ≤ Real.log 4 := Real.log_le_log (by positivity) (by linarith)
    have h2 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith
  have hB : primeB 6 ≤ 1.65 := by
    have := primeB_six_le
    have : Real.pi ^ 2 / 6 ≤ 1.65 := by nlinarith [Real.pi_pos]
    linarith
  have hs := sqrt_pi_le_two
  have hsq : 4 * Real.sqrt Real.pi / 6 ≤ 4 / 3 := by
    rw [div_le_iff₀ (by norm_num)]
    linarith
  apply Real.exp_le_exp.mpr
  norm_num at hlogpi hB ⊢
  linarith

/-- **`H(6) ≤ 3 000 175 332 800`.** `2A(6) ≤ 23.44` and `e^{24} < 3·10¹²`. -/
theorem Hhalf_six_le : Hhalf 6 ≤ 3000175332800 := by
  unfold Hhalf Ahalf Cpsi
  have ha := WSeams.aPsi_le
  have hl2 := log2_hi
  have hpi4 := Real.pi_lt_d4
  have hpi3 := Real.pi_gt_three
  have hlogpi : Real.log Real.pi ≤ 1.39 := by
    have h1 : Real.log Real.pi ≤ Real.log 4 := Real.log_le_log (by positivity) (by linarith)
    have h2 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith
  have hB : primeB 6 ≤ 1.65 := by
    have := primeB_six_le
    have : Real.pi ^ 2 / 6 ≤ 1.65 := by nlinarith [Real.pi_pos]
    linarith
  have hs := sqrt_pi_le_two
  have hsq : 4 * Real.sqrt Real.pi / 6 ≤ 4 / 3 := by
    rw [div_le_iff₀ (by norm_num)]
    linarith
  have hA : 2 * (aPsi + Real.log 2 + 1 / 2 + Real.log Real.pi + 2 * primeB 6
      + 4 * Real.sqrt Real.pi / 6) ≤ 24 := by
    norm_num at hlogpi hB ⊢
    linarith
  have h24 : Real.exp 24 < 3000175332800 := by
    have h := Real.exp_one_lt_d9
    have hp : Real.exp 1 ^ 24 = Real.exp 24 := by rw [Real.exp_one_pow]; norm_num
    have : Real.exp 1 ^ 24 < (2.72 : ℝ) ^ 24 :=
      pow_lt_pow_left₀ (by linarith) (Real.exp_pos _).le (by norm_num)
    rw [hp] at this
    have : (2.72 : ℝ) ^ 24 < 3000175332800 := by norm_num
    linarith
  exact ((Real.exp_le_exp.mpr hA).trans h24.le)

/-! ## Theorem 7.2.d (a) for ζ, without any hypothesis -/

/-- **Theorem 7.2.d (a), for ζ.** The index of Theorem W is an index above the verified height
`H = 3 000 175 332 800`, with no hypothesis. -/
theorem index_W_zeta : IsIndex ZetaSpectrum.spectrum.γ S0W 3000175332800 :=
  index_W_root ZetaSpectrum.spectrum ZetaUnconditional.explicitFormula_zeta (by norm_num)
    Hhalf_six_le

/-- **Below the verified height.** For ζ, with no hypothesis, the index of Theorem W is an index
already above `e²⁴ ≈ 2.65·10¹⁰`. -/
theorem index_W_zeta_exp : IsIndex ZetaSpectrum.spectrum.γ S0W (Real.exp 24) := by
  have h7 : (1000 : ℝ) ≤ Real.exp 24 := by
    have h := Real.exp_one_gt_d9
    have hp : Real.exp 1 ^ 24 = Real.exp 24 := by rw [Real.exp_one_pow]; norm_num
    have h1 : (2.7 : ℝ) ^ 24 ≤ Real.exp 1 ^ 24 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 24
    have h2 : (1000 : ℝ) ≤ (2.7 : ℝ) ^ 24 := by norm_num
    rw [hp] at h1
    linarith
  exact index_W_root ZetaSpectrum.spectrum ZetaUnconditional.explicitFormula_zeta h7
    Hhalf_six_le_exp


end Topimatic.SignW

