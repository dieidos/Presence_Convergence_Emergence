/- Principal attachment: AF; location: Proof.
Used by the 33 anchors: AF. -/
import Proof.«1_Framework».T01_01_Foundation
import Proof.«5_The_P_cycle».«54_Almost_all_centres».A04_01_AnalyticBounds
import Proof.«2_Emergence».T16_02_HalfNotchBound
import Proof.«2_Emergence».T16_03_CertifiedBounds
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_23_DescentClosure
import Proof.«1_Framework».T01_10_Equivalences
import Proof.«1_Framework».T01_02_ZetaSpectrum

/-!
# An admissible width, with no named hypothesis

No `sorry`, no `axiom`, no named hypothesis. The explicit formula is
`HandChain.explicitFormula_all`, Binet's bound is `ClauseC.binetBound`.

* `arch_ge_cut`: for every `a > 0`, with `L = log(1 + a)`,
  `archTerm S c ≥ (S/2√π)(L − C_ψ) − L e^{4a²}/(2√π)` at every centre `c`.
  The fold of `HalfNotchBound.arch_ge_log` gives `½ log(1 + |c|)`, which vanishes at `c = 0`;
  here the cut `log(1 + |r/2|) ≥ L(1 − e^{4a²} e^{−r²})` keeps `L` at every centre,
  at the price of a constant independent of `S`.
* `k_ge_cut`: `k_S(c) ≥ (S/2√π)(L − C_ψ − log π − 2B(S)) − L e^{4a²}/(2√π) − 2e^{(1/4 − c²)/S²}`.
* `exists_admissible_width`: `∃ S > 0, ∀ c, 0 ≤ k Z.γ S c`, for every `Spectrum`.
  The width `S_adm` is explicit in the two reals `a_ψ` and `B(1)`, not evaluated in Lean,
  and astronomically large; it is not `S_W`.
* `lambdaR_eq_zero_iff_RH`, `admissible_descent_iff`, `rh_iff_halving_stable`: the
  statements of `EmergenceBound` and `Closure` without `hne`.
-/

open Topimatic MeasureTheory

noncomputable section

namespace Topimatic.AdmissibleWidth

variable {ι : Type*}

/-- The cut, pointwise: `L·G − L·e^{4a²}e^{−r²} ≤ G·log(1 + |r/2|)` with `G` the Gaussian. -/
lemma log_ge_cut {a : ℝ} (ha : 0 < a) (S c r : ℝ) :
    Real.log (1 + a) * Real.exp (-((r - c) / S) ^ 2)
      - Real.log (1 + a) * (Real.exp (4 * a ^ 2) * Real.exp (-1 * r ^ 2))
      ≤ Real.exp (-((r - c) / S) ^ 2) * Real.log (1 + |r / 2|) := by
  set L := Real.log (1 + a) with hLdef
  set G := Real.exp (-((r - c) / S) ^ 2) with hGdef
  have hL : 0 ≤ L := Real.log_nonneg (by linarith)
  have hG0 : 0 < G := Real.exp_pos _
  have hG1 : G ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
  have hE : 0 ≤ Real.exp (4 * a ^ 2) * Real.exp (-1 * r ^ 2) := by positivity
  have hl0 : 0 ≤ Real.log (1 + |r / 2|) := Real.log_nonneg (by linarith [abs_nonneg (r / 2)])
  rcases le_or_gt a |r / 2| with h | h
  · have hLl : L ≤ Real.log (1 + |r / 2|) := Real.log_le_log (by linarith) (by linarith)
    nlinarith [mul_nonneg hL hE, mul_le_mul_of_nonneg_left hLl hG0.le]
  · have h' : |r| < 2 * a := by
      rw [abs_div, abs_two] at h; linarith
    have hr : r ^ 2 ≤ 4 * a ^ 2 := by
      have := sq_abs r
      nlinarith [abs_nonneg r]
    have hK : 1 ≤ Real.exp (4 * a ^ 2) * Real.exp (-1 * r ^ 2) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hK hL, mul_le_mul_of_nonneg_left hG1 hL,
      mul_nonneg hG0.le hl0]

/-- The cut, integrated: `∫ G·log(1 + |r/2|) ≥ L·S√π − L·e^{4a²}√π`. -/
lemma int_hf_ge_cut {S a : ℝ} (hS : 0 < S) (ha : 0 < a) (c : ℝ) :
    Real.log (1 + a) * (S * Real.sqrt Real.pi)
      - Real.log (1 + a) * (Real.exp (4 * a ^ 2) * Real.sqrt Real.pi)
      ≤ ∫ r : ℝ, Real.exp (-((r - c) / S) ^ 2) * Real.log (1 + |r / 2|) := by
  have hg := HalfNotchBound.gauss_integrable' hS c
  have he : Integrable (fun r : ℝ => Real.exp (-1 * r ^ 2)) :=
    integrable_exp_neg_mul_sq one_pos
  have hmono : ∫ r : ℝ, (Real.log (1 + a) * Real.exp (-((r - c) / S) ^ 2)
        - Real.log (1 + a) * (Real.exp (4 * a ^ 2) * Real.exp (-1 * r ^ 2)))
      ≤ ∫ r : ℝ, Real.exp (-((r - c) / S) ^ 2) * Real.log (1 + |r / 2|) :=
    integral_mono ((hg.const_mul _).sub ((he.const_mul _).const_mul _))
      (HalfNotchBound.integrable_hf hS c) fun r => log_ge_cut ha S c r
  rw [integral_sub (hg.const_mul _) ((he.const_mul _).const_mul _), integral_const_mul,
    integral_const_mul, integral_const_mul, binet_int_h hS c, integral_gaussian,
    div_one] at hmono
  exact hmono

/-- **The archimedean term at every centre**, small `|c|` included:
`archTerm S c ≥ (S/2√π)(L − C_ψ) − L e^{4a²}/(2√π)`, `L = log(1 + a)`. -/
theorem arch_ge_cut {S a : ℝ} (hS : 0 < S) (ha : 0 < a) (c : ℝ) :
    S / (2 * Real.sqrt Real.pi) * (Real.log (1 + a) - HalfNotchBound.Cpsi)
      - Real.log (1 + a) * Real.exp (4 * a ^ 2) / (2 * Real.sqrt Real.pi) ≤ archTerm S c := by
  have hB := ClauseC.binetBound
  have hhint := HalfNotchBound.gauss_integrable' hS c
  have hlow : ∫ r : ℝ, (Real.exp (-((r - c) / S) ^ 2) * Real.log (1 + |r / 2|)
        - HalfNotchBound.Cpsi * Real.exp (-((r - c) / S) ^ 2))
      ≤ ∫ r : ℝ, Real.exp (-((r - c) / S) ^ 2) * binetG (r / 2) := by
    refine integral_mono ((HalfNotchBound.integrable_hf hS c).sub (hhint.const_mul _))
      (HalfNotchBound.integrable_hG hB hS c) fun r => ?_
    have h := HalfNotchBound.binetG_ge_log hB (r / 2)
    have hp := Real.exp_pos (-((r - c) / S) ^ 2)
    simp only
    nlinarith
  rw [integral_sub (HalfNotchBound.integrable_hf hS c) (hhint.const_mul _), integral_const_mul,
    binet_int_h hS c] at hlow
  have hcut := int_hf_ge_cut hS ha c
  unfold archTerm
  simp_rw [binet_integrand]
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hpi2 : Real.pi = Real.sqrt Real.pi ^ 2 := (Real.sq_sqrt Real.pi_pos.le).symm
  have e : S / (2 * Real.sqrt Real.pi) * (Real.log (1 + a) - HalfNotchBound.Cpsi)
      - Real.log (1 + a) * Real.exp (4 * a ^ 2) / (2 * Real.sqrt Real.pi)
      = 1 / (2 * Real.pi) * (Real.log (1 + a) * (S * Real.sqrt Real.pi)
        - Real.log (1 + a) * (Real.exp (4 * a ^ 2) * Real.sqrt Real.pi)
        - HalfNotchBound.Cpsi * (S * Real.sqrt Real.pi)) := by
    rw [show (2 * Real.pi) = 2 * Real.sqrt Real.pi ^ 2 by rw [← hpi2]]
    field_simp
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- **Theorem W at every centre**, under the explicit formula:
`k_S(c) ≥ (S/2√π)(L − C_ψ − log π − 2B(S)) − L e^{4a²}/(2√π) − 2e^{(1/4 − c²)/S²}`. -/
theorem k_ge_cut (Z : Spectrum ι) (hEF : ExplicitFormula Z) {S a : ℝ} (hS : 0 < S)
    (ha : 0 < a) (c : ℝ) :
    S / (2 * Real.sqrt Real.pi) * (Real.log (1 + a) - HalfNotchBound.Cpsi - Real.log Real.pi
        - 2 * primeB S)
      - Real.log (1 + a) * Real.exp (4 * a ^ 2) / (2 * Real.sqrt Real.pi)
      - 2 * Real.exp ((1 / 4 - c ^ 2) / S ^ 2) ≤ k Z.γ S c := by
  have h1 := k_ge_explicit Z hEF S hS c
  have h2 := arch_ge_cut hS ha c
  have h3 := binet_pole_ge S c
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hS2 : S / Real.sqrt Real.pi = 2 * (S / (2 * Real.sqrt Real.pi)) := by
    field_simp
  rw [hS2] at h1
  set q := S / (2 * Real.sqrt Real.pi)
  have e : q * (Real.log (1 + a) - HalfNotchBound.Cpsi - Real.log Real.pi - 2 * primeB S)
      = q * (Real.log (1 + a) - HalfNotchBound.Cpsi) - q * Real.log Real.pi - 2 * q * primeB S := by
    ring
  rw [e]
  linarith

/-! ## The width -/

/-- `A = C_ψ + log π + 2B(1) + 1`. -/
def Acut : ℝ := HalfNotchBound.Cpsi + Real.log Real.pi + 2 * primeB 1 + 1

/-- The cut `a = e^A`, so that `log(1 + a) ≥ A`. -/
def acut : ℝ := Real.exp Acut

/-- **The admissible width** `S_adm = log(1 + a)·e^{4a²} + 4√π e^{1/4} + 1`, `a = e^A`. -/
def Sadm : ℝ :=
  Real.log (1 + acut) * Real.exp (4 * acut ^ 2) + 4 * Real.sqrt Real.pi * Real.exp (1 / 4) + 1

lemma acut_pos : 0 < acut := Real.exp_pos _

lemma log_acut_nonneg : 0 ≤ Real.log (1 + acut) := Real.log_nonneg (by linarith [acut_pos])

lemma Acut_le : Acut ≤ Real.log (1 + acut) := by
  have h : Real.log acut ≤ Real.log (1 + acut) :=
    Real.log_le_log acut_pos (by linarith [acut_pos])
  unfold acut at h ⊢
  rwa [Real.log_exp] at h

lemma one_le_Sadm : 1 ≤ Sadm := by
  unfold Sadm
  have := mul_nonneg log_acut_nonneg (Real.exp_pos (4 * acut ^ 2)).le
  have : 0 ≤ 4 * Real.sqrt Real.pi * Real.exp (1 / 4) := by positivity
  linarith

lemma Sadm_pos : 0 < Sadm := lt_of_lt_of_le one_pos one_le_Sadm

/-- **Every width `S ≥ S_adm` is strictly admissible**, under the explicit formula. -/
theorem k_pos_of_Sadm_le (Z : Spectrum ι) (hEF : ExplicitFormula Z) {S : ℝ} (hS : Sadm ≤ S)
    (c : ℝ) : 0 < k Z.γ S c := by
  have h1S : 1 ≤ S := one_le_Sadm.trans hS
  have hSpos : 0 < S := lt_of_lt_of_le one_pos h1S
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hk := k_ge_cut Z hEF hSpos acut_pos c
  -- the primes
  have hB := HalfNotchBound.primeB_anti Z hEF one_pos h1S
  -- the bracket is at least 1
  have hX : 1 ≤ Real.log (1 + acut) - HalfNotchBound.Cpsi - Real.log Real.pi - 2 * primeB S := by
    have := Acut_le
    unfold Acut at this
    linarith
  have hq : 0 ≤ S / (2 * Real.sqrt Real.pi) := by positivity
  have hqX := mul_le_mul_of_nonneg_left hX hq
  rw [mul_one] at hqX
  -- the poles
  have hpole : Real.exp ((1 / 4 - c ^ 2) / S ^ 2) ≤ Real.exp (1 / 4) := by
    apply Real.exp_le_exp.mpr
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg c]
  -- the width
  have hpos : 0 < (S - Real.log (1 + acut) * Real.exp (4 * acut ^ 2)
      - 4 * Real.sqrt Real.pi * Real.exp (1 / 4)) / (2 * Real.sqrt Real.pi) := by
    apply div_pos _ (by positivity)
    unfold Sadm at hS
    linarith
  have e2 : (S - Real.log (1 + acut) * Real.exp (4 * acut ^ 2)
      - 4 * Real.sqrt Real.pi * Real.exp (1 / 4)) / (2 * Real.sqrt Real.pi)
      = S / (2 * Real.sqrt Real.pi)
        - Real.log (1 + acut) * Real.exp (4 * acut ^ 2) / (2 * Real.sqrt Real.pi)
        - 2 * Real.exp (1 / 4) := by
    field_simp
    ring
  rw [e2] at hpos
  linarith

/-- **An admissible width exists**, with no hypothesis, for every `Spectrum`. -/
theorem exists_admissible_width (Z : Spectrum ι) : ∃ S > 0, ∀ c, 0 ≤ k Z.γ S c :=
  ⟨Sadm, Sadm_pos, fun c => (k_pos_of_Sadm_le Z (HandChain.explicitFormula_all Z) le_rfl c).le⟩


/-- **`hne`**, with no hypothesis. -/
theorem admissible_nonempty (Z : Spectrum ι) :
    ({S : ℝ | 0 < S ∧ ∀ c, 0 ≤ k Z.γ S c}).Nonempty := by
  obtain ⟨S, hS, h⟩ := exists_admissible_width Z
  exact ⟨S, hS, h⟩


/-- **RH is `Λ_R = 0`**, with no hypothesis. -/
theorem lambdaR_eq_zero_iff_RH (Z : Spectrum ι) : LambdaR Z.γ = 0 ↔ RiemannHypothesis :=
  EmergenceBound.lambdaR_eq_zero_iff_RH Z (admissible_nonempty Z)

/-- **Closure form**, with no hypothesis: Implication III holds iff the admissible set is stable
under `S ↦ S/√2`. -/
theorem admissible_descent_iff (Z : Spectrum ι) :
    ImplicationIII Z.γ ↔
      ∀ S : ℝ, 0 < S → (∀ c, 0 ≤ k Z.γ S c) → ∀ c, 0 ≤ k Z.γ (S / Real.sqrt 2) c :=
  Closure.admissible_descent_iff Z (admissible_nonempty Z)

/-- **The closure form, read through RH**, with no hypothesis. -/
theorem rh_iff_halving_stable (Z : Spectrum ι) :
    RiemannHypothesis ↔
      ∀ S : ℝ, 0 < S → (∀ c, 0 ≤ k Z.γ S c) → ∀ c, 0 ≤ k Z.γ (S / Real.sqrt 2) c :=
  Closure.rh_iff_halving_stable Z (admissible_nonempty Z)

/-- The starting width is fixed once, including when the requested depth changes. -/
def dyadicWidth (n : ℕ) : ℝ := Sadm / (Real.sqrt 2)^n

private theorem cut_scale_lower_bounds : 6 ≤ Acut ∧ 350 ≤ acut := by
  have hp : 1 ≤ Real.log Real.pi := (Real.le_log_iff_exp_le Real.pi_pos).mpr
    (by linarith [Real.exp_one_lt_d9,Real.pi_gt_three])
  have hA : 6 ≤ Acut := by
    unfold Acut HalfNotchBound.Cpsi
    linarith [EmergenceBound.closeA_le_aPsi, EmergenceBound.closeA_pos,
      Real.log_two_gt_d9, HalfNotchBound.primeB_nonneg 1]
  have e : (350:ℝ) ≤ Real.exp 6 := by
    have he := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 27/10)
      (by linarith [Real.exp_one_gt_d9] : (27/10:ℝ) ≤ Real.exp 1) 6
    have h6 : Real.exp (6:ℝ) = (Real.exp 1)^6 := by
      simpa only [Nat.cast_ofNat, mul_one] using Real.exp_nat_mul 1 6
    rw [h6]
    exact (by norm_num : (350:ℝ) ≤ (27/10)^6).trans he
  exact ⟨hA,e.trans (Real.exp_le_exp.mpr hA)⟩

/-- Evaluate the existing archimedean cut at half of `acut`. This gives strict positivity
at every centre down to a smaller, still explicit, absolute width. -/
theorem zeta_pos_above_smaller_cut {b : ℝ} (hb : Real.exp (2*acut^2) ≤ b) (c : ℝ) :
    0 < k ZetaSpectrum.spectrum.γ b c := by
  obtain ⟨hA,ha⟩ := cut_scale_lower_bounds
  let X := Real.exp (acut^2)
  have hX : acut^2+1 ≤ X := Real.add_one_le_exp _
  have hx1 : 1 ≤ X := by linarith [sq_nonneg acut]
  have hbig : Real.exp (2*acut^2) = X*X := by
    dsimp [X]; rw [← Real.exp_add]; congr 1; ring
  rw [hbig] at hb
  have h1 : 1 ≤ b := (by nlinarith [mul_nonneg (sub_nonneg.mpr hx1) (sub_nonneg.mpr hx1)] : 1 ≤ X*X).trans hb
  have hpos : 0 < b := by linarith
  have hπ : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hπ2 : Real.sqrt Real.pi ≤ 2 := by
    have h := Real.sqrt_le_sqrt Real.pi_lt_four.le
    norm_num at h
    exact h
  have he : Real.exp (1/4:ℝ) ≤ 3 :=
    (Real.exp_le_exp.mpr (by norm_num : (1/4:ℝ) ≤ 1)).trans (by linarith [Real.exp_one_lt_d9])
  have hp24 := mul_le_mul hπ2 he (Real.exp_pos _).le (by norm_num : (0:ℝ) ≤ 2)
  let L := Real.log (1 + acut/2)
  have hlo : Acut - Real.log 2 ≤ L := by
    rw [← Real.log_exp Acut, ← Real.log_div (Real.exp_ne_zero _) (by norm_num)]
    apply Real.log_le_log (by positivity)
    change acut/2 ≤ 1+acut/2
    linarith
  have hhi : L ≤ acut/2 := by
    have h := Real.log_le_sub_one_of_pos (by linarith : 0 < 1+acut/2)
    dsimp [L]
    linarith
  have hB := HalfNotchBound.primeB_anti ZetaSpectrum.spectrum EF8.explicitFormula_zeta one_pos h1
  have hbr : 1/4 ≤ L-HalfNotchBound.Cpsi-Real.log Real.pi-2*primeB b := by
    unfold Acut at hlo
    linarith [Real.log_two_lt_d9]
  have hsaving : 4*L+97 ≤ X := by nlinarith [sq_nonneg (acut-2)]
  have hcost := mul_nonneg (sub_nonneg.mpr hsaving) (le_trans zero_le_one hx1)
  have hmargin : 0 < (b/4 - L*X - 4*Real.sqrt Real.pi*Real.exp (1/4)) /
      (2*Real.sqrt Real.pi) := by
    apply div_pos _ (by positivity)
    nlinarith only [hcost,hb,hx1,hp24]
  have hsplit : (b/4 - L*X - 4*Real.sqrt Real.pi*Real.exp (1/4))/(2*Real.sqrt Real.pi) =
      b/(2*Real.sqrt Real.pi)*(1/4) - L*X/(2*Real.sqrt Real.pi) - 2*Real.exp (1/4) := by
    field_simp; ring
  rw [hsplit] at hmargin
  have hk := k_ge_cut ZetaSpectrum.spectrum EF8.explicitFormula_zeta hpos (by linarith : 0 < acut/2) c
  rw [show 4*(acut/2)^2 = acut^2 by ring] at hk
  change b/(2*Real.sqrt Real.pi)*(L-HalfNotchBound.Cpsi-Real.log Real.pi-2*primeB b)
    - L*X/(2*Real.sqrt Real.pi)-2*Real.exp ((1/4-c^2)/b^2) ≤ _ at hk
  have hmain := mul_le_mul_of_nonneg_left hbr (show 0 ≤ b/(2*Real.sqrt Real.pi) by positivity)
  have hpole : Real.exp ((1/4-c^2)/b^2) ≤ Real.exp (1/4) := by
    apply Real.exp_le_exp.mpr; rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg c, sq_nonneg (b-1)]
  linarith only [hk,hmain,hmargin,hpole]

theorem dyadic_pos_of_index_bound (n : ℕ) (hn : (n:ℝ) ≤ 2*acut^2) (c : ℝ) :
    0 < k ZetaSpectrum.spectrum.γ (dyadicWidth n) c := by
  apply zeta_pos_above_smaller_cut
  unfold dyadicWidth
  apply (le_div_iff₀ (by positivity)).mpr
  have hq : Real.sqrt 2 ≤ Real.exp 1 := by
    have h2 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    nlinarith [sq_nonneg (Real.sqrt 2-1),Real.exp_one_gt_d9]
  have hnexp : (Real.sqrt 2)^n ≤ Real.exp (2*acut^2) := calc
    (Real.sqrt 2)^n ≤ (Real.exp 1)^n := pow_le_pow_left₀ (by positivity) hq n
    _ = Real.exp (n:ℝ) := by simp 
    _ ≤ _ := Real.exp_le_exp.mpr hn
  have h1 : 1 ≤ Real.log (1+acut) := (by linarith [cut_scale_lower_bounds.1] : 1 ≤ Acut).trans Acut_le
  have h := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (4*acut^2)).le
  unfold Sadm
  calc
    _ ≤ Real.exp (2*acut^2)*Real.exp (2*acut^2) := mul_le_mul_of_nonneg_left hnexp (by positivity)
    _ = Real.exp (4*acut^2) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := by linarith [show 0 ≤ 4*Real.sqrt Real.pi*Real.exp (1/4) by positivity]

/-- A conservative integer bound obtained from `350 ≤ acut`. -/
theorem dyadic_pos_through_245000 (n : ℕ) (hn : n ≤ 245000) (c : ℝ) :
    0 < k ZetaSpectrum.spectrum.γ (dyadicWidth n) c := by
  apply dyadic_pos_of_index_bound
  have ha := cut_scale_lower_bounds.2
  have he := mul_le_mul ha ha (by norm_num : (0:ℝ) ≤ 350) (by linarith : 0 ≤ acut)
  have hn' : (n:ℝ) ≤ 245000 := by exact_mod_cast hn
  nlinarith only [he,hn']


end Topimatic.AdmissibleWidth

