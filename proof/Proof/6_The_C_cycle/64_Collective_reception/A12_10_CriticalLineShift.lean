/- Principal attachment: A12; location: Proof.
Used by the 33 anchors: A12, A13, AF, T1. -/
import Proof.«6_The_C_cycle».«64_Collective_reception».A12_09_DigammaIntegrability
import Proof.«4_Entry_before_P».«42_Density_and_rigidity».T03_01_OneWidthDensity

/-!
# Towards `ExplicitFormula`, step E7: from `Re s = 2` to `Re s = ½`

With `H = h_c + h_{−c}` (`HH`) and `Q(s) = 1/s + 1/(s − 1) + ψ(s/2)/2`:
* `rectInt_shift`: on `[½, 2] × [−T, T]`, `∮ H Q = 2πi H(1)`: the pole of `1/(s − 1)`, the rest being
  holomorphic for `Re s > 0`;
* `shift`: the horizontal sides tend to `0`, hence
  `i ∫ H Q(2 + iy) dy − i ∫ H Q(½ + iy) dy = 2πi H(1)`;
* `integral_V` (**E7**): by E1, `ξ'/ξ = Q − (log π)/2 + ζ'/ζ` on `Re s = 2`, and
  `∫ V = 2π H(1) + ∫ H Q(½ + iy) dy − S√π log π − Σ_n (I_c(n) + I_{−c}(n))`,
  `I_c(n)` the prime integrals of E0.
No `sorry`, no `axiom`.
-/

open Topimatic MeasureTheory Filter Topology Complex
open scoped Interval

noncomputable section

namespace Topimatic.EF7

open EF5 EF6

/-! ## The shifted rectangle -/

/-- `h_c + h_{−c}`. -/
def HH (S c : ℝ) (s : ℂ) : ℂ := hC S c s + hC S (-c) s

lemma differentiable_HH (S c : ℝ) : Differentiable ℂ (HH S c) :=
  (differentiable_hC S c).add (differentiable_hC S (-c))

def gQ (S c : ℝ) (s : ℂ) : ℂ := HH S c s * Q s

def Rr (S c : ℝ) (s : ℂ) : ℂ := HH S c s * (1 / s + digammaC (s / 2) / 2)

lemma gQ_split (S c : ℝ) : gQ S c = fun s => HH S c s * (s - 1)⁻¹ + Rr S c s := by
  funext s
  unfold gQ Rr Q
  ring

lemma differentiableAt_Rr (S c : ℝ) {s : ℂ} (h0 : 0 < s.re) : DifferentiableAt ℂ (Rr S c) s := by
  have hs0 : s ≠ 0 := by rintro rfl; simp at h0
  have hre : 0 < (s / 2).re := by simp; linarith
  have dh : DifferentiableAt ℂ (fun u : ℂ => u / 2) s := by fun_prop
  have d3 : DifferentiableAt ℂ (fun u : ℂ => digammaC (u / 2)) s :=
    DifferentiableAt.comp (g := digammaC) (f := fun u : ℂ => u / 2) s
      (differentiableAt_digamma hre) dh
  have da : DifferentiableAt ℂ (fun u : ℂ => 1 / u) s := by
    simpa [one_div] using differentiableAt_inv hs0
  show DifferentiableAt ℂ (fun u => HH S c u * (1 / u + digammaC (u / 2) / 2)) s
  exact (differentiable_HH S c s).mul (da.add (d3.div_const 2))

def zs (n : ℕ) : ℂ := ⟨1 / 2, -((n : ℝ) + 1)⟩

def ws (n : ℕ) : ℂ := ⟨2, (n : ℝ) + 1⟩

lemma uIcc_re (n : ℕ) : Set.uIcc (zs n).re (ws n).re = Set.Icc (1 / 2) 2 :=
  Set.uIcc_of_le (by show (1 / 2 : ℝ) ≤ 2; norm_num)

lemma re_of_onBoundary {n : ℕ} {s : ℂ} (hs : EF.OnBoundary (zs n) (ws n) s) :
    1 / 2 ≤ s.re ∧ s.re ≤ 2 := by
  rcases hs with ⟨h1, _⟩ | ⟨_, h2 | h2⟩
  · rw [uIcc_re] at h1; exact h1
  · rw [h2]; show (1 / 2 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) ≤ 2; norm_num
  · rw [h2]; show (1 / 2 : ℝ) ≤ 2 ∧ (2 : ℝ) ≤ 2; norm_num

/-- **The pole.** `∮ H Q = 2πi H(1)` on `[½, 2] × [−(n + 1), n + 1]`. -/
theorem rectInt_shift (S c : ℝ) (n : ℕ) :
    EF.rectInt (gQ S c) (zs n) (ws n) = 2 * Real.pi * I * HH S c 1 := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have a1 : (zs n).re < (1 : ℂ).re := by show (1 / 2 : ℝ) < (1 : ℂ).re; simp; norm_num
  have a2 : (1 : ℂ).re < (ws n).re := by show (1 : ℂ).re < 2; simp
  have a3 : (zs n).im < (1 : ℂ).im := by show -((n : ℝ) + 1) < (1 : ℂ).im; simp; linarith
  have a4 : (1 : ℂ).im < (ws n).im := by show (1 : ℂ).im < (n : ℝ) + 1; simp; linarith
  have hint1 : EF.RectIntegrable (fun s => HH S c s * (s - 1)⁻¹) (zs n) (ws n) :=
    EF.rectIntegrable_of_continuousAt fun s hs =>
      (differentiable_HH S c s).continuousAt.mul ((continuousAt_id.sub continuousAt_const).inv₀
        (sub_ne_zero.mpr (EF.ne_of_inside a1 a2 a3 a4 hs)))
  have hint2 : EF.RectIntegrable (Rr S c) (zs n) (ws n) :=
    EF.rectIntegrable_of_continuousAt fun s hs =>
      (differentiableAt_Rr S c (by linarith [(re_of_onBoundary hs).1])).continuousAt
  have h0 : EF.rectInt (Rr S c) (zs n) (ws n) = 0 := by
    refine EF.rectInt_eq_zero fun s hs => (differentiableAt_Rr S c ?_).differentiableWithinAt
    rw [Complex.mem_reProdIm, uIcc_re] at hs
    linarith [hs.1.1]
  rw [gQ_split, EF.rectInt_add hint1 hint2, EF.rectInt_residue (differentiable_HH S c) a1 a2 a3 a4,
    h0, add_zero]

lemma rectInt_shift_split (S c : ℝ) (n : ℕ) :
    EF.rectInt (gQ S c) (zs n) (ws n)
      = ((∫ x : ℝ in (1 / 2 : ℝ)..2, gQ S c ((x : ℂ) + ((-((n : ℝ) + 1) : ℝ) : ℂ) * I))
        - ∫ x : ℝ in (1 / 2 : ℝ)..2, gQ S c ((x : ℂ) + (((n : ℝ) + 1 : ℝ) : ℂ) * I))
        + (I • (∫ y : ℝ in -((n : ℝ) + 1)..((n : ℝ) + 1), gQ S c (((2 : ℝ) : ℂ) + (y : ℂ) * I))
          - I • (∫ y : ℝ in -((n : ℝ) + 1)..((n : ℝ) + 1),
              gQ S c (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I))) := by
  show (∫ x : ℝ in (1 / 2 : ℝ)..2, gQ S c ((x : ℂ) + ((-((n : ℝ) + 1) : ℝ) : ℂ) * I))
      - (∫ x : ℝ in (1 / 2 : ℝ)..2, gQ S c ((x : ℂ) + (((n : ℝ) + 1 : ℝ) : ℂ) * I))
      + I • (∫ y : ℝ in -((n : ℝ) + 1)..((n : ℝ) + 1), gQ S c (((2 : ℝ) : ℂ) + (y : ℂ) * I))
      - I • (∫ y : ℝ in -((n : ℝ) + 1)..((n : ℝ) + 1),
          gQ S c (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) = _
  abel

/-! ## The horizontal sides -/

lemma norm_gQ_horiz {S : ℝ} (hS : 0 < S) (c : ℝ) {s : ℂ} (h1 : 1 / 2 ≤ s.re) (h2 : s.re ≤ 2)
    (hT : 1 ≤ |s.im|) :
    ‖gQ S c s‖ ≤ 2 * Real.exp ((9 / 4 + c ^ 2) / S ^ 2) * Real.exp (-(s.im ^ 2) / (2 * S ^ 2))
      * ((5 + 2 * K0) * |s.im| ^ 4) := by
  unfold gQ HH
  rw [norm_mul]
  have ha := norm_hC_horiz hS c (s := s) (by linarith) h2
  have hb := norm_hC_horiz hS (-c) (s := s) (by linarith) h2
  rw [neg_sq] at hb
  have hq := norm_Q_le h1 h2 (by
    have := Complex.abs_im_le_norm (s - 1)
    simp at this
    linarith)
  have hK := K0_nonneg
  have hT4 : |s.im| ≤ |s.im| ^ 4 := le_self_pow₀ hT (by norm_num)
  have h14 : 1 ≤ |s.im| ^ 4 := one_le_pow₀ hT
  have hq' : ‖Q s‖ ≤ (5 + 2 * K0) * |s.im| ^ 4 := by
    nlinarith [mul_le_mul_of_nonneg_left h14 (by linarith : (0 : ℝ) ≤ 5 + K0),
      mul_le_mul_of_nonneg_left hT4 hK]
  have hsum : ‖hC S c s + hC S (-c) s‖ ≤ ‖hC S c s‖ + ‖hC S (-c) s‖ := norm_add_le _ _
  have hX : 0 ≤ Real.exp ((9 / 4 + c ^ 2) / S ^ 2) * Real.exp (-(s.im ^ 2) / (2 * S ^ 2)) := by
    positivity
  calc ‖hC S c s + hC S (-c) s‖ * ‖Q s‖
      ≤ (Real.exp ((9 / 4 + c ^ 2) / S ^ 2) * Real.exp (-(s.im ^ 2) / (2 * S ^ 2))
        + Real.exp ((9 / 4 + c ^ 2) / S ^ 2) * Real.exp (-(s.im ^ 2) / (2 * S ^ 2)))
        * ((5 + 2 * K0) * |s.im| ^ 4) :=
        mul_le_mul (hsum.trans (add_le_add ha hb)) hq' (norm_nonneg _) (by positivity)
    _ = 2 * Real.exp ((9 / 4 + c ^ 2) / S ^ 2) * Real.exp (-(s.im ^ 2) / (2 * S ^ 2))
      * ((5 + 2 * K0) * |s.im| ^ 4) := by ring

lemma norm_horiz_shift {S : ℝ} (hS : 0 < S) (c : ℝ) (n : ℕ) (τ : ℝ) (hτ : |τ| = (n : ℝ) + 1) :
    ‖∫ x : ℝ in (1 / 2 : ℝ)..2, gQ S c ((x : ℂ) + (τ : ℂ) * I)‖
      ≤ 2 * Real.exp ((9 / 4 + c ^ 2) / S ^ 2) * Real.exp (-(((n : ℝ) + 1) ^ 2) / (2 * S ^ 2))
        * ((5 + 2 * K0) * ((n : ℝ) + 1) ^ 4) * (3 / 2) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 1 / 2) (b := 2)
    (f := fun x : ℝ => gQ S c ((x : ℂ) + (τ : ℂ) * I))
    (C := 2 * Real.exp ((9 / 4 + c ^ 2) / S ^ 2) * Real.exp (-(((n : ℝ) + 1) ^ 2) / (2 * S ^ 2))
        * ((5 + 2 * K0) * ((n : ℝ) + 1) ^ 4))
    (fun x hx => by
      rw [Set.uIoc_of_le (by norm_num)] at hx
      have hre : ((x : ℂ) + (τ : ℂ) * I).re = x := by simp
      have him : ((x : ℂ) + (τ : ℂ) * I).im = τ := by simp
      have := norm_gQ_horiz hS c (s := (x : ℂ) + (τ : ℂ) * I) (by rw [hre]; linarith [hx.1])
        (by rw [hre]; exact hx.2) (by rw [him, hτ]; linarith)
      rw [him, ← sq_abs τ, hτ] at this
      exact this)
  have e : |(2 : ℝ) - 1 / 2| = 3 / 2 := by norm_num
  rwa [e] at h

lemma tendsto_succ : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
  tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds

lemma tendsto_horiz_shift {S : ℝ} (hS : 0 < S) (c : ℝ) :
    Tendsto (fun n : ℕ =>
      (∫ x : ℝ in (1 / 2 : ℝ)..2, gQ S c ((x : ℂ) + ((-((n : ℝ) + 1) : ℝ) : ℂ) * I))
        - ∫ x : ℝ in (1 / 2 : ℝ)..2, gQ S c ((x : ℂ) + (((n : ℝ) + 1 : ℝ) : ℂ) * I))
      atTop (𝓝 0) := by
  set E := Real.exp ((9 / 4 + c ^ 2) / S ^ 2) with hE
  have hlim : Tendsto (fun n : ℕ => 6 * E * (5 + 2 * K0)
      * (((n : ℝ) + 1) ^ 4 * Real.exp (-(((n : ℝ) + 1) ^ 2) / (2 * S ^ 2)))) atTop (𝓝 0) := by
    have := ((tendsto_poly_gauss hS).comp tendsto_succ).const_mul (6 * E * (5 + 2 * K0))
    rw [mul_zero] at this
    exact this
  refine squeeze_zero_norm (fun n => ?_) hlim
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 := norm_horiz_shift hS c n (-((n : ℝ) + 1)) (by rw [abs_neg, abs_of_pos (by linarith)])
  have h2 := norm_horiz_shift hS c n ((n : ℝ) + 1) (abs_of_pos (by linarith))
  refine (norm_sub_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
  ring

/-! ## The shift -/

lemma gQ_line (S c σ y : ℝ) :
    gQ S c ((σ : ℂ) + (y : ℂ) * I)
      = EF.hLine S c σ y * Q ((σ : ℂ) + (y : ℂ) * I)
        + EF.hLine S (-c) σ y * Q ((σ : ℂ) + (y : ℂ) * I) := by
  unfold gQ HH
  rw [hC_line, hC_line]
  ring

lemma integrable_gQ_line {S : ℝ} (hS : 0 < S) (c : ℝ) {σ : ℝ} (h1 : 1 / 2 ≤ σ) (h2 : σ ≤ 2)
    (h3 : 1 / 2 ≤ |σ - 1|) :
    Integrable (fun y : ℝ => gQ S c ((σ : ℂ) + (y : ℂ) * I)) := by
  simp_rw [gQ_line]
  exact (integrable_Q_line hS c h1 h2 h3).add (integrable_Q_line hS (-c) h1 h2 h3)

/-- **The shift from `Re s = 2` to `Re s = ½`.** -/
theorem shift {S : ℝ} (hS : 0 < S) (c : ℝ) :
    I • (∫ y : ℝ, gQ S c (((2 : ℝ) : ℂ) + (y : ℂ) * I))
      - I • (∫ y : ℝ, gQ S c (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I))
      = 2 * Real.pi * I * HH S c 1 := by
  have hb : Tendsto (fun n : ℕ => -((n : ℝ) + 1)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp tendsto_succ
  have i2 := integrable_gQ_line hS c (σ := 2) (by norm_num) le_rfl (by norm_num)
  have i12 := integrable_gQ_line hS c (σ := 1 / 2) le_rfl (by norm_num) (by norm_num)
  have v2 := intervalIntegral_tendsto_integral i2 hb tendsto_succ
  have v12 := intervalIntegral_tendsto_integral i12 hb tendsto_succ
  have hv := (v2.const_smul I).sub (v12.const_smul I)
  have h := (tendsto_horiz_shift hS c).add hv
  rw [zero_add] at h
  have hc : Tendsto (fun n : ℕ => EF.rectInt (gQ S c) (zs n) (ws n)) atTop
      (𝓝 (2 * Real.pi * I * HH S c 1)) := by
    simp_rw [rectInt_shift]
    exact tendsto_const_nhds
  refine tendsto_nhds_unique (h.congr fun n => ?_) hc
  rw [rectInt_shift_split]

/-! ## The line `Re s = 2`: E1 -/

/-- `ζ'/ζ` on `Re s = 2`. -/
def Zd (y : ℝ) : ℂ :=
  deriv riemannZeta (((2 : ℝ) : ℂ) + (y : ℂ) * I) / riemannZeta (((2 : ℝ) : ℂ) + (y : ℂ) * I)

lemma logDeriv_two (y : ℝ) :
    logDeriv xi (((2 : ℝ) : ℂ) + (y : ℂ) * I)
      = Q (((2 : ℝ) : ℂ) + (y : ℂ) * I) - ((Real.log Real.pi : ℝ) : ℂ) / 2 + Zd y := by
  rw [logDeriv_apply, EF.xi_logDeriv (by norm_num)]
  unfold Q Zd
  ring

/-- `Σ_n ‖Λ(n) n^{−2}‖`. -/
def Kz : ℝ := ∑' n : ℕ, ‖LSeries.term (fun m => (ArithmeticFunction.vonMangoldt m : ℂ)) 2 n‖

lemma norm_Zd_le (y : ℝ) : ‖Zd y‖ ≤ Kz := by
  set s : ℂ := ((2 : ℝ) : ℂ) + (y : ℂ) * I with hsdef
  have hs : 1 < s.re := by norm_num [hsdef]
  have hL := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs
  have hsum := (ArithmeticFunction.LSeriesSummable_vonMangoldt hs).norm
  have hnorm : ∀ n : ℕ, ‖LSeries.term (fun m => (ArithmeticFunction.vonMangoldt m : ℂ)) s n‖
      = ‖LSeries.term (fun m => (ArithmeticFunction.vonMangoldt m : ℂ)) 2 n‖ := by
    intro n
    simp [LSeries.norm_term_eq, hsdef]
  unfold Zd
  rw [← hsdef, ← norm_neg, ← neg_div, ← hL]
  unfold LSeries
  refine (norm_tsum_le_tsum_norm hsum).trans (le_of_eq ?_)
  unfold Kz
  exact tsum_congr hnorm

lemma continuous_Zd : Continuous Zd := by
  refine continuous_iff_continuousAt.mpr fun y => ?_
  have hre : (((2 : ℝ) : ℂ) + (y : ℂ) * I).re = 2 := by simp
  have hs1 : ((2 : ℝ) : ℂ) + (y : ℂ) * I ≠ 1 := fun e => by
    rw [e] at hre
    norm_num at hre
  have hz : riemannZeta (((2 : ℝ) : ℂ) + (y : ℂ) * I) ≠ 0 :=
    riemannZeta_ne_zero_of_one_le_re (by rw [hre]; norm_num)
  have h1 : ContinuousAt (deriv riemannZeta) (((2 : ℝ) : ℂ) + (y : ℂ) * I) :=
    (ZetaSpectrum.analyticOnNhd_zeta _ hs1).deriv.continuousAt
  have h2 : ContinuousAt riemannZeta (((2 : ℝ) : ℂ) + (y : ℂ) * I) :=
    (differentiableAt_riemannZeta hs1).continuousAt
  have hl : ContinuousAt (fun u : ℝ => ((2 : ℝ) : ℂ) + (u : ℂ) * I) y := by fun_prop
  have c1 := ContinuousAt.comp (g := deriv riemannZeta)
    (f := fun u : ℝ => ((2 : ℝ) : ℂ) + (u : ℂ) * I) h1 hl
  have c2 := ContinuousAt.comp (g := riemannZeta)
    (f := fun u : ℝ => ((2 : ℝ) : ℂ) + (u : ℂ) * I) h2 hl
  exact c1.div c2 hz

lemma integral_hLine {S : ℝ} (hS : 0 < S) (c σ : ℝ) :
    ∫ t : ℝ, EF.hLine S c σ t = ((S * Real.sqrt Real.pi : ℝ) : ℂ) := by
  have h := EF.gauss_line hS c σ 0
  simpa using h

/-- The prime integrals of E0, on `Re s = 2`. -/
def Ic (S c : ℝ) (n : ℕ) : ℂ :=
  ∫ t : ℝ, EF.hLine S c 2 t
    * LSeries.term (fun m => (ArithmeticFunction.vonMangoldt m : ℂ)) (((2 : ℝ) : ℂ) + I * (t : ℂ)) n

lemma integral_prime {S : ℝ} (hS : 0 < S) (c : ℝ) :
    ∫ y : ℝ, EF.hLine S c 2 y * Zd y = -∑' n : ℕ, Ic S c n := by
  have h := EF.prime_line hS c (σ := 2) (by norm_num)
  have e : ∀ y : ℝ, EF.hLine S c 2 y * Zd y
      = -(EF.hLine S c 2 y * (-(deriv riemannZeta (((2 : ℝ) : ℂ) + I * (y : ℂ))
          / riemannZeta (((2 : ℝ) : ℂ) + I * (y : ℂ))))) := by
    intro y
    unfold Zd
    rw [mul_comm (y : ℂ) I]
    ring
  simp_rw [e]
  rw [integral_neg, h]
  rfl

/-- **E7.** -/
theorem integral_V {S : ℝ} (hS : 0 < S) (c : ℝ) :
    ∫ y : ℝ, V S c y
      = 2 * Real.pi * HH S c 1 + (∫ y : ℝ, gQ S c (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I))
        - ((Real.log Real.pi * (S * Real.sqrt Real.pi) : ℝ) : ℂ)
        - (∑' n : ℕ, Ic S c n + ∑' n : ℕ, Ic S (-c) n) := by
  set L : ℂ := ((Real.log Real.pi : ℝ) : ℂ) with hL
  have iA := integrable_gQ_line hS c (σ := 2) (by norm_num) le_rfl (by norm_num)
  have iH : Integrable (fun y : ℝ => EF.hLine S c 2 y + EF.hLine S (-c) 2 y) :=
    (integrable_hLine hS c 2).add (integrable_hLine hS (-c) 2)
  have iB : Integrable (fun y : ℝ => (EF.hLine S c 2 y + EF.hLine S (-c) 2 y) * (-L / 2)) :=
    iH.mul_const _
  have hZb : ∀ y, ‖Zd y‖ ≤ Kz + 0 * |y| := fun y => by simpa using norm_Zd_le y
  have iC1 := integrable_hLine_mul hS c 2 Kz 0 le_rfl continuous_Zd hZb
  have iC2 := integrable_hLine_mul hS (-c) 2 Kz 0 le_rfl continuous_Zd hZb
  have hV : (fun y : ℝ => V S c y) = fun y : ℝ => (gQ S c (((2 : ℝ) : ℂ) + (y : ℂ) * I)
      + (EF.hLine S c 2 y + EF.hLine S (-c) 2 y) * (-L / 2))
      + (EF.hLine S c 2 y * Zd y + EF.hLine S (-c) 2 y * Zd y) := by
    funext y
    unfold V gQ HH
    rw [logDeriv_two, hC_line, hC_line]
    ring
  have iAB : Integrable (fun y : ℝ => gQ S c (((2 : ℝ) : ℂ) + (y : ℂ) * I)
      + (EF.hLine S c 2 y + EF.hLine S (-c) 2 y) * (-L / 2)) := iA.add iB
  have iC : Integrable (fun y : ℝ => EF.hLine S c 2 y * Zd y + EF.hLine S (-c) 2 y * Zd y) :=
    iC1.add iC2
  rw [hV, integral_add iAB iC, integral_add iA iB, integral_add iC1 iC2,
    integral_prime hS c, integral_prime hS (-c)]
  have hm : ∫ a : ℝ, (EF.hLine S c 2 a + EF.hLine S (-c) 2 a) * (-L / 2)
      = (∫ a : ℝ, (EF.hLine S c 2 a + EF.hLine S (-c) 2 a)) * (-L / 2) :=
    MeasureTheory.integral_mul_const _ _
  rw [hm, integral_add
      (integrable_hLine hS c 2) (integrable_hLine hS (-c) 2), integral_hLine hS, integral_hLine hS]
  have hsh := shift hS c
  simp only [smul_eq_mul] at hsh
  set A := ∫ y : ℝ, gQ S c (((2 : ℝ) : ℂ) + (y : ℂ) * I) with hA
  set B := ∫ y : ℝ, gQ S c (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) with hB
  rw [hL]
  push_cast
  linear_combination (-I) * hsh + (A - 2 * Real.pi * HH S c 1 - B) * I_sq

end Topimatic.EF7

