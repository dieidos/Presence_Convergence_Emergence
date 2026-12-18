/- Principal attachment: T3; location: Proof.
Role: support of T3, imported by its link T03_04_Link. -/
import Proof.«1_Framework».T01_01_Foundation

/-!
# Lemmas T.2, T.4 and Corollary D′; density at one width (Theorem 4.2.b), with the count of zeros, the spectral density of a wheel and its smooth truncation, and the value −1 off the line

These declarations were in `T01_01_Foundation`; no other declaration of T01_01 uses them.
-/

open Complex TopologicalSpace

noncomputable section

namespace Topimatic

variable {ι : Type*}

/-! ## Lemmas T.2, T.4 and Corollary D′ -/

open MeasureTheory in
/-- Pulling a complex constant out of an integral over `ℝ`. -/
lemma cint_const_mul (r : ℂ) (f : ℝ → ℂ) : ∫ x : ℝ, r * f x = r * ∫ x : ℝ, f x := by
  simpa [smul_eq_mul] using integral_smul r f

/-- Fourier transform of a translate along the real line (complex Gaussian integral):
`∫ g_S(w − c) e^{icξ} dc = √(2π) S e^{iwξ} e^{−S²ξ²/2}`. -/
lemma gauss_translate_fourier (S : ℝ) (hS : 0 < S) (w : ℂ) (ξ : ℝ) :
    ∫ c : ℝ, g S (w - c) * Complex.exp (I * c * ξ)
      = ((Real.sqrt (2 * Real.pi) * S : ℝ) : ℂ) * Complex.exp (I * w * ξ)
        * Complex.exp (-(((S ^ 2 * ξ ^ 2 / 2) : ℝ) : ℂ)) := by
  have hS' : (S : ℂ) ≠ 0 := by exact_mod_cast hS.ne'
  have hfun : (fun c : ℝ => g S (w - c) * Complex.exp (I * c * ξ))
      = fun c : ℝ => Complex.exp ((-(1 / (2 * (S : ℂ) ^ 2))) * c ^ 2
          + (w / (S : ℂ) ^ 2 + I * ξ) * c + (-(w ^ 2 / (2 * (S : ℂ) ^ 2)))) := by
    funext c
    rw [g, ← Complex.exp_add]
    congr 1
    field_simp
    ring
  have hb : (-(1 / (2 * (S : ℂ) ^ 2))).re < 0 := by
    have : -(1 / (2 * (S : ℂ) ^ 2)) = ((-(1 / (2 * S ^ 2))) : ℝ) := by push_cast; ring
    rw [this, Complex.ofReal_re]
    have : 0 < 1 / (2 * S ^ 2) := by positivity
    linarith
  rw [hfun, integral_cexp_quadratic hb]
  have hconst : ((Real.pi : ℂ) / -(-(1 / (2 * (S : ℂ) ^ 2)))) ^ (1 / 2 : ℂ)
      = ((Real.sqrt (2 * Real.pi) * S : ℝ) : ℂ) := by
    have hr : (Real.pi : ℂ) / -(-(1 / (2 * (S : ℂ) ^ 2)))
        = (((Real.sqrt (2 * Real.pi) * S) ^ 2 : ℝ) : ℂ) := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      push_cast
      field_simp
    rw [hr, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
  rw [hconst, mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

open MeasureTheory in
/-- **Representation by translates.** For `f` with compact support, with
`h(ξ) = f(ξ) e^{S²ξ²/2}` and `H(c) = (1/2π) ∫ h(ξ) e^{icξ} dξ`,
`PW f (w) = (√(2π)/S) ∫ g_S(w − c) H(c) dc` (Fubini and `gauss_translate_fourier`). -/
lemma PW_eq_translates (S : ℝ) (hS : 0 < S) (f : ℝ → ℝ) (hfc : Continuous f)
    (hc : HasCompactSupport f) (w : ℂ) :
    PW (fun ξ => (f ξ : ℂ)) w
      = (((Real.sqrt (2 * Real.pi) / S) : ℝ) : ℂ) * ∫ c : ℝ, g S (w - c)
          * ((1 / (2 * Real.pi) : ℝ) * ∫ ξ : ℝ, ((f ξ * Real.exp (S ^ 2 * ξ ^ 2 / 2) : ℝ) : ℂ)
            * Complex.exp (I * c * ξ)) := by
  set h : ℝ → ℂ := fun ξ => ((f ξ * Real.exp (S ^ 2 * ξ ^ 2 / 2) : ℝ) : ℂ) with hh
  have hhc : Continuous h := by fun_prop
  have hhs : HasCompactSupport h := by
    have h1 : HasCompactSupport (fun ξ => f ξ * Real.exp (S ^ 2 * ξ ^ 2 / 2)) := hc.mul_right
    exact h1.comp_left (g := fun r : ℝ => (r : ℂ)) Complex.ofReal_zero
  have hhint : Integrable h := hhc.integrable_of_hasCompactSupport hhs
  -- the double integrand and its integrability
  set F : ℝ → ℝ → ℂ := fun c ξ => g S (w - c) * (h ξ * Complex.exp (I * c * ξ)) with hF
  have hgb : ∀ c : ℝ, ‖g S (w - c)‖ ≤ Real.exp (w.im ^ 2 / (2 * S ^ 2))
      * Real.exp (-((c - w.re) ^ 2) / (2 * S ^ 2)) := by
    intro c
    rw [g, Complex.norm_exp, ← Real.exp_add, Real.exp_le_exp]
    have e : -((w - c) ^ 2) / (2 * (S : ℂ) ^ 2)
        = ((-(1 / (2 * S ^ 2))) : ℝ) * (w - c) ^ 2 := by push_cast; ring
    rw [e, Complex.re_ofReal_mul]
    have hre : ((w - c) ^ 2).re = (w.re - c) ^ 2 - w.im ^ 2 := by simp [sq, Complex.mul_re]
    rw [hre]
    have : (0 : ℝ) < 2 * S ^ 2 := by positivity
    field_simp
    ring_nf
    rfl
  have hGint : Integrable (fun c : ℝ => Real.exp (w.im ^ 2 / (2 * S ^ 2))
      * Real.exp (-((c - w.re) ^ 2) / (2 * S ^ 2))) := by
    have h1 : Integrable (fun c : ℝ => Real.exp (-(1 / (2 * S ^ 2)) * (c - w.re) ^ 2)) :=
      (integrable_exp_neg_mul_sq (b := 1 / (2 * S ^ 2)) (by positivity)).comp_sub_right w.re
    refine (h1.const_mul (Real.exp (w.im ^ 2 / (2 * S ^ 2)))).congr
      (Filter.Eventually.of_forall fun c => ?_)
    show Real.exp _ * Real.exp _ = Real.exp _ * Real.exp _
    congr 2
    ring
  have hFint : Integrable (Function.uncurry F) (volume.prod volume) := by
    have hprod := hGint.mul_prod hhint.norm
    refine hprod.mono' ?_ (Filter.Eventually.of_forall fun p => ?_)
    · refine (Continuous.aestronglyMeasurable ?_)
      simp only [hF, g]
      fun_prop
    · simp only [Function.uncurry, hF, norm_mul]
      rw [show ‖Complex.exp (I * p.1 * p.2)‖ = 1 by
        rw [Complex.norm_exp]; simp]
      rw [mul_one]
      exact mul_le_mul_of_nonneg_right (hgb p.1) (norm_nonneg _)
  -- swap and compute the inner integral
  have hswap := integral_integral_swap hFint
  have hinner : ∀ ξ : ℝ, ∫ c : ℝ, F c ξ = h ξ * (((Real.sqrt (2 * Real.pi) * S : ℝ) : ℂ)
      * Complex.exp (I * w * ξ) * Complex.exp (-(((S ^ 2 * ξ ^ 2 / 2) : ℝ) : ℂ))) := by
    intro ξ
    rw [← gauss_translate_fourier S hS w ξ, ← cint_const_mul]
    congr 1; funext c; simp only [hF]; ring
  have hrhs : ∫ c : ℝ, g S (w - c) * (((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ ξ : ℝ, h ξ
      * Complex.exp (I * c * ξ))
      = ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ c : ℝ, ∫ ξ : ℝ, F c ξ := by
    rw [← cint_const_mul]
    congr 1; funext c
    rw [show (∫ ξ : ℝ, F c ξ) = g S (w - c) * ∫ ξ : ℝ, h ξ * Complex.exp (I * c * ξ) from
      cint_const_mul _ _]
    ring
  rw [hrhs, hswap]
  simp_rw [hinner]
  unfold PW
  rw [← cint_const_mul, ← cint_const_mul]
  congr 1; funext ξ
  simp only [hh]
  have hex : ((Real.exp (S ^ 2 * ξ ^ 2 / 2) : ℝ) : ℂ)
      * Complex.exp (-(((S ^ 2 * ξ ^ 2 / 2) : ℝ) : ℂ)) = 1 := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]; simp
  have hc0 : Real.sqrt (2 * Real.pi) / S * (1 / (2 * Real.pi)) * (Real.sqrt (2 * Real.pi) * S)
      = 1 := by
    have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 * Real.pi by positivity)
    have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
    field_simp
    nlinarith [Real.sqrt_nonneg (2 * Real.pi)]
  have key : ∀ (X A E' : ℂ), ((Real.sqrt (2 * Real.pi) / S : ℝ) : ℂ)
      * (((1 / (2 * Real.pi) : ℝ) : ℂ) * (X * (((Real.sqrt (2 * Real.pi) * S : ℝ) : ℂ) * A * E')))
      = ((Real.sqrt (2 * Real.pi) / S * (1 / (2 * Real.pi)) * (Real.sqrt (2 * Real.pi) * S) : ℝ)
          : ℂ) * (X * E') * A := by
    intro X A E'; push_cast; ring
  rw [key, hc0, Complex.ofReal_one, one_mul, Complex.ofReal_mul, mul_assoc (f ξ : ℂ), hex,
    mul_one]

open MeasureTheory in
open scoped FourierTransform in
/-- Decay of the Fourier transform of a `C⁴` function with compact support:
`(1 + w⁴) |𝓕 ψ (w)| ≤ K`. -/
lemma fourier_decay_C4 (ψ : ℝ → ℂ) (hψ : ContDiff ℝ 4 ψ) (hs : HasCompactSupport ψ) :
    ∃ K, ∀ w : ℝ, (1 + w ^ 4) * ‖𝓕 ψ w‖ ≤ K := by
  have hcs : ∀ n : ℕ, HasCompactSupport (iteratedDeriv n ψ) := by
    intro n
    refine (hs.iteratedFDeriv (𝕜 := ℝ) n).mono' fun v hv => ?_
    apply subset_tsupport
    intro h
    apply hv
    rw [iteratedDeriv_eq_iteratedFDeriv, h]
    rfl
  have hint : ∀ n : ℕ, n ≤ (4 : ℕ∞) → Integrable (iteratedDeriv n ψ) := by
    intro n hn
    exact (hψ.continuous_iteratedDeriv n (by exact_mod_cast hn)).integrable_of_hasCompactSupport
      (hcs n)
  have hF4 := Real.fourier_iteratedDeriv (N := 4) (n := 4) hψ hint le_rfl
  set K₁ := ∫ v, ‖ψ v‖
  set K₄ := ∫ v, ‖iteratedDeriv 4 ψ v‖
  refine ⟨K₁ + K₄ / (16 * Real.pi ^ 4), fun w => ?_⟩
  have h1 := norm_fourier_le_L1 ψ w
  have h2 := norm_fourier_le_L1 (iteratedDeriv 4 ψ) w
  rw [hF4] at h2
  simp only at h2
  rw [norm_smul, norm_pow, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos, mul_one] at h2
  have hpi : 0 < 16 * Real.pi ^ 4 := by positivity
  have e : (2 * Real.pi * |w|) ^ 4 = 16 * Real.pi ^ 4 * w ^ 4 := by
    rw [mul_pow, mul_pow, show |w| ^ 4 = (|w| ^ 2) ^ 2 by ring, sq_abs]; ring
  rw [e] at h2
  have h3 : w ^ 4 * ‖𝓕 ψ w‖ ≤ K₄ / (16 * Real.pi ^ 4) := by
    rw [le_div_iff₀ hpi]; nlinarith
  nlinarith

/-- A polynomial against a Gaussian: `(1 + s)³ e^{−a s²} ≤ 8 (1 + 2/a²)` for `s ≥ 0`. -/
lemma poly_gauss_le (a : ℝ) (ha : 0 < a) (s : ℝ) (hs : 0 ≤ s) :
    (1 + s) ^ 3 * Real.exp (-(a * s ^ 2)) ≤ 8 * (1 + 2 / a ^ 2) := by
  have he := Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ a * s ^ 2)
  have hpos := Real.exp_pos (a * s ^ 2)
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ hpos]
  have h1 : (1 + s) ^ 3 ≤ 4 * (1 + s ^ 3) := by nlinarith [sq_nonneg (s - 1), sq_nonneg s]
  rcases le_or_gt s 1 with hs1 | hs1
  · have : s ^ 3 ≤ 1 := by nlinarith [pow_le_one₀ hs hs1 (n := 3)]
    have hE : 1 ≤ Real.exp (a * s ^ 2) := Real.one_le_exp (by positivity)
    have h8 : (0 : ℝ) ≤ 2 / a ^ 2 := by positivity
    nlinarith
  · -- `s³ ≤ (2/a²) · (a² s⁴/2) ≤ (2/a²) e^{a s²}`
    have h2 : s ^ 3 ≤ s ^ 4 := by nlinarith [pow_pos (by linarith : (0 : ℝ) < s) 3]
    have h3 : a ^ 2 * s ^ 4 / 2 ≤ Real.exp (a * s ^ 2) := by
      nlinarith [sq_nonneg (a * s ^ 2), mul_pos ha ha, sq_nonneg s]
    have h4 : s ^ 4 ≤ 2 / a ^ 2 * Real.exp (a * s ^ 2) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
    have hE : 1 ≤ Real.exp (a * s ^ 2) := Real.one_le_exp (by positivity)
    nlinarith

/-- On the strip, a translate times a cubic weight is bounded:
`(1 + |u|)³ |g_S(u)| ≤ G` for `|Im u| ≤ 1/2`. -/
lemma weighted_g_le (S : ℝ) (hS : 0 < S) :
    ∃ G, 0 ≤ G ∧ ∀ u : ℂ, |u.im| ≤ 1 / 2 → (1 + ‖u‖) ^ 3 * ‖g S u‖ ≤ G := by
  set a := 1 / (2 * S ^ 2) with ha
  have hapos : 0 < a := by positivity
  refine ⟨8 * Real.exp (1 / (8 * S ^ 2)) * 8 * (1 + 2 / a ^ 2), by positivity, fun u hu => ?_⟩
  have hgb : ‖g S u‖ ≤ Real.exp (1 / (8 * S ^ 2)) * Real.exp (-(a * u.re ^ 2)) := by
    rw [g, Complex.norm_exp, ← Real.exp_add, Real.exp_le_exp]
    have e : -(u ^ 2) / (2 * (S : ℂ) ^ 2) = ((-a) : ℝ) * u ^ 2 := by
      rw [ha]; push_cast; ring
    rw [e, Complex.re_ofReal_mul]
    have hre : (u ^ 2).re = u.re ^ 2 - u.im ^ 2 := by simp [sq, Complex.mul_re]
    rw [hre]
    have him : u.im ^ 2 ≤ 1 / 4 := by
      have := abs_le.mp hu; nlinarith
    have : a * u.im ^ 2 ≤ 1 / (8 * S ^ 2) := by
      rw [ha, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg S]
    nlinarith
  have hnorm : ‖u‖ ≤ |u.re| + 1 / 2 := (Complex.norm_le_abs_re_add_abs_im u).trans (by linarith)
  have hw : (1 + ‖u‖) ^ 3 ≤ 8 * (1 + |u.re|) ^ 3 := by
    have h1 : 1 + ‖u‖ ≤ 2 * (1 + |u.re|) := by linarith [abs_nonneg u.re]
    have := pow_le_pow_left₀ (by positivity) h1 3
    nlinarith
  have hp := poly_gauss_le a hapos |u.re| (abs_nonneg _)
  rw [sq_abs] at hp
  calc (1 + ‖u‖) ^ 3 * ‖g S u‖
      ≤ (8 * (1 + |u.re|) ^ 3) * (Real.exp (1 / (8 * S ^ 2)) * Real.exp (-(a * u.re ^ 2))) :=
        mul_le_mul hw hgb (norm_nonneg _) (by positivity)
    _ = 8 * Real.exp (1 / (8 * S ^ 2)) * ((1 + |u.re|) ^ 3 * Real.exp (-(a * u.re ^ 2))) := by
        ring
    _ ≤ 8 * Real.exp (1 / (8 * S ^ 2)) * (8 * (1 + 2 / a ^ 2)) :=
        mul_le_mul_of_nonneg_left hp (by positivity)
    _ = _ := by ring

/-- `h(ξ) = f(ξ) e^{S²ξ²/2}`, the profile of Lemma T.2 seen through the Gaussian. -/
def hT (S : ℝ) (f : ℝ → ℝ) (ξ : ℝ) : ℂ := ((f ξ * Real.exp (S ^ 2 * ξ ^ 2 / 2) : ℝ) : ℂ)

/-- `H(c) = (1/2π) ∫ h(ξ) e^{icξ} dξ`: the density of translates representing `PW f`. -/
def HT (S : ℝ) (f : ℝ → ℝ) (c : ℝ) : ℂ :=
  ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ ξ : ℝ, hT S f ξ * Complex.exp (I * c * ξ)

lemma hT_contDiff (S : ℝ) (f : ℝ → ℝ) (hf : ∀ n : ℕ, ContDiff ℝ n f) (n : ℕ) :
    ContDiff ℝ n (hT S f) := by
  unfold hT
  exact Complex.ofRealCLM.contDiff.comp ((hf n).mul (by fun_prop))

lemma hT_hasCompactSupport (S : ℝ) (f : ℝ → ℝ) (hc : HasCompactSupport f) :
    HasCompactSupport (hT S f) := by
  have h1 : HasCompactSupport (fun ξ => f ξ * Real.exp (S ^ 2 * ξ ^ 2 / 2)) := hc.mul_right
  exact h1.comp_left (g := fun r : ℝ => (r : ℂ)) Complex.ofReal_zero

open scoped FourierTransform in
lemma integral_hT_eq_fourier (S : ℝ) (f : ℝ → ℝ) (c : ℝ) :
    ∫ ξ : ℝ, hT S f ξ * Complex.exp (I * c * ξ) = 𝓕 (hT S f) (-c / (2 * Real.pi)) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  congr 1; funext ξ
  rw [smul_eq_mul, mul_comm]
  congr 2
  push_cast
  field_simp

open MeasureTheory in
/-- `H` is even when `f` is. -/
lemma HT_neg (S : ℝ) (f : ℝ → ℝ) (heven : ∀ ξ, f (-ξ) = f ξ) (c : ℝ) :
    HT S f (-c) = HT S f c := by
  unfold HT
  congr 1
  rw [← integral_neg_eq_self]
  congr 1; funext ξ
  simp only [hT, heven, neg_sq]
  push_cast
  ring_nf

open MeasureTheory in
/-- `H` is real when `f` is real and even. -/
lemma HT_real (S : ℝ) (f : ℝ → ℝ) (heven : ∀ ξ, f (-ξ) = f ξ) (c : ℝ) :
    HT S f c = ((HT S f c).re : ℂ) := by
  have hconj : (starRingEnd ℂ) (HT S f c) = HT S f (-c) := by
    unfold HT
    rw [map_mul, Complex.conj_ofReal]
    congr 1
    refine Eq.trans (integral_conj (μ := volume)
      (f := fun ξ : ℝ => hT S f ξ * Complex.exp (I * c * ξ))).symm ?_
    congr 1; funext ξ
    rw [map_mul, ← Complex.exp_conj]
    simp only [hT, Complex.conj_ofReal, map_mul, Complex.conj_I]
    push_cast
    ring_nf
  rw [HT_neg S f heven] at hconj
  apply Complex.ext
  · simp
  · have := congrArg Complex.im hconj
    simp only [Complex.conj_im] at this
    simp only [Complex.ofReal_im]
    linarith

open MeasureTheory in
open scoped FourierTransform in
/-- Decay of `H`: `(1 + c⁴)|H(c)| ≤ K`. -/
lemma HT_decay (S : ℝ) (f : ℝ → ℝ) (hf : ∀ n : ℕ, ContDiff ℝ n f) (hc : HasCompactSupport f) :
    ∃ K, 0 ≤ K ∧ ∀ c : ℝ, (1 + c ^ 4) * ‖HT S f c‖ ≤ K := by
  obtain ⟨K, hK⟩ := fourier_decay_C4 (hT S f) (hT_contDiff S f hf 4) (hT_hasCompactSupport S f hc)
  have hK0 : 0 ≤ K := le_trans (by positivity) (hK 0)
  refine ⟨(2 * Real.pi) ^ 3 * K, by positivity, fun c => ?_⟩
  have hpi : 0 < 2 * Real.pi := by positivity
  have hpi1 : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  set v := -c / (2 * Real.pi) with hv
  have hcv : c = -(2 * Real.pi) * v := by rw [hv]; field_simp
  have hnorm : ‖HT S f c‖ = (1 / (2 * Real.pi)) * ‖𝓕 (hT S f) v‖ := by
    unfold HT
    rw [integral_hT_eq_fourier, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
  have h1 : 1 + c ^ 4 ≤ (2 * Real.pi) ^ 4 * (1 + v ^ 4) := by
    rw [hcv]
    have : (1 : ℝ) ≤ (2 * Real.pi) ^ 4 := one_le_pow₀ hpi1
    nlinarith [pow_nonneg (sq_nonneg v) 2]
  rw [hnorm]
  calc (1 + c ^ 4) * (1 / (2 * Real.pi) * ‖𝓕 (hT S f) v‖)
      ≤ (2 * Real.pi) ^ 4 * (1 + v ^ 4) * (1 / (2 * Real.pi) * ‖𝓕 (hT S f) v‖) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (2 * Real.pi) ^ 3 * ((1 + v ^ 4) * ‖𝓕 (hT S f) v‖) := by field_simp
    _ ≤ (2 * Real.pi) ^ 3 * K := mul_le_mul_of_nonneg_left (hK v) (by positivity)

lemma abs_sub_le_of_mem_uIcc {a b t : ℝ} (ht : t ∈ Set.uIcc a b) : |t - a| ≤ |b - a| := by
  rcases Set.mem_uIcc.mp ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
  · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith

open MeasureTheory in
open scoped FourierTransform in
/-- Weighted Lipschitz bound for `H`: `(1 + |c₀|)² |H(c) − H(c₀)| ≤ L |c − c₀|` for
`|c − c₀| ≤ 1` (derivative of a Fourier transform, `Real.hasDerivAt_fourier`). -/
lemma HT_lip (S : ℝ) (f : ℝ → ℝ) (hf : ∀ n : ℕ, ContDiff ℝ n f) (hc : HasCompactSupport f) :
    ∃ L, 0 ≤ L ∧ ∀ c c₀ : ℝ, |c - c₀| ≤ 1 →
      (1 + |c₀|) ^ 2 * ‖HT S f c - HT S f c₀‖ ≤ L * |c - c₀| := by
  set h := hT S f with hh
  have hcont : Continuous h := (hT_contDiff S f hf 0).continuous
  have hcs : HasCompactSupport h := hT_hasCompactSupport S f hc
  have hint : Integrable h := hcont.integrable_of_hasCompactSupport hcs
  have hsm : (fun x : ℝ => x • h x) = fun x : ℝ => (x : ℂ) * h x := by
    funext x; rw [Complex.real_smul]
  have hcs' : HasCompactSupport (fun x : ℝ => (x : ℂ) * h x) :=
    hcs.mono fun x hx => by
      simp only [Function.mem_support] at hx ⊢
      intro h0; exact hx (by rw [h0, mul_zero])
  have hint' : Integrable (fun x : ℝ => x • h x) := by
    rw [hsm]
    exact (Complex.continuous_ofReal.mul hcont).integrable_of_hasCompactSupport hcs'
  obtain ⟨xh, hxh⟩ : ∃ xh : ℝ → ℂ, xh = fun x : ℝ => (-2 * Real.pi * I * x) * h x := ⟨_, rfl⟩
  have hxc : ContDiff ℝ 2 xh := by
    rw [hxh]
    exact (contDiff_const.mul Complex.ofRealCLM.contDiff).mul (hT_contDiff S f hf 2)
  have hxs : HasCompactSupport xh := by
    rw [hxh]
    exact hcs.mono fun x hx => by
      simp only [Function.mem_support] at hx ⊢
      intro h0; exact hx (by rw [h0, mul_zero])
  obtain ⟨K₂, hK₂⟩ := fourier_decay_C2 xh hxc hxs
  have hK0 : 0 ≤ K₂ := le_trans (by positivity) (hK₂ 0)
  have hpi : 0 < 2 * Real.pi := by positivity
  -- the derivative of `H`
  have hform : ∀ c, HT S f c = ((1 / (2 * Real.pi) : ℝ) : ℂ) * 𝓕 h (-c / (2 * Real.pi)) :=
    fun c => by unfold HT; rw [integral_hT_eq_fourier]
  have hder : ∀ t : ℝ, HasDerivAt (HT S f) (((1 / (2 * Real.pi) : ℝ) : ℂ)
      * (((-1 / (2 * Real.pi) : ℝ) : ℂ) * 𝓕 xh (-t / (2 * Real.pi)))) t := by
    intro t
    have ha : HasDerivAt (fun c : ℝ => -c / (2 * Real.pi)) (-1 / (2 * Real.pi)) t :=
      (hasDerivAt_id t).neg.div_const _
    have hF := (Real.hasDerivAt_fourier hint hint' (-t / (2 * Real.pi))).scomp t ha
    have hxh' : (fun x : ℝ => (-2 * Real.pi * I * x) • h x) = xh := by rw [hxh]; rfl
    rw [hxh'] at hF
    have := hF.const_mul (((1 / (2 * Real.pi) : ℝ) : ℂ))
    refine (this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun c => ?_)).congr_deriv ?_
    · rw [hform]; rfl
    · congr 1
  have hbound : ∀ c₀ t : ℝ, |t - c₀| ≤ 1 →
      (1 + |c₀|) ^ 2 * ‖((1 / (2 * Real.pi) : ℝ) : ℂ)
        * (((-1 / (2 * Real.pi) : ℝ) : ℂ) * 𝓕 xh (-t / (2 * Real.pi)))‖ ≤ 8 * K₂ := by
    intro c₀ t ht
    set v := -t / (2 * Real.pi) with hv
    have htv : t = -(2 * Real.pi) * v := by rw [hv]; field_simp
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * Real.pi)),
      show |(-1 / (2 * Real.pi))| = 1 / (2 * Real.pi) by
        rw [abs_div, abs_neg, abs_one, abs_of_pos hpi]]
    have h1 : (1 + |c₀|) ^ 2 ≤ 8 * (1 + t ^ 2) := by
      have : |c₀| ≤ |t| + 1 := by
        have h3 := abs_sub_abs_le_abs_sub c₀ t
        have h4 : |c₀ - t| ≤ 1 := by rw [abs_sub_comm]; exact ht
        linarith
      have h5 : (1 + |c₀|) ^ 2 ≤ (2 + |t|) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      nlinarith [sq_nonneg (|t| - 2), sq_abs t]
    have h2 : 1 + t ^ 2 ≤ (2 * Real.pi) ^ 2 * (1 + v ^ 2) := by
      rw [htv]
      have : (1 : ℝ) ≤ (2 * Real.pi) ^ 2 := one_le_pow₀ (by linarith [Real.pi_gt_three])
      nlinarith [sq_nonneg v]
    have hk := hK₂ v
    calc (1 + |c₀|) ^ 2 * (1 / (2 * Real.pi) * (1 / (2 * Real.pi) * ‖𝓕 xh v‖))
        ≤ 8 * ((2 * Real.pi) ^ 2 * (1 + v ^ 2)) * (1 / (2 * Real.pi) * (1 / (2 * Real.pi)
            * ‖𝓕 xh v‖)) :=
          mul_le_mul_of_nonneg_right (h1.trans (by linarith)) (by positivity)
      _ = 8 * ((1 + v ^ 2) * ‖𝓕 xh v‖) := by field_simp
      _ ≤ 8 * K₂ := by linarith
  refine ⟨8 * K₂, by positivity, fun c c₀ hcc => ?_⟩
  have hpos : 0 < (1 + |c₀|) ^ 2 := by positivity
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := HT S f) (s := Set.uIcc c₀ c) (C := 8 * K₂ / (1 + |c₀|) ^ 2)
    (fun t _ => (hder t).hasDerivWithinAt)
    (fun t ht => by
      rw [le_div_iff₀ hpos, mul_comm]
      exact hbound c₀ t ((abs_sub_le_of_mem_uIcc ht).trans hcc))
    (convex_uIcc c₀ c) Set.left_mem_uIcc Set.right_mem_uIcc
  rw [Real.norm_eq_abs] at hmv
  calc (1 + |c₀|) ^ 2 * ‖HT S f c - HT S f c₀‖
      ≤ (1 + |c₀|) ^ 2 * (8 * K₂ / (1 + |c₀|) ^ 2 * |c - c₀|) :=
        mul_le_mul_of_nonneg_left hmv hpos.le
    _ = 8 * K₂ * |c - c₀| := by field_simp

/-- The derivative of a translate along the real line:
`d/dt g_S(w − t) = g_S(w − t) (w − t)/S²`. -/
lemma hasDerivAt_g_sub (S : ℝ) (hS : S ≠ 0) (w : ℂ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => g S (w - t)) (g S (w - t) * ((w - t) / (S : ℂ) ^ 2)) t := by
  have hS' : (S : ℂ) ≠ 0 := by exact_mod_cast hS
  have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
  have h2 := ((((h1.const_sub w).pow 2).neg).div_const (2 * (S : ℂ) ^ 2)).cexp
  unfold g
  convert h2 using 1
  simp only [Pi.neg_apply, Pi.pow_apply]
  field_simp
  ring

lemma weight_split (w : ℂ) (t : ℝ) : 1 + ‖w‖ ≤ (1 + ‖w - t‖) * (1 + |t|) := by
  have h1 : ‖w‖ ≤ ‖w - t‖ + |t| := by
    have := norm_add_le (w - t) (t : ℂ)
    rw [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs] at this
    exact this
  nlinarith [norm_nonneg (w - t), abs_nonneg t, mul_nonneg (norm_nonneg (w - t)) (abs_nonneg t)]

lemma one_add_sq_le (c t : ℝ) (h : |t - c| ≤ 1) : (1 + |t|) ^ 2 ≤ 8 * (1 + c ^ 2) := by
  have : |t| ≤ |c| + 1 := by
    have h3 := abs_sub_abs_le_abs_sub t c
    linarith
  have h5 : (1 + |t|) ^ 2 ≤ (2 + |c|) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  nlinarith [sq_nonneg (|c| - 2), sq_abs c]

/-- **Cell estimate.** With the weight `(1 + |w|)²` and on the strip, `φ_w(c) = g_S(w − c) H(c)`
is Lipschitz in `c`, uniformly in `w`. -/
lemma phi_lip (S : ℝ) (hS : 0 < S) (f : ℝ → ℝ) (hf : ∀ n : ℕ, ContDiff ℝ n f)
    (hc : HasCompactSupport f) :
    ∃ C, 0 ≤ C ∧ ∀ w : ℂ, |w.im| ≤ 1 / 2 → ∀ c c₀ : ℝ, |c - c₀| ≤ 1 →
      (1 + ‖w‖) ^ 2 * ‖g S (w - c) * HT S f c - g S (w - c₀) * HT S f c₀‖ ≤ C * |c - c₀| := by
  obtain ⟨G, hG0, hG⟩ := weighted_g_le S hS
  obtain ⟨K, hK0, hK⟩ := HT_decay S f hf hc
  obtain ⟨L, hL0, hL⟩ := HT_lip S f hf hc
  have hS2 : 0 < S ^ 2 := by positivity
  refine ⟨16 * G * K / S ^ 2 + G * L, by positivity, fun w hw c c₀ hcc => ?_⟩
  set W := (1 + ‖w‖) ^ 2 with hW
  have hWpos : 0 ≤ W := by positivity
  have hgim : ∀ t : ℝ, |(w - t).im| ≤ 1 / 2 := fun t => by simpa using hw
  have hG2 : ∀ t : ℝ, (1 + ‖w - t‖) ^ 2 * ‖g S (w - t)‖ ≤ G := fun t => by
    have := hG (w - t) (hgim t)
    have h1 : (1 + ‖w - t‖) ^ 2 ≤ (1 + ‖w - t‖) ^ 3 :=
      pow_le_pow_right₀ (by linarith [norm_nonneg (w - t)]) (by norm_num)
    nlinarith [norm_nonneg (g S (w - t))]
  have hWt : ∀ t : ℝ, W ≤ (1 + ‖w - t‖) ^ 2 * (1 + |t|) ^ 2 := fun t => by
    rw [hW, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (weight_split w t) 2
  -- the decay of `H` at `c`, with a quadratic weight
  have hHc : ∀ t : ℝ, |t - c| ≤ 1 → (1 + |t|) ^ 2 * ‖HT S f c‖ ≤ 16 * K := fun t ht => by
    have h1 := one_add_sq_le c t ht
    have h2 : (1 + c ^ 2) * ‖HT S f c‖ ≤ 2 * K := by
      have := hK c
      have h3 : 1 + c ^ 2 ≤ 2 * (1 + c ^ 4) := by nlinarith [sq_nonneg (c ^ 2 - 1)]
      nlinarith [norm_nonneg (HT S f c)]
    nlinarith [norm_nonneg (HT S f c)]
  -- term A: the translate moves, mean value theorem
  have hA : W * ‖(g S (w - c) - g S (w - c₀)) * HT S f c‖ ≤ 16 * G * K / S ^ 2 * |c - c₀| := by
    have hder : ∀ t : ℝ, HasDerivAt (fun t : ℝ => ((W : ℝ) : ℂ) * (g S (w - t) * HT S f c))
        (((W : ℝ) : ℂ) * (g S (w - t) * ((w - t) / (S : ℂ) ^ 2) * HT S f c)) t :=
      fun t => ((hasDerivAt_g_sub S hS.ne' w t).mul_const (HT S f c)).const_mul _
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t : ℝ => ((W : ℝ) : ℂ) * (g S (w - t) * HT S f c)) (s := Set.uIcc c₀ c)
      (C := 16 * G * K / S ^ 2) (fun t _ => (hder t).hasDerivWithinAt)
      (fun t ht => by
        have htc : |t - c| ≤ 1 := by
          have h2 : |t - c| ≤ |c - c₀| := by
            rcases Set.mem_uIcc.mp ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]; linarith
            · rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]; linarith
          linarith
        rw [norm_mul, norm_mul, norm_mul, norm_div, norm_pow, Complex.norm_real,
          Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hWpos,
          abs_of_pos hS]
        have h1 := hWt t
        have h2 := hG2 t
        have h3 := hHc t htc
        have h4 : ‖w - t‖ ≤ 1 + ‖w - t‖ := by linarith
        rw [le_div_iff₀ hS2]
        have e : W * (‖g S (w - t)‖ * (‖w - t‖ / S ^ 2) * ‖HT S f c‖) * S ^ 2
            = W * ‖g S (w - t)‖ * ‖w - t‖ * ‖HT S f c‖ := by field_simp
        rw [e]
        have h5 : W * ‖g S (w - t)‖ * ‖w - t‖
            ≤ (1 + ‖w - t‖) ^ 2 * ‖g S (w - t)‖ * (1 + ‖w - t‖) * (1 + |t|) ^ 2 := by
          have := mul_le_mul_of_nonneg_right h1 (norm_nonneg (g S (w - t)))
          have := mul_le_mul this h4 (norm_nonneg _) (by positivity)
          nlinarith [norm_nonneg (g S (w - t)), norm_nonneg (w - t)]
        have h6 : (1 + ‖w - t‖) ^ 2 * ‖g S (w - t)‖ * (1 + ‖w - t‖) ≤ G := by
          have := hG (w - t) (hgim t); nlinarith [norm_nonneg (g S (w - t))]
        have h7 : W * ‖g S (w - t)‖ * ‖w - t‖ ≤ G * (1 + |t|) ^ 2 := by
          nlinarith [sq_nonneg (1 + |t|)]
        nlinarith [norm_nonneg (HT S f c), sq_nonneg (1 + |t|)])
      (convex_uIcc c₀ c) Set.left_mem_uIcc Set.right_mem_uIcc
    simp only at hmv
    rw [← mul_sub, ← sub_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hWpos, Real.norm_eq_abs] at hmv
    exact hmv
  -- term B: `H` moves
  have hB : W * ‖g S (w - c₀) * (HT S f c - HT S f c₀)‖ ≤ G * L * |c - c₀| := by
    rw [norm_mul]
    have h1 := hWt c₀
    have h2 := hG2 c₀
    have h3 := hL c c₀ hcc
    calc W * (‖g S (w - c₀)‖ * ‖HT S f c - HT S f c₀‖)
        ≤ (1 + ‖w - c₀‖) ^ 2 * (1 + |c₀|) ^ 2 * (‖g S (w - c₀)‖ * ‖HT S f c - HT S f c₀‖) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = ((1 + ‖w - c₀‖) ^ 2 * ‖g S (w - c₀)‖) * ((1 + |c₀|) ^ 2 * ‖HT S f c - HT S f c₀‖) := by
          ring
      _ ≤ G * (L * |c - c₀|) := mul_le_mul h2 h3 (by positivity) hG0
      _ = G * L * |c - c₀| := by ring
  have hsplit : g S (w - c) * HT S f c - g S (w - c₀) * HT S f c₀
      = (g S (w - c) - g S (w - c₀)) * HT S f c + g S (w - c₀) * (HT S f c - HT S f c₀) := by
    ring
  rw [hsplit]
  calc W * ‖(g S (w - c) - g S (w - c₀)) * HT S f c + g S (w - c₀) * (HT S f c - HT S f c₀)‖
      ≤ W * (‖(g S (w - c) - g S (w - c₀)) * HT S f c‖
          + ‖g S (w - c₀) * (HT S f c - HT S f c₀)‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) hWpos
    _ ≤ 16 * G * K / S ^ 2 * |c - c₀| + G * L * |c - c₀| := by rw [mul_add]; linarith
    _ = (16 * G * K / S ^ 2 + G * L) * |c - c₀| := by ring

open MeasureTheory in
open scoped FourierTransform in
lemma HT_continuous (S : ℝ) (f : ℝ → ℝ) (hf : ∀ n : ℕ, ContDiff ℝ n f) (hc : HasCompactSupport f) :
    Continuous (HT S f) := by
  have hint : Integrable (hT S f) :=
    (hT_contDiff S f hf 0).continuous.integrable_of_hasCompactSupport (hT_hasCompactSupport S f hc)
  have hF : Continuous (𝓕 (hT S f)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hint
  have : HT S f = fun c => ((1 / (2 * Real.pi) : ℝ) : ℂ) * 𝓕 (hT S f) (-c / (2 * Real.pi)) := by
    funext c; unfold HT; rw [integral_hT_eq_fourier]
  rw [this]
  exact continuous_const.mul (hF.comp (by fun_prop))

/-- Tail bound: `(1 + |w|)² |g_S(w − c) H(c)| ≤ 4 G K/(1 + c²)` on the strip. -/
lemma phi_tail (S : ℝ) (f : ℝ → ℝ) (G K : ℝ) (hG0 : 0 ≤ G)
    (hG : ∀ u : ℂ, |u.im| ≤ 1 / 2 → (1 + ‖u‖) ^ 3 * ‖g S u‖ ≤ G)
    (hK : ∀ c : ℝ, (1 + c ^ 4) * ‖HT S f c‖ ≤ K) (w : ℂ) (hw : |w.im| ≤ 1 / 2) (c : ℝ) :
    (1 + ‖w‖) ^ 2 * ‖g S (w - c) * HT S f c‖ ≤ 4 * G * K * (1 + c ^ 2)⁻¹ := by
  have h1 : (1 + ‖w‖) ^ 2 ≤ (1 + ‖w - c‖) ^ 2 * (1 + |c|) ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (weight_split w c) 2
  have h2 : (1 + ‖w - c‖) ^ 2 * ‖g S (w - c)‖ ≤ G := by
    have := hG (w - c) (by simpa using hw)
    have h3 : (1 + ‖w - c‖) ^ 2 ≤ (1 + ‖w - c‖) ^ 3 :=
      pow_le_pow_right₀ (by linarith [norm_nonneg (w - c)]) (by norm_num)
    nlinarith [norm_nonneg (g S (w - c))]
  have hc2 : 0 < 1 + c ^ 2 := by positivity
  have h4 : (1 + |c|) ^ 2 * ‖HT S f c‖ ≤ 4 * K * (1 + c ^ 2)⁻¹ := by
    have h5 : (1 + |c|) ^ 2 ≤ 2 * (1 + c ^ 2) := by nlinarith [sq_abs c, sq_nonneg (|c| - 1)]
    have h6 : (1 + c ^ 2) ^ 2 ≤ 2 * (1 + c ^ 4) := by nlinarith [sq_nonneg (c ^ 2 - 1)]
    have h7 := hK c
    rw [← div_eq_mul_inv, le_div_iff₀ hc2]
    nlinarith [norm_nonneg (HT S f c), mul_le_mul_of_nonneg_right h5 (norm_nonneg (HT S f c))]
  rw [norm_mul]
  calc (1 + ‖w‖) ^ 2 * (‖g S (w - c)‖ * ‖HT S f c‖)
      ≤ (1 + ‖w - c‖) ^ 2 * (1 + |c|) ^ 2 * (‖g S (w - c)‖ * ‖HT S f c‖) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = ((1 + ‖w - c‖) ^ 2 * ‖g S (w - c)‖) * ((1 + |c|) ^ 2 * ‖HT S f c‖) := by ring
    _ ≤ G * (4 * K * (1 + c ^ 2)⁻¹) := mul_le_mul h2 h4 (by positivity) hG0
    _ = 4 * G * K * (1 + c ^ 2)⁻¹ := by ring

open MeasureTheory Filter in
/-- **Lemma T.2 (approximation by even wheels).** At a fixed width `S`, every even, real,
smooth, compactly supported `f` has its transform approximated by combinations of wheels,
uniformly on the strip `|Im z| ≤ 1/2` with the weight `(1 + ‖z‖)²`. Proof (Riemann sums,
not the Fourier series of the paper): `PW f = (√(2π)/S) ∫ g_S(· − c) H(c) dc`
(`PW_eq_translates`), and the integral is replaced by a symmetric Riemann sum, which is a
combination of even wheels since `H` is real and even; the weighted error is controlled by the
cell estimate `phi_lip` and the tail bound `phi_tail`. -/
theorem approximation (S : ℝ) (hS : 0 < S) (f : ℝ → ℝ) (hf : ∀ n : ℕ, ContDiff ℝ n f)
    (hc : HasCompactSupport f) (heven : ∀ ξ, f (-ξ) = f ξ) (ε : ℝ) (hε : 0 < ε) :
    ∃ cs : Finset ℝ, ∃ a : ℝ → ℝ, ∀ z : ℂ, |z.im| ≤ 1 / 2 →
      (1 + ‖z‖) ^ 2 * ‖comb S cs a z - PW (fun ξ => (f ξ : ℂ)) z‖ ≤ ε := by
  classical
  obtain ⟨C, hC0, hC⟩ := phi_lip S hS f hf hc
  obtain ⟨G, hG0, hG⟩ := weighted_g_le S hS
  obtain ⟨K, hK0, hK⟩ := HT_decay S f hf hc
  set K₀ := Real.sqrt (2 * Real.pi) / S with hK₀def
  have hK₀ : 0 < K₀ := by positivity
  set B : ℝ → ℝ := fun c => (1 + c ^ 2)⁻¹ with hBdef
  have hBint : Integrable B := integrable_inv_one_add_sq
  have hB0 : ∀ c, 0 ≤ B c := fun c => by simp only [hBdef]; positivity
  -- choice of `M` (tail)
  set T := 4 * G * K * K₀ with hT
  have htend : Tendsto (fun M : ℝ => T * ((∫ c, B c) - ∫ c in -M..M, B c)) atTop (nhds 0) := by
    have h1 := intervalIntegral_tendsto_integral hBint tendsto_neg_atTop_atBot tendsto_id
    have h2 := (h1.const_sub (∫ c, B c)).const_mul T
    simpa using h2
  obtain ⟨M, hMev, hM1⟩ := ((htend.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 2))).and
    (eventually_ge_atTop 1)).exists
  have hM0 : 0 < M := by linarith
  -- choice of `N` (cells)
  set N : ℕ := ⌈max M (2 * K₀ * C * M ^ 2 / ε)⌉₊ + 1 with hNdef
  have hN1 : (1 : ℝ) ≤ N := by simp only [hNdef]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌈max M (2 * K₀ * C * M ^ 2 / ε)⌉₊]
  have hNM : M ≤ N := by
    simp only [hNdef]; push_cast
    linarith [le_max_left M (2 * K₀ * C * M ^ 2 / ε), Nat.le_ceil (max M (2 * K₀ * C * M ^ 2 / ε))]
  have hNC : 2 * K₀ * C * M ^ 2 / ε ≤ N := by
    simp only [hNdef]; push_cast
    linarith [le_max_right M (2 * K₀ * C * M ^ 2 / ε),
      Nat.le_ceil (max M (2 * K₀ * C * M ^ 2 / ε))]
  have hNh : (0 : ℝ) < N + 1 / 2 := by linarith
  set δ := M / (N + 1 / 2) with hδ
  have hδ0 : 0 < δ := div_pos hM0 hNh
  have hδ1 : δ ≤ 1 := by rw [hδ, div_le_one hNh]; linarith
  have hMδ : M = (N + 1 / 2) * δ := by rw [hδ]; field_simp
  set x : ℕ → ℝ := fun k => ((k : ℝ) - N) * δ with hx
  set A : ℕ → ℝ := fun k => -M + k * δ with hA
  have hAx : ∀ k, x k = A k + δ / 2 := fun k => by simp only [hx, hA]; rw [hMδ]; ring
  have hxinj : Function.Injective x := fun k l h => by
    simp only [hx] at h
    have := mul_right_cancel₀ hδ0.ne' h
    exact_mod_cast (by linarith : (k : ℝ) = l)
  refine ⟨(Finset.range (2 * N + 1)).image x, fun c => K₀ * δ * (HT S f c).re / 2,
    fun z hz => ?_⟩
  set W := (1 + ‖z‖) ^ 2 with hW
  have hWpos : 0 < W := by positivity
  set φ : ℝ → ℂ := fun c => g S (z - c) * HT S f c with hφ
  have hφcont : Continuous φ := by
    have : Continuous fun c : ℝ => g S (z - c) := by unfold g; fun_prop
    exact this.mul (HT_continuous S f hf hc)
  have hφb : ∀ c, ‖φ c‖ ≤ 4 * G * K / W * B c := fun c => by
    have := phi_tail S f G K hG0 hG hK z hz c
    rw [div_mul_eq_mul_div, le_div_iff₀ hWpos, mul_comm]
    exact this
  have hφint : Integrable φ :=
    (hBint.const_mul (4 * G * K / W)).mono' hφcont.aestronglyMeasurable
      (Eventually.of_forall hφb)
  -- the transform as an integral of translates
  have hPW : PW (fun ξ => (f ξ : ℂ)) z = (K₀ : ℂ) * ∫ c, φ c := by
    rw [PW_eq_translates S hS f (hf 0).continuous hc z]
    rfl
  -- the combination as a Riemann sum
  have hcomb : comb S ((Finset.range (2 * N + 1)).image x) (fun c => K₀ * δ * (HT S f c).re / 2) z
      = (K₀ : ℂ) * ∑ k ∈ Finset.range (2 * N + 1), (δ : ℂ) * φ (x k) := by
    unfold comb
    rw [Finset.sum_image (fun k _ l _ h => hxinj h)]
    have hrefl : ∀ k ∈ Finset.range (2 * N + 1), x (2 * N + 1 - 1 - k) = -x k := by
      intro k hk
      rw [Finset.mem_range] at hk
      simp only [hx]
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    have h2 : ∑ k ∈ Finset.range (2 * N + 1),
        ((K₀ * δ * (HT S f (x k)).re / 2 : ℝ) : ℂ) * g S (z + x k)
        = ∑ k ∈ Finset.range (2 * N + 1),
          ((K₀ * δ * (HT S f (x k)).re / 2 : ℝ) : ℂ) * g S (z - x k) := by
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [hrefl k hk, HT_neg S f heven]
      push_cast; ring_nf
    simp only [F, mul_add, Finset.sum_add_distrib]
    have e1 : ∀ k, g S (z + ((x k : ℝ) : ℂ)) = g S (z + x k) := fun k => rfl
    rw [show (∑ k ∈ Finset.range (2 * N + 1), ((K₀ * δ * (HT S f (x k)).re / 2 : ℝ) : ℂ)
        * g S (z + ↑(x k))) = _ from h2, ← two_mul, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hφ]
    obtain ⟨r, hr⟩ : ∃ r : ℝ, HT S f (x k) = r := ⟨_, HT_real S f heven (x k)⟩
    rw [hr, Complex.ofReal_re]
    push_cast
    ring
  -- decomposition of the error
  have hA0 : A 0 = -M := by simp [hA]
  have hAN : A (2 * N + 1) = M := by simp only [hA]; push_cast; rw [hMδ]; ring
  have hsumint : ∑ k ∈ Finset.range (2 * N + 1), ∫ c in A k..A (k + 1), φ c
      = ∫ c in -M..M, φ c := by
    rw [intervalIntegral.sum_integral_adjacent_intervals
      (fun k _ => hφcont.intervalIntegrable _ _), hA0, hAN]
  have hcell : ∀ k, W * ‖(∫ c in A k..A (k + 1), φ c) - (δ : ℂ) * φ (x k)‖ ≤ C * δ ^ 2 / 2 := by
    intro k
    have hlen : A (k + 1) - A k = δ := by simp only [hA]; push_cast; ring
    have hle : A k ≤ A (k + 1) := by linarith
    have e : (∫ c in A k..A (k + 1), φ c) - (δ : ℂ) * φ (x k)
        = ∫ c in A k..A (k + 1), (φ c - φ (x k)) := by
      rw [intervalIntegral.integral_sub (hφcont.intervalIntegrable _ _) intervalIntegrable_const,
        intervalIntegral.integral_const, hlen]
      congr 1
    rw [e]
    have hb : ∀ c ∈ Set.uIoc (A k) (A (k + 1)), ‖φ c - φ (x k)‖ ≤ C * (δ / 2) / W := by
      intro c hc'
      rw [Set.uIoc_of_le hle] at hc'
      obtain ⟨h1, h2⟩ := hc'
      have hcx : |c - x k| ≤ δ / 2 := by
        rw [hAx, abs_le]; constructor <;> linarith
      have := hC z hz c (x k) (hcx.trans (by linarith))
      rw [le_div_iff₀ hWpos, mul_comm]
      exact this.trans (mul_le_mul_of_nonneg_left hcx hC0)
    have := intervalIntegral.norm_integral_le_of_norm_le_const hb
    rw [hlen, abs_of_pos hδ0] at this
    calc W * ‖∫ c in A k..A (k + 1), (φ c - φ (x k))‖
        ≤ W * (C * (δ / 2) / W * δ) := mul_le_mul_of_nonneg_left this hWpos.le
      _ = C * δ ^ 2 / 2 := by field_simp
  have htail : W * ‖(∫ c, φ c) - ∫ c in -M..M, φ c‖ ≤ 4 * G * K * ((∫ c, B c) - ∫ c in -M..M, B c) := by
    have hle : -M ≤ M := by linarith
    have hs : MeasurableSet (Set.Ioc (-M) M) := measurableSet_Ioc
    rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
      ← integral_add_compl hs hφint, ← integral_add_compl hs hBint, add_sub_cancel_left,
      add_sub_cancel_left]
    have h1 : ‖∫ c in (Set.Ioc (-M) M)ᶜ, φ c‖ ≤ ∫ c in (Set.Ioc (-M) M)ᶜ, 4 * G * K / W * B c :=
      (norm_integral_le_integral_norm _).trans
        (setIntegral_mono_on hφint.norm.integrableOn
          (hBint.const_mul _).integrableOn hs.compl fun c _ => hφb c)
    rw [integral_const_mul] at h1
    calc W * ‖∫ c in (Set.Ioc (-M) M)ᶜ, φ c‖
        ≤ W * (4 * G * K / W * ∫ c in (Set.Ioc (-M) M)ᶜ, B c) :=
          mul_le_mul_of_nonneg_left h1 hWpos.le
      _ = 4 * G * K * ∫ c in (Set.Ioc (-M) M)ᶜ, B c := by field_simp
  -- assemble
  rw [hcomb, hPW, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hK₀]
  have hsplit : ∑ k ∈ Finset.range (2 * N + 1), (δ : ℂ) * φ (x k) - ∫ c, φ c
      = -((∫ c, φ c) - ∫ c in -M..M, φ c)
        - ∑ k ∈ Finset.range (2 * N + 1), ((∫ c in A k..A (k + 1), φ c) - (δ : ℂ) * φ (x k)) := by
    rw [Finset.sum_sub_distrib, hsumint]; ring
  rw [hsplit]
  have hsum : W * ‖∑ k ∈ Finset.range (2 * N + 1), ((∫ c in A k..A (k + 1), φ c)
      - (δ : ℂ) * φ (x k))‖ ≤ (2 * N + 1) * (C * δ ^ 2 / 2) := by
    calc W * ‖∑ k ∈ Finset.range (2 * N + 1), ((∫ c in A k..A (k + 1), φ c) - (δ : ℂ) * φ (x k))‖
        ≤ W * ∑ k ∈ Finset.range (2 * N + 1),
            ‖(∫ c in A k..A (k + 1), φ c) - (δ : ℂ) * φ (x k)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) hWpos.le
      _ = ∑ k ∈ Finset.range (2 * N + 1),
            W * ‖(∫ c in A k..A (k + 1), φ c) - (δ : ℂ) * φ (x k)‖ := Finset.mul_sum _ _ _
      _ ≤ ∑ k ∈ Finset.range (2 * N + 1), C * δ ^ 2 / 2 := Finset.sum_le_sum fun k _ => hcell k
      _ = (2 * N + 1) * (C * δ ^ 2 / 2) := by simp
  have hcellsmall : K₀ * ((2 * N + 1) * (C * δ ^ 2 / 2)) ≤ ε / 2 := by
    have e : K₀ * ((2 * N + 1) * (C * δ ^ 2 / 2)) = K₀ * C * M ^ 2 / (N + 1 / 2) := by
      rw [hMδ]; field_simp
    rw [e, div_le_iff₀ hNh]
    have := hNC
    rw [div_le_iff₀ hε] at this
    nlinarith
  have hnorm := norm_sub_le (-((∫ c, φ c) - ∫ c in -M..M, φ c))
    (∑ k ∈ Finset.range (2 * N + 1), ((∫ c in A k..A (k + 1), φ c) - (δ : ℂ) * φ (x k)))
  rw [norm_neg] at hnorm
  have hT' : K₀ * (4 * G * K * ((∫ c, B c) - ∫ c in -M..M, B c)) < ε / 2 := by
    have := hMev; simp only [hT] at this; linarith
  calc W * (K₀ * ‖-((∫ c, φ c) - ∫ c in -M..M, φ c) - ∑ k ∈ Finset.range (2 * N + 1),
        ((∫ c in A k..A (k + 1), φ c) - (δ : ℂ) * φ (x k))‖)
      ≤ K₀ * (W * ‖(∫ c, φ c) - ∫ c in -M..M, φ c‖ + W * ‖∑ k ∈ Finset.range (2 * N + 1),
        ((∫ c in A k..A (k + 1), φ c) - (δ : ℂ) * φ (x k))‖) := by
        rw [← mul_add, ← mul_assoc, mul_comm W K₀, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnorm hWpos.le) hK₀.le
    _ ≤ K₀ * (4 * G * K * ((∫ c, B c) - ∫ c in -M..M, B c) + (2 * N + 1) * (C * δ ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_left (add_le_add htail hsum) hK₀.le
    _ ≤ ε := by rw [mul_add]; linarith

/-- **The Emergence Conjecture** (positivity of the Weil form on Gaussian translates), at one
width `S`. Open statement; equivalent to RH. -/
def EmergenceConjecture (γ : ι → ℂ) (S : ℝ) : Prop :=
  ∀ (cs : Finset ℝ) (a : ℝ → ℝ), 0 ≤ Q γ (transl S cs a)

/-! ## Density at one width (Theorem 4.2.b): positivity at one width implies RH

The core of Theorem 4.2.b, without Weil's criterion: a zero off the line gives, at every width
`S`, a combination of translates of `g_S` with a negative smoothed density. Route: an even wheel at some
width `s` has a negative smoothed density (`exists_wheel_neg`); its spectral density, truncated smoothly,
is approximated at the width `S` by Lemma T.2 (`approximation`); the smoothed density moves little. The
only input on the zeros beyond `Spectrum` is the counting bound used in step (a) of the paper,
`Σ_ρ m_ρ (1 + |γ_ρ|²)^{−2} < ∞`, named `ZeroCount` and proved below (`zeroCount`, by Jensen's
formula). -/

/-- **Counting of the zeros** (`Σ_ρ m_ρ (1 + |γ_ρ|²)^{−2} < ∞`), proved below as
`zeroCount`. The index set counts multiplicities. -/
def ZeroCount (Z : Spectrum ι) : Prop := Summable (fun i => ((1 + ‖Z.γ i‖ ^ 2) ^ 2)⁻¹)

/-! ### Step (a): the count of zeros, proved

`ξ(s) = s(s − 1)Λ(s)` is entire, `ξ(2) ≠ 0`, and `log ‖ξ‖ ≤ 3(R + 3)²` on `|s − 2| = R`
(growth of `Λ₀` from its Mellin representation and the theta bounds). Jensen's formula
(`MeromorphicOn.circleAverage_log_norm`) gives `N(R) = O(R²)` zeros, with multiplicity, in
`|s − 2| ≤ R`; the orders of `ξ` and `ζ` agree in the strip, and `Z.mult` turns them into
indices. Summing over unit shells gives `ZeroCount`. -/

/-- `u^a e^{−πu} ≤ e^{a²} e^{−2u}` for `u ≥ 1`, (from `log u ≤ 2√u`). -/
lemma rpow_mul_exp_le {u a : ℝ} (hu : 1 ≤ u) :
    u ^ a * Real.exp (-Real.pi * u) ≤ Real.exp (a ^ 2) * Real.exp (-(2 * u)) := by
  have hu0 : 0 < u := by linarith
  rw [Real.rpow_def_of_pos hu0, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hL : 0 ≤ Real.log u := Real.log_nonneg hu
  have hL2 : Real.log u ≤ 2 * Real.sqrt u := by
    have := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hu0)
    rw [Real.log_sqrt hu0.le] at this
    linarith
  have hsq : Real.log u ^ 2 ≤ 4 * u := by
    have := mul_le_mul hL2 hL2 hL (by positivity)
    nlinarith [Real.sq_sqrt hu0.le]
  nlinarith [sq_nonneg (a - Real.log u / 2), Real.pi_gt_three]

open HurwitzZeta MeasureTheory in
/-- **Growth of `Λ₀`.** `‖Λ₀(s)‖ ≤ 3e^{a²}`, `a = |Re s|/2 + 3/2`: its Mellin integrand is at
most `3e^{a²}e^{−t}` (theta bounds and the functional equation of the kernel). -/
lemma norm_completedRiemannZeta₀_le (s : ℂ) :
    ‖completedRiemannZeta₀ s‖ ≤ 3 * Real.exp ((|s.re| / 2 + 3 / 2) ^ 2) := by
  set P := hurwitzEvenFEPair 0 with hP
  set a := |s.re| / 2 + 3 / 2 with ha
  have hdef : completedRiemannZeta₀ s = P.Λ₀ (s / 2) / 2 := rfl
  have hM : HasMellin P.f_modif (s / 2) (P.Λ₀ (s / 2)) := P.toStrongFEPair.hasMellin _
  have hpt : ∀ t ∈ Set.Ioi (0 : ℝ),
      ‖(t : ℂ) ^ (s / 2 - 1) • P.f_modif t‖ ≤ 3 * Real.exp (a ^ 2) * Real.exp (-t) := by
    intro t ht
    rw [Set.mem_Ioi] at ht
    rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht]
    have hre : (s / 2 - 1).re = s.re / 2 - 1 := by simp
    rw [hre]
    have hs1 : s.re ≤ |s.re| := le_abs_self _
    have hs2 : -s.re ≤ |s.re| := neg_le_abs _
    rcases lt_trichotomy t 1 with ht1 | rfl | ht1
    · have hfm : P.f_modif t = ((evenKernel 0 t - t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
        simp [hP, WeakFEPair.f_modif, hurwitzEvenFEPair, Set.indicator, ht, ht1,
          not_lt.mpr ht1.le]
      have hfe : evenKernel 0 t = t ^ (-(1 / 2 : ℝ)) * evenKernel 0 t⁻¹ := by
        rw [evenKernel_functional_equation, ← evenKernel_eq_cosKernel_of_zero,
          Real.rpow_neg ht.le]
        simp only [one_div]
      set u := t⁻¹ with hu
      have hu1 : 1 < u := by rw [hu]; exact one_lt_inv₀ ht |>.mpr ht1
      have hK := evenKernel_zero_sub_one_le hu1.le
      have hK1 := evenKernel_zero_ge_one (by linarith : (0 : ℝ) < u)
      rw [hfm, Complex.norm_real, Real.norm_eq_abs, hfe, ← mul_sub_one,
        abs_of_nonneg (mul_nonneg (by positivity) (by linarith)), ← mul_assoc,
        ← Real.rpow_add ht]
      have hpow : t ^ (s.re / 2 - 1 + -(1 / 2)) ≤ u ^ a := by
        have e : t ^ (s.re / 2 - 1 + -(1 / 2)) = u ^ (3 / 2 - s.re / 2) := by
          rw [hu, Real.inv_rpow ht.le, ← Real.rpow_neg ht.le]; ring_nf
        rw [e]; exact Real.rpow_le_rpow_of_exponent_le hu1.le (by linarith [ha])
      have hE := rpow_mul_exp_le (a := a) hu1.le
      have h2 : Real.exp (-(2 * u)) ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by linarith)
      have hpos : 0 ≤ t ^ (s.re / 2 - 1 + -(1 / 2)) := by positivity
      calc t ^ (s.re / 2 - 1 + -(1 / 2)) * (evenKernel 0 u - 1)
          ≤ u ^ a * (3 * Real.exp (-Real.pi * u)) :=
            mul_le_mul hpow hK (by linarith) (by positivity)
        _ = 3 * (u ^ a * Real.exp (-Real.pi * u)) := by ring
        _ ≤ 3 * (Real.exp (a ^ 2) * Real.exp (-t)) := by
            have := Real.exp_pos (a ^ 2)
            nlinarith
        _ = _ := by ring
    · have hfm : P.f_modif 1 = 0 := by
        simp [hP, WeakFEPair.f_modif, hurwitzEvenFEPair, Set.indicator]
      rw [hfm, norm_zero, mul_zero]; positivity
    · have hfm : P.f_modif t = ((evenKernel 0 t - 1 : ℝ) : ℂ) := by
        simp [hP, WeakFEPair.f_modif, hurwitzEvenFEPair, Set.indicator, ht1,
          not_lt.mpr ht1.le]
      rw [hfm, Complex.norm_real, Real.norm_eq_abs]
      have hK := evenKernel_zero_sub_one_le ht1.le
      have hK1 := evenKernel_zero_ge_one ht
      rw [abs_of_nonneg (by linarith)]
      have hpow : t ^ (s.re / 2 - 1) ≤ t ^ a :=
        Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith [ha])
      have hE := rpow_mul_exp_le (a := a) ht1.le
      have h2 : Real.exp (-(2 * t)) ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by linarith)
      have hpos : 0 ≤ t ^ (s.re / 2 - 1) := by positivity
      calc t ^ (s.re / 2 - 1) * (evenKernel 0 t - 1)
          ≤ t ^ a * (3 * Real.exp (-Real.pi * t)) :=
            mul_le_mul hpow hK (by linarith) (by positivity)
        _ = 3 * (t ^ a * Real.exp (-Real.pi * t)) := by ring
        _ ≤ 3 * (Real.exp (a ^ 2) * Real.exp (-t)) := by
            have := Real.exp_pos (a ^ 2)
            nlinarith
        _ = _ := by ring
  have hint : ‖∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s / 2 - 1) • P.f_modif t‖
      ≤ ∫ t in Set.Ioi (0 : ℝ), 3 * Real.exp (a ^ 2) * Real.exp (-t) :=
    norm_integral_le_of_norm_le ((integrableOn_exp_neg_Ioi 0).const_mul _)
      (ae_restrict_of_forall_mem measurableSet_Ioi hpt)
  rw [integral_const_mul, integral_exp_neg_Ioi, neg_zero, Real.exp_zero, mul_one] at hint
  rw [hdef, norm_div, ← hM.2]
  have : ‖(2 : ℂ)‖ = 2 := by simp
  rw [this]
  have h0 : 0 ≤ 3 * Real.exp (a ^ 2) := by positivity
  exact (div_le_self (norm_nonneg _) one_le_two).trans hint

/-- `ξ(s) = s(s − 1)Λ(s)`, written through the entire `Λ₀` (`Λ = Λ₀ − 1/s − 1/(1 − s)`). -/
def xi (s : ℂ) : ℂ := s * (s - 1) * completedRiemannZeta₀ s + 1

lemma differentiable_xi : Differentiable ℂ xi := by
  unfold xi
  have := differentiable_completedZeta₀
  fun_prop

lemma xi_two_ne_zero : xi 2 ≠ 0 := by
  have h2 : riemannZeta 2 ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by norm_num)
  rw [riemannZeta_def_of_ne_zero two_ne_zero, completedRiemannZeta_eq] at h2
  intro h
  apply h2
  have e : completedRiemannZeta₀ 2 = -1 / 2 := by
    unfold xi at h; linear_combination h / 2
  rw [e]; norm_num

/-- On `|s − 2| = R`, `log ‖ξ(s)‖ ≤ 3(R + 3)²`. -/
lemma log_norm_xi_le (R : ℝ) (hR : 0 ≤ R) (s : ℂ) (hs : ‖s - 2‖ = R) :
    Real.log ‖xi s‖ ≤ 3 * (R + 3) ^ 2 := by
  have hs0 : ‖s‖ ≤ R + 2 := by
    have := norm_add_le (s - 2) 2; simp at this; linarith
  have hs1 : ‖s - 1‖ ≤ R + 3 := by
    have := norm_sub_le s 1; simp at this; linarith
  have hre : |s.re| ≤ R + 2 := (Complex.abs_re_le_norm s).trans hs0
  set X := R + 3 with hX
  have hΛ := norm_completedRiemannZeta₀_le s
  have ha : (|s.re| / 2 + 3 / 2) ^ 2 ≤ X ^ 2 := by
    have : 0 ≤ |s.re| / 2 + 3 / 2 := by positivity
    nlinarith
  have hE : Real.exp ((|s.re| / 2 + 3 / 2) ^ 2) ≤ Real.exp (X ^ 2) := Real.exp_le_exp.mpr ha
  have hxi : ‖xi s‖ ≤ X ^ 2 * (3 * Real.exp (X ^ 2)) + 1 := by
    unfold xi
    calc ‖s * (s - 1) * completedRiemannZeta₀ s + 1‖
        ≤ ‖s‖ * ‖s - 1‖ * ‖completedRiemannZeta₀ s‖ + 1 := by
          have := norm_add_le (s * (s - 1) * completedRiemannZeta₀ s) 1
          simpa [norm_mul] using this
      _ ≤ X ^ 2 * (3 * Real.exp (X ^ 2)) + 1 := by
          have h1 : ‖s‖ * ‖s - 1‖ ≤ X ^ 2 := by
            have := mul_le_mul hs0 hs1 (norm_nonneg _) (by linarith)
            nlinarith
          have h2 : ‖completedRiemannZeta₀ s‖ ≤ 3 * Real.exp (X ^ 2) := by linarith
          have := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
          linarith
  have hX2 : 9 ≤ X ^ 2 := by nlinarith
  have he1 := Real.add_one_le_exp (X ^ 2)
  have he3 : Real.exp (3 * X ^ 2) = Real.exp (X ^ 2) ^ 3 := by
    rw [← Real.exp_nat_mul]; norm_num
  have hb : X ^ 2 * (3 * Real.exp (X ^ 2)) + 1 ≤ Real.exp (3 * X ^ 2) := by
    rw [he3]
    have hpos := Real.exp_pos (X ^ 2)
    nlinarith [mul_le_mul he1 he1 (by linarith) hpos.le]
  rcases (norm_nonneg (xi s)).eq_or_lt with h0 | h0
  · rw [← h0, Real.log_zero]; positivity
  · rw [Real.log_le_iff_le_exp h0]; linarith

open Metric Real MeromorphicOn in
/-- **Jensen's formula at the centre `2`.** The zeros of `ξ` in `|s − 2| ≤ R`, with
multiplicity, number at most `(3(2R + 3)² − log ‖ξ(2)‖)/log 2`. -/
lemma xi_count (R : ℝ) (hR : 0 < R) (T : Finset ℂ) (hT : ∀ u ∈ T, ‖u - 2‖ ≤ R) :
    (∑ u ∈ T, ((analyticOrderAt xi u).toNat : ℝ)) * Real.log 2
      ≤ 3 * (2 * R + 3) ^ 2 - Real.log ‖xi 2‖ := by
  have hA : ∀ z, AnalyticAt ℂ xi z := differentiable_xi.analyticAt
  have hR2 : (2 * R) ≠ 0 := by positivity
  have hRa : |2 * R| = 2 * R := abs_of_pos (by positivity)
  set CB := closedBall (2 : ℂ) |2 * R| with hCB
  have hmero : MeromorphicOn xi CB := fun z _ => (hA z).meromorphicAt
  have h20 : analyticOrderAt xi 2 = 0 := (hA 2).analyticOrderAt_eq_zero.mpr xi_two_ne_zero
  have hfin : ∀ z, analyticOrderAt xi z ≠ ⊤ := fun z =>
    AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected (U := Set.univ) (fun z _ => hA z)
      isPreconnected_univ (Set.mem_univ 2) (Set.mem_univ z) (by rw [h20]; simp)
  have hD : ∀ u ∈ CB, divisor xi CB u = ((analyticOrderAt xi u).toNat : ℤ) := by
    intro u hu
    rw [divisor_apply hmero hu, (hA u).meromorphicOrderAt_eq]
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (hfin u)
    rw [← hn]; simp
  have hD0 : ∀ u, 0 ≤ divisor xi CB u := by
    intro u
    by_cases hu : u ∈ CB
    · rw [hD u hu]; positivity
    · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu]
  have hD2 : divisor xi CB 2 = 0 := by
    rw [hD 2 (mem_closedBall_self (abs_nonneg _)), h20]; rfl
  have hJ := MeromorphicOn.circleAverage_log_norm hR2 hmero
  rw [hD2, (hA 2).meromorphicTrailingCoeffAt_of_ne_zero xi_two_ne_zero] at hJ
  have hav : circleAverage (Real.log ‖xi ·‖) 2 (2 * R) ≤ 3 * (2 * R + 3) ^ 2 := by
    apply circleAverage_mono_on_of_le_circle
    · exact circleIntegrable_log_norm_meromorphicOn (fun z _ => (hA z).meromorphicAt)
    · intro z hz
      apply log_norm_xi_le (2 * R) (by positivity) z
      rw [mem_sphere, dist_eq_norm, hRa] at hz; exact hz
  set g : ℂ → ℝ := fun u => divisor xi CB u * Real.log (2 * R * ‖2 - u‖⁻¹) with hg
  have hg0 : ∀ u, 0 ≤ g u := by
    intro u
    by_cases hu : u ∈ CB
    · apply mul_nonneg (by exact_mod_cast hD0 u)
      rcases (norm_nonneg (2 - u)).eq_or_lt with h0 | h0
      · rw [← h0]; simp
      · apply Real.log_nonneg
        rw [mem_closedBall, dist_eq_norm, hRa, ← norm_neg, neg_sub] at hu
        rw [← div_eq_mul_inv, le_div_iff₀ h0]; linarith
    · simp [hg, Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu]
  have hsupp := (divisor xi CB).finiteSupport (isCompact_closedBall 2 |2 * R|)
  have hfs : Function.support g ⊆ ↑(hsupp.toFinset ∪ T) := by
    intro u hu
    simp only [Finset.coe_union, Set.Finite.coe_toFinset, Set.mem_union, Function.mem_support]
    left; intro h; apply hu; simp [hg, h]
  rw [finsum_eq_sum_of_support_subset g hfs] at hJ
  have hT' : ∑ u ∈ T, ((analyticOrderAt xi u).toNat : ℝ) * Real.log 2 ≤ ∑ u ∈ T, g u := by
    apply Finset.sum_le_sum
    intro u hu
    have huR := hT u hu
    have huCB : u ∈ CB := by rw [mem_closedBall, dist_eq_norm, hRa]; linarith
    simp only [hg, hD u huCB]
    push_cast
    rcases (norm_nonneg (2 - u)).eq_or_lt with h0 | h0
    · have : u = 2 := by rw [eq_comm, ← sub_eq_zero, ← norm_eq_zero]; exact h0.symm
      subst this
      rw [h20]; simp
    · apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.log_le_log (by norm_num)
      rw [← norm_neg, neg_sub] at h0
      rw [← div_eq_mul_inv, le_div_iff₀ (by rwa [← norm_neg, neg_sub]), ← norm_neg, neg_sub]
      linarith
  have hsub := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_union_right (s₁ := hsupp.toFinset) (s₂ := T)) (fun u _ _ => hg0 u)
  simp only [Int.cast_zero, zero_mul, add_zero] at hJ
  rw [Finset.sum_mul]
  linarith

/-- `ζ = ξ · Γ_ℝ⁻¹/(s(s − 1))` away from `0` and `1`. -/
lemma zeta_eq_xi_mul (z : ℂ) (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    riemannZeta z = xi z * ((Gammaℝ z)⁻¹ / (z * (z - 1))) := by
  rw [riemannZeta_def_of_ne_zero hz0, completedRiemannZeta_eq, xi]
  have : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
  have : 1 - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz1)
  field_simp
  ring

/-- In the strip, `ζ` and `ξ` vanish to the same order. -/
lemma analyticOrderAt_zeta_eq_xi (s : ℂ) (h0 : 0 < s.re) (h1 : s.re < 1) :
    analyticOrderAt riemannZeta s = analyticOrderAt xi s := by
  have hs0 : s ≠ 0 := by rintro rfl; simp at h0
  have hs1 : s ≠ 1 := by rintro rfl; simp at h1
  have hss : s * (s - 1) ≠ 0 := mul_ne_zero hs0 (sub_ne_zero.mpr hs1)
  have hHa : AnalyticAt ℂ (fun z => (Gammaℝ z)⁻¹ / (z * (z - 1))) s :=
    (differentiable_Gammaℝ_inv.analyticAt s).div (by fun_prop) hss
  have hH0 : (Gammaℝ s)⁻¹ / (s * (s - 1)) ≠ 0 :=
    div_ne_zero (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos h0)) hss
  have hev : riemannZeta =ᶠ[nhds s] xi * fun z => (Gammaℝ z)⁻¹ / (z * (z - 1)) := by
    filter_upwards [eventually_ne_nhds hs0, eventually_ne_nhds hs1] with z hz0 hz1
    exact zeta_eq_xi_mul z hz0 hz1
  rw [analyticOrderAt_congr hev, analyticOrderAt_mul (differentiable_xi.analyticAt s) hHa,
    hHa.analyticOrderAt_eq_zero.mpr hH0, add_zero]

/-- **The count of zeros.** A finite family of indices with `‖γ_i‖ ≤ r` has at most
`C(r + 3)²` elements, `C = (12 + |log ‖ξ(2)‖|)/log 2` (Jensen, with the multiplicities `Z.mult`). -/
lemma card_le_of_norm_le (Z : Spectrum ι) (r : ℝ) (hr : 0 ≤ r) (u : Finset ι)
    (hu : ∀ i ∈ u, ‖Z.γ i‖ ≤ r) :
    (u.card : ℝ) ≤ (12 + |Real.log ‖xi 2‖|) / Real.log 2 * (r + 3) ^ 2 := by
  classical
  set ρ : ι → ℂ := fun i => 1 / 2 + I * Z.γ i with hρ
  have hcard : (u.card : ℝ) ≤ ∑ v ∈ u.image ρ, ((analyticOrderAt xi v).toNat : ℝ) := by
    rw [Finset.card_eq_sum_card_image ρ u]
    push_cast
    apply Finset.sum_le_sum
    intro v hv
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hv
    have hb := abs_lt.mp (Z.strip i)
    have h0 : 0 < (ρ i).re := by rw [hρ, re_rho]; linarith
    have h1 : (ρ i).re < 1 := by rw [hρ, re_rho]; linarith
    have hs0 : ρ i ≠ 0 := by intro h; rw [h] at h0; simp at h0
    have hs1 : ρ i ≠ 1 := by intro h; rw [h] at h1; simp at h1
    have hm := Z.mult (ρ i) (Z.zero i) h0 h1
    rw [analyticOrderAt_zeta_eq_xi _ h0 h1] at hm
    have hxi0 : xi (ρ i) = 0 := by
      have := zeta_eq_xi_mul (ρ i) hs0 hs1
      rw [Z.zero i] at this
      exact (mul_eq_zero.mp this.symm).resolve_right (div_ne_zero
        (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos h0)) (mul_ne_zero hs0 (sub_ne_zero.mpr hs1)))
    have hpos : analyticOrderAt xi (ρ i) ≠ 0 :=
      (differentiable_xi.analyticAt _).analyticOrderAt_eq_zero.not.mpr (not_not.mpr hxi0)
    have hnc : Nat.card {j // ρ j = ρ i} = Set.ncard {j | ρ j = ρ i} :=
      Nat.card_coe_set_eq _
    have hfinite : {j | ρ j = ρ i}.Finite := by
      by_contra hinf
      rw [hnc, Set.Infinite.ncard hinf] at hm
      exact hpos (by rw [← hm]; rfl)
    have hle : (u.filter (fun j => ρ j = ρ i)).card ≤ Set.ncard {j | ρ j = ρ i} := by
      rw [← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard (fun j hj => (Finset.mem_filter.mp hj).2) hfinite
    have heq : (Set.ncard {j | ρ j = ρ i} : ℕ∞) = analyticOrderAt xi (ρ i) := by
      rw [← hnc]; exact hm
    have : Set.ncard {j | ρ j = ρ i} = (analyticOrderAt xi (ρ i)).toNat := by
      rw [← heq]; rfl
    rw [this] at hle
    exact_mod_cast hle
  have hT : ∀ v ∈ u.image ρ, ‖v - 2‖ ≤ r + 3 / 2 := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
    have e : ρ i - 2 = I * Z.γ i + (-3 / 2 : ℂ) := by rw [hρ]; ring
    rw [e]
    calc ‖I * Z.γ i + (-3 / 2 : ℂ)‖ ≤ ‖I * Z.γ i‖ + ‖(-3 / 2 : ℂ)‖ := norm_add_le _ _
      _ ≤ r + 3 / 2 := by
        rw [norm_mul, Complex.norm_I, one_mul]
        have : ‖(-3 / 2 : ℂ)‖ = 3 / 2 := by
          rw [norm_div, norm_neg]; simp
        linarith [hu i hi]
  have hJ := xi_count (r + 3 / 2) (by linarith) (u.image ρ) hT
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1 : 1 ≤ (r + 3) ^ 2 := by nlinarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hl]
  have : -Real.log ‖xi 2‖ ≤ |Real.log ‖xi 2‖| * (r + 3) ^ 2 := by
    nlinarith [abs_nonneg (Real.log ‖xi 2‖), neg_abs_le (Real.log ‖xi 2‖)]
  nlinarith

/-- **Summation over unit shells.** A count `N(r) ≤ C(r + 3)²` gives the summability of
`(1 + |γ|²)^{−2}`. -/
lemma summable_of_count (γ : ι → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ r : ℝ, 0 ≤ r → ∀ u : Finset ι, (∀ i ∈ u, ‖γ i‖ ≤ r) → (u.card : ℝ) ≤ C * (r + 3) ^ 2) :
    Summable (fun i => ((1 + ‖γ i‖ ^ 2) ^ 2)⁻¹) := by
  classical
  set b : ℕ → ℝ := fun n => C * ((n : ℝ) + 4) ^ 2 * ((1 + (n : ℝ) ^ 2) ^ 2)⁻¹ with hb
  have hb0 : ∀ n, 0 ≤ b n := fun n => by positivity
  have hbs : Summable b := by
    have h2 : Summable (fun n : ℕ => 50 * C * (1 / ((n : ℝ) + 1) ^ 2)) := by
      have := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
      exact (this.congr fun n => by push_cast; rfl).mul_left _
    refine Summable.of_nonneg_of_le hb0 (fun n => ?_) h2
    show C * ((n : ℝ) + 4) ^ 2 * ((1 + (n : ℝ) ^ 2) ^ 2)⁻¹ ≤ 50 * C * (1 / ((n : ℝ) + 1) ^ 2)
    rw [← div_eq_mul_inv, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : ((n : ℝ) + 4) ^ 2 ≤ 25 * (1 + (n : ℝ) ^ 2) := by nlinarith
    have h2 : ((n : ℝ) + 1) ^ 2 ≤ 2 * (1 + (n : ℝ) ^ 2) := by nlinarith [sq_nonneg ((n : ℝ) - 1)]
    have := mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (by positivity) (by positivity)) hC
    linarith
  refine summable_of_sum_le (fun i => by positivity) (c := ∑' n, b n) (fun u => ?_)
  set g : ι → ℕ := fun i => ⌊‖γ i‖⌋₊ with hg
  rw [← Finset.sum_fiberwise_of_maps_to (t := u.image g)
    (fun i hi => Finset.mem_image_of_mem g hi)]
  refine le_trans (Finset.sum_le_sum fun n _ => ?_) (hbs.sum_le_tsum _ (fun n _ => hb0 n))
  calc ∑ i ∈ u with g i = n, ((1 + ‖γ i‖ ^ 2) ^ 2)⁻¹
      ≤ ∑ i ∈ u with g i = n, ((1 + (n : ℝ) ^ 2) ^ 2)⁻¹ := by
        apply Finset.sum_le_sum
        intro i hi
        have hn : (n : ℝ) ≤ ‖γ i‖ := by
          rw [← (Finset.mem_filter.mp hi).2]; exact Nat.floor_le (norm_nonneg _)
        apply inv_anti₀ (by positivity)
        have : (n : ℝ) ^ 2 ≤ ‖γ i‖ ^ 2 := pow_le_pow_left₀ (by positivity) hn 2
        exact pow_le_pow_left₀ (by positivity) (by linarith) 2
    _ = ((u.filter (fun i => g i = n)).card : ℝ) * ((1 + (n : ℝ) ^ 2) ^ 2)⁻¹ := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ C * (((n : ℝ) + 1) + 3) ^ 2 * ((1 + (n : ℝ) ^ 2) ^ 2)⁻¹ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply h ((n : ℝ) + 1) (by positivity)
        intro i hi
        have := Nat.lt_floor_add_one ‖γ i‖
        have hgi : ⌊‖γ i‖⌋₊ = n := (Finset.mem_filter.mp hi).2
        rw [hgi] at this
        exact this.le
    _ = b n := by rw [hb]; ring

/-- **`ZeroCount` holds for the spectrum of `ζ`** (step (a), proved): Jensen's
formula for `ξ` at the centre `2`, with the growth `‖Λ₀(s)‖ ≤ 3e^{(|Re s|/2 + 3/2)²}`. -/
theorem zeroCount (Z : Spectrum ι) : ZeroCount Z :=
  summable_of_count Z.γ _ (div_nonneg (by positivity) (Real.log_pos one_lt_two).le)
    (fun r hr u hu => card_le_of_norm_le Z r hr u hu)

/-- **The smoothed density moves little.** If `|G − F| ≤ ε u` and `|F| ≤ C u` on the zeros, with
`Σ u² < ∞`, then `Q G ≤ Q F + ε (2C + ε) Σ u²`. -/
lemma Q_le_of_close (γ : ι → ℂ) (F G : ℂ → ℂ) (u : ι → ℝ) (hu0 : ∀ i, 0 ≤ u i)
    (hu : Summable (fun i => u i ^ 2)) (C ε : ℝ) (hε : 0 ≤ ε)
    (hF : ∀ i, ‖F (γ i)‖ ≤ C * u i) (hGF : ∀ i, ‖G (γ i) - F (γ i)‖ ≤ ε * u i) :
    Q γ G ≤ Q γ F + ε * (2 * C + ε) * ∑' i, u i ^ 2 := by
  have hC : ∀ i, 0 ≤ C * u i := fun i => (norm_nonneg _).trans (hF i)
  have hFs : Summable (fun i => (F (γ i) ^ 2).re) := by
    refine Summable.of_norm_bounded (hu.mul_left (C ^ 2)) (fun i => ?_)
    rw [Real.norm_eq_abs]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_pow]
    calc ‖F (γ i)‖ ^ 2 ≤ (C * u i) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hF i) 2
      _ = C ^ 2 * u i ^ 2 := by ring
  have hd : ∀ i, |(G (γ i) ^ 2 - F (γ i) ^ 2).re| ≤ ε * (2 * C + ε) * u i ^ 2 := by
    intro i
    refine (Complex.abs_re_le_norm _).trans ?_
    have e : G (γ i) ^ 2 - F (γ i) ^ 2 = (G (γ i) - F (γ i)) * ((G (γ i) - F (γ i)) + 2 * F (γ i)) := by
      ring
    rw [e, norm_mul]
    have h1 : ‖(G (γ i) - F (γ i)) + 2 * F (γ i)‖ ≤ (ε + 2 * C) * u i := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_ofNat]
      nlinarith [hGF i, hF i]
    calc ‖G (γ i) - F (γ i)‖ * ‖(G (γ i) - F (γ i)) + 2 * F (γ i)‖
        ≤ (ε * u i) * ((ε + 2 * C) * u i) :=
          mul_le_mul (hGF i) h1 (norm_nonneg _) (by nlinarith [hu0 i])
      _ = ε * (2 * C + ε) * u i ^ 2 := by ring
  have hds : Summable (fun i => (G (γ i) ^ 2 - F (γ i) ^ 2).re) :=
    Summable.of_norm_bounded (hu.mul_left (ε * (2 * C + ε))) (fun i => by
      rw [Real.norm_eq_abs]; exact hd i)
  have hsplit : ∀ i, (G (γ i) ^ 2).re = (F (γ i) ^ 2).re + (G (γ i) ^ 2 - F (γ i) ^ 2).re :=
    fun i => by rw [Complex.sub_re]; ring
  unfold Q
  rw [tsum_congr hsplit, Summable.tsum_add hFs hds, ← tsum_mul_left]
  have := Summable.tsum_le_tsum (fun i => (le_abs_self _).trans (hd i)) hds
    (hu.mul_left (ε * (2 * C + ε)))
  linarith

/-- Any finite real combination of translates `g_S(z − d_k)` is a combination `transl`. -/
lemma exists_transl {κ : Type*} [DecidableEq κ] (S : ℝ) (s : Finset κ) (b : κ → ℝ) (d : κ → ℝ) :
    ∃ cs : Finset ℝ, ∃ a : ℝ → ℝ, ∀ z : ℂ,
      ∑ k ∈ s, (b k : ℂ) * g S (z - d k) = transl S cs a z := by
  classical
  refine ⟨s.image d, fun y => ∑ k ∈ s with d k = y, b k, fun z => ?_⟩
  unfold transl
  rw [← Finset.sum_fiberwise_of_maps_to (s := s) (t := s.image d) (g := d)
    (fun k hk => Finset.mem_image_of_mem d hk)]
  refine Finset.sum_congr rfl fun y _ => ?_
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [(Finset.mem_filter.mp hk).2]

/-- A combination of even wheels is a combination of translates. -/
lemma comb_eq_transl (S : ℝ) (cs : Finset ℝ) (a : ℝ → ℝ) :
    ∃ cs' : Finset ℝ, ∃ a' : ℝ → ℝ, comb S cs a = transl S cs' a' := by
  classical
  obtain ⟨cs', a', h⟩ := exists_transl S (cs ×ˢ (Finset.univ : Finset Bool))
    (fun p => a p.1) (fun p => if p.2 then p.1 else -p.1)
  refine ⟨cs', a', funext fun z => ?_⟩
  rw [← h, Finset.sum_product]
  unfold comb F
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Fintype.sum_bool]
  simp only [if_true, Bool.false_eq_true, if_false]
  push_cast
  ring_nf

/-- Decay of a wheel on the strip: `(1 + |z|)² |F_{s,c}(z)| ≤ C`. -/
lemma wheel_decay (s c : ℝ) (hs : 0 < s) :
    ∃ C, 0 ≤ C ∧ ∀ z : ℂ, |z.im| ≤ 1 / 2 → (1 + ‖z‖) ^ 2 * ‖F s c z‖ ≤ C := by
  obtain ⟨G, hG0, hG⟩ := weighted_g_le s hs
  refine ⟨2 * (1 + |c|) ^ 2 * G, by positivity, fun z hz => ?_⟩
  have one : ∀ t : ℝ, (1 + ‖z‖) ^ 2 * ‖g s (z - t)‖ ≤ (1 + |t|) ^ 2 * G := fun t => by
    have h1 : (1 + ‖z‖) ^ 2 ≤ (1 + ‖z - t‖) ^ 2 * (1 + |t|) ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (weight_split z t) 2
    have h2 := hG (z - t) (by simpa using hz)
    have h3 : (1 + ‖z - t‖) ^ 2 ≤ (1 + ‖z - t‖) ^ 3 :=
      pow_le_pow_right₀ (by linarith [norm_nonneg (z - t)]) (by norm_num)
    calc (1 + ‖z‖) ^ 2 * ‖g s (z - t)‖
        ≤ ((1 + ‖z - t‖) ^ 2 * (1 + |t|) ^ 2) * ‖g s (z - t)‖ :=
          mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ = (1 + |t|) ^ 2 * ((1 + ‖z - t‖) ^ 2 * ‖g s (z - t)‖) := by ring
      _ ≤ (1 + |t|) ^ 2 * ((1 + ‖z - t‖) ^ 3 * ‖g s (z - t)‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 (norm_nonneg _)) (by positivity)
      _ ≤ (1 + |t|) ^ 2 * G := mul_le_mul_of_nonneg_left h2 (by positivity)
  have hF : F s c z = g s (z - c) + g s (z - ((-c : ℝ) : ℂ)) := by unfold F; push_cast; ring_nf
  rw [hF]
  have h1 := one c
  have h2 := one (-c)
  rw [abs_neg] at h2
  calc (1 + ‖z‖) ^ 2 * ‖g s (z - c) + g s (z - ((-c : ℝ) : ℂ))‖
      ≤ (1 + ‖z‖) ^ 2 * (‖g s (z - c)‖ + ‖g s (z - ((-c : ℝ) : ℂ))‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
    _ ≤ 2 * (1 + |c|) ^ 2 * G := by rw [mul_add]; linarith

open MeasureTheory in
open scoped FourierTransform in
/-- `PW φ (z) = 𝓕 ψ (−Re z / 2π)` with `ψ(ξ) = φ(ξ) e^{−ξ Im z}`. -/
lemma PW_eq_fourier (φ : ℝ → ℂ) (z : ℂ) :
    PW φ z = 𝓕 (fun ξ : ℝ => φ ξ * Complex.exp (-(z.im : ℂ) * ξ)) (-z.re / (2 * Real.pi)) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  unfold PW
  congr 1; funext ξ
  rw [smul_eq_mul, mul_left_comm, ← Complex.exp_add]
  congr 2
  conv_lhs => rw [← Complex.re_add_im z]
  push_cast
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

open MeasureTheory in
open scoped FourierTransform in
/-- **Decay of `PW` on the strip from two derivatives.** If `φ, φ′, φ″` are bounded, with the
weight `e^{|ξ|/2}`, by an integrable `q`, then `(1 + |z|)² |PW φ (z)| ≤ 7 ∫ q` for
`|Im z| ≤ 1/2` (two integrations by parts, `Real.fourier_deriv`). -/
lemma PW_decay2 (φ φ1 φ2 q : ℝ → ℝ) (h0 : ∀ ξ, HasDerivAt φ (φ1 ξ) ξ)
    (h1 : ∀ ξ, HasDerivAt φ1 (φ2 ξ) ξ) (hc2 : Continuous φ2) (hq : Integrable q)
    (b0 : ∀ ξ, |φ ξ| * Real.exp (|ξ| / 2) ≤ q ξ) (b1 : ∀ ξ, |φ1 ξ| * Real.exp (|ξ| / 2) ≤ q ξ)
    (b2 : ∀ ξ, |φ2 ξ| * Real.exp (|ξ| / 2) ≤ q ξ) (z : ℂ) (hz : |z.im| ≤ 1 / 2) :
    (1 + ‖z‖) ^ 2 * ‖PW (fun ξ => (φ ξ : ℂ)) z‖ ≤ 7 * ∫ ξ, q ξ := by
  set y := z.im with hy
  set x := z.re with hx
  set E : ℝ → ℂ := fun ξ => Complex.exp (-(y : ℂ) * ξ) with hE
  have hEn : ∀ ξ, ‖E ξ‖ ≤ Real.exp (|ξ| / 2) := fun ξ => by
    simp only [hE, Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have : (-(y : ℂ) * ξ).re = -y * ξ := by simp
    rw [this]
    have h1 := abs_mul y ξ
    have h2 := neg_abs_le (y * ξ)
    nlinarith [abs_nonneg ξ, abs_nonneg y]
  have hEd : ∀ ξ, HasDerivAt E (-(y : ℂ) * E ξ) ξ := fun ξ => by
    have := ((Complex.ofRealCLM.hasDerivAt (x := ξ)).const_mul (-(y : ℂ))).cexp
    simp only [Complex.ofRealCLM_apply] at this
    convert this using 1
    simp only [Complex.ofReal_one, mul_one]; ring
  set ψ0 : ℝ → ℂ := fun ξ => (φ ξ : ℂ) * E ξ with hψ0
  set ψ1 : ℝ → ℂ := fun ξ => ((φ1 ξ - y * φ ξ : ℝ) : ℂ) * E ξ with hψ1
  set ψ2 : ℝ → ℂ := fun ξ => ((φ2 ξ - 2 * y * φ1 ξ + y ^ 2 * φ ξ : ℝ) : ℂ) * E ξ with hψ2
  have hd0 : ∀ ξ, HasDerivAt ψ0 (ψ1 ξ) ξ := fun ξ => by
    have := ((h0 ξ).ofReal_comp).mul (hEd ξ)
    convert this using 1
    simp only [hψ1]; push_cast; ring
  have hd1 : ∀ ξ, HasDerivAt ψ1 (ψ2 ξ) ξ := fun ξ => by
    have hφ1 := (h1 ξ).sub ((h0 ξ).const_mul y)
    have := (hφ1.ofReal_comp).mul (hEd ξ)
    convert this using 1
    simp only [hψ2, Pi.sub_apply]; push_cast; ring
  have hderiv0 : deriv ψ0 = ψ1 := funext fun ξ => (hd0 ξ).deriv
  have hderiv1 : deriv ψ1 = ψ2 := funext fun ξ => (hd1 ξ).deriv
  have hy2 : |y| ≤ 1 / 2 := hz
  have hn0 : ∀ ξ, ‖ψ0 ξ‖ ≤ q ξ := fun ξ => by
    simp only [hψ0, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (hEn ξ) (abs_nonneg _)).trans (b0 ξ)
  have hn1 : ∀ ξ, ‖ψ1 ξ‖ ≤ 3 / 2 * q ξ := fun ξ => by
    simp only [hψ1, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have e1 : |φ1 ξ - y * φ ξ| ≤ |φ1 ξ| + 1 / 2 * |φ ξ| := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul]
      nlinarith [abs_nonneg (φ ξ)]
    have hp := Real.exp_pos (|ξ| / 2)
    calc |φ1 ξ - y * φ ξ| * ‖E ξ‖ ≤ (|φ1 ξ| + 1 / 2 * |φ ξ|) * Real.exp (|ξ| / 2) :=
          mul_le_mul e1 (hEn ξ) (norm_nonneg _) (by positivity)
      _ ≤ 3 / 2 * q ξ := by nlinarith [b0 ξ, b1 ξ]
  have hn2 : ∀ ξ, ‖ψ2 ξ‖ ≤ 9 / 4 * q ξ := fun ξ => by
    simp only [hψ2, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have e1 : |φ2 ξ - 2 * y * φ1 ξ + y ^ 2 * φ ξ| ≤ |φ2 ξ| + |φ1 ξ| + 1 / 4 * |φ ξ| := by
      refine (abs_add_le _ _).trans ?_
      have h2 : |2 * y * φ1 ξ| ≤ |φ1 ξ| := by
        rw [abs_mul, abs_mul, abs_two]; nlinarith [abs_nonneg (φ1 ξ)]
      have h3 : |y ^ 2 * φ ξ| ≤ 1 / 4 * |φ ξ| := by
        rw [abs_mul, abs_pow]
        have : |y| ^ 2 ≤ 1 / 4 := by nlinarith [abs_nonneg y]
        nlinarith [abs_nonneg (φ ξ)]
      have := abs_sub (φ2 ξ) (2 * y * φ1 ξ)
      linarith
    have hp := Real.exp_pos (|ξ| / 2)
    calc |φ2 ξ - 2 * y * φ1 ξ + y ^ 2 * φ ξ| * ‖E ξ‖
        ≤ (|φ2 ξ| + |φ1 ξ| + 1 / 4 * |φ ξ|) * Real.exp (|ξ| / 2) :=
          mul_le_mul e1 (hEn ξ) (norm_nonneg _) (by positivity)
      _ ≤ 9 / 4 * q ξ := by nlinarith [b0 ξ, b1 ξ, b2 ξ]
  have hcφ : Continuous φ := continuous_iff_continuousAt.mpr fun ξ => (h0 ξ).continuousAt
  have hcφ1 : Continuous φ1 := continuous_iff_continuousAt.mpr fun ξ => (h1 ξ).continuousAt
  have hcE : Continuous E := by simp only [hE]; fun_prop
  have hc0 : Continuous ψ0 := continuous_iff_continuousAt.mpr fun ξ => (hd0 ξ).continuousAt
  have hc1 : Continuous ψ1 := continuous_iff_continuousAt.mpr fun ξ => (hd1 ξ).continuousAt
  have hc2' : Continuous ψ2 := by simp only [hψ2]; fun_prop
  have hi0 : Integrable ψ0 := hq.mono' hc0.aestronglyMeasurable (Filter.Eventually.of_forall hn0)
  have hi1 : Integrable ψ1 :=
    (hq.const_mul (3 / 2)).mono' hc1.aestronglyMeasurable (Filter.Eventually.of_forall hn1)
  have hi2 : Integrable ψ2 :=
    (hq.const_mul (9 / 4)).mono' hc2'.aestronglyMeasurable (Filter.Eventually.of_forall hn2)
  have hF1 := Real.fourier_deriv hi0 (fun ξ => (hd0 ξ).differentiableAt)
    (by rw [hderiv0]; exact hi1)
  have hF2 := Real.fourier_deriv hi1 (fun ξ => (hd1 ξ).differentiableAt)
    (by rw [hderiv1]; exact hi2)
  rw [hderiv0] at hF1
  rw [hderiv1] at hF2
  set v := -x / (2 * Real.pi) with hv
  have hPW : PW (fun ξ => (φ ξ : ℂ)) z = 𝓕 ψ0 v := PW_eq_fourier _ z
  have hq0 : 0 ≤ ∫ ξ, q ξ := integral_nonneg fun ξ => (abs_nonneg _).trans
    ((le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp (by positivity))).trans (b0 ξ))
  have hA : ‖𝓕 ψ0 v‖ ≤ ∫ ξ, q ξ :=
    (norm_fourier_le_L1 ψ0 v).trans (integral_mono hi0.norm hq hn0)
  have hB : x ^ 2 * ‖𝓕 ψ0 v‖ ≤ 9 / 4 * ∫ ξ, q ξ := by
    have h := (norm_fourier_le_L1 ψ2 v).trans (integral_mono hi2.norm (hq.const_mul _) hn2)
    rw [integral_const_mul, congrFun hF2 v, congrFun hF1 v, smul_smul, norm_smul] at h
    have hpi : (2 * Real.pi * v) = -x := by rw [hv]; field_simp
    have e : ‖(2 * (Real.pi : ℂ) * I * v) * (2 * Real.pi * I * v)‖ = x ^ 2 := by
      rw [norm_mul, ← sq]
      have : ‖2 * (Real.pi : ℂ) * I * v‖ = |x| := by
        rw [show (2 * (Real.pi : ℂ) * I * v) = ((2 * Real.pi * v : ℝ) : ℂ) * I by push_cast; ring,
          norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, hpi, abs_neg]
      rw [this, sq_abs]
    rw [e] at h
    exact h
  have hz2 : ‖z‖ ^ 2 ≤ x ^ 2 + 1 / 4 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have : y ^ 2 ≤ 1 / 4 := by nlinarith [sq_abs y, abs_nonneg y]
    nlinarith
  have hw : (1 + ‖z‖) ^ 2 ≤ 5 / 2 + 2 * x ^ 2 := by nlinarith [sq_nonneg (1 - ‖z‖)]
  rw [hPW]
  calc (1 + ‖z‖) ^ 2 * ‖𝓕 ψ0 v‖ ≤ (5 / 2 + 2 * x ^ 2) * ‖𝓕 ψ0 v‖ :=
        mul_le_mul_of_nonneg_right hw (norm_nonneg _)
    _ = 5 / 2 * ‖𝓕 ψ0 v‖ + 2 * (x ^ 2 * ‖𝓕 ψ0 v‖) := by ring
    _ ≤ 5 / 2 * (∫ ξ, q ξ) + 2 * (9 / 4 * ∫ ξ, q ξ) := by
        have h5 := mul_le_mul_of_nonneg_left hA (by norm_num : (0:ℝ) ≤ 5 / 2)
        have h6 := mul_le_mul_of_nonneg_left hB (by norm_num : (0:ℝ) ≤ 2)
        exact add_le_add h5 h6
    _ = 7 * ∫ ξ, q ξ := by ring

/-! ### The spectral density of a wheel and its smooth truncation -/

/-- The spectral density of the wheel `F_{s,c}`: `f₀(ξ) = (2s/√(2π)) e^{−s²ξ²/2} cos(cξ)`. -/
def wheelDensity (s c : ℝ) (ξ : ℝ) : ℝ :=
  2 * (s / Real.sqrt (2 * Real.pi)) * Real.exp (-(s ^ 2 / 2) * ξ ^ 2) * Real.cos (c * ξ)

open MeasureTheory in
/-- One Gaussian of the density: `∫ (s/√(2π)) e^{−s²ξ²/2} e^{itξ} e^{izξ} dξ = g_s(z + t)`. -/
lemma PW_gauss (s t : ℝ) (hs : 0 < s) (z : ℂ) :
    ∫ ξ : ℝ, (((s / Real.sqrt (2 * Real.pi)) * Real.exp (-(s ^ 2 / 2) * ξ ^ 2) : ℝ) : ℂ)
      * Complex.exp (I * t * ξ) * Complex.exp (I * z * ξ) = g s (z + t) := by
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hfun : (fun ξ : ℝ => (((s / Real.sqrt (2 * Real.pi)) * Real.exp (-(s ^ 2 / 2) * ξ ^ 2) : ℝ)
      : ℂ) * Complex.exp (I * t * ξ) * Complex.exp (I * z * ξ))
      = fun ξ : ℝ => ((s / Real.sqrt (2 * Real.pi) : ℝ) : ℂ)
          * Complex.exp ((-((s : ℂ) ^ 2 / 2)) * ξ ^ 2 + (I * (z + t)) * ξ + 0) := by
    funext ξ
    rw [Complex.ofReal_mul, Complex.ofReal_exp, mul_assoc, mul_assoc, ← Complex.exp_add,
      ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hb : (-((s : ℂ) ^ 2 / 2)).re < 0 := by
    have : -((s : ℂ) ^ 2 / 2) = ((-(s ^ 2 / 2)) : ℝ) := by push_cast; ring
    rw [this, Complex.ofReal_re]
    have : 0 < s ^ 2 / 2 := by positivity
    linarith
  rw [hfun, cint_const_mul, integral_cexp_quadratic hb]
  have hconst : ((Real.pi : ℂ) / -(-((s : ℂ) ^ 2 / 2))) ^ (1 / 2 : ℂ)
      = ((Real.sqrt (2 * Real.pi) / s : ℝ) : ℂ) := by
    have hr : (Real.pi : ℂ) / -(-((s : ℂ) ^ 2 / 2)) = (((Real.sqrt (2 * Real.pi) / s) ^ 2 : ℝ) : ℂ) := by
      rw [div_pow, Real.sq_sqrt (by positivity)]
      push_cast
      field_simp
    rw [hr, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
  rw [hconst, ← mul_assoc, ← Complex.ofReal_mul]
  have h1 : s / Real.sqrt (2 * Real.pi) * (Real.sqrt (2 * Real.pi) / s) = 1 := by
    have : 0 < Real.sqrt (2 * Real.pi) := by positivity
    field_simp
  rw [h1, Complex.ofReal_one, one_mul]
  unfold g
  congr 1
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

/-- The pointwise bound `‖e^{izξ}‖ ≤ e^{|ξ|/2}` on the strip. -/
lemma norm_cexp_I_mul_le (z : ℂ) (hz : |z.im| ≤ 1 / 2) (ξ : ℝ) :
    ‖Complex.exp (I * z * ξ)‖ ≤ Real.exp (|ξ| / 2) := by
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  have : (I * z * (ξ : ℂ)).re = -(z.im * ξ) := by simp [Complex.mul_re]
  rw [this]
  have h1 := abs_mul z.im ξ
  have h2 := neg_abs_le (z.im * ξ)
  nlinarith [abs_nonneg ξ, abs_nonneg z.im]

/-- A Gaussian absorbs the weight: `(1 + |ξ|)² e^{−aξ²} e^{|ξ|/2} ≤ e^{3/a} e^{−aξ²/4}`. -/
lemma gauss_absorb (a ξ : ℝ) (ha : 0 < a) :
    (1 + |ξ|) ^ 2 * Real.exp (-a * ξ ^ 2) * Real.exp (|ξ| / 2)
      ≤ Real.exp (3 / a) * Real.exp (-(a / 4) * ξ ^ 2) := by
  have h1 : (1 + |ξ|) ^ 2 ≤ Real.exp (2 * |ξ|) := by
    have := Real.add_one_le_exp |ξ|
    calc (1 + |ξ|) ^ 2 ≤ Real.exp |ξ| ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 2
      _ = Real.exp (2 * |ξ|) := by rw [← Real.exp_nat_mul]; norm_num
  calc (1 + |ξ|) ^ 2 * Real.exp (-a * ξ ^ 2) * Real.exp (|ξ| / 2)
      ≤ Real.exp (2 * |ξ|) * Real.exp (-a * ξ ^ 2) * Real.exp (|ξ| / 2) := by gcongr
    _ = Real.exp (2 * |ξ| + -a * ξ ^ 2 + |ξ| / 2) := by rw [Real.exp_add, Real.exp_add]
    _ ≤ Real.exp (3 / a + -(a / 4) * ξ ^ 2) := by
        apply Real.exp_le_exp.mpr
        have h3 : 0 ≤ (a * |ξ| - 5 / 3) ^ 2 := sq_nonneg _
        have h4 : 5 / 2 * |ξ| ≤ 3 / a + 3 / 4 * a * ξ ^ 2 := by
          rw [← sq_abs ξ]
          have : 5 / 2 * |ξ| * a ≤ (3 / a + 3 / 4 * a * |ξ| ^ 2) * a := by
            have e : (3 / a + 3 / 4 * a * |ξ| ^ 2) * a = 3 + 3 / 4 * a ^ 2 * |ξ| ^ 2 := by
              field_simp
            rw [e]; nlinarith
          exact le_of_mul_le_mul_right this ha
        linarith
    _ = Real.exp (3 / a) * Real.exp (-(a / 4) * ξ ^ 2) := by rw [Real.exp_add]

open MeasureTheory in
/-- **The density of a wheel.** `PW f₀ = F_{s,c}`. -/
lemma PW_wheelDensity (s c : ℝ) (hs : 0 < s) (z : ℂ) :
    PW (fun ξ => (wheelDensity s c ξ : ℂ)) z = F s c z := by
  have hpt : ∀ ξ : ℝ, (wheelDensity s c ξ : ℂ) * Complex.exp (I * z * ξ)
      = (((s / Real.sqrt (2 * Real.pi)) * Real.exp (-(s ^ 2 / 2) * ξ ^ 2) : ℝ) : ℂ)
          * Complex.exp (I * ((-c : ℝ) : ℂ) * ξ) * Complex.exp (I * z * ξ)
        + (((s / Real.sqrt (2 * Real.pi)) * Real.exp (-(s ^ 2 / 2) * ξ ^ 2) : ℝ) : ℂ)
          * Complex.exp (I * (c : ℂ) * ξ) * Complex.exp (I * z * ξ) := by
    intro ξ
    unfold wheelDensity
    rw [show ((2 * (s / Real.sqrt (2 * Real.pi)) * Real.exp (-(s ^ 2 / 2) * ξ ^ 2)
        * Real.cos (c * ξ) : ℝ) : ℂ) = (((s / Real.sqrt (2 * Real.pi))
          * Real.exp (-(s ^ 2 / 2) * ξ ^ 2) : ℝ) : ℂ) * (2 * Complex.cos (c * ξ)) by
      push_cast; ring]
    rw [Complex.two_cos]
    push_cast
    ring_nf
  have hint : ∀ t : ℝ, Integrable (fun ξ : ℝ =>
      (((s / Real.sqrt (2 * Real.pi)) * Real.exp (-(s ^ 2 / 2) * ξ ^ 2) : ℝ) : ℂ)
        * Complex.exp (I * t * ξ) * Complex.exp (I * z * ξ)) := by
    intro t
    have hfun : (fun ξ : ℝ => (((s / Real.sqrt (2 * Real.pi)) * Real.exp (-(s ^ 2 / 2) * ξ ^ 2)
        : ℝ) : ℂ) * Complex.exp (I * t * ξ) * Complex.exp (I * z * ξ))
        = fun ξ : ℝ => ((s / Real.sqrt (2 * Real.pi) : ℝ) : ℂ)
            * Complex.exp ((-((s : ℂ) ^ 2 / 2)) * ξ ^ 2 + (I * (z + t)) * ξ + 0) := by
      funext ξ
      rw [Complex.ofReal_mul, Complex.ofReal_exp, mul_assoc, mul_assoc, ← Complex.exp_add,
        ← Complex.exp_add]
      congr 2
      push_cast
      ring
    rw [hfun]
    refine Integrable.const_mul ?_ _
    have hb : (-((s : ℂ) ^ 2 / 2)).re < 0 := by
      have : -((s : ℂ) ^ 2 / 2) = ((-(s ^ 2 / 2)) : ℝ) := by push_cast; ring
      rw [this, Complex.ofReal_re]
      have : 0 < s ^ 2 / 2 := by positivity
      linarith
    exact integrable_cexp_quadratic' hb _ 0
  unfold PW
  rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt),
    MeasureTheory.integral_add (hint (-c)) (hint c), PW_gauss s (-c) hs z, PW_gauss s c hs z]
  unfold F
  push_cast
  ring_nf

/-- The derivatives of the smooth transition: bounded, and zero outside `[0, 1]`. -/
lemma smoothTransition_data : ∃ D1 D2 : ℝ → ℝ, ∃ M : ℝ, 0 ≤ M ∧
    (∀ t, HasDerivAt Real.smoothTransition (D1 t) t) ∧ (∀ t, HasDerivAt D1 (D2 t) t) ∧
    Continuous D2 ∧ (∀ t, |D1 t| ≤ M ∧ |D2 t| ≤ M) ∧
    (∀ t, (t < 0 ∨ 1 < t) → D1 t = 0 ∧ D2 t = 0) := by
  have hST : ContDiff ℝ (⊤ : ℕ∞) Real.smoothTransition := Real.smoothTransition.contDiff
  obtain ⟨hd1, hc1⟩ := contDiff_infty_iff_deriv.mp hST
  obtain ⟨hd2, hc2⟩ := contDiff_infty_iff_deriv.mp hc1
  set D1 := deriv Real.smoothTransition with hD1
  set D2 := deriv D1 with hD2
  have hzero : ∀ t, (t < 0 ∨ 1 < t) → D1 t = 0 ∧ D2 t = 0 := by
    intro t ht
    have hev : D1 =ᶠ[nhds t] fun _ => (0 : ℝ) := by
      rcases ht with ht | ht
      · have h : Real.smoothTransition =ᶠ[nhds t] fun _ => (0 : ℝ) :=
          Filter.mem_of_superset (Iio_mem_nhds ht) fun u (hu : u < 0) => Real.smoothTransition.zero_of_nonpos (le_of_lt hu)
        exact Filter.EventuallyEq.trans (Filter.EventuallyEq.deriv h) (Filter.Eventually.of_forall fun u => by simp)
      · have h : Real.smoothTransition =ᶠ[nhds t] fun _ => (1 : ℝ) :=
          Filter.mem_of_superset (Ioi_mem_nhds ht) fun u (hu : 1 < u) => Real.smoothTransition.one_of_one_le (le_of_lt hu)
        exact Filter.EventuallyEq.trans (Filter.EventuallyEq.deriv h) (Filter.Eventually.of_forall fun u => by simp)
    refine ⟨hev.eq_of_nhds, ?_⟩
    rw [hD2, hev.deriv_eq]
    simp
  obtain ⟨M1, hM1⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hc1.continuous.continuousOn (s := Set.Icc (0 : ℝ) 1))
  obtain ⟨M2, hM2⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hc2.continuous.continuousOn (s := Set.Icc (0 : ℝ) 1))
  refine ⟨D1, D2, max (max M1 M2) 0, le_max_right _ _, fun t => (hd1 t).hasDerivAt,
    fun t => (hd2 t).hasDerivAt, hc2.continuous, fun t => ?_, hzero⟩
  by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
  · have h1 := hM1 t ht
    have h2 := hM2 t ht
    rw [Real.norm_eq_abs] at h1 h2
    exact ⟨h1.trans ((le_max_left _ _).trans (le_max_left _ _)),
      h2.trans ((le_max_right _ _).trans (le_max_left _ _))⟩
  · have : t < 0 ∨ 1 < t := by
      simp only [Set.mem_Icc, not_and_or, not_le] at ht
      exact ht
    obtain ⟨e1, e2⟩ := hzero t this
    rw [e1, e2, abs_zero]
    exact ⟨le_max_right _ _, le_max_right _ _⟩

set_option maxHeartbeats 2000000 in
open MeasureTheory Filter in
/-- **Smooth truncation of a Gaussian density**. For `f₀(ξ) = A e^{−aξ²} cos(cξ)`
and `ε > 0`, the truncation `f = f₀ · χ(ξ/R)` (with `χ(u) = smoothTransition(4 − u²)`) is smooth,
even, compactly supported, and `(1 + |z|)² |PW f − PW f₀| ≤ ε` on the strip. -/
lemma truncation (A a c : ℝ) (hA : 0 ≤ A) (ha : 0 < a) (ε : ℝ) (hε : 0 < ε) :
    ∃ f : ℝ → ℝ, (∀ n : ℕ, ContDiff ℝ n f) ∧ HasCompactSupport f ∧ (∀ ξ, f (-ξ) = f ξ) ∧
      ∀ z : ℂ, |z.im| ≤ 1 / 2 → (1 + ‖z‖) ^ 2 *
        ‖PW (fun ξ => (f ξ : ℂ)) z
          - PW (fun ξ => ((A * Real.exp (-a * ξ ^ 2) * Real.cos (c * ξ) : ℝ) : ℂ)) z‖ ≤ ε := by
  obtain ⟨D1, D2, M, hM0, hD1, hD2, hcD2, hMb, hD0⟩ := smoothTransition_data
  -- constants
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 1 + 4 * a ^ 2 + 2 * a + c ^ 2 + 4 * a * |c| + |c| := ⟨_, rfl⟩
  have hK1 : 1 ≤ K := by rw [hK]; nlinarith [abs_nonneg c, sq_nonneg a, sq_nonneg c]
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℝ, K₀ = A * (K * (1 + 26 * M)) * Real.exp (3 / a) := ⟨_, rfl⟩
  have hK₀0 : 0 ≤ K₀ := by rw [hK₀]; have : 0 ≤ K := by linarith
                           positivity
  set bnd : ℝ → ℝ := fun ξ => K₀ * Real.exp (-(a / 4) * ξ ^ 2) with hbnd
  have hbndi : Integrable bnd := (integrable_exp_neg_mul_sq (by positivity)).const_mul K₀
  set q : ℕ → ℝ → ℝ := fun n => Set.indicator {ξ : ℝ | (n : ℝ) ≤ |ξ|} bnd with hq
  have hmeas : ∀ n : ℕ, MeasurableSet {ξ : ℝ | (n : ℝ) ≤ |ξ|} := fun n =>
    measurableSet_le measurable_const continuous_abs.measurable
  have hqi : ∀ n, Integrable (q n) := fun n => hbndi.indicator (hmeas n)
  -- the tail integral tends to `0`
  have htend : Tendsto (fun n : ℕ => ∫ ξ, q n ξ) atTop (nhds 0) := by
    have := tendsto_integral_of_dominated_convergence (F := q) (f := fun _ => (0 : ℝ)) bnd
      (fun n => (hqi n).aestronglyMeasurable) hbndi
      (fun n => Eventually.of_forall fun ξ => by
        simp only [hq, Real.norm_eq_abs]
        by_cases h : (n : ℝ) ≤ |ξ|
        · rw [Set.indicator_of_mem (by exact h), abs_of_nonneg (by positivity)]
        · rw [Set.indicator_of_notMem (by exact h), abs_zero]; positivity)
      (Eventually.of_forall fun ξ => by
        obtain ⟨N, hN⟩ := exists_nat_gt |ξ|
        refine tendsto_const_nhds.congr' ((eventually_ge_atTop N).mono fun n hn => ?_)
        simp only [hq]
        rw [Set.indicator_of_notMem]
        simp only [Set.mem_setOf_eq, not_le]
        exact lt_of_lt_of_le hN (by exact_mod_cast hn))
    simpa using this
  obtain ⟨n, hnε, hn1⟩ := ((htend.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 7 by positivity))).and
    (eventually_ge_atTop 1)).exists
  set R : ℝ := (n : ℝ) with hR
  have hR1 : 1 ≤ R := by rw [hR]; exact_mod_cast hn1
  have hR0 : 0 < R := by linarith
  -- the profile, the cutoff and their derivatives
  set f₀ : ℝ → ℝ := fun ξ => A * Real.exp (-a * ξ ^ 2) * Real.cos (c * ξ) with hf₀
  set f₁ : ℝ → ℝ := fun ξ => A * Real.exp (-a * ξ ^ 2)
    * (-2 * a * ξ * Real.cos (c * ξ) - c * Real.sin (c * ξ)) with hf₁
  set f₂ : ℝ → ℝ := fun ξ => A * Real.exp (-a * ξ ^ 2)
    * ((4 * a ^ 2 * ξ ^ 2 - 2 * a - c ^ 2) * Real.cos (c * ξ)
      + 4 * a * c * ξ * Real.sin (c * ξ)) with hf₂
  set tt : ℝ → ℝ := fun ξ => 4 - (ξ / R) ^ 2 with htt
  set χ : ℝ → ℝ := fun ξ => Real.smoothTransition (tt ξ) with hχ
  set χ₁ : ℝ → ℝ := fun ξ => D1 (tt ξ) * (-2 * ξ / R ^ 2) with hχ₁
  set χ₂ : ℝ → ℝ := fun ξ => D2 (tt ξ) * (-2 * ξ / R ^ 2) ^ 2 + D1 (tt ξ) * (-2 / R ^ 2)
    with hχ₂
  have hdE : ∀ ξ, HasDerivAt (fun x : ℝ => Real.exp (-a * x ^ 2))
      (Real.exp (-a * ξ ^ 2) * (-2 * a * ξ)) ξ := fun ξ => by
    have := ((hasDerivAt_pow 2 ξ).const_mul (-a)).exp
    convert this using 1; push_cast; ring
  have hdcos : ∀ ξ, HasDerivAt (fun x : ℝ => Real.cos (c * x)) (-Real.sin (c * ξ) * c) ξ :=
    fun ξ => by
      have := (Real.hasDerivAt_cos (c * ξ)).comp ξ ((hasDerivAt_id ξ).const_mul c)
      convert this using 1; simp
  have hdsin : ∀ ξ, HasDerivAt (fun x : ℝ => Real.sin (c * x)) (Real.cos (c * ξ) * c) ξ :=
    fun ξ => by
      have := (Real.hasDerivAt_sin (c * ξ)).comp ξ ((hasDerivAt_id ξ).const_mul c)
      convert this using 1; simp
  have hd₀ : ∀ ξ, HasDerivAt f₀ (f₁ ξ) ξ := fun ξ => by
    have := ((hdE ξ).const_mul A).mul (hdcos ξ)
    convert this using 1; simp only [hf₁]; ring
  have hd₁ : ∀ ξ, HasDerivAt f₁ (f₂ ξ) ξ := fun ξ => by
    have hin : HasDerivAt (fun x : ℝ => -2 * a * x * Real.cos (c * x) - c * Real.sin (c * x))
        (-2 * a * Real.cos (c * ξ) + -2 * a * ξ * (-Real.sin (c * ξ) * c)
          - c * (Real.cos (c * ξ) * c)) ξ := by
      have h1 := (((hasDerivAt_id ξ).const_mul (-2 * a)).mul (hdcos ξ))
      have h2 := (hdsin ξ).const_mul c
      convert h1.sub h2 using 1
      simp
    have := ((hdE ξ).const_mul A).mul hin
    convert this using 1; simp only [hf₂]; ring
  have hdt : ∀ ξ, HasDerivAt tt (-2 * ξ / R ^ 2) ξ := fun ξ => by
    have e : tt = fun x => 4 - x ^ 2 / R ^ 2 := by funext x; simp only [htt, div_pow]
    rw [e]
    refine (((hasDerivAt_pow 2 ξ).div_const (R ^ 2)).const_sub 4).congr_deriv ?_
    simp only [Nat.cast_ofNat]
    ring
  have hdχ : ∀ ξ, HasDerivAt χ (χ₁ ξ) ξ := fun ξ => (hD1 (tt ξ)).comp ξ (hdt ξ)
  have hdχ₁ : ∀ ξ, HasDerivAt χ₁ (χ₂ ξ) ξ := fun ξ => by
    have h1 := ((hD2 (tt ξ)).comp ξ (hdt ξ)).mul ((hasDerivAt_id ξ).const_mul (-2) |>.div_const (R ^ 2))
    have e : χ₁ = (D1 ∘ tt) * fun x => -2 * id x / R ^ 2 := by
      funext x; simp only [hχ₁, Function.comp, Pi.mul_apply, id]
    rw [e]
    refine h1.congr_deriv ?_
    simp only [hχ₂, Function.comp, id]
    ring
  -- the tail `φ = f₀ (1 − χ)` and its derivatives
  set φ : ℝ → ℝ := fun ξ => f₀ ξ * (1 - χ ξ) with hφ
  set φ1 : ℝ → ℝ := fun ξ => f₁ ξ * (1 - χ ξ) - f₀ ξ * χ₁ ξ with hφ1
  set φ2 : ℝ → ℝ := fun ξ => f₂ ξ * (1 - χ ξ) - 2 * (f₁ ξ * χ₁ ξ) - f₀ ξ * χ₂ ξ with hφ2
  have hdφ : ∀ ξ, HasDerivAt φ (φ1 ξ) ξ := fun ξ => by
    have := (hd₀ ξ).mul ((hdχ ξ).const_sub 1)
    convert this using 1; simp only [hφ1]; ring
  have hdφ1 : ∀ ξ, HasDerivAt φ1 (φ2 ξ) ξ := fun ξ => by
    have := ((hd₁ ξ).mul ((hdχ ξ).const_sub 1)).sub ((hd₀ ξ).mul (hdχ₁ ξ))
    convert this using 1; simp only [hφ2]; ring
  have hcφ2 : Continuous φ2 := by
    have hcD1 : Continuous D1 := continuous_iff_continuousAt.mpr fun t => (hD2 t).continuousAt
    simp only [hφ2, hf₀, hf₁, hf₂, hχ, hχ₁, hχ₂, htt]
    have := Real.smoothTransition.continuous
    fun_prop
  -- inside `|ξ| < R` everything vanishes
  have hin : ∀ ξ, |ξ| < R → φ ξ = 0 ∧ φ1 ξ = 0 ∧ φ2 ξ = 0 := by
    intro ξ hξ
    have ht : 1 < tt ξ := by
      simp only [htt]
      have : (ξ / R) ^ 2 < 1 := by
        rw [div_pow, div_lt_one (by positivity), ← sq_abs ξ]
        exact pow_lt_pow_left₀ hξ (abs_nonneg _) (by norm_num)
      linarith
    have h1 : χ ξ = 1 := Real.smoothTransition.one_of_one_le ht.le
    obtain ⟨e1, e2⟩ := hD0 (tt ξ) (Or.inr ht)
    simp only [hφ, hφ1, hφ2, hχ₁, hχ₂, h1, e1, e2]
    refine ⟨by ring, by ring, by ring⟩
  -- the bounds of the cutoff
  have hχb : ∀ ξ, |1 - χ ξ| ≤ 1 := fun ξ => by
    have := Real.smoothTransition.nonneg (tt ξ)
    have := Real.smoothTransition.le_one (tt ξ)
    rw [abs_le]; constructor <;> simp only [hχ] <;> linarith
  have hχ₁b : ∀ ξ, |χ₁ ξ| ≤ 4 * M := fun ξ => by
    by_cases hξ : |ξ| ≤ 2 * R
    · simp only [hχ₁]
      rw [abs_mul]
      have h1 := (hMb (tt ξ)).1
      have h2 : |-2 * ξ / R ^ 2| ≤ 4 := by
        rw [abs_div, abs_mul, abs_neg, abs_two, abs_of_pos (by positivity : (0 : ℝ) < R ^ 2),
          div_le_iff₀ (by positivity)]
        nlinarith
      calc |D1 (tt ξ)| * |-2 * ξ / R ^ 2| ≤ M * 4 :=
            mul_le_mul h1 h2 (abs_nonneg _) hM0
        _ = 4 * M := by ring
    · have ht : tt ξ < 0 := by
        simp only [htt]
        have : 4 < (ξ / R) ^ 2 := by
          rw [div_pow, lt_div_iff₀ (by positivity), ← sq_abs ξ]
          nlinarith
        linarith
      simp only [hχ₁, (hD0 (tt ξ) (Or.inl ht)).1, zero_mul, abs_zero]
      positivity
  have hχ₂b : ∀ ξ, |χ₂ ξ| ≤ 18 * M := fun ξ => by
    by_cases hξ : |ξ| ≤ 2 * R
    · simp only [hχ₂]
      have h1 := (hMb (tt ξ)).1
      have h2 := (hMb (tt ξ)).2
      have h3 : (-2 * ξ / R ^ 2) ^ 2 ≤ 16 := by
        have : |-2 * ξ / R ^ 2| ≤ 4 := by
          rw [abs_div, abs_mul, abs_neg, abs_two, abs_of_pos (by positivity : (0 : ℝ) < R ^ 2),
            div_le_iff₀ (by positivity)]
          nlinarith
        rw [← sq_abs]; nlinarith [abs_nonneg (-2 * ξ / R ^ 2)]
      have h4 : |-2 / R ^ 2| ≤ 2 := by
        rw [abs_div, abs_neg, abs_two, abs_of_pos (by positivity : (0 : ℝ) < R ^ 2),
          div_le_iff₀ (by positivity)]
        nlinarith
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_sq]
      have := mul_le_mul h2 h3 (sq_nonneg _) hM0
      have := mul_le_mul h1 h4 (abs_nonneg _) hM0
      linarith
    · have ht : tt ξ < 0 := by
        simp only [htt]
        have : 4 < (ξ / R) ^ 2 := by
          rw [div_pow, lt_div_iff₀ (by positivity), ← sq_abs ξ]
          nlinarith
        linarith
      obtain ⟨e1, e2⟩ := hD0 (tt ξ) (Or.inl ht)
      simp only [hχ₂, e1, e2, zero_mul, add_zero, abs_zero]
      positivity
  -- the bounds of the profile
  set P : ℝ → ℝ := fun ξ => A * Real.exp (-a * ξ ^ 2) * (1 + |ξ|) ^ 2 with hP
  have hP0 : ∀ ξ, 0 ≤ P ξ := fun ξ => by simp only [hP]; positivity
  have hP1 : ∀ ξ, A * Real.exp (-a * ξ ^ 2) ≤ P ξ := fun ξ => by
    simp only [hP]
    have : 1 ≤ (1 + |ξ|) ^ 2 := one_le_pow₀ (by linarith [abs_nonneg ξ])
    exact le_mul_of_one_le_right (by positivity) this
  have hf₀b : ∀ ξ, |f₀ ξ| ≤ K * P ξ := fun ξ => by
    simp only [hf₀]
    rw [abs_mul, abs_mul, abs_of_nonneg hA, abs_of_pos (Real.exp_pos _)]
    have := Real.abs_cos_le_one (c * ξ)
    calc A * Real.exp (-a * ξ ^ 2) * |Real.cos (c * ξ)| ≤ A * Real.exp (-a * ξ ^ 2) * 1 :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ ≤ P ξ := by rw [mul_one]; exact hP1 ξ
      _ ≤ K * P ξ := le_mul_of_one_le_left (hP0 ξ) hK1
  have hpoly : ∀ ξ : ℝ, ∀ u : ℝ, 0 ≤ u → u ≤ K * (1 + |ξ|) ^ 2 →
      A * Real.exp (-a * ξ ^ 2) * u ≤ K * P ξ := fun ξ u hu h => by
    simp only [hP]
    calc A * Real.exp (-a * ξ ^ 2) * u ≤ A * Real.exp (-a * ξ ^ 2) * (K * (1 + |ξ|) ^ 2) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = K * (A * Real.exp (-a * ξ ^ 2) * (1 + |ξ|) ^ 2) := by ring
  have hf₁b : ∀ ξ, |f₁ ξ| ≤ K * P ξ := fun ξ => by
    simp only [hf₁]
    rw [abs_mul, abs_mul, abs_of_nonneg hA, abs_of_pos (Real.exp_pos _)]
    apply hpoly ξ _ (abs_nonneg _)
    have h1 := Real.abs_cos_le_one (c * ξ)
    have h2 := Real.abs_sin_le_one (c * ξ)
    have h1' : |ξ * Real.cos (c * ξ)| ≤ |ξ| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) h1
    have h2' : |c * Real.sin (c * ξ)| ≤ |c| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) h2
    have e : |-2 * a * ξ * Real.cos (c * ξ) - c * Real.sin (c * ξ)| ≤ 2 * a * |ξ| + |c| := by
      calc |-2 * a * ξ * Real.cos (c * ξ) - c * Real.sin (c * ξ)|
          ≤ |-2 * a * ξ * Real.cos (c * ξ)| + |c * Real.sin (c * ξ)| := abs_sub _ _
        _ = 2 * a * |ξ * Real.cos (c * ξ)| + |c * Real.sin (c * ξ)| := by
            rw [show -2 * a * ξ * Real.cos (c * ξ) = (-2 * a) * (ξ * Real.cos (c * ξ)) by ring,
              abs_mul, abs_of_neg (by linarith : -2 * a < 0)]
            ring
        _ ≤ 2 * a * |ξ| + |c| := by nlinarith
    refine e.trans ?_
    rw [hK]
    have hx1 : |ξ| ≤ (1 + |ξ|) ^ 2 := by nlinarith [abs_nonneg ξ]
    have hx0 : 1 ≤ (1 + |ξ|) ^ 2 := by nlinarith [abs_nonneg ξ]
    have t1 := mul_le_mul_of_nonneg_left hx1 (by positivity : (0 : ℝ) ≤ 2 * a)
    have t2 := mul_le_mul_of_nonneg_left hx0 (abs_nonneg c)
    have t3 : 0 ≤ (1 + 4 * a ^ 2 + c ^ 2 + 4 * a * |c|) * (1 + |ξ|) ^ 2 := by positivity
    nlinarith [t1, t2, t3]
  have hf₂b : ∀ ξ, |f₂ ξ| ≤ K * P ξ := fun ξ => by
    simp only [hf₂]
    rw [abs_mul, abs_mul, abs_of_nonneg hA, abs_of_pos (Real.exp_pos _)]
    apply hpoly ξ _ (abs_nonneg _)
    have h1 := Real.abs_cos_le_one (c * ξ)
    have h2 := Real.abs_sin_le_one (c * ξ)
    have e : |(4 * a ^ 2 * ξ ^ 2 - 2 * a - c ^ 2) * Real.cos (c * ξ)
        + 4 * a * c * ξ * Real.sin (c * ξ)| ≤ 4 * a ^ 2 * ξ ^ 2 + 2 * a + c ^ 2
          + 4 * a * |c| * |ξ| := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_mul, abs_mul]
      have h3 : |4 * a ^ 2 * ξ ^ 2 - 2 * a - c ^ 2| ≤ 4 * a ^ 2 * ξ ^ 2 + 2 * a + c ^ 2 := by
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg (a * ξ), sq_nonneg c]
      have h4 : |4 * a| = 4 * a := abs_of_pos (by positivity)
      rw [h4]
      have h5 := mul_le_mul h3 h1 (abs_nonneg _) (by positivity)
      have h6 : 4 * a * |c| * |ξ| * |Real.sin (c * ξ)| ≤ 4 * a * |c| * |ξ| :=
        mul_le_of_le_one_right (by positivity) h2
      linarith
    refine e.trans ?_
    rw [hK]
    have hx2 : ξ ^ 2 ≤ (1 + |ξ|) ^ 2 := by rw [← sq_abs ξ]; nlinarith [abs_nonneg ξ]
    have hx1 : |ξ| ≤ (1 + |ξ|) ^ 2 := by nlinarith [abs_nonneg ξ]
    have hx0 : 1 ≤ (1 + |ξ|) ^ 2 := by nlinarith [abs_nonneg ξ]
    have ha2 : 0 ≤ 4 * a * |c| := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hx2 (by positivity : (0 : ℝ) ≤ 4 * a ^ 2),
      mul_le_mul_of_nonneg_left hx1 ha2, mul_le_mul_of_nonneg_left hx0 (by positivity : (0 : ℝ) ≤ 2 * a + c ^ 2),
      mul_le_mul_of_nonneg_left hx0 (by positivity : (0 : ℝ) ≤ 1 + |c|), abs_nonneg c]
  -- the weighted bounds by `q n`
  have hweight : ∀ ξ, R ≤ |ξ| → ∀ u : ℝ, |u| ≤ K * (1 + 26 * M) * P ξ →
      |u| * Real.exp (|ξ| / 2) ≤ q n ξ := by
    intro ξ hξ u hu
    simp only [hq]
    rw [Set.indicator_of_mem (by simpa [hR] using hξ)]
    simp only [hbnd, hK₀]
    have hab := gauss_absorb a ξ ha
    have hK2 : 0 ≤ K * (1 + 26 * M) := by have : 0 ≤ K := by linarith
                                          positivity
    calc |u| * Real.exp (|ξ| / 2) ≤ K * (1 + 26 * M) * P ξ * Real.exp (|ξ| / 2) :=
          mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le
      _ = A * (K * (1 + 26 * M)) * ((1 + |ξ|) ^ 2 * Real.exp (-a * ξ ^ 2) * Real.exp (|ξ| / 2)) := by
          simp only [hP]; ring
      _ ≤ A * (K * (1 + 26 * M)) * (Real.exp (3 / a) * Real.exp (-(a / 4) * ξ ^ 2)) :=
          mul_le_mul_of_nonneg_left hab (by positivity)
      _ = A * (K * (1 + 26 * M)) * Real.exp (3 / a) * Real.exp (-(a / 4) * ξ ^ 2) := by ring
  have hq0 : ∀ ξ, 0 ≤ q n ξ := fun ξ => by
    simp only [hq]
    exact Set.indicator_nonneg (fun ξ _ => by simp only [hbnd]; positivity) ξ
  have hKP : ∀ ξ, 0 ≤ K * P ξ := fun ξ => mul_nonneg (by linarith) (hP0 ξ)
  have hb : ∀ (u : ℝ → ℝ), (∀ ξ, |ξ| < R → u ξ = 0) →
      (∀ ξ, |u ξ| ≤ K * (1 + 26 * M) * P ξ) → ∀ ξ, |u ξ| * Real.exp (|ξ| / 2) ≤ q n ξ := by
    intro u hu0 hub ξ
    by_cases hξ : R ≤ |ξ|
    · exact hweight ξ hξ (u ξ) (hub ξ)
    · rw [hu0 ξ (lt_of_not_ge hξ), abs_zero, zero_mul]; exact hq0 ξ
  have hb0 := hb φ (fun ξ h => (hin ξ h).1) (fun ξ => by
    simp only [hφ]; rw [abs_mul]
    calc |f₀ ξ| * |1 - χ ξ| ≤ K * P ξ * 1 :=
          mul_le_mul (hf₀b ξ) (hχb ξ) (abs_nonneg _) (hKP ξ)
      _ ≤ K * (1 + 26 * M) * P ξ := by nlinarith [hKP ξ, mul_nonneg (hKP ξ) hM0])
  have hb1 := hb φ1 (fun ξ h => (hin ξ h).2.1) (fun ξ => by
    have h1 := mul_le_mul (hf₁b ξ) (hχb ξ) (abs_nonneg _) (hKP ξ)
    have h2 := mul_le_mul (hf₀b ξ) (hχ₁b ξ) (abs_nonneg _) (hKP ξ)
    calc |φ1 ξ| ≤ |f₁ ξ * (1 - χ ξ)| + |f₀ ξ * χ₁ ξ| := abs_sub _ _
      _ = |f₁ ξ| * |1 - χ ξ| + |f₀ ξ| * |χ₁ ξ| := by simp only [abs_mul]
      _ ≤ K * P ξ * 1 + K * P ξ * (4 * M) := add_le_add h1 h2
      _ ≤ K * (1 + 26 * M) * P ξ := by nlinarith [mul_nonneg (hKP ξ) hM0])
  have hb2 := hb φ2 (fun ξ h => (hin ξ h).2.2) (fun ξ => by
    have h1 := mul_le_mul (hf₂b ξ) (hχb ξ) (abs_nonneg _) (hKP ξ)
    have h2 := mul_le_mul (hf₁b ξ) (hχ₁b ξ) (abs_nonneg _) (hKP ξ)
    have h3 := mul_le_mul (hf₀b ξ) (hχ₂b ξ) (abs_nonneg _) (hKP ξ)
    calc |φ2 ξ| ≤ |f₂ ξ * (1 - χ ξ) - 2 * (f₁ ξ * χ₁ ξ)| + |f₀ ξ * χ₂ ξ| := abs_sub _ _
      _ ≤ (|f₂ ξ * (1 - χ ξ)| + |2 * (f₁ ξ * χ₁ ξ)|) + |f₀ ξ * χ₂ ξ| :=
          add_le_add_left (abs_sub _ _) _
      _ = |f₂ ξ| * |1 - χ ξ| + 2 * (|f₁ ξ| * |χ₁ ξ|) + |f₀ ξ| * |χ₂ ξ| := by
          simp only [abs_mul, abs_two]
      _ ≤ K * P ξ * 1 + 2 * (K * P ξ * (4 * M)) + K * P ξ * (18 * M) := by linarith
      _ = K * (1 + 26 * M) * P ξ := by ring)
  -- the truncated profile
  refine ⟨fun ξ => f₀ ξ * χ ξ, fun m => ?_, ?_, fun ξ => ?_, fun z hz => ?_⟩
  · have h1 : ContDiff ℝ m f₀ := by simp only [hf₀]; fun_prop
    have h2 : ContDiff ℝ m χ := by
      simp only [hχ, htt]
      exact ((Real.smoothTransition.contDiff (n := ⊤)).of_le (by exact_mod_cast (le_top : (m : ℕ∞) ≤ ⊤))).comp (by fun_prop)
    exact h1.mul h2
  · refine HasCompactSupport.intro (isCompact_Icc (a := -(2 * R)) (b := 2 * R)) fun ξ hξ => ?_
    have h : 2 * R < |ξ| := by
      simp only [Set.mem_Icc, not_and_or, not_le] at hξ
      rcases hξ with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    have ht : tt ξ ≤ 0 := by
      simp only [htt]
      have : 4 < (ξ / R) ^ 2 := by
        rw [div_pow, lt_div_iff₀ (by positivity), ← sq_abs ξ]
        nlinarith
      linarith
    simp only [hχ, Real.smoothTransition.zero_of_nonpos ht, mul_zero]
  · simp only [hf₀, hχ, htt, neg_sq, mul_neg, Real.cos_neg, neg_div]
  · -- `PW f − PW f₀ = −PW φ`
    have hint : ∀ u : ℝ → ℝ, Continuous u → (∀ ξ, |u ξ| ≤ A * Real.exp (-a * ξ ^ 2)) →
        Integrable (fun ξ : ℝ => (u ξ : ℂ) * Complex.exp (I * z * ξ)) := by
      intro u hu hub
      refine (((integrable_exp_neg_mul_sq (show 0 < a / 4 by positivity)).const_mul
        (A * Real.exp (3 / a)))).mono' (by fun_prop) (Eventually.of_forall fun ξ => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h1 := norm_cexp_I_mul_le z hz ξ
      have h2 := gauss_absorb a ξ ha
      have h3 : Real.exp (-a * ξ ^ 2) * Real.exp (|ξ| / 2)
          ≤ (1 + |ξ|) ^ 2 * Real.exp (-a * ξ ^ 2) * Real.exp (|ξ| / 2) := by
        have : 1 ≤ (1 + |ξ|) ^ 2 := one_le_pow₀ (by linarith [abs_nonneg ξ])
        nlinarith [Real.exp_pos (-a * ξ ^ 2), Real.exp_pos (|ξ| / 2),
          mul_pos (Real.exp_pos (-a * ξ ^ 2)) (Real.exp_pos (|ξ| / 2))]
      calc |u ξ| * ‖Complex.exp (I * z * ξ)‖ ≤ A * Real.exp (-a * ξ ^ 2) * Real.exp (|ξ| / 2) :=
            mul_le_mul (hub ξ) h1 (norm_nonneg _) (by positivity)
        _ ≤ A * (Real.exp (3 / a) * Real.exp (-(a / 4) * ξ ^ 2)) := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (h3.trans h2) hA
        _ = A * Real.exp (3 / a) * Real.exp (-(a / 4) * ξ ^ 2) := by ring
    have hcf₀ : Continuous f₀ := by simp only [hf₀]; fun_prop
    have hcχ : Continuous χ := by
      simp only [hχ, htt]; exact Real.smoothTransition.continuous.comp (by fun_prop)
    have hAb : ∀ ξ, |f₀ ξ| ≤ A * Real.exp (-a * ξ ^ 2) := fun ξ => by
      simp only [hf₀]
      rw [abs_mul, abs_mul, abs_of_nonneg hA, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
    have i1 := hint (fun ξ => f₀ ξ * χ ξ) (hcf₀.mul hcχ) (fun ξ => by
      rw [abs_mul]
      have : |χ ξ| ≤ 1 := by
        rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
        exact Real.smoothTransition.le_one _
      exact (mul_le_of_le_one_right (abs_nonneg _) this).trans (hAb ξ))
    have i2 := hint f₀ hcf₀ hAb
    have hdiff : PW (fun ξ => ((f₀ ξ * χ ξ : ℝ) : ℂ)) z - PW (fun ξ => (f₀ ξ : ℂ)) z
        = -PW (fun ξ => (φ ξ : ℂ)) z := by
      unfold PW
      rw [← integral_sub i1 i2, ← integral_neg]
      congr 1; funext ξ
      simp only [hφ]; push_cast; ring
    have hdec := PW_decay2 φ φ1 φ2 (q n) hdφ hdφ1 hcφ2 (hqi n) hb0 hb1 hb2 z hz
    rw [show (fun ξ => ((A * Real.exp (-a * ξ ^ 2) * Real.cos (c * ξ) : ℝ) : ℂ))
      = fun ξ => (f₀ ξ : ℂ) from rfl, hdiff, norm_neg]
    linarith

/-- **Theorem 4.2.b, consequence used by the paper (Corollary D′ without Weil's criterion).**
Under the counting bound `ZeroCount` (step (a) of the paper), positivity of the smoothed density on the
translates of ONE Gaussian implies the Riemann hypothesis. Proof: a zero off the
line makes an even wheel of some width `s` negative (`exists_wheel_neg`, Theorem R); its
spectral density, truncated smoothly (`truncation`), is approximated at the width `S` by
Lemma T.2 (`approximation`), with the weight `(1 + |z|)²`; the smoothed density moves by at most
`ε (2C + ε) Σ_ρ (1 + |γ_ρ|)^{−4}` (`Q_le_of_close`). -/
theorem rh_of_translates_of_count (Z : Spectrum ι) (hN : ZeroCount Z) (S : ℝ) (hS : 0 < S)
    (hpos : ∀ (cs : Finset ℝ) (a : ℝ → ℝ), 0 ≤ Q Z.γ (transl S cs a)) :
    RiemannHypothesis := by
  refine RH_of_pure Z fun i₀ => ?_
  by_contra hy
  have hya : 0 < |(Z.γ i₀).im| := abs_pos.mpr hy
  -- the negative wheel (Theorem R)
  obtain ⟨c, -, s, hs, hQ⟩ := exists_wheel_neg Z (re_ne_zero Z) (Z.γ i₀).re
    ((Z.γ i₀).re + |(Z.γ i₀).im|) (by linarith) i₀ (fun c hc => by
      obtain ⟨h1, h2⟩ := hc
      have : ((Z.γ i₀).re - c) ^ 2 < |(Z.γ i₀).im| ^ 2 := by nlinarith
      rwa [sq_abs] at this)
  -- the weights `u_ρ = (1 + |γ_ρ|)^{−2}`
  set u : ι → ℝ := fun i => ((1 + ‖Z.γ i‖) ^ 2)⁻¹ with hu
  have hu0 : ∀ i, 0 ≤ u i := fun i => by simp only [hu]; positivity
  have hus : Summable (fun i => u i ^ 2) := by
    refine Summable.of_nonneg_of_le (fun i => sq_nonneg _) (fun i => ?_) hN
    have e : u i ^ 2 = (((1 + ‖Z.γ i‖) ^ 2) ^ 2)⁻¹ := by simp only [hu, inv_pow]
    rw [e]
    apply inv_anti₀ (by positivity)
    have : 1 + ‖Z.γ i‖ ^ 2 ≤ (1 + ‖Z.γ i‖) ^ 2 := by nlinarith [norm_nonneg (Z.γ i)]
    calc (1 + ‖Z.γ i‖ ^ 2) ^ 2 ≤ ((1 + ‖Z.γ i‖) ^ 2) ^ 2 :=
          pow_le_pow_left₀ (by positivity) this 2
      _ = ((1 + ‖Z.γ i‖) ^ 2) ^ 2 := rfl
  set W := ∑' i, u i ^ 2 with hW
  have hW0 : 0 ≤ W := tsum_nonneg fun i => sq_nonneg _
  have hstrip : ∀ i, |(Z.γ i).im| ≤ 1 / 2 := fun i => (Z.strip i).le
  have hpow : ∀ i, 0 < (1 + ‖Z.γ i‖) ^ 2 := fun i => by positivity
  -- decay of the wheel on the zeros
  obtain ⟨C, hC0, hC⟩ := wheel_decay s c hs
  have hFu : ∀ i, ‖F s c (Z.γ i)‖ ≤ C * u i := fun i => by
    simp only [hu]
    rw [← div_eq_mul_inv, le_div_iff₀ (hpow i), mul_comm]
    exact hC _ (hstrip i)
  -- the tolerance
  set δ := -Q Z.γ (F s c) with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  set ε := min 1 (δ / (2 * (2 * C + 1) * (W + 1))) with hε
  have hε0 : 0 < ε := lt_min one_pos (by positivity)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεδ : ε * (2 * C + ε) * W < δ := by
    have h1 : ε ≤ δ / (2 * (2 * C + 1) * (W + 1)) := min_le_right _ _
    have h2 : ε * (2 * C + 1) * (W + 1) ≤ δ / 2 := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (2 * C + 1) * (W + 1))] at h1
      nlinarith
    have h3 : ε * (2 * C + ε) * W ≤ ε * (2 * C + 1) * (W + 1) := by
      have : 2 * C + ε ≤ 2 * C + 1 := by linarith
      have h4 : ε * (2 * C + ε) ≤ ε * (2 * C + 1) := mul_le_mul_of_nonneg_left this hε0.le
      calc ε * (2 * C + ε) * W ≤ ε * (2 * C + 1) * W := mul_le_mul_of_nonneg_right h4 hW0
        _ ≤ ε * (2 * C + 1) * (W + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  -- the truncated density, then Lemma T.2 at the width `S`
  obtain ⟨f, hfs, hfc, hfe, hfa⟩ := truncation (2 * (s / Real.sqrt (2 * Real.pi))) (s ^ 2 / 2) c
    (by positivity) (by positivity) (ε / 2) (by positivity)
  obtain ⟨cs, a, happ⟩ := approximation S hS f hfs hfc hfe (ε / 2) (by positivity)
  have hPW0 : ∀ z, PW (fun ξ => ((2 * (s / Real.sqrt (2 * Real.pi)) * Real.exp (-(s ^ 2 / 2) * ξ ^ 2)
      * Real.cos (c * ξ) : ℝ) : ℂ)) z = F s c z := fun z => PW_wheelDensity s c hs z
  have hclose : ∀ i, ‖comb S cs a (Z.γ i) - F s c (Z.γ i)‖ ≤ ε * u i := fun i => by
    have h1 := happ (Z.γ i) (hstrip i)
    have h2 := hfa (Z.γ i) (hstrip i)
    rw [hPW0] at h2
    have h3 : (1 + ‖Z.γ i‖) ^ 2 * ‖comb S cs a (Z.γ i) - F s c (Z.γ i)‖ ≤ ε := by
      have := norm_sub_le_norm_sub_add_norm_sub (comb S cs a (Z.γ i))
        (PW (fun ξ => (f ξ : ℂ)) (Z.γ i)) (F s c (Z.γ i))
      have h4 := mul_le_mul_of_nonneg_left this (hpow i).le
      rw [mul_add] at h4
      linarith
    simp only [hu]
    rw [← div_eq_mul_inv, le_div_iff₀ (hpow i), mul_comm]
    exact h3
  -- the smoothed density of the combination is negative
  have hQc := Q_le_of_close Z.γ (F s c) (comb S cs a) u hu0 hus C ε hε0.le hFu hclose
  have hneg : Q Z.γ (comb S cs a) < 0 := by
    rw [← hW] at hQc
    have : Q Z.γ (F s c) = -δ := by rw [hδ]; ring
    linarith
  obtain ⟨cs', a', heq⟩ := comb_eq_transl S cs a
  rw [heq] at hneg
  exact absurd (hpos cs' a') (not_le.mpr hneg)

/-- **Corollary D′ without Weil's criterion, unconditional**: positivity of the smoothed density
on the translates of ONE Gaussian implies the Riemann hypothesis (`ZeroCount` is `zeroCount`). -/
theorem rh_of_translates_density (Z : Spectrum ι) (S : ℝ) (hS : 0 < S)
    (hpos : ∀ (cs : Finset ℝ) (a : ℝ → ℝ), 0 ≤ Q Z.γ (transl S cs a)) : RiemannHypothesis :=
  rh_of_translates_of_count Z (zeroCount Z) S hS hpos

/-- The Emergence Conjecture at one width implies RH (Corollary D′). -/
theorem rh_of_emergenceConjecture (Z : Spectrum ι) (S : ℝ) (hS : 0 < S)
    (h : EmergenceConjecture Z.γ S) : RiemannHypothesis :=
  rh_of_translates_density Z S hS h

/-- **Rigidity ±1, the bound** (Theorem 4.2.a: the spectrum lies in `[−1, 1]`):
`|Q(G)| ≤ ‖ΦG‖² = Σ_ρ |G(γ_ρ)|²`, since `M` is unitary. -/
theorem form_abs_le (γ : ι → ℂ) (G : ℂ → ℂ) (hs : Summable (fun i => ‖G (γ i)‖ ^ 2)) :
    |Q γ G| ≤ ∑' i, ‖G (γ i)‖ ^ 2 := by
  have hb : ∀ i, ‖(G (γ i) ^ 2).re‖ ≤ ‖G (γ i)‖ ^ 2 := fun i => by
    rw [Real.norm_eq_abs, ← norm_pow]; exact Complex.abs_re_le_norm _
  have hsum : Summable (fun i => (G (γ i) ^ 2).re) := Summable.of_norm_bounded hs hb
  unfold Q
  rw [← Real.norm_eq_abs]
  exact tsum_of_norm_bounded hs.hasSum hb

/-- **Rigidity ±1, the value `+1` under RH** (Theorem 4.2.b): on the line every zero counts for
one, `Q(G) = ‖ΦG‖²` for every real combination of translates. -/
theorem form_eq_of_pure (γ : ι → ℂ) (h : Pure γ) (S : ℝ) (cs : Finset ℝ) (a : ℝ → ℝ) :
    Q γ (transl S cs a) = ∑' i, ‖transl S cs a (γ i)‖ ^ 2 := by
  have hreal : ∀ i, transl S cs a (γ i)
      = ((∑ c ∈ cs, a c * Real.exp (-(((γ i).re - c) ^ 2) / (2 * S ^ 2)) : ℝ) : ℂ) := by
    intro i
    have hγ : γ i = ((γ i).re : ℂ) := by
      apply Complex.ext <;> simp [h i]
    unfold transl g
    rw [hγ]
    push_cast
    rfl
  unfold Q
  refine tsum_congr fun i => ?_
  rw [hreal i, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs,
    sq_abs]

/-! ## Theorem 4.2.b: the value −1 off the line (under `ZeroCount`) -/

lemma norm_g_eq (S : ℝ) (w : ℂ) :
    ‖g S w‖ = Real.exp ((w.im ^ 2 - w.re ^ 2) / (2 * S ^ 2)) := by
  rw [g, Complex.norm_exp]
  congr 1
  have e : -(w ^ 2) / (2 * (S : ℂ) ^ 2) = ((-(1 / (2 * S ^ 2)) : ℝ) : ℂ) * w ^ 2 := by
    push_cast; ring
  rw [e, Complex.re_ofReal_mul]
  have hre : (w ^ 2).re = w.re ^ 2 - w.im ^ 2 := by simp [sq, Complex.mul_re]
  rw [hre]; ring

/-- `|F_{S,c}(γ)|² ≤ e^{ex_c/S²} + e^{ex_{−c}/S²} + 2 e^{(ex_0 − c²)/S²}`. -/
lemma normF_sq_le (γ : ι → ℂ) (S c : ℝ) (i : ι) :
    ‖F S c (γ i)‖ ^ 2 ≤ Real.exp (ex γ c i / S ^ 2) + Real.exp (ex γ (-c) i / S ^ 2)
      + 2 * Real.exp ((ex γ 0 i - c ^ 2) / S ^ 2) := by
  have hp : ‖g S (γ i - c)‖ = Real.exp (ex γ c i / (2 * S ^ 2)) := by
    rw [norm_g_eq]; congr 1
    simp only [Complex.sub_im, Complex.sub_re, Complex.ofReal_im, Complex.ofReal_re]
    unfold ex; ring
  have hq : ‖g S (γ i + c)‖ = Real.exp (ex γ (-c) i / (2 * S ^ 2)) := by
    rw [norm_g_eq]; congr 1
    simp only [Complex.add_im, Complex.add_re, Complex.ofReal_im, Complex.ofReal_re]
    unfold ex; ring
  have h1 : ‖F S c (γ i)‖ ≤ ‖g S (γ i - c)‖ + ‖g S (γ i + c)‖ := norm_add_le _ _
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  rw [hp, hq] at h2
  refine h2.trans (le_of_eq ?_)
  have hsq : ∀ a b : ℝ, (Real.exp a + Real.exp b) ^ 2
      = Real.exp (a + a) + Real.exp (b + b) + 2 * Real.exp (a + b) := by
    intro a b; rw [Real.exp_add, Real.exp_add, Real.exp_add]; ring
  rw [hsq]
  have e1 : ex γ c i / (2 * S ^ 2) + ex γ c i / (2 * S ^ 2) = ex γ c i / S ^ 2 := by ring
  have e2 : ex γ (-c) i / (2 * S ^ 2) + ex γ (-c) i / (2 * S ^ 2) = ex γ (-c) i / S ^ 2 := by
    ring
  have e3 : ex γ c i / (2 * S ^ 2) + ex γ (-c) i / (2 * S ^ 2) = (ex γ 0 i - c ^ 2) / S ^ 2 := by
    unfold ex; ring
  rw [e1, e2, e3]

/-- **Ratio `−1` for one even wheel.** Same hypotheses as `exists_wheel_neg`: for every
`ε ∈ (0, 1)` some even wheel `F_{S,c}` has `Q(F) < (−1 + ε) Σ_ρ |F(γ_ρ)|²`. -/
theorem exists_wheel_ratio (Z : Spectrum ι) (hx0 : ∀ i, (Z.γ i).re ≠ 0) (a b : ℝ) (hab : a < b)
    (i₀ : ι) (h₀ : ∀ c ∈ Set.Ioo a b, ((Z.γ i₀).re - c) ^ 2 < (Z.γ i₀).im ^ 2)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ c ∈ Set.Ioo a b, ∃ S > 0, Summable (fun i => ‖F S c (Z.γ i)‖ ^ 2) ∧
      Q Z.γ (F S c) < (-1 + ε) * ∑' i, ‖F S c (Z.γ i)‖ ^ 2 := by
  classical
  obtain ⟨c, hc, hc0, hxc, hgen⟩ := exists_generic Z a b hab
  have hpos : 0 < ex Z.γ c i₀ := by unfold ex; linarith [h₀ c hc]
  obtain ⟨m, hm, hmax⟩ := exists_max Z c i₀ hpos
  set M := ex Z.γ c m with hM
  set φ := 2 * ((Z.γ m).re - c) * (Z.γ m).im with hφdef
  have hy : (Z.γ m).im ≠ 0 := by
    intro h
    simp only [hM, ex, h] at hm
    nlinarith [sq_nonneg ((Z.γ m).re - c)]
  have hφ : φ ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero (sub_ne_zero.mpr (hxc m))) hy
  have hφa : 0 < |φ| := abs_pos.mpr hφ
  set u₀ := Real.pi / |φ| with hu₀
  have hu₀pos : 0 < u₀ := div_pos Real.pi_pos hφa
  set u : ℕ → ℝ := fun n => (2 * n + 1) * u₀ with hudef
  have hu_ge : ∀ n, u₀ ≤ u n := fun n => by
    simp only [hudef]
    nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hupos : ∀ n, 0 < u n := fun n => lt_of_lt_of_le hu₀pos (hu_ge n)
  have hutop : Filter.Tendsto u Filter.atTop Filter.atTop := by
    have h1 : Filter.Tendsto (fun n : ℕ => 2 * (n : ℝ) + 1) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right _ _
        (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)
    exact h1.atTop_mul_const hu₀pos
  have hcos : ∀ n, Real.cos (φ * u n) = -1 := by
    intro n
    rcases abs_cases φ with ⟨h, -⟩ | ⟨h, -⟩
    · have e : φ * u n = (2 * n + 1) * Real.pi := by
        simp only [hudef, hu₀]; rw [h]; field_simp
      rw [e, cos_odd_pi]
    · have e : φ * u n = -((2 * n + 1) * Real.pi) := by
        simp only [hudef, hu₀]; rw [h]; field_simp
      rw [e, Real.cos_neg, cos_odd_pi]
  have hJ : ∀ i, ex Z.γ c i = M → ∀ n,
      Real.cos (2 * ((Z.γ i).re - c) * (Z.γ i).im * u n) = -1 := by
    intro i hi n
    have hx : (Z.γ i).re = (Z.γ m).re := by
      by_contra hne; exact hgen i m hne hi
    have hy2 : (Z.γ i).im ^ 2 = (Z.γ m).im ^ 2 := by
      have := hi; simp only [hM, ex, hx] at this; linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy2 with h | h
    · rw [hx, h, ← hcos n]
    · have e : 2 * ((Z.γ m).re - c) * -(Z.γ m).im * u n = -(φ * u n) := by
        rw [hφdef]; ring
      rw [hx, h, e, Real.cos_neg, hcos n]
  have hneg : ∀ i, ex Z.γ (-c) i ≤ M ∧ (ex Z.γ (-c) i = M →
      ∀ n, Real.cos (2 * ((Z.γ i).re - -c) * (Z.γ i).im * u n) = -1) := by
    intro i
    obtain ⟨j, hj⟩ := Z.neg i
    have hre : (Z.γ j).re = -(Z.γ i).re := by rw [hj]; simp
    have him : (Z.γ j).im = -(Z.γ i).im := by rw [hj]; simp
    have hej : ex Z.γ c j = ex Z.γ (-c) i := by unfold ex; rw [hre, him]; ring
    refine ⟨hej ▸ hmax j, fun hi n => ?_⟩
    have h := hJ j (hej.trans hi) n
    rw [hre, him] at h
    rw [← h]; congr 1; ring
  have hcross : ∀ i, ex Z.γ 0 i - c ^ 2 < M := by
    intro i
    have h1 := hmax i
    have h2 := (hneg i).1
    have e1 : ex Z.γ c i = (ex Z.γ 0 i - c ^ 2) + 2 * ((Z.γ i).re * c) := by unfold ex; ring
    have e2 : ex Z.γ (-c) i = (ex Z.γ 0 i - c ^ 2) - 2 * ((Z.γ i).re * c) := by unfold ex; ring
    have hxc0 : (Z.γ i).re * c ≠ 0 := mul_ne_zero (hx0 i) hc0
    by_contra h
    push Not at h
    exact hxc0 (by linarith)
  set S : ℕ → ℝ := fun n => (Real.sqrt (u n))⁻¹ with hSdef
  have hSpos : ∀ n, 0 < S n := fun n => inv_pos.mpr (Real.sqrt_pos.mpr (hupos n))
  have hdiv : ∀ n (X : ℝ), X / S n ^ 2 = X * u n := by
    intro n X
    simp only [hSdef]
    rw [inv_pow, Real.sq_sqrt (hupos n).le, div_inv_eq_mul]
  set f : ℕ → ι → ℝ := fun n i => Real.exp (-M * u n) * ((F (S n) c (Z.γ i)) ^ 2).re
    with hfdef
  have hf : ∀ n i, f n i
      = Real.exp ((ex Z.γ c i - M) * u n) * Real.cos (2 * ((Z.γ i).re - c) * (Z.γ i).im * u n)
        + Real.exp ((ex Z.γ (-c) i - M) * u n)
          * Real.cos (2 * ((Z.γ i).re - -c) * (Z.γ i).im * u n)
        + 2 * (Real.exp ((ex Z.γ 0 i - c ^ 2 - M) * u n)
          * Real.cos (2 * ((Z.γ i).re - 0) * (Z.γ i).im * u n)) := by
    intro n i
    simp only [hfdef]
    rw [F_sq_re _ _ _ (hSpos n).ne', kterm_eq _ _ _ (hSpos n).ne', kterm_eq _ _ _ (hSpos n).ne',
      kterm_eq _ _ _ (hSpos n).ne']
    simp only [hdiv]
    have s1 : ∀ E, Real.exp ((E - M) * u n) = Real.exp (-M * u n) * Real.exp (E * u n) :=
      fun E => by rw [← Real.exp_add]; congr 1; ring
    have s2 : Real.exp ((ex Z.γ 0 i - c ^ 2 - M) * u n)
        = Real.exp (-M * u n) * (Real.exp (-(c ^ 2) * u n) * Real.exp (ex Z.γ 0 i * u n)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [s1, s1, s2]
    ring
  set A : ι → ℝ := fun i => if ex Z.γ c i = M then -1 else 0 with hAdef
  set B : ι → ℝ := fun i => if ex Z.γ (-c) i = M then -1 else 0 with hBdef
  have hlim : ∀ i, Filter.Tendsto (fun n => f n i) Filter.atTop (nhds (A i + B i)) := by
    intro i
    have : (fun n => f n i) = fun n =>
        Real.exp ((ex Z.γ c i - M) * u n) * Real.cos (2 * ((Z.γ i).re - c) * (Z.γ i).im * u n)
        + Real.exp ((ex Z.γ (-c) i - M) * u n)
          * Real.cos (2 * ((Z.γ i).re - -c) * (Z.γ i).im * u n)
        + 2 * (Real.exp ((ex Z.γ 0 i - c ^ 2 - M) * u n)
          * Real.cos (2 * ((Z.γ i).re - 0) * (Z.γ i).im * u n)) := funext (hf · i)
    rw [this]
    have t1 := tendsto_dom (hmax i) hutop (θ := fun n => 2 * ((Z.γ i).re - c) * (Z.γ i).im * u n)
      (fun h n => hJ i h n)
    have t2 := tendsto_dom (hneg i).1 hutop
      (θ := fun n => 2 * ((Z.γ i).re - -c) * (Z.γ i).im * u n) (fun h n => (hneg i).2 h n)
    have t3 := tendsto_dom (hcross i).le hutop
      (θ := fun n => 2 * ((Z.γ i).re - 0) * (Z.γ i).im * u n)
      (fun h => absurd h (hcross i).ne)
    rw [if_neg (hcross i).ne] at t3
    have h := (t1.add t2).add (t3.const_mul 2)
    rw [mul_zero, add_zero] at h
    exact h
  have hbound : ∀ n i, ‖f n i‖ ≤ Real.exp (u₀ / 4) *
      (Real.exp (-(((Z.γ i).re - c) ^ 2) * u₀) + Real.exp (-(((Z.γ i).re - -c) ^ 2) * u₀)
        + 2 * Real.exp (-(((Z.γ i).re - 0) ^ 2) * u₀)) := by
    intro n i
    have hs := abs_lt.mp (Z.strip i)
    have b1 := (exp_cos_le (hmax i) (hu_ge n)
      (θ := 2 * ((Z.γ i).re - c) * (Z.γ i).im * u n)).trans
      (exp_le_gauss hu₀pos (d := (Z.γ i).re - c) (by unfold ex; nlinarith))
    have b2 := (exp_cos_le (hneg i).1 (hu_ge n)
      (θ := 2 * ((Z.γ i).re - -c) * (Z.γ i).im * u n)).trans
      (exp_le_gauss hu₀pos (d := (Z.γ i).re - -c) (by have := (hneg i).1; unfold ex at this ⊢; nlinarith))
    have b3 := (exp_cos_le (hcross i).le (hu_ge n)
      (θ := 2 * ((Z.γ i).re - 0) * (Z.γ i).im * u n)).trans
      (exp_le_gauss hu₀pos (d := (Z.γ i).re - 0) (by unfold ex; nlinarith [sq_nonneg c]))
    rw [hf, Real.norm_eq_abs]
    refine (abs_add3_le _ _ _).trans ?_
    nlinarith [b1, b2, b3]
  have hsumb : Summable fun i => Real.exp (u₀ / 4) *
      (Real.exp (-(((Z.γ i).re - c) ^ 2) * u₀) + Real.exp (-(((Z.γ i).re - -c) ^ 2) * u₀)
        + 2 * Real.exp (-(((Z.γ i).re - 0) ^ 2) * u₀)) :=
    (((summable_gauss Z u₀ c hu₀pos).add (summable_gauss Z u₀ (-c) hu₀pos)).add
      ((summable_gauss Z u₀ 0 hu₀pos).mul_left 2)).mul_left _
  have hT := tendsto_tsum_of_dominated_convergence hsumb hlim
    (Filter.Eventually.of_forall (hbound ·))
  set s := (finite_ex_pos Z c).toFinset ∪ (finite_ex_pos Z (-c)).toFinset with hsdef
  have hmem : m ∈ s := Finset.mem_union_left _ (by simpa using hm)
  have hA0 : ∀ i, A i ≤ 0 := fun i => by simp only [hAdef]; split_ifs <;> norm_num
  have hB0 : ∀ i, B i ≤ 0 := fun i => by simp only [hBdef]; split_ifs <;> norm_num
  have hgsum : ∑' i, (A i + B i) < 0 := by
    rw [tsum_eq_sum (s := s) (fun i hi => by
      simp only [hsdef, Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_setOf_eq,
        not_or] at hi
      simp only [hAdef, hBdef]
      rw [if_neg, if_neg, add_zero]
      · intro h; rw [h] at hi; exact hi.2 hm
      · intro h; rw [h] at hi; exact hi.1 hm)]
    have hAm : A m = -1 := by simp only [hAdef]; exact if_pos hM.symm
    calc ∑ i ∈ s, (A i + B i) = (A m + B m) + ∑ i ∈ s.erase m, (A i + B i) :=
          (Finset.add_sum_erase _ _ hmem).symm
      _ ≤ (A m + B m) + 0 := by
          linarith [Finset.sum_nonpos (s := s.erase m) fun i _ => add_nonpos (hA0 i) (hB0 i)]
      _ < 0 := by rw [hAm]; linarith [hB0 m]
  -- the squared norms: the same asymptotics with `cos = −1` everywhere
  set w : ℕ → ι → ℝ := fun n i => -(Real.exp ((ex Z.γ c i - M) * u n) * Real.cos Real.pi
        + Real.exp ((ex Z.γ (-c) i - M) * u n) * Real.cos Real.pi
        + 2 * (Real.exp ((ex Z.γ 0 i - c ^ 2 - M) * u n) * Real.cos Real.pi)) with hwdef
  have hlim2 : ∀ i, Filter.Tendsto (fun n => w n i) Filter.atTop (nhds (-(A i + B i))) := by
    intro i
    have t1 := tendsto_dom (hmax i) hutop (θ := fun _ => Real.pi) (fun _ _ => Real.cos_pi)
    have t2 := tendsto_dom (hneg i).1 hutop (θ := fun _ => Real.pi) (fun _ _ => Real.cos_pi)
    have t3 := tendsto_dom (hcross i).le hutop (θ := fun _ => Real.pi)
      (fun h => absurd h (hcross i).ne)
    rw [if_neg (hcross i).ne] at t3
    have hh := ((t1.add t2).add (t3.const_mul 2)).neg
    rw [mul_zero, add_zero] at hh
    exact hh
  have hbound2 : ∀ n i, ‖w n i‖ ≤ Real.exp (u₀ / 4) *
      (Real.exp (-(((Z.γ i).re - c) ^ 2) * u₀) + Real.exp (-(((Z.γ i).re - -c) ^ 2) * u₀)
        + 2 * Real.exp (-(((Z.γ i).re - 0) ^ 2) * u₀)) := by
    intro n i
    have hs := abs_lt.mp (Z.strip i)
    have b1 := (exp_cos_le (hmax i) (hu_ge n) (θ := Real.pi)).trans
      (exp_le_gauss hu₀pos (d := (Z.γ i).re - c) (by unfold ex; nlinarith))
    have b2 := (exp_cos_le (hneg i).1 (hu_ge n) (θ := Real.pi)).trans
      (exp_le_gauss hu₀pos (d := (Z.γ i).re - -c) (by have := (hneg i).1; unfold ex at this ⊢; nlinarith))
    have b3 := (exp_cos_le (hcross i).le (hu_ge n) (θ := Real.pi)).trans
      (exp_le_gauss hu₀pos (d := (Z.γ i).re - 0) (by unfold ex; nlinarith [sq_nonneg c]))
    simp only [hwdef]
    rw [Real.norm_eq_abs, abs_neg]
    refine (abs_add3_le _ _ _).trans ?_
    nlinarith [b1, b2, b3]
  have hT2 := tendsto_tsum_of_dominated_convergence hsumb hlim2
    (Filter.Eventually.of_forall (hbound2 ·))
  rw [tsum_neg] at hT2
  set L := ∑' i, (A i + B i) with hL
  have hcomb := hT.sub (hT2.const_mul (-1 + ε))
  have hlimv : L - (-1 + ε) * -L < 0 := by nlinarith [mul_pos hε (neg_pos.mpr hgsum)]
  obtain ⟨n, hn⟩ := (hcomb.eventually (gt_mem_nhds hlimv)).exists
  have hsumw : Summable (w n) := Summable.of_norm_bounded hsumb (hbound2 n)
  have hpt : ∀ i, Real.exp (-M * u n) * ‖F (S n) c (Z.γ i)‖ ^ 2 ≤ w n i := by
    intro i
    have h1 := normF_sq_le Z.γ (S n) c i
    simp only [hdiv] at h1
    have s1 : ∀ E, Real.exp ((E - M) * u n) = Real.exp (-M * u n) * Real.exp (E * u n) :=
      fun E => by rw [← Real.exp_add]; congr 1; ring
    have hw : w n i = Real.exp (-M * u n) * (Real.exp (ex Z.γ c i * u n)
        + Real.exp (ex Z.γ (-c) i * u n) + 2 * Real.exp ((ex Z.γ 0 i - c ^ 2) * u n)) := by
      simp only [hwdef]
      rw [Real.cos_pi, s1, s1, s1]
      ring
    rw [hw]
    exact mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
  have hsF : Summable (fun i => ‖F (S n) c (Z.γ i)‖ ^ 2) := by
    refine Summable.of_nonneg_of_le (fun i => sq_nonneg _) (fun i => ?_)
      (hsumw.mul_left (Real.exp (M * u n)))
    have e : Real.exp (M * u n) * Real.exp (-M * u n) = 1 := by
      rw [← Real.exp_add, show M * u n + -M * u n = 0 by ring, Real.exp_zero]
    calc ‖F (S n) c (Z.γ i)‖ ^ 2
        = Real.exp (M * u n) * (Real.exp (-M * u n) * ‖F (S n) c (Z.γ i)‖ ^ 2) := by
          rw [← mul_assoc, e, one_mul]
      _ ≤ Real.exp (M * u n) * w n i := mul_le_mul_of_nonneg_left (hpt i) (Real.exp_pos _).le
  have hle : Real.exp (-M * u n) * ∑' i, ‖F (S n) c (Z.γ i)‖ ^ 2 ≤ ∑' i, w n i := by
    rw [← tsum_mul_left]; exact Summable.tsum_le_tsum hpt (hsF.mul_left _) hsumw
  have e : ∑' i, f n i = Real.exp (-M * u n) * Q Z.γ (F (S n) c) := by
    simp only [hfdef]; rw [tsum_mul_left]; rfl
  refine ⟨c, hc, S n, hSpos n, hsF, ?_⟩
  rw [e] at hn
  have he' : (-1 + ε) * ∑' i, w n i
      ≤ (-1 + ε) * (Real.exp (-M * u n) * ∑' i, ‖F (S n) c (Z.γ i)‖ ^ 2) :=
    mul_le_mul_of_nonpos_left hle (by linarith)
  have key : Real.exp (-M * u n) * (Q Z.γ (F (S n) c)
      - (-1 + ε) * ∑' i, ‖F (S n) c (Z.γ i)‖ ^ 2) < 0 := by linarith
  by_contra hcon
  push Not at hcon
  nlinarith [mul_nonneg (Real.exp_pos (-M * u n)).le (sub_nonneg.mpr hcon)]

/-- The squared norms move little under a perturbation small for the weight `u`. -/
lemma normsq_le_of_close (γ : ι → ℂ) (F G : ℂ → ℂ) (u : ι → ℝ) (hu0 : ∀ i, 0 ≤ u i)
    (hu : Summable (fun i => u i ^ 2)) (C ε : ℝ) (hε : 0 ≤ ε)
    (hF : ∀ i, ‖F (γ i)‖ ≤ C * u i) (hGF : ∀ i, ‖G (γ i) - F (γ i)‖ ≤ ε * u i) :
    Summable (fun i => ‖F (γ i)‖ ^ 2) ∧ Summable (fun i => ‖G (γ i)‖ ^ 2) ∧
      ∑' i, ‖G (γ i)‖ ^ 2 ≤ ∑' i, ‖F (γ i)‖ ^ 2 + ε * (2 * C + ε) * ∑' i, u i ^ 2 := by
  have hFs : Summable (fun i => ‖F (γ i)‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun i => sq_nonneg _) (fun i => by
      have := pow_le_pow_left₀ (norm_nonneg _) (hF i) 2
      rw [mul_pow] at this; exact this) (hu.mul_left (C ^ 2))
  have hpt : ∀ i, ‖G (γ i)‖ ^ 2 ≤ ‖F (γ i)‖ ^ 2 + ε * (2 * C + ε) * u i ^ 2 := by
    intro i
    have h1 : ‖G (γ i)‖ ≤ ‖F (γ i)‖ + ε * u i := by
      calc ‖G (γ i)‖ = ‖(G (γ i) - F (γ i)) + F (γ i)‖ := by rw [sub_add_cancel]
        _ ≤ ‖G (γ i) - F (γ i)‖ + ‖F (γ i)‖ := norm_add_le _ _
        _ ≤ ε * u i + ‖F (γ i)‖ := by linarith [hGF i]
        _ = _ := by ring
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h3 := mul_le_mul_of_nonneg_left (hF i) (mul_nonneg hε (hu0 i))
    nlinarith [h2, h3]
  have hR : Summable (fun i => ‖F (γ i)‖ ^ 2 + ε * (2 * C + ε) * u i ^ 2) :=
    hFs.add (hu.mul_left _)
  have hGs := Summable.of_nonneg_of_le (fun i => sq_nonneg _) hpt hR
  refine ⟨hFs, hGs, ?_⟩
  calc ∑' i, ‖G (γ i)‖ ^ 2 ≤ ∑' i, (‖F (γ i)‖ ^ 2 + ε * (2 * C + ε) * u i ^ 2) :=
        Summable.tsum_le_tsum hpt hGs hR
    _ = _ := by rw [Summable.tsum_add hFs (hu.mul_left _), tsum_mul_left]

/-- **Rigidity ±1, the value `−1` off the line** (Theorem 4.2.b). Under `ZeroCount`, if some zero
is off the line then, at every width `S > 0` and for every `ε > 0`, some real combination of
translates `G` has `Q(G) ≤ (−1 + ε) Σ_ρ |G(γ_ρ)|²` (with the right side a genuine positive sum). -/
theorem form_neg_one_of_not_pure (Z : Spectrum ι) (hN : ZeroCount Z) (hoff : ¬ Pure Z.γ)
    (S : ℝ) (hS : 0 < S) (ε : ℝ) (hε : 0 < ε) :
    ∃ cs : Finset ℝ, ∃ a : ℝ → ℝ, Summable (fun i => ‖transl S cs a (Z.γ i)‖ ^ 2) ∧
      0 < ∑' i, ‖transl S cs a (Z.γ i)‖ ^ 2 ∧
      Q Z.γ (transl S cs a) ≤ (-1 + ε) * ∑' i, ‖transl S cs a (Z.γ i)‖ ^ 2 := by
  obtain ⟨i₀, hy⟩ : ∃ i₀, (Z.γ i₀).im ≠ 0 := by
    by_contra h; push Not at h; exact hoff h
  have hya : 0 < |(Z.γ i₀).im| := abs_pos.mpr hy
  set ε₀ := min ε (1 / 2) with hε₀
  have hε₀0 : 0 < ε₀ := lt_min hε (by norm_num)
  have hε₀1 : ε₀ ≤ 1 / 2 := min_le_right _ _
  have hε₀ε : ε₀ ≤ ε := min_le_left _ _
  -- the wheel of ratio close to `−1`
  obtain ⟨c, -, s, hs, hXs, hQF⟩ := exists_wheel_ratio Z (re_ne_zero Z) (Z.γ i₀).re
    ((Z.γ i₀).re + |(Z.γ i₀).im|) (by linarith) i₀ (fun c hc => by
      obtain ⟨h1, h2⟩ := hc
      have : ((Z.γ i₀).re - c) ^ 2 < |(Z.γ i₀).im| ^ 2 := by nlinarith
      rwa [sq_abs] at this) (ε₀ / 2) (by positivity) (by linarith)
  -- the weights `u_ρ = (1 + |γ_ρ|)^{−2}`
  set u : ι → ℝ := fun i => ((1 + ‖Z.γ i‖) ^ 2)⁻¹ with hu
  have hu0 : ∀ i, 0 ≤ u i := fun i => by simp only [hu]; positivity
  have hus : Summable (fun i => u i ^ 2) := by
    refine Summable.of_nonneg_of_le (fun i => sq_nonneg _) (fun i => ?_) hN
    have e : u i ^ 2 = (((1 + ‖Z.γ i‖) ^ 2) ^ 2)⁻¹ := by simp only [hu, inv_pow]
    rw [e]
    apply inv_anti₀ (by positivity)
    have : 1 + ‖Z.γ i‖ ^ 2 ≤ (1 + ‖Z.γ i‖) ^ 2 := by nlinarith [norm_nonneg (Z.γ i)]
    calc (1 + ‖Z.γ i‖ ^ 2) ^ 2 ≤ ((1 + ‖Z.γ i‖) ^ 2) ^ 2 :=
          pow_le_pow_left₀ (by positivity) this 2
      _ = ((1 + ‖Z.γ i‖) ^ 2) ^ 2 := rfl
  set W := ∑' i, u i ^ 2 with hW
  have hW0 : 0 ≤ W := tsum_nonneg fun i => sq_nonneg _
  have hstrip : ∀ i, |(Z.γ i).im| ≤ 1 / 2 := fun i => (Z.strip i).le
  have hpow : ∀ i, 0 < (1 + ‖Z.γ i‖) ^ 2 := fun i => by positivity
  obtain ⟨C, hC0, hC⟩ := wheel_decay s c hs
  have hFu : ∀ i, ‖F s c (Z.γ i)‖ ≤ C * u i := fun i => by
    simp only [hu]
    rw [← div_eq_mul_inv, le_div_iff₀ (hpow i), mul_comm]
    exact hC _ (hstrip i)
  set X := ∑' i, ‖F s c (Z.γ i)‖ ^ 2 with hX
  have hXpos : 0 < X := by
    have h1 := abs_le.mp (form_abs_le Z.γ (F s c) hXs)
    nlinarith
  -- the tolerance
  set η := min 1 (ε₀ * X / (4 * (2 * C + 1) * (W + 1))) with hηdef
  have hη0 : 0 < η := lt_min one_pos (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηδ : η * (2 * C + η) * W ≤ ε₀ * X / 4 := by
    have h1 : η ≤ ε₀ * X / (4 * (2 * C + 1) * (W + 1)) := min_le_right _ _
    have h2 : η * (2 * C + 1) * (W + 1) ≤ ε₀ * X / 4 := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (2 * C + 1) * (W + 1))] at h1
      nlinarith
    have h3 : η * (2 * C + η) * W ≤ η * (2 * C + 1) * (W + 1) := by
      have : 2 * C + η ≤ 2 * C + 1 := by linarith
      have h4 : η * (2 * C + η) ≤ η * (2 * C + 1) := mul_le_mul_of_nonneg_left this hη0.le
      calc η * (2 * C + η) * W ≤ η * (2 * C + 1) * W := mul_le_mul_of_nonneg_right h4 hW0
        _ ≤ η * (2 * C + 1) * (W + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  -- truncated density, then Lemma T.2 at the width `S`
  obtain ⟨f, hfs, hfc, hfe, hfa⟩ := truncation (2 * (s / Real.sqrt (2 * Real.pi))) (s ^ 2 / 2) c
    (by positivity) (by positivity) (η / 2) (by positivity)
  obtain ⟨cs, a, happ⟩ := approximation S hS f hfs hfc hfe (η / 2) (by positivity)
  have hPW0 : ∀ z, PW (fun ξ => ((2 * (s / Real.sqrt (2 * Real.pi)) * Real.exp (-(s ^ 2 / 2) * ξ ^ 2)
      * Real.cos (c * ξ) : ℝ) : ℂ)) z = F s c z := fun z => PW_wheelDensity s c hs z
  have hclose : ∀ i, ‖comb S cs a (Z.γ i) - F s c (Z.γ i)‖ ≤ η * u i := fun i => by
    have h1 := happ (Z.γ i) (hstrip i)
    have h2 := hfa (Z.γ i) (hstrip i)
    rw [hPW0] at h2
    have h3 : (1 + ‖Z.γ i‖) ^ 2 * ‖comb S cs a (Z.γ i) - F s c (Z.γ i)‖ ≤ η := by
      have := norm_sub_le_norm_sub_add_norm_sub (comb S cs a (Z.γ i))
        (PW (fun ξ => (f ξ : ℂ)) (Z.γ i)) (F s c (Z.γ i))
      have h4 := mul_le_mul_of_nonneg_left this (hpow i).le
      rw [mul_add] at h4
      linarith
    simp only [hu]
    rw [← div_eq_mul_inv, le_div_iff₀ (hpow i), mul_comm]
    exact h3
  have hQc := Q_le_of_close Z.γ (F s c) (comb S cs a) u hu0 hus C η hη0.le hFu hclose
  obtain ⟨-, hGs, hGle⟩ := normsq_le_of_close Z.γ (F s c) (comb S cs a) u hu0 hus C η hη0.le
    hFu hclose
  rw [← hW] at hQc hGle
  obtain ⟨cs', a', heq⟩ := comb_eq_transl S cs a
  refine ⟨cs', a', ?_⟩
  rw [← heq]
  set Y := ∑' i, ‖comb S cs a (Z.γ i)‖ ^ 2 with hY
  have hY0 : 0 ≤ Y := tsum_nonneg fun i => sq_nonneg _
  have hδ0 : 0 ≤ η * (2 * C + η) * W := by positivity
  have hεX : ε₀ * X ≤ 1 / 2 * X := mul_le_mul_of_nonneg_right hε₀1 hXpos.le
  have hQneg : Q Z.γ (comb S cs a) < 0 := by nlinarith
  have hYpos : 0 < Y := by
    have h1 := abs_le.mp (form_abs_le Z.γ (comb S cs a) hGs)
    linarith
  refine ⟨hGs, hYpos, ?_⟩
  have h1 : ε₀ * Y ≤ ε * Y := mul_le_mul_of_nonneg_right hε₀ε hY0
  have h2 : 0 ≤ (1 - ε₀) * (X + η * (2 * C + η) * W - Y) :=
    mul_nonneg (by linarith) (by linarith)
  have h3 : 0 ≤ ε₀ * (η * (2 * C + η) * W) := mul_nonneg hε₀0.le hδ0
  nlinarith

/-- **The normalised infimum is `−1`** (Theorem 4.2.b with 4.2.a): off the line, the ratios
`Q(G) / Σ_ρ |G(γ_ρ)|²` over real combinations of translates at the width `S` have greatest lower
bound `−1`. -/
theorem ratio_isGLB_neg_one (Z : Spectrum ι) (hN : ZeroCount Z) (hoff : ¬ Pure Z.γ)
    (S : ℝ) (hS : 0 < S) :
    IsGLB {r : ℝ | ∃ cs : Finset ℝ, ∃ a : ℝ → ℝ,
      Summable (fun i => ‖transl S cs a (Z.γ i)‖ ^ 2) ∧ 0 < ∑' i, ‖transl S cs a (Z.γ i)‖ ^ 2 ∧
      r = Q Z.γ (transl S cs a) / ∑' i, ‖transl S cs a (Z.γ i)‖ ^ 2} (-1) := by
  constructor
  · rintro r ⟨cs, a, hs, hp, rfl⟩
    have := (abs_le.mp (form_abs_le Z.γ _ hs)).1
    rw [le_div_iff₀ hp]; linarith
  · intro b hb
    by_contra hlt
    push Not at hlt
    obtain ⟨cs, a, hs, hp, hQ⟩ :=
      form_neg_one_of_not_pure Z hN hoff S hS ((b + 1) / 2) (by linarith)
    have := hb ⟨cs, a, hs, hp, rfl⟩
    rw [le_div_iff₀ hp] at this
    nlinarith [mul_pos (by linarith : (0 : ℝ) < b + 1) hp]

end Topimatic
