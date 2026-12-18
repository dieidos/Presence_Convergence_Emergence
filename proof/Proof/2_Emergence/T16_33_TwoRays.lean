/- Principal attachment: T16; location: Proof.
Used by the 33 anchors: none (outside the closure of the 33 anchors).
Role: support of T16, attached to its link of the schema path; not a proved step of the path. -/
import Proof.«2_Emergence».T16_30_ZeroTension
import Proof.«2_Emergence».T16_31_TwoTranslates
import Proof.«5_The_P_cycle».«51_Barrier_for_upper_bounds».T04_01_PropositionN

/-! Step 2 without hypothesis: a width at which the two-translate form is nonnegative at every centre.

For every `Spectrum`, with no named hypothesis and no numerical inequality, at every width
`S ≥ S2adm`:
  `x² k_S(m+h) + y² k_S(m−h) + 2xy e^{−h²/S²} k_S(m) ≥ 0`   for all `m`, `x`, `y` and all `h > 0`.
Hence the hand is tense at `S2adm`, a tense width exists, and `Λ_T = 0 ⇔ RH` with no hypothesis.
`S2adm` is an explicit, astronomically large width. This file does not prove `Λ_T = 0`.

The proof follows that of `Sadm` (one translate, `AdmissibleWidth.k_ge_cut`), carried to two
translates. The key ingredient is a uniform lemma: the combination `x·u + y·v` of two Gaussians of
the same width satisfies `(x·u + y·v)² ≤ 9·N` at every point, where `N = x² + y² + 2xy e^{−h²/S²}`
is the norm of the combination. The bound does not depend on `h`: it holds as the two centres
merge. -/

noncomputable section

open Topimatic MeasureTheory

namespace Topimatic.TwoRays

open OrderTwo PoleForm

variable {ι : Type*}

/-! ## Algebra: a combination of two numbers, measured by the norm `N` -/

/-- If `u` and `v` have absolute value at most 1 and their gap is controlled by `1 − E`, then
`(x·u + y·v)² ≤ (4 + C)·N`. No division: the bound holds as `E` tends to 1. -/
lemma comb_le {x y u v E C N : ℝ} (hN : N = x ^ 2 + y ^ 2 + 2 * x * y * E) (hE0 : 0 ≤ E)
    (hE1 : E ≤ 1) (hu : |u| ≤ 1) (hv : |v| ≤ 1) (hC : 0 ≤ C)
    (huv : (u - v) ^ 2 ≤ C * (1 - E)) : (x * u + y * v) ^ 2 ≤ (4 + C) * N := by
  have hu2 : u ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one u).mpr hu
  have hv2 : v ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one v).mpr hv
  have ha : (u + v) ^ 2 ≤ 4 := by nlinarith [sq_nonneg (u - v)]
  have hxy : (x + y) ^ 2 ≤ 2 * N := by
    rw [hN]
    nlinarith [mul_nonneg hE0 (sq_nonneg (x + y)),
      mul_nonneg (sub_nonneg.mpr hE1) (sq_nonneg (x - y))]
  have hd : (1 - E) * (x - y) ^ 2 ≤ 2 * N := by
    rw [hN]
    nlinarith [mul_nonneg hE0 (sq_nonneg (x + y)),
      mul_nonneg (sub_nonneg.mpr hE1) (sq_nonneg (x - y))]
  have h3 : (u - v) ^ 2 * (x - y) ^ 2 ≤ 2 * C * N := by
    calc (u - v) ^ 2 * (x - y) ^ 2 ≤ C * (1 - E) * (x - y) ^ 2 :=
          mul_le_mul_of_nonneg_right huv (sq_nonneg _)
      _ = C * ((1 - E) * (x - y) ^ 2) := by ring
      _ ≤ C * (2 * N) := mul_le_mul_of_nonneg_left hd hC
      _ = 2 * C * N := by ring
  have h4 : (u + v) ^ 2 * (x + y) ^ 2 ≤ 4 * (2 * N) :=
    mul_le_mul ha hxy (sq_nonneg _) (by norm_num)
  have key := sq_nonneg ((u + v) * (x + y) - (u - v) * (x - y))
  nlinarith

/-- The norm `N` is nonnegative. -/
lemma N_nonneg {x y E : ℝ} (hE0 : 0 ≤ E) (hE1 : E ≤ 1) : 0 ≤ x ^ 2 + y ^ 2 + 2 * x * y * E := by
  nlinarith [mul_nonneg hE0 (sq_nonneg (x + y)),
    mul_nonneg (sub_nonneg.mpr hE1) (sq_nonneg (x - y))]

/-- `t² ≤ (1 + t²)(1 − e^{−t²})`. -/
lemma one_sub_exp_ge (t : ℝ) : t ^ 2 ≤ (1 + t ^ 2) * (1 - Real.exp (-(t ^ 2))) := by
  have h1 := Real.add_one_le_exp (t ^ 2)
  have hp := Real.exp_pos (-(t ^ 2))
  have e : Real.exp (t ^ 2) * Real.exp (-(t ^ 2)) = 1 := by
    rw [← Real.exp_add]
    simp
  nlinarith [mul_le_mul_of_nonneg_right h1 hp.le]

/-- A gap bounded by a constant and by a multiple of `t²` is bounded by a multiple of `1 − e^{−t²}`. -/
lemma diff_le_one_sub_exp {d c₁ c₂ t : ℝ} (h1 : d ≤ c₁) (h2 : d ≤ c₂ * t ^ 2) (hd : 0 ≤ d)
    (hc₂ : 0 ≤ c₂) :
    d ≤ (c₁ + c₂) * (1 - Real.exp (-(t ^ 2))) := by
  have ht := one_sub_exp_ge t
  have hpos : (0 : ℝ) < 1 + t ^ 2 := by positivity
  have hc : 0 ≤ c₁ + c₂ := by linarith
  have h3 : d * (1 + t ^ 2) ≤ (c₁ + c₂) * (1 - Real.exp (-(t ^ 2))) * (1 + t ^ 2) := by
    have h4 : d * t ^ 2 ≤ c₁ * t ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg t)
    have h5 := mul_le_mul_of_nonneg_left ht hc
    nlinarith
  exact le_of_mul_le_mul_right h3 hpos

/-- Two numbers of absolute value at most 1 are at distance at most 2. -/
lemma sq_sub_le_four {p q : ℝ} (hp : |p| ≤ 1) (hq : |q| ≤ 1) : (p - q) ^ 2 ≤ 4 := by
  have a1 := abs_le.mp hp
  have a2 := abs_le.mp hq
  nlinarith

/-! ## Two functions with bounded slope -/

/-- The Gaussian `s ↦ e^{−s²/2}` is 1-Lipschitz. -/
lemma gauss_lip (p q : ℝ) :
    |Real.exp (-(p ^ 2) / 2) - Real.exp (-(q ^ 2) / 2)| ≤ |p - q| := by
  have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => Real.exp (-(s ^ 2) / 2))
      (Real.exp (-(s ^ 2) / 2) * (-s)) s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => -(s ^ 2) / 2) (-s) s := by
      have h := ((hasDerivAt_pow 2 s).neg).div_const 2
      convert h using 1
      simp
      ring
    exact h1.exp
  have hb : ∀ s : ℝ, ‖Real.exp (-(s ^ 2) / 2) * (-s)‖ ≤ 1 := by
    intro s
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
    have h1 : |s| ≤ Real.exp (s ^ 2 / 2) := by
      have := Real.add_one_le_exp (s ^ 2 / 2)
      nlinarith [sq_nonneg (|s| - 1), sq_abs s]
    have e : Real.exp (-(s ^ 2) / 2) * Real.exp (s ^ 2 / 2) = 1 := by
      rw [← Real.exp_add]
      simp [neg_div]
    calc Real.exp (-(s ^ 2) / 2) * |s|
        ≤ Real.exp (-(s ^ 2) / 2) * Real.exp (s ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = 1 := e
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s : ℝ => Real.exp (-(s ^ 2) / 2)) (s := Set.univ)
    (fun s _ => (hd s).hasDerivWithinAt) (fun s _ => hb s) convex_univ
    (Set.mem_univ q) (Set.mem_univ p)
  simpa [Real.norm_eq_abs] using h

/-- The sine is 1-Lipschitz. -/
lemma sin_lip (p q : ℝ) : |Real.sin p - Real.sin q| ≤ |p - q| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Real.sin) (f' := Real.cos) (s := Set.univ) (C := 1)
    (fun s _ => (Real.hasDerivAt_sin s).hasDerivWithinAt)
    (fun s _ => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one s) convex_univ
    (Set.mem_univ q) (Set.mem_univ p)
  simpa [Real.norm_eq_abs] using h

/-! ## Two Gaussians of the same width, at a real point -/

/-- The first of the two half-Gaussians centred at `m ± h`, read at the point `r`. -/
def uu (S m h r : ℝ) : ℝ := Real.exp (-(((r - (m + h)) / S) ^ 2) / 2)

/-- The second one. -/
def vv (S m h r : ℝ) : ℝ := Real.exp (-(((r - (m - h)) / S) ^ 2) / 2)

lemma uu_sq (S m h r : ℝ) : uu S m h r ^ 2 = Real.exp (-((r - (m + h)) / S) ^ 2) := by
  unfold uu
  rw [sq, ← Real.exp_add]
  congr 1
  ring

lemma vv_sq (S m h r : ℝ) : vv S m h r ^ 2 = Real.exp (-((r - (m - h)) / S) ^ 2) := by
  unfold vv
  rw [sq, ← Real.exp_add]
  congr 1
  ring

lemma uu_mul_vv {S : ℝ} (hS : 0 < S) (m h r : ℝ) :
    uu S m h r * vv S m h r
      = Real.exp (-(h ^ 2 / S ^ 2)) * Real.exp (-((r - m) / S) ^ 2) := by
  unfold uu vv
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  field_simp
  ring

lemma uu_abs (S m h r : ℝ) : |uu S m h r| ≤ 1 := by
  unfold uu
  rw [abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_one_iff.mpr
  have := sq_nonneg ((r - (m + h)) / S)
  linarith

lemma vv_abs (S m h r : ℝ) : |vv S m h r| ≤ 1 := by
  unfold vv
  rw [abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_one_iff.mpr
  have := sq_nonneg ((r - (m - h)) / S)
  linarith

/-- The gap between the two half-Gaussians is at most `2h/S`. -/
lemma uu_sub_vv {S : ℝ} (hS : 0 < S) (m h r : ℝ) :
    (uu S m h r - vv S m h r) ^ 2 ≤ 4 * (h / S) ^ 2 := by
  have h1 := gauss_lip ((r - (m + h)) / S) ((r - (m - h)) / S)
  have e : (r - (m + h)) / S - (r - (m - h)) / S = -(2 * (h / S)) := by
    field_simp
    ring
  rw [e, abs_neg] at h1
  have h2 : (uu S m h r - vv S m h r) ^ 2 ≤ (2 * (h / S)) ^ 2 := by
    rw [← sq_abs (uu S m h r - vv S m h r), ← sq_abs (2 * (h / S))]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  calc (uu S m h r - vv S m h r) ^ 2 ≤ (2 * (h / S)) ^ 2 := h2
    _ = 4 * (h / S) ^ 2 := by ring

lemma exp_h (S h : ℝ) : Real.exp (-(h ^ 2 / S ^ 2)) = Real.exp (-((h / S) ^ 2)) := by
  rw [div_pow]

/-- **The uniform lemma.** At every point, the square of the combination of two Gaussians is at
most nine times the norm `N`. The constant depends neither on `h`, nor on `m`, nor on `S`. -/
theorem comb_sq_le {S : ℝ} (hS : 0 < S) (m h x y r : ℝ) :
    (x * uu S m h r + y * vv S m h r) ^ 2
      ≤ 9 * (x ^ 2 + y ^ 2 + 2 * x * y * Real.exp (-(h ^ 2 / S ^ 2))) := by
  have hE0 : 0 ≤ Real.exp (-(h ^ 2 / S ^ 2)) := (Real.exp_pos _).le
  have hE1 : Real.exp (-(h ^ 2 / S ^ 2)) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    have : 0 ≤ h ^ 2 / S ^ 2 := by positivity
    linarith
  have hu := uu_abs S m h r
  have hv := vv_abs S m h r
  have hd1 : (uu S m h r - vv S m h r) ^ 2 ≤ 1 := by
    have hu0 : 0 < uu S m h r := Real.exp_pos _
    have hv0 : 0 < vv S m h r := Real.exp_pos _
    have hu1 := (abs_le.mp hu).2
    have hv1 := (abs_le.mp hv).2
    nlinarith
  have hd := diff_le_one_sub_exp hd1 (uu_sub_vv hS m h r) (sq_nonneg _) (by norm_num)
  rw [← exp_h] at hd
  have h := comb_le (x := x) (y := y) rfl hE0 hE1 hu hv (by norm_num : (0 : ℝ) ≤ 1 + 4) hd
  linarith [h]

/-- The combination of the three Gaussians of the two-translate form, at the point `r`. -/
def Asq (S m h x y r : ℝ) : ℝ :=
  x ^ 2 * Real.exp (-((r - (m + h)) / S) ^ 2) + y ^ 2 * Real.exp (-((r - (m - h)) / S) ^ 2)
    + 2 * x * y * Real.exp (-(h ^ 2 / S ^ 2)) * Real.exp (-((r - m) / S) ^ 2)

/-- This combination is a square. -/
lemma Asq_eq {S : ℝ} (hS : 0 < S) (m h x y r : ℝ) :
    Asq S m h x y r = (x * uu S m h r + y * vv S m h r) ^ 2 := by
  unfold Asq
  rw [← uu_sq, ← vv_sq]
  linear_combination (-(2 * x * y)) * uu_mul_vv hS m h r

lemma Asq_nonneg {S : ℝ} (hS : 0 < S) (m h x y r : ℝ) : 0 ≤ Asq S m h x y r := by
  rw [Asq_eq hS]
  exact sq_nonneg _

lemma Asq_le {S : ℝ} (hS : 0 < S) (m h x y r : ℝ) :
    Asq S m h x y r ≤ 9 * (x ^ 2 + y ^ 2 + 2 * x * y * Real.exp (-(h ^ 2 / S ^ 2))) := by
  rw [Asq_eq hS]
  exact comb_sq_le hS m h x y r

/-! ## The archimedean place, at every centre -/

lemma Asq_integrable {S : ℝ} (hS : 0 < S) (m h x y : ℝ) :
    Integrable (fun r : ℝ => Asq S m h x y r) := by
  unfold Asq
  exact (((HalfNotchBound.gauss_integrable' hS (m + h)).const_mul _).add
    ((HalfNotchBound.gauss_integrable' hS (m - h)).const_mul _)).add
      ((HalfNotchBound.gauss_integrable' hS m).const_mul _)

lemma Asq_integral {S : ℝ} (hS : 0 < S) (m h x y : ℝ) :
    ∫ r : ℝ, Asq S m h x y r
      = S * Real.sqrt Real.pi * (x ^ 2 + y ^ 2 + 2 * x * y * Real.exp (-(h ^ 2 / S ^ 2))) := by
  unfold Asq
  have h1 : Integrable (fun r : ℝ => x ^ 2 * Real.exp (-((r - (m + h)) / S) ^ 2)) :=
    (HalfNotchBound.gauss_integrable' hS (m + h)).const_mul _
  have h2 : Integrable (fun r : ℝ => y ^ 2 * Real.exp (-((r - (m - h)) / S) ^ 2)) :=
    (HalfNotchBound.gauss_integrable' hS (m - h)).const_mul _
  have h3 : Integrable (fun r : ℝ => 2 * x * y * Real.exp (-(h ^ 2 / S ^ 2))
      * Real.exp (-((r - m) / S) ^ 2)) :=
    (HalfNotchBound.gauss_integrable' hS m).const_mul _
  have h12 : Integrable (fun r : ℝ => x ^ 2 * Real.exp (-((r - (m + h)) / S) ^ 2)
      + y ^ 2 * Real.exp (-((r - (m - h)) / S) ^ 2)) := h1.add h2
  rw [integral_add h12 h3, integral_add h1 h2,
    integral_const_mul, integral_const_mul, integral_const_mul, binet_int_h hS, binet_int_h hS,
    binet_int_h hS]
  ring

/-- The pointwise cut for the combination: the uniform bound `Asq ≤ 9N` replaces the bound
`G ≤ 1` of the one-translate case. -/
lemma Asq_cut {S a : ℝ} (hS : 0 < S) (ha : 0 < a) (m h x y r : ℝ) :
    Real.log (1 + a) * Asq S m h x y r
        - Real.log (1 + a) * (9 * (x ^ 2 + y ^ 2 + 2 * x * y * Real.exp (-(h ^ 2 / S ^ 2))))
          * (Real.exp (4 * a ^ 2) * Real.exp (-1 * r ^ 2))
      ≤ Asq S m h x y r * Real.log (1 + |r / 2|) := by
  have hE0 : 0 ≤ Real.exp (-(h ^ 2 / S ^ 2)) := (Real.exp_pos _).le
  have hE1 : Real.exp (-(h ^ 2 / S ^ 2)) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    have : 0 ≤ h ^ 2 / S ^ 2 := by positivity
    linarith
  have hM0 : 0 ≤ 9 * (x ^ 2 + y ^ 2 + 2 * x * y * Real.exp (-(h ^ 2 / S ^ 2))) :=
    mul_nonneg (by norm_num) (N_nonneg hE0 hE1)
  have hA0 := Asq_nonneg hS m h x y r
  have hAM := Asq_le hS m h x y r
  obtain ⟨A, hA⟩ : ∃ A, A = Asq S m h x y r := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = 9 * (x ^ 2 + y ^ 2 + 2 * x * y * Real.exp (-(h ^ 2 / S ^ 2))) :=
    ⟨_, rfl⟩
  rw [← hA] at hA0 hAM ⊢
  rw [← hM] at hM0 hAM ⊢
  have hL : 0 ≤ Real.log (1 + a) := Real.log_nonneg (by linarith)
  have hK0 : 0 ≤ Real.exp (4 * a ^ 2) * Real.exp (-1 * r ^ 2) := by positivity
  have hl0 : 0 ≤ Real.log (1 + |r / 2|) := Real.log_nonneg (by linarith [abs_nonneg (r / 2)])
  rcases le_or_gt a |r / 2| with hc | hc
  · have hLl : Real.log (1 + a) ≤ Real.log (1 + |r / 2|) :=
      Real.log_le_log (by linarith) (by linarith)
    nlinarith [mul_nonneg (mul_nonneg hL hM0) hK0, mul_le_mul_of_nonneg_left hLl hA0]
  · have h' : |r| < 2 * a := by
      rw [abs_div, abs_two] at hc
      linarith
    have hr : r ^ 2 ≤ 4 * a ^ 2 := by
      have := sq_abs r
      nlinarith [abs_nonneg r]
    have hK : 1 ≤ Real.exp (4 * a ^ 2) * Real.exp (-1 * r ^ 2) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hK (mul_nonneg hL hM0),
      mul_le_mul_of_nonneg_left hAM hL, mul_nonneg hA0 hl0]

/-- **The archimedean place on two translates, at every centre.** -/
theorem arch_two_all {S a : ℝ} (hS : 0 < S) (ha : 0 < a) (m h x y : ℝ) :
    (S / (2 * Real.sqrt Real.pi) * (Real.log (1 + a) - HalfNotchBound.Cpsi)
        - 9 * Real.log (1 + a) * Real.exp (4 * a ^ 2) / (2 * Real.sqrt Real.pi))
        * (x ^ 2 + y ^ 2 + 2 * x * y * Real.exp (-(h ^ 2 / S ^ 2)))
      ≤ x ^ 2 * archTerm S (m + h) + y ^ 2 * archTerm S (m - h)
        + 2 * x * y * Real.exp (-(h ^ 2 / S ^ 2)) * archTerm S m := by
  have hB := ClauseC.binetBound
  have hIa := HalfNotchBound.integrable_hG hB hS (m + h)
  have hIb := HalfNotchBound.integrable_hG hB hS (m - h)
  have hIm := HalfNotchBound.integrable_hG hB hS m
  have hFa := HalfNotchBound.integrable_hf hS (m + h)
  have hFb := HalfNotchBound.integrable_hf hS (m - h)
  have hFm := HalfNotchBound.integrable_hf hS m
  have hAi := Asq_integrable hS m h x y
  have he : Integrable (fun r : ℝ => Real.exp (-1 * r ^ 2)) :=
    integrable_exp_neg_mul_sq one_pos
  have eG : (fun r : ℝ => Asq S m h x y r * binetG (r / 2))
      = fun r : ℝ => x ^ 2 * (Real.exp (-((r - (m + h)) / S) ^ 2) * binetG (r / 2))
        + y ^ 2 * (Real.exp (-((r - (m - h)) / S) ^ 2) * binetG (r / 2))
        + 2 * x * y * Real.exp (-(h ^ 2 / S ^ 2))
          * (Real.exp (-((r - m) / S) ^ 2) * binetG (r / 2)) := by
    funext r
    unfold Asq
    ring
  have eF : (fun r : ℝ => Asq S m h x y r * Real.log (1 + |r / 2|))
      = fun r : ℝ => x ^ 2 * (Real.exp (-((r - (m + h)) / S) ^ 2) * Real.log (1 + |r / 2|))
        + y ^ 2 * (Real.exp (-((r - (m - h)) / S) ^ 2) * Real.log (1 + |r / 2|))
        + 2 * x * y * Real.exp (-(h ^ 2 / S ^ 2))
          * (Real.exp (-((r - m) / S) ^ 2) * Real.log (1 + |r / 2|)) := by
    funext r
    unfold Asq
    ring
  have hAG : Integrable (fun r : ℝ => Asq S m h x y r * binetG (r / 2)) := by
    rw [eG]
    exact ((hIa.const_mul _).add (hIb.const_mul _)).add (hIm.const_mul _)
  have hAF : Integrable (fun r : ℝ => Asq S m h x y r * Real.log (1 + |r / 2|)) := by
    rw [eF]
    exact ((hFa.const_mul _).add (hFb.const_mul _)).add (hFm.const_mul _)
  have hcomb : x ^ 2 * archTerm S (m + h) + y ^ 2 * archTerm S (m - h)
      + 2 * x * y * Real.exp (-(h ^ 2 / S ^ 2)) * archTerm S m
      = 1 / (2 * Real.pi) * ∫ r : ℝ, Asq S m h x y r * binetG (r / 2) := by
    unfold archTerm
    simp_rw [binet_integrand]
    have h1 : Integrable (fun r : ℝ => x ^ 2
        * (Real.exp (-((r - (m + h)) / S) ^ 2) * binetG (r / 2))) := hIa.const_mul _
    have h2 : Integrable (fun r : ℝ => y ^ 2
        * (Real.exp (-((r - (m - h)) / S) ^ 2) * binetG (r / 2))) := hIb.const_mul _
    have h3 : Integrable (fun r : ℝ => 2 * x * y * Real.exp (-(h ^ 2 / S ^ 2))
        * (Real.exp (-((r - m) / S) ^ 2) * binetG (r / 2))) := hIm.const_mul _
    have h12 : Integrable (fun r : ℝ => x ^ 2
        * (Real.exp (-((r - (m + h)) / S) ^ 2) * binetG (r / 2))
        + y ^ 2 * (Real.exp (-((r - (m - h)) / S) ^ 2) * binetG (r / 2))) := h1.add h2
    rw [eG, integral_add h12 h3, integral_add h1 h2, integral_const_mul, integral_const_mul,
      integral_const_mul]
    ring
  have hlow : ∫ r : ℝ, (Asq S m h x y r * Real.log (1 + |r / 2|)
        - HalfNotchBound.Cpsi * Asq S m h x y r)
      ≤ ∫ r : ℝ, Asq S m h x y r * binetG (r / 2) := by
    refine integral_mono (hAF.sub (hAi.const_mul _)) hAG fun r => ?_
    have h1 := HalfNotchBound.binetG_ge_log hB (r / 2)
    have hp := Asq_nonneg hS m h x y r
    simp only
    nlinarith
  have hcut : ∫ r : ℝ, (Real.log (1 + a) * Asq S m h x y r
        - Real.log (1 + a) * (9 * (x ^ 2 + y ^ 2 + 2 * x * y * Real.exp (-(h ^ 2 / S ^ 2))))
          * (Real.exp (4 * a ^ 2) * Real.exp (-1 * r ^ 2)))
      ≤ ∫ r : ℝ, Asq S m h x y r * Real.log (1 + |r / 2|) :=
    integral_mono ((hAi.const_mul _).sub ((he.const_mul _).const_mul _)) hAF
      fun r => Asq_cut hS ha m h x y r
  rw [integral_sub hAF (hAi.const_mul _), integral_const_mul, Asq_integral hS] at hlow
  rw [integral_sub (hAi.const_mul _) ((he.const_mul _).const_mul _), integral_const_mul,
    integral_const_mul, integral_const_mul, Asq_integral hS, integral_gaussian, div_one] at hcut
  rw [hcomb]
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hpi2 : Real.pi = Real.sqrt Real.pi ^ 2 := (Real.sq_sqrt Real.pi_pos.le).symm
  obtain ⟨N, hN⟩ : ∃ N, N = x ^ 2 + y ^ 2 + 2 * x * y * Real.exp (-(h ^ 2 / S ^ 2)) := ⟨_, rfl⟩
  rw [← hN] at hlow hcut ⊢
  have e : (S / (2 * Real.sqrt Real.pi) * (Real.log (1 + a) - HalfNotchBound.Cpsi)
        - 9 * Real.log (1 + a) * Real.exp (4 * a ^ 2) / (2 * Real.sqrt Real.pi)) * N
      = 1 / (2 * Real.pi) * (Real.log (1 + a) * (S * Real.sqrt Real.pi * N)
        - Real.log (1 + a) * (9 * N) * (Real.exp (4 * a ^ 2) * Real.sqrt Real.pi)
        - HalfNotchBound.Cpsi * (S * Real.sqrt Real.pi * N)) := by
    rw [show (2 * Real.pi) = 2 * Real.sqrt Real.pi ^ 2 by rw [← hpi2]]
    field_simp
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-! ## The poles, at every centre -/

set_option maxHeartbeats 1000000 in
/-- **The poles on two translates, at every centre**, for `S ≥ 1`. -/
theorem pole_two_all {S : ℝ} (hS : 1 ≤ S) (m h x y : ℝ) :
    -(34 * Real.exp (1 / 4)) * (x ^ 2 + y ^ 2 + 2 * x * y * Real.exp (-(h ^ 2 / S ^ 2)))
      ≤ x ^ 2 * poleTerm S (m + h) + y ^ 2 * poleTerm S (m - h)
        + 2 * x * y * Real.exp (-(h ^ 2 / S ^ 2)) * poleTerm S m := by
  have hS0 : 0 < S := by linarith
  have hE0 : 0 ≤ Real.exp (-(h ^ 2 / S ^ 2)) := (Real.exp_pos _).le
  have hE1 : Real.exp (-(h ^ 2 / S ^ 2)) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    have : 0 ≤ h ^ 2 / S ^ 2 := by positivity
    linarith
  have hN0 := N_nonneg (x := x) (y := y) hE0 hE1
  obtain ⟨U, hU⟩ : ∃ U, U = uu S m h 0 := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = vv S m h 0 := ⟨_, rfl⟩
  obtain ⟨Gm, hGm⟩ : ∃ Gm, Gm = Real.exp (-((0 - m) / S) ^ 2) := ⟨_, rfl⟩
  obtain ⟨K0, hK0⟩ : ∃ K0, K0 = Real.exp (1 / (4 * S ^ 2)) := ⟨_, rfl⟩
  obtain ⟨α, hα⟩ : ∃ α, α = (m + h) / (2 * S ^ 2) := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = (m - h) / (2 * S ^ 2) := ⟨_, rfl⟩
  have hU2 : U ^ 2 = Real.exp (-((0 - (m + h)) / S) ^ 2) := by rw [hU]; exact uu_sq S m h 0
  have hV2 : V ^ 2 = Real.exp (-((0 - (m - h)) / S) ^ 2) := by rw [hV]; exact vv_sq S m h 0
  have huv : U * V = Real.exp (-(h ^ 2 / S ^ 2)) * Gm := by
    rw [hU, hV, hGm]; exact uu_mul_vv hS0 m h 0
  have e1a : Real.exp ((1 / 4 - (m + h) ^ 2) / S ^ 2) = K0 * U ^ 2 := by
    rw [hU2, hK0, ← Real.exp_add]
    congr 1
    field_simp
    ring
  have e1b : Real.exp ((1 / 4 - (m - h) ^ 2) / S ^ 2) = K0 * V ^ 2 := by
    rw [hV2, hK0, ← Real.exp_add]
    congr 1
    field_simp
    ring
  have e1m : Real.exp ((1 / 4 - m ^ 2) / S ^ 2) = K0 * Gm := by
    rw [hGm, hK0, ← Real.exp_add]
    congr 1
    field_simp
    ring
  have e2a : Real.cos ((m + h) / S ^ 2) = Real.cos α ^ 2 - Real.sin α ^ 2 := by
    have e : (m + h) / S ^ 2 = 2 * α := by
      rw [hα]
      field_simp
    rw [e, Real.cos_two_mul]
    have h0 := Real.sin_sq_add_cos_sq α
    linarith
  have e2b : Real.cos ((m - h) / S ^ 2) = Real.cos β ^ 2 - Real.sin β ^ 2 := by
    have e : (m - h) / S ^ 2 = 2 * β := by
      rw [hβ]
      field_simp
    rw [e, Real.cos_two_mul]
    have h0 := Real.sin_sq_add_cos_sq β
    linarith
  have e2m : Real.cos (m / S ^ 2)
      = Real.cos α * Real.cos β - Real.sin α * Real.sin β := by
    have e : m / S ^ 2 = α + β := by
      rw [hα, hβ]
      field_simp
      ring
    rw [e, Real.cos_add]
  rw [poleTerm_eq, poleTerm_eq, poleTerm_eq, e1a, e1b, e1m, e2a, e2b, e2m]
  have eq : x ^ 2 * (2 * (K0 * U ^ 2 * (Real.cos α ^ 2 - Real.sin α ^ 2)))
        + y ^ 2 * (2 * (K0 * V ^ 2 * (Real.cos β ^ 2 - Real.sin β ^ 2)))
        + 2 * x * y * Real.exp (-(h ^ 2 / S ^ 2))
          * (2 * (K0 * Gm * (Real.cos α * Real.cos β - Real.sin α * Real.sin β)))
      = 2 * K0 * ((x * (U * Real.cos α) + y * (V * Real.cos β)) ^ 2
          - (x * (U * Real.sin α) + y * (V * Real.sin β)) ^ 2) := by
    linear_combination
      (-(4 * x * y * K0 * (Real.cos α * Real.cos β - Real.sin α * Real.sin β))) * huv
  rw [eq]
  have hUa : |U| ≤ 1 := by rw [hU]; exact uu_abs S m h 0
  have hVa : |V| ≤ 1 := by rw [hV]; exact vv_abs S m h 0
  have hu' : |U * Real.sin α| ≤ 1 := by
    rw [abs_mul]
    calc |U| * |Real.sin α| ≤ 1 * 1 :=
          mul_le_mul hUa (Real.abs_sin_le_one α) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hv' : |V * Real.sin β| ≤ 1 := by
    rw [abs_mul]
    calc |V| * |Real.sin β| ≤ 1 * 1 :=
          mul_le_mul hVa (Real.abs_sin_le_one β) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hUV : |U - V| ≤ 2 * |h / S| := by
    have h1 := gauss_lip ((0 - (m + h)) / S) ((0 - (m - h)) / S)
    have e : (0 - (m + h)) / S - (0 - (m - h)) / S = -(2 * (h / S)) := by
      field_simp
      ring
    rw [e, abs_neg, abs_mul, abs_two] at h1
    rw [hU, hV]
    exact h1
  have hsin : |Real.sin α - Real.sin β| ≤ |h / S| := by
    have h1 := sin_lip α β
    have e : α - β = h / S / S := by
      rw [hα, hβ]
      field_simp
      ring
    rw [e, abs_div] at h1
    have hS1 : 1 ≤ |S| := by rw [abs_of_pos hS0]; exact hS
    calc |Real.sin α - Real.sin β| ≤ |h / S| / |S| := h1
      _ ≤ |h / S| := div_le_self (abs_nonneg _) hS1
  have hdabs : |U * Real.sin α - V * Real.sin β| ≤ 3 * |h / S| := by
    have e : U * Real.sin α - V * Real.sin β
        = (U - V) * Real.sin α + V * (Real.sin α - Real.sin β) := by ring
    rw [e]
    calc |(U - V) * Real.sin α + V * (Real.sin α - Real.sin β)|
        ≤ |(U - V) * Real.sin α| + |V * (Real.sin α - Real.sin β)| := abs_add_le _ _
      _ = |U - V| * |Real.sin α| + |V| * |Real.sin α - Real.sin β| := by
          rw [abs_mul, abs_mul]
      _ ≤ 2 * |h / S| * 1 + 1 * |h / S| :=
          add_le_add
            (mul_le_mul hUV (Real.abs_sin_le_one α) (abs_nonneg _) (by positivity))
            (mul_le_mul hVa hsin (abs_nonneg _) zero_le_one)
      _ = 3 * |h / S| := by ring
  have hd2 : (U * Real.sin α - V * Real.sin β) ^ 2 ≤ 9 * (h / S) ^ 2 := by
    have h1 : (U * Real.sin α - V * Real.sin β) ^ 2 ≤ (3 * |h / S|) ^ 2 := by
      rw [← sq_abs (U * Real.sin α - V * Real.sin β)]
      exact pow_le_pow_left₀ (abs_nonneg _) hdabs 2
    calc (U * Real.sin α - V * Real.sin β) ^ 2 ≤ (3 * |h / S|) ^ 2 := h1
      _ = 9 * (h / S) ^ 2 := by rw [mul_pow, sq_abs]; norm_num
  have hd1 : (U * Real.sin α - V * Real.sin β) ^ 2 ≤ 4 := sq_sub_le_four hu' hv'
  have hd := diff_le_one_sub_exp hd1 hd2 (sq_nonneg _) (by norm_num)
  rw [← exp_h] at hd
  have hb := comb_le (x := x) (y := y) rfl hE0 hE1 hu' hv' (by norm_num : (0 : ℝ) ≤ 4 + 9) hd
  have hK0pos : 0 < K0 := by rw [hK0]; exact Real.exp_pos _
  have hK0le : K0 ≤ Real.exp (1 / 4) := by
    rw [hK0]
    apply Real.exp_le_exp.mpr
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨N, hN⟩ : ∃ N, N = x ^ 2 + y ^ 2 + 2 * x * y * Real.exp (-(h ^ 2 / S ^ 2)) := ⟨_, rfl⟩
  rw [← hN] at hb hN0 ⊢
  have h1 : K0 * (x * (U * Real.sin α) + y * (V * Real.sin β)) ^ 2 ≤ K0 * (17 * N) :=
    mul_le_mul_of_nonneg_left (by linarith) hK0pos.le
  have h2 : K0 * (17 * N) ≤ Real.exp (1 / 4) * (17 * N) :=
    mul_le_mul_of_nonneg_right hK0le (by linarith)
  have h3 : 0 ≤ K0 * (x * (U * Real.cos α) + y * (V * Real.cos β)) ^ 2 :=
    mul_nonneg hK0pos.le (sq_nonneg _)
  linarith

/-! ## The primes -/

/-- `B₂(S) ≤ (16/3S²)·B(S/2)`. -/
lemma primeB2_le_B {S : ℝ} (hS : 0 < S) : primeB2 S ≤ 16 / (3 * S ^ 2) * primeB (S / 2) := by
  unfold primeB2 primeB
  rw [← tsum_mul_left]
  exact Summable.tsum_le_tsum (fun n => primeTerm2_le hS n) (summable_primeTerm2 hS)
    ((summable_primeTerm_zero (by positivity : (0 : ℝ) < S / 2)).mul_left _)

/-! ## The width -/

/-- `A₂ = C_ψ + log π + (22/3)·B(1) + 1`. -/
def A2 : ℝ := HalfNotchBound.Cpsi + Real.log Real.pi + 22 / 3 * primeB 1 + 1

/-- The cut `a₂ = e^{A₂}`. -/
def a2 : ℝ := Real.exp A2

/-- **The two-translate width** `S2adm = 9·log(1 + a₂)·e^{4a₂²} + 68√π·e^{1/4} + 2`. -/
def S2adm : ℝ :=
  9 * Real.log (1 + a2) * Real.exp (4 * a2 ^ 2) + 68 * Real.sqrt Real.pi * Real.exp (1 / 4) + 2

lemma a2_pos : 0 < a2 := Real.exp_pos _

lemma log_a2_nonneg : 0 ≤ Real.log (1 + a2) := Real.log_nonneg (by linarith [a2_pos])

lemma A2_le : A2 ≤ Real.log (1 + a2) := by
  have h : Real.log a2 ≤ Real.log (1 + a2) := Real.log_le_log a2_pos (by linarith [a2_pos])
  unfold a2 at h ⊢
  rwa [Real.log_exp] at h

lemma two_le_S2adm : 2 ≤ S2adm := by
  unfold S2adm
  have h1 : 0 ≤ 9 * Real.log (1 + a2) * Real.exp (4 * a2 ^ 2) :=
    mul_nonneg (mul_nonneg (by norm_num) log_a2_nonneg) (Real.exp_pos _).le
  have h2 : 0 ≤ 68 * Real.sqrt Real.pi * Real.exp (1 / 4) := by positivity
  linarith

lemma S2adm_pos : 0 < S2adm := lt_of_lt_of_le two_pos two_le_S2adm

/-- **The margin of the two-translate form**, at every width `S ≥ S2adm`, for every spectrum, with
no hypothesis: the form is at least `1/√π` times the norm `N`. -/
theorem two_translates_margin (Z : Spectrum ι) {S : ℝ} (hS : S2adm ≤ S) (m h x y : ℝ) :
    1 / Real.sqrt Real.pi * (x ^ 2 + y ^ 2 + 2 * x * y * Real.exp (-(h ^ 2 / S ^ 2)))
      ≤ x ^ 2 * k Z.γ S (m + h) + y ^ 2 * k Z.γ S (m - h)
        + 2 * x * y * Real.exp (-(h ^ 2 / S ^ 2)) * k Z.γ S m := by
  have h2S : 2 ≤ S := two_le_S2adm.trans hS
  have hS0 : 0 < S := by linarith
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hE0 : 0 ≤ Real.exp (-(h ^ 2 / S ^ 2)) := (Real.exp_pos _).le
  have hE1 : Real.exp (-(h ^ 2 / S ^ 2)) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    have : 0 ≤ h ^ 2 / S ^ 2 := by positivity
    linarith
  have hN0 := N_nonneg (x := x) (y := y) hE0 hE1
  have hlow := two_translates_lower Z (HandChain.explicitFormula_all Z) hS0 x y m h
  have harch := arch_two_all hS0 a2_pos m h x y
  have hpole := pole_two_all (by linarith : (1 : ℝ) ≤ S) m h x y
  unfold smoothPart at hlow
  have hB1 : primeB S ≤ primeB 1 := HalfNotchThreshold.primeB_anti' one_pos (by linarith)
  have hBh : primeB (S / 2) ≤ primeB 1 := HalfNotchThreshold.primeB_anti' one_pos (by linarith)
  have hB2 : S ^ 2 / 2 * primeB2 S ≤ 8 / 3 * primeB 1 := by
    have h1 := primeB2_le_B hS0
    have h3 : S ^ 2 / 2 * primeB2 S ≤ S ^ 2 / 2 * (16 / (3 * S ^ 2) * primeB (S / 2)) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have e : S ^ 2 / 2 * (16 / (3 * S ^ 2) * primeB (S / 2)) = 8 / 3 * primeB (S / 2) := by
      field_simp
      ring
    rw [e] at h3
    linarith
  have hX : 1 ≤ Real.log (1 + a2) - HalfNotchBound.Cpsi - Real.log Real.pi
      - 2 * (primeB S + S ^ 2 / 2 * primeB2 S) := by
    have := A2_le
    unfold A2 at this
    linarith
  have hwidth : 1 / Real.sqrt Real.pi ≤ S / (2 * Real.sqrt Real.pi)
      - 9 * Real.log (1 + a2) * Real.exp (4 * a2 ^ 2) / (2 * Real.sqrt Real.pi)
      - 34 * Real.exp (1 / 4) := by
    have e2 : S / (2 * Real.sqrt Real.pi)
        - 9 * Real.log (1 + a2) * Real.exp (4 * a2 ^ 2) / (2 * Real.sqrt Real.pi)
        - 34 * Real.exp (1 / 4)
        = (S - 9 * Real.log (1 + a2) * Real.exp (4 * a2 ^ 2)
          - 68 * Real.sqrt Real.pi * Real.exp (1 / 4)) / (2 * Real.sqrt Real.pi) := by
      field_simp
      ring
    rw [e2, show 1 / Real.sqrt Real.pi = 2 / (2 * Real.sqrt Real.pi) by field_simp]
    apply div_le_div_of_nonneg_right _ (by positivity)
    unfold S2adm at hS
    linarith
  obtain ⟨N, hN⟩ : ∃ N, N = x ^ 2 + y ^ 2 + 2 * x * y * Real.exp (-(h ^ 2 / S ^ 2)) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = primeB S + S ^ 2 / 2 * primeB2 S := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = S / (2 * Real.sqrt Real.pi) := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  have hSq : S / Real.sqrt Real.pi = 2 * q := by
    rw [hq]
    field_simp
  rw [← hN, ← hP, hSq, ← hq] at hlow
  rw [← hN, ← hq] at harch
  rw [← hN] at hpole hN0 ⊢
  rw [← hP] at hX
  rw [← hq] at hwidth
  have hqX := mul_le_mul_of_nonneg_left hX hq0
  rw [mul_one] at hqX
  have hfin : 0 ≤ (q * (Real.log (1 + a2) - HalfNotchBound.Cpsi - Real.log Real.pi - 2 * P)
      - 9 * Real.log (1 + a2) * Real.exp (4 * a2 ^ 2) / (2 * Real.sqrt Real.pi)
      - 34 * Real.exp (1 / 4) - 1 / Real.sqrt Real.pi) * N :=
    mul_nonneg (by linarith) hN0
  have hlogN : x ^ 2 * (q * Real.log Real.pi) + y ^ 2 * (q * Real.log Real.pi)
      + 2 * x * y * Real.exp (-(h ^ 2 / S ^ 2)) * (q * Real.log Real.pi)
      = q * Real.log Real.pi * N := by
    rw [hN]
    ring
  linarith [hfin, hlow, harch, hpole, hlogN]

/-- **The two-translate form is nonnegative at every centre**, at every width `S ≥ S2adm`, for
every spectrum, with no hypothesis. -/
theorem two_translates_free (Z : Spectrum ι) {S : ℝ} (hS : S2adm ≤ S) (m h x y : ℝ) :
    0 ≤ x ^ 2 * k Z.γ S (m + h) + y ^ 2 * k Z.γ S (m - h)
      + 2 * x * y * Real.exp (-(h ^ 2 / S ^ 2)) * k Z.γ S m := by
  have h1 := two_translates_margin Z hS m h x y
  have hE0 : 0 ≤ Real.exp (-(h ^ 2 / S ^ 2)) := (Real.exp_pos _).le
  have hE1 : Real.exp (-(h ^ 2 / S ^ 2)) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    have : 0 ≤ h ^ 2 / S ^ 2 := by positivity
    linarith
  have hN0 := N_nonneg (x := x) (y := y) hE0 hE1
  have hp : (0 : ℝ) ≤ 1 / Real.sqrt Real.pi := by positivity
  nlinarith [mul_nonneg hp hN0]

/-! ## Step 2: the tense hand, with no hypothesis -/

/-- **The hand is tense at every width `S ≥ S2adm`**, for every spectrum, with no hypothesis. -/
theorem taut_of_S2adm_le (Z : Spectrum ι) {S : ℝ} (hS : S2adm ≤ S) : ZeroTension.Taut Z S :=
  ZeroTension.taut_of_kform Z fun m h _ x y => two_translates_free Z hS m h x y

/-- **A tense width exists**, with no hypothesis: this discharges the hypothesis `hne` of `ZeroTension`. -/
theorem taut_nonempty (Z : Spectrum ι) :
    ({S : ℝ | 0 < S ∧ ZeroTension.Taut Z S}).Nonempty :=
  ⟨S2adm, S2adm_pos, taut_of_S2adm_le Z le_rfl⟩

/-- `Λ_R ≤ Λ_T ≤ S2adm`, with no hypothesis. -/
theorem lambdaT_le_S2adm (Z : Spectrum ι) :
    LambdaR Z.γ ≤ ZeroTension.LambdaT Z ∧ ZeroTension.LambdaT Z ≤ S2adm :=
  ⟨ZeroTension.lambdaR_le_lambdaT Z (taut_nonempty Z),
    csInf_le ⟨0, fun _ hx => hx.1.le⟩ ⟨S2adm_pos, taut_of_S2adm_le Z le_rfl⟩⟩

/-- **Zero tension is equivalent to RH**, with no hypothesis, for every spectrum. Neither side is
proved. -/
theorem lambdaT_eq_zero_iff_RH (Z : Spectrum ι) :
    ZeroTension.LambdaT Z = 0 ↔ RiemannHypothesis :=
  ZeroTension.lambdaT_eq_zero_iff_RH Z (taut_nonempty Z)

/-- Above the threshold the hand is tense, with no hypothesis. -/
theorem taut_of_lambdaT_lt (Z : Spectrum ι) {S : ℝ} (hS : ZeroTension.LambdaT Z < S) :
    ZeroTension.Taut Z S :=
  ZeroTension.taut_of_lambdaT_lt Z (taut_nonempty Z) hS

end Topimatic.TwoRays

