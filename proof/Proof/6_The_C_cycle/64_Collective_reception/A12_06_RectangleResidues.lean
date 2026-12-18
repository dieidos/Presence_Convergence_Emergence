/- Principal attachment: A12; location: Proof.
Used by the 33 anchors: A12, A13, AF, T1. -/
import Mathlib

/-!
# Towards `ExplicitFormula`, step E4: the zeros of a rectangle

`rectInt f z w` is the boundary integral of `f` on the rectangle with corners `z`, `w`, written as
Mathlib's `integral_boundary_rect_eq_zero_of_differentiableOn` writes it. Three results:
* `rectInt_inv`: for `ρ` strictly inside, the boundary integral of `(s - ρ)⁻¹` is `2πi`;
* `rectInt_residue`: for `h` entire, the boundary integral of `h(s)/(s - ρ)` is `2πi h(ρ)`;
* `rectInt_logDeriv_prod`: for `F = G · Π_{ρ ∈ L} (s - ρ)`, `G` entire without zero on the closed
  rectangle and `L` strictly inside, `∮ h F'/F = 2πi Σ_{ρ ∈ L} h(ρ)`.
The simple residue is no longer an argument.
Only Mathlib is imported. No `sorry`, no `axiom`.
-/

open Complex intervalIntegral
open scoped Interval

namespace Topimatic.EF

/-- The boundary integral of a rectangle, in Mathlib's orientation. -/
noncomputable def rectInt (f : ℂ → ℂ) (z w : ℂ) : ℂ :=
  (∫ x : ℝ in z.re..w.re, f (x + z.im * I)) - (∫ x : ℝ in z.re..w.re, f (x + w.im * I)) +
    I • (∫ y : ℝ in z.im..w.im, f (re w + y * I)) - I • (∫ y : ℝ in z.im..w.im, f (re z + y * I))

theorem rectInt_eq_zero {f : ℂ → ℂ} {z w : ℂ}
    (H : DifferentiableOn ℂ f ([[z.re, w.re]] ×ℂ [[z.im, w.im]])) : rectInt f z w = 0 :=
  integral_boundary_rect_eq_zero_of_differentiableOn f z w H

/-! ## Primitives of `1/u` along horizontal and vertical segments -/

lemma integral_inv_horiz (K : ℂ) (α β : ℝ) (hK : ∀ x : ℝ, (x : ℂ) + K ∈ slitPlane) :
    ∫ x : ℝ in α..β, ((x : ℂ) + K)⁻¹ = log ((β : ℂ) + K) - log ((α : ℂ) + K) := by
  have hd : ∀ x ∈ Set.uIcc α β,
      HasDerivAt (fun t : ℝ => log ((t : ℂ) + K)) (((x : ℂ) + K)⁻¹) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) + K) 1 x := by
      simpa using ((hasDerivAt_id x).ofReal_comp).add_const K
    simpa [one_div] using h1.clog_real (hK x)
  have hc : Continuous (fun x : ℝ => ((x : ℂ) + K)⁻¹) :=
    (continuous_ofReal.add continuous_const).inv₀ (fun x => slitPlane_ne_zero (hK x))
  exact integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)

lemma integral_inv_vert (K : ℂ) (α β : ℝ) (hK : ∀ y : ℝ, K + (y : ℂ) * I ∈ slitPlane) :
    I • ∫ y : ℝ in α..β, (K + (y : ℂ) * I)⁻¹ = log (K + (β : ℂ) * I) - log (K + (α : ℂ) * I) := by
  rw [smul_eq_mul]
  have hd : ∀ y ∈ Set.uIcc α β,
      HasDerivAt (fun t : ℝ => log (K + (t : ℂ) * I)) (I * (K + (y : ℂ) * I)⁻¹) y := by
    intro y _
    have h1 : HasDerivAt (fun t : ℝ => K + (t : ℂ) * I) I y := by
      simpa using (((hasDerivAt_id y).ofReal_comp).mul_const I).const_add K
    simpa [div_eq_mul_inv] using h1.clog_real (hK y)
  have hc : Continuous (fun y : ℝ => I * (K + (y : ℂ) * I)⁻¹) :=
    continuous_const.mul ((continuous_const.add (continuous_ofReal.mul continuous_const)).inv₀
      (fun y => slitPlane_ne_zero (hK y)))
  have h := integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)
  exact (intervalIntegral.integral_const_mul I _).symm.trans h

lemma integral_inv_vert_neg (K : ℂ) (α β : ℝ) (hK : ∀ y : ℝ, -(K + (y : ℂ) * I) ∈ slitPlane) :
    I • ∫ y : ℝ in α..β, (K + (y : ℂ) * I)⁻¹
      = log (-(K + (β : ℂ) * I)) - log (-(K + (α : ℂ) * I)) := by
  rw [smul_eq_mul]
  have hd : ∀ y ∈ Set.uIcc α β,
      HasDerivAt (fun t : ℝ => log (-(K + (t : ℂ) * I))) (I * (K + (y : ℂ) * I)⁻¹) y := by
    intro y _
    have h1 : HasDerivAt (fun t : ℝ => -(K + (t : ℂ) * I)) (-I) y :=
      ((((hasDerivAt_id y).ofReal_comp).mul_const I).const_add K).neg.congr_deriv (by simp)
    have h2 := h1.clog_real (hK y)
    have e : -I / -(K + (y : ℂ) * I) = I * (K + (y : ℂ) * I)⁻¹ := by
      rw [neg_div_neg_eq, div_eq_mul_inv]
    rwa [e] at h2
  have hne : ∀ y : ℝ, K + (y : ℂ) * I ≠ 0 := fun y h => by
    have := slitPlane_ne_zero (hK y); rw [h, neg_zero] at this; exact this rfl
  have hc : Continuous (fun y : ℝ => I * (K + (y : ℂ) * I)⁻¹) :=
    continuous_const.mul ((continuous_const.add (continuous_ofReal.mul continuous_const)).inv₀ hne)
  have h := integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)
  exact (intervalIntegral.integral_const_mul I _).symm.trans h

/-! ## Crossing the cut -/

lemma log_sub_log_neg {U : ℂ} (hU : 0 < U.im) : log U - log (-U) = Real.pi * I := by
  apply Complex.ext <;>
    simp [Complex.log_re, Complex.log_im, norm_neg, arg_neg_eq_arg_sub_pi_of_im_pos hU]

lemma log_neg_sub_log {V : ℂ} (hV : V.im < 0) : log (-V) - log V = Real.pi * I := by
  apply Complex.ext <;>
    simp [Complex.log_re, Complex.log_im, norm_neg, arg_neg_eq_arg_add_pi_of_im_neg hV]

/-! ## The boundary integral of `1/(s - ρ)` -/

/-- **`∮ 1/(s - ρ) = 2πi`** on a rectangle containing `ρ` strictly inside. -/
theorem rectInt_inv {ρ z w : ℂ} (ha : z.re < ρ.re) (hb : ρ.re < w.re) (hc : z.im < ρ.im)
    (hd : ρ.im < w.im) :
    rectInt (fun s => (s - ρ)⁻¹) z w = 2 * Real.pi * I := by
  unfold rectInt
  simp only []
  have r1 : ∀ x : ℂ, x + (z.im : ℂ) * I - ρ = x + ((z.im : ℂ) * I - ρ) := fun x => by ring
  have r2 : ∀ x : ℂ, x + (w.im : ℂ) * I - ρ = x + ((w.im : ℂ) * I - ρ) := fun x => by ring
  have r3 : ∀ y : ℂ, (w.re : ℂ) + y * I - ρ = ((w.re : ℂ) - ρ) + y * I := fun y => by ring
  have r4 : ∀ y : ℂ, (z.re : ℂ) + y * I - ρ = ((z.re : ℂ) - ρ) + y * I := fun y => by ring
  simp_rw [r1, r2, r3, r4]
  have hB1 := integral_inv_horiz ((z.im : ℂ) * I - ρ) z.re w.re (fun x => by
    rw [mem_slitPlane_iff]; right; simp; linarith)
  have hB2 := integral_inv_horiz ((w.im : ℂ) * I - ρ) z.re w.re (fun x => by
    rw [mem_slitPlane_iff]; right; simp; linarith)
  have hB3 := integral_inv_vert ((w.re : ℂ) - ρ) z.im w.im (fun y => by
    rw [mem_slitPlane_iff]; left; simp; linarith)
  have hB4 := integral_inv_vert_neg ((z.re : ℂ) - ρ) z.im w.im (fun y => by
    rw [mem_slitPlane_iff]; left; simp; linarith)
  rw [hB1, hB2, hB3, hB4]
  have hU : 0 < ((z.re : ℂ) + (w.im : ℂ) * I - ρ).im := by simp; linarith
  have hV : ((z.re : ℂ) + (z.im : ℂ) * I - ρ).im < 0 := by simp; linarith
  have h1 := log_sub_log_neg hU
  have h2 := log_neg_sub_log hV
  have e1 : (z.re : ℂ) + ((w.im : ℂ) * I - ρ) = (z.re : ℂ) + (w.im : ℂ) * I - ρ := by ring
  have e2 : (z.re : ℂ) + ((z.im : ℂ) * I - ρ) = (z.re : ℂ) + (z.im : ℂ) * I - ρ := by ring
  have e3 : (z.re : ℂ) - ρ + (w.im : ℂ) * I = (z.re : ℂ) + (w.im : ℂ) * I - ρ := by ring
  have e4 : (z.re : ℂ) - ρ + (z.im : ℂ) * I = (z.re : ℂ) + (z.im : ℂ) * I - ρ := by ring
  have e5 : (w.re : ℂ) + ((w.im : ℂ) * I - ρ) = (w.re : ℂ) - ρ + (w.im : ℂ) * I := by ring
  have e6 : (w.re : ℂ) + ((z.im : ℂ) * I - ρ) = (w.re : ℂ) - ρ + (z.im : ℂ) * I := by ring
  rw [e1, e2, e3, e4, e5, e6]
  linear_combination h1 + h2

/-! ## A simple residue -/

/-- **`∮ h(s)/(s - ρ) = 2πi h(ρ)`** for `h` entire and `ρ` strictly inside the rectangle. -/
theorem rectInt_residue {h : ℂ → ℂ} (hh : Differentiable ℂ h) {ρ z w : ℂ} (ha : z.re < ρ.re)
    (hb : ρ.re < w.re) (hc : z.im < ρ.im) (hd : ρ.im < w.im) :
    rectInt (fun s => h s * (s - ρ)⁻¹) z w = 2 * Real.pi * I * h ρ := by
  set g := dslope h ρ with hg
  have hgd : Differentiable ℂ g := by
    intro s
    have := (differentiableOn_dslope (f := h) (c := ρ) (s := Set.univ) Filter.univ_mem).mpr
      hh.differentiableOn
    exact (this s (Set.mem_univ s)).differentiableAt Filter.univ_mem
  have hgc : Continuous g := hgd.continuous
  have key : ∀ s : ℂ, s ≠ ρ → h s * (s - ρ)⁻¹ = g s + h ρ * (s - ρ)⁻¹ := by
    intro s hs
    have hs' : s - ρ ≠ 0 := sub_ne_zero.mpr hs
    rw [hg, dslope_of_ne _ hs, slope_def_field]
    field_simp
    ring
  have n1 : ∀ x : ℝ, (x : ℂ) + (z.im : ℂ) * I ≠ ρ := fun x e => by
    have := congrArg Complex.im e; simp at this; linarith
  have n2 : ∀ x : ℝ, (x : ℂ) + (w.im : ℂ) * I ≠ ρ := fun x e => by
    have := congrArg Complex.im e; simp at this; linarith
  have n3 : ∀ y : ℝ, (w.re : ℂ) + (y : ℂ) * I ≠ ρ := fun y e => by
    have := congrArg Complex.re e; simp at this; linarith
  have n4 : ∀ y : ℝ, (z.re : ℂ) + (y : ℂ) * I ≠ ρ := fun y e => by
    have := congrArg Complex.re e; simp at this; linarith
  have hrect := rectInt_eq_zero (f := g) (z := z) (w := w) hgd.differentiableOn
  have hinv := rectInt_inv ha hb hc hd
  unfold rectInt at hrect hinv ⊢
  simp only [] at hinv ⊢
  have cg : ∀ (u v : ℂ), Continuous (fun t : ℝ => g ((t : ℂ) * u + v)) := fun u v =>
    hgc.comp ((continuous_ofReal.mul continuous_const).add continuous_const)
  have ci : ∀ (F : ℝ → ℂ), Continuous F → (∀ t, F t ≠ ρ) → Continuous (fun t => (F t - ρ)⁻¹) :=
    fun F hF hne => (hF.sub continuous_const).inv₀ (fun t => sub_ne_zero.mpr (hne t))
  have s1 : (fun x : ℝ => h ((x : ℂ) + (z.im : ℂ) * I) * ((x : ℂ) + (z.im : ℂ) * I - ρ)⁻¹)
      = fun x : ℝ => g ((x : ℂ) + (z.im : ℂ) * I) + h ρ * ((x : ℂ) + (z.im : ℂ) * I - ρ)⁻¹ :=
    funext fun x => key _ (n1 x)
  have s2 : (fun x : ℝ => h ((x : ℂ) + (w.im : ℂ) * I) * ((x : ℂ) + (w.im : ℂ) * I - ρ)⁻¹)
      = fun x : ℝ => g ((x : ℂ) + (w.im : ℂ) * I) + h ρ * ((x : ℂ) + (w.im : ℂ) * I - ρ)⁻¹ :=
    funext fun x => key _ (n2 x)
  have s3 : (fun y : ℝ => h ((w.re : ℂ) + (y : ℂ) * I) * ((w.re : ℂ) + (y : ℂ) * I - ρ)⁻¹)
      = fun y : ℝ => g ((w.re : ℂ) + (y : ℂ) * I) + h ρ * ((w.re : ℂ) + (y : ℂ) * I - ρ)⁻¹ :=
    funext fun y => key _ (n3 y)
  have s4 : (fun y : ℝ => h ((z.re : ℂ) + (y : ℂ) * I) * ((z.re : ℂ) + (y : ℂ) * I - ρ)⁻¹)
      = fun y : ℝ => g ((z.re : ℂ) + (y : ℂ) * I) + h ρ * ((z.re : ℂ) + (y : ℂ) * I - ρ)⁻¹ :=
    funext fun y => key _ (n4 y)
  rw [s1, s2, s3, s4]
  have gc1 : Continuous (fun x : ℝ => g ((x : ℂ) + (z.im : ℂ) * I)) := by
    simpa using cg 1 ((z.im : ℂ) * I)
  have gc2 : Continuous (fun x : ℝ => g ((x : ℂ) + (w.im : ℂ) * I)) := by
    simpa using cg 1 ((w.im : ℂ) * I)
  have gc3 : Continuous (fun y : ℝ => g ((w.re : ℂ) + (y : ℂ) * I)) := by
    have := cg I (w.re : ℂ); simpa [add_comm] using this
  have gc4 : Continuous (fun y : ℝ => g ((z.re : ℂ) + (y : ℂ) * I)) := by
    have := cg I (z.re : ℂ); simpa [add_comm] using this
  have ic1 := ci (fun x : ℝ => (x : ℂ) + (z.im : ℂ) * I) (by fun_prop) n1
  have ic2 := ci (fun x : ℝ => (x : ℂ) + (w.im : ℂ) * I) (by fun_prop) n2
  have ic3 := ci (fun y : ℝ => (w.re : ℂ) + (y : ℂ) * I) (by fun_prop) n3
  have ic4 := ci (fun y : ℝ => (z.re : ℂ) + (y : ℂ) * I) (by fun_prop) n4
  rw [intervalIntegral.integral_add (gc1.intervalIntegrable _ _)
      ((ic1.const_mul (h ρ)).intervalIntegrable _ _),
    intervalIntegral.integral_add (gc2.intervalIntegrable _ _)
      ((ic2.const_mul (h ρ)).intervalIntegrable _ _),
    intervalIntegral.integral_add (gc3.intervalIntegrable _ _)
      ((ic3.const_mul (h ρ)).intervalIntegrable _ _),
    intervalIntegral.integral_add (gc4.intervalIntegrable _ _)
      ((ic4.const_mul (h ρ)).intervalIntegrable _ _)]
  simp only [smul_eq_mul] at hrect hinv ⊢
  have m1 : ∫ x : ℝ in z.re..w.re, h ρ * ((x : ℂ) + (z.im : ℂ) * I - ρ)⁻¹
      = h ρ * ∫ x : ℝ in z.re..w.re, ((x : ℂ) + (z.im : ℂ) * I - ρ)⁻¹ :=
    intervalIntegral.integral_const_mul _ _
  have m2 : ∫ x : ℝ in z.re..w.re, h ρ * ((x : ℂ) + (w.im : ℂ) * I - ρ)⁻¹
      = h ρ * ∫ x : ℝ in z.re..w.re, ((x : ℂ) + (w.im : ℂ) * I - ρ)⁻¹ :=
    intervalIntegral.integral_const_mul _ _
  have m3 : ∫ y : ℝ in z.im..w.im, h ρ * ((w.re : ℂ) + (y : ℂ) * I - ρ)⁻¹
      = h ρ * ∫ y : ℝ in z.im..w.im, ((w.re : ℂ) + (y : ℂ) * I - ρ)⁻¹ :=
    intervalIntegral.integral_const_mul _ _
  have m4 : ∫ y : ℝ in z.im..w.im, h ρ * ((z.re : ℂ) + (y : ℂ) * I - ρ)⁻¹
      = h ρ * ∫ y : ℝ in z.im..w.im, ((z.re : ℂ) + (y : ℂ) * I - ρ)⁻¹ :=
    intervalIntegral.integral_const_mul _ _
  linear_combination hrect + h ρ * hinv + m1 - m2 + I * m3 - I * m4

/-! ## All the zeros of a rectangle -/

/-- The four sides are integrable. -/
structure RectIntegrable (f : ℂ → ℂ) (z w : ℂ) : Prop where
  bot : IntervalIntegrable (fun x : ℝ => f (x + z.im * I)) MeasureTheory.volume z.re w.re
  top : IntervalIntegrable (fun x : ℝ => f (x + w.im * I)) MeasureTheory.volume z.re w.re
  right : IntervalIntegrable (fun y : ℝ => f (re w + y * I)) MeasureTheory.volume z.im w.im
  left : IntervalIntegrable (fun y : ℝ => f (re z + y * I)) MeasureTheory.volume z.im w.im

/-- Points of the boundary: on a horizontal side or on a vertical side. -/
def OnBoundary (z w s : ℂ) : Prop :=
  (s.re ∈ Set.uIcc z.re w.re ∧ (s.im = z.im ∨ s.im = w.im)) ∨
    (s.im ∈ Set.uIcc z.im w.im ∧ (s.re = z.re ∨ s.re = w.re))

lemma rectIntegrable_of_continuousAt {f : ℂ → ℂ} {z w : ℂ}
    (hf : ∀ s, OnBoundary z w s → ContinuousAt f s) : RectIntegrable f z w := by
  have hseg : ∀ (g : ℝ → ℂ) (a b : ℝ), Continuous g → (∀ t ∈ Set.uIcc a b, OnBoundary z w (g t)) →
      IntervalIntegrable (fun t => f (g t)) MeasureTheory.volume a b := by
    intro g a b hg hB
    refine ContinuousOn.intervalIntegrable ?_
    intro t ht
    exact ((hf _ (hB t ht)).comp hg.continuousAt).continuousWithinAt
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine hseg (fun x : ℝ => (x : ℂ) + (z.im : ℂ) * I) _ _ (by fun_prop) fun t ht => ?_
    left; exact ⟨by simpa using ht, Or.inl (by simp)⟩
  · refine hseg (fun x : ℝ => (x : ℂ) + (w.im : ℂ) * I) _ _ (by fun_prop) fun t ht => ?_
    left; exact ⟨by simpa using ht, Or.inr (by simp)⟩
  · refine hseg (fun y : ℝ => (w.re : ℂ) + (y : ℂ) * I) _ _ (by fun_prop) fun t ht => ?_
    right; exact ⟨by simpa using ht, Or.inr (by simp)⟩
  · refine hseg (fun y : ℝ => (z.re : ℂ) + (y : ℂ) * I) _ _ (by fun_prop) fun t ht => ?_
    right; exact ⟨by simpa using ht, Or.inl (by simp)⟩

lemma rectInt_add {f g : ℂ → ℂ} {z w : ℂ} (hf : RectIntegrable f z w)
    (hg : RectIntegrable g z w) :
    rectInt (fun s => f s + g s) z w = rectInt f z w + rectInt g z w := by
  unfold rectInt
  rw [intervalIntegral.integral_add hf.bot hg.bot, intervalIntegral.integral_add hf.top hg.top,
    intervalIntegral.integral_add hf.right hg.right, intervalIntegral.integral_add hf.left hg.left]
  simp only [smul_eq_mul]
  ring

lemma rectInt_congr {f g : ℂ → ℂ} {z w : ℂ} (h : ∀ s, OnBoundary z w s → f s = g s) :
    rectInt f z w = rectInt g z w := by
  unfold rectInt
  have hb : ∀ x ∈ Set.uIcc z.re w.re, f ((x : ℂ) + (z.im : ℂ) * I) = g ((x : ℂ) + (z.im : ℂ) * I) :=
    fun x hx => h _ (Or.inl ⟨by simpa using hx, Or.inl (by simp)⟩)
  have ht : ∀ x ∈ Set.uIcc z.re w.re, f ((x : ℂ) + (w.im : ℂ) * I) = g ((x : ℂ) + (w.im : ℂ) * I) :=
    fun x hx => h _ (Or.inl ⟨by simpa using hx, Or.inr (by simp)⟩)
  have hr : ∀ y ∈ Set.uIcc z.im w.im, f ((w.re : ℂ) + (y : ℂ) * I) = g ((w.re : ℂ) + (y : ℂ) * I) :=
    fun y hy => h _ (Or.inr ⟨by simpa using hy, Or.inr (by simp)⟩)
  have hl : ∀ y ∈ Set.uIcc z.im w.im, f ((z.re : ℂ) + (y : ℂ) * I) = g ((z.re : ℂ) + (y : ℂ) * I) :=
    fun y hy => h _ (Or.inr ⟨by simpa using hy, Or.inl (by simp)⟩)
  rw [intervalIntegral.integral_congr hb, intervalIntegral.integral_congr ht,
    intervalIntegral.integral_congr hr, intervalIntegral.integral_congr hl]

/-- A point strictly inside is not on the boundary. -/
lemma ne_of_inside {ρ z w s : ℂ} (ha : z.re < ρ.re) (hb : ρ.re < w.re) (hc : z.im < ρ.im)
    (hd : ρ.im < w.im) (hs : OnBoundary z w s) : s ≠ ρ := by
  rintro rfl
  rcases hs with ⟨_, h | h⟩ | ⟨_, h | h⟩ <;> linarith

/-! ## The logarithmic derivative of `G · Π (s - ρ)` -/

/-- `Π_{ρ ∈ L} (s - ρ)`. -/
noncomputable def polyL (L : List ℂ) (s : ℂ) : ℂ := (L.map (fun ρ => s - ρ)).prod

lemma polyL_cons (ρ : ℂ) (L : List ℂ) (s : ℂ) : polyL (ρ :: L) s = (s - ρ) * polyL L s := by
  simp [polyL]

lemma differentiable_polyL (L : List ℂ) : Differentiable ℂ (polyL L) := by
  induction L with
  | nil =>
    have e : polyL [] = fun _ => (1 : ℂ) := funext fun s => by simp [polyL]
    rw [e]; exact differentiable_const 1
  | cons ρ L ih =>
    have e : polyL (ρ :: L) = fun s => (s - ρ) * polyL L s := funext (polyL_cons ρ L)
    rw [e]
    exact (differentiable_id.sub_const ρ).mul ih

lemma polyL_ne_zero {L : List ℂ} {s : ℂ} (h : ∀ ρ ∈ L, s ≠ ρ) : polyL L s ≠ 0 := by
  induction L with
  | nil => simp [polyL]
  | cons ρ L ih =>
    rw [polyL_cons]
    exact mul_ne_zero (sub_ne_zero.mpr (h ρ (by simp)))
      (ih fun r hr => h r (List.mem_cons_of_mem ρ hr))

/-- `logDeriv (G · Π (· - ρ)) = logDeriv G + Σ 1/(s - ρ)` away from the zeros. -/
lemma logDeriv_prod_list {G : ℂ → ℂ} (hG : Differentiable ℂ G) (L : List ℂ) {s : ℂ}
    (hGs : G s ≠ 0) (hs : ∀ ρ ∈ L, s ≠ ρ) :
    logDeriv (fun u => G u * polyL L u) s
      = logDeriv G s + (L.map (fun ρ => (s - ρ)⁻¹)).sum := by
  induction L with
  | nil =>
    simp [polyL]
  | cons ρ L ih =>
    have hs' : ∀ r ∈ L, s ≠ r := fun r hr => hs r (List.mem_cons_of_mem ρ hr)
    have hsρ : s - ρ ≠ 0 := sub_ne_zero.mpr (hs ρ (by simp))
    have e : (fun u => G u * polyL (ρ :: L) u) = fun u => (u - ρ) * (G u * polyL L u) := by
      funext u; rw [polyL_cons]; ring
    rw [e, logDeriv_mul (f := fun u : ℂ => u - ρ) (g := fun u => G u * polyL L u) s hsρ
      (mul_ne_zero hGs (polyL_ne_zero hs'))
      ((differentiable_id.sub_const ρ) s) ((hG.mul (differentiable_polyL L)) s), ih hs']
    have h1 : logDeriv (fun u : ℂ => u - ρ) s = (s - ρ)⁻¹ := by
      rw [logDeriv_apply]
      have hd : HasDerivAt (fun u : ℂ => u - ρ) 1 s := (hasDerivAt_id s).sub_const ρ
      rw [hd.deriv, one_div]
    rw [h1]
    simp only [List.map_cons, List.sum_cons]
    ring

/-! ## The residue sum on a rectangle -/

/-- **The residue sum.** The simple residue is `rectInt_residue`. -/
theorem rectInt_logDeriv_prod {z w : ℂ} {h G : ℂ → ℂ} (hh : Differentiable ℂ h) (hG : Differentiable ℂ G)
    (hG0 : ∀ s ∈ [[z.re, w.re]] ×ℂ [[z.im, w.im]], G s ≠ 0)
    (L : List ℂ) (hL : ∀ ρ ∈ L, z.re < ρ.re ∧ ρ.re < w.re ∧ z.im < ρ.im ∧ ρ.im < w.im) :
    rectInt (fun s => h s * logDeriv (fun u => G u * polyL L u) s) z w
      = 2 * Real.pi * I * (L.map h).sum := by
  -- the boundary lies in the closed rectangle
  have hBR : ∀ s, OnBoundary z w s → s ∈ [[z.re, w.re]] ×ℂ [[z.im, w.im]] := by
    intro s hs
    rcases hs with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
    · refine ⟨h1, ?_⟩; show s.im ∈ [[z.im, w.im]]; rw [h2]; exact Set.left_mem_uIcc
    · refine ⟨h1, ?_⟩; show s.im ∈ [[z.im, w.im]]; rw [h2]; exact Set.right_mem_uIcc
    · refine ⟨?_, h1⟩; show s.re ∈ [[z.re, w.re]]; rw [h2]; exact Set.left_mem_uIcc
    · refine ⟨?_, h1⟩; show s.re ∈ [[z.re, w.re]]; rw [h2]; exact Set.right_mem_uIcc
  have hGd : ∀ s, DifferentiableAt ℂ (deriv G) s := fun s =>
    ((hG.analyticAt s).deriv).differentiableAt
  induction L with
  | nil =>
    have e : (fun s => h s * logDeriv (fun u => G u * polyL [] u) s)
        = fun s => h s * (deriv G s / G s) := by
      funext s; simp [polyL, logDeriv_apply]
    rw [e]
    simp only [List.map_nil, List.sum_nil, mul_zero]
    unfold rectInt
    refine integral_boundary_rect_eq_zero_of_differentiableOn
      (fun s => h s * (deriv G s / G s)) z w ?_
    intro s hs
    exact (hh s).differentiableWithinAt.mul
      (((hGd s).div (hG s) (hG0 s hs)).differentiableWithinAt)
  | cons ρ L ih =>
    obtain ⟨ha, hb, hc, hd⟩ := hL ρ (by simp)
    have hL' : ∀ r ∈ L, z.re < r.re ∧ r.re < w.re ∧ z.im < r.im ∧ r.im < w.im :=
      fun r hr => hL r (List.mem_cons_of_mem ρ hr)
    -- on the boundary, split off the factor `s - ρ`
    have hsplit : ∀ s, OnBoundary z w s →
        h s * logDeriv (fun u => G u * polyL (ρ :: L) u) s
          = h s * logDeriv (fun u => G u * polyL L u) s + h s * (s - ρ)⁻¹ := by
      intro s hs
      have hne : ∀ r ∈ ρ :: L, s ≠ r := fun r hr => by
        obtain ⟨a1, a2, a3, a4⟩ := hL r hr
        exact ne_of_inside a1 a2 a3 a4 hs
      have hne' : ∀ r ∈ L, s ≠ r := fun r hr => hne r (List.mem_cons_of_mem ρ hr)
      rw [logDeriv_prod_list hG (ρ :: L) (hG0 s (hBR s hs)) hne,
        logDeriv_prod_list hG L (hG0 s (hBR s hs)) hne']
      simp only [List.map_cons, List.sum_cons]
      ring
    rw [rectInt_congr hsplit]
    -- integrability of both parts on the boundary
    have hint1 : RectIntegrable (fun s => h s * logDeriv (fun u => G u * polyL L u) s) z w := by
      refine rectIntegrable_of_continuousAt fun s hs => ?_
      have hne' : ∀ r ∈ L, s ≠ r := fun r hr => by
        obtain ⟨a1, a2, a3, a4⟩ := hL' r hr
        exact ne_of_inside a1 a2 a3 a4 hs
      have hF : Differentiable ℂ (fun u => G u * polyL L u) := hG.mul (differentiable_polyL L)
      have hFs : G s * polyL L s ≠ 0 := mul_ne_zero (hG0 s (hBR s hs)) (polyL_ne_zero hne')
      have hFd : DifferentiableAt ℂ (deriv (fun u => G u * polyL L u)) s :=
        ((hF.analyticAt s).deriv).differentiableAt
      have : ContinuousAt (fun u => deriv (fun u => G u * polyL L u) u / (G u * polyL L u)) s :=
        hFd.continuousAt.div (hF s).continuousAt hFs
      simpa [logDeriv_apply] using (hh s).continuousAt.mul this
    have hint2 : RectIntegrable (fun s => h s * (s - ρ)⁻¹) z w := by
      refine rectIntegrable_of_continuousAt fun s hs => ?_
      have hne := ne_of_inside ha hb hc hd hs
      exact (hh s).continuousAt.mul
        ((continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.mpr hne))
    rw [rectInt_add hint1 hint2, ih hL', rectInt_residue hh ha hb hc hd]
    simp only [List.map_cons, List.sum_cons]
    ring

end Topimatic.EF

