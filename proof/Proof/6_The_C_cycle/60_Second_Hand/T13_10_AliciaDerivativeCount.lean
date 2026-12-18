/- Second Hand (cycle C, reception); vertex served: T13 (counting), with T8 for the orders.
Principal attachment: T13; location: Proof.
The count of the zeros of the derivative on the contour of any verification rectangle.
* The argument principle for any entire function on any rectangle with a zero-free
  boundary: the contour integral of the logarithmic derivative is `2πi` times the sum of the
  orders of the zeros inside (`rectInt_logDeriv_eq_sum`); a zero integral leaves no zero in
  the closed rectangle (`no_zero_of_winding_zero`).
* `(s-1)ζ(s)` is entire once its value at `s = 1` is set to its limit `1`
  (`differentiable_entireRegularized`); off `s = 1` it is the function `regularized` of the
  engine's contours.
* **The receipt of simplicity.** If the derivative `d/ds[(s-1)ζ(s)]` does not vanish on the
  contour of a verification rectangle and its normalized winding there is zero, every zero of ζ in the cell
  is simple (`simple_of_derivative_winding`), whatever the half-width, the base and the cut.
Simplicity does not place a zero on the line: the mirror image of a simple zero is simple.
It is not an equivalence to the Riemann hypothesis.
Imported by Part 008; not a step of the path. -/
import Proof.«6_The_C_cycle».«60_Second_Hand».T13_09_AliciaVerificationRectangleCount

noncomputable section
open Complex Filter Topology Set
open scoped Interval
namespace Topimatic.AliciaVerificationRectangle
open AliciaContourPanels

/-! ## The argument principle for any entire function -/

/-- The closed rectangle of corners `z` and `w`. -/
abbrev Rect (z w : ℂ) : Set ℂ := [[z.re, w.re]] ×ℂ [[z.im, w.im]]

/-- An entire function that does not vanish somewhere has finite order everywhere. -/
theorem order_ne_top_of_ne {F : ℂ → ℂ} (hF : Differentiable ℂ F) {p : ℂ} (hp : F p ≠ 0)
    (z : ℂ) : analyticOrderAt F z ≠ ⊤ := by
  have h0 : analyticOrderAt F p = 0 := (hF.analyticAt p).analyticOrderAt_eq_zero.mpr hp
  exact AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected (U := Set.univ)
    (fun z _ => hF.analyticAt z) isPreconnected_univ (Set.mem_univ p) (Set.mem_univ z)
    (by rw [h0]; simp)

/-- Its zeros are isolated. -/
theorem eventually_ne_zero {F : ℂ → ℂ} (hF : Differentiable ℂ F) {p : ℂ} (hp : F p ≠ 0)
    (z : ℂ) : ∀ᶠ s in 𝓝[≠] z, F s ≠ 0 :=
  (hF.analyticAt z).eventually_eq_zero_or_eventually_ne_zero.resolve_left
    (fun h => order_ne_top_of_ne hF hp z (analyticOrderAt_eq_top.mpr h))

/-- Its zeros in a compact set are finitely many. -/
theorem zeros_finite {F : ℂ → ℂ} (hF : Differentiable ℂ F) {p : ℂ} (hp : F p ≠ 0)
    {K : Set ℂ} (hK : IsCompact K) : {s | s ∈ K ∧ F s = 0}.Finite := by
  apply IsCompact.finite
  · exact hK.inter_right (isClosed_eq hF.continuous continuous_const)
  · rw [isDiscrete_iff_nhdsNE]
    intro x _
    rw [Filter.inf_principal_eq_bot]
    filter_upwards [eventually_ne_zero hF hp x] with s hs h using hs h.2

theorem isCompact_rect (z w : ℂ) : IsCompact (Rect z w) :=
  isCompact_uIcc.reProdIm isCompact_uIcc

private lemma length_eq_sum_count (L : List ℂ) (Zs : Finset ℂ) (h : ∀ ρ ∈ L, ρ ∈ Zs) :
    L.length = ∑ ρ ∈ Zs, L.count ρ := by
  have sub : L.toFinset ⊆ Zs := fun ρ hρ => h ρ (List.mem_toFinset.mp hρ)
  rw [← Finset.sum_subset sub (fun ρ _ hρ =>
    List.count_eq_zero.mpr (fun m => hρ (List.mem_toFinset.mpr m)))]
  simp

/-- A zero of the closed rectangle that is not on the boundary is strictly inside. -/
private lemma strictly_inside {z w s : ℂ} (hre : z.re ≤ w.re) (him : z.im ≤ w.im)
    (hs : s ∈ Rect z w) (off : ¬ EF.OnBoundary z w s) :
    z.re < s.re ∧ s.re < w.re ∧ z.im < s.im ∧ s.im < w.im := by
  have h1 : s.re ∈ Set.Icc z.re w.re := Set.uIcc_of_le hre ▸ hs.1
  have h2 : s.im ∈ Set.Icc z.im w.im := Set.uIcc_of_le him ▸ hs.2
  exact ⟨h1.1.lt_of_ne (fun e => off (.inr ⟨hs.2, .inl e.symm⟩)),
    h1.2.lt_of_ne (fun e => off (.inr ⟨hs.2, .inr e⟩)),
    h2.1.lt_of_ne (fun e => off (.inl ⟨hs.1, .inl e.symm⟩)),
    h2.2.lt_of_ne (fun e => off (.inl ⟨hs.1, .inr e⟩))⟩

/-- **The argument principle on any rectangle, for any entire function.** -/
theorem rectInt_logDeriv_eq_sum {F : ℂ → ℂ} (hF : Differentiable ℂ F) {z w : ℂ}
    (hre : z.re ≤ w.re) (him : z.im ≤ w.im)
    (clear : ∀ s, EF.OnBoundary z w s → F s ≠ 0)
    (Zs : Finset ℂ) (hZs : ∀ s, s ∈ Zs ↔ s ∈ Rect z w ∧ F s = 0) :
    EF.rectInt (logDeriv F) z w =
      2 * Real.pi * I * ((∑ ρ ∈ Zs, (analyticOrderAt F ρ).toNat : ℕ) : ℂ) := by
  have hp : F z ≠ 0 := clear z (.inl ⟨Set.left_mem_uIcc, .inl rfl⟩)
  obtain ⟨G, L, hGd, hG0, hLZ, hFG, hcount⟩ := EF5a.factor (Rect z w) Zs _ F hF
    (fun s hs h => (hZs s).mpr ⟨hs, h⟩) (fun ρ _ => order_ne_top_of_ne hF hp ρ) rfl
  have hL : ∀ ρ ∈ L, z.re < ρ.re ∧ ρ.re < w.re ∧ z.im < ρ.im ∧ ρ.im < w.im := by
    intro ρ hρ
    obtain ⟨box, zero⟩ := (hZs ρ).mp (hLZ ρ hρ)
    exact strictly_inside hre him box (fun hb => clear ρ hb zero)
  have key := EF.rectInt_logDeriv_prod (h := fun _ => (1 : ℂ)) (differentiable_const _) hGd
    hG0 L hL
  have hFeq : F = fun u => G u * EF.polyL L u := funext fun s => (hFG s).trans rfl
  have e1 : EF.rectInt (logDeriv F) z w =
      EF.rectInt (fun s => (fun _ => (1 : ℂ)) s * logDeriv (fun u => G u * EF.polyL L u) s) z w := by
    rw [← hFeq]
    simp only [one_mul]
  rw [e1, key, ← Finset.sum_congr rfl hcount, ← length_eq_sum_count L Zs hLZ]
  simp

/-- **A zero winding leaves no zero.** For an entire function with a zero-free boundary, a
zero contour integral of the logarithmic derivative leaves no zero in the closed rectangle. -/
theorem no_zero_of_winding_zero {F : ℂ → ℂ} (hF : Differentiable ℂ F) {z w : ℂ}
    (hre : z.re ≤ w.re) (him : z.im ≤ w.im)
    (clear : ∀ s, EF.OnBoundary z w s → F s ≠ 0)
    (zero : EF.rectInt (logDeriv F) z w = 0) :
    ∀ s ∈ Rect z w, F s ≠ 0 := by
  intro s hs hFs
  have hp : F z ≠ 0 := clear z (.inl ⟨Set.left_mem_uIcc, .inl rfl⟩)
  let Zs := (zeros_finite hF hp (isCompact_rect z w)).toFinset
  have hZs : ∀ s, s ∈ Zs ↔ s ∈ Rect z w ∧ F s = 0 := fun s => by
    simp [Zs]
  have sum := rectInt_logDeriv_eq_sum hF hre him clear Zs hZs
  rw [zero] at sum
  have two : (2 * Real.pi * I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have nat : ∑ ρ ∈ Zs, (analyticOrderAt F ρ).toNat = 0 := by
    exact_mod_cast (mul_eq_zero.mp sum.symm).resolve_left two
  have term := (Finset.sum_eq_zero_iff.mp nat) s ((hZs s).mpr ⟨hs, hFs⟩)
  have pos : analyticOrderAt F s ≠ 0 := fun h0 =>
    ((hF.analyticAt s).analyticOrderAt_eq_zero.mp h0) hFs
  rcases ENat.toNat_eq_zero.mp term with h | h
  · exact pos h
  · exact order_ne_top_of_ne hF hp s h

/-- A zero where the derivative does not vanish is simple. -/
theorem order_one_of_deriv_ne {F : ℂ → ℂ} (hF : Differentiable ℂ F) {ρ : ℂ}
    (h0 : F ρ = 0) (h1 : deriv F ρ ≠ 0) : analyticOrderAt F ρ = 1 := by
  have hd := EF5a.differentiable_dslope hF ρ
  have hdec : F = (fun s : ℂ => s - ρ) * dslope F ρ := funext fun s => by
    have := sub_smul_dslope F ρ s
    rw [smul_eq_mul, h0, sub_zero] at this
    exact this.symm
  rw [hdec, analyticOrderAt_mul (by fun_prop) (hd.analyticAt ρ), EF5a.order_lin, if_pos rfl,
    (hd.analyticAt ρ).analyticOrderAt_eq_zero.mpr (by rwa [dslope_same]), add_zero]

/-! ## `(s-1)ζ(s)` as an entire function -/

/-- `(s-1)ζ(s)`, with its limit `1` at `s = 1`. -/
def entireRegularized : ℂ → ℂ := Function.update regularized 1 1

theorem entireRegularized_eventuallyEq {s : ℂ} (hs : s ≠ 1) :
    entireRegularized =ᶠ[𝓝 s] regularized := by
  filter_upwards [isOpen_ne.mem_nhds hs] with u hu
  exact Function.update_of_ne hu _ _

theorem differentiable_entireRegularized : Differentiable ℂ entireRegularized := by
  have off : ∀ t : ℂ, t ≠ 1 → DifferentiableAt ℂ entireRegularized t := fun t ht => by
    have : DifferentiableAt ℂ regularized t :=
      (by fun_prop : DifferentiableAt ℂ (fun z : ℂ => z - 1) t).mul
        (differentiableAt_riemannZeta ht)
    exact this.congr_of_eventuallyEq (entireRegularized_eventuallyEq ht)
  intro s
  rcases ne_or_eq s 1 with hs | rfl
  · exact off s hs
  refine (analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_).differentiableAt
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact off t ht
  · rw [entireRegularized, continuousAt_update_same]
    exact riemannZeta_residue_one

theorem differentiable_deriv_entireRegularized :
    Differentiable ℂ (deriv entireRegularized) := fun s =>
  ((differentiable_entireRegularized.analyticAt s).deriv).differentiableAt

/-! ## The receipt of simplicity, for every verification rectangle -/

private lemma rect_im_pos {w a t : ℝ} (ha : 0 < a) (hat : a ≤ t) {s : ℂ}
    (hs : s ∈ Rect (cornerLo w a) (cornerHi w t)) : 0 < s.im := by
  have h2 : s.im ∈ Set.Icc a t := Set.uIcc_of_le hat ▸ hs.2
  exact lt_of_lt_of_le ha h2.1

private lemma ne_one_of_im_pos {s : ℂ} (h : 0 < s.im) : s ≠ 1 := by
  rintro rfl
  simp at h

theorem deriv_entireRegularized_eq {s : ℂ} (hs : s ≠ 1) :
    deriv entireRegularized s = deriv regularized s :=
  (entireRegularized_eventuallyEq hs).deriv_eq

private lemma logDeriv_eq {s : ℂ} (hs : s ≠ 1) :
    logDeriv (deriv entireRegularized) s = logDeriv (deriv regularized) s := by
  have h := (entireRegularized_eventuallyEq hs).deriv
  rw [logDeriv_apply, logDeriv_apply, h.deriv_eq, h.eq_of_nhds]

theorem boundary_in_rect {z w s : ℂ} (hb : EF.OnBoundary z w s) : s ∈ Rect z w := by
  rcases hb with ⟨hx, hy | hy⟩ | ⟨hy, hx | hx⟩
  · exact ⟨hx, hy ▸ Set.left_mem_uIcc⟩
  · exact ⟨hx, hy ▸ Set.right_mem_uIcc⟩
  · exact ⟨hx ▸ Set.left_mem_uIcc, hy⟩
  · exact ⟨hx ▸ Set.right_mem_uIcc, hy⟩

/-- **The derivative of `(s-1)ζ(s)` has no zero in a closed verification rectangle** when it
does not vanish on the contour and its winding there is zero. -/
theorem deriv_ne_zero_of_winding {w a t : ℝ} (hw : 0 < w) (ha : 0 < a) (hat : a ≤ t)
    (clear : ∀ s, EF.OnBoundary (cornerLo w a) (cornerHi w t) s → deriv regularized s ≠ 0)
    (zero : EF.rectInt (logDeriv (deriv regularized)) (cornerLo w a) (cornerHi w t) = 0) :
    ∀ s ∈ Rect (cornerLo w a) (cornerHi w t), deriv regularized s ≠ 0 := by
  have hre : (cornerLo w a).re ≤ (cornerHi w t).re := by
    change (1:ℝ)/2 - w ≤ 1/2 + w
    linarith
  have ne1 : ∀ s ∈ Rect (cornerLo w a) (cornerHi w t), s ≠ 1 := fun s hs =>
    ne_one_of_im_pos (rect_im_pos ha hat hs)
  have clear' : ∀ s, EF.OnBoundary (cornerLo w a) (cornerHi w t) s →
      deriv entireRegularized s ≠ 0 := fun s hb => by
    rw [deriv_entireRegularized_eq (ne1 s (boundary_in_rect hb))]
    exact clear s hb
  have zero' : EF.rectInt (logDeriv (deriv entireRegularized)) (cornerLo w a) (cornerHi w t)
      = 0 := by
    rw [EF.rectInt_congr (g := logDeriv (deriv regularized))
      (fun s hb => logDeriv_eq (ne1 s (boundary_in_rect hb)))]
    exact zero
  intro s hs
  rw [← deriv_entireRegularized_eq (ne1 s hs)]
  exact no_zero_of_winding_zero differentiable_deriv_entireRegularized hre hat clear' zero' s hs

/-- Where the derivative of `(s-1)ζ(s)` has no zero in a closed verification rectangle, every
occurrence of ζ in the cell is a simple zero. -/
theorem simple_of_derivative_free {w a t : ℝ} (ha : 0 < a) (hat : a ≤ t)
    (free : ∀ s ∈ Rect (cornerLo w a) (cornerHi w t), deriv regularized s ≠ 0) :
    ∀ i ∈ below w a t, (analyticOrderAt riemannZeta i.1.val).toNat = 1 := by
  intro i hi
  set ρ := i.1.val
  obtain ⟨x, y, z⟩ := (mem_below w a t i).mp hi
  have re : (ZetaSpectrum.spectrum.γ i).re = ρ.im := EF5.gam_re i
  have im : (ZetaSpectrum.spectrum.γ i).im = 1/2 - ρ.re := ZetaSpectrum.gam_im i
  rw [re] at x y
  rw [im, abs_lt] at z
  have hρ : ρ ∈ Rect (cornerLo w a) (cornerHi w t) := by
    refine ⟨?_, ?_⟩
    · rw [Set.uIcc_of_le (show (cornerLo w a).re ≤ (cornerHi w t).re by
        change (1:ℝ)/2 - w ≤ 1/2 + w; linarith)]
      change 1/2 - w ≤ ρ.re ∧ ρ.re ≤ 1/2 + w
      constructor <;> linarith [z.1, z.2]
    · change ρ.im ∈ [[a, t]]
      rw [Set.uIcc_of_le hat]
      exact ⟨x.le, y.le⟩
  have ne1 : ρ ≠ 1 := ne_one_of_im_pos (lt_of_lt_of_le ha x.le)
  have zeta0 : riemannZeta ρ = 0 := i.1.property.1
  have F0 : entireRegularized ρ = 0 := by
    rw [(entireRegularized_eventuallyEq ne1).eq_of_nhds]
    simp [regularized, zeta0]
  have F1 : deriv entireRegularized ρ ≠ 0 := by
    rw [deriv_entireRegularized_eq ne1]
    exact free ρ hρ
  have one := order_one_of_deriv_ne differentiable_entireRegularized F0 F1
  have congr : analyticOrderAt entireRegularized ρ =
      analyticOrderAt (fun s : ℂ => s - 1) ρ + analyticOrderAt riemannZeta ρ := by
    rw [analyticOrderAt_congr (entireRegularized_eventuallyEq ne1)]
    exact analyticOrderAt_mul (by fun_prop) (ZetaSpectrum.analyticOnNhd_zeta ρ ne1)
  rw [congr, EF5a.order_lin, if_neg ne1, zero_add] at one
  rw [one]
  rfl

/-- **The receipt of simplicity, for every verification rectangle.** If the derivative of `(s-1)ζ(s)` does not
vanish on the contour of a verification rectangle and its normalized winding there is zero, every
occurrence of ζ in the cell is a simple zero. -/
theorem simple_of_derivative_winding {w a t : ℝ} (hw : 0 < w) (ha : 0 < a) (hat : a ≤ t)
    (clear : ∀ s, EF.OnBoundary (cornerLo w a) (cornerHi w t) s → deriv regularized s ≠ 0)
    (zero : EF.rectInt (logDeriv (deriv regularized)) (cornerLo w a) (cornerHi w t) = 0) :
    ∀ i ∈ below w a t, (analyticOrderAt riemannZeta i.1.val).toNat = 1 :=
  simple_of_derivative_free ha hat (deriv_ne_zero_of_winding hw ha hat clear zero)

end Topimatic.AliciaVerificationRectangle
