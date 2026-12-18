/- Principal attachment: A12; location: Proof.
Used by the 33 anchors: A12, A13, AF, T1. -/
import Proof.«1_Framework».T01_01_Foundation
import Proof.«4_Entry_before_P».«42_Density_and_rigidity».T03_01_OneWidthDensity

/-!
# Towards `ExplicitFormula`, steps E1 and E2: the logarithmic derivative of `xi`

E2: the reflection `xi(1 - s) = xi(s)`, and its effect on `xi'/xi`.
E1: for `Re s > 1`, `xi'/xi = 1/s + 1/(s - 1) - (log π)/2 + ψ(s/2)/2 + ζ'/ζ`.
No `sorry`, no `axiom`.
-/

open Topimatic Filter Topology Complex

namespace Topimatic.EF

/-! ## E2: reflection -/

theorem xi_one_sub (s : ℂ) : xi (1 - s) = xi s := by
  unfold xi
  rw [completedRiemannZeta₀_one_sub]
  ring

theorem deriv_xi_one_sub (s : ℂ) : deriv xi (1 - s) = -deriv xi s := by
  have h : (fun w : ℂ => xi (1 - w)) = xi := funext xi_one_sub
  have e := deriv_comp_const_sub xi 1 s
  rw [h] at e
  rw [e, neg_neg]

/-- **E2.** `(xi'/xi)(1 - s) = -(xi'/xi)(s)`. -/
theorem xi_logDeriv_one_sub (s : ℂ) :
    deriv xi (1 - s) / xi (1 - s) = -(deriv xi s / xi s) := by
  rw [deriv_xi_one_sub, xi_one_sub, neg_div]

/-! ## E1: decomposition for `Re s > 1` -/

lemma re_ne_of_one_lt {s : ℂ} (hs : 1 < s.re) : s ≠ 0 ∧ s ≠ 1 ∧ s - 1 ≠ 0 := by
  have h0 : s ≠ 0 := fun h => by rw [h] at hs; simp at hs; linarith
  have h1 : s ≠ 1 := fun h => by rw [h] at hs; simp at hs
  exact ⟨h0, h1, sub_ne_zero.mpr h1⟩

/-- For `Re s > 1`, `xi` is the product of its four factors. -/
lemma xi_eq_product {s : ℂ} (hs : 1 < s.re) :
    xi s = (s * (s - 1)) * (Gammaℝ s * riemannZeta s) := by
  obtain ⟨h0, h1, h1'⟩ := re_ne_of_one_lt hs
  have hG : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by linarith)
  have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  rw [riemannZeta_def_of_ne_zero h0, mul_div_cancel₀ _ hG, completedRiemannZeta_eq]
  unfold xi
  field_simp
  ring

lemma hasDerivAt_quad (s : ℂ) :
    HasDerivAt (fun w : ℂ => w * (w - 1)) (1 * (s - 1) + s * 1) s :=
  (hasDerivAt_id s).mul ((hasDerivAt_id s).sub_const 1)

/-- The logarithmic derivative of `Gammaℝ`. -/
lemma logDeriv_GammaR {s : ℂ} (hs : 0 < s.re) :
    deriv Gammaℝ s / Gammaℝ s = -((Real.log Real.pi : ℝ) : ℂ) / 2 + digammaC (s / 2) / 2 := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hs2 : 0 < (s / 2).re := by
    simp ; positivity
  have hne : ∀ m : ℕ, s / 2 ≠ -m := fun m hm => by
    rw [hm] at hs2
    simp at hs2
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hGam := Complex.Gamma_ne_zero_of_re_pos hs2
  have hcp : (Real.pi : ℂ) ^ (-s / 2) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hpi]; exact Complex.exp_ne_zero _
  have d1 : HasDerivAt (fun w : ℂ => (Real.pi : ℂ) ^ (-w / 2))
      ((Real.pi : ℂ) ^ (-s / 2) * Complex.log Real.pi * (-1 / 2)) s :=
    ((hasDerivAt_id s).neg.div_const 2).const_cpow (Or.inl hpi)
  have dh : HasDerivAt (fun w : ℂ => w / 2) (1 / 2) s := (hasDerivAt_id s).div_const 2
  have d2 : HasDerivAt (fun w : ℂ => Complex.Gamma (w / 2))
      (deriv Complex.Gamma (s / 2) * (1 / 2)) s :=
    ((Complex.differentiableAt_Gamma _ hne).hasDerivAt).comp s dh
  have hd : HasDerivAt Gammaℝ
      ((Real.pi : ℂ) ^ (-s / 2) * Complex.log Real.pi * (-1 / 2) * Complex.Gamma (s / 2)
        + (Real.pi : ℂ) ^ (-s / 2) * (deriv Complex.Gamma (s / 2) * (1 / 2))) s :=
    d1.mul d2
  rw [hd.deriv, Gammaℝ_def, ← Complex.ofReal_log Real.pi_pos.le]
  unfold digammaC
  field_simp
  try ring

/-- **E1.** For `Re s > 1`. -/
theorem xi_logDeriv {s : ℂ} (hs : 1 < s.re) :
    deriv xi s / xi s = 1 / s + 1 / (s - 1) - ((Real.log Real.pi : ℝ) : ℂ) / 2
      + digammaC (s / 2) / 2 + deriv riemannZeta s / riemannZeta s := by
  obtain ⟨h0, h1, h1'⟩ := re_ne_of_one_lt hs
  have hG : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by linarith)
  have hZ : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re hs.le
  have hopen : {w : ℂ | 1 < w.re} ∈ 𝓝 s :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs
  have hev : xi =ᶠ[𝓝 s] fun w => (w * (w - 1)) * (Gammaℝ w * riemannZeta w) := by
    filter_upwards [hopen] with w hw
    exact xi_eq_product hw
  have hs2 : ∀ m : ℕ, s / 2 ≠ -m := fun m hm => by
    have : (s / 2).re = s.re / 2 := by simp
    rw [hm] at this
    simp at this
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hdG : DifferentiableAt ℂ Gammaℝ s := by
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have d1 : DifferentiableAt ℂ (fun w : ℂ => (Real.pi : ℂ) ^ (-w / 2)) s :=
      (((hasDerivAt_id s).neg.div_const 2).const_cpow (Or.inl hpi)).differentiableAt
    have dh : HasDerivAt (fun w : ℂ => w / 2) (1 / 2) s := (hasDerivAt_id s).div_const 2
    have d2 : DifferentiableAt ℂ (fun w : ℂ => Complex.Gamma (w / 2)) s :=
      (((Complex.differentiableAt_Gamma _ hs2).hasDerivAt).comp s dh).differentiableAt
    exact d1.mul d2
  have hdZ : DifferentiableAt ℂ riemannZeta s := differentiableAt_riemannZeta h1
  have dQ := hasDerivAt_quad s
  have dGZ : HasDerivAt (fun w => Gammaℝ w * riemannZeta w)
      (deriv Gammaℝ s * riemannZeta s + Gammaℝ s * deriv riemannZeta s) s :=
    hdG.hasDerivAt.fun_mul hdZ.hasDerivAt
  have dAll : HasDerivAt (fun w => (w * (w - 1)) * (Gammaℝ w * riemannZeta w))
      ((1 * (s - 1) + s * 1) * (Gammaℝ s * riemannZeta s)
        + s * (s - 1) * (deriv Gammaℝ s * riemannZeta s + Gammaℝ s * deriv riemannZeta s)) s :=
    dQ.fun_mul dGZ
  rw [hev.deriv_eq, xi_eq_product hs, dAll.deriv]
  have hGR := logDeriv_GammaR (s := s) (by linarith)
  have hdGeq : deriv Gammaℝ s
      = (-((Real.log Real.pi : ℝ) : ℂ) / 2 + digammaC (s / 2) / 2) * Gammaℝ s := by
    rw [← hGR]; field_simp
  rw [hdGeq]
  field_simp
  ring

end Topimatic.EF

