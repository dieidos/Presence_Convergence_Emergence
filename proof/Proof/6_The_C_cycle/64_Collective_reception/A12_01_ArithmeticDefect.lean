/- Principal attachment: A12; location: Proof.
Used by the 33 anchors: none; support of A12, imported by its link A12_15_Link (not a proved step of the path). -/
import Proof.«8_AF».AF_01_UniversalClosure

/-! Signed finite Schur budget and the exact spectral defect.
Numerical entry enclosures are separate from a mirror identification bound. -/
noncomputable section
namespace Topimatic.SignedGluing

/-- A two-direction collective lower bound, retaining the cross term until its bound. -/
theorem signed_budget_lower (a b d ell r e : ℝ)
    (ha : ell-e ≤ a) (hd : ell-e ≤ d) (hb : |b| ≤ r+e) (x y : ℝ) :
    (ell-r-2*e)*(x^2+y^2) ≤ a*x^2+2*b*x*y+d*y^2 := by
  have ht : 0 ≤ r+e := (abs_nonneg b).trans hb
  have hprod : |b*x*y| ≤ (r+e)*|x*y| := by
    rw [mul_assoc, abs_mul]
    exact mul_le_mul_of_nonneg_right hb (abs_nonneg _)
  have hsq : 2*|x*y| ≤ x^2+y^2 := by
    rw [abs_mul]
    nlinarith [sq_nonneg (|x|-|y|), sq_abs x, sq_abs y]
  have hm := mul_le_mul_of_nonneg_left hsq ht
  have hn := neg_abs_le (b*x*y)
  have hax := mul_le_mul_of_nonneg_right ha (sq_nonneg x)
  have hdy := mul_le_mul_of_nonneg_right hd (sq_nonneg y)
  nlinarith

theorem positive_of_signed_budget (a b d ell r e : ℝ)
    (ha : ell-e ≤ a) (hd : ell-e ≤ d) (hb : |b| ≤ r+e)
    (hbudget : 0 < ell-r-2*e) :
    ∀ x y : ℝ, x ≠ 0 ∨ y ≠ 0 → 0 < a*x^2+2*b*x*y+d*y^2 := by
  intro x y hxy
  have hn : 0 < x^2+y^2 := by
    rcases hxy with hx | hy
    · nlinarith [sq_pos_of_ne_zero hx, sq_nonneg y]
    · nlinarith [sq_pos_of_ne_zero hy, sq_nonneg x]
  exact (mul_pos hbudget hn).trans_le (signed_budget_lower a b d ell r e ha hd hb x y)

/-- Presence: the exact difference between the norm and the signed smoothed density of zeta.
No RH, positivity assumption or mirror model approximation is used. -/
theorem defect_identity {ι : Type*} (Z : Spectrum ι) (S : ℝ) (hS : 0 < S)
    (cs : Finset ℝ) (a : ℝ → ℝ) :
    (∑' i, ‖transl S cs a (Z.γ i)‖^2)-Q Z.γ (transl S cs a) =
      2*∑' i, ((transl S cs a (Z.γ i)).im)^2 := by
  have hn := PresenceAlign.summable_normsq Z S hS cs a
  have hq := thmQV_summable_transl_sq Z S hS cs a
  unfold Q
  rw [← hn.tsum_sub hq]
  have hp : ∀ w : ℂ, ‖w‖^2-(w^2).re = 2*w.im^2 := by
    intro w
    rw [Complex.sq_norm, Complex.normSq_apply, sq, Complex.mul_re]
    ring
  simp_rw [hp]
  rw [tsum_mul_left]


/-- Vanishing of the exact defect for every probe is the established RH criterion. -/
theorem all_defects_zero_iff_RH {ι : Type*} (Z : Spectrum ι) (S : ℝ) (hS : 0 < S) :
    (∀ (cs : Finset ℝ) (a : ℝ → ℝ), ∑' i, ((transl S cs a (Z.γ i)).im)^2 = 0) ↔
      RiemannHypothesis := by
  have he : (∀ (cs : Finset ℝ) (a : ℝ → ℝ), ∑' i, ((transl S cs a (Z.γ i)).im)^2 = 0) ↔
      ∀ (cs : Finset ℝ) (a : ℝ → ℝ), Q Z.γ (transl S cs a) = ∑' i, ‖transl S cs a (Z.γ i)‖^2 := by
    constructor
    · intro h cs a
      have hd := defect_identity Z S hS cs a
      rw [h cs a] at hd
      linarith
    · intro h cs a
      have hd := defect_identity Z S hS cs a
      rw [h cs a] at hd
      linarith
  exact he.trans ((PresenceAlign.form_eq_iff_pure Z S hS).trans ⟨RH_of_pure Z, pure_of_RH Z⟩)

end Topimatic.SignedGluing
