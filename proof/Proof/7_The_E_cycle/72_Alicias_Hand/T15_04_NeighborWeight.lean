/- Principal attachment: T15; location: Proof.
Used by the 33 anchors: none; support of T15, imported by its link T15_24_Link (not a proved step of the path). -/
import Mathlib

/-!
# The exact weight of a neighbour

The paper bounds a neighbour of deviation `d` at distance `y` by `e^{(1/4 - y²)/S²}`, as if `d = 1/2` and
its phase were `1`. The true weight is `e^{(d² - y²)/S²} cos(2yd/S²)`.

* On the first lobe, for `y ≥ S/√2`, a neighbour off the line weighs no more than one on the line.
* While there is no later positive lobe, this holds for every deviation `d < 1/2`.
* The weight is never above the paper's bound.

The later lobes (`y > 3πS²/2`) and the summation by parts are in `T15_05_ExclusionAndVoid`. No `sorry`, no `axiom`.
-/

open Real

noncomputable section

namespace Topimatic.ExactWeight

/-- The weight of a zero of deviation `d` at distance `y` from a centre. -/
def weight (S y d : ℝ) : ℝ := exp ((d ^ 2 - y ^ 2) / S ^ 2) * cos (2 * y * d / S ^ 2)

/-- `cos x ≤ e^{-x²/2}` on the first arch. -/
theorem cos_le_exp_neg_sq {x : ℝ} (h0 : 0 ≤ x) (h1 : x < π / 2) : cos x ≤ exp (-(x ^ 2) / 2) := by
  have hanti : AntitoneOn (fun u : ℝ => cos u * exp (u ^ 2 / 2)) (Set.Icc 0 x) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 x)
    · fun_prop
    · fun_prop
    · intro u hu
      rw [interior_Icc] at hu
      have hu0 : 0 < u := hu.1
      have hu1 : u < π / 2 := lt_trans hu.2 h1
      have hd : HasDerivAt (fun u : ℝ => cos u * exp (u ^ 2 / 2))
          (-sin u * exp (u ^ 2 / 2) + cos u * (exp (u ^ 2 / 2) * u)) u := by
        have h2 : HasDerivAt (fun u : ℝ => u ^ 2 / 2) u u := by
          have := ((hasDerivAt_id u).pow 2).div_const 2
          convert this using 1
          simp
        exact (hasDerivAt_cos u).mul h2.exp
      rw [hd.deriv]
      have hc : 0 < cos u := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hu1⟩
      have ht : u ≤ tan u := (lt_tan hu0 hu1).le
      have hs : u * cos u ≤ sin u := by
        have : tan u * cos u = sin u := tan_mul_cos hc.ne'
        nlinarith
      have he := exp_pos (u ^ 2 / 2)
      nlinarith [mul_le_mul_of_nonneg_left hs he.le]
  have h := hanti (Set.left_mem_Icc.mpr h0) (Set.right_mem_Icc.mpr h0) h0
  simp only [cos_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, exp_zero,
    mul_one] at h
  have he := exp_pos (x ^ 2 / 2)
  have e : exp (-(x ^ 2) / 2) = (exp (x ^ 2 / 2))⁻¹ := by
    rw [← exp_neg]; congr 1; ring
  have hcx : cos x = cos x * exp (x ^ 2 / 2) * (exp (x ^ 2 / 2))⁻¹ := by
    field_simp
  rw [e, hcx]
  exact mul_le_of_le_one_left (inv_nonneg.mpr he.le) h

/-- **First lobe.** If `y ≥ S/√2` and the phase is below `π/2`, the off-line neighbour weighs no more
than the neighbour on the line: `f(y, d) ≤ f(y, 0)`. -/
theorem first_lobe (S y d : ℝ) (hS : 0 < S) (hy : S ^ 2 ≤ 2 * y ^ 2) (hy0 : 0 ≤ y) (hd : 0 ≤ d)
    (hv : 2 * y * d / S ^ 2 < π / 2) : weight S y d ≤ exp (-(y ^ 2) / S ^ 2) := by
  have hS2 : 0 < S ^ 2 := by positivity
  set x := 2 * y * d / S ^ 2 with hx
  have hx0 : 0 ≤ x := by positivity
  have hc := cos_le_exp_neg_sq hx0 hv
  unfold weight
  have hstep : (d ^ 2 - y ^ 2) / S ^ 2 + -(x ^ 2) / 2 ≤ -(y ^ 2) / S ^ 2 := by
    have e : x ^ 2 / 2 = d ^ 2 / S ^ 2 * (2 * y ^ 2 / S ^ 2) := by
      rw [hx]; field_simp
    have hr : 1 ≤ 2 * y ^ 2 / S ^ 2 := by rwa [le_div_iff₀ hS2, one_mul]
    have hd2 : 0 ≤ d ^ 2 / S ^ 2 := by positivity
    have : d ^ 2 / S ^ 2 ≤ x ^ 2 / 2 := by rw [e]; nlinarith
    have e2 : (d ^ 2 - y ^ 2) / S ^ 2 = d ^ 2 / S ^ 2 + -(y ^ 2) / S ^ 2 := by ring
    have e3 : -(x ^ 2) / 2 = -(x ^ 2 / 2) := by ring
    rw [e2, e3]; linarith
  calc exp ((d ^ 2 - y ^ 2) / S ^ 2) * cos x
      ≤ exp ((d ^ 2 - y ^ 2) / S ^ 2) * exp (-(x ^ 2) / 2) :=
        mul_le_mul_of_nonneg_left hc (exp_pos _).le
    _ = exp ((d ^ 2 - y ^ 2) / S ^ 2 + -(x ^ 2) / 2) := (exp_add _ _).symm
    _ ≤ exp (-(y ^ 2) / S ^ 2) := exp_le_exp.mpr hstep

/-- **No later lobe.** If `S² ≤ 2y²` and `y ≤ 3πS²/2`, then for every deviation `0 ≤ d < 1/2` the weight is
at most the weight on the line. -/
theorem weight_le_line (S y d : ℝ) (hS : 0 < S) (hy : S ^ 2 ≤ 2 * y ^ 2) (hy0 : 0 ≤ y)
    (hyc : y ≤ 3 * π * S ^ 2 / 2) (hd : 0 ≤ d) (hd1 : d < 1 / 2) :
    weight S y d ≤ exp (-(y ^ 2) / S ^ 2) := by
  have hS2 : 0 < S ^ 2 := by positivity
  by_cases hv : 2 * y * d / S ^ 2 < π / 2
  · exact first_lobe S y d hS hy hy0 hd hv
  · have hv' : π / 2 ≤ 2 * y * d / S ^ 2 := not_lt.mp hv
    have hup : 2 * y * d / S ^ 2 ≤ π / 2 + π := by
      rw [div_le_iff₀ hS2]
      have : 2 * y * d ≤ y := by nlinarith
      have h3 : y ≤ (π / 2 + π) * S ^ 2 := by
        have : 3 * π * S ^ 2 / 2 = (π / 2 + π) * S ^ 2 := by ring
        linarith
      linarith
    have hc : cos (2 * y * d / S ^ 2) ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le hv' (by linarith)
    unfold weight
    have : exp ((d ^ 2 - y ^ 2) / S ^ 2) * cos (2 * y * d / S ^ 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le hc
    exact this.trans (exp_pos _).le

/-- **Never above the paper's bound.** -/
theorem weight_le_paper (S y d : ℝ) (hS : 0 < S) (hd : |d| ≤ 1 / 2) :
    weight S y d ≤ exp ((1 / 4 - y ^ 2) / S ^ 2) := by
  have hS2 : 0 < S ^ 2 := by positivity
  unfold weight
  have hd2 : d ^ 2 ≤ 1 / 4 := by
    have := abs_le.mp hd
    nlinarith [this.1, this.2]
  have he : exp ((d ^ 2 - y ^ 2) / S ^ 2) ≤ exp ((1 / 4 - y ^ 2) / S ^ 2) :=
    exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) hS2.le)
  calc exp ((d ^ 2 - y ^ 2) / S ^ 2) * cos (2 * y * d / S ^ 2)
      ≤ exp ((d ^ 2 - y ^ 2) / S ^ 2) * 1 := mul_le_mul_of_nonneg_left (cos_le_one _) (exp_pos _).le
    _ ≤ exp ((1 / 4 - y ^ 2) / S ^ 2) := by rw [mul_one]; exact he

end Topimatic.ExactWeight

