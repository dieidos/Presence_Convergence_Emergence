/- Principal attachment: A10; location: Proof.
Used by the 33 anchors: none (outside the closure of the 33 anchors).
Role: support of A10, attached to its link of the schema path; not a proved step of the path. -/
import Proof.«6_The_C_cycle».«64_Collective_reception».A10_03_ArchBall

/-! Point (i) of the proposition of practice: the prime radius in closed form.

`PrimeTruncation.tailB_le_explicit` bounds the prime tail by
`−ψ(N) f_N(S) + θ_N (N f_N(S) + I_N(S))`, where `I_N(S) = ∫_{log N}^∞ e^{u/2 − S²u²/4} du` is
still an integral. Here:

  * `tailI_le_closed`: if `κ = S² log N / 2 − 1/2 > 0`, `I_N(S) ≤ e^{log N/2 − S² log² N/4} / κ`
    (tangent of the concave parabola at `log N`);
  * `closedRadius S C N M R n`: the total radius of a translate, with no integral and no series:
    `(S/√π)(−ψ(N) f_N + θ_N (N f_N + e^{…}/κ)) + archRadius`;

`ψ(N)` (Chebyshev) is a finite sum of `Λ(n)`; `θ_N = log 4 · (1 + log₂ N / √N)`. -/

noncomputable section

open MeasureTheory

namespace Topimatic.PointOne

/-- The slope of the tangent, `κ = S² log N / 2 − 1/2`. -/
def kappaN (N : ℕ) (S : ℝ) : ℝ := S ^ 2 * Real.log N / 2 - 1 / 2

/-- The Gaussian tail `I_N(S)` in closed form. -/
def tailIClosed (N : ℕ) (S : ℝ) : ℝ :=
  Real.exp (Real.log N / 2 - S ^ 2 * Real.log N ^ 2 / 4) / kappaN N S

/-- **The Gaussian prime tail, bounded in closed form.** -/
theorem tailI_le_closed {N : ℕ} {S : ℝ} (hS : 0 < S) (hκ : 0 < kappaN N S) :
    EmergenceAlign.tailI N S ≤ tailIClosed N S := by
  set L := Real.log N
  set κ := kappaN N S with hκdef
  set A := L / 2 - S ^ 2 * L ^ 2 / 4 with hA
  have hint : IntegrableOn (fun u : ℝ => Real.exp (A + κ * L) * Real.exp (-κ * u)) (Set.Ioi L) :=
    (integrableOn_exp_mul_Ioi (by linarith) L).const_mul _
  have hle := setIntegral_mono_on (EmergenceAlign.tail_integrable N hS) hint measurableSet_Ioi
    (fun u _ => by
      show Real.exp (u / 2 - S ^ 2 * u ^ 2 / 4) ≤ Real.exp (A + κ * L) * Real.exp (-κ * u)
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have e : A + κ * L + -κ * u - (u / 2 - S ^ 2 * u ^ 2 / 4) = S ^ 2 * (u - L) ^ 2 / 4 := by
        rw [hA, hκdef]; unfold kappaN; ring
      nlinarith [sq_nonneg (u - L), sq_nonneg S])
  rw [integral_const_mul, integral_exp_mul_Ioi (by linarith)] at hle
  unfold EmergenceAlign.tailI
  refine hle.trans (le_of_eq ?_)
  unfold tailIClosed
  rw [← hκdef, neg_div_neg_eq, mul_div_assoc', ← Real.exp_add]
  congr 2
  ring

lemma thetaXe_nonneg {N : ℕ} (hN : 1 ≤ N) : 0 ≤ EmergenceAlign.thetaXe N := by
  unfold EmergenceAlign.thetaXe
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have := Real.logb_nonneg one_lt_two h1
  have := Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num)
  positivity

/-- The prime radius in closed form. -/
def primeRadiusClosed (S : ℝ) (N : ℕ) : ℝ :=
  -(Chebyshev.psi N) * EmergenceAlign.fX N S
    + EmergenceAlign.thetaXe N * (N * EmergenceAlign.fX N S + tailIClosed N S)

/-- The total radius of a translate, with no integral and no series. -/
def closedRadius (S C : ℝ) (N M : ℕ) (R : ℝ) (n : ℕ) : ℝ :=
  S / Real.sqrt Real.pi * primeRadiusClosed S N + archRadius S C M R n


end Topimatic.PointOne

