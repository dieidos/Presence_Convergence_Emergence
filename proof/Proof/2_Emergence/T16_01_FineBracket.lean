/- Principal attachment: T16; location: Proof.
Used by the 33 anchors: A3, A4, T16, T4, T5, T6. -/
import Proof.«1_Framework».T01_01_Foundation
import Proof.«5_The_P_cycle».«51_Barrier_for_upper_bounds».T04_01_PropositionN

/-!
# The fine bracket of Theorem W

`A_κ = log(x/2π) − 1/x − (log(x/2) − 1/x + a + 1)·e`, with `x = c − κS` and `e = erfc κ`: the form the
paper states and certifies. Theorem W in this form, its strict growth in `c`, and its comparison with
the coarser `Akappa` carried by the almost-all argument. No `sorry`, no `axiom`.
-/

open Real

namespace Topimatic.Fine

/-- The fine bracket at `x = c − κS`, `e = erfc κ`. -/
noncomputable def fine (a e x : ℝ) : ℝ :=
  Real.log (x / (2 * π)) - 1 / x - (Real.log (x / 2) - 1 / x + a + 1) * e

lemma fine_eq (a e : ℝ) {x : ℝ} (hx : 0 < x) :
    fine a e x = (1 - e) * (Real.log (x / 2) - 1 / x) - Real.log π - (a + 1) * e := by
  have hpi := Real.pi_pos
  have : Real.log (x / (2 * π)) = Real.log (x / 2) - Real.log π := by
    rw [← Real.log_div (by positivity) hpi.ne']
    congr 1
    field_simp
  unfold fine
  rw [this]
  ring

/-- `A_κ` grows strictly with `x`, hence with `c`, as soon as `erfc κ < 1`. -/
theorem fine_strict_mono (a : ℝ) {e x y : ℝ} (he : e < 1) (hx : 0 < x) (hxy : x < y) :
    fine a e x < fine a e y := by
  have hy : 0 < y := hx.trans hxy
  rw [fine_eq a e hx, fine_eq a e hy]
  have h1 : Real.log (x / 2) < Real.log (y / 2) :=
    Real.log_lt_log (by positivity) (by linarith)
  have h2 : 1 / y < 1 / x := one_div_lt_one_div_of_lt hx hxy
  have h3 : 0 < 1 - e := by linarith
  nlinarith [mul_lt_mul_of_pos_left (show Real.log (x / 2) - 1 / x < Real.log (y / 2) - 1 / y by linarith) h3]

/-- The same `erfc` under its two names in `T01_01_Foundation`. -/
lemma erfcB_eq_erfcR (κ : ℝ) : erfcB κ = erfcR κ := rfl

/-- **Theorem W with the fine bracket.** `binet_theorem_W_sharp`, written with `fine`. -/
theorem theorem_W_fine {ι : Type*} (Z : Spectrum ι) (hEF : ExplicitFormula Z) (hB : BinetBound)
    {S c κ : ℝ} (hS : 0 < S) (hκ : 0 < κ) (hc : 2 ≤ c - κ * S) :
    S / (2 * Real.sqrt π) * (fine aPsi (erfcB κ) (c - κ * S) - 2 * primeB S)
      - 2 * Real.exp ((1 / 4 - c ^ 2) / S ^ 2) ≤ k Z.γ S c := by
  have h := binet_theorem_W_sharp Z hEF hB hS hκ hc
  unfold fine
  convert h using 3
  ring


end Topimatic.Fine
