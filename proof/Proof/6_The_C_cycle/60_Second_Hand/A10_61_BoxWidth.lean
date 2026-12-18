/- Second Hand (cycle C, reception) and the return; edge served: A10 (soundness of a checked reading), with T15 for the panels of Alicia's Hand; part of the convergence of the boxes for the public prover.
Principal attachment: A10; location: Proof.
Used by the 33 anchors: none. -/
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_59_KernelEvaluator

/-! # The width of a produced box

The box produced for a panel is the outward rounding, at the scale `2^k`, of the enclosure
`polyImage` computed over `2^P`. This file bounds its width, with no limit taken:

* `qmaxZ_le`: the integer bound of the quadratic part is at most `|x₁| + |x₂| + 1`;
* `compHi_sub_compLo_le`: the width of one component of the enclosure is at most twice the
  radius of the constant coefficient, plus `2(|B₁| + |B₂| + 1)` and twice the tail `T`, where
  `|B|` is the magnitude plus the radius of a ball;
* `reSpan_boxOfEnc_width`, `imSpan_boxOfEnc_width`: the spans of the produced box are at most
  the width of the enclosure over `2^P`, plus `2/2^k`.

No `sorry`, no `axiom`. -/

namespace Topimatic.PublicProver
open BoxCheck AliciaContourPiece ScaledPieces

theorem qmaxZ_le (x₁ x₂ : ℤ) : qmaxZ x₁ x₂ ≤ |x₁| + |x₂| + 1 := by
  unfold qmaxZ
  have a1 : ((x₁.natAbs : ℕ) : ℤ) = |x₁| := Int.natCast_natAbs x₁
  have a2 : ((x₂.natAbs : ℕ) : ℤ) = |x₂| := Int.natCast_natAbs x₂
  split_ifs with h
  · rw [a1]
    have : (2 * |x₁| + x₂ + 3) / 4 * 4 ≤ 2 * |x₁| + x₂ + 3 := Int.ediv_mul_le _ (by norm_num)
    have : x₂ ≤ |x₂| := le_abs_self x₂
    have : 0 ≤ |x₁| := abs_nonneg x₁
    omega
  · rw [a2]
    push Not at h
    have hlt : x₁.natAbs < x₂.natAbs := h.2
    have hlt' : |x₁| < |x₂| := by
      rw [← a1, ← a2]; exact_mod_cast hlt
    have h4 : (0 : ℤ) < 4 * |x₂| := by have := abs_nonneg x₁; linarith
    have hdiv : x₁ ^ 2 / (4 * |x₂|) * (4 * |x₂|) ≤ x₁ ^ 2 := Int.ediv_mul_le _ h4.ne'
    have hsq : x₁ ^ 2 ≤ |x₁| * (4 * |x₂|) := by
      have e : x₁ ^ 2 = |x₁| * |x₁| := by rw [sq]; exact (abs_mul_abs_self x₁).symm
      rw [e]
      have : |x₁| * |x₁| ≤ |x₁| * |x₂| := mul_le_mul_of_nonneg_left hlt'.le (abs_nonneg _)
      nlinarith [abs_nonneg x₁, abs_nonneg x₂]
    have : x₁ ^ 2 / (4 * |x₂|) ≤ |x₁| := by
      by_contra hc
      push Not at hc
      have := mul_lt_mul_of_pos_right hc h4
      linarith
    have : 0 ≤ |x₂| := abs_nonneg x₂
    linarith

theorem Ball.abs_lo_le (b : Ball) : |b.lo| ≤ b.mag + b.rad := by
  unfold Ball.lo Ball.mid
  split_ifs <;> rw [abs_le] <;> constructor <;> omega

theorem Ball.abs_hi_le (b : Ball) : |b.hi| ≤ b.mag + b.rad := by
  unfold Ball.hi Ball.mid
  split_ifs <;> rw [abs_le] <;> constructor <;> omega

theorem Ball.hi_sub_lo (b : Ball) : b.hi - b.lo = 2 * b.rad := by
  unfold Ball.hi Ball.lo
  ring

/-- **The width of one component of the enclosure.** -/
theorem compHi_sub_compLo_le (X₀ X₁ X₂ : Ball) (T : ℕ) :
    compHi X₀ X₁ X₂ T - compLo X₀ X₁ X₂ T ≤
      2 * X₀.rad + 2 * ((X₁.mag + X₁.rad : ℕ) + (X₂.mag + X₂.rad : ℕ) + 1) + 2 * T := by
  unfold compHi compLo
  have q1 := qmaxZ_le X₁.lo X₂.hi
  have q2 := qmaxZ_le X₁.hi X₂.hi
  have q3 := qmaxZ_le (-X₁.hi) (-X₂.lo)
  have q4 := qmaxZ_le (-X₁.lo) (-X₂.lo)
  rw [abs_neg, abs_neg] at q3 q4
  have l1 := Ball.abs_lo_le X₁
  have h1 := Ball.abs_hi_le X₁
  have l2 := Ball.abs_lo_le X₂
  have h2 := Ball.abs_hi_le X₂
  have w := Ball.hi_sub_lo X₀
  have m1 : max (qmaxZ X₁.lo X₂.hi) (qmaxZ X₁.hi X₂.hi) ≤
      (X₁.mag + X₁.rad : ℕ) + (X₂.mag + X₂.rad : ℕ) + 1 := by
    push_cast
    exact max_le (by linarith) (by linarith)
  have m2 : -max (qmaxZ (-X₁.hi) (-X₂.lo)) (qmaxZ (-X₁.lo) (-X₂.lo)) ≥
      -((X₁.mag + X₁.rad : ℕ) + (X₂.mag + X₂.rad : ℕ) + 1) := by
    push_cast
    have := max_le (show qmaxZ (-X₁.hi) (-X₂.lo) ≤ _ by linarith)
      (show qmaxZ (-X₁.lo) (-X₂.lo) ≤ (X₁.mag : ℤ) + X₁.rad + (X₂.mag + X₂.rad) + 1 by linarith)
    linarith
  push_cast at m1 m2 ⊢
  linarith

/-- The width of a span read from an integer interval at the scale `2^k`. -/
private theorem span_width_le {k P : ℕ} {lo hi : ℤ} :
    ((-(-(2 ^ k * hi) / 2 ^ P) : ℤ) : ℚ) / (sc k : ℚ) - (((2 ^ k * lo / 2 ^ P : ℤ) : ℚ) / (sc k : ℚ)) ≤
      ((hi - lo : ℤ) : ℚ) / 2 ^ P + 2 / (sc k : ℚ) := by
  have hk : (0 : ℚ) < (sc k : ℚ) := by exact_mod_cast sc_pos k
  have hP : (0 : ℤ) < 2 ^ P := by positivity
  have hPq : (0 : ℚ) < 2 ^ P := by positivity
  have e1 : (2 ^ k * lo / 2 ^ P : ℤ) * 2 ^ P ≤ 2 ^ k * lo := Int.ediv_mul_le _ hP.ne'
  have e2 : -(2 ^ k * hi) / 2 ^ P * 2 ^ P ≤ -(2 ^ k * hi) := Int.ediv_mul_le _ hP.ne'
  have f1 : 2 ^ k * lo < ((2 ^ k * lo / 2 ^ P : ℤ) + 1) * 2 ^ P := by
    have := Int.lt_ediv_add_one_mul_self (2 ^ k * lo) hP
    linarith
  have f2 : -(2 ^ k * hi) < ((-(2 ^ k * hi) / 2 ^ P : ℤ) + 1) * 2 ^ P := by
    have := Int.lt_ediv_add_one_mul_self (-(2 ^ k * hi)) hP
    linarith
  set A : ℤ := 2 ^ k * lo / 2 ^ P
  set B : ℤ := -(2 ^ k * hi) / 2 ^ P
  have hsc : (sc k : ℚ) = 2 ^ k := by simp [sc]
  have gA : ((2 : ℚ) ^ k * lo) / 2 ^ P - 1 < (A : ℚ) := by
    rw [div_sub_one hPq.ne', div_lt_iff₀ hPq]
    have : ((2 ^ k * lo : ℤ) : ℚ) < ((A + 1 : ℤ) : ℚ) * ((2 ^ P : ℤ) : ℚ) := by exact_mod_cast f1
    push_cast at this
    linarith
  have gB : (-(B : ℚ)) < ((2 : ℚ) ^ k * hi) / 2 ^ P + 1 := by
    rw [div_add_one hPq.ne', lt_div_iff₀ hPq]
    have : ((-(2 ^ k * hi) : ℤ) : ℚ) < ((B + 1 : ℤ) : ℚ) * ((2 ^ P : ℤ) : ℚ) := by exact_mod_cast f2
    push_cast at this
    linarith
  rw [hsc]
  have hk' : (0 : ℚ) < 2 ^ k := by positivity
  rw [div_sub_div_same, div_le_iff₀ hk']
  push_cast
  have : (2 : ℚ) / 2 ^ k * 2 ^ k = 2 := by field_simp
  have e3 : ((hi : ℚ) - lo) / 2 ^ P * 2 ^ k = ((2 : ℚ) ^ k * hi) / 2 ^ P - (2 ^ k * lo) / 2 ^ P := by
    ring
  nlinarith

theorem reSpan_boxOfEnc_width (k P : ℕ) (E : Enc) :
    (reSpan k (boxOfEnc k P E)).width ≤ ((E.reHi - E.reLo : ℤ) : ℚ) / 2 ^ P + 2 / (sc k : ℚ) := by
  simp only [Span.width, reSpan, boxOfEnc]
  exact span_width_le

theorem imSpan_boxOfEnc_width (k P : ℕ) (E : Enc) :
    (imSpan k (boxOfEnc k P E)).width ≤ ((E.imHi - E.imLo : ℤ) : ℚ) / 2 ^ P + 2 / (sc k : ℚ) := by
  simp only [Span.width, imSpan, boxOfEnc]
  exact span_width_le


end Topimatic.PublicProver
