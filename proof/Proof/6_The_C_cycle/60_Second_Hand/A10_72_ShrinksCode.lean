/- Second Hand (cycle C, reception) and the return; edge served: A10 (soundness of a checked reading), with T15 for the panels of Alicia's Hand; read at AF through T1 (❤ = ♡ ⇔ RH).
Principal attachment: A10; location: Proof.
Used by the 33 anchors: none. -/
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_71_ShrinksReal

/-! # The boxes of the evaluator of the kernel shrink

`kernel_shrinks`: for every verification rectangle and every width `ε > 0`, there is a number of
panels per side such that, at a scale as fine as wished, some code of that rectangle passes the
test of the evaluator, with an enclosure of `1/(2π)` and boxes narrower than `ε`.

No `sorry`, no `axiom`. -/

namespace Topimatic.PublicProver
open BoxCheck Filter Topology ScaledPieces

/-- The enclosure of `1/(2π)` read from the ball of `1/π` at an index. -/
def piLoAt (p : Idx) : ℚ := ((invPiBall (idxP p) p.2.2.1).lo : ℚ) / 2 ^ (idxP p + 1)
def piHiAt (p : Idx) : ℚ := ((invPiBall (idxP p) p.2.2.1).hi : ℚ) / 2 ^ (idxP p + 1)

theorem piOkP_at (p : Idx) : piOkP (idxP p) p.2.2.1 (piLoAt p) (piHiAt p) = true := by
  have q : (0 : ℚ) < 2 ^ (idxP p + 1) := by positivity
  simp [piOkP, piLoAt, piHiAt, div_mul_cancel₀ _ q.ne']

/-- The enclosure of `1/(2π)` is eventually narrow, with magnitude at most one. -/
theorem pi_eventually {ε : ℚ} (hε : 0 < ε) :
    ∀ᶠ p in idxF, piHiAt p - piLoAt p ≤ ε ∧ max |piLoAt p| |piHiAt p| ≤ 1 := by
  have T := idx_piTame.inv
  have cI : ∀ᶠ p in idxF, (invPiBall (idxP p) p.2.2.1).Contains (idxP p) (1 / Real.pi) :=
    .of_forall fun p => invPiBall_sound (np := p.2.2.1) (idxP p)
  have hεR : (0 : ℝ) < ε := by exact_mod_cast hε
  filter_upwards [cI, T.rad (min (ε : ℝ) (1 / 8)) (lt_min hεR (by norm_num))] with p c r
  have q : (0 : ℝ) < 2 ^ idxP p := by positivity
  have hpi := Real.pi_gt_three
  have hinv : 1 / Real.pi < 1 / 3 := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hinv0 : 0 < 1 / Real.pi := by positivity
  have lo := Ball.lo_le c
  have lo' := (Ball.lo_ge c)
  have hi := Ball.le_hi c
  have hiu : ((invPiBall (idxP p) p.2.2.1).hi : ℝ) ≤ 1 / Real.pi * 2 ^ idxP p +
      2 * (invPiBall (idxP p) p.2.2.1).rad := by
    unfold Ball.hi; unfold Ball.Contains at c
    push_cast; linarith [(abs_le.mp c).1]
  have rmin1 := r.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) q.le)
  have rmin2 := r.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) q.le)
  have e2 : (2 : ℝ) ^ (idxP p + 1) = 2 * 2 ^ idxP p := by ring
  have wid : ((piHiAt p - piLoAt p : ℚ) : ℝ) ≤ ε := by
    simp only [piLoAt, piHiAt]
    push_cast
    rw [e2, ← sub_div, div_le_iff₀ (by positivity)]
    have : ((invPiBall (idxP p) p.2.2.1).hi : ℝ) - (invPiBall (idxP p) p.2.2.1).lo =
        2 * (invPiBall (idxP p) p.2.2.1).rad := by
      have := Ball.hi_sub_lo (invPiBall (idxP p) p.2.2.1)
      exact_mod_cast this
    rw [this]
    nlinarith
  have h14 : (1 : ℝ) / 4 < 1 / Real.pi := by
    rw [div_lt_div_iff₀ (by norm_num) (by linarith)]; linarith [Real.pi_lt_four]
  have h14' : (1 : ℝ) / 4 * 2 ^ idxP p ≤ 1 / Real.pi * 2 ^ idxP p :=
    mul_le_mul_of_nonneg_right h14.le q.le
  have loR : (0 : ℝ) ≤ ((piLoAt p : ℚ) : ℝ) := by
    simp only [piLoAt]; push_cast
    apply div_nonneg _ (by positivity)
    linarith
  have hiR : ((piHiAt p : ℚ) : ℝ) ≤ 1 := by
    simp only [piHiAt]; push_cast
    rw [e2, div_le_one (by positivity)]
    nlinarith
  have loHi : ((piLoAt p : ℚ) : ℝ) ≤ ((piHiAt p : ℚ) : ℝ) := by
    simp only [piLoAt, piHiAt]; push_cast
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  refine ⟨by exact_mod_cast wid, ?_⟩
  have h1 : (0 : ℚ) ≤ piLoAt p := by exact_mod_cast loR
  have h2 : piHiAt p ≤ 1 := by exact_mod_cast hiR
  have h3 : piLoAt p ≤ piHiAt p := by exact_mod_cast loHi
  rw [abs_of_nonneg h1, abs_of_nonneg (h1.trans h3)]
  exact max_le (h3.trans h2) h2

/-- The code of an index. -/
def codeAt (w a t : ℚ) (n k N kk k₀ k₁ : ℕ) (p : Idx) : Code :=
  ⟨w, a, t, n, k, piLoAt p, piHiAt p, idxP p, 1, N, kk, p.2.2.2.1, p.1, k₀, k₁, 2 ^ idxP p / 4,
    p.2.1, p.2.2.1⟩

theorem codeAt_params (w a t : ℚ) (n k N kk k₀ k₁ : ℕ) (p : Idx) :
    (codeAt w a t n k N kk k₀ k₁ p).params = prAt N kk k₀ k₁ p := rfl

end Topimatic.PublicProver
