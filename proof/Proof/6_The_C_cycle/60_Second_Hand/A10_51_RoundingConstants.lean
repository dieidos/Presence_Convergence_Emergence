/- Second Hand (cycle C, reception) and the return; edge served: A10 (soundness of a checked reading), with T15 for the panels of Alicia's Hand; part of the convergence of the boxes for the public prover.
Principal attachment: A10; location: Proof.
Used by the 33 anchors: none. -/
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_50_RoundingNTerm
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_47_PiBallTame

/-! # The rounding vanishes: the constants of the `N`-term

The three constants of the `N`-term are tame along the filter of the public prover: first the
number `np` of terms of `π`, then the number `M` of terms of the even values of ζ, then the
index, go to infinity.

* `zetaEvenBall_tame`: the ball of `ζ(2k)`, `k ≥ 2`, by `M` terms and the bound of the tail;
* `piTame_curry`: the hypothesis `PiTame` of `A10_50_RoundingNTerm` holds along this filter.

No `sorry`, no `axiom`. -/

namespace Topimatic.PublicProver
open BoxCheck Filter

theorem invPowSum_rad_le (P p : ℕ) : ∀ n : ℕ, (invPowSum P p n).rad ≤ 2 * n
  | 0 => by simp [invPowSum, zeroB]
  | n + 1 => by
    have ih := invPowSum_rad_le P p n
    have t : (if n = 0 then zeroB else intervalBall P 1 (n ^ p) 1 (n ^ p)).rad ≤ 2 := by
      split_ifs <;> simp [zeroB, intervalBall]
    show (badd (invPowSum P p n)
      (if n = 0 then zeroB else intervalBall P 1 (n ^ p) 1 (n ^ p))).rad ≤ 2 * (n + 1)
    rw [badd_rad]
    omega

/-- The tail of `ζ(p)`, read over `2^P`. -/
theorem zetaTail_le (P : ℕ) {p M : ℕ} (hp : 2 ≤ p) (hM : 1 ≤ M) :
    (zetaTail P p M : ℝ) ≤ 2 / M * 2 ^ P + 2 := by
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  have h1 : 2 ^ P / M ^ p ≤ 2 ^ P / M :=
    Nat.div_le_div_left (Nat.le_self_pow (by omega) M) hM
  have hsq : M * M ≤ M ^ p * (p - 1) := by
    calc M * M = M ^ 2 := by ring
      _ ≤ M ^ p := Nat.pow_le_pow_right hM hp
      _ ≤ M ^ p * (p - 1) := Nat.le_mul_of_pos_right _ (by omega)
  have h2 : 2 ^ P * M / (M ^ p * (p - 1)) ≤ 2 ^ P / M := by
    calc 2 ^ P * M / (M ^ p * (p - 1)) ≤ 2 ^ P * M / (M * M) :=
          Nat.div_le_div_left hsq (Nat.mul_pos hM hM)
      _ = 2 ^ P / M := Nat.mul_div_mul_right _ _ hM
  have h3 : ((2 ^ P / M : ℕ) : ℝ) ≤ 2 ^ P / M := by
    have := Nat.cast_div_le (α := ℝ) (m := 2 ^ P) (n := M)
    push_cast at this
    exact this
  have h4 : (zetaTail P p M : ℝ) ≤ 2 * ((2 ^ P / M : ℕ) : ℝ) + 2 := by
    have : zetaTail P p M ≤ 2 * (2 ^ P / M) + 2 := by
      unfold zetaTail
      omega
    exact_mod_cast this
  have e : (2 : ℝ) / M * 2 ^ P = 2 * (2 ^ P / M) := by ring
  rw [e]
  linarith

/-- **The even values of ζ.** With `M` terms, `M` then the index going to infinity, the ball of
`ζ(2k)` is tame. -/
theorem zetaEvenBall_tame {β : Type*} {m : Filter β} {prec : β → ℕ} (hp : Tendsto prec m atTop)
    {k : ℕ} (hk : 2 ≤ k) :
    Tame (atTop.curry m) (fun p : ℕ × β => prec p.2)
      (fun p => zetaEvenBall (prec p.2) k p.1) := by
  refine Tame.of_contains (x := ∑' n : ℕ, 1 / (n : ℝ) ^ (2 * k)) ?_ ?_
  · rw [eventually_curry_iff]
    filter_upwards [eventually_ge_atTop 1] with M hM
    exact .of_forall fun i => zetaEvenBall_sound (prec i) hk hM
  · intro η hη
    have η3 : 0 < η / 3 := by positivity
    rw [eventually_curry_iff]
    obtain ⟨n, hn⟩ := exists_nat_gt (6 / η)
    filter_upwards [eventually_ge_atTop (n + 1)] with M hM
    have hM1 : 1 ≤ M := by omega
    have hMR : (n : ℝ) < M := by exact_mod_cast (by omega : n < M)
    have hMpos : (0 : ℝ) < M := by exact_mod_cast hM1
    have small : (2 : ℝ) / M ≤ η / 3 := by
      rw [div_le_iff₀ hMpos]
      have := (div_lt_iff₀ hη).mp hn
      nlinarith
    filter_upwards [small_const hp ((2 : ℝ) * M + 2) _ η3] with i c
    have q : (0 : ℝ) < 2 ^ prec i := by positivity
    have r1 : ((invPowSum (prec i) (2 * k) M).rad : ℝ) ≤ 2 * M := by
      exact_mod_cast invPowSum_rad_le (prec i) (2 * k) M
    have r2 := zetaTail_le (prec i) (p := 2 * k) (M := M) (by omega) hM1
    have r3 := mul_le_mul_of_nonneg_right small q.le
    simp only [zetaEvenBall, bwiden]
    push_cast
    linarith

/-- **The constants of the `N`-term are tame** along the filter `np`, then `M`, then the
index. -/
theorem piTame_curry {β : Type*} {m : Filter β} {prec : β → ℕ} (hp : Tendsto prec m atTop) :
    PiTame (atTop.curry (atTop.curry m)) (fun p : ℕ × ℕ × β => prec p.2.2)
      (fun p => p.1) (fun p => p.2.1) := by
  have hp' : Tendsto (fun p : ℕ × β => prec p.2) (atTop.curry m) atTop := tendsto_prec_curry hp
  have ne0 : ∀ᶠ p : ℕ × ℕ × β in atTop.curry (atTop.curry m), p.1 ≠ 0 := by
    rw [eventually_curry_iff]
    filter_upwards [eventually_ge_atTop 1] with a ha
    exact .of_forall fun _ => by omega
  refine ⟨?_, ?_, fun k hk => ?_⟩
  · exact (piBallN_tame hp').congr (ne0.mono fun p h => by simp [piBall, h])
  · exact (invPiBallN_tame hp').congr (ne0.mono fun p h => by simp [invPiBall, h])
  · exact (zetaEvenBall_tame hp hk).curry


end Topimatic.PublicProver
