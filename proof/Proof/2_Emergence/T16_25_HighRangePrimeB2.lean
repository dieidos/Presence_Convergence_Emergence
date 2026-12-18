/- Principal attachment: T16; location: Proof.
Used by the 33 anchors: none (outside the closure of the 33 anchors).
Role: support of T16, attached to its link of the schema path; not a proved step of the path. -/
import Proof.«2_Emergence».T16_15_HeightBound
import Proof.«2_Emergence».T16_21_OrderTwo
import Proof.«5_The_P_cycle».«51_Barrier_for_upper_bounds».T04_01_PropositionN

/-! High range of `Λ₂`, step 1: an upper bound on `B₂(1)`, proved with no hypothesis.

`B₂(S) = Σ_n Λ(n) n^{−1/2} (log n)² e^{−S² (log n)²/4}` (`OrderTwo.primeB2`). At `S = 1`:
  * `head2_le`: the head `Σ_{n ≤ 128}` is at most `11.8795` (true value `11.851`), term by term,
    via the bounds on `log p` and `e^x` from `HeightOne` (`term_le`);
  * `dom_le`: beyond `128`, `(log n)² e^{−(log n)²/4} ≤ 7.70 · e^{−(81/100)(log n)²/4}`, so the
    tail is dominated by that of `B(9/10)`;
  * the tail of `B(9/10)` beyond `128` is closed by Chebyshev (`EmergenceAlign.tail_le`,
    `ψ(t) ≤ θ₁₂₈ t` from `psi_le_thetaX`) and by the tangent of `u/2 − s²u²/4` (`tail_bound_s`);
  * `primeB2_one_le`: `B₂(1) ≤ 14.7` (true value `12.258`). -/

open Topimatic MeasureTheory

noncomputable section

namespace Topimatic.HighRange

/-! ## The head terms -/

/-- A vanishing term: `Λ(n) = 0`. -/
lemma term2_zero {n : ℕ} (h : ¬ IsPrimePow n) : OrderTwo.primeTerm2 1 n = 0 := by
  unfold OrderTwo.primeTerm2
  rw [HeightOne.term_zero h, zero_mul]

/-- **A term of `B₂(1)`, bounded above.** For `n = p^k`: the bound of `HeightOne.term_le`,
multiplied by `(k ℓ⁺)² ≥ (log n)²`. -/
lemma term2_le {n p k j : ℕ} {llo lhi s r R : ℝ} (hn : n = p ^ k) (hp : p.Prime) (hk : k ≠ 0)
    (hlo : llo ≤ Real.log p) (hhi : Real.log p ≤ lhi) (hllo : 0 ≤ llo) (hs0 : 0 < s)
    (hs : s ^ 2 ≤ (p : ℝ) ^ k) (hr : 0 ≤ r) (hx : (j : ℝ) + r ≤ ((k : ℝ) * llo) ^ 2 / 4)
    (hR0 : 0 < R) (hR : R ≤ 2.7182818283 ^ j * (1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24 + r ^ 5 / 120)) :
    OrderTwo.primeTerm2 1 n ≤ lhi / (s * R) * ((k : ℝ) * lhi) ^ 2 := by
  have h1 := HeightOne.term_le hn hp hk hlo hhi hllo hs0 hs hr hx hR0 hR
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hlogp : 0 ≤ Real.log p := (Real.log_pos hp1).le
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hlog : Real.log n = k * Real.log p := by
    subst hn; push_cast; rw [Real.log_pow]
  have h2 : Real.log n ^ 2 ≤ ((k : ℝ) * lhi) ^ 2 := by
    rw [hlog]
    exact pow_le_pow_left₀ (mul_nonneg hk0 hlogp) (mul_le_mul_of_nonneg_left hhi hk0) 2
  have hlhi : 0 ≤ lhi := hlogp.trans hhi
  unfold OrderTwo.primeTerm2
  exact mul_le_mul h1 h2 (sq_nonneg _) (by positivity)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- **The head**: `Σ_{n ≤ 128} Λ(n) n^{−1/2} (log n)² e^{−(log n)²/4} ≤ 11.8795` (true value `11.851`). -/
theorem head2_le : ∑ n ∈ Finset.range (128 + 1), OrderTwo.primeTerm2 1 n ≤ 11.8795 := by
  have h0 : OrderTwo.primeTerm2 1 0 ≤ 0 := (term2_zero not_isPrimePow_zero).le
  have h1 : OrderTwo.primeTerm2 1 1 ≤ 0 := (term2_zero not_isPrimePow_one).le
  have h2 : OrderTwo.primeTerm2 1 2 ≤ 0.208839 :=
    (term2_le (n := 2) (p := 2) (k := 1) (j := 0) (s := 1.4142) (r := 0.1201) (R := 1.1276)
      (by norm_num) (by norm_num) (by norm_num) HeightOne.log_two_lo
      HeightOne.log_two_hi
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans
      (by norm_num)
  have h3 : OrderTwo.primeTerm2 1 3 ≤ 0.567863 :=
    (term2_le (n := 3) (p := 3) (k := 1) (j := 0) (s := 1.732) (r := 0.3011) (R := 1.35134)
      (by norm_num) (by norm_num) (by norm_num) (HeightOne.log_ge_of_pow (p := 3) (a := 12) (b := 19) (by norm_num) (by norm_num))
      (HeightOne.log_le_of_pow (p := 3) (a := 29) (b := 46) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans
      (by norm_num)
  have h4 : OrderTwo.primeTerm2 1 4 ≤ 0.411981 :=
    (term2_le (n := 4) (p := 2) (k := 2) (j := 0) (s := 2.0) (r := 0.4804) (R := 1.6167)
      (by norm_num) (by norm_num) (by norm_num) HeightOne.log_two_lo
      HeightOne.log_two_hi
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans
      (by norm_num)
  have h5 : OrderTwo.primeTerm2 1 5 ≤ 0.976940 :=
    (term2_le (n := 5) (p := 5) (k := 1) (j := 0) (s := 2.236) (r := 0.6472) (R := 1.91007)
      (by norm_num) (by norm_num) (by norm_num) (HeightOne.log_ge_of_pow (p := 5) (a := 28) (b := 65) (by norm_num) (by norm_num))
      (HeightOne.log_le_of_pow (p := 5) (a := 31) (b := 72) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans
      (by norm_num)
  have h6 : OrderTwo.primeTerm2 1 6 ≤ 0 := (term2_zero (HeightOne.not_ppow (p := 2) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h7 : OrderTwo.primeTerm2 1 7 ≤ 1.082274 :=
    (term2_le (n := 7) (p := 7) (k := 1) (j := 0) (s := 2.6457) (r := 0.946) (R := 2.57423)
      (by norm_num) (by norm_num) (by norm_num) (HeightOne.log_ge_of_pow (p := 7) (a := 31) (b := 87) (by norm_num) (by norm_num))
      (HeightOne.log_le_of_pow (p := 7) (a := 26) (b := 73) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans
      (by norm_num)
  have h8 : OrderTwo.primeTerm2 1 8 ≤ 0.359507 :=
    (term2_le (n := 8) (p := 2) (k := 3) (j := 1) (s := 2.8284) (r := 0.081) (R := 2.94762)
      (by norm_num) (by norm_num) (by norm_num) HeightOne.log_two_lo
      HeightOne.log_two_hi
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans
      (by norm_num)
  have h9 : OrderTwo.primeTerm2 1 9 ≤ 0.531412 :=
    (term2_le (n := 9) (p := 3) (k := 2) (j := 1) (s := 3.0) (r := 0.2044) (R := 3.33475)
      (by norm_num) (by norm_num) (by norm_num) (HeightOne.log_ge_of_pow (p := 3) (a := 12) (b := 19) (by norm_num) (by norm_num))
      (HeightOne.log_le_of_pow (p := 3) (a := 29) (b := 46) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans
      (by norm_num)
  have h10 : OrderTwo.primeTerm2 1 10 ≤ 0 := (term2_zero (HeightOne.not_ppow (p := 2) (q := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h11 : OrderTwo.primeTerm2 1 11 ≤ 0.988433 :=
    (term2_le (n := 11) (p := 11) (k := 1) (j := 1) (s := 3.3166) (r := 0.4365) (R := 4.20592)
      (by norm_num) (by norm_num) (by norm_num) (HeightOne.log_ge_of_pow (p := 11) (a := 24) (b := 83) (by norm_num) (by norm_num))
      (HeightOne.log_le_of_pow (p := 11) (a := 37) (b := 128) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans
      (by norm_num)
  have h12 : OrderTwo.primeTerm2 1 12 ≤ 0 := (term2_zero (HeightOne.not_ppow (p := 2) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h13 : OrderTwo.primeTerm2 1 13 ≤ 0.905697 :=
    (term2_le (n := 13) (p := 13) (k := 1) (j := 1) (s := 3.6055) (r := 0.6443) (R := 5.17708)
      (by norm_num) (by norm_num) (by norm_num) (HeightOne.log_ge_of_pow (p := 13) (a := 10) (b := 37) (by norm_num) (by norm_num))
      (HeightOne.log_le_of_pow (p := 13) (a := 37) (b := 137) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans
      (by norm_num)
  have h14 : OrderTwo.primeTerm2 1 14 ≤ 0 := (term2_zero (HeightOne.not_ppow (p := 2) (q := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h15 : OrderTwo.primeTerm2 1 15 ≤ 0 := (term2_zero (HeightOne.not_ppow (p := 3) (q := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h16 : OrderTwo.primeTerm2 1 16 ≤ 0.195020 :=
    (term2_le (n := 16) (p := 2) (k := 4) (j := 1) (s := 4.0) (r := 0.9218) (R := 6.83058)
      (by norm_num) (by norm_num) (by norm_num) HeightOne.log_two_lo
      HeightOne.log_two_hi
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans
      (by norm_num)
  have h17 : OrderTwo.primeTerm2 1 17 ≤ 0.742299 :=
    (term2_le (n := 17) (p := 17) (k := 1) (j := 2) (s := 4.1231) (r := 0.0062) (R := 7.43501)
      (by norm_num) (by norm_num) (by norm_num) (HeightOne.log_ge_of_pow (p := 17) (a := 23) (b := 94) (by norm_num) (by norm_num))
      (HeightOne.log_le_of_pow (p := 17) (a := 34) (b := 139) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans
      (by norm_num)
  have h18 : OrderTwo.primeTerm2 1 18 ≤ 0 := (term2_zero (HeightOne.not_ppow (p := 2) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h19 : OrderTwo.primeTerm2 1 19 ≤ 0.674639 :=
    (term2_le (n := 19) (p := 19) (k := 1) (j := 2) (s := 4.3588) (r := 0.1626) (R := 8.69371)
      (by norm_num) (by norm_num) (by norm_num) (HeightOne.log_ge_of_pow (p := 19) (a := 37) (b := 157) (by norm_num) (by norm_num))
      (HeightOne.log_le_of_pow (p := 19) (a := 4) (b := 17) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans
      (by norm_num)
  have h20 : OrderTwo.primeTerm2 1 20 ≤ 0 := (term2_zero (HeightOne.not_ppow (p := 2) (q := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h21 : OrderTwo.primeTerm2 1 21 ≤ 0 := (term2_zero (HeightOne.not_ppow (p := 3) (q := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h22 : OrderTwo.primeTerm2 1 22 ≤ 0 := (term2_zero (HeightOne.not_ppow (p := 2) (q := 11) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h23 : OrderTwo.primeTerm2 1 23 ≤ 0.551559 :=
    (term2_le (n := 23) (p := 23) (k := 1) (j := 2) (s := 4.7958) (r := 0.4558) (R := 11.65565)
      (by norm_num) (by norm_num) (by norm_num) (HeightOne.log_ge_of_pow (p := 23) (a := 23) (b := 104) (by norm_num) (by norm_num))
      (HeightOne.log_le_of_pow (p := 23) (a := 21) (b := 95) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans
      (by norm_num)
  have h24 : OrderTwo.primeTerm2 1 24 ≤ 0 := (term2_zero (HeightOne.not_ppow (p := 2) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h25 : OrderTwo.primeTerm2 1 25 ≤ 0.250647 :=
    (term2_le (n := 25) (p := 5) (k := 2) (j := 2) (s := 5.0) (r := 0.5891) (R := 13.31731)
      (by norm_num) (by norm_num) (by norm_num) (HeightOne.log_ge_of_pow (p := 5) (a := 28) (b := 65) (by norm_num) (by norm_num))
      (HeightOne.log_le_of_pow (p := 5) (a := 31) (b := 72) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans
      (by norm_num)
  have h26 : OrderTwo.primeTerm2 1 26 ≤ 0 := (term2_zero (HeightOne.not_ppow (p := 2) (q := 13) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h27 : OrderTwo.primeTerm2 1 27 ≤ 0.153189 :=
    (term2_le (n := 27) (p := 3) (k := 3) (j := 2) (s := 5.1961) (r := 0.71) (R := 15.02781)
      (by norm_num) (by norm_num) (by norm_num) (HeightOne.log_ge_of_pow (p := 3) (a := 12) (b := 19) (by norm_num) (by norm_num))
      (HeightOne.log_le_of_pow (p := 3) (a := 29) (b := 46) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans
      (by norm_num)
  have h28 : OrderTwo.primeTerm2 1 28 ≤ 0 := (term2_zero (HeightOne.not_ppow (p := 2) (q := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h29 : OrderTwo.primeTerm2 1 29 ≤ 0.417804 :=
    (term2_le (n := 29) (p := 29) (k := 1) (j := 2) (s := 5.3851) (r := 0.8336) (R := 17.00267)
      (by norm_num) (by norm_num) (by norm_num) (HeightOne.log_ge_of_pow (p := 29) (a := 7) (b := 34) (by norm_num) (by norm_num))
      (HeightOne.log_le_of_pow (p := 29) (a := 36) (b := 175) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans
      (by norm_num)
  have h30 : OrderTwo.primeTerm2 1 30 ≤ 0 := (term2_zero (HeightOne.not_ppow (p := 2) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h31 : OrderTwo.primeTerm2 1 31 ≤ 0.382488 :=
    (term2_le (n := 31) (p := 31) (k := 1) (j := 2) (s := 5.5677) (r := 0.9459) (R := 19.0193)
      (by norm_num) (by norm_num) (by norm_num) (HeightOne.log_ge_of_pow (p := 31) (a := 21) (b := 104) (by norm_num) (by norm_num))
      (HeightOne.log_le_of_pow (p := 31) (a := 22) (b := 109) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans
      (by norm_num)
  have h32 : OrderTwo.primeTerm2 1 32 ≤ 0.073072 :=
    (term2_le (n := 32) (p := 2) (k := 5) (j := 3) (s := 5.6568) (r := 0.0028) (R := 20.14185)
      (by norm_num) (by norm_num) (by norm_num) HeightOne.log_two_lo
      HeightOne.log_two_hi
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans
      (by norm_num)
  have h33 : OrderTwo.primeTerm2 1 33 ≤ 0 := (term2_zero (HeightOne.not_ppow (p := 3) (q := 11) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h34 : OrderTwo.primeTerm2 1 34 ≤ 0 := (term2_zero (HeightOne.not_ppow (p := 2) (q := 17) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h35 : OrderTwo.primeTerm2 1 35 ≤ 0 := (term2_zero (HeightOne.not_ppow (p := 5) (q := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h36 : OrderTwo.primeTerm2 1 36 ≤ 0 := (term2_zero (HeightOne.not_ppow (p := 2) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h37 : OrderTwo.primeTerm2 1 37 ≤ 0.297857 :=
    (term2_le (n := 37) (p := 37) (k := 1) (j := 3) (s := 6.0827) (r := 0.2582) (R := 26.00268)
      (by norm_num) (by norm_num) (by norm_num) (HeightOne.log_ge_of_pow (p := 37) (a := 24) (b := 125) (by norm_num) (by norm_num))
      (HeightOne.log_le_of_pow (p := 37) (a := 19) (b := 99) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans
      (by norm_num)
  have h38 : OrderTwo.primeTerm2 1 38 ≤ 0 := (term2_zero (HeightOne.not_ppow (p := 2) (q := 19) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h39 : OrderTwo.primeTerm2 1 39 ≤ 0 := (term2_zero (HeightOne.not_ppow (p := 3) (q := 13) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h40 : OrderTwo.primeTerm2 1 40 ≤ 0 := (term2_zero (HeightOne.not_ppow (p := 2) (q := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h41 : OrderTwo.primeTerm2 1 41 ≤ 0.254847 :=
    (term2_le (n := 41) (p := 41) (k := 1) (j := 3) (s := 6.4031) (r := 0.4471) (R := 31.40893)
      (by norm_num) (by norm_num) (by norm_num) (HeightOne.log_ge_of_pow (p := 41) (a := 14) (b := 75) (by norm_num) (by norm_num))
      (HeightOne.log_le_of_pow (p := 41) (a := 39) (b := 209) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans
      (by norm_num)
  have h42 : OrderTwo.primeTerm2 1 42 ≤ 0 := (term2_zero (HeightOne.not_ppow (p := 2) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h43 : OrderTwo.primeTerm2 1 43 ≤ 0.236908 :=
    (term2_le (n := 43) (p := 43) (k := 1) (j := 3) (s := 6.5574) (r := 0.535) (R := 34.2943)
      (by norm_num) (by norm_num) (by norm_num) (HeightOne.log_ge_of_pow (p := 43) (a := 40) (b := 217) (by norm_num) (by norm_num))
      (HeightOne.log_le_of_pow (p := 43) (a := 7) (b := 38) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans
      (by norm_num)
  have h44 : OrderTwo.primeTerm2 1 44 ≤ 0 := (term2_zero (HeightOne.not_ppow (p := 2) (q := 11) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h45 : OrderTwo.primeTerm2 1 45 ≤ 0 := (term2_zero (HeightOne.not_ppow (p := 3) (q := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h46 : OrderTwo.primeTerm2 1 46 ≤ 0 := (term2_zero (HeightOne.not_ppow (p := 2) (q := 23) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h47 : OrderTwo.primeTerm2 1 47 ≤ 0.205294 :=
    (term2_le (n := 47) (p := 47) (k := 1) (j := 3) (s := 6.8556) (r := 0.7032) (R := 40.57319)
      (by norm_num) (by norm_num) (by norm_num) (HeightOne.log_ge_of_pow (p := 47) (a := 38) (b := 211) (by norm_num) (by norm_num))
      (HeightOne.log_le_of_pow (p := 47) (a := 9) (b := 50) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans
      (by norm_num)
  have h48 : OrderTwo.primeTerm2 1 48 ≤ 0 := (term2_zero (HeightOne.not_ppow (p := 2) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h49 : OrderTwo.primeTerm2 1 49 ≤ 0.095752 :=
    (term2_le (n := 49) (p := 7) (k := 2) (j := 3) (s := 7.0) (r := 0.7841) (R := 43.98876)
      (by norm_num) (by norm_num) (by norm_num) (HeightOne.log_ge_of_pow (p := 7) (a := 31) (b := 87) (by norm_num) (by norm_num))
      (HeightOne.log_le_of_pow (p := 7) (a := 26) (b := 73) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans
      (by norm_num)
  have h50 : OrderTwo.primeTerm2 1 50 ≤ 0 := (term2_zero (HeightOne.not_ppow (p := 2) (q := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h51 : OrderTwo.primeTerm2 1 51 ≤ 0 := (term2_zero (HeightOne.not_ppow (p := 3) (q := 17) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h52 : OrderTwo.primeTerm2 1 52 ≤ 0 := (term2_zero (HeightOne.not_ppow (p := 2) (q := 13) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h53 : OrderTwo.primeTerm2 1 53 ≤ 0.167438 :=
    (term2_le (n := 53) (p := 53) (k := 1) (j := 3) (s := 7.2801) (r := 0.9399) (R := 51.3913)
      (by norm_num) (by norm_num) (by norm_num) (HeightOne.log_ge_of_pow (p := 53) (a := 11) (b := 63) (by norm_num) (by norm_num))
      (HeightOne.log_le_of_pow (p := 53) (a := 37) (b := 212) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans
      (by norm_num)
  have h54 : OrderTwo.primeTerm2 1 54 ≤ 0 := (term2_zero (HeightOne.not_ppow (p := 2) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h55 : OrderTwo.primeTerm2 1 55 ≤ 0 := (term2_zero (HeightOne.not_ppow (p := 5) (q := 11) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h56 : OrderTwo.primeTerm2 1 56 ≤ 0 := (term2_zero (HeightOne.not_ppow (p := 2) (q := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h57 : OrderTwo.primeTerm2 1 57 ≤ 0 := (term2_zero (HeightOne.not_ppow (p := 3) (q := 19) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h58 : OrderTwo.primeTerm2 1 58 ≤ 0 := (term2_zero (HeightOne.not_ppow (p := 2) (q := 29) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h59 : OrderTwo.primeTerm2 1 59 ≤ 0.138432 :=
    (term2_le (n := 59) (p := 59) (k := 1) (j := 4) (s := 7.6811) (r := 0.1561) (R := 63.82212)
      (by norm_num) (by norm_num) (by norm_num) (HeightOne.log_ge_of_pow (p := 59) (a := 17) (b := 100) (by norm_num) (by norm_num))
      (HeightOne.log_le_of_pow (p := 59) (a := 26) (b := 153) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans
      (by norm_num)
  have h60 : OrderTwo.primeTerm2 1 60 ≤ 0 := (term2_zero (HeightOne.not_ppow (p := 2) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h61 : OrderTwo.primeTerm2 1 61 ≤ 0.130541 :=
    (term2_le (n := 61) (p := 61) (k := 1) (j := 4) (s := 7.8102) (r := 0.2217) (R := 68.14923)
      (by norm_num) (by norm_num) (by norm_num) (HeightOne.log_ge_of_pow (p := 61) (a := 14) (b := 83) (by norm_num) (by norm_num))
      (HeightOne.log_le_of_pow (p := 61) (a := 29) (b := 172) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans
      (by norm_num)
  have h62 : OrderTwo.primeTerm2 1 62 ≤ 0 := (term2_zero (HeightOne.not_ppow (p := 2) (q := 31) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h63 : OrderTwo.primeTerm2 1 63 ≤ 0 := (term2_zero (HeightOne.not_ppow (p := 3) (q := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h64 : OrderTwo.primeTerm2 1 64 ≤ 0.019852 :=
    (term2_le (n := 64) (p := 2) (k := 6) (j := 4) (s := 8.0) (r := 0.324) (R := 75.48989)
      (by norm_num) (by norm_num) (by norm_num) HeightOne.log_two_lo
      HeightOne.log_two_hi
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans
      (by norm_num)
  have h65 : OrderTwo.primeTerm2 1 65 ≤ 0 := (term2_zero (HeightOne.not_ppow (p := 5) (q := 13) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h66 : OrderTwo.primeTerm2 1 66 ≤ 0 := (term2_zero (HeightOne.not_ppow (p := 2) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h67 : OrderTwo.primeTerm2 1 67 ≤ 0.109597 :=
    (term2_le (n := 67) (p := 67) (k := 1) (j := 4) (s := 8.1853) (r := 0.4175) (R := 82.88837)
      (by norm_num) (by norm_num) (by norm_num) (HeightOne.log_ge_of_pow (p := 67) (a := 31) (b := 188) (by norm_num) (by norm_num))
      (HeightOne.log_le_of_pow (p := 67) (a := 15) (b := 91) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans
      (by norm_num)
  have h68 : OrderTwo.primeTerm2 1 68 ≤ 0 := (term2_zero (HeightOne.not_ppow (p := 2) (q := 17) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h69 : OrderTwo.primeTerm2 1 69 ≤ 0 := (term2_zero (HeightOne.not_ppow (p := 3) (q := 23) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h70 : OrderTwo.primeTerm2 1 70 ≤ 0 := (term2_zero (HeightOne.not_ppow (p := 2) (q := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h71 : OrderTwo.primeTerm2 1 71 ≤ 0.098108 :=
    (term2_le (n := 71) (p := 71) (k := 1) (j := 4) (s := 8.4261) (r := 0.5402) (R := 93.70749)
      (by norm_num) (by norm_num) (by norm_num) (HeightOne.log_ge_of_pow (p := 71) (a := 27) (b := 166) (by norm_num) (by norm_num))
      (HeightOne.log_le_of_pow (p := 71) (a := 20) (b := 123) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans
      (by norm_num)
  have h72 : OrderTwo.primeTerm2 1 72 ≤ 0 := (term2_zero (HeightOne.not_ppow (p := 2) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h73 : OrderTwo.primeTerm2 1 73 ≤ 0.092858 :=
    (term2_le (n := 73) (p := 73) (k := 1) (j := 4) (s := 8.544) (r := 0.601) (R := 99.57994)
      (by norm_num) (by norm_num) (by norm_num) (HeightOne.log_ge_of_pow (p := 73) (a := 37) (b := 229) (by norm_num) (by norm_num))
      (HeightOne.log_le_of_pow (p := 73) (a := 21) (b := 130) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans
      (by norm_num)
  have h74 : OrderTwo.primeTerm2 1 74 ≤ 0 := (term2_zero (HeightOne.not_ppow (p := 2) (q := 37) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h75 : OrderTwo.primeTerm2 1 75 ≤ 0 := (term2_zero (HeightOne.not_ppow (p := 3) (q := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h76 : OrderTwo.primeTerm2 1 76 ≤ 0 := (term2_zero (HeightOne.not_ppow (p := 2) (q := 19) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h77 : OrderTwo.primeTerm2 1 77 ≤ 0 := (term2_zero (HeightOne.not_ppow (p := 7) (q := 11) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h78 : OrderTwo.primeTerm2 1 78 ≤ 0 := (term2_zero (HeightOne.not_ppow (p := 2) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h79 : OrderTwo.primeTerm2 1 79 ≤ 0.079486 :=
    (term2_le (n := 79) (p := 79) (k := 1) (j := 4) (s := 8.8881) (r := 0.7718) (R := 118.1137)
      (by norm_num) (by norm_num) (by norm_num) (HeightOne.log_ge_of_pow (p := 79) (a := 33) (b := 208) (by norm_num) (by norm_num))
      (HeightOne.log_le_of_pow (p := 79) (a := 23) (b := 145) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans
      (by norm_num)
  have h80 : OrderTwo.primeTerm2 1 80 ≤ 0 := (term2_zero (HeightOne.not_ppow (p := 2) (q := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h81 : OrderTwo.primeTerm2 1 81 ≤ 0.019107 :=
    (term2_le (n := 81) (p := 3) (k := 4) (j := 4) (s := 9.0) (r := 0.8178) (R := 123.66703)
      (by norm_num) (by norm_num) (by norm_num) (HeightOne.log_ge_of_pow (p := 3) (a := 12) (b := 19) (by norm_num) (by norm_num))
      (HeightOne.log_le_of_pow (p := 3) (a := 29) (b := 46) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans
      (by norm_num)
  have h82 : OrderTwo.primeTerm2 1 82 ≤ 0 := (term2_zero (HeightOne.not_ppow (p := 2) (q := 41) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h83 : OrderTwo.primeTerm2 1 83 ≤ 0.071985 :=
    (term2_le (n := 83) (p := 83) (k := 1) (j := 4) (s := 9.1104) (r := 0.8814) (R := 131.77449)
      (by norm_num) (by norm_num) (by norm_num) (HeightOne.log_ge_of_pow (p := 83) (a := 8) (b := 51) (by norm_num) (by norm_num))
      (HeightOne.log_le_of_pow (p := 83) (a := 37) (b := 236) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans
      (by norm_num)
  have h84 : OrderTwo.primeTerm2 1 84 ≤ 0 := (term2_zero (HeightOne.not_ppow (p := 2) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h85 : OrderTwo.primeTerm2 1 85 ≤ 0 := (term2_zero (HeightOne.not_ppow (p := 5) (q := 17) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h86 : OrderTwo.primeTerm2 1 86 ≤ 0 := (term2_zero (HeightOne.not_ppow (p := 2) (q := 43) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h87 : OrderTwo.primeTerm2 1 87 ≤ 0 := (term2_zero (HeightOne.not_ppow (p := 3) (q := 29) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h88 : OrderTwo.primeTerm2 1 88 ≤ 0 := (term2_zero (HeightOne.not_ppow (p := 2) (q := 11) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h89 : OrderTwo.primeTerm2 1 89 ≤ 0.062465 :=
    (term2_le (n := 89) (p := 89) (k := 1) (j := 5) (s := 9.4339) (r := 0.0337) (R := 153.49991)
      (by norm_num) (by norm_num) (by norm_num) (HeightOne.log_ge_of_pow (p := 89) (a := 19) (b := 123) (by norm_num) (by norm_num))
      (HeightOne.log_le_of_pow (p := 89) (a := 21) (b := 136) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans
      (by norm_num)
  have h90 : OrderTwo.primeTerm2 1 90 ≤ 0 := (term2_zero (HeightOne.not_ppow (p := 2) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h91 : OrderTwo.primeTerm2 1 91 ≤ 0 := (term2_zero (HeightOne.not_ppow (p := 7) (q := 13) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h92 : OrderTwo.primeTerm2 1 92 ≤ 0 := (term2_zero (HeightOne.not_ppow (p := 2) (q := 23) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h93 : OrderTwo.primeTerm2 1 93 ≤ 0 := (term2_zero (HeightOne.not_ppow (p := 3) (q := 31) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h94 : OrderTwo.primeTerm2 1 94 ≤ 0 := (term2_zero (HeightOne.not_ppow (p := 2) (q := 47) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h95 : OrderTwo.primeTerm2 1 95 ≤ 0 := (term2_zero (HeightOne.not_ppow (p := 5) (q := 19) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h96 : OrderTwo.primeTerm2 1 96 ≤ 0 := (term2_zero (HeightOne.not_ppow (p := 2) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h97 : OrderTwo.primeTerm2 1 97 ≤ 0.052383 :=
    (term2_le (n := 97) (p := 97) (k := 1) (j := 5) (s := 9.8488) (r := 0.2235) (R := 185.58256)
      (by norm_num) (by norm_num) (by norm_num) (HeightOne.log_ge_of_pow (p := 97) (a := 37) (b := 244) (by norm_num) (by norm_num))
      (HeightOne.log_le_of_pow (p := 97) (a := 5) (b := 33) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans
      (by norm_num)
  have h98 : OrderTwo.primeTerm2 1 98 ≤ 0 := (term2_zero (HeightOne.not_ppow (p := 2) (q := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h99 : OrderTwo.primeTerm2 1 99 ≤ 0 := (term2_zero (HeightOne.not_ppow (p := 3) (q := 11) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h100 : OrderTwo.primeTerm2 1 100 ≤ 0 := (term2_zero (HeightOne.not_ppow (p := 2) (q := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h101 : OrderTwo.primeTerm2 1 101 ≤ 0.047834 :=
    (term2_le (n := 101) (p := 101) (k := 1) (j := 5) (s := 10.0498) (r := 0.3243) (R := 205.26437)
      (by norm_num) (by norm_num) (by norm_num) (HeightOne.log_ge_of_pow (p := 101) (a := 38) (b := 253) (by norm_num) (by norm_num))
      (HeightOne.log_le_of_pow (p := 101) (a := 3) (b := 20) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans
      (by norm_num)
  have h102 : OrderTwo.primeTerm2 1 102 ≤ 0 := (term2_zero (HeightOne.not_ppow (p := 2) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h103 : OrderTwo.primeTerm2 1 103 ≤ 0.045727 :=
    (term2_le (n := 103) (p := 103) (k := 1) (j := 5) (s := 10.1488) (r := 0.3689) (R := 214.6261)
      (by norm_num) (by norm_num) (by norm_num) (HeightOne.log_ge_of_pow (p := 103) (a := 35) (b := 234) (by norm_num) (by norm_num))
      (HeightOne.log_le_of_pow (p := 103) (a := 16) (b := 107) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans
      (by norm_num)
  have h104 : OrderTwo.primeTerm2 1 104 ≤ 0 := (term2_zero (HeightOne.not_ppow (p := 2) (q := 13) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h105 : OrderTwo.primeTerm2 1 105 ≤ 0 := (term2_zero (HeightOne.not_ppow (p := 3) (q := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h106 : OrderTwo.primeTerm2 1 106 ≤ 0 := (term2_zero (HeightOne.not_ppow (p := 2) (q := 53) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h107 : OrderTwo.primeTerm2 1 107 ≤ 0.042067 :=
    (term2_le (n := 107) (p := 107) (k := 1) (j := 5) (s := 10.344) (r := 0.4576) (R := 234.53184)
      (by norm_num) (by norm_num) (by norm_num) (HeightOne.log_ge_of_pow (p := 107) (a := 27) (b := 182) (by norm_num) (by norm_num))
      (HeightOne.log_le_of_pow (p := 107) (a := 31) (b := 209) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans
      (by norm_num)
  have h108 : OrderTwo.primeTerm2 1 108 ≤ 0 := (term2_zero (HeightOne.not_ppow (p := 2) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h109 : OrderTwo.primeTerm2 1 109 ≤ 0.040449 :=
    (term2_le (n := 109) (p := 109) (k := 1) (j := 5) (s := 10.4403) (r := 0.4997) (R := 244.61508)
      (by norm_num) (by norm_num) (by norm_num) (HeightOne.log_ge_of_pow (p := 109) (a := 30) (b := 203) (by norm_num) (by norm_num))
      (HeightOne.log_le_of_pow (p := 109) (a := 13) (b := 88) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans
      (by norm_num)
  have h110 : OrderTwo.primeTerm2 1 110 ≤ 0 := (term2_zero (HeightOne.not_ppow (p := 2) (q := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h111 : OrderTwo.primeTerm2 1 111 ≤ 0 := (term2_zero (HeightOne.not_ppow (p := 3) (q := 37) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h112 : OrderTwo.primeTerm2 1 112 ≤ 0 := (term2_zero (HeightOne.not_ppow (p := 2) (q := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h113 : OrderTwo.primeTerm2 1 113 ≤ 0.037378 :=
    (term2_le (n := 113) (p := 113) (k := 1) (j := 5) (s := 10.6301) (r := 0.5837) (R := 266.0453)
      (by norm_num) (by norm_num) (by norm_num) (HeightOne.log_ge_of_pow (p := 113) (a := 11) (b := 75) (by norm_num) (by norm_num))
      (HeightOne.log_le_of_pow (p := 113) (a := 28) (b := 191) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans
      (by norm_num)
  have h114 : OrderTwo.primeTerm2 1 114 ≤ 0 := (term2_zero (HeightOne.not_ppow (p := 2) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h115 : OrderTwo.primeTerm2 1 115 ≤ 0 := (term2_zero (HeightOne.not_ppow (p := 5) (q := 23) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h116 : OrderTwo.primeTerm2 1 116 ≤ 0 := (term2_zero (HeightOne.not_ppow (p := 2) (q := 29) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h117 : OrderTwo.primeTerm2 1 117 ≤ 0 := (term2_zero (HeightOne.not_ppow (p := 3) (q := 13) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h118 : OrderTwo.primeTerm2 1 118 ≤ 0 := (term2_zero (HeightOne.not_ppow (p := 2) (q := 59) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h119 : OrderTwo.primeTerm2 1 119 ≤ 0 := (term2_zero (HeightOne.not_ppow (p := 7) (q := 17) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h120 : OrderTwo.primeTerm2 1 120 ≤ 0 := (term2_zero (HeightOne.not_ppow (p := 2) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h121 : OrderTwo.primeTerm2 1 121 ≤ 0.016021 :=
    (term2_le (n := 121) (p := 11) (k := 2) (j := 5) (s := 11.0) (r := 0.7462) (R := 312.95923)
      (by norm_num) (by norm_num) (by norm_num) (HeightOne.log_ge_of_pow (p := 11) (a := 24) (b := 83) (by norm_num) (by norm_num))
      (HeightOne.log_le_of_pow (p := 11) (a := 37) (b := 128) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans
      (by norm_num)
  have h122 : OrderTwo.primeTerm2 1 122 ≤ 0 := (term2_zero (HeightOne.not_ppow (p := 2) (q := 61) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h123 : OrderTwo.primeTerm2 1 123 ≤ 0 := (term2_zero (HeightOne.not_ppow (p := 3) (q := 41) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h124 : OrderTwo.primeTerm2 1 124 ≤ 0 := (term2_zero (HeightOne.not_ppow (p := 2) (q := 31) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h125 : OrderTwo.primeTerm2 1 125 ≤ 0.009914 :=
    (term2_le (n := 125) (p := 5) (k := 3) (j := 5) (s := 11.1803) (r := 0.8256) (R := 338.79054)
      (by norm_num) (by norm_num) (by norm_num) (HeightOne.log_ge_of_pow (p := 5) (a := 28) (b := 65) (by norm_num) (by norm_num))
      (HeightOne.log_le_of_pow (p := 5) (a := 31) (b := 72) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans
      (by norm_num)
  have h126 : OrderTwo.primeTerm2 1 126 ≤ 0 := (term2_zero (HeightOne.not_ppow (p := 2) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).le
  have h127 : OrderTwo.primeTerm2 1 127 ≤ 0.029524 :=
    (term2_le (n := 127) (p := 127) (k := 1) (j := 5) (s := 11.2694) (r := 0.8389) (R := 343.31994)
      (by norm_num) (by norm_num) (by norm_num) (HeightOne.log_ge_of_pow (p := 127) (a := 36) (b := 251) (by norm_num) (by norm_num))
      (HeightOne.log_le_of_pow (p := 127) (a := 1) (b := 7) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans
      (by norm_num)
  have h128 : OrderTwo.primeTerm2 1 128 ≤ 0.004011 :=
    (term2_le (n := 128) (p := 2) (k := 7) (j := 5) (s := 11.3137) (r := 0.8855) (R := 359.66912)
      (by norm_num) (by norm_num) (by norm_num) HeightOne.log_two_lo
      HeightOne.log_two_hi
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans
      (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  linarith [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54, h55, h56, h57, h58, h59, h60, h61, h62, h63, h64, h65, h66, h67, h68, h69, h70, h71, h72, h73, h74, h75, h76, h77, h78, h79, h80, h81, h82, h83, h84, h85, h86, h87, h88, h89, h90, h91, h92, h93, h94, h95, h96, h97, h98, h99, h100, h101, h102, h103, h104, h105, h106, h107, h108, h109, h110, h111, h112, h113, h114, h115, h116, h117, h118, h119, h120, h121, h122, h123, h124, h125, h126, h127, h128]

/-! ## The tail -/

/-- `x e^{−cx}` decreases beyond `1/c`. -/
lemma xexp_anti {c x₀ x : ℝ} (hc : 0 < c) (h1 : 1 ≤ c * x₀) (hx : x₀ ≤ x) :
    x * Real.exp (-(c * x)) ≤ x₀ * Real.exp (-(c * x₀)) := by
  have hx₀ : 0 < x₀ := by
    by_contra h; push Not at h; nlinarith
  have hlin := Real.add_one_le_exp (c * (x - x₀))
  have hk : x ≤ x₀ * Real.exp (c * (x - x₀)) := by nlinarith
  have hsplit : x₀ * Real.exp (c * (x - x₀)) * Real.exp (-(c * x)) = x₀ * Real.exp (-(c * x₀)) := by
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [← hsplit]
  exact mul_le_mul_of_nonneg_right hk (Real.exp_pos _).le

lemma log128_eq : Real.log ((128 : ℕ) : ℝ) = 7 * Real.log 2 := by
  rw [show ((128 : ℕ) : ℝ) = 2 ^ 7 by norm_num, Real.log_pow]; norm_num

/-- **Tail domination**: beyond `128`, the term of `B₂(1)` is at most `7.70` times that of
`B(9/10)` (`(log n)² e^{−(19/400)(log n)²} ≤ 7.70` for `log n ≥ 7 log 2`). -/
lemma dom_le {n : ℕ} (hn : 129 ≤ n) :
    OrderTwo.primeTerm2 1 n ≤ 7.70 * primeTerm (9 / 10) 0 n := by
  unfold OrderTwo.primeTerm2
  rw [primeTerm_zero_eq, primeTerm_zero_eq]
  set A : ℝ := ArithmeticFunction.vonMangoldt n / Real.sqrt n with hA
  have hA0 : 0 ≤ A := div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _)
  set L : ℝ := Real.log n with hL
  have hn' : ((128 : ℕ) : ℝ) ≤ n := by exact_mod_cast (show 128 ≤ n by omega)
  have hL128 : 7 * Real.log 2 ≤ L := by
    rw [hL, ← log128_eq]; exact Real.log_le_log (by norm_num) hn'
  have hl2 := Real.log_two_gt_d9
  set x₀ : ℝ := (7 * 0.6931471803) ^ 2 with hx₀
  have hx₀L : x₀ ≤ L ^ 2 := by
    rw [hx₀]; exact pow_le_pow_left₀ (by norm_num) (by linarith) 2
  have hdec := xexp_anti (c := 19 / 400) (by norm_num) (by rw [hx₀]; norm_num) hx₀L
  have hR := HeightOne.exp_ge (j := 1) (r := 0.1182) (R := 3.0593) (x := 19 / 400 * x₀)
    (by norm_num) (by rw [hx₀]; norm_num) (by norm_num)
  have hE : Real.exp (-(19 / 400 * x₀)) ≤ 1 / 3.0593 := by
    rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) hR
  have hC : L ^ 2 * Real.exp (-(19 / 400 * L ^ 2)) ≤ 7.70 := by
    refine hdec.trans ?_
    calc x₀ * Real.exp (-(19 / 400 * x₀)) ≤ x₀ * (1 / 3.0593) :=
          mul_le_mul_of_nonneg_left hE (by rw [hx₀]; positivity)
      _ ≤ 7.70 := by rw [hx₀]; norm_num
  have hsplit : Real.exp (-(1 ^ 2 * L ^ 2) / 4)
      = Real.exp (-((9 / 10) ^ 2 * L ^ 2) / 4) * Real.exp (-(19 / 400 * L ^ 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hsplit]
  have hB : 0 ≤ A * Real.exp (-((9 / 10) ^ 2 * L ^ 2) / 4) := mul_nonneg hA0 (Real.exp_pos _).le
  calc A * (Real.exp (-((9 / 10) ^ 2 * L ^ 2) / 4) * Real.exp (-(19 / 400 * L ^ 2))) * L ^ 2
      = A * Real.exp (-((9 / 10) ^ 2 * L ^ 2) / 4) * (L ^ 2 * Real.exp (-(19 / 400 * L ^ 2))) := by
        ring
    _ ≤ A * Real.exp (-((9 / 10) ^ 2 * L ^ 2) / 4) * 7.70 := mul_le_mul_of_nonneg_left hC hB
    _ = 7.70 * (A * Real.exp (-((9 / 10) ^ 2 * L ^ 2) / 4)) := by ring

/-- **The tail closed by the tangent** of `u/2 − s²u²/4` at `a`, as soon as `s²a > 1`. -/
lemma tail_bound_s {a s : ℝ} (ha : 1 < s ^ 2 * a)
    (hint : IntegrableOn (fun u : ℝ => Real.exp (u / 2 - s ^ 2 * u ^ 2 / 4)) (Set.Ioi a)) :
    ∫ u in Set.Ioi a, Real.exp (u / 2 - s ^ 2 * u ^ 2 / 4)
      ≤ Real.exp (a / 2 - s ^ 2 * a ^ 2 / 4) / ((s ^ 2 * a - 1) / 2) := by
  have hm : -(s ^ 2 * a - 1) / 2 < 0 := by linarith
  have hg := (integrableOn_exp_mul_Ioi hm a).const_mul (Real.exp (s ^ 2 * a ^ 2 / 4))
  have hle : ∫ u in Set.Ioi a, Real.exp (u / 2 - s ^ 2 * u ^ 2 / 4)
      ≤ ∫ u in Set.Ioi a, Real.exp (s ^ 2 * a ^ 2 / 4) * Real.exp (-(s ^ 2 * a - 1) / 2 * u) :=
    setIntegral_mono_on hint hg measurableSet_Ioi (fun u _ => by
      rw [← Real.exp_add, Real.exp_le_exp]
      nlinarith [mul_nonneg (sq_nonneg s) (sq_nonneg (u - a))])
  rw [integral_const_mul, integral_exp_mul_Ioi hm a] at hle
  refine hle.trans (le_of_eq ?_)
  have e : s ^ 2 * a ^ 2 / 4 + -(s ^ 2 * a - 1) / 2 * a = a / 2 - s ^ 2 * a ^ 2 / 4 := by ring
  have ha1 : s ^ 2 * a - 1 ≠ 0 := by linarith
  rw [← e, Real.exp_add]
  field_simp

lemma sqrt128_lo : (11.3137 : ℝ) ≤ Real.sqrt ((128 : ℕ) : ℝ) :=
  Real.le_sqrt_of_sq_le (by norm_num)

lemma sqrt128_hi : Real.sqrt ((128 : ℕ) : ℝ) ≤ 11.3138 :=
  Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩

lemma sqrt128_exp : Real.exp (Real.log ((128 : ℕ) : ℝ) / 2) = Real.sqrt ((128 : ℕ) : ℝ) := by
  rw [Real.exp_half, Real.exp_log (by norm_num)]

/-- `θ₁₂₈ = log 4 · (1 + 7/√128) ≤ 2.2441`. -/
lemma theta128_le : EmergenceAlign.thetaXe ((128 : ℕ) : ℝ) ≤ 2.2441 := by
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  have hl0 : 0 < Real.log 2 := by linarith
  unfold EmergenceAlign.thetaXe Real.logb
  rw [log128_eq, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow,
    show 7 * Real.log 2 / Real.log 2 = 7 by field_simp]
  have h7 : 7 / Real.sqrt ((128 : ℕ) : ℝ) ≤ 7 / 11.3137 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) sqrt128_lo
  have hq0 : 0 ≤ 7 / Real.sqrt ((128 : ℕ) : ℝ) := by positivity
  have hm := mul_le_mul hl2'.le h7 hq0 (by norm_num)
  push_cast
  nlinarith

/-- **The tail of `B₂(1)` beyond `128`**: at most `2.798`. -/
theorem tail2_le {M : ℕ} (hM : 128 ≤ M) :
    ∑ k ∈ Finset.Ioc 128 M, OrderTwo.primeTerm2 1 k ≤ 2.798 := by
  have hl2 := Real.log_two_gt_d9
  have hexp2 : Real.exp 2 ≤ ((128 : ℕ) : ℝ) := by
    have h := EmergenceAlign.exp_two_le_eight; norm_num at h ⊢; linarith
  have hθ : ∀ t : ℝ, ((128 : ℕ) : ℝ) ≤ t →
      Chebyshev.psi t ≤ EmergenceAlign.thetaXe ((128 : ℕ) : ℝ) * t :=
    fun t ht => EmergenceAlign.psi_le_thetaX hexp2 ht
  have hsq0 : 0 < Real.sqrt ((128 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hs2 := sqrt128_hi
  have hθv := theta128_le
  -- `E = e^{−(81/400)(log 128)²} ≤ 1/117.57`
  set E : ℝ := Real.exp (-((9 / 10) ^ 2 * Real.log ((128 : ℕ) : ℝ) ^ 2) / 4) with hEdef
  have hE : E ≤ 1 / 117.57 := by
    have hx : ((4 : ℕ) : ℝ) + 0.7672 ≤ (9 / 10) ^ 2 * Real.log ((128 : ℕ) : ℝ) ^ 2 / 4 := by
      rw [log128_eq]
      have : (7 * 0.6931471803 : ℝ) ^ 2 ≤ (7 * Real.log 2) ^ 2 :=
        pow_le_pow_left₀ (by norm_num) (by linarith) 2
      norm_num at this ⊢; nlinarith
    have hR := HeightOne.exp_ge (j := 4) (r := 0.7672) (R := 117.57) (by norm_num) hx (by norm_num)
    rw [hEdef, neg_div, Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) hR
  have hE0 : 0 < E := Real.exp_pos _
  have hfX : EmergenceAlign.fX 128 (9 / 10) = (Real.sqrt ((128 : ℕ) : ℝ))⁻¹ * E := rfl
  have hNfX : ((128 : ℕ) : ℝ) * EmergenceAlign.fX 128 (9 / 10) = Real.sqrt ((128 : ℕ) : ℝ) * E := by
    rw [hfX]
    calc ((128 : ℕ) : ℝ) * ((Real.sqrt ((128 : ℕ) : ℝ))⁻¹ * E)
        = (Real.sqrt ((128 : ℕ) : ℝ) * Real.sqrt ((128 : ℕ) : ℝ))
          * ((Real.sqrt ((128 : ℕ) : ℝ))⁻¹ * E) := by
          rw [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ ((128 : ℕ) : ℝ))]
      _ = Real.sqrt ((128 : ℕ) : ℝ) * E := by field_simp
  have hfX0 : 0 ≤ EmergenceAlign.fX 128 (9 / 10) := by rw [hfX]; positivity
  -- the tail of `B(9/10)`: the tangent at `a = log 128`
  have ha : 1 < (9 / 10 : ℝ) ^ 2 * Real.log ((128 : ℕ) : ℝ) := by rw [log128_eq]; nlinarith
  have hT := tail_bound_s ha (EmergenceAlign.tail_integrable 128 (by norm_num : (0 : ℝ) < 9 / 10))
  have hT' : EmergenceAlign.tailI 128 (9 / 10) ≤ Real.sqrt ((128 : ℕ) : ℝ) * E / 1.465 := by
    unfold EmergenceAlign.tailI
    refine hT.trans ?_
    have hsplit : Real.exp (Real.log ((128 : ℕ) : ℝ) / 2
        - (9 / 10) ^ 2 * Real.log ((128 : ℕ) : ℝ) ^ 2 / 4) = Real.sqrt ((128 : ℕ) : ℝ) * E := by
      rw [hEdef, ← sqrt128_exp, ← Real.exp_add]
      congr 1; ring
    rw [hsplit]
    have hden : (1.465 : ℝ) ≤ ((9 / 10) ^ 2 * Real.log ((128 : ℕ) : ℝ) - 1) / 2 := by
      rw [log128_eq]; nlinarith
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
  have hψ0 := Chebyshev.psi_nonneg (((128 : ℕ) : ℝ))
  have h1 : ∑ k ∈ Finset.Ioc 128 M, OrderTwo.primeTerm2 1 k
      ≤ ∑ k ∈ Finset.Ioc 128 M, 7.70 * primeTerm (9 / 10) 0 k :=
    Finset.sum_le_sum fun k hk => dom_le (by simp at hk; omega)
  rw [← Finset.mul_sum] at h1
  have h2 := EmergenceAlign.tail_le (S := 9 / 10) (by norm_num) (by norm_num) hM hθ
  have h3 : -(Chebyshev.psi ((128 : ℕ) : ℝ)) * EmergenceAlign.fX 128 (9 / 10) ≤ 0 := by
    have := mul_nonneg hψ0 hfX0; linarith
  have hin : ((128 : ℕ) : ℝ) * EmergenceAlign.fX 128 (9 / 10) + EmergenceAlign.tailI 128 (9 / 10)
      ≤ 11.3138 * (1 / 117.57) + 11.3138 * (1 / 117.57) / 1.465 := by
    rw [hNfX]
    have hsE : Real.sqrt ((128 : ℕ) : ℝ) * E ≤ 11.3138 * (1 / 117.57) :=
      mul_le_mul hs2 hE hE0.le (by norm_num)
    have : Real.sqrt ((128 : ℕ) : ℝ) * E / 1.465 ≤ 11.3138 * (1 / 117.57) / 1.465 :=
      div_le_div_of_nonneg_right hsE (by norm_num)
    linarith
  have hin0 : 0 ≤ ((128 : ℕ) : ℝ) * EmergenceAlign.fX 128 (9 / 10)
      + EmergenceAlign.tailI 128 (9 / 10) := by
    have : 0 ≤ EmergenceAlign.tailI 128 (9 / 10) := by
      unfold EmergenceAlign.tailI
      exact setIntegral_nonneg measurableSet_Ioi (fun u _ => (Real.exp_pos _).le)
    positivity
  have hprod := mul_le_mul hθv hin hin0 (by norm_num)
  have hsum : ∑ k ∈ Finset.Ioc 128 M, primeTerm (9 / 10) 0 k
      ≤ 2.2441 * (11.3138 * (1 / 117.57) + 11.3138 * (1 / 117.57) / 1.465) := by
    linarith
  have := mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 7.70)
  norm_num at this ⊢
  linarith

/-- **`B₂(1) ≤ 14.7`**, with no hypothesis (true value `12.258`). -/
theorem primeB2_one_le : OrderTwo.primeB2 1 ≤ 14.7 := by
  unfold OrderTwo.primeB2
  apply Real.tsum_le_of_sum_range_le (OrderTwo.primeTerm2_nonneg 1)
  intro n
  have hM : 128 ≤ max n 128 := le_max_right n 128
  have h1 : ∑ i ∈ Finset.range n, OrderTwo.primeTerm2 1 i
      ≤ ∑ i ∈ Finset.range (max n 128 + 1), OrderTwo.primeTerm2 1 i :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => by simp at hi ⊢; omega)
      (fun i _ _ => OrderTwo.primeTerm2_nonneg 1 i)
  have h2 : ∑ i ∈ Finset.range (max n 128 + 1), OrderTwo.primeTerm2 1 i
      = ∑ i ∈ Finset.range (128 + 1), OrderTwo.primeTerm2 1 i
        + ∑ i ∈ Finset.Ioc 128 (max n 128), OrderTwo.primeTerm2 1 i := by
    rw [← Finset.sum_range_add_sum_Ico _ (by omega : 128 + 1 ≤ max n 128 + 1)]
    congr 1
  have h3 := tail2_le hM
  have h4 := head2_le
  linarith

end Topimatic.HighRange

