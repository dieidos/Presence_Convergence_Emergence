/- Second Hand (cycle C, reception) and the return; edge served: A10 (soundness of a checked reading); part of the convergence of the boxes for the public prover.
Principal attachment: A10; location: Proof.
Used by the 33 anchors: none. -/
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_28_BoxBallSound

/-! # A ball of `π` at any precision

The evaluator of the boxes knows `π` from twenty decimals: enough for every piece computed so
far, but a fixed radius, which the precision does not shrink. The converse with a public prover
holds for every verification rectangle, and needs a ball of `π` whose radius vanishes. This file
builds one from Machin's formula `π/4 = 4 arctan(1/5) − arctan(1/239)` and the series of the
arctangent:

* `arctan_tail`: for `0 ≤ x ≤ 1/2`, the series of `arctan x` cut after `n` terms is within
  `2 x^(2n+1)` of `arctan x`;
* `atanInv P q n`: a ball of `arctan(1/q)` by `n` terms, each one an exact quotient rounded to
  one unit, widened by the tail; sound for `q ≥ 2` (`atanInv_sound`);
* `piBallN P n`: a ball of `π`, sound for every `P` and `n` (`piBallN_sound`);
* `binvPos`: the inverse of a positive ball; `invPiBallN P n`: a ball of `1/π`, sound for
  every `P` and `n` (`invPiBallN_sound`): when the ball of `π` is too wide to be inverted, it
  falls back on the interval `[-1, 1]`.

Only natural-number arithmetic and structural recursion enter the definitions. That the radius
vanishes, with `n` then the precision going to infinity, is proved in `A10_47_PiBallTame`.

No `sorry`, no `axiom`. -/

namespace Topimatic.BoxCheck

/-- The series of the arctangent, cut after `n` terms, for `0 ≤ x ≤ 1/2`. -/
theorem arctan_tail {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) (n : ℕ) :
    |Real.arctan x -
        ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * x ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ)| ≤
      2 * x ^ (2 * n + 1) := by
  have hx1 : ‖x‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hx0]; linarith
  have hs := Real.hasSum_arctan hx1
  have hx2 : x ^ 2 ≤ 1 / 4 := by nlinarith
  have e : Real.arctan x -
      ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * x ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ) =
      ∑' k : ℕ, (-1 : ℝ) ^ (k + n) * x ^ (2 * (k + n) + 1) / ((2 * (k + n) + 1 : ℕ) : ℝ) := by
    have h := hs.summable.sum_add_tsum_nat_add n
    rw [hs.tsum_eq] at h
    linarith
  rw [e]
  have hg : HasSum (fun k : ℕ => x ^ (2 * n + 1) * (x ^ 2) ^ k)
      (x ^ (2 * n + 1) * (1 - x ^ 2)⁻¹) :=
    (hasSum_geometric_of_lt_one (sq_nonneg x) (by linarith)).mul_left _
  have hb : ∀ k : ℕ,
      ‖(-1 : ℝ) ^ (k + n) * x ^ (2 * (k + n) + 1) / ((2 * (k + n) + 1 : ℕ) : ℝ)‖ ≤
        x ^ (2 * n + 1) * (x ^ 2) ^ k := by
    intro k
    have hpos : (1 : ℝ) ≤ ((2 * (k + n) + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_add_left 1 (2 * (k + n))
    have hxp : 0 ≤ x ^ (2 * (k + n) + 1) := pow_nonneg hx0 _
    have h1 : |(-1 : ℝ) ^ (k + n)| = 1 := by simp
    rw [Real.norm_eq_abs, abs_div, abs_mul, h1, one_mul, abs_of_nonneg hxp,
      abs_of_pos (by linarith)]
    calc x ^ (2 * (k + n) + 1) / ((2 * (k + n) + 1 : ℕ) : ℝ) ≤ x ^ (2 * (k + n) + 1) :=
          div_le_self hxp hpos
      _ = x ^ (2 * n + 1) * (x ^ 2) ^ k := by
          rw [← pow_mul, ← pow_add]
          congr 1
          ring
  have hsum := tsum_of_norm_bounded hg hb
  rw [Real.norm_eq_abs] at hsum
  refine hsum.trans ?_
  have hinv : (1 - x ^ 2)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  exact (mul_le_mul_of_nonneg_left hinv (pow_nonneg hx0 _)).trans (by linarith)

/-- The exact quotient `1/m`, as a ball of radius one. -/
def invBall (P m : ℕ) : Ball := ⟨false, 2 ^ P / m, 1⟩

theorem invBall_sound (P : ℕ) {m : ℕ} (hm : 0 < m) : (invBall P m).Contains P (1 / (m : ℝ)) := by
  obtain ⟨lo, hi⟩ := natDiv_real (2 ^ P) m hm
  have e : ((2 ^ P : ℕ) : ℝ) / m = 1 / (m : ℝ) * 2 ^ P := by push_cast; ring
  rw [e] at lo hi
  simp only [Ball.Contains, invBall, Ball.mid, Bool.false_eq_true, if_false, Int.cast_natCast,
    Nat.cast_one]
  rw [abs_le]
  constructor <;> linarith

/-- The `k`-th term of the series of `arctan(1/q)`. -/
def atanTerm (P q k : ℕ) : Ball :=
  if k % 2 = 0 then invBall P ((2 * k + 1) * q ^ (2 * k + 1))
  else bneg (invBall P ((2 * k + 1) * q ^ (2 * k + 1)))

theorem atanTerm_sound (P : ℕ) {q : ℕ} (hq : 0 < q) (k : ℕ) :
    (atanTerm P q k).Contains P
      ((-1 : ℝ) ^ k * ((q : ℝ)⁻¹) ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ)) := by
  have hm : 0 < (2 * k + 1) * q ^ (2 * k + 1) := Nat.mul_pos (by omega) (Nat.pow_pos hq)
  have h := invBall_sound P hm
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have e : (1 : ℝ) / (((2 * k + 1) * q ^ (2 * k + 1) : ℕ) : ℝ) =
      ((q : ℝ)⁻¹) ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ) := by
    push_cast
    rw [inv_pow]
    field_simp
  rw [e] at h
  unfold atanTerm
  rcases Nat.even_or_odd k with hk | hk
  · rw [if_pos (Nat.even_iff.mp hk), hk.neg_one_pow, one_mul]
    exact h
  · rw [if_neg (by have := Nat.odd_iff.mp hk; omega), hk.neg_one_pow]
    have := bneg_sound h
    convert this using 1
    ring

theorem atanTerm_rad (P q k : ℕ) : (atanTerm P q k).rad = 1 := by
  unfold atanTerm
  split <;> rfl

/-- The first `n` terms of the series of `arctan(1/q)`. -/
def atanLoop (P q : ℕ) : ℕ → Ball
  | 0 => zeroB
  | n + 1 => badd (atanLoop P q n) (atanTerm P q n)

theorem atanLoop_sound (P : ℕ) {q : ℕ} (hq : 0 < q) : ∀ n, (atanLoop P q n).Contains P
    (∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * ((q : ℝ)⁻¹) ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ))
  | 0 => by simpa [atanLoop] using zeroB_sound P
  | n + 1 => by
    rw [Finset.sum_range_succ]
    exact badd_sound (atanLoop_sound P hq n) (atanTerm_sound P hq n)

theorem atanLoop_rad (P q : ℕ) : ∀ n, (atanLoop P q n).rad = n
  | 0 => rfl
  | n + 1 => by
    show (badd (atanLoop P q n) (atanTerm P q n)).rad = n + 1
    rw [badd_rad, atanLoop_rad P q n, atanTerm_rad]

/-- A ball of `arctan(1/q)`, by `n` terms and the bound of the tail. -/
def atanInv (P q n : ℕ) : Ball := bwiden (atanLoop P q n) (2 * 2 ^ P / q ^ (2 * n + 1) + 1)

theorem atanInv_sound (P : ℕ) {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    (atanInv P q n).Contains P (Real.arctan ((q : ℝ)⁻¹)) := by
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have x0 : (0 : ℝ) ≤ (q : ℝ)⁻¹ := by positivity
  have x1 : (q : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) hqR
  have tail := arctan_tail x0 x1 n
  have hqpos : 0 < q ^ (2 * n + 1) := Nat.pow_pos (by omega)
  refine widen_sound (atanLoop_sound P (by omega) n) ?_
  obtain ⟨_, hi⟩ := natDiv_real (2 * 2 ^ P) (q ^ (2 * n + 1)) hqpos
  have hp : (0 : ℝ) < 2 ^ P := by positivity
  have hqR0 : (q : ℝ) ≠ 0 := by linarith
  have e : 2 * ((q : ℝ)⁻¹) ^ (2 * n + 1) * 2 ^ P =
      ((2 * 2 ^ P : ℕ) : ℝ) / ((q ^ (2 * n + 1) : ℕ) : ℝ) := by
    push_cast
    rw [inv_pow]
    field_simp
  have h1 := mul_le_mul_of_nonneg_right tail hp.le
  rw [e] at h1
  refine h1.trans ?_
  push_cast at hi ⊢
  linarith

/-- **A ball of `π`**, by Machin's formula with `n` terms of each arctangent. -/
def piBallN (P n : ℕ) : Ball :=
  badd (bmul P ⟨false, 16 * 2 ^ P, 0⟩ (atanInv P 5 n))
    (bneg (bmul P ⟨false, 4 * 2 ^ P, 0⟩ (atanInv P 239 n)))

theorem piBallN_sound (P n : ℕ) : (piBallN P n).Contains P Real.pi := by
  have c : ∀ m : ℕ, (⟨false, m * 2 ^ P, 0⟩ : Ball).Contains P (m : ℝ) := fun m => by
    simp [Ball.Contains, Ball.mid]
  have h := badd_sound (bmul_sound (c 16) (atanInv_sound P (q := 5) (by norm_num) n))
    (bneg_sound (bmul_sound (c 4) (atanInv_sound P (q := 239) (by norm_num) n)))
  have machin := Real.four_mul_arctan_inv_5_sub_arctan_inv_239
  convert h using 1
  push_cast
  linarith

/-! ## The inverse of a positive ball, and `1/π` -/

/-- The inverse of a ball that lies to the right of zero. -/
def binvPos (P : ℕ) (a : Ball) : Ball :=
  ⟨false, 2 ^ (2 * P) / a.mag, a.rad * 2 ^ (2 * P) / (a.mag * (a.mag - a.rad)) + 2⟩

theorem binvPos_sound {P : ℕ} {a : Ball} {x : ℝ} (ha : a.Contains P x) (hneg : a.neg = false)
    (hr : a.rad < a.mag) : (binvPos P a).Contains P (1 / x) := by
  have hq : (0 : ℝ) < 2 ^ P := by positivity
  have hmid : (a.mid : ℝ) = a.mag := by simp [Ball.mid, hneg]
  unfold Ball.Contains at ha
  rw [hmid, abs_le] at ha
  obtain ⟨l, u⟩ := ha
  have hrm : (a.rad : ℝ) < a.mag := by exact_mod_cast hr
  have r0 : (0 : ℝ) ≤ a.rad := Nat.cast_nonneg _
  have m0 : (0 : ℝ) < a.mag := by linarith
  have d0 : (0 : ℝ) < (a.mag : ℝ) - a.rad := by linarith
  have X0 : 0 < x * 2 ^ P := by linarith
  have x0 : 0 < x := (mul_pos_iff_of_pos_right hq).mp X0
  have hmN : 0 < a.mag := by omega
  have hdN : 0 < a.mag * (a.mag - a.rad) := Nat.mul_pos hmN (Nat.sub_pos_of_lt hr)
  have p2 : ((2 ^ (2 * P) : ℕ) : ℝ) = (2 ^ P) ^ 2 := by push_cast; ring
  have Q0 : (0 : ℝ) < (2 ^ P) ^ 2 := by positivity
  have e1 : 1 / x * 2 ^ P = (2 ^ P) ^ 2 / (x * 2 ^ P) := by field_simp
  have key : |(2 ^ P) ^ 2 / (x * 2 ^ P) - (2 ^ P) ^ 2 / (a.mag : ℝ)| ≤
      (a.rad : ℝ) * (2 ^ P) ^ 2 / ((a.mag : ℝ) * ((a.mag : ℝ) - a.rad)) := by
    have e : (2 ^ P) ^ 2 / (x * 2 ^ P) - (2 ^ P) ^ 2 / (a.mag : ℝ) =
        (2 ^ P) ^ 2 * ((a.mag : ℝ) - x * 2 ^ P) / (x * 2 ^ P * a.mag) := by
      field_simp
    have hab : |(a.mag : ℝ) - x * 2 ^ P| ≤ a.rad := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [e, abs_div, abs_mul, abs_of_pos Q0, abs_of_pos (mul_pos X0 m0)]
    refine div_le_div₀ (by positivity) ?_ (mul_pos m0 d0) ?_
    · calc (2 ^ P) ^ 2 * |(a.mag : ℝ) - x * 2 ^ P| ≤ (2 ^ P) ^ 2 * a.rad :=
            mul_le_mul_of_nonneg_left hab Q0.le
        _ = (a.rad : ℝ) * (2 ^ P) ^ 2 := by ring
    · have : (a.mag : ℝ) - a.rad ≤ x * 2 ^ P := by linarith
      calc (a.mag : ℝ) * ((a.mag : ℝ) - a.rad) ≤ (a.mag : ℝ) * (x * 2 ^ P) :=
            mul_le_mul_of_nonneg_left this m0.le
        _ = x * 2 ^ P * a.mag := by ring
  have f1 := natDiv_real (2 ^ (2 * P)) a.mag hmN
  rw [p2] at f1
  have f2 := (natDiv_real (a.rad * 2 ^ (2 * P)) (a.mag * (a.mag - a.rad)) hdN).2
  rw [Nat.cast_mul, Nat.cast_mul, p2, Nat.cast_sub hr.le] at f2
  obtain ⟨k1, k2⟩ := abs_le.mp key
  simp only [Ball.Contains, binvPos, Ball.mid, Bool.false_eq_true, if_false, Int.cast_natCast]
  rw [Nat.cast_add, Nat.cast_ofNat, e1, abs_le]
  constructor <;> linarith [f1.1, f1.2]

/-- **A ball of `1/π`.** -/
def invPiBallN (P n : ℕ) : Ball :=
  if (piBallN P n).neg = false ∧ (piBallN P n).rad < (piBallN P n).mag then
    binvPos P (piBallN P n)
  else ⟨false, 0, 2 ^ P⟩

theorem invPiBallN_sound (P n : ℕ) : (invPiBallN P n).Contains P (1 / Real.pi) := by
  unfold invPiBallN
  split_ifs with h
  · exact binvPos_sound (piBallN_sound P n) h.1 h.2
  · have h3 := Real.pi_gt_three
    have hq : (0 : ℝ) < 2 ^ P := by positivity
    have h1 : 1 / Real.pi ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have h0 : 0 ≤ 1 / Real.pi := by positivity
    have hc : ((⟨false, 0, 2 ^ P⟩ : Ball).mid : ℝ) = 0 := by simp [Ball.mid]
    have h2 := mul_le_mul_of_nonneg_right h1 hq.le
    unfold Ball.Contains
    rw [hc, sub_zero, abs_of_nonneg (mul_nonneg h0 hq.le)]
    push_cast
    linarith


end Topimatic.BoxCheck
