/- Second Hand (cycle C, reception); edge served: A10 (soundness of a checked reading), with T15 for
the panels of Alicia's Hand.
Principal attachment: A10; location: Proof.
Used by the 33 anchors: none.
Box check, step 1: midpoint-radius balls on natural numbers, and their soundness.

A real ball at precision `P` is a sign, a magnitude and a radius, all read over `2^P`:
it contains `x` when `|x·2^P - mid| ≤ rad`. The operations use only `Nat` arithmetic and
`Bool`, so that the kernel evaluates them through its accelerated natural numbers. Each
operation is proved sound once; the kernel then only computes. -/
import Mathlib

namespace Topimatic.BoxCheck

/-- A real ball: value `±mag` with radius `rad`, both over `2^P`. -/
structure Ball where
  neg : Bool
  mag : ℕ
  rad : ℕ

/-- Signed midpoint. -/
def Ball.mid (b : Ball) : ℤ := if b.neg then -(b.mag : ℤ) else b.mag

/-- The ball `b` contains the real `x`, at precision `P`. -/
def Ball.Contains (P : ℕ) (b : Ball) (x : ℝ) : Prop :=
  |x * 2 ^ P - b.mid| ≤ b.rad

def bneg (a : Ball) : Ball := ⟨!a.neg, a.mag, a.rad⟩

def badd (a b : Ball) : Ball :=
  match a.neg, b.neg with
  | true, true => ⟨true, Nat.add a.mag b.mag, Nat.add a.rad b.rad⟩
  | false, false => ⟨false, Nat.add a.mag b.mag, Nat.add a.rad b.rad⟩
  | _, _ =>
    match Nat.ble b.mag a.mag with
    | true => ⟨a.neg, Nat.sub a.mag b.mag, Nat.add a.rad b.rad⟩
    | false => ⟨b.neg, Nat.sub b.mag a.mag, Nat.add a.rad b.rad⟩

def bmul (P : ℕ) (a b : Ball) : Ball :=
  ⟨xor a.neg b.neg, Nat.shiftRight (Nat.mul a.mag b.mag) P,
    Nat.add (Nat.shiftRight (Nat.add (Nat.add (Nat.mul a.mag b.rad) (Nat.mul b.mag a.rad))
      (Nat.mul a.rad b.rad)) P) 2⟩

theorem abs_mid (b : Ball) : |(b.mid : ℝ)| = b.mag := by
  unfold Ball.mid
  split <;> simp

theorem bneg_sound {P : ℕ} {a : Ball} {x : ℝ} (h : a.Contains P x) : (bneg a).Contains P (-x) := by
  unfold Ball.Contains at *
  have : ((bneg a).mid : ℝ) = -(a.mid : ℝ) := by
    unfold bneg Ball.mid
    cases a.neg <;> simp
  rw [this, show -x * 2 ^ P - -(a.mid : ℝ) = -(x * 2 ^ P - a.mid) by ring, abs_neg]
  simpa [bneg] using h

/-- The midpoint of a sum is the sum of the midpoints, exactly. -/
theorem badd_mid (a b : Ball) : ((badd a b).mid : ℝ) = a.mid + b.mid := by
  rcases a with ⟨_ | _, m, r⟩ <;> rcases b with ⟨_ | _, n, s⟩
  case false.false => simp [badd, Ball.mid, Nat.add_eq]
  case true.true => simp [badd, Ball.mid, Nat.add_eq]; ring
  all_goals
    cases h : Nat.ble n m
    · have hlt : m < n := Nat.lt_of_not_le fun hle => by simp [Nat.ble_eq.mpr hle] at h
      simp [badd, Ball.mid, h, Nat.sub_eq, Nat.cast_sub hlt.le]
      try ring
    · have hle : n ≤ m := Nat.ble_eq.mp h
      simp [badd, Ball.mid, h, Nat.sub_eq, Nat.cast_sub hle]
      try ring

theorem badd_rad (a b : Ball) : (badd a b).rad = a.rad + b.rad := by
  rcases a with ⟨_ | _, m, r⟩ <;> rcases b with ⟨_ | _, n, s⟩ <;> simp only [badd] <;>
    first | rfl | (cases Nat.ble n m <;> rfl)

theorem badd_sound {P : ℕ} {a b : Ball} {x y : ℝ} (ha : a.Contains P x) (hb : b.Contains P y) :
    (badd a b).Contains P (x + y) := by
  unfold Ball.Contains at *
  rw [badd_mid, badd_rad]
  push_cast
  calc |(x + y) * 2 ^ P - (a.mid + b.mid)| = |(x * 2 ^ P - a.mid) + (y * 2 ^ P - b.mid)| := by
        ring_nf
    _ ≤ |x * 2 ^ P - a.mid| + |y * 2 ^ P - b.mid| := abs_add_le _ _
    _ ≤ _ := add_le_add ha hb

/-- Floor division, read in the reals. -/
theorem natDiv_real (n d : ℕ) (hd : 0 < d) :
    ((n / d : ℕ) : ℝ) ≤ (n : ℝ) / d ∧ (n : ℝ) / d < (n / d : ℕ) + 1 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  constructor
  · rw [le_div_iff₀ hd']
    exact_mod_cast Nat.div_mul_le_self n d
  · rw [div_lt_iff₀ hd']
    have := Nat.lt_div_mul_add (a := n) hd
    have h2 : n < (n / d + 1) * d := by nlinarith [Nat.div_add_mod n d, Nat.mod_lt n hd]
    exact_mod_cast h2

theorem mid_eq (b : Ball) : (b.mid : ℝ) = (if b.neg then -1 else 1) * (b.mag : ℝ) := by
  unfold Ball.mid
  split <;> simp

theorem sign_xor (p q : Bool) :
    (if xor p q then (-1 : ℝ) else 1) = (if p then -1 else 1) * (if q then -1 else 1) := by
  cases p <;> cases q <;> simp

theorem abs_sign (p : Bool) : |(if p then (-1 : ℝ) else 1)| = 1 := by
  cases p <;> simp

theorem bmul_mid (P : ℕ) (a b : Ball) :
    |(a.mid : ℝ) * b.mid / 2 ^ P - (bmul P a b).mid| ≤ 1 := by
  have hp : (0 : ℕ) < 2 ^ P := by positivity
  obtain ⟨lo, hi⟩ := natDiv_real (a.mag * b.mag) (2 ^ P) hp
  have key : |(a.mag * b.mag : ℝ) / 2 ^ P - ((a.mag * b.mag / 2 ^ P : ℕ) : ℝ)| ≤ 1 := by
    push_cast at lo hi
    rw [abs_le]
    constructor <;> linarith
  rw [mid_eq a, mid_eq b, mid_eq (bmul P a b)]
  have hm : (bmul P a b).mag = a.mag * b.mag / 2 ^ P := by
    simp [bmul, Nat.shiftRight_eq_div_pow, Nat.mul_eq]
  have hn : (bmul P a b).neg = xor a.neg b.neg := rfl
  rw [hm, hn, sign_xor]
  set sa : ℝ := if a.neg then -1 else 1
  set sb : ℝ := if b.neg then -1 else 1
  have e : sa * (a.mag : ℝ) * (sb * b.mag) / 2 ^ P - sa * sb * ((a.mag * b.mag / 2 ^ P : ℕ) : ℝ) =
      (sa * sb) * ((a.mag * b.mag : ℝ) / 2 ^ P - ((a.mag * b.mag / 2 ^ P : ℕ) : ℝ)) := by ring
  rw [e, abs_mul, abs_mul, abs_sign, abs_sign, one_mul, one_mul]
  exact key

theorem bmul_sound {P : ℕ} {a b : Ball} {x y : ℝ} (ha : a.Contains P x) (hb : b.Contains P y) :
    (bmul P a b).Contains P (x * y) := by
  unfold Ball.Contains at *
  set X := x * 2 ^ P
  set Y := y * 2 ^ P
  set A : ℝ := ((a.mid : ℤ) : ℝ)
  set B : ℝ := ((b.mid : ℤ) : ℝ)
  have hq : (0 : ℝ) < 2 ^ P := by positivity
  have hA : |A| = a.mag := abs_mid a
  have hB : |B| = b.mag := abs_mid b
  -- the analytic error, before rounding
  have err : |X * Y - A * B| ≤ a.mag * b.rad + b.mag * a.rad + a.rad * b.rad := by
    have e : X * Y - A * B = (X - A) * (Y - B) + (X - A) * B + A * (Y - B) := by ring
    rw [e]
    calc _ ≤ |(X - A) * (Y - B)| + |(X - A) * B| + |A * (Y - B)| := abs_add_three _ _ _
      _ = |X - A| * |Y - B| + |X - A| * |B| + |A| * |Y - B| := by
          rw [abs_mul, abs_mul, abs_mul]
      _ ≤ a.rad * b.rad + a.rad * b.mag + a.mag * b.rad := by
          rw [hA, hB]
          gcongr
      _ = _ := by ring
  set N := a.mag * b.rad + b.mag * a.rad + a.rad * b.rad
  obtain ⟨_, hi⟩ := natDiv_real N (2 ^ P) (by positivity)
  have hrad : ((bmul P a b).rad : ℝ) = ((N / 2 ^ P : ℕ) : ℝ) + 2 := by
    simp [bmul, Nat.shiftRight_eq_div_pow, Nat.add_eq, Nat.mul_eq, N]
  have hround := bmul_mid P a b
  have split : x * y * 2 ^ P - (bmul P a b).mid =
      (X * Y - A * B) / 2 ^ P + (A * B / 2 ^ P - (bmul P a b).mid) := by
    simp only [X, Y]
    field_simp
    ring
  rw [split, hrad]
  calc _ ≤ |(X * Y - A * B) / 2 ^ P| + |A * B / 2 ^ P - (bmul P a b).mid| := abs_add_le _ _
    _ ≤ (N : ℝ) / 2 ^ P + 1 := by
        gcongr
        rw [abs_div, abs_of_pos hq]
        gcongr
        exact_mod_cast err
    _ ≤ _ := by push_cast at hi ⊢; linarith

/-! Complex balls: a ball for the real part and one for the imaginary part. -/

structure CBall where
  re : Ball
  im : Ball

def CBall.Contains (P : ℕ) (c : CBall) (z : ℂ) : Prop :=
  c.re.Contains P z.re ∧ c.im.Contains P z.im

def cadd (a b : CBall) : CBall := ⟨badd a.re b.re, badd a.im b.im⟩

def cmul (P : ℕ) (a b : CBall) : CBall :=
  ⟨badd (bmul P a.re b.re) (bneg (bmul P a.im b.im)),
    badd (bmul P a.re b.im) (bmul P a.im b.re)⟩

/-- Complex ball times real ball. -/
def cscale (P : ℕ) (a : CBall) (r : Ball) : CBall := ⟨bmul P a.re r, bmul P a.im r⟩

theorem cadd_sound {P : ℕ} {a b : CBall} {z w : ℂ} (ha : a.Contains P z) (hb : b.Contains P w) :
    (cadd a b).Contains P (z + w) :=
  ⟨by simpa using badd_sound ha.1 hb.1, by simpa using badd_sound ha.2 hb.2⟩

theorem cmul_sound {P : ℕ} {a b : CBall} {z w : ℂ} (ha : a.Contains P z) (hb : b.Contains P w) :
    (cmul P a b).Contains P (z * w) := by
  refine ⟨?_, ?_⟩
  · have h := badd_sound (bmul_sound ha.1 hb.1) (bneg_sound (bmul_sound ha.2 hb.2))
    simpa [Complex.mul_re, sub_eq_add_neg] using h
  · have h := badd_sound (bmul_sound ha.1 hb.2) (bmul_sound ha.2 hb.1)
    simpa [Complex.mul_im] using h

theorem cscale_sound {P : ℕ} {a : CBall} {r : Ball} {z : ℂ} {x : ℝ}
    (ha : a.Contains P z) (hr : r.Contains P x) : (cscale P a r).Contains P (z * x) :=
  ⟨by simpa using bmul_sound ha.1 hr, by simpa using bmul_sound ha.2 hr⟩

/-! Exponential of a complex ball: Taylor sum, explicit remainder, then repeated squaring. -/

def bdivNat (a : Ball) (k : ℕ) : Ball := ⟨a.neg, a.mag / k, a.rad / k + 2⟩

theorem bdivNat_sound {P : ℕ} {a : Ball} {x : ℝ} {k : ℕ} (hk : 0 < k) (h : a.Contains P x) :
    (bdivNat a k).Contains P (x / k) := by
  unfold Ball.Contains at *
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨lo, hi⟩ := natDiv_real a.mag k hk
  obtain ⟨_, hir⟩ := natDiv_real a.rad k hk
  rw [mid_eq (bdivNat a k), mid_eq a] at *
  set sg : ℝ := if a.neg then -1 else 1
  have hsg : |sg| = 1 := abs_sign a.neg
  have hn : (bdivNat a k).neg = a.neg := rfl
  have hm : (bdivNat a k).mag = a.mag / k := rfl
  have hr : ((bdivNat a k).rad : ℝ) = ((a.rad / k : ℕ) : ℝ) + 2 := by
    simp [bdivNat]
  rw [hn, hm, hr]
  have split : x / k * 2 ^ P - sg * ((a.mag / k : ℕ) : ℝ) =
      (x * 2 ^ P - sg * a.mag) / k + sg * ((a.mag : ℝ) / k - ((a.mag / k : ℕ) : ℝ)) := by
    field_simp
    ring
  rw [split]
  calc _ ≤ |(x * 2 ^ P - sg * a.mag) / k| + |sg * ((a.mag : ℝ) / k - ((a.mag / k : ℕ) : ℝ))| :=
        abs_add_le _ _
    _ ≤ (a.rad : ℝ) / k + 1 := by
        gcongr
        · rw [abs_div, abs_of_pos hk']
          gcongr
        · rw [abs_mul, hsg, one_mul, abs_le]
          constructor <;> linarith
    _ ≤ _ := by linarith

def cdivNat (c : CBall) (k : ℕ) : CBall := ⟨bdivNat c.re k, bdivNat c.im k⟩

theorem cdivNat_sound {P : ℕ} {c : CBall} {z : ℂ} {k : ℕ} (hk : 0 < k) (h : c.Contains P z) :
    (cdivNat c k).Contains P (z / k) := by
  refine ⟨?_, ?_⟩
  · simpa [Complex.div_natCast_re] using bdivNat_sound hk h.1
  · simpa [Complex.div_natCast_im] using bdivNat_sound hk h.2

/-- Widen both components of a complex ball by `R`. -/
def cwiden (c : CBall) (R : ℕ) : CBall :=
  ⟨⟨c.re.neg, c.re.mag, c.re.rad + R⟩, ⟨c.im.neg, c.im.mag, c.im.rad + R⟩⟩

theorem widen_sound {P : ℕ} {b : Ball} {x x' : ℝ} {R : ℕ} (h : b.Contains P x)
    (hx : |x' - x| * 2 ^ P ≤ R) : (⟨b.neg, b.mag, b.rad + R⟩ : Ball).Contains P x' := by
  unfold Ball.Contains at *
  have hq : (0 : ℝ) < 2 ^ P := by positivity
  have hm : ((⟨b.neg, b.mag, b.rad + R⟩ : Ball).mid : ℝ) = (b.mid : ℝ) := rfl
  rw [hm]
  push_cast
  calc |x' * 2 ^ P - (b.mid : ℝ)| = |(x' - x) * 2 ^ P + (x * 2 ^ P - b.mid)| := by ring_nf
    _ ≤ |(x' - x) * 2 ^ P| + |x * 2 ^ P - b.mid| := abs_add_le _ _
    _ ≤ _ := by rw [abs_mul, abs_of_pos hq]; linarith

theorem cwiden_sound {P : ℕ} {c : CBall} {z z' : ℂ} {R : ℕ} (h : c.Contains P z)
    (hz : ‖z' - z‖ * 2 ^ P ≤ R) : (cwiden c R).Contains P z' := by
  have hq : (0 : ℝ) < 2 ^ P := by positivity
  have hre : |z'.re - z.re| * 2 ^ P ≤ R :=
    le_trans (mul_le_mul_of_nonneg_right (by simpa using Complex.abs_re_le_norm (z' - z)) hq.le) hz
  have him : |z'.im - z.im| * 2 ^ P ≤ R :=
    le_trans (mul_le_mul_of_nonneg_right (by simpa using Complex.abs_im_le_norm (z' - z)) hq.le) hz
  exact ⟨widen_sound h.1 hre, widen_sound h.2 him⟩

/-- An upper bound of `‖z‖ · 2^P` read from the ball. -/
def cnormUB (c : CBall) : ℕ := c.re.mag + c.re.rad + (c.im.mag + c.im.rad)

theorem abs_le_of_contains {P : ℕ} {b : Ball} {x : ℝ} (h : b.Contains P x) :
    |x| * 2 ^ P ≤ b.mag + b.rad := by
  unfold Ball.Contains at h
  have hq : (0 : ℝ) < 2 ^ P := by positivity
  have := abs_mid b
  calc |x| * 2 ^ P = |x * 2 ^ P| := by rw [abs_mul, abs_of_pos hq]
    _ = |(x * 2 ^ P - b.mid) + b.mid| := by ring_nf
    _ ≤ |x * 2 ^ P - b.mid| + |(b.mid : ℝ)| := abs_add_le _ _
    _ ≤ _ := by rw [this]; linarith

theorem norm_le_of_contains {P : ℕ} {c : CBall} {z : ℂ} (h : c.Contains P z) :
    ‖z‖ * 2 ^ P ≤ cnormUB c := by
  have hq : (0 : ℝ) < 2 ^ P := by positivity
  have h1 := abs_le_of_contains h.1
  have h2 := abs_le_of_contains h.2
  calc ‖z‖ * 2 ^ P ≤ (|z.re| + |z.im|) * 2 ^ P :=
        mul_le_mul_of_nonneg_right (Complex.norm_le_abs_re_add_abs_im z) hq.le
    _ ≤ _ := by unfold cnormUB; push_cast; linarith

def oneC (P : ℕ) : CBall := ⟨⟨false, 2 ^ P, 0⟩, ⟨false, 0, 0⟩⟩
def zeroCB : CBall := ⟨⟨false, 0, 0⟩, ⟨false, 0, 0⟩⟩

theorem oneC_sound (P : ℕ) : (oneC P).Contains P 1 := by
  refine ⟨?_, ?_⟩ <;> simp [oneC, Ball.Contains, Ball.mid]

theorem zeroCB_sound (P : ℕ) : zeroCB.Contains P 0 := by
  refine ⟨?_, ?_⟩ <;> simp [zeroCB, Ball.Contains, Ball.mid]

/-- `n` more Taylor terms: `t` holds `w^j/j!`, `acc` holds the sum of the terms before `j`. -/
def expLoop (P : ℕ) (v : CBall) : ℕ → ℕ → CBall → CBall → CBall
  | 0, _, _, acc => acc
  | n + 1, j, t, acc => expLoop P v n (j + 1) (cdivNat (cmul P t v) (j + 1)) (cadd acc t)

theorem expLoop_sound {P : ℕ} {v : CBall} {w : ℂ} (hv : v.Contains P w) :
    ∀ (n j : ℕ) (t acc : CBall), t.Contains P (w ^ j / j.factorial) →
      acc.Contains P (∑ m ∈ Finset.range j, w ^ m / m.factorial) →
      (expLoop P v n j t acc).Contains P (∑ m ∈ Finset.range (j + n), w ^ m / m.factorial) := by
  intro n
  induction n with
  | zero => intro j t acc _ hacc; simpa [expLoop] using hacc
  | succ n ih =>
    intro j t acc ht hacc
    have ht' : (cdivNat (cmul P t v) (j + 1)).Contains P (w ^ (j + 1) / (j + 1).factorial) := by
      have := cdivNat_sound (k := j + 1) (by omega) (cmul_sound ht hv)
      convert this using 1
      rw [Nat.factorial_succ]
      push_cast
      have : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
      field_simp
      ring
    have hacc' := cadd_sound hacc ht
    rw [← Finset.sum_range_succ] at hacc'
    have := ih (j + 1) _ _ ht' hacc'
    rw [show j + 1 + n = j + (n + 1) by omega] at this
    simpa [expLoop] using this

/-- Remainder of the Taylor sum of order `d`, as a numerator over `2^P`, from `ρ ≥ ‖w‖·2^P`. -/
def remBound (P d ρ : ℕ) : ℕ := ρ ^ d * (d + 1) / (2 ^ (P * (d - 1)) * (d.factorial * d)) + 1

/-- Exponential of a complex ball of norm at most one, by `d` Taylor terms. -/
def cexpSmall (P d : ℕ) (v : CBall) : CBall :=
  cwiden (expLoop P v d 0 (oneC P) zeroCB) (remBound P d (cnormUB v))

theorem cexpSmall_sound {P d : ℕ} {v : CBall} {w : ℂ} (hv : v.Contains P w) (hd : 0 < d)
    (hρ : cnormUB v ≤ 2 ^ P) : (cexpSmall P d v).Contains P (Complex.exp w) := by
  have hq : (0 : ℝ) < 2 ^ P := by positivity
  have hsum := expLoop_sound hv d 0 (oneC P) zeroCB (by simpa using oneC_sound P)
    (by simpa using zeroCB_sound P)
  rw [zero_add] at hsum
  refine cwiden_sound hsum ?_
  have hnorm : ‖w‖ * 2 ^ P ≤ cnormUB v := norm_le_of_contains hv
  have hw1 : ‖w‖ ≤ 1 := by
    have : ‖w‖ * 2 ^ P ≤ 2 ^ P := hnorm.trans (by exact_mod_cast hρ)
    nlinarith
  have hb := Complex.exp_bound hw1 hd
  have hρ' : ‖w‖ ≤ (cnormUB v : ℝ) / 2 ^ P := by rw [le_div_iff₀ hq]; exact hnorm
  set ρ : ℝ := (cnormUB v : ℝ)
  have hfac : (0 : ℝ) < (d.factorial : ℝ) * d := by
    have : (0 : ℝ) < d := by exact_mod_cast hd
    have : (0 : ℝ) < d.factorial := by exact_mod_cast d.factorial_pos
    positivity
  obtain ⟨_, hi⟩ := natDiv_real (cnormUB v ^ d * (d + 1)) (2 ^ (P * (d - 1)) * (d.factorial * d))
    (by positivity)
  have key : ‖w‖ ^ d * ((d.succ : ℝ) * ((d.factorial : ℝ) * d)⁻¹) * 2 ^ P ≤
      ((cnormUB v ^ d * (d + 1) : ℕ) : ℝ) / ((2 ^ (P * (d - 1)) * (d.factorial * d) : ℕ) : ℝ) := by
    have hpow : ‖w‖ ^ d ≤ (ρ / 2 ^ P) ^ d := pow_le_pow_left₀ (norm_nonneg _) hρ' d
    have e : (ρ / 2 ^ P) ^ d * ((d.succ : ℝ) * ((d.factorial : ℝ) * d)⁻¹) * 2 ^ P =
        (ρ ^ d * (d + 1)) / ((2 : ℝ) ^ (P * (d - 1)) * ((d.factorial : ℝ) * d)) := by
      obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
      simp only [Nat.add_sub_cancel, pow_succ, pow_mul, div_pow, Nat.succ_eq_add_one]
      push_cast
      field_simp
    calc _ ≤ (ρ / 2 ^ P) ^ d * ((d.succ : ℝ) * ((d.factorial : ℝ) * d)⁻¹) * 2 ^ P := by
          gcongr
      _ = _ := by rw [e]; push_cast; ring
  calc ‖Complex.exp w - ∑ m ∈ Finset.range d, w ^ m / m.factorial‖ * 2 ^ P
      ≤ ‖w‖ ^ d * ((d.succ : ℝ) * ((d.factorial : ℝ) * d)⁻¹) * 2 ^ P :=
        mul_le_mul_of_nonneg_right hb hq.le
    _ ≤ _ := key
    _ ≤ (remBound P d (cnormUB v) : ℝ) := by
        unfold remBound
        push_cast at hi ⊢
        linarith

/-- `k` squarings. -/
def csqLoop (P : ℕ) : ℕ → CBall → CBall
  | 0, c => c
  | k + 1, c => csqLoop P k (cmul P c c)

theorem csqLoop_sound {P : ℕ} : ∀ (k : ℕ) {c : CBall} {z : ℂ}, c.Contains P z →
    (csqLoop P k c).Contains P (z ^ (2 ^ k)) := by
  intro k
  induction k with
  | zero => intro c z h; simpa [csqLoop] using h
  | succ k ih =>
    intro c z h
    have := ih (cmul_sound h h)
    simp only [csqLoop]
    rw [show 2 ^ (k + 1) = 2 * 2 ^ k by ring, pow_mul, sq]
    exact this

/-- Exponential of any complex ball: divide by `2^k`, sum `d` terms, square `k` times. -/
def cexp (P d k : ℕ) (v : CBall) : CBall := csqLoop P k (cexpSmall P d (cdivNat v (2 ^ k)))

/-- The test that makes `cexp` sound: the reduced argument has norm at most one. -/
def cexpOk (P k : ℕ) (v : CBall) : Bool := Nat.ble (cnormUB (cdivNat v (2 ^ k))) (2 ^ P)

theorem cexp_sound {P d k : ℕ} {v : CBall} {w : ℂ} (hv : v.Contains P w) (hd : 0 < d)
    (hok : cexpOk P k v = true) : (cexp P d k v).Contains P (Complex.exp w) := by
  have hk : 0 < 2 ^ k := by positivity
  have hsmall := cexpSmall_sound (d := d) (cdivNat_sound hk hv) hd (Nat.ble_eq.mp hok)
  have := csqLoop_sound k hsmall
  rw [← Complex.exp_nat_mul] at this
  have e : ((2 ^ k : ℕ) : ℂ) * (w / ((2 ^ k : ℕ) : ℂ)) = w :=
    mul_div_cancel₀ w (by exact_mod_cast hk.ne')
  rwa [e] at this

/-! Logarithm of a natural number, as a real ball. -/

def zeroB : Ball := ⟨false, 0, 0⟩

theorem zeroB_sound (P : ℕ) : zeroB.Contains P 0 := by simp [zeroB, Ball.Contains, Ball.mid]

/-- `n` more terms of `Σ x^(i+1)/(i+1)`: `p` holds `x^(i+1)`, `acc` the terms before `i`. -/
def logLoop (P : ℕ) (x : Ball) : ℕ → ℕ → Ball → Ball → Ball
  | 0, _, _, acc => acc
  | n + 1, i, p, acc => logLoop P x n (i + 1) (bmul P p x) (badd acc (bdivNat p (i + 1)))

theorem logLoop_sound {P : ℕ} {x : Ball} {x₀ : ℝ} (hx : x.Contains P x₀) :
    ∀ (n i : ℕ) (p acc : Ball), p.Contains P (x₀ ^ (i + 1)) →
      acc.Contains P (∑ j ∈ Finset.range i, x₀ ^ (j + 1) / (j + 1)) →
      (logLoop P x n i p acc).Contains P (∑ j ∈ Finset.range (i + n), x₀ ^ (j + 1) / (j + 1)) := by
  intro n
  induction n with
  | zero => intro i p acc _ hacc; simpa [logLoop] using hacc
  | succ n ih =>
    intro i p acc hp hacc
    have hp' : (bmul P p x).Contains P (x₀ ^ (i + 1 + 1)) := by
      simpa [pow_succ] using bmul_sound hp hx
    have hacc' := badd_sound hacc (bdivNat_sound (k := i + 1) (by omega) hp)
    rw [show (x₀ ^ (i + 1) / ((i + 1 : ℕ) : ℝ)) = x₀ ^ (i + 1) / ((i : ℝ) + 1) by push_cast; ring,
      ← Finset.sum_range_succ] at hacc'
    have := ih (i + 1) _ _ hp' hacc'
    rw [show i + 1 + n = i + (n + 1) by omega] at this
    simpa [logLoop] using this

/-- Widen a real ball by `R`. -/
def bwiden (b : Ball) (R : ℕ) : Ball := ⟨b.neg, b.mag, b.rad + R⟩

/-- `-log(1 - x)` for `|x| ≤ 1/2`, by `n` terms; the remainder is at most `2|x|^(n+1)`. -/
def logSmall (P n : ℕ) (x : Ball) : Ball :=
  bwiden (logLoop P x n 0 x zeroB) (2 * (x.mag + x.rad) ^ (n + 1) / 2 ^ (P * n) + 1)

def logSmallOk (P : ℕ) (x : Ball) : Bool := Nat.ble (2 * (x.mag + x.rad)) (2 ^ P)

theorem logSmall_sound {P n : ℕ} {x : Ball} {x₀ : ℝ} (hx : x.Contains P x₀)
    (hok : logSmallOk P x = true) : (logSmall P n x).Contains P (-Real.log (1 - x₀)) := by
  have hq : (0 : ℝ) < 2 ^ P := by positivity
  have hsum := logLoop_sound hx n 0 x zeroB (by simpa using hx) (by simpa using zeroB_sound P)
  rw [zero_add] at hsum
  have hρ : |x₀| * 2 ^ P ≤ x.mag + x.rad := abs_le_of_contains hx
  have hok' : 2 * ((x.mag + x.rad : ℕ) : ℝ) ≤ 2 ^ P := by exact_mod_cast Nat.ble_eq.mp hok
  have hhalf : |x₀| ≤ 1 / 2 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    push_cast at hok'
    nlinarith
  have hlt : |x₀| < 1 := by linarith
  have hb := Real.abs_log_sub_add_sum_range_le hlt n
  refine widen_sound hsum ?_
  set S := ∑ j ∈ Finset.range n, x₀ ^ (j + 1) / (j + 1)
  have e : -Real.log (1 - x₀) - S = -(S + Real.log (1 - x₀)) := by ring
  rw [e, abs_neg]
  have h1 : |x₀| ^ (n + 1) / (1 - |x₀|) ≤ 2 * |x₀| ^ (n + 1) := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [pow_nonneg (abs_nonneg x₀) (n + 1)]
  obtain ⟨_, hi⟩ := natDiv_real (2 * (x.mag + x.rad) ^ (n + 1)) (2 ^ (P * n)) (by positivity)
  have h2 : 2 * |x₀| ^ (n + 1) * 2 ^ P ≤
      ((2 * (x.mag + x.rad) ^ (n + 1) : ℕ) : ℝ) / ((2 ^ (P * n) : ℕ) : ℝ) := by
    have hx' : |x₀| ≤ ((x.mag + x.rad : ℕ) : ℝ) / 2 ^ P := by
      rw [le_div_iff₀ hq]; exact_mod_cast hρ
    have hp := pow_le_pow_left₀ (abs_nonneg x₀) hx' (n + 1)
    calc 2 * |x₀| ^ (n + 1) * 2 ^ P ≤ 2 * (((x.mag + x.rad : ℕ) : ℝ) / 2 ^ P) ^ (n + 1) * 2 ^ P := by
          gcongr
      _ = _ := by
          push_cast
          rw [div_pow, pow_succ (2 ^ P : ℝ), pow_mul]
          field_simp
  calc |S + Real.log (1 - x₀)| * 2 ^ P ≤ 2 * |x₀| ^ (n + 1) * 2 ^ P :=
        mul_le_mul_of_nonneg_right (hb.trans h1) hq.le
    _ ≤ _ := h2
    _ ≤ _ := by push_cast at hi ⊢; linarith

/-- The exact rational `(a - b)/a` as a ball of radius one. -/
def ratBall (P a b : ℕ) : Ball := ⟨false, (a - b) * 2 ^ P / a, 1⟩

theorem ratBall_sound (P : ℕ) {a b : ℕ} (ha : 0 < a) (hba : b ≤ a) :
    (ratBall P a b).Contains P (((a : ℝ) - b) / a) := by
  have hmid : ((ratBall P a b).mid : ℝ) = (((a - b) * 2 ^ P / a : ℕ) : ℝ) := by
    simp only [ratBall, Ball.mid, Bool.false_eq_true, if_false, Int.cast_natCast]
  have hrad : ((ratBall P a b).rad : ℝ) = 1 := by simp [ratBall]
  unfold Ball.Contains
  rw [hmid, hrad]
  obtain ⟨lo, hi⟩ := natDiv_real ((a - b) * 2 ^ P) a ha
  rw [Nat.cast_mul, Nat.cast_sub hba, Nat.cast_pow, Nat.cast_ofNat] at lo hi
  have e : ((a : ℝ) - b) * 2 ^ P / a = ((a : ℝ) - b) / a * 2 ^ P := by ring
  rw [e] at lo hi
  rw [abs_le]
  constructor <;> linarith

/-! `n^(-s)` as a complex ball. -/

def cneg (c : CBall) : CBall := ⟨bneg c.re, bneg c.im⟩

theorem cneg_sound {P : ℕ} {c : CBall} {z : ℂ} (h : c.Contains P z) : (cneg c).Contains P (-z) :=
  ⟨by simpa using bneg_sound h.1, by simpa using bneg_sound h.2⟩

/-- `n^(-s) = exp(-s log n)`, from a ball `L` of `log n`. -/
def npow (P d k : ℕ) (L : Ball) (s : CBall) : CBall := cexp P d k (cscale P (cneg s) L)

def npowOk (P k : ℕ) (L : Ball) (s : CBall) : Bool := cexpOk P k (cscale P (cneg s) L)

theorem npow_sound {P d k n : ℕ} {L : Ball} {s : CBall} {s₀ : ℂ} (hn : 1 ≤ n)
    (hL : L.Contains P (Real.log n)) (hs : s.Contains P s₀) (hd : 0 < d)
    (hok : npowOk P k L s = true) : (npow P d k L s).Contains P ((n : ℂ) ^ (-s₀)) := by
  have h := cexp_sound (cscale_sound (cneg_sound hs) hL) hd hok
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [Complex.cpow_def_of_ne_zero hn0]
  have e : Complex.log (n : ℂ) = ((Real.log n : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_log (by positivity)]
  rw [e, mul_comm]
  exact h

/-! Polynomials in one complex variable, as coefficient lists, and their ball versions. -/

/-- Horner evaluation of a coefficient list, constant term first. -/
noncomputable def peval : List ℂ → ℂ → ℂ
  | [], _ => 0
  | a :: as, v => a + v * peval as v

noncomputable def padd : List ℂ → List ℂ → List ℂ
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a + b) :: padd p q

theorem peval_padd : ∀ (p q : List ℂ) (v : ℂ), peval (padd p q) v = peval p v + peval q v
  | [], q, v => by simp [padd, peval]
  | a :: p, [], v => by simp [padd, peval]
  | a :: p, b :: q, v => by
    simp only [padd, peval, peval_padd p q v]
    ring

noncomputable def pscale (a : ℂ) (p : List ℂ) : List ℂ := p.map (a * ·)

theorem peval_pscale (a : ℂ) : ∀ (p : List ℂ) (v : ℂ), peval (pscale a p) v = a * peval p v
  | [], v => by simp [pscale, peval]
  | b :: p, v => by
    have := peval_pscale a p v
    simp only [pscale, List.map_cons, peval] at this ⊢
    rw [this]
    ring

noncomputable def pmul : List ℂ → List ℂ → List ℂ
  | [], _ => []
  | a :: p, q => padd (pscale a q) (0 :: pmul p q)

theorem peval_pmul : ∀ (p q : List ℂ) (v : ℂ), peval (pmul p q) v = peval p v * peval q v
  | [], q, v => by simp [pmul, peval]
  | a :: p, q, v => by
    simp only [pmul, peval_padd, peval_pscale, peval, peval_pmul p q v]
    ring

/-- A list of complex balls holds a list of complex numbers, coefficient by coefficient. -/
def LContains (P : ℕ) (A : List CBall) (p : List ℂ) : Prop :=
  List.Forall₂ (fun c z => c.Contains P z) A p

def bpadd : List CBall → List CBall → List CBall
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => cadd a b :: bpadd p q

theorem bpadd_sound {P : ℕ} : ∀ {A B : List CBall} {p q : List ℂ},
    LContains P A p → LContains P B q → LContains P (bpadd A B) (padd p q)
  | [], _, [], _, _, hB => by simpa [bpadd, padd] using hB
  | a :: A, [], z :: p, [], hA, hB => by
    cases hB
    simpa [bpadd, padd] using hA
  | a :: A, b :: B, z :: p, w :: q, hA, hB => by
    cases hA with
    | cons h1 h2 =>
      cases hB with
      | cons k1 k2 =>
        simp only [bpadd, padd]
        exact List.Forall₂.cons (cadd_sound h1 k1) (bpadd_sound h2 k2)
  | [], _, _ :: _, _, hA, _ => by cases hA
  | _ :: _, _, [], _, hA, _ => by cases hA
  | _ :: _, [], _ :: _, _ :: _, _, hB => by cases hB
  | _ :: _, _ :: _, _ :: _, [], _, hB => by cases hB

def bpscale (P : ℕ) (a : CBall) (B : List CBall) : List CBall := B.map (cmul P a)

theorem bpscale_sound {P : ℕ} {a : CBall} {z : ℂ} (ha : a.Contains P z) :
    ∀ {B : List CBall} {q : List ℂ}, LContains P B q → LContains P (bpscale P a B) (pscale z q)
  | [], [], _ => by simp [bpscale, pscale, LContains]
  | b :: B, w :: q, h => by
    cases h with
    | cons h1 h2 =>
      exact List.Forall₂.cons (cmul_sound ha h1) (bpscale_sound ha h2)
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

def bpmul (P : ℕ) : List CBall → List CBall → List CBall
  | [], _ => []
  | a :: A, B => bpadd (bpscale P a B) (zeroCB :: bpmul P A B)

theorem bpmul_sound {P : ℕ} : ∀ {A B : List CBall} {p q : List ℂ},
    LContains P A p → LContains P B q → LContains P (bpmul P A B) (pmul p q)
  | [], _, [], _, _, _ => by simp [bpmul, pmul, LContains]
  | a :: A, B, z :: p, q, hA, hB => by
    cases hA with
    | cons h1 h2 =>
      simp only [bpmul, pmul]
      exact bpadd_sound (bpscale_sound h1 hB)
        (List.Forall₂.cons (zeroCB_sound P) (bpmul_sound h2 hB))
  | [], _, _ :: _, _, hA, _ => by cases hA
  | _ :: _, _, [], _, hA, _ => by cases hA

/-! The approximant of one term `q(s)·b^(-s)` near a centre `c`. -/

/-- `[w^j/j!, …, w^(j+n-1)/(j+n-1)!]`: the coefficients in `v` of a truncated `exp(w v)`. -/
noncomputable def eTerms (w : ℂ) : ℕ → ℕ → List ℂ
  | _, 0 => []
  | j, n + 1 => w ^ j / j.factorial :: eTerms w (j + 1) n

theorem peval_eTerms (w v : ℂ) : ∀ (n j : ℕ),
    peval (eTerms w j n) v = ∑ i ∈ Finset.range n, w ^ (j + i) / (j + i).factorial * v ^ i := by
  intro n
  induction n with
  | zero => intro j; simp [eTerms, peval]
  | succ n ih =>
    intro j
    simp only [eTerms, peval, ih (j + 1), Finset.sum_range_succ' _ n, Finset.mul_sum]
    simp only [add_zero, pow_zero, mul_one]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show j + (i + 1) = j + 1 + i by omega, pow_succ]
    ring

theorem peval_eTerms_zero (w v : ℂ) (n : ℕ) :
    peval (eTerms w 0 n) v = ∑ i ∈ Finset.range n, (w * v) ^ i / i.factorial := by
  rw [peval_eTerms]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [zero_add, mul_pow]
  ring

/-- Ball version of `eTerms`: `t` holds `w^j/j!`. -/
def beTerms (P : ℕ) (W : CBall) : ℕ → ℕ → CBall → List CBall
  | _, 0, _ => []
  | j, n + 1, t => t :: beTerms P W (j + 1) n (cdivNat (cmul P t W) (j + 1))

theorem beTerms_sound {P : ℕ} {W : CBall} {w : ℂ} (hW : W.Contains P w) : ∀ (n j : ℕ) (t : CBall),
    t.Contains P (w ^ j / j.factorial) → LContains P (beTerms P W j n t) (eTerms w j n) := by
  intro n
  induction n with
  | zero => intro j t _; simp [beTerms, eTerms, LContains]
  | succ n ih =>
    intro j t ht
    refine List.Forall₂.cons ht (ih (j + 1) _ ?_)
    have := cdivNat_sound (k := j + 1) (by omega) (cmul_sound ht hW)
    convert this using 1
    rw [Nat.factorial_succ]
    push_cast
    have : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
    field_simp
    ring

/-- `b^(-(c+v)) = b^(-c) · exp(-(log b) v)` for `b > 0`. -/
theorem cpow_shift {b : ℝ} (hb : 0 < b) (c v : ℂ) :
    (b : ℂ) ^ (-(c + v)) = (b : ℂ) ^ (-c) * Complex.exp (-(Real.log b : ℂ) * v) := by
  have hb0 : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  rw [neg_add, Complex.cpow_add _ _ hb0, Complex.cpow_def_of_ne_zero hb0 (-v),
    ← Complex.ofReal_log hb.le]
  ring_nf

/-- **One term.** With `Q` the coefficients of `v ↦ q(c+v)`, the polynomial
`Q · b^(-c) · Σ_{k<K} (-(log b) v)^k/k!` approximates `q(c+v) b^(-(c+v))` within
`‖q(c+v)‖ ‖b^(-c)‖ (‖v‖ log b)^K (K+1)/(K! K)`, as soon as `‖v‖ log b ≤ 1`. -/
theorem term_approx {q : ℂ → ℂ} {Q : List ℂ} {c : ℂ} (hQ : ∀ v, peval Q v = q (c + v))
    {b : ℝ} (hb : 1 ≤ b) {K : ℕ} (hK : 0 < K) {v : ℂ} (hv : ‖v‖ * Real.log b ≤ 1) :
    ‖q (c + v) * (b : ℂ) ^ (-(c + v)) -
        peval (pmul Q (pscale ((b : ℂ) ^ (-c)) (eTerms (-(Real.log b : ℂ)) 0 K))) v‖ ≤
      ‖q (c + v)‖ * ‖(b : ℂ) ^ (-c)‖ *
        ((‖v‖ * Real.log b) ^ K * ((K.succ : ℝ) * ((K.factorial : ℝ) * K)⁻¹)) := by
  have hb0 : 0 < b := by linarith
  have hlog : 0 ≤ Real.log b := Real.log_nonneg hb
  rw [peval_pmul, peval_pscale, peval_eTerms_zero, hQ, cpow_shift hb0]
  set z := (b : ℂ) ^ (-c)
  set w := -(Real.log b : ℂ) * v
  have hw : ‖w‖ = ‖v‖ * Real.log b := by
    simp [w, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog, mul_comm]
  have hbound := Complex.exp_bound (x := w) (by rw [hw]; exact hv) hK
  have e : q (c + v) * (z * Complex.exp w) - q (c + v) * (z * ∑ i ∈ Finset.range K, w ^ i / i.factorial) =
      q (c + v) * z * (Complex.exp w - ∑ i ∈ Finset.range K, w ^ i / i.factorial) := by ring
  rw [e, norm_mul, norm_mul, ← hw]
  gcongr

/-! Upper bounds, as numerators over `2^P`, read from balls. -/

/-- Upper bound of `‖peval p v‖ · 2^P` for `‖v‖ · 2^P ≤ δ`, by Horner on the ball norms. -/
def pabsUB (P δ : ℕ) : List CBall → ℕ
  | [] => 0
  | a :: A => cnormUB a + δ * pabsUB P δ A / 2 ^ P + 1

theorem pabsUB_sound {P δ : ℕ} {v : ℂ} (hv : ‖v‖ * 2 ^ P ≤ δ) :
    ∀ {A : List CBall} {p : List ℂ}, LContains P A p → ‖peval p v‖ * 2 ^ P ≤ pabsUB P δ A
  | [], [], _ => by simp [peval, pabsUB]
  | a :: A, z :: p, h => by
    cases h with
    | cons h1 h2 =>
      have hq : (0 : ℝ) < 2 ^ P := by positivity
      have ih := pabsUB_sound hv h2
      have ha := norm_le_of_contains h1
      obtain ⟨_, hi⟩ := natDiv_real (δ * pabsUB P δ A) (2 ^ P) (by positivity)
      have hv' : ‖v‖ ≤ (δ : ℝ) / 2 ^ P := by rw [le_div_iff₀ hq]; exact hv
      calc ‖peval (z :: p) v‖ * 2 ^ P = ‖z + v * peval p v‖ * 2 ^ P := rfl
        _ ≤ (‖z‖ + ‖v‖ * ‖peval p v‖) * 2 ^ P := by
            gcongr
            exact (norm_add_le _ _).trans (by rw [norm_mul])
        _ = ‖z‖ * 2 ^ P + ‖v‖ * (‖peval p v‖ * 2 ^ P) := by ring
        _ ≤ (cnormUB a : ℝ) + (δ : ℝ) / 2 ^ P * (pabsUB P δ A : ℝ) := by
            gcongr
        _ ≤ _ := by
            rw [show pabsUB P δ (a :: A) = cnormUB a + δ * pabsUB P δ A / 2 ^ P + 1 from rfl]
            push_cast at hi ⊢
            have : (δ : ℝ) / 2 ^ P * (pabsUB P δ A : ℝ) = ((δ : ℝ) * pabsUB P δ A) / 2 ^ P := by ring
            linarith
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

/-- Numerator over `2^P` bounding the error of `term_approx`, from upper bounds `QU` of
`‖q(c+v)‖·2^P`, `ZU` of `‖b^(-c)‖·2^P`, `δ` of `‖v‖·2^P` and `LU` of `log b · 2^P`. -/
def termErr (P K QU ZU δ LU : ℕ) : ℕ :=
  QU * ZU * (δ * LU) ^ K * (K + 1) / (2 ^ (P * (1 + 2 * K)) * (K.factorial * K)) + 1

theorem termErr_sound {P K QU ZU δ LU : ℕ} (hK : 0 < K) {a z x y : ℝ}
    (hz : 0 ≤ z) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hQ : a * 2 ^ P ≤ QU) (hZ : z * 2 ^ P ≤ ZU) (hδ : x * 2 ^ P ≤ δ) (hL : y * 2 ^ P ≤ LU) :
    a * z * ((x * y) ^ K * ((K.succ : ℝ) * ((K.factorial : ℝ) * K)⁻¹)) * 2 ^ P ≤
      termErr P K QU ZU δ LU := by
  have hq : (0 : ℝ) < 2 ^ P := by positivity
  have hfac : (0 : ℝ) < (K.factorial : ℝ) * K := by
    have : (0 : ℝ) < K := by exact_mod_cast hK
    have : (0 : ℝ) < K.factorial := by exact_mod_cast K.factorial_pos
    positivity
  obtain ⟨_, hi⟩ := natDiv_real (QU * ZU * (δ * LU) ^ K * (K + 1))
    (2 ^ (P * (1 + 2 * K)) * (K.factorial * K)) (by positivity)
  have ha' : a ≤ (QU : ℝ) / 2 ^ P := by rw [le_div_iff₀ hq]; exact hQ
  have hz' : z ≤ (ZU : ℝ) / 2 ^ P := by rw [le_div_iff₀ hq]; exact hZ
  have hxy : x * y ≤ ((δ : ℝ) * LU) / (2 ^ P * 2 ^ P) := by
    rw [le_div_iff₀ (by positivity)]
    calc x * y * (2 ^ P * 2 ^ P) = (x * 2 ^ P) * (y * 2 ^ P) := by ring
      _ ≤ (δ : ℝ) * LU := mul_le_mul hδ hL (by positivity) (by positivity)
  have hpow := pow_le_pow_left₀ (by positivity) hxy K
  have hc : (0 : ℝ) ≤ (K.succ : ℝ) * ((K.factorial : ℝ) * K)⁻¹ := by positivity
  calc a * z * ((x * y) ^ K * ((K.succ : ℝ) * ((K.factorial : ℝ) * K)⁻¹)) * 2 ^ P
      ≤ (QU : ℝ) / 2 ^ P * ((ZU : ℝ) / 2 ^ P) *
          ((((δ : ℝ) * LU) / (2 ^ P * 2 ^ P)) ^ K * ((K.succ : ℝ) * ((K.factorial : ℝ) * K)⁻¹)) * 2 ^ P := by
        gcongr
    _ = ((QU * ZU * (δ * LU) ^ K * (K + 1) : ℕ) : ℝ) /
          ((2 ^ (P * (1 + 2 * K)) * (K.factorial * K) : ℕ) : ℝ) := by
        push_cast
        rw [div_pow, show P * (1 + 2 * K) = P + P * K + P * K by ring, pow_add, pow_add, pow_mul]
        field_simp
        ring
    _ ≤ _ := by unfold termErr; push_cast at hi ⊢; linarith

/-! Shifting a polynomial to a centre, and differentiating it. -/

/-- Coefficients of `v ↦ peval a (c + v)`. -/
noncomputable def pshift (c : ℂ) : List ℂ → List ℂ
  | [] => []
  | a :: as => padd [a] (pmul [c, 1] (pshift c as))

def bpshift (P : ℕ) (C : CBall) : List CBall → List CBall
  | [] => []
  | a :: as => bpadd [a] (bpmul P [C, oneC P] (bpshift P C as))

theorem bpshift_sound {P : ℕ} {C : CBall} {c : ℂ} (hC : C.Contains P c) :
    ∀ {A : List CBall} {a : List ℂ}, LContains P A a → LContains P (bpshift P C A) (pshift c a)
  | [], [], _ => by simp [bpshift, pshift, LContains]
  | x :: A, z :: a, h => by
    cases h with
    | cons h1 h2 =>
      simp only [bpshift, pshift]
      exact bpadd_sound (List.Forall₂.cons h1 List.Forall₂.nil)
        (bpmul_sound (List.Forall₂.cons hC (List.Forall₂.cons (oneC_sound P) List.Forall₂.nil))
          (bpshift_sound hC h2))
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

/-- Coefficients of the derivative. -/
noncomputable def pderiv : List ℂ → List ℂ
  | [] => []
  | _ :: as => padd as (0 :: pderiv as)

theorem peval_hasDerivAt : ∀ (a : List ℂ) (s : ℂ),
    HasDerivAt (fun x => peval a x) (peval (pderiv a) s) s
  | [], s => by simpa [peval, pderiv] using hasDerivAt_const s (0 : ℂ)
  | a :: as, s => by
    have ih := peval_hasDerivAt as s
    have h := (hasDerivAt_id s).mul ih
    have h2 := h.const_add a
    convert h2 using 1
    simp [pderiv, peval_padd, peval]

def bpderiv : List CBall → List CBall
  | [] => []
  | _ :: as => bpadd as (zeroCB :: bpderiv as)

theorem bpderiv_sound {P : ℕ} : ∀ {A : List CBall} {a : List ℂ},
    LContains P A a → LContains P (bpderiv A) (pderiv a)
  | [], [], _ => by simp [bpderiv, pderiv, LContains]
  | _ :: A, _ :: a, h => by
    cases h with
    | cons _ h2 =>
      simp only [bpderiv, pderiv]
      exact bpadd_sound h2 (List.Forall₂.cons (zeroCB_sound P) (bpderiv_sound h2))
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

end Topimatic.BoxCheck
