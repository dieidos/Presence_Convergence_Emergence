/- Second Hand (cycle C, reception) and the return; edge served: A10 (soundness of a checked reading); part of the convergence of the boxes for the public prover.
Principal attachment: A10; location: Proof.
Used by the 33 anchors: none. -/
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_28_BoxBallSound

/-! # The rounding vanishes

A ball of `A10_28_BoxBallSound` holds a real at precision `P` with a radius counted in units of
`2^-P`. The rounding of the evaluator vanishes as soon as this radius, in units, stays bounded
independently of `P`: the real radius is then at most `R · 2^-P`. A family of balls indexed by
the precision with this property is *tight* (`Tight`). This file proves:

* the radius of each primitive operation, without `P` in the bound (`badd_rad`, `bneg_rad`,
  `bmul_rad_le`, `bdivNat_rad_le`);
* tightness is kept by these operations, real and complex (`Tight.add`, `Tight.neg`,
  `Tight.mul`, `Tight.divNat`, `CTight.add`, `CTight.mul`, `CTight.scale`);
* a tight family has a real radius below any `η > 0` from some precision on
  (`Tight.small`).

The bound is coarse on purpose: the measured rounding is far below the other errors. No
`sorry`, no `axiom`. -/

namespace Topimatic.PublicProver
open BoxCheck

/-! ## Primitive operations -/

theorem mag_le_of_contains {P : ℕ} {a : Ball} {x : ℝ} (h : a.Contains P x) :
    (a.mag : ℝ) ≤ |x| * 2 ^ P + a.rad := by
  unfold Ball.Contains at h
  have hm := abs_mid a
  have h1 : |(a.mid : ℝ)| ≤ |x * 2 ^ P| + a.rad := by
    have := abs_sub_abs_le_abs_sub (a.mid : ℝ) (x * 2 ^ P)
    rw [abs_sub_comm] at this
    linarith [abs_sub_comm (x * 2 ^ P) (a.mid : ℝ)]
  rw [hm, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 ^ P)] at h1
  exact h1

theorem bneg_rad (a : Ball) : (bneg a).rad = a.rad := rfl

theorem badd_rad (a b : Ball) : (badd a b).rad = a.rad + b.rad := by
  unfold badd
  cases a.neg <;> cases b.neg <;> simp <;> split <;> rfl

theorem bmul_rad_le {P : ℕ} {a b : Ball} {x y : ℝ} (ha : a.Contains P x) (hb : b.Contains P y) :
    ((bmul P a b).rad : ℝ) ≤ |x| * b.rad + |y| * a.rad + 3 * a.rad * b.rad + 2 := by
  have pP : (0:ℝ) < 2 ^ P := by positivity
  have oneP : (1:ℝ) ≤ 2 ^ P := one_le_pow₀ (by norm_num)
  have ma := mag_le_of_contains ha
  have mb := mag_le_of_contains hb
  set n := a.mag * b.rad + b.mag * a.rad + a.rad * b.rad
  have hr : (bmul P a b).rad = n / 2 ^ P + 2 := by
    simp [bmul, n, Nat.shiftRight_eq_div_pow]
  have hdiv : ((n / 2 ^ P : ℕ) : ℝ) ≤ (n : ℝ) / 2 ^ P := by
    have := Nat.cast_div_le (α := ℝ) (m := n) (n := 2 ^ P)
    simpa using this
  have ra : (0:ℝ) ≤ a.rad := Nat.cast_nonneg _
  have rb : (0:ℝ) ≤ b.rad := Nat.cast_nonneg _
  have hn : (n : ℝ) ≤ (|x| * 2 ^ P + a.rad) * b.rad + (|y| * 2 ^ P + b.rad) * a.rad +
      a.rad * b.rad := by
    simp only [n]; push_cast
    have := mul_le_mul_of_nonneg_right ma rb
    have := mul_le_mul_of_nonneg_right mb ra
    linarith
  have e : ((|x| * 2 ^ P + a.rad) * b.rad + (|y| * 2 ^ P + b.rad) * a.rad + a.rad * b.rad) /
      2 ^ P = |x| * b.rad + |y| * a.rad + 3 * a.rad * b.rad / 2 ^ P := by
    field_simp; ring
  have t : 3 * (a.rad : ℝ) * b.rad / 2 ^ P ≤ 3 * a.rad * b.rad :=
    div_le_self (by positivity) oneP
  rw [hr]; push_cast
  have := div_le_div_of_nonneg_right hn pP.le
  rw [e] at this
  linarith

theorem bdivNat_rad_le (a : Ball) (k : ℕ) : ((bdivNat a k).rad : ℝ) ≤ a.rad + 2 := by
  simp only [bdivNat]; push_cast
  have : ((a.rad / k : ℕ) : ℝ) ≤ a.rad := by exact_mod_cast Nat.div_le_self _ _
  linarith

/-! ## Tight families -/

/-- A family of balls indexed by the precision holds `x`, with a radius, in units of `2^-P`,
bounded by `R` independently of `P`. -/
def Tight (f : ℕ → Ball) (x R : ℝ) : Prop := ∀ P, (f P).Contains P x ∧ ((f P).rad : ℝ) ≤ R

theorem Tight.neg {f : ℕ → Ball} {x R : ℝ} (h : Tight f x R) :
    Tight (fun P => bneg (f P)) (-x) R := fun P =>
  ⟨bneg_sound (h P).1, by rw [bneg_rad]; exact (h P).2⟩

theorem Tight.add {f g : ℕ → Ball} {x y R S : ℝ} (hf : Tight f x R) (hg : Tight g y S) :
    Tight (fun P => badd (f P) (g P)) (x + y) (R + S) := fun P =>
  ⟨badd_sound (hf P).1 (hg P).1, by rw [badd_rad]; push_cast; linarith [(hf P).2, (hg P).2]⟩

theorem Tight.mul {f g : ℕ → Ball} {x y R S : ℝ} (hf : Tight f x R) (hg : Tight g y S) :
    Tight (fun P => bmul P (f P) (g P)) (x * y) (|x| * S + |y| * R + 3 * R * S + 2) := by
  intro P
  obtain ⟨cf, rf⟩ := hf P
  obtain ⟨cg, rg⟩ := hg P
  refine ⟨bmul_sound cf cg, (bmul_rad_le cf cg).trans ?_⟩
  have r0 : (0:ℝ) ≤ (f P).rad := Nat.cast_nonneg _
  have s0 : (0:ℝ) ≤ (g P).rad := Nat.cast_nonneg _
  have := mul_le_mul_of_nonneg_left rg (abs_nonneg x)
  have := mul_le_mul_of_nonneg_left rf (abs_nonneg y)
  have := mul_le_mul rf rg s0 (r0.trans rf)
  nlinarith

theorem Tight.divNat {f : ℕ → Ball} {x R : ℝ} (h : Tight f x R) {k : ℕ} (hk : 0 < k) :
    Tight (fun P => bdivNat (f P) k) (x / k) (R + 2) := fun P =>
  ⟨bdivNat_sound hk (h P).1, by linarith [bdivNat_rad_le (f P) k, (h P).2]⟩

/-- **The rounding vanishes.** A tight family has, from some precision on, a real radius
`rad / 2^P` below any `η > 0`. -/
theorem Tight.small {f : ℕ → Ball} {x R : ℝ} (h : Tight f x R) {η : ℝ} (hη : 0 < η) :
    ∃ P₀, ∀ P ≥ P₀, ((f P).rad : ℝ) / 2 ^ P ≤ η := by
  obtain ⟨P₀, hP₀⟩ := pow_unbounded_of_one_lt (max R 0 / η) (by norm_num : (1:ℝ) < 2)
  refine ⟨P₀, fun P hP => ?_⟩
  have pP : (0:ℝ) < 2 ^ P := by positivity
  have mono : (2:ℝ) ^ P₀ ≤ 2 ^ P := pow_le_pow_right₀ (by norm_num) hP
  rw [div_le_iff₀ pP]
  have : max R 0 < η * 2 ^ P := by
    have := (div_lt_iff₀ hη).mp (hP₀.trans_le mono)
    linarith
  linarith [(h P).2, le_max_left R 0]

/-- The complex version: both coordinates tight. -/
def CTight (f : ℕ → CBall) (z : ℂ) (R : ℝ) : Prop :=
  Tight (fun P => (f P).re) z.re R ∧ Tight (fun P => (f P).im) z.im R

theorem CTight.add {f g : ℕ → CBall} {z w : ℂ} {R S : ℝ} (hf : CTight f z R) (hg : CTight g w S) :
    CTight (fun P => cadd (f P) (g P)) (z + w) (R + S) :=
  ⟨by simpa [cadd] using hf.1.add hg.1, by simpa [cadd] using hf.2.add hg.2⟩

theorem CTight.scale {f : ℕ → CBall} {g : ℕ → Ball} {z : ℂ} {y R S : ℝ} (hf : CTight f z R)
    (hg : Tight g y S) :
    CTight (fun P => cscale P (f P) (g P)) (z * y) (‖z‖ * S + |y| * R + 3 * R * S + 2) := by
  have hR : 0 ≤ R := le_trans (Nat.cast_nonneg _) (hf.1 0).2
  have hS : 0 ≤ S := le_trans (Nat.cast_nonneg _) (hg 0).2
  refine ⟨fun P => ?_, fun P => ?_⟩
  · obtain ⟨c, r⟩ := (hf.1.mul hg) P
    refine ⟨by simpa [cscale] using c, (by simpa [cscale] using r : _ ≤ _).trans ?_⟩
    have := mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm z) hS
    linarith
  · obtain ⟨c, r⟩ := (hf.2.mul hg) P
    refine ⟨by simpa [cscale] using c, (by simpa [cscale] using r : _ ≤ _).trans ?_⟩
    have := mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm z) hS
    linarith

theorem CTight.mul {f g : ℕ → CBall} {z w : ℂ} {R S : ℝ} (hf : CTight f z R) (hg : CTight g w S) :
    CTight (fun P => cmul P (f P) (g P)) (z * w)
      (2 * (‖z‖ * S + ‖w‖ * R + 3 * R * S + 2)) := by
  have hR : 0 ≤ R := le_trans (Nat.cast_nonneg _) (hf.1 0).2
  have hS : 0 ≤ S := le_trans (Nat.cast_nonneg _) (hg.1 0).2
  have bound : ∀ {u v : ℝ}, |u| ≤ ‖z‖ → |v| ≤ ‖w‖ →
      |u| * S + |v| * R + 3 * R * S + 2 ≤ ‖z‖ * S + ‖w‖ * R + 3 * R * S + 2 := by
    intro u v hu hv
    have := mul_le_mul_of_nonneg_right hu hS
    have := mul_le_mul_of_nonneg_right hv hR
    linarith
  refine ⟨fun P => ?_, fun P => ?_⟩
  · obtain ⟨c1, r1⟩ := (hf.1.mul hg.1) P
    obtain ⟨c2, r2⟩ := (hf.2.mul hg.2) P
    refine ⟨?_, ?_⟩
    · have := badd_sound c1 (bneg_sound c2)
      simpa [cmul, Complex.mul_re, sub_eq_add_neg] using this
    · simp only [cmul, badd_rad, bneg_rad]; push_cast
      have b1 := bound (Complex.abs_re_le_norm z) (Complex.abs_re_le_norm w)
      have b2 := bound (Complex.abs_im_le_norm z) (Complex.abs_im_le_norm w)
      linarith
  · obtain ⟨c1, r1⟩ := (hf.1.mul hg.2) P
    obtain ⟨c2, r2⟩ := (hf.2.mul hg.1) P
    refine ⟨?_, ?_⟩
    · have := badd_sound c1 c2
      simpa [cmul, Complex.mul_im] using this
    · simp only [cmul, badd_rad]; push_cast
      have b1 := bound (Complex.abs_re_le_norm z) (Complex.abs_im_le_norm w)
      have b2 := bound (Complex.abs_im_le_norm z) (Complex.abs_re_le_norm w)
      linarith

/-! ## Radii that vanish along a filter

The loops of the evaluator have counts (`d` terms of the exponential, `n` terms of the
logarithm) whose truncation does not vanish with the precision, but with the count. The
families are therefore indexed by any type `ι`, with a filter `l` and a precision
`prec : ι → ℕ` that tends to infinity along `l`; the counts enter through `Filter.curry`
(`∀ᶠ d, ∀ᶠ n, ∀ᶠ P`). Only magnitudes and radii are followed here: the containment is already
proved, for every precision, by the soundness theorems of the evaluator. -/

section Vanishing
open Filter

variable {ι : Type*} {l : Filter ι} {prec : ι → ℕ}

/-- A numerator that is negligible in front of `2^prec` along `l`. -/
def Small (l : Filter ι) (prec : ι → ℕ) (u : ι → ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ i in l, u i ≤ η * 2 ^ prec i

/-- A numerator that is at most a constant times `2^prec` along `l`. -/
def Bdd (l : Filter ι) (prec : ι → ℕ) (u : ι → ℝ) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ i in l, u i ≤ M * 2 ^ prec i

theorem Small.mono {u v : ι → ℝ} (h : Small l prec u) (hv : ∀ᶠ i in l, v i ≤ u i) :
    Small l prec v :=
  fun η hη => ((h η hη).and hv).mono fun _ ⟨a, b⟩ => b.trans a

theorem Small.add {u v : ι → ℝ} (hu : Small l prec u) (hv : Small l prec v) :
    Small l prec (fun i => u i + v i) := by
  intro η hη
  filter_upwards [hu (η / 2) (half_pos hη), hv (η / 2) (half_pos hη)] with i a b
  linarith

theorem small_const (hp : Tendsto prec l atTop) (c : ℝ) : Small l prec (fun _ => c) := by
  intro η hη
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (c / η) (by norm_num : (1:ℝ) < 2)
  filter_upwards [hp.eventually (eventually_ge_atTop n)] with i hi
  have mono : (2:ℝ) ^ n ≤ 2 ^ prec i := pow_le_pow_right₀ (by norm_num) hi
  have := (div_lt_iff₀ hη).mp (hn.trans_le mono)
  linarith

theorem Small.bdd {u : ι → ℝ} (h : Small l prec u) : Bdd l prec u :=
  ⟨1, zero_le_one, h 1 one_pos⟩

theorem Bdd.mono {u v : ι → ℝ} (h : Bdd l prec u) (hv : ∀ᶠ i in l, v i ≤ u i) :
    Bdd l prec v := by
  obtain ⟨M, M0, hM⟩ := h
  exact ⟨M, M0, (hM.and hv).mono fun _ ⟨a, b⟩ => b.trans a⟩

theorem Bdd.add {u v : ι → ℝ} (hu : Bdd l prec u) (hv : Bdd l prec v) :
    Bdd l prec (fun i => u i + v i) := by
  obtain ⟨M, M0, hM⟩ := hu
  obtain ⟨N, N0, hN⟩ := hv
  refine ⟨M + N, add_nonneg M0 N0, ?_⟩
  filter_upwards [hM, hN] with i a b
  linarith

theorem Bdd.mul_div {a b : ι → ℝ} (ha : Bdd l prec a) (hb : Bdd l prec b)
    (hb0 : ∀ i, 0 ≤ b i) : Bdd l prec (fun i => a i * b i / 2 ^ prec i) := by
  obtain ⟨M, M0, hM⟩ := ha
  obtain ⟨N, N0, hN⟩ := hb
  refine ⟨M * N, mul_nonneg M0 N0, ?_⟩
  filter_upwards [hM, hN] with i x y
  have q : (0:ℝ) < 2 ^ prec i := by positivity
  rw [div_le_iff₀ q]
  have h1 : a i * b i ≤ (M * 2 ^ prec i) * (N * 2 ^ prec i) :=
    mul_le_mul x y (hb0 i) (mul_nonneg M0 q.le)
  linarith

theorem Bdd.mul_div_small {a b : ι → ℝ} (ha : Bdd l prec a) (hb : Small l prec b)
    (hb0 : ∀ i, 0 ≤ b i) : Small l prec (fun i => a i * b i / 2 ^ prec i) := by
  obtain ⟨M, M0, hM⟩ := ha
  intro η hη
  have hM1 : (0:ℝ) < M + 1 := by linarith
  have h2 : M * (η / (M + 1)) ≤ η := by
    rw [← mul_div_assoc, div_le_iff₀ hM1]
    nlinarith
  filter_upwards [hM, hb _ (div_pos hη hM1)] with i x y
  have q : (0:ℝ) < 2 ^ prec i := by positivity
  rw [div_le_iff₀ q]
  have h1 : a i * b i ≤ (M * 2 ^ prec i) * (η / (M + 1) * 2 ^ prec i) :=
    mul_le_mul x y (hb0 i) (mul_nonneg M0 q.le)
  have h3 := mul_le_mul_of_nonneg_right h2 (mul_pos q q).le
  linarith

theorem Small.curry {α β : Type*} {l : Filter α} {m : Filter β} {prec : β → ℕ} {u : β → ℝ}
    (h : Small m prec u) : Small (l.curry m) (fun p => prec p.2) (fun p => u p.2) :=
  fun η hη => eventually_curry_iff.mpr (.of_forall fun _ => h η hη)

theorem Bdd.curry {α β : Type*} {l : Filter α} {m : Filter β} {prec : β → ℕ} {u : β → ℝ}
    (h : Bdd m prec u) : Bdd (l.curry m) (fun p => prec p.2) (fun p => u p.2) := by
  obtain ⟨M, M0, hM⟩ := h
  exact ⟨M, M0, eventually_curry_iff.mpr (.of_forall fun _ => hM)⟩

theorem tendsto_prec_curry {α β : Type*} {l : Filter α} {m : Filter β} {prec : β → ℕ}
    (hp : Tendsto prec m atTop) : Tendsto (fun p : α × β => prec p.2) (l.curry m) atTop :=
  tendsto_atTop.mpr fun b => eventually_curry_iff.mpr (.of_forall fun _ => tendsto_atTop.mp hp b)

/-! ### Tame families of balls -/

/-- A family of balls is tame: its magnitude stays bounded and its radius vanishes, both read
over `2^prec`. -/
structure Tame (l : Filter ι) (prec : ι → ℕ) (f : ι → Ball) : Prop where
  mag : Bdd l prec fun i => ((f i).mag : ℝ)
  rad : Small l prec fun i => ((f i).rad : ℝ)

theorem badd_mag_le (a b : Ball) : (badd a b).mag ≤ a.mag + b.mag := by
  rcases a with ⟨_ | _, m, r⟩ <;> rcases b with ⟨_ | _, n, s⟩ <;> simp only [badd] <;>
    first
    | exact Nat.le_refl _
    | (cases Nat.ble n m <;>
        first
        | exact (Nat.sub_le m n).trans (Nat.le_add_right m n)
        | exact (Nat.sub_le n m).trans (Nat.le_add_left n m))

theorem bmul_mag (P : ℕ) (a b : Ball) : (bmul P a b).mag = a.mag * b.mag / 2 ^ P := by
  simp [bmul, Nat.shiftRight_eq_div_pow]

theorem bmul_rad (P : ℕ) (a b : Ball) :
    (bmul P a b).rad = (a.mag * b.rad + b.mag * a.rad + a.rad * b.rad) / 2 ^ P + 2 := by
  simp [bmul, Nat.shiftRight_eq_div_pow]

/-- A family that holds a fixed real, with a vanishing radius, is tame. -/
theorem Tame.of_contains {f : ι → Ball} {x : ℝ} (hc : ∀ᶠ i in l, (f i).Contains (prec i) x)
    (hr : Small l prec fun i => ((f i).rad : ℝ)) : Tame l prec f where
  mag := by
    refine ⟨|x| + 1, by positivity, ?_⟩
    filter_upwards [hc, hr 1 one_pos] with i c r
    have := mag_le_of_contains c
    linarith
  rad := hr

/-- A family with an explicit bound on the magnitude and a bounded radius is tame. -/
theorem Tame.of_le (hp : Tendsto prec l atTop) {f : ι → Ball} {M R : ℝ} (M0 : 0 ≤ M)
    (hm : ∀ i, ((f i).mag : ℝ) ≤ M * 2 ^ prec i) (hr : ∀ i, ((f i).rad : ℝ) ≤ R) :
    Tame l prec f :=
  ⟨⟨M, M0, .of_forall hm⟩, (small_const hp R).mono (.of_forall hr)⟩

theorem Tame.neg {f : ι → Ball} (h : Tame l prec f) : Tame l prec (fun i => bneg (f i)) :=
  ⟨h.mag, h.rad⟩

theorem Tame.add {f g : ι → Ball} (hf : Tame l prec f) (hg : Tame l prec g) :
    Tame l prec (fun i => badd (f i) (g i)) where
  mag := (hf.mag.add hg.mag).mono (.of_forall fun i => by
    have := badd_mag_le (f i) (g i)
    exact_mod_cast this)
  rad := (hf.rad.add hg.rad).mono (.of_forall fun i => by
    have := badd_rad (f i) (g i)
    exact_mod_cast this.le)

theorem Tame.mul (hp : Tendsto prec l atTop) {f g : ι → Ball} (hf : Tame l prec f)
    (hg : Tame l prec g) : Tame l prec (fun i => bmul (prec i) (f i) (g i)) where
  mag := (hf.mag.mul_div hg.mag fun _ => Nat.cast_nonneg _).mono (.of_forall fun i => by
    have := Nat.cast_div_le (α := ℝ) (m := (f i).mag * (g i).mag) (n := 2 ^ prec i)
    rw [bmul_mag]
    push_cast at this ⊢
    exact this)
  rad := by
    have s1 := hf.mag.mul_div_small hg.rad fun _ => Nat.cast_nonneg _
    have s2 := hg.mag.mul_div_small hf.rad fun _ => Nat.cast_nonneg _
    have s3 := hf.rad.bdd.mul_div_small hg.rad fun _ => Nat.cast_nonneg _
    refine (((s1.add s2).add s3).add (small_const hp 2)).mono (.of_forall fun i => ?_)
    have := Nat.cast_div_le (α := ℝ)
      (m := (f i).mag * (g i).rad + (g i).mag * (f i).rad + (f i).rad * (g i).rad)
      (n := 2 ^ prec i)
    rw [bmul_rad]
    push_cast at this ⊢
    rw [add_div, add_div] at this
    linarith

theorem Tame.divNat (hp : Tendsto prec l atTop) {f : ι → Ball} (h : Tame l prec f) (k : ℕ) :
    Tame l prec (fun i => bdivNat (f i) k) where
  mag := h.mag.mono (.of_forall fun i => by
    have := Nat.div_le_self (f i).mag k
    exact_mod_cast this)
  rad := (h.rad.add (small_const hp 2)).mono (.of_forall fun i => by
    have := Nat.div_le_self (f i).rad k
    have : (((f i).rad / k : ℕ) : ℝ) ≤ (f i).rad := by exact_mod_cast this
    simp only [bdivNat]
    push_cast
    linarith)

theorem Tame.curry {α β : Type*} {l : Filter α} {m : Filter β} {prec : β → ℕ} {f : β → Ball}
    (h : Tame m prec f) : Tame (l.curry m) (fun p => prec p.2) (fun p => f p.2) :=
  ⟨h.mag.curry, h.rad.curry⟩

/-- The complex version: both coordinates tame. -/
def CTame (l : Filter ι) (prec : ι → ℕ) (f : ι → CBall) : Prop :=
  Tame l prec (fun i => (f i).re) ∧ Tame l prec (fun i => (f i).im)

theorem CTame.of_contains {f : ι → CBall} {z : ℂ}
    (hc : ∀ᶠ i in l, (f i).Contains (prec i) z)
    (hre : Small l prec fun i => ((f i).re.rad : ℝ))
    (him : Small l prec fun i => ((f i).im.rad : ℝ)) : CTame l prec f :=
  ⟨.of_contains (hc.mono fun _ c => c.1) hre, .of_contains (hc.mono fun _ c => c.2) him⟩

theorem CTame.add {f g : ι → CBall} (hf : CTame l prec f) (hg : CTame l prec g) :
    CTame l prec (fun i => cadd (f i) (g i)) :=
  ⟨hf.1.add hg.1, hf.2.add hg.2⟩

theorem CTame.neg {f : ι → CBall} (hf : CTame l prec f) : CTame l prec (fun i => cneg (f i)) :=
  ⟨hf.1.neg, hf.2.neg⟩

theorem CTame.mul (hp : Tendsto prec l atTop) {f g : ι → CBall} (hf : CTame l prec f)
    (hg : CTame l prec g) : CTame l prec (fun i => cmul (prec i) (f i) (g i)) :=
  ⟨(hf.1.mul hp hg.1).add (hf.2.mul hp hg.2).neg, (hf.1.mul hp hg.2).add (hf.2.mul hp hg.1)⟩

theorem CTame.scale (hp : Tendsto prec l atTop) {f : ι → CBall} {g : ι → Ball}
    (hf : CTame l prec f) (hg : Tame l prec g) :
    CTame l prec (fun i => cscale (prec i) (f i) (g i)) :=
  ⟨hf.1.mul hp hg, hf.2.mul hp hg⟩

theorem CTame.divNat (hp : Tendsto prec l atTop) {f : ι → CBall} (hf : CTame l prec f) (k : ℕ) :
    CTame l prec (fun i => cdivNat (f i) k) :=
  ⟨hf.1.divNat hp k, hf.2.divNat hp k⟩

theorem tame_zeroB (hp : Tendsto prec l atTop) : Tame l prec (fun _ => zeroB) :=
  .of_le hp (M := 0) (R := 0) le_rfl (fun _ => by simp [zeroB]) (fun _ => by simp [zeroB])

theorem CTame.ofReal (hp : Tendsto prec l atTop) {f : ι → Ball} (hf : Tame l prec f) :
    CTame l prec (fun i => (⟨f i, zeroB⟩ : CBall)) :=
  ⟨hf, tame_zeroB hp⟩

theorem CTame.curry {α β : Type*} {l : Filter α} {m : Filter β} {prec : β → ℕ} {f : β → CBall}
    (h : CTame m prec f) : CTame (l.curry m) (fun p => prec p.2) (fun p => f p.2) :=
  ⟨h.1.curry, h.2.curry⟩

theorem ctame_one (hp : Tendsto prec l atTop) : CTame l prec (fun i => oneC (prec i)) :=
  ⟨.of_le hp (M := 1) (R := 0) zero_le_one (fun _ => by simp [oneC]) (fun _ => by simp [oneC]),
    .of_le hp (M := 0) (R := 0) le_rfl (fun _ => by simp [oneC]) (fun _ => by simp [oneC])⟩

theorem ctame_zero (hp : Tendsto prec l atTop) : CTame l prec (fun _ => zeroCB) :=
  ⟨.of_le hp (M := 0) (R := 0) le_rfl (fun _ => by simp [zeroCB]) (fun _ => by simp [zeroCB]),
    .of_le hp (M := 0) (R := 0) le_rfl (fun _ => by simp [zeroCB]) (fun _ => by simp [zeroCB])⟩

/-- An exact natural number `n`, as the ball `n · 2^P` of radius zero, is tame. -/
theorem tame_natCast (hp : Tendsto prec l atTop) (n : ℕ) :
    Tame l prec (fun i => (⟨false, n * 2 ^ prec i, 0⟩ : Ball)) :=
  .of_le hp (M := n) (R := 0) (Nat.cast_nonneg n) (fun _ => by simp) (fun _ => by simp)

/-- The exact rational `(a - b)/a`, as `ratBall`, is tame. -/
theorem tame_ratBall (hp : Tendsto prec l atTop) (a b : ℕ) :
    Tame l prec (fun i => ratBall (prec i) a b) :=
  .of_le hp (M := 1) (R := 1) zero_le_one (fun i => by
    have h : (a - b) * 2 ^ prec i / a ≤ 2 ^ prec i := by
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · simp
      · exact Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ (Nat.sub_le a b))
    simp only [ratBall, one_mul]
    exact_mod_cast h) (fun _ => by simp [ratBall])

/-- The test of the reduced argument passes from some index on, as soon as the argument is
held with a vanishing radius and has `|re| + |im| < 1`. -/
theorem cnormUB_eventually_le {f : ι → CBall} {z : ℂ} (hf : CTame l prec f)
    (hc : ∀ᶠ i in l, (f i).Contains (prec i) z) (hz : |z.re| + |z.im| < 1) :
    ∀ᶠ i in l, cnormUB (f i) ≤ 2 ^ prec i := by
  have hε : 0 < (1 - (|z.re| + |z.im|)) / 4 := by linarith
  filter_upwards [hc, hf.1.rad _ hε, hf.2.rad _ hε] with i c a b
  have m1 := mag_le_of_contains c.1
  have m2 := mag_le_of_contains c.2
  have : ((cnormUB (f i) : ℕ) : ℝ) ≤ ((2 ^ prec i : ℕ) : ℝ) := by
    unfold cnormUB
    push_cast
    linarith
  exact_mod_cast this

/-- The test of `logSmall` passes from some index on, as soon as the argument is held with a
vanishing radius and is smaller than `1/2` in absolute value. -/
theorem logSmallOk_eventually {x : ι → Ball} {x₀ : ℝ} (hx : Tame l prec x)
    (hc : ∀ᶠ i in l, (x i).Contains (prec i) x₀) (h : |x₀| < 1 / 2) :
    ∀ᶠ i in l, logSmallOk (prec i) (x i) = true := by
  have hε : 0 < (1 / 2 - |x₀|) / 2 := by linarith
  filter_upwards [hc, hx.rad _ hε] with i c a
  have m1 := mag_le_of_contains c
  have : ((2 * ((x i).mag + (x i).rad) : ℕ) : ℝ) ≤ ((2 ^ prec i : ℕ) : ℝ) := by
    push_cast
    linarith
  exact Nat.ble_eq.mpr (by exact_mod_cast this)

/-! ### The loops, by induction on their number of turns -/

theorem csqLoop_tame (hp : Tendsto prec l atTop) : ∀ (k : ℕ) {f : ι → CBall}, CTame l prec f →
    CTame l prec (fun i => csqLoop (prec i) k (f i))
  | 0, _, h => by simpa only [csqLoop] using h
  | k + 1, _, h => by simpa only [csqLoop] using csqLoop_tame hp k (h.mul hp h)

theorem expLoop_tame (hp : Tendsto prec l atTop) {v : ι → CBall} (hv : CTame l prec v) :
    ∀ (n j : ℕ) {t acc : ι → CBall}, CTame l prec t → CTame l prec acc →
      CTame l prec (fun i => expLoop (prec i) (v i) n j (t i) (acc i))
  | 0, _, _, _, _, hacc => by simpa only [expLoop] using hacc
  | n + 1, j, _, _, ht, hacc => by
    simpa only [expLoop] using
      expLoop_tame hp hv n (j + 1) ((ht.mul hp hv).divNat hp (j + 1)) (hacc.add ht)

theorem logLoop_tame (hp : Tendsto prec l atTop) {x : ι → Ball} (hx : Tame l prec x) :
    ∀ (n j : ℕ) {p acc : ι → Ball}, Tame l prec p → Tame l prec acc →
      Tame l prec (fun i => logLoop (prec i) (x i) n j (p i) (acc i))
  | 0, _, _, _, _, hacc => by simpa only [logLoop] using hacc
  | n + 1, j, _, _, hpw, hacc => by
    simpa only [logLoop] using
      logLoop_tame hp hx n (j + 1) (hpw.mul hp hx) (hacc.add (hpw.divNat hp (j + 1)))

/-! ### The truncated series: the remainder vanishes with the number of terms -/

/-- The remainder of the exponential, read over `2^P`, under the test of `cexpSmall`. -/
theorem remBound_le {P d ρ : ℕ} (hd : 0 < d) (hρ : ρ ≤ 2 ^ P) :
    (remBound P d ρ : ℝ) ≤ ((d : ℝ) + 1) / (d.factorial * d) * 2 ^ P + 1 := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hfR : (0 : ℝ) < d.factorial := by exact_mod_cast d.factorial_pos
  have hF : (0 : ℝ) < (d.factorial : ℝ) * d := mul_pos hfR hdR
  have hρ' : (ρ : ℝ) ≤ 2 ^ P := by exact_mod_cast hρ
  have h2 : (ρ : ℝ) ^ d ≤ (2 ^ P) ^ d := pow_le_pow_left₀ (Nat.cast_nonneg _) hρ' _
  have hpow : (2 : ℝ) ^ P * 2 ^ (P * (d - 1)) = (2 ^ P) ^ d := by
    obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ, pow_mul]
    ring
  have h1 := Nat.cast_div_le (α := ℝ) (m := ρ ^ d * (d + 1))
    (n := 2 ^ (P * (d - 1)) * (d.factorial * d))
  have h3 : ((ρ ^ d * (d + 1) : ℕ) : ℝ) / ((2 ^ (P * (d - 1)) * (d.factorial * d) : ℕ) : ℝ) ≤
      ((d : ℝ) + 1) / (d.factorial * d) * 2 ^ P := by
    push_cast
    rw [div_le_iff₀ (mul_pos (by positivity) hF)]
    have e1 : ((d : ℝ) + 1) / (d.factorial * d) * 2 ^ P * (2 ^ (P * (d - 1)) * (d.factorial * d)) =
        (2 ^ P) ^ d * ((d : ℝ) + 1) := by
      rw [← hpow, div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_iff hF.ne']
      ring
    rw [e1]
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  have h4 := h1.trans h3
  unfold remBound
  rw [Nat.cast_add, Nat.cast_one]
  linarith

theorem eventually_expTail_le {η : ℝ} (hη : 0 < η) :
    ∀ᶠ d : ℕ in atTop, 0 < d ∧ ((d : ℝ) + 1) / (d.factorial * d) ≤ η := by
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / η)
  filter_upwards [eventually_ge_atTop (n + 1)] with d hd
  have d1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have dn : (n : ℝ) ≤ d := by exact_mod_cast (by omega : n ≤ d)
  have fd : (d : ℝ) ≤ d.factorial := by exact_mod_cast Nat.self_le_factorial d
  have hdR : (0 : ℝ) < d := by linarith
  refine ⟨by omega, ?_⟩
  rw [div_le_iff₀ (mul_pos (by linarith) hdR)]
  have h2 : 2 < η * d := by
    have := (div_lt_iff₀ hη).mp hn
    nlinarith
  have a : 2 * (d : ℝ) ≤ η * d * d := by nlinarith
  have b := mul_le_mul_of_nonneg_left fd (mul_nonneg hη.le hdR.le)
  linarith

/-- **The exponential of a small argument.** With `d` terms, `d` then the index going to
infinity, `cexpSmall` is tame. -/
theorem cexpSmall_tame {β : Type*} {m : Filter β} {prec : β → ℕ} (hp : Tendsto prec m atTop)
    {v : β → CBall} {w : ℂ} (hv : CTame m prec v)
    (hc : ∀ᶠ i in m, (v i).Contains (prec i) w)
    (hok : ∀ᶠ i in m, cnormUB (v i) ≤ 2 ^ prec i) :
    CTame (atTop.curry m) (fun p : ℕ × β => prec p.2)
      (fun p => cexpSmall (prec p.2) p.1 (v p.2)) := by
  have key : ∀ pr : CBall → Ball, (∀ c R, (pr (cwiden c R)).rad = (pr c).rad + R) →
      (∀ d, Tame m prec (fun i => pr (expLoop (prec i) (v i) d 0 (oneC (prec i)) zeroCB))) →
      Small (atTop.curry m) (fun p : ℕ × β => prec p.2)
        (fun p => ((pr (cexpSmall (prec p.2) p.1 (v p.2))).rad : ℝ)) := by
    intro pr hpr hL η hη
    have η3 : 0 < η / 3 := by positivity
    rw [eventually_curry_iff]
    filter_upwards [eventually_expTail_le η3] with d hdT
    obtain ⟨hd, hT⟩ := hdT
    filter_upwards [(hL d).rad _ η3, hok, small_const hp 1 _ η3] with i a ok c
    have r := remBound_le (P := prec i) hd ok
    have q : (0 : ℝ) < 2 ^ prec i := by positivity
    have := mul_le_mul_of_nonneg_right hT q.le
    simp only [cexpSmall, hpr]
    push_cast
    linarith
  have L := fun d => expLoop_tame hp hv d 0 (ctame_one hp) (ctame_zero hp)
  refine CTame.of_contains (z := Complex.exp w) ?_ (key CBall.re (fun _ _ => rfl) fun d => (L d).1)
    (key CBall.im (fun _ _ => rfl) fun d => (L d).2)
  rw [eventually_curry_iff]
  filter_upwards [eventually_gt_atTop 0] with d hd
  filter_upwards [hc, hok] with i c ok
  exact cexpSmall_sound c hd ok

/-- **The exponential.** `cexp`, with `k` squarings and `d` terms, is tame. -/
theorem cexp_tame {β : Type*} {m : Filter β} {prec : β → ℕ} (hp : Tendsto prec m atTop)
    {v : β → CBall} {w : ℂ} (hv : CTame m prec v)
    (hc : ∀ᶠ i in m, (v i).Contains (prec i) w) (k : ℕ)
    (hok : ∀ᶠ i in m, cexpOk (prec i) k (v i) = true) :
    CTame (atTop.curry m) (fun p : ℕ × β => prec p.2)
      (fun p => cexp (prec p.2) p.1 k (v p.2)) :=
  csqLoop_tame (tendsto_prec_curry hp) k
    (cexpSmall_tame hp (hv.divNat hp (2 ^ k))
      (hc.mono fun _ c => cdivNat_sound (by positivity) c) (hok.mono fun _ h => Nat.ble_eq.mp h))

/-- The test of `cexp` passes from some index on, as soon as `|re w| + |im w| < 2^k`. -/
theorem cexpOk_eventually (hp : Tendsto prec l atTop) {v : ι → CBall} {w : ℂ}
    (hv : CTame l prec v) (hc : ∀ᶠ i in l, (v i).Contains (prec i) w) {k : ℕ}
    (hk : |w.re| + |w.im| < 2 ^ k) : ∀ᶠ i in l, cexpOk (prec i) k (v i) = true := by
  have h2 : (0 : ℝ) < 2 ^ k := by positivity
  have hre : (w / ((2 ^ k : ℕ) : ℂ)).re = w.re / 2 ^ k := by
    rw [Complex.div_natCast_re, Nat.cast_pow, Nat.cast_ofNat]
  have him : (w / ((2 ^ k : ℕ) : ℂ)).im = w.im / 2 ^ k := by
    rw [Complex.div_natCast_im, Nat.cast_pow, Nat.cast_ofNat]
  have := cnormUB_eventually_le (hv.divNat hp (2 ^ k))
    (hc.mono fun _ c => cdivNat_sound (k := 2 ^ k) (by positivity) c) (by
      rw [hre, him, abs_div, abs_div, abs_of_pos h2, ← add_div, div_lt_one h2]
      exact hk)
  exact this.mono fun _ h => Nat.ble_eq.mpr h

/-- **`n^(-s)`.** With `k` squarings and `d` terms, `npow` is tame. -/
theorem npow_tame {β : Type*} {m : Filter β} {prec : β → ℕ} (hp : Tendsto prec m atTop)
    {L : β → Ball} {s : β → CBall} {ℓ : ℝ} {s₀ : ℂ} (hL : Tame m prec L) (hs : CTame m prec s)
    (cL : ∀ᶠ i in m, (L i).Contains (prec i) ℓ) (cs : ∀ᶠ i in m, (s i).Contains (prec i) s₀)
    (k : ℕ) (hok : ∀ᶠ i in m, npowOk (prec i) k (L i) (s i) = true) :
    CTame (atTop.curry m) (fun p : ℕ × β => prec p.2)
      (fun p => npow (prec p.2) p.1 k (L p.2) (s p.2)) :=
  cexp_tame hp (hs.neg.scale hp hL)
    ((cL.and cs).mono fun _ c => cscale_sound (cneg_sound c.2) c.1) k hok

/-- The remainder of the logarithm, read over `2^P`, under the test of `logSmall`. -/
theorem logRem_le {P n s : ℕ} (hs : 2 * s ≤ 2 ^ P) :
    ((2 * s ^ (n + 1) / 2 ^ (P * n) : ℕ) : ℝ) ≤ (1 / 2) ^ n * 2 ^ P := by
  have h1 := Nat.cast_div_le (α := ℝ) (m := 2 * s ^ (n + 1)) (n := 2 ^ (P * n))
  have hs' : (s : ℝ) ≤ 2 ^ P / 2 := by
    rw [le_div_iff₀ (by norm_num)]
    have : ((2 * s : ℕ) : ℝ) ≤ ((2 ^ P : ℕ) : ℝ) := by exact_mod_cast hs
    push_cast at this
    linarith
  have h2 : (s : ℝ) ^ (n + 1) ≤ (2 ^ P / 2) ^ (n + 1) := pow_le_pow_left₀ (Nat.cast_nonneg _) hs' _
  refine h1.trans ?_
  push_cast
  rw [div_le_iff₀ (by positivity)]
  have e1 : (1 / 2 : ℝ) ^ n * 2 ^ P * 2 ^ (P * n) = 2 * (2 ^ P / 2) ^ (n + 1) := by
    rw [pow_mul, div_pow, div_pow, one_pow, pow_succ, pow_succ]
    field_simp
  rw [e1]
  linarith

/-- **The logarithm near one.** With `n` terms, `n` then the index going to infinity,
`logSmall` is tame. -/
theorem logSmall_tame {β : Type*} {m : Filter β} {prec : β → ℕ} (hp : Tendsto prec m atTop)
    {x : β → Ball} {x₀ : ℝ} (hx : Tame m prec x) (hc : ∀ᶠ i in m, (x i).Contains (prec i) x₀)
    (hok : ∀ᶠ i in m, logSmallOk (prec i) (x i) = true) :
    Tame (atTop.curry m) (fun p : ℕ × β => prec p.2)
      (fun p => logSmall (prec p.2) p.1 (x p.2)) := by
  refine Tame.of_contains (x := -Real.log (1 - x₀)) ?_ ?_
  · rw [eventually_curry_iff]
    refine .of_forall fun n => ?_
    filter_upwards [hc, hok] with i c ok
    exact logSmall_sound c ok
  · intro η hη
    have η3 : 0 < η / 3 := by positivity
    rw [eventually_curry_iff]
    have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).eventually (gt_mem_nhds η3)
    filter_upwards [lim] with n hn
    have L := logLoop_tame hp hx n 0 hx (tame_zeroB hp)
    filter_upwards [L.rad _ η3, hok, small_const hp 1 _ η3] with i a ok c
    have r := logRem_le (n := n) (Nat.ble_eq.mp ok)
    have q : (0 : ℝ) < 2 ^ prec i := by positivity
    have := mul_le_mul_of_nonneg_right hn.le q.le
    simp only [logSmall, bwiden]
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_one]
    linarith

end Vanishing


end Topimatic.PublicProver
