/- Second Hand (cycle C, reception) and the return; edge served: A10 (soundness of a checked reading); part of the convergence of the boxes for the public prover.
Principal attachment: A10; location: Proof.
Used by the 33 anchors: none. -/
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_46_Rounding

/-! # Upper limits of numerators

The evaluator computes its error bounds as natural numbers over `2^P`. To show that the boxes it
produces become narrow, it is enough to know, for each such numerator `u`, a real `x` with
`u ≤ (x + η)·2^P` from some index on, for every `η > 0` (`UB u x`): the upper limit of `u/2^P`
is at most `x`. This file gives the calculus of these upper limits: sums, products read over
`2^P`, quotients by a natural number, constants, and the magnitudes and radii of tame balls.

No `sorry`, no `axiom`. -/

namespace Topimatic.PublicProver
open BoxCheck Filter

variable {ι : Type*} {l : Filter ι} {prec : ι → ℕ}

/-- The upper limit of `u / 2^prec` along `l` is at most `x`. -/
def UB (l : Filter ι) (prec : ι → ℕ) (u : ι → ℝ) (x : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ i in l, u i ≤ (x + η) * 2 ^ prec i

theorem UB.mono {u v : ι → ℝ} {x y : ℝ} (h : UB l prec u x) (hv : ∀ᶠ i in l, v i ≤ u i)
    (hxy : x ≤ y) : UB l prec v y := by
  intro η hη
  filter_upwards [h η hη, hv] with i a b
  have q : (0 : ℝ) < 2 ^ prec i := by positivity
  have : (x + η) * 2 ^ prec i ≤ (y + η) * 2 ^ prec i :=
    mul_le_mul_of_nonneg_right (by linarith) q.le
  linarith

theorem UB.add {u v : ι → ℝ} {x y : ℝ} (hu : UB l prec u x) (hv : UB l prec v y) :
    UB l prec (fun i => u i + v i) (x + y) := by
  intro η hη
  filter_upwards [hu (η / 2) (half_pos hη), hv (η / 2) (half_pos hη)] with i a b
  have e : (x + η / 2) * 2 ^ prec i + (y + η / 2) * 2 ^ prec i = (x + y + η) * 2 ^ prec i := by
    ring
  linarith

/-- A small numerator has upper limit zero. -/
theorem Small.ub {u : ι → ℝ} (h : Small l prec u) : UB l prec u 0 := by
  intro η hη
  filter_upwards [h η hη] with i a
  simpa using a

theorem ub_const (hp : Tendsto prec l atTop) (c : ℝ) : UB l prec (fun _ => c) 0 :=
  (small_const hp c).ub

theorem UB.add_const (hp : Tendsto prec l atTop) {u : ι → ℝ} {x : ℝ} (h : UB l prec u x)
    (c : ℝ) : UB l prec (fun i => u i + c) x := by
  simpa using h.add (ub_const hp c)

theorem UB.mul_const {u : ι → ℝ} {x : ℝ} (h : UB l prec u x) {c : ℝ} (hc : 0 ≤ c) :
    UB l prec (fun i => c * u i) (c * x) := by
  intro η hη
  have hε : 0 < η / (c + 1) := by positivity
  filter_upwards [h _ hε] with i a
  have q : (0 : ℝ) < 2 ^ prec i := by positivity
  have h1 := mul_le_mul_of_nonneg_left a hc
  have h2 : c * (η / (c + 1)) ≤ η := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith
  have h3 : c * ((x + η / (c + 1)) * 2 ^ prec i) ≤ (c * x + η) * 2 ^ prec i := by
    have := mul_le_mul_of_nonneg_right h2 q.le
    nlinarith
  linarith

/-- The product of two numerators, read over `2^P`. -/
theorem UB.mul_div {u v : ι → ℝ} {x y : ℝ} (hu : UB l prec u x) (hv : UB l prec v y)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hv0 : ∀ᶠ i in l, 0 ≤ v i) :
    UB l prec (fun i => u i * v i / 2 ^ prec i) (x * y) := by
  intro η hη
  set e : ℝ := min 1 (η / (x + y + 1)) with he
  have e0 : 0 < e := lt_min one_pos (by positivity)
  have e1 : e ≤ 1 := min_le_left _ _
  have e2 : e * (x + y + 1) ≤ η := by
    have := min_le_right 1 (η / (x + y + 1))
    rw [← he] at this
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  filter_upwards [hu e e0, hv e e0, hv0] with i a b c
  have q : (0 : ℝ) < 2 ^ prec i := by positivity
  rw [div_le_iff₀ q]
  by_cases hu0 : u i ≤ 0
  · have : u i * v i ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hu0 c
    have : 0 ≤ (x * y + η) * 2 ^ prec i * 2 ^ prec i := by positivity
    linarith
  push Not at hu0
  have h1 : u i * v i ≤ ((x + e) * 2 ^ prec i) * ((y + e) * 2 ^ prec i) :=
    mul_le_mul a b c (by linarith)
  have h2 : (x + e) * (y + e) ≤ x * y + η := by nlinarith
  have h3 : ((x + e) * 2 ^ prec i) * ((y + e) * 2 ^ prec i) =
      (x + e) * (y + e) * (2 ^ prec i * 2 ^ prec i) := by ring
  have h4 := mul_le_mul_of_nonneg_right h2 (mul_pos q q).le
  nlinarith

/-- The quotient of a natural numerator by a natural number. -/
theorem UB.natDiv {u : ι → ℕ} {x : ℝ} (h : UB l prec (fun i => (u i : ℝ)) x) {d : ℕ}
    (hd : 0 < d) : UB l prec (fun i => ((u i / d : ℕ) : ℝ)) (x / d) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have h' := h.mul_const (c := 1 / (d : ℝ)) (by positivity)
  refine h'.mono (.of_forall fun i => ?_) (by rw [one_div_mul_eq_div])
  have := Nat.cast_div_le (α := ℝ) (m := u i) (n := d)
  calc ((u i / d : ℕ) : ℝ) ≤ (u i : ℝ) / d := this
    _ = 1 / (d : ℝ) * u i := by ring

/-! ## Balls -/

/-- The magnitude of a tame ball that holds `x` has upper limit `|x|`. -/
theorem Tame.mag_ub {f : ι → Ball} {x : ℝ} (hf : Tame l prec f)
    (hc : ∀ᶠ i in l, (f i).Contains (prec i) x) : UB l prec (fun i => ((f i).mag : ℝ)) |x| := by
  intro η hη
  filter_upwards [hc, hf.rad η hη] with i c r
  have := mag_le_of_contains c
  linarith

theorem Tame.rad_ub {f : ι → Ball} (hf : Tame l prec f) : UB l prec (fun i => ((f i).rad : ℝ)) 0 :=
  hf.rad.ub

/-- Magnitude plus radius of a tame ball that holds `x`. -/
theorem Tame.magRad_ub {f : ι → Ball} {x : ℝ} (hf : Tame l prec f)
    (hc : ∀ᶠ i in l, (f i).Contains (prec i) x) :
    UB l prec (fun i => (((f i).mag + (f i).rad : ℕ) : ℝ)) |x| := by
  simpa using (hf.mag_ub hc).add hf.rad_ub

/-- The upper bound `cnormUB` of a tame complex ball that holds `z`. -/
theorem CTame.cnormUB_ub {f : ι → CBall} {z : ℂ} (hf : CTame l prec f)
    (hc : ∀ᶠ i in l, (f i).Contains (prec i) z) :
    UB l prec (fun i => (cnormUB (f i) : ℝ)) (|z.re| + |z.im|) := by
  have a := hf.1.magRad_ub (hc.mono fun _ c => c.1)
  have b := hf.2.magRad_ub (hc.mono fun _ c => c.2)
  refine (a.add b).mono (.of_forall fun i => ?_) le_rfl
  simp only [cnormUB]
  push_cast
  linarith


end Topimatic.PublicProver
