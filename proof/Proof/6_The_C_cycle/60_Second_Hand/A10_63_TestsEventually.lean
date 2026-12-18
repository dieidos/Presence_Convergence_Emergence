/- Second Hand (cycle C, reception) and the return; edge served: A10 (soundness of a checked reading), with T15 for the panels of Alicia's Hand; part of the convergence of the boxes for the public prover.
Principal attachment: A10; location: Proof.
Used by the 33 anchors: none. -/
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_54_ErrorBounds
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_38_BoxPiece

/-! # The tests of a panel pass, and the last two error numerators

* `UB.eventually_lt`: a numerator whose upper limit is below `c` is eventually below `c·2^P`;
* `ble_eventually`: the tests `δ·LU ≤ 2^(2P)` of the heads and of the `N`-term pass as soon as
  the radius of the disc times `log b` is below one;
* `qOf_spec`: the abscissa index `q` of a panel satisfies the two tests of `panelTest` as soon
  as `(C.re.lo - ρ)/2^P + 2kk ≥ 2`;
* `remBounds_snd_ub`, `tailNum_ub`: the enlargement for the derivative of the remainder and the
  tail of degree `≥ 3` have explicit upper limits.

No `sorry`, no `axiom`. -/

namespace Topimatic.PublicProver
open BoxCheck Filter

variable {ι : Type*} {l : Filter ι} {prec : ι → ℕ}

theorem UB.eventually_lt {u : ι → ℝ} {x c : ℝ} (h : UB l prec u x) (hx : x < c) :
    ∀ᶠ i in l, u i < c * 2 ^ prec i := by
  filter_upwards [h ((c - x) / 2) (by linarith)] with i a
  have q : (0 : ℝ) < 2 ^ prec i := by positivity
  have : (x + (c - x) / 2) * 2 ^ prec i < c * 2 ^ prec i :=
    mul_lt_mul_of_pos_right (by linarith) q
  linarith

/-- The test `δ·LU ≤ 2^(2P)` passes from some index on, as soon as `d·lu < 1`. -/
theorem ble_eventually {δ LU : ι → ℕ} {d lu : ℝ} (hd : 0 ≤ d) (hlu : 0 ≤ lu)
    (hδ : UB l prec (fun i => (δ i : ℝ)) d) (hL : UB l prec (fun i => (LU i : ℝ)) lu)
    (h1 : d * lu < 1) : ∀ᶠ i in l, Nat.ble (δ i * LU i) (2 ^ (2 * prec i)) = true := by
  have m := (hδ.mul_div hL hd hlu (.of_forall fun _ => Nat.cast_nonneg _)).eventually_lt h1
  filter_upwards [m] with i hi
  have q : (0 : ℝ) < 2 ^ prec i := by positivity
  rw [div_lt_iff₀ q] at hi
  apply Nat.ble_eq.mpr
  have : ((δ i * LU i : ℕ) : ℝ) ≤ ((2 ^ (2 * prec i) : ℕ) : ℝ) := by
    push_cast
    rw [mul_comm 2 (prec i), pow_mul]
    nlinarith
  exact_mod_cast this

/-- **The abscissa index of a panel** passes the two tests of `panelTest`. -/
theorem qOf_spec {P ρ kk : ℕ} {C : CBall} (h : 2 ≤ (C.re.lo - ρ) / 2 ^ P + 2 * (kk : ℤ)) :
    2 ≤ qOf P ρ kk C ∧ ((qOf P ρ kk C : ℤ) - 2 * kk) * 2 ^ P ≤ C.re.lo - ρ := by
  have hP : (0 : ℤ) < 2 ^ P := by positivity
  have hq : ((qOf P ρ kk C : ℕ) : ℤ) = (C.re.lo - ρ) / 2 ^ P + 2 * kk := by
    unfold qOf
    rw [Int.toNat_of_nonneg (by omega)]
  refine ⟨by omega, ?_⟩
  rw [hq]
  have := Int.ediv_mul_le (C.re.lo - ρ) hP.ne'
  linarith

/-- The lower end of a ball that holds `x`, read over `2^P`, is at least `x` minus twice the
radius. -/
theorem Ball.lo_ge {P : ℕ} {b : Ball} {x : ℝ} (h : b.Contains P x) :
    x * 2 ^ P - 2 * b.rad ≤ (b.lo : ℝ) := by
  unfold Ball.Contains at h
  unfold Ball.lo
  push_cast
  linarith [(abs_le.mp h).1, (abs_le.mp h).2]

/-- The abscissa test passes from some index on, for a tame centre `C` that holds `c` and a
disc of radius `ρ ≤ 2^P/4`, as soon as `Re c - 1/4 + 2kk ≥ 4`. -/
theorem qOf_eventually {C : ι → CBall} {c : ℂ} (hC : CTame l prec C)
    (cC : ∀ᶠ i in l, (C i).Contains (prec i) c) {ρ : ι → ℕ} (hρ : ∀ i, 4 * ρ i ≤ 2 ^ prec i)
    {kk : ℕ} (hkk : 4 ≤ c.re - 1 / 4 + 2 * kk) :
    ∀ᶠ i in l, 2 ≤ ((C i).re.lo - ρ i) / 2 ^ prec i + 2 * (kk : ℤ) := by
  filter_upwards [cC, hC.1.rad (1 / 4) (by norm_num)] with i c' r
  have q : (0 : ℝ) < 2 ^ prec i := by positivity
  have hq : (0 : ℤ) < 2 ^ prec i := by positivity
  have lo := Ball.lo_ge c'.1
  have hρ' : (4 : ℝ) * ρ i ≤ 2 ^ prec i := by exact_mod_cast hρ i
  set z : ℤ := ((C i).re.lo - ρ i) / 2 ^ prec i with hzdef
  have A : (c.re - 3 / 4) * 2 ^ prec i ≤ ((((C i).re.lo - ρ i : ℤ)) : ℝ) := by
    push_cast
    nlinarith
  have f := Int.lt_ediv_add_one_mul_self ((C i).re.lo - ρ i) hq
  have f' : ((((C i).re.lo - ρ i : ℤ)) : ℝ) < ((z : ℝ) + 1) * 2 ^ prec i := by
    have : ((((C i).re.lo - ρ i : ℤ)) : ℝ) < (((z + 1 : ℤ) * 2 ^ prec i : ℤ) : ℝ) := by
      exact_mod_cast f
    push_cast at this ⊢
    exact this
  have hz1 : c.re - 3 / 4 < (z : ℝ) + 1 :=
    lt_of_mul_lt_mul_right (lt_of_le_of_lt A f') q.le
  have hz : (z : ℝ) > 2 - 2 * kk := by linarith
  have hz' : z > 2 - 2 * (kk : ℤ) := by exact_mod_cast hz
  omega

/-- The enlargement of the derivative of the remainder, `E·2^P/(ρ - δ) + 1`, has upper limit
`8e` when `ρ - δ ≥ 2^P/8`. -/
theorem remBounds_snd_ub (hp : Tendsto prec l atTop) {ρ δ E : ι → ℕ} {e : ℝ}
    (hE : UB l prec (fun i => (E i : ℝ)) e)
    (hρδ : ∀ᶠ i in l, (2 : ℝ) ^ prec i ≤ 8 * ((ρ i : ℝ) - δ i) ∧ δ i < ρ i) :
    UB l prec (fun i => ((remBounds (prec i) (ρ i) (δ i) (E i) 0).2 : ℝ)) (8 * e) := by
  refine ((hE.mul_const (by norm_num : (0 : ℝ) ≤ 8)).add_const hp 1).mono ?_ le_rfl
  filter_upwards [hρδ] with i ⟨h1, h2⟩
  have q : (0 : ℝ) < 2 ^ prec i := by positivity
  have hd : (0 : ℝ) < ((ρ i - δ i : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt h2
  have hc : ((ρ i - δ i : ℕ) : ℝ) = (ρ i : ℝ) - δ i := by push_cast [Nat.cast_sub h2.le]; ring
  have := Nat.cast_div_le (α := ℝ) (m := E i * 2 ^ prec i) (n := ρ i - δ i)
  simp only [remBounds]
  push_cast at this ⊢
  have h3 : (E i : ℝ) * 2 ^ prec i / ((ρ i - δ i : ℕ) : ℝ) ≤ 8 * E i := by
    rw [div_le_iff₀ hd, hc]
    have : (0 : ℝ) ≤ E i := Nat.cast_nonneg _
    nlinarith
  have h4 : ((E i * 2 ^ prec i / (ρ i - δ i) : ℕ) : ℝ) ≤ 8 * E i := by
    have := Nat.cast_div_le (α := ℝ) (m := E i * 2 ^ prec i) (n := ρ i - δ i)
    push_cast at this
    linarith
  linarith

/-- **The tail of degree `≥ 3`**, `δ³·pabsUB/2^(3P) + 1 + extra`. -/
theorem tailNum_ub (hp : Tendsto prec l atTop) {δ X x : ι → ℕ} {d hx ex : ℝ} (hd : 0 ≤ d)
    (hh : 0 ≤ hx) (hδ : UB l prec (fun i => (δ i : ℝ)) d)
    (hX : UB l prec (fun i => (X i : ℝ)) hx) (hx' : UB l prec (fun i => (x i : ℝ)) ex) :
    UB l prec (fun i => ((δ i ^ 3 * X i / 2 ^ (3 * prec i) + 1 + x i : ℕ) : ℝ))
      (d ^ 3 * hx + ex) := by
  have nn : ∀ᶠ i in l, (0 : ℝ) ≤ δ i := .of_forall fun _ => Nat.cast_nonneg _
  have a2 := hδ.mul_div hδ hd hd nn
  have a3 := a2.mul_div hδ (by positivity) hd nn
  have a4 := a3.mul_div hX (by positivity) hh (.of_forall fun _ => Nat.cast_nonneg _)
  refine ((a4.add_const hp 1).add hx').mono (.of_forall fun i => ?_) (le_of_eq (by ring))
  have q : (0 : ℝ) < 2 ^ prec i := by positivity
  have := Nat.cast_div_le (α := ℝ) (m := δ i ^ 3 * X i) (n := 2 ^ (3 * prec i))
  have e : ((δ i ^ 3 * X i : ℕ) : ℝ) / ((2 ^ (3 * prec i) : ℕ) : ℝ) =
      (δ i : ℝ) * δ i / 2 ^ prec i * δ i / 2 ^ prec i * X i / 2 ^ prec i := by
    push_cast
    rw [mul_comm 3 (prec i), pow_mul]
    field_simp
  rw [e] at this
  push_cast at this ⊢
  linarith


end Topimatic.PublicProver
