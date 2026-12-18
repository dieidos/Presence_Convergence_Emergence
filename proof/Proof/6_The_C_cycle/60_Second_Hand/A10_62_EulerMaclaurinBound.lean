/- Second Hand (cycle C, reception) and the return; edge served: A10 (soundness of a checked reading), with T15 for the panels of Alicia's Hand; part of the convergence of the boxes for the public prover.
Principal attachment: A10; location: Proof.
Used by the 33 anchors: none. -/
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_54_ErrorBounds
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_50_RoundingNTerm
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_36_BoxSoundnessAssembly

/-! # Upper limit of the bound of the Euler–Maclaurin remainder

The evaluator bounds the remainder of Euler–Maclaurin on a disc by the ball `epsBall2`, read at
numerators `a` and `b` over `2^P` of `‖c - 1‖ + r` and `‖c‖ + r`. This file proves:

* `epsReal2_mono`: the real bound `epsReal2` increases with `A` and `B`;
* `epsNum_ub`: for a fixed abscissa index `q`, the numerator `epsNum` has upper limit
  `epsReal2 kk N q (A + 1) (B + 1)` as soon as `a/2^P` and `b/2^P` have upper limits `A` and `B`;
* `epsReal2_tendsto`: for `q ≥ 2`, this real bound tends to `0` with the cut `N`.

No `sorry`, no `axiom`. -/

namespace Topimatic.PublicProver
open BoxCheck Filter Topology

variable {ι : Type*} {l : Filter ι} {prec : ι → ℕ}

/-! ## The real bound -/

theorem epsReal2_nonneg (k N q : ℕ) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    0 ≤ epsReal2 k N q A B := by
  unfold epsReal2
  have : 0 ≤ ∏ i ∈ Finset.range (2 * k), ((B + i) * (1 / (2 * Real.pi * N))) :=
    Finset.prod_nonneg fun i _ => by positivity
  positivity

theorem epsReal2_mono (k N q : ℕ) {A A' B B' : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hAA : A ≤ A')
    (hBB : B ≤ B') : epsReal2 k N q A B ≤ epsReal2 k N q A' B' := by
  unfold epsReal2
  have hp : ∏ i ∈ Finset.range (2 * k), ((B + i) * (1 / (2 * Real.pi * N))) ≤
      ∏ i ∈ Finset.range (2 * k), ((B' + i) * (1 / (2 * Real.pi * N))) :=
    Finset.prod_le_prod (fun i _ => by positivity)
      (fun i _ => mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have h0 : 0 ≤ ∏ i ∈ Finset.range (2 * k), ((B + i) * (1 / (2 * Real.pi * N))) :=
    Finset.prod_nonneg fun i _ => by positivity
  have hc : (0 : ℝ) ≤ 2 * (Real.pi * Real.pi / ((6 : ℕ) : ℝ)) := by positivity
  have hd : (0 : ℝ) ≤ (((q - 1 + N) * N ^ (2 * k - q) : ℕ) : ℝ) /
      ((N ^ (q - 2 * k) * (q - 1) : ℕ) : ℝ) := by positivity
  have hA' : 0 ≤ A' := hA.trans hAA
  gcongr

theorem pow_ratio (N k q : ℕ) (hN : (0 : ℝ) < N) :
    (N : ℝ) ^ (2 * k - q) / (N : ℝ) ^ (q - 2 * k) * (1 / (N : ℝ)) ^ (2 * k) =
      (1 / (N : ℝ)) ^ q := by
  have hN0 : (N : ℝ) ≠ 0 := hN.ne'
  rcases le_total q (2 * k) with h | h
  · obtain ⟨j, hj⟩ : ∃ j, 2 * k = q + j := ⟨2 * k - q, by omega⟩
    rw [show q - 2 * k = 0 by omega, show 2 * k - q = j by omega, hj, pow_zero, div_one, pow_add]
    rw [mul_comm ((1 / (N : ℝ)) ^ q), ← mul_assoc, ← mul_pow, mul_one_div_cancel hN0, one_pow,
      one_mul]
  · obtain ⟨j, hj⟩ : ∃ j, q = 2 * k + j := ⟨q - 2 * k, by omega⟩
    rw [show 2 * k - q = 0 by omega, show q - 2 * k = j by omega, hj, pow_zero, pow_add]
    rw [one_div_pow (N : ℝ) j]
    field_simp

/-- **The bound of the remainder vanishes with the cut**, for an abscissa index `q ≥ 2`. -/
theorem epsReal2_tendsto (k q : ℕ) (hq : 2 ≤ q) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    Tendsto (fun N : ℕ => epsReal2 k N q A B) atTop (𝓝 0) := by
  set D : ℝ := A * (∏ i ∈ Finset.range (2 * k), (B + i)) * (1 / (2 * Real.pi)) ^ (2 * k) *
    (2 * (Real.pi * Real.pi / ((6 : ℕ) : ℝ))) with hD
  have D0 : 0 ≤ D := by
    have : 0 ≤ ∏ i ∈ Finset.range (2 * k), (B + i) := Finset.prod_nonneg fun i _ => by positivity
    rw [hD]; positivity
  have bound : ∀ N : ℕ, 1 ≤ N → epsReal2 k N q A B ≤ D * q * (1 / (N : ℝ)) := by
    intro N hN
    have hNR : (0 : ℝ) < N := by exact_mod_cast hN
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hq1 : (1 : ℝ) ≤ ((q - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ q - 1 by omega)
    have e : epsReal2 k N q A B = D * ((((q - 1 : ℕ) : ℝ) + N) / ((q - 1 : ℕ) : ℝ)) *
        (1 / (N : ℝ)) ^ q := by
      unfold epsReal2
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← pow_ratio N k q hNR,
        hD]
      push_cast [Nat.cast_sub (show 1 ≤ q by omega)]
      field_simp
      ring
    rw [e]
    have p2 : (1 / (N : ℝ)) ^ q ≤ (1 / (N : ℝ)) ^ 2 :=
      pow_le_pow_of_le_one (by positivity) (div_le_one_of_le₀ hN1 hNR.le) hq
    have f : (((q - 1 : ℕ) : ℝ) + N) / ((q - 1 : ℕ) : ℝ) ≤ ((q - 1 : ℕ) : ℝ) + N :=
      div_le_self (by positivity) hq1
    have g : (((q - 1 : ℕ) : ℝ) + N) * (1 / (N : ℝ)) ^ 2 ≤ q * (1 / (N : ℝ)) := by
      have hqc : ((q - 1 : ℕ) : ℝ) = q - 1 := by push_cast [Nat.cast_sub (show 1 ≤ q by omega)]; ring
      have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
      have key : ((q - 1 : ℕ) : ℝ) + N ≤ q * N := by rw [hqc]; nlinarith
      calc (((q - 1 : ℕ) : ℝ) + N) * (1 / (N : ℝ)) ^ 2 ≤ (q * N) * (1 / (N : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_right key (by positivity)
        _ = q * (1 / (N : ℝ)) := by field_simp
    calc D * ((((q - 1 : ℕ) : ℝ) + N) / ((q - 1 : ℕ) : ℝ)) * (1 / (N : ℝ)) ^ q
        ≤ D * (((q - 1 : ℕ) : ℝ) + N) * (1 / (N : ℝ)) ^ 2 := by
          have := mul_le_mul f p2 (by positivity) (by positivity)
          have := mul_le_mul_of_nonneg_left this D0
          linarith [show D * ((((q - 1 : ℕ) : ℝ) + N) / ((q - 1 : ℕ) : ℝ)) * (1 / (N : ℝ)) ^ q =
            D * (((((q - 1 : ℕ) : ℝ) + N) / ((q - 1 : ℕ) : ℝ)) * (1 / (N : ℝ)) ^ q) by ring,
            show D * (((q - 1 : ℕ) : ℝ) + N) * (1 / (N : ℝ)) ^ 2 =
            D * ((((q - 1 : ℕ) : ℝ) + N) * (1 / (N : ℝ)) ^ 2) by ring]
      _ ≤ D * q * (1 / (N : ℝ)) := by
          have := mul_le_mul_of_nonneg_left g D0
          linarith [show D * (((q - 1 : ℕ) : ℝ) + N) * (1 / (N : ℝ)) ^ 2 =
            D * ((((q - 1 : ℕ) : ℝ) + N) * (1 / (N : ℝ)) ^ 2) by ring,
            show D * q * (1 / (N : ℝ)) = D * (q * (1 / (N : ℝ))) by ring]
  have h1 : Tendsto (fun N : ℕ => 1 / (N : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have h2 : Tendsto (fun N : ℕ => D * q * (1 / (N : ℝ))) atTop (𝓝 0) := by
    simpa using h1.const_mul (D * q)
  refine squeeze_zero' (.of_forall fun N => epsReal2_nonneg k N q hA hB) ?_ h2
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact bound N hN

/-! ## Tameness of the ball of the remainder -/

/-- An interval ball `[a/2^P, a/2^P]` with a bounded numerator is tame. -/
theorem tame_intervalBall_self (hp : Tendsto prec l atTop) {a : ι → ℕ}
    (ha : Bdd l prec (fun i => (a i : ℝ))) :
    Tame l prec (fun i => intervalBall (prec i) (a i) (2 ^ prec i) (a i) (2 ^ prec i)) := by
  refine ⟨ha.mono (.of_forall fun i => ?_), (small_const hp 2).mono (.of_forall fun i => ?_)⟩
  · have : a i * 2 ^ prec i / 2 ^ prec i = a i := Nat.mul_div_cancel _ (by positivity)
    simp only [intervalBall, this, le_refl]
  · simp [intervalBall]

theorem prodShiftW_tame (hp : Tendsto prec l atTop) {B W : ι → Ball} (hB : Tame l prec B)
    (hW : Tame l prec W) : ∀ n, Tame l prec (fun i => prodShiftW (prec i) (B i) (W i) n)
  | 0 => .of_le hp (M := 1) (R := 0) zero_le_one (fun _ => by simp [prodShiftW])
      (fun _ => by simp [prodShiftW])
  | n + 1 => by
    simpa only [prodShiftW] using
      (prodShiftW_tame hp hB hW n).mul hp ((hB.add (tame_natCast hp n)).mul hp hW)

variable {np M : ι → ℕ}

/-- The ball of the remainder is tame. -/
theorem epsBall2_tame (hp : Tendsto prec l atTop) (hpi : PiTame l prec np M) (k N q : ℕ)
    {a b : ι → ℕ} (ha : Bdd l prec (fun i => (a i : ℝ))) (hb : Bdd l prec (fun i => (b i : ℝ))) :
    Tame l prec (fun i => epsBall2 (prec i) (np i) k N q (a i) (b i)) := by
  have pi2 := ((hpi.pi.mul hp hpi.pi).divNat hp 6)
  exact ((((tame_intervalBall_self hp ha).mul hp
      (prodShiftW_tame hp (tame_intervalBall_self hp hb) (wNBall_tame hp hpi N) (2 * k))).mul hp
      ((tame_natCast hp 2).mul hp pi2)).mul hp (tame_intervalBall hp _ _)).of_eq fun _ => rfl

/-- **The bound of the remainder**, for a fixed abscissa index. -/
theorem epsBall2_ub [l.NeBot] (hp : Tendsto prec l atTop) (hpi : PiTame l prec np M)
    {k N q : ℕ} (hN : 1 ≤ N) (hq : 2 ≤ q) {a b : ι → ℕ} {A B : ℝ} (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (ha : UB l prec (fun i => (a i : ℝ)) A) (hb : UB l prec (fun i => (b i : ℝ)) B) :
    UB l prec (fun i => (((epsBall2 (prec i) (np i) k N q (a i) (b i)).mag +
      (epsBall2 (prec i) (np i) k N q (a i) (b i)).rad : ℕ) : ℝ))
      (epsReal2 k N q (A + 1) (B + 1)) := by
  have ha' : Bdd l prec (fun i => (a i : ℝ)) := ⟨A + 1, by linarith, ha 1 one_pos⟩
  have hb' : Bdd l prec (fun i => (b i : ℝ)) := ⟨B + 1, by linarith, hb 1 one_pos⟩
  have T := epsBall2_tame hp hpi k N q ha' hb'
  intro η hη
  filter_upwards [ha 1 one_pos, hb 1 one_pos, T.rad (η / 2) (half_pos hη)] with i x y r
  have q0 : (0 : ℝ) < 2 ^ prec i := by positivity
  have c := epsBall2_sound (np := np i) (prec i) k N q (a i) (b i) hN hq
  have m := mag_le_of_contains c
  have xa : (a i : ℝ) / 2 ^ prec i ≤ A + 1 := by rw [div_le_iff₀ q0]; exact x
  have xb : (b i : ℝ) / 2 ^ prec i ≤ B + 1 := by rw [div_le_iff₀ q0]; exact y
  have mono := epsReal2_mono k N q (by positivity) (by positivity) xa xb
  have nn := epsReal2_nonneg k N q (A := (a i : ℝ) / 2 ^ prec i) (B := (b i : ℝ) / 2 ^ prec i)
    (by positivity) (by positivity)
  rw [abs_of_nonneg nn] at m
  push_cast
  have := mul_le_mul_of_nonneg_right mono q0.le
  nlinarith


end Topimatic.PublicProver
