/- Principal attachment: T7; location: Proof.
Used by the 33 anchors: none (outside the closure of the 33 anchors).
Role: support of T7, attached to its link of the schema path; not a proved step of the path. -/
import Proof.«5_The_P_cycle».«53_Returning_readings».T07_10_TightStatement
import Proof.«5_The_P_cycle».«53_Returning_readings».T07_17_SmoothPart
import Proof.«5_The_P_cycle».«51_Barrier_for_upper_bounds».T04_01_PropositionN

/-! The tight case above an explicit height: `TightCase N S T ρ` for `T ≥ T0 S ρ N`.

Diagram: T16 and edge AF (the proved domain of Emergence), extended to `N` tight terms of
arbitrary signs, via T7/A7 (`XorTight.quad_eq`) and T13 (the moment lemma). This file yields no
equivalence: it proves positivity on a domain, with no hypothesis on the zeros.

It only adds a computation of constants to `SmoothPart.xor_tight`:
* `Dp`: the gap `D'` of the near/far cut, chosen so that the tail weighs at most one half;
* `eps_le`, `poleCoef_le`: the archimedean tail and the poles, bounded independently of the centre;
* `Kc`, `Lstar`, `T0`: the constant to dominate, the threshold of the logarithm, the height;
* `coef_nonneg`: the coefficient of `xor_tight` is nonnegative as soon as `c₀ ≥ T0`;
* `tightCase_high`: **`TightCase N S T ρ` for every `T ≥ T0 S ρ N`**.

The height `T0` is explicit and very large; it is not optimised. This statement bounds the load
alone: it does not go below the barrier of T4. -/

noncomputable section

open Matrix Topimatic

namespace Topimatic.XorTight

open TightCharge SmoothPart EmergenceReturn RigidityFull

/-! ## The constants -/

/-- The gap of the near/far cut. -/
def Dp (S ρ : ℝ) (N : ℕ) : ℝ :=
  4 * Real.sqrt 2 * lam S ρ N + lam S ρ N ^ 2 + 4 * (N.factorial : ℝ) + 1

/-- The upper bound of the poles, independent of the centre. -/
def Pmax (S ρ : ℝ) (N : ℕ) : ℝ :=
  4 * Real.exp (1 / (4 * S ^ 2))
    * ((N.factorial : ℝ) * Real.exp (3 * lam S ρ N ^ 2))
    * ((N.factorial : ℝ)
      * Real.exp (2 * |1 / (2 * S ^ 2) * (S * Real.sqrt 2)| * lam S ρ N + lam S ρ N ^ 2))

/-- The constant that the archimedean place must dominate. -/
def Kc (S ρ : ℝ) (N : ℕ) : ℝ :=
  Pmax S ρ N + S / (2 * Real.sqrt Real.pi) * |Real.log Real.pi|
    + S / Real.sqrt Real.pi
      * ((N.factorial : ℝ) * Real.exp (5 * lam S ρ N ^ 2) * primeB (S / Real.sqrt 2))

/-- The threshold of the logarithm. -/
def Lstar (S ρ : ℝ) (N : ℕ) : ℝ :=
  aPsi + 1 + 4 * Real.pi * Kc S ρ N / (S * Real.sqrt Real.pi)

/-- **The height** above which every tight block of `N` terms has a nonnegative prime form. -/
def T0 (S ρ : ℝ) (N : ℕ) : ℝ := Dp S ρ N * S + 2 * Real.exp (Lstar S ρ N + 1 / 2)

lemma Pmax_nonneg (S ρ : ℝ) (N : ℕ) : 0 ≤ Pmax S ρ N := by unfold Pmax; positivity

lemma Kc_nonneg {S : ℝ} (hS : 0 < S) (ρ : ℝ) (N : ℕ) : 0 ≤ Kc S ρ N := by
  unfold Kc
  have h1 := Pmax_nonneg S ρ N
  have h2 : 0 ≤ S / (2 * Real.sqrt Real.pi) * |Real.log Real.pi| := by positivity
  have h3 : 0 ≤ S / Real.sqrt Real.pi
      * ((N.factorial : ℝ) * Real.exp (5 * lam S ρ N ^ 2) * primeB (S / Real.sqrt 2)) :=
    mul_nonneg (by positivity)
      (mul_nonneg (by positivity) (primeB_nonneg _))
  linarith

lemma Lstar_nonneg {S : ℝ} (hS : 0 < S) (ρ : ℝ) (N : ℕ) : 0 ≤ Lstar S ρ N := by
  unfold Lstar
  have h1 := binet_aPsi_nonneg
  have h2 : 0 ≤ 4 * Real.pi * Kc S ρ N / (S * Real.sqrt Real.pi) :=
    div_nonneg (mul_nonneg (by positivity) (Kc_nonneg hS ρ N)) (by positivity)
  linarith

lemma Dp_ge (S ρ : ℝ) (N : ℕ) :
    4 * Real.sqrt 2 * lam S ρ N ≤ Dp S ρ N := by
  unfold Dp
  have : (0 : ℝ) ≤ (N.factorial : ℝ) := by positivity
  linarith [sq_nonneg (lam S ρ N)]

/-- **The archimedean tail weighs at most one half.** -/
lemma eps_le {S ρ : ℝ} (hS : 0 < S) (hρ : 0 ≤ ρ) (N : ℕ) :
    (N.factorial : ℝ)
        * Real.exp (lam S ρ N ^ 2
          - Dp S ρ N * (Dp S ρ N / 2 - 2 * Real.sqrt 2 * lam S ρ N))
        * Real.sqrt (Real.pi / (1 / (2 * S ^ 2)))
      ≤ S * Real.sqrt Real.pi / 2 := by
  set l := lam S ρ N with hl
  set F : ℝ := (N.factorial : ℝ) with hF
  have hl0 : 0 ≤ l := lam_nonneg hS hρ N
  have hF0 : 0 < F := by rw [hF]; exact_mod_cast N.factorial_pos
  have hs2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  set u : ℝ := l ^ 2 + 4 * F with hu
  have hu0 : 0 ≤ u := by positivity
  have hD : Dp S ρ N = 4 * Real.sqrt 2 * l + u + 1 := by unfold Dp; rw [hu]; ring
  have hexpo : l ^ 2 - Dp S ρ N * (Dp S ρ N / 2 - 2 * Real.sqrt 2 * l) ≤ -(4 * F) := by
    rw [hD]
    have e : (4 * Real.sqrt 2 * l + u + 1) / 2 - 2 * Real.sqrt 2 * l = (u + 1) / 2 := by ring
    rw [e]
    have h1 : (u + 1) * ((u + 1) / 2) ≤ (4 * Real.sqrt 2 * l + u + 1) * ((u + 1) / 2) :=
      mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hs2 hl0]) (by positivity)
    nlinarith [sq_nonneg u]
  have hexp : Real.exp (l ^ 2 - Dp S ρ N * (Dp S ρ N / 2 - 2 * Real.sqrt 2 * l))
      ≤ 1 / (4 * F) := by
    refine (Real.exp_le_exp.mpr hexpo).trans ?_
    rw [Real.exp_neg, ← one_div]
    have h4 : 0 < 4 * F := by positivity
    exact one_div_le_one_div_of_le h4 (by linarith [Real.add_one_le_exp (4 * F)])
  have hsqrt : Real.sqrt (Real.pi / (1 / (2 * S ^ 2))) ≤ 2 * S * Real.sqrt Real.pi := by
    rw [show Real.pi / (1 / (2 * S ^ 2)) = 2 * S ^ 2 * Real.pi by field_simp]
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le]
    nlinarith [mul_pos (pow_pos hS 2) Real.pi_pos]
  have hq : (0 : ℝ) ≤ S * Real.sqrt Real.pi := by positivity
  calc F * Real.exp (l ^ 2 - Dp S ρ N * (Dp S ρ N / 2 - 2 * Real.sqrt 2 * l))
        * Real.sqrt (Real.pi / (1 / (2 * S ^ 2)))
      ≤ F * (1 / (4 * F)) * (2 * S * Real.sqrt Real.pi) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hexp hF0.le) hsqrt (Real.sqrt_nonneg _)
          (by positivity)
    _ = S * Real.sqrt Real.pi / 2 := by field_simp; ring

/-- **The poles are bounded independently of the centre.** -/
lemma poleCoef_le {S ρ : ℝ} (hS : 0 < S) (hρ : 0 ≤ ρ) (c₀ : ℝ) (N : ℕ) :
    poleCoef S ρ c₀ N ≤ Pmax S ρ N := by
  set l := lam S ρ N with hl
  have hl0 : 0 ≤ l := lam_nonneg hS hρ N
  set y : ℝ := (0 - c₀) / S with hy
  have hs2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have habs : |Real.sqrt 2 * y| = Real.sqrt 2 * |y| := by rw [abs_mul, abs_of_nonneg hs2]
  have hkey : Real.exp (-y ^ 2) * Real.exp (l ^ 2 + 2 * |Real.sqrt 2 * y| * l)
      ≤ Real.exp (3 * l ^ 2) := by
    rw [← Real.exp_add, Real.exp_le_exp, habs]
    have h := sq_nonneg (|y| - Real.sqrt 2 * l)
    have hy2 : |y| ^ 2 = y ^ 2 := sq_abs y
    nlinarith [h, hy2, hsq2]
  have hF : (0 : ℝ) ≤ (N.factorial : ℝ) := by positivity
  unfold poleCoef Pmax
  have step : Real.exp (-y ^ 2)
        * ((N.factorial : ℝ) * Real.exp (l ^ 2 + 2 * |Real.sqrt 2 * y| * l))
      ≤ (N.factorial : ℝ) * Real.exp (3 * l ^ 2) := by
    calc Real.exp (-y ^ 2) * ((N.factorial : ℝ) * Real.exp (l ^ 2 + 2 * |Real.sqrt 2 * y| * l))
        = (N.factorial : ℝ)
            * (Real.exp (-y ^ 2) * Real.exp (l ^ 2 + 2 * |Real.sqrt 2 * y| * l)) := by ring
      _ ≤ (N.factorial : ℝ) * Real.exp (3 * l ^ 2) := mul_le_mul_of_nonneg_left hkey hF
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left step (by positivity)) (by positivity)

/-- **The coefficient of `xor_tight` is nonnegative above `T0`.** -/
theorem coef_nonneg {S ρ : ℝ} (hS : 0 < S) (hρ : 0 ≤ ρ) (N : ℕ) {c₀ : ℝ}
    (hc₀ : T0 S ρ N ≤ c₀) :
    2 ≤ c₀ - Dp S ρ N * S ∧
    0 ≤ archCoef S ρ (Dp S ρ N) c₀ N - poleCoef S ρ c₀ N
        - S / (2 * Real.sqrt Real.pi) * Real.log Real.pi
        - S / Real.sqrt Real.pi
          * ((N.factorial : ℝ) * Real.exp (5 * lam S ρ N ^ 2) * primeB (S / Real.sqrt 2)) := by
  set x : ℝ := c₀ - Dp S ρ N * S with hx
  have hLs := Lstar_nonneg hS ρ N
  have hE : 1 ≤ Real.exp (Lstar S ρ N + 1 / 2) := Real.one_le_exp (by linarith)
  have hx2 : 2 * Real.exp (Lstar S ρ N + 1 / 2) ≤ x := by
    rw [hx]; unfold T0 at hc₀; linarith
  have hx2' : 2 ≤ x := by linarith
  refine ⟨hx2', ?_⟩
  set L : ℝ := Real.log (x / 2) - 1 / x with hL
  have hlog : Lstar S ρ N + 1 / 2 ≤ Real.log (x / 2) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith
  have hinv : 1 / x ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hx2'
  have hLL : Lstar S ρ N ≤ L := by rw [hL]; linarith
  have ha := binet_aPsi_nonneg
  set q : ℝ := S * Real.sqrt Real.pi with hq
  have hq0 : 0 < q := by positivity
  set ε : ℝ := (N.factorial : ℝ)
      * Real.exp (lam S ρ N ^ 2 - Dp S ρ N * (Dp S ρ N / 2 - 2 * Real.sqrt 2 * lam S ρ N))
      * Real.sqrt (Real.pi / (1 / (2 * S ^ 2))) with hε
  have hεle : ε ≤ q / 2 := eps_le hS hρ N
  have harch : archCoef S ρ (Dp S ρ N) c₀ N = 1 / (2 * Real.pi) * (L * q - (L + aPsi + 1) * ε) :=
    rfl
  have hpos : 0 ≤ L + aPsi + 1 := by linarith
  have h1 : (L + aPsi + 1) * ε ≤ (L + aPsi + 1) * (q / 2) := mul_le_mul_of_nonneg_left hεle hpos
  have hπ : 0 < 1 / (2 * Real.pi) := by positivity
  have h2 : 1 / (2 * Real.pi) * (Lstar S ρ N * q - (Lstar S ρ N + aPsi + 1) * (q / 2))
      ≤ archCoef S ρ (Dp S ρ N) c₀ N := by
    rw [harch]
    refine mul_le_mul_of_nonneg_left ?_ hπ.le
    nlinarith [mul_le_mul_of_nonneg_right hLL hq0.le]
  have h3 : 1 / (2 * Real.pi) * (Lstar S ρ N * q - (Lstar S ρ N + aPsi + 1) * (q / 2))
      = Kc S ρ N := by
    unfold Lstar
    rw [← hq]
    field_simp
    ring
  have hpole := poleCoef_le hS hρ c₀ N
  have hlogπ : S / (2 * Real.sqrt Real.pi) * Real.log Real.pi
      ≤ S / (2 * Real.sqrt Real.pi) * |Real.log Real.pi| :=
    mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
  have hK : Kc S ρ N = Pmax S ρ N + S / (2 * Real.sqrt Real.pi) * |Real.log Real.pi|
      + S / Real.sqrt Real.pi
        * ((N.factorial : ℝ) * Real.exp (5 * lam S ρ N ^ 2) * primeB (S / Real.sqrt 2)) := rfl
  linarith

/-! ## The tight case above the height -/

/-- **`N` tight terms of arbitrary signs above the height `T0`**: the prime form is
nonnegative. No hypothesis on the zeros. -/
theorem tightCase_high {S ρ : ℝ} (hS : 0 < S) (hρ : 0 ≤ ρ) (N : ℕ) {T : ℝ}
    (hT : T0 S ρ N ≤ T) : TightCase N S T ρ := by
  intro c hc v
  rcases Nat.eq_zero_or_pos N with h0 | hpos
  · subst h0
    simp [quad, dotProduct]
  · obtain ⟨hlow, hclose⟩ := hc
    set i₀ : Fin N := ⟨0, hpos⟩
    have hc₀ : T0 S ρ N ≤ c i₀ := hT.trans (hlow i₀)
    obtain ⟨hh, hcoef⟩ := coef_nonneg hS hρ N hc₀
    have hcard : Fintype.card (Fin N) = N := Fintype.card_fin N
    refine xor_tight (D' := Dp S ρ N) hS hρ c (c i₀) (fun i => hclose i i₀) ?_ hh ?_ v
    · rw [hcard]; exact Dp_ge S ρ N
    · rw [hcard]; exact hcoef


end Topimatic.XorTight

