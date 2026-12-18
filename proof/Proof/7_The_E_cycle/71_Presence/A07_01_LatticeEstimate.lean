/- Principal attachment: A7; location: Proof.
Used by the 33 anchors: T13, T7. -/
import Proof.«1_Framework».T01_01_Foundation

/-!
# Presence on a lattice of any step, at any width

`presence` of `T01_01_Foundation.lean` is the instance `h = S/2`, `S ≥ 1/2`. Here `S > 0` and `h > 0` are
free: the lattice trace counts `S√π/h` up to `(S√π/h) ε_S(h)`, with
`ε_S(h) = Σ_{k≠0} e^{−π²k²S²/h² + π|k|/h}`. No `sorry`, no `axiom`.
-/

open Complex Topimatic

noncomputable section

namespace Topimatic.PresenceLattice

/-- The dual terms bounding the lattice trace. -/
def dualBound (S h : ℝ) (k : ℤ) : ℝ :=
  if k = 0 then 0
  else Real.exp (-(Real.pi ^ 2 * (k : ℝ) ^ 2 * S ^ 2 / h ^ 2) + Real.pi * |(k : ℝ)| / h)

/-- `ε_S(h)`. -/
def eps (S h : ℝ) : ℝ := ∑' k : ℤ, dualBound S h k

lemma dualBound_nonneg (S h : ℝ) (k : ℤ) : 0 ≤ dualBound S h k := by
  unfold dualBound; split_ifs
  · exact le_rfl
  · exact (Real.exp_pos _).le

/-- The dual terms are summable: a Gaussian beats a linear exponent. -/
lemma summable_dualBound (S h : ℝ) (hS : 0 < S) (hh : 0 < h) : Summable (dualBound S h) := by
  set c : ℝ := Real.pi ^ 2 * S ^ 2 / h ^ 2 with hc
  have hc0 : 0 < c := by positivity
  set d : ℝ := Real.pi / h + 1 with hd
  set K : ℝ := Real.exp (d ^ 2 / (4 * c)) with hK
  have hgeo : Summable (fun n : ℕ => K * Real.exp (-1) ^ n) :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by norm_num))).mul_left K
  have hbound : ∀ k : ℤ, dualBound S h k ≤ K * Real.exp (-1) ^ k.natAbs := by
    intro k
    unfold dualBound
    split_ifs with hk
    · positivity
    · set m : ℝ := (k.natAbs : ℝ) with hm
      have habs : |(k : ℝ)| = m := by simp only [hm, Nat.cast_natAbs, Int.cast_abs]
      have hk2 : (k : ℝ) ^ 2 = m ^ 2 := by rw [← habs, sq_abs]
      rw [habs, hk2, hK, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
      have e1 : Real.pi ^ 2 * m ^ 2 * S ^ 2 / h ^ 2 = c * m ^ 2 := by rw [hc]; ring
      have e2 : Real.pi * m / h = (d - 1) * m := by rw [hd]; ring
      rw [e1, e2]
      have key : 0 ≤ c * (m - d / (2 * c)) ^ 2 := by positivity
      have e3 : c * (m - d / (2 * c)) ^ 2 = c * m ^ 2 - d * m + d ^ 2 / (4 * c) := by
        field_simp; ring
      rw [e3] at key
      linarith
  have hs : Summable (fun k : ℤ => K * Real.exp (-1) ^ k.natAbs) := by
    apply Summable.of_nat_of_neg
    · simpa using hgeo
    · simpa using hgeo
  exact Summable.of_nonneg_of_le (dualBound_nonneg S h) hbound hs

/-- **Presence at any width and any step.** -/
theorem presence_free (S a h : ℝ) (hS : 0 < S) (hh : 0 < h) (z : ℂ) (hz : |z.im| < 1 / 2) :
    ‖latticeTrace S a h z - ((S * Real.sqrt Real.pi / h : ℝ) : ℂ)‖
      ≤ (S * Real.sqrt Real.pi / h) * eps S h := by
  have hS' : (S : ℂ) ≠ 0 := by exact_mod_cast hS.ne'
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hsq : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  set w : ℂ := z - a with hw
  have hwim : |w.im| < 1 / 2 := by simpa [hw] using hz
  set A : ℂ := ((h ^ 2 / (Real.pi * S ^ 2) : ℝ) : ℂ) with hA
  set B : ℂ := w * h / ((Real.pi : ℂ) * (S : ℂ) ^ 2) with hB
  have hA0 : 0 < h ^ 2 / (Real.pi * S ^ 2) := by have := Real.pi_pos; positivity
  have hApos : 0 < A.re := by rw [hA, Complex.ofReal_re]; exact hA0
  have hterm : ∀ n : ℤ, Complex.exp (-((z - (a + n * h)) ^ 2) / (S : ℂ) ^ 2)
      = Complex.exp (-(w ^ 2) / (S : ℂ) ^ 2)
        * Complex.exp (-(Real.pi : ℂ) * A * (n : ℂ) ^ 2 + 2 * (Real.pi : ℂ) * B * n) := by
    intro n
    rw [← Complex.exp_add]
    congr 1
    rw [hA, hB, hw]
    push_cast
    field_simp
    ring
  have hlat : latticeTrace S a h z
      = Complex.exp (-(w ^ 2) / (S : ℂ) ^ 2)
        * (1 / A ^ (1 / 2 : ℂ) * ∑' k : ℤ, Complex.exp (-(Real.pi : ℂ) / A * (k + I * B) ^ 2)) := by
    unfold latticeTrace
    simp_rw [hterm]
    rw [tsum_mul_left, Complex.tsum_exp_neg_quadratic hApos B]
  have hAhalf : 1 / A ^ (1 / 2 : ℂ) = ((S * Real.sqrt Real.pi / h : ℝ) : ℂ) := by
    have h1 : A ^ (1 / 2 : ℂ) = ((h / (S * Real.sqrt Real.pi) : ℝ) : ℂ) := by
      rw [hA, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cpow hA0.le, ← Real.sqrt_eq_rpow]
      congr 1
      rw [show h ^ 2 / (Real.pi * S ^ 2) = (h / (S * Real.sqrt Real.pi)) ^ 2 by
        rw [div_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le]; ring]
      exact Real.sqrt_sq (by positivity)
    rw [h1]
    have hq : (Real.sqrt Real.pi : ℂ) ≠ 0 := by exact_mod_cast hsq.ne'
    push_cast
    field_simp
  set E : ℤ → ℂ := fun k => Complex.exp (-((Real.pi : ℂ) ^ 2 * (k : ℂ) ^ 2 * (S : ℂ) ^ 2 / (h : ℂ) ^ 2)
      - 2 * (Real.pi : ℂ) * I * k * w / (h : ℂ)) with hE
  have hdual : ∀ k : ℤ, Complex.exp (-(w ^ 2) / (S : ℂ) ^ 2)
      * Complex.exp (-(Real.pi : ℂ) / A * (k + I * B) ^ 2) = E k := by
    intro k
    simp only [hE]
    rw [← Complex.exp_add]
    congr 1
    have hIB : ((k : ℂ) + I * B) ^ 2 = (k : ℂ) ^ 2 + 2 * I * k * B - B ^ 2 := by
      linear_combination B ^ 2 * Complex.I_sq
    rw [hIB, hA, hB]
    push_cast
    field_simp
    ring
  have hlat' : latticeTrace S a h z = ((S * Real.sqrt Real.pi / h : ℝ) : ℂ) * ∑' k : ℤ, E k := by
    rw [hlat, hAhalf, mul_left_comm, ← tsum_mul_left]
    congr 1
    simp_rw [hdual]
  set Fk : ℤ → ℂ := fun k => if k = 0 then 0 else E k with hFk
  have hFb : ∀ k, ‖Fk k‖ ≤ dualBound S h k := by
    intro k
    simp only [hFk, dualBound]
    split_ifs with hk
    · simp
    · simp only [hE]
      rw [Complex.norm_exp, Real.exp_le_exp]
      have hre : (-((Real.pi : ℂ) ^ 2 * (k : ℂ) ^ 2 * (S : ℂ) ^ 2 / (h : ℂ) ^ 2)
          - 2 * (Real.pi : ℂ) * I * k * w / (h : ℂ)).re
          = -(Real.pi ^ 2 * (k : ℝ) ^ 2 * S ^ 2 / h ^ 2) + 2 * Real.pi * k * w.im / h := by
        have e : -((Real.pi : ℂ) ^ 2 * (k : ℂ) ^ 2 * (S : ℂ) ^ 2 / (h : ℂ) ^ 2)
            - 2 * (Real.pi : ℂ) * I * k * w / (h : ℂ)
            = ((-(Real.pi ^ 2 * (k : ℝ) ^ 2 * S ^ 2 / h ^ 2) : ℝ) : ℂ)
              + ((-(2 * Real.pi * k / h)) : ℝ) * (I * w) := by
          push_cast; ring
        rw [e, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul]
        simp only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub]
        ring
      rw [hre]
      have hkw : 2 * Real.pi * k * w.im / h ≤ Real.pi * |(k : ℝ)| / h := by
        rw [div_le_div_iff_of_pos_right hh]
        have h1 : (k : ℝ) * w.im ≤ |(k : ℝ)| * (1 / 2) := by
          have : |(k : ℝ) * w.im| ≤ |(k : ℝ)| * (1 / 2) := by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left hwim.le (abs_nonneg _)
          exact (le_abs_self _).trans this
        nlinarith [Real.pi_pos]
      linarith
  have hsumm := summable_dualBound S h hS hh
  have hFsum : Summable Fk := Summable.of_norm_bounded hsumm hFb
  have hE0 : E 0 = 1 := by simp [hE]
  have hEF : ∀ k, E k = Fk k + (if k = 0 then 1 else 0) := by
    intro k
    simp only [hFk]
    split_ifs with hk
    · rw [hk, hE0]; ring
    · ring
  have htsumE : ∑' k : ℤ, E k = ∑' k : ℤ, Fk k + 1 := by
    simp_rw [hEF]
    rw [Summable.tsum_add hFsum (summable_of_ne_finset_zero (s := {0}) (fun k hk => by
      simp only [Finset.mem_singleton] at hk; simp [hk])), tsum_ite_eq]
  rw [hlat', htsumE, mul_add, mul_one, add_sub_cancel_right, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (by positivity)]
  exact mul_le_mul_of_nonneg_left (tsum_of_norm_bounded hsumm.hasSum hFb) (by positivity)

end Topimatic.PresenceLattice

