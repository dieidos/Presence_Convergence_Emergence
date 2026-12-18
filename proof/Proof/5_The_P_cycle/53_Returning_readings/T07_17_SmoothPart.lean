/- Principal attachment: T7; location: Proof.
Used by the 33 anchors: none (outside the closure of the 33 anchors).
Role: support of T7, attached to its link of the schema path; not a proved step of the path. -/
import Proof.«5_The_P_cycle».«53_Returning_readings».T07_13_ArchTight
import Proof.«2_Emergence».T16_29_PoleForm

/-! The smooth part of a tight block, and the prime form on that block: `n` tight terms, all signs,
through the primes alone.

Serves T7 (the smoothed density through the primes is nonnegative) and T10 (the pivot of each new term),
extended from two terms to `n` tight terms, above some height. No new equivalence: a right-hand
side on a domain.

* `tight_blessed_le`: the blessed part of a tight block is dominated by its norm (like the charge);
* `pole_form`: the pole part is `2·e^{1/(4S²)}·(X² − Y²)`, where `X` and `Y` are the rotated
  combination taken at the point `0` (real: no complex version);
* `pole_tight`: `|poles| ≤ poleCoef·norm`;
* `smooth_ge`: `(archCoef − poleCoef − (S/2√π)·log π)·norm ≤ smooth part`;
* `tight_form_ge`: `(archCoef − poleCoef − (S/2√π)·log π − (S/√π)·d!·e^{5λ²}·primeB(S/√2))·norm
  ≤ quad (primeMatrix S c) v`, for every block of radius `r₀` around `c₀`, all signs;
* `xor_tight`: if this coefficient is nonnegative, `0 ≤ quad (primeMatrix S c) v`.

No hypothesis on the zeros. The constants are not optimised: `archCoef` grows like
`(S/2√π)·log(c₀/2)`, the three other terms do not depend on the height (or decrease). -/

noncomputable section

open Matrix Topimatic MeasureTheory

namespace Topimatic.SmoothPart

open ConePinch ApproxPinchZeta TranslateCombination ClauseC XorTight TightMoments TightCharge ArchTight
open EmergenceReturn RigidityFull

variable {n : Type*} [Fintype n]

/-! ### The blessed part of a tight block -/

lemma blessed_eq_form {S : ℝ} (hS : 0 < S) (c v : n → ℝ) (c₀ θ : ℝ) :
    blessed S c v θ
      = form (fun i => weights S c v c₀ i
          * Real.cos (θ * c₀ - Real.pi / 2 + θ * (S * Real.sqrt 2) * nodes S c c₀ i))
          (nodes S c c₀) := by
  have hσ0 : S * Real.sqrt 2 ≠ 0 := by positivity
  have hang : ∀ i, Real.cos (θ * c₀ - Real.pi / 2 + θ * (S * Real.sqrt 2) * nodes S c c₀ i)
      = Real.sin (θ * c i) := by
    intro i
    have e : θ * c₀ - Real.pi / 2 + θ * (S * Real.sqrt 2) * nodes S c c₀ i
        = θ * c i - Real.pi / 2 := by
      unfold nodes
      field_simp
      ring
    rw [e, Real.cos_sub_pi_div_two]
  unfold blessed form
  rw [qf_expand]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [hang]
  rw [geo_factor hS c c₀ i j]
  unfold sinv weights nodes
  ring

/-- **The blessed part of a tight block is dominated by its norm.** -/
theorem tight_blessed_le {S r : ℝ} (hS : 0 < S) (hr : 0 ≤ r) (c v : n → ℝ) (c₀ : ℝ)
    (hc : ∀ i, |c i - c₀| ≤ r) (θ : ℝ) :
    blessed S c v θ
      ≤ ((Fintype.card n).factorial : ℝ)
        * Real.exp (2 * |θ * (S * Real.sqrt 2)| * lam S r (Fintype.card n)
          + lam S r (Fintype.card n) ^ 2)
        * geoNorm S c v := by
  have hσ : 0 < S * Real.sqrt 2 := by positivity
  have hR : ∀ i, |nodes S c c₀ i| ≤ r / (S * Real.sqrt 2) := by
    intro i
    unfold nodes
    rw [abs_div, abs_of_pos hσ]
    exact div_le_div_of_nonneg_right (hc i) hσ.le
  rw [blessed_eq_form hS c v c₀ θ, norm_eq_form hS c v c₀]
  exact twisted_form_le (weights S c v c₀) (nodes S c c₀) (div_nonneg hr hσ.le) hR
    (θ * c₀ - Real.pi / 2) (θ * (S * Real.sqrt 2))

/-! ### The poles -/

/-- **The pole part, in real terms.** -/
theorem pole_form {S : ℝ} (hS : 0 < S) (c v : n → ℝ) :
    ∑ i, ∑ j, v i * v j * geo S c i j * poleTerm S ((c i + c j) / 2)
      = 2 * Real.exp (1 / (4 * S ^ 2))
        * (GG S c (cosv c v (1 / (2 * S ^ 2))) 0 ^ 2 - GG S c (sinv c v (1 / (2 * S ^ 2))) 0 ^ 2) := by
  have hS2 : (S ^ 2 : ℝ) ≠ 0 := by positivity
  unfold GG
  have hX : (∑ i, cosv c v (1 / (2 * S ^ 2)) i * tr S (c i) 0) ^ 2
      = ∑ i, ∑ j, cosv c v (1 / (2 * S ^ 2)) i * tr S (c i) 0
        * (cosv c v (1 / (2 * S ^ 2)) j * tr S (c j) 0) := by
    rw [sq, Finset.sum_mul_sum]
  have hY : (∑ i, sinv c v (1 / (2 * S ^ 2)) i * tr S (c i) 0) ^ 2
      = ∑ i, ∑ j, sinv c v (1 / (2 * S ^ 2)) i * tr S (c i) 0
        * (sinv c v (1 / (2 * S ^ 2)) j * tr S (c j) 0) := by
    rw [sq, Finset.sum_mul_sum]
  rw [hX, hY, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [PoleForm.poleTerm_eq]
  have hcos : Real.cos ((c i + c j) / 2 / S ^ 2)
      = Real.cos (1 / (2 * S ^ 2) * c i) * Real.cos (1 / (2 * S ^ 2) * c j)
        - Real.sin (1 / (2 * S ^ 2) * c i) * Real.sin (1 / (2 * S ^ 2) * c j) := by
    rw [← Real.cos_add]
    congr 1
    field_simp
  have hexp : geo S c i j * Real.exp ((1 / 4 - ((c i + c j) / 2) ^ 2) / S ^ 2)
      = Real.exp (1 / (4 * S ^ 2)) * (tr S (c i) 0 * tr S (c j) 0) := by
    unfold geo tr
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    field_simp
    ring
  rw [hcos]
  unfold cosv sinv
  calc v i * v j * geo S c i j
        * (2 * (Real.exp ((1 / 4 - ((c i + c j) / 2) ^ 2) / S ^ 2)
          * (Real.cos (1 / (2 * S ^ 2) * c i) * Real.cos (1 / (2 * S ^ 2) * c j)
            - Real.sin (1 / (2 * S ^ 2) * c i) * Real.sin (1 / (2 * S ^ 2) * c j))))
      = 2 * (geo S c i j * Real.exp ((1 / 4 - ((c i + c j) / 2) ^ 2) / S ^ 2))
        * (v i * v j * (Real.cos (1 / (2 * S ^ 2) * c i) * Real.cos (1 / (2 * S ^ 2) * c j)
            - Real.sin (1 / (2 * S ^ 2) * c i) * Real.sin (1 / (2 * S ^ 2) * c j))) := by ring
    _ = _ := by rw [hexp]; ring

/-- The pole coefficient for a block of radius `r₀` around `c₀`. -/
def poleCoef (S r₀ c₀ : ℝ) (d : ℕ) : ℝ :=
  4 * Real.exp (1 / (4 * S ^ 2))
    * (Real.exp (-((0 - c₀) / S) ^ 2)
      * ((d.factorial : ℝ)
        * Real.exp (lam S r₀ d ^ 2 + 2 * |Real.sqrt 2 * ((0 - c₀) / S)| * lam S r₀ d)))
    * ((d.factorial : ℝ)
      * Real.exp (2 * |1 / (2 * S ^ 2) * (S * Real.sqrt 2)| * lam S r₀ d + lam S r₀ d ^ 2))

/-- **The poles of a tight block.** -/
theorem pole_tight {S r₀ : ℝ} (hS : 0 < S) (hr₀ : 0 ≤ r₀) (c v : n → ℝ) (c₀ : ℝ)
    (hc : ∀ i, |c i - c₀| ≤ r₀) :
    |∑ i, ∑ j, v i * v j * geo S c i j * poleTerm S ((c i + c j) / 2)|
      ≤ poleCoef S r₀ c₀ (Fintype.card n) * geoNorm S c v := by
  rw [pole_form hS c v]
  set X : ℝ := GG S c (cosv c v (1 / (2 * S ^ 2))) 0 with hX
  set Y : ℝ := GG S c (sinv c v (1 / (2 * S ^ 2))) 0 with hY
  set E : ℝ := Real.exp (-((0 - c₀) / S) ^ 2)
      * (((Fintype.card n).factorial : ℝ)
        * Real.exp (lam S r₀ (Fintype.card n) ^ 2
          + 2 * |Real.sqrt 2 * ((0 - c₀) / S)| * lam S r₀ (Fintype.card n))) with hE
  set K : ℝ := ((Fintype.card n).factorial : ℝ)
      * Real.exp (2 * |1 / (2 * S ^ 2) * (S * Real.sqrt 2)| * lam S r₀ (Fintype.card n)
        + lam S r₀ (Fintype.card n) ^ 2) with hK
  have hE0 : 0 ≤ E := by positivity
  have hN := geoNorm_nonneg hS c v
  have hXs : X ^ 2 ≤ E * (K * geoNorm S c v) := by
    have h1 := GG_point_sq_le hS hr₀ c (cosv c v (1 / (2 * S ^ 2))) c₀ hc 0
    have h2 : geoNorm S c (cosv c v (1 / (2 * S ^ 2))) ≤ K * geoNorm S c v :=
      tight_charge_le hS hr₀ c v c₀ hc (1 / (2 * S ^ 2))
    calc X ^ 2 ≤ E * geoNorm S c (cosv c v (1 / (2 * S ^ 2))) := by
          rw [hE]; linarith [h1]
      _ ≤ E * (K * geoNorm S c v) := mul_le_mul_of_nonneg_left h2 hE0
  have hYs : Y ^ 2 ≤ E * (K * geoNorm S c v) := by
    have h1 := GG_point_sq_le hS hr₀ c (sinv c v (1 / (2 * S ^ 2))) c₀ hc 0
    have h2 : geoNorm S c (sinv c v (1 / (2 * S ^ 2))) ≤ K * geoNorm S c v :=
      tight_blessed_le hS hr₀ c v c₀ hc (1 / (2 * S ^ 2))
    calc Y ^ 2 ≤ E * geoNorm S c (sinv c v (1 / (2 * S ^ 2))) := by
          rw [hE]; linarith [h1]
      _ ≤ E * (K * geoNorm S c v) := mul_le_mul_of_nonneg_left h2 hE0
  have hexp0 : 0 < Real.exp (1 / (4 * S ^ 2)) := Real.exp_pos _
  have habs : |X ^ 2 - Y ^ 2| ≤ 2 * (E * (K * geoNorm S c v)) := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg X, sq_nonneg Y]
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.exp (1 / (4 * S ^ 2)))]
  calc 2 * Real.exp (1 / (4 * S ^ 2)) * |X ^ 2 - Y ^ 2|
      ≤ 2 * Real.exp (1 / (4 * S ^ 2)) * (2 * (E * (K * geoNorm S c v))) :=
        mul_le_mul_of_nonneg_left habs (by positivity)
    _ = poleCoef S r₀ c₀ (Fintype.card n) * geoNorm S c v := by
        unfold poleCoef; rw [hE, hK]; ring

/-! ### The smooth part and the form -/

/-- The archimedean coefficient of a block of radius `r₀` around `c₀`, cut at `D'·S`. -/
def archCoef (S r₀ D' c₀ : ℝ) (d : ℕ) : ℝ :=
  1 / (2 * Real.pi)
    * ((Real.log ((c₀ - D' * S) / 2) - 1 / (c₀ - D' * S)) * (S * Real.sqrt Real.pi)
      - (Real.log ((c₀ - D' * S) / 2) - 1 / (c₀ - D' * S) + aPsi + 1)
        * ((d.factorial : ℝ)
          * Real.exp (lam S r₀ d ^ 2 - D' * (D' / 2 - 2 * Real.sqrt 2 * lam S r₀ d))
          * Real.sqrt (Real.pi / (1 / (2 * S ^ 2)))))

/-- **The smooth part of a tight block, bounded below by its norm.** -/
theorem smooth_ge {S r₀ D' : ℝ} (hS : 0 < S) (hr₀ : 0 ≤ r₀) (c v : n → ℝ) (c₀ : ℝ)
    (hc : ∀ i, |c i - c₀| ≤ r₀)
    (hD' : 4 * Real.sqrt 2 * lam S r₀ (Fintype.card n) ≤ D') (hh : 2 ≤ c₀ - D' * S) :
    (archCoef S r₀ D' c₀ (Fintype.card n) - poleCoef S r₀ c₀ (Fintype.card n)
        - S / (2 * Real.sqrt Real.pi) * Real.log Real.pi) * geoNorm S c v
      ≤ smoothForm S c v := by
  have harch := arch_tight hS hr₀ c v c₀ hc hD' hh
  have hpole := (abs_le.mp (pole_tight hS hr₀ c v c₀ hc)).1
  have hsplit : smoothForm S c v
      = ∑ i, ∑ j, v i * v j * geo S c i j * poleTerm S ((c i + c j) / 2)
        + ∑ i, ∑ j, v i * v j * Real.exp (-((c i - c j) / 2) ^ 2 / S ^ 2)
          * archTerm S ((c i + c j) / 2)
        - S / (2 * Real.sqrt Real.pi) * Real.log Real.pi * geoNorm S c v := by
    unfold smoothForm geoNorm OrderTwo.smoothPart
    rw [qf_expand, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold geo
    ring
  rw [hsplit]
  unfold archCoef
  linarith

/-- **The prime form on a tight block, all signs, with no hypothesis on the zeros.** -/
theorem tight_form_ge {S r₀ D' : ℝ} (hS : 0 < S) (hr₀ : 0 ≤ r₀) (c v : n → ℝ) (c₀ : ℝ)
    (hc : ∀ i, |c i - c₀| ≤ r₀)
    (hD' : 4 * Real.sqrt 2 * lam S r₀ (Fintype.card n) ≤ D') (hh : 2 ≤ c₀ - D' * S) :
    (archCoef S r₀ D' c₀ (Fintype.card n) - poleCoef S r₀ c₀ (Fintype.card n)
        - S / (2 * Real.sqrt Real.pi) * Real.log Real.pi
        - S / Real.sqrt Real.pi
          * (((Fintype.card n).factorial : ℝ) * Real.exp (5 * lam S r₀ (Fintype.card n) ^ 2)
            * primeB (S / Real.sqrt 2))) * geoNorm S c v
      ≤ quad (primeMatrix S c) v := by
  have h1 := smooth_ge hS hr₀ c v c₀ hc hD' hh
  have h2 := quad_ge_tight hS hr₀ c v c₀ hc
  linarith

/-- **XOR on a tight block**, as soon as the coefficient is nonnegative. -/
theorem xor_tight {S r₀ D' : ℝ} (hS : 0 < S) (hr₀ : 0 ≤ r₀) (c : n → ℝ) (c₀ : ℝ)
    (hc : ∀ i, |c i - c₀| ≤ r₀)
    (hD' : 4 * Real.sqrt 2 * lam S r₀ (Fintype.card n) ≤ D') (hh : 2 ≤ c₀ - D' * S)
    (hcoef : 0 ≤ archCoef S r₀ D' c₀ (Fintype.card n) - poleCoef S r₀ c₀ (Fintype.card n)
        - S / (2 * Real.sqrt Real.pi) * Real.log Real.pi
        - S / Real.sqrt Real.pi
          * (((Fintype.card n).factorial : ℝ) * Real.exp (5 * lam S r₀ (Fintype.card n) ^ 2)
            * primeB (S / Real.sqrt 2))) (v : n → ℝ) :
    0 ≤ quad (primeMatrix S c) v :=
  (mul_nonneg hcoef (geoNorm_nonneg hS c v)).trans (tight_form_ge hS hr₀ c v c₀ hc hD' hh)

end Topimatic.SmoothPart

