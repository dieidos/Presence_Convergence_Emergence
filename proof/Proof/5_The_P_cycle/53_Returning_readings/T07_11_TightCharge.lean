/- Principal attachment: T7; location: Proof.
Used by the 33 anchors: none (outside the closure of the 33 anchors).
Role: support of T7, attached to its link of the schema path; not a proved step of the path. -/
import Proof.«5_The_P_cycle».«53_Returning_readings».T07_07_TightRotation
import Proof.«7_The_E_cycle».«71_Presence».T13_05_TightMoments
import Proof.«5_The_P_cycle».«51_Barrier_for_upper_bounds».T04_01_PropositionN

/-! The charge of a tight block: (G1) for any number of terms, all signs, by the moment lemma.

`Proof/5_The_P_cycle/53_Returning_readings/T07_07_TightRotation.lean` shows that the prime form equals `smoothForm − Charge + Blessed`
(`quad_eq`) and that positivity follows from a charge ratio `charge S c v θ ≤ ρ·geoNorm S c v`
(`quad_ge_ratio`); that ratio is proved there for one and two terms only. Here, for a block
whose centers lie in a window of radius `r`:

* `norm_eq_form`, `charge_eq_form`: the norm and the charge are the expanded Gaussian kernel
  of `TightMoments`, at the nodes `α_i = (c_i − c₀)/(S√2)`;
* `tight_charge_le`: `charge S c v θ ≤ d!·exp(2|θ|·S√2·λ + λ²)·geoNorm S c v`, with
  `λ = 1 + 2d·r/(S√2)` (`lam`), for all signs and any number `d` of terms;
* `summable_prime_pow`, `tsum_prime_pow_le`: the prime series supports the weight `k^p`;
* `quad_ge_tight`: `smoothForm − (S/√π)·d!·exp(5λ²)·primeB(S/√2)·geoNorm ≤ quad (primeMatrix S c) v`.

The constant is not optimal (the expected value for coinciding centers is `1 + 2u²` for two
terms). It depends on the block radius relative to
the width. -/

noncomputable section

open Matrix Topimatic

namespace Topimatic.TightCharge

open ConePinch ApproxPinchZeta EmergenceReturn RigidityFull XorTight TightMoments

variable {n : Type*} [Fintype n]

/-- The moment growth parameter of a block of radius `r` at width `S`. -/
def lam (S r : ℝ) (d : ℕ) : ℝ := 1 + 2 * (d : ℝ) * (r / (S * Real.sqrt 2))

lemma sigma_sq (S : ℝ) : (S * Real.sqrt 2) ^ 2 = 2 * S ^ 2 := by
  rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring

omit [Fintype n] in
/-- The Gram matrix of the Gaussians, factored at the nodes `α_i = (c_i − c₀)/(S√2)`. -/
lemma geo_factor {S : ℝ} (hS : 0 < S) (c : n → ℝ) (c₀ : ℝ) (i j : n) :
    geo S c i j
      = Real.exp (-((c i - c₀) / (S * Real.sqrt 2)) ^ 2 / 2)
        * Real.exp (-((c j - c₀) / (S * Real.sqrt 2)) ^ 2 / 2)
        * Real.exp ((c i - c₀) / (S * Real.sqrt 2) * ((c j - c₀) / (S * Real.sqrt 2))) := by
  have hσ := sigma_sq S
  have hS2 : (S ^ 2 : ℝ) ≠ 0 := by positivity
  have h1 : ∀ a : ℝ, (a / (S * Real.sqrt 2)) ^ 2 = a ^ 2 / (2 * S ^ 2) := fun a => by
    rw [div_pow, hσ]
  have h2 : (c i - c₀) / (S * Real.sqrt 2) * ((c j - c₀) / (S * Real.sqrt 2))
      = (c i - c₀) * (c j - c₀) / (2 * S ^ 2) := by
    rw [div_mul_div_comm, ← sq, hσ]
  unfold geo
  rw [← Real.exp_add, ← Real.exp_add, h1, h1, h2]
  congr 1
  field_simp
  ring

/-- The weights at the nodes. -/
def weights (S : ℝ) (c v : n → ℝ) (c₀ : ℝ) : n → ℝ :=
  fun i => v i * Real.exp (-((c i - c₀) / (S * Real.sqrt 2)) ^ 2 / 2)

/-- The nodes. -/
def nodes (S : ℝ) (c : n → ℝ) (c₀ : ℝ) : n → ℝ := fun i => (c i - c₀) / (S * Real.sqrt 2)

lemma norm_eq_form {S : ℝ} (hS : 0 < S) (c v : n → ℝ) (c₀ : ℝ) :
    geoNorm S c v = form (weights S c v c₀) (nodes S c c₀) := by
  unfold geoNorm form weights nodes
  rw [qf_expand]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [geo_factor hS c c₀ i j]
  ring

lemma charge_eq_form {S : ℝ} (hS : 0 < S) (c v : n → ℝ) (c₀ θ : ℝ) :
    charge S c v θ
      = form (fun i => weights S c v c₀ i
          * Real.cos (θ * c₀ + θ * (S * Real.sqrt 2) * nodes S c c₀ i)) (nodes S c c₀) := by
  have hσ0 : S * Real.sqrt 2 ≠ 0 := by positivity
  have hang : ∀ i, θ * c₀ + θ * (S * Real.sqrt 2) * nodes S c c₀ i = θ * c i := by
    intro i
    unfold nodes
    field_simp
    ring
  unfold charge form
  rw [qf_expand]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [hang]
  rw [geo_factor hS c c₀ i j]
  unfold cosv weights nodes
  ring

/-- **The charge of a tight block is dominated by its norm**, all signs, any number of terms. -/
theorem tight_charge_le {S r : ℝ} (hS : 0 < S) (hr : 0 ≤ r) (c v : n → ℝ) (c₀ : ℝ)
    (hc : ∀ i, |c i - c₀| ≤ r) (θ : ℝ) :
    charge S c v θ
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
  rw [charge_eq_form hS c v c₀ θ, norm_eq_form hS c v c₀]
  exact twisted_form_le (weights S c v c₀) (nodes S c c₀) (div_nonneg hr hσ.le) hR (θ * c₀)
    (θ * (S * Real.sqrt 2))

/-! ### The prime series supports a polynomial weight -/

/-- A prime term weighted by `k^p` is dominated by the term of width `S/√2`. -/
lemma primeTerm_pow_le {S p : ℝ} (hS : 0 < S) (k : ℕ) :
    primeTerm S 0 k * Real.exp (p * Real.log k)
      ≤ Real.exp (2 * p ^ 2 / S ^ 2) * primeTerm (S / Real.sqrt 2) 0 k := by
  have hS2 : (0 : ℝ) < S ^ 2 := by positivity
  have hsq : (S / Real.sqrt 2) ^ 2 = S ^ 2 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
  set L : ℝ := Real.log k with hL
  have h0 : 0 ≤ ArithmeticFunction.vonMangoldt k / Real.sqrt k :=
    div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _)
  have hexp : Real.exp (-(S ^ 2 * L ^ 2) / 4) * Real.exp (p * L)
      ≤ Real.exp (2 * p ^ 2 / S ^ 2) * Real.exp (-((S / Real.sqrt 2) ^ 2 * L ^ 2) / 4) := by
    rw [← Real.exp_add, ← Real.exp_add, hsq]
    refine Real.exp_le_exp.mpr ?_
    have key : p * L ≤ S ^ 2 * L ^ 2 / 8 + 2 * p ^ 2 / S ^ 2 := by
      have h := sq_nonneg (S ^ 2 * L - 4 * p)
      rw [div_add_div _ _ (by norm_num) hS2.ne', le_div_iff₀ (by positivity)]
      nlinarith
    linarith
  unfold primeTerm
  simp only [zero_mul, Real.cos_zero, mul_one]
  calc ArithmeticFunction.vonMangoldt k / Real.sqrt k * Real.exp (-(S ^ 2 * L ^ 2) / 4)
        * Real.exp (p * L)
      = ArithmeticFunction.vonMangoldt k / Real.sqrt k
        * (Real.exp (-(S ^ 2 * L ^ 2) / 4) * Real.exp (p * L)) := by ring
    _ ≤ ArithmeticFunction.vonMangoldt k / Real.sqrt k
        * (Real.exp (2 * p ^ 2 / S ^ 2) * Real.exp (-((S / Real.sqrt 2) ^ 2 * L ^ 2) / 4)) :=
        mul_le_mul_of_nonneg_left hexp h0
    _ = _ := by ring

lemma summable_prime_pow {S : ℝ} (hS : 0 < S) (p : ℝ) :
    Summable (fun k : ℕ => primeTerm S 0 k * Real.exp (p * Real.log k)) := by
  have hS' : 0 < S / Real.sqrt 2 := by positivity
  refine Summable.of_nonneg_of_le
    (fun k => mul_nonneg (primeTerm_zero_nonneg S k) (Real.exp_pos _).le)
    (fun k => primeTerm_pow_le hS k) ((summable_primeTerm_zero hS').mul_left _)

lemma tsum_prime_pow_le {S : ℝ} (hS : 0 < S) (p : ℝ) :
    ∑' k : ℕ, primeTerm S 0 k * Real.exp (p * Real.log k)
      ≤ Real.exp (2 * p ^ 2 / S ^ 2) * primeB (S / Real.sqrt 2) := by
  have hS' : 0 < S / Real.sqrt 2 := by positivity
  have h := Summable.tsum_le_tsum (fun k => primeTerm_pow_le (p := p) hS k)
    (summable_prime_pow hS p) ((summable_primeTerm_zero hS').mul_left _)
  rw [tsum_mul_left] at h
  exact h

/-! ### The form of a tight block -/

/-- The charge ratio of the `k`-th term, for a block of radius `r`. -/
def rho (S r : ℝ) (d : ℕ) (k : ℕ) : ℝ :=
  (d.factorial : ℝ) * Real.exp (lam S r d ^ 2)
    * Real.exp (S * Real.sqrt 2 * lam S r d * Real.log k)

lemma lam_nonneg {S r : ℝ} (hS : 0 < S) (hr : 0 ≤ r) (d : ℕ) : 0 ≤ lam S r d := by
  unfold lam
  have h : 0 ≤ r / (S * Real.sqrt 2) := div_nonneg hr (by positivity)
  have h2 : 0 ≤ 2 * (d : ℝ) * (r / (S * Real.sqrt 2)) := by positivity
  linarith

/-- **The form of a tight block, bounded below by the smooth part**: `(G1)` plugged into the
rotation. -/
theorem quad_ge_tight {S r : ℝ} (hS : 0 < S) (hr : 0 ≤ r) (c v : n → ℝ) (c₀ : ℝ)
    (hc : ∀ i, |c i - c₀| ≤ r) :
    smoothForm S c v
        - S / Real.sqrt Real.pi
          * (((Fintype.card n).factorial : ℝ) * Real.exp (5 * lam S r (Fintype.card n) ^ 2)
              * primeB (S / Real.sqrt 2))
          * geoNorm S c v
      ≤ quad (primeMatrix S c) v := by
  have hl0 : 0 ≤ lam S r (Fintype.card n) := lam_nonneg hS hr _
  have hσ : 0 < S * Real.sqrt 2 := by positivity
  have hN := geoNorm_nonneg hS c v
  -- the charge ratio at angle log k / 2
  have hρ : ∀ k : ℕ, charge S c v (Real.log k / 2)
      ≤ rho S r (Fintype.card n) k * geoNorm S c v := by
    intro k
    have h := tight_charge_le hS hr c v c₀ hc (Real.log k / 2)
    have hlog : 0 ≤ Real.log (k : ℝ) := Real.log_natCast_nonneg k
    have habs : |Real.log k / 2 * (S * Real.sqrt 2)| = Real.log k / 2 * (S * Real.sqrt 2) :=
      abs_of_nonneg (by positivity)
    rw [habs] at h
    have hE : Real.exp (lam S r (Fintype.card n) ^ 2)
          * Real.exp (S * Real.sqrt 2 * lam S r (Fintype.card n) * Real.log k)
        = Real.exp (2 * (Real.log k / 2 * (S * Real.sqrt 2)) * lam S r (Fintype.card n)
          + lam S r (Fintype.card n) ^ 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    unfold rho
    rw [mul_assoc ((Fintype.card n).factorial : ℝ), hE]
    exact h
  have hsum : Summable (fun k : ℕ => primeTerm S 0 k * rho S r (Fintype.card n) k) := by
    have := (summable_prime_pow hS (S * Real.sqrt 2 * lam S r (Fintype.card n))).mul_left
      (((Fintype.card n).factorial : ℝ) * Real.exp (lam S r (Fintype.card n) ^ 2))
    refine this.congr fun k => ?_
    unfold rho
    ring
  have hq := quad_ge_ratio hS c v (rho S r (Fintype.card n)) hsum hρ
  refine le_trans ?_ hq
  -- the sum of the ratios
  have htsum : ∑' k : ℕ, primeTerm S 0 k * rho S r (Fintype.card n) k
      ≤ ((Fintype.card n).factorial : ℝ) * Real.exp (5 * lam S r (Fintype.card n) ^ 2)
        * primeB (S / Real.sqrt 2) := by
    have e1 : (fun k : ℕ => primeTerm S 0 k * rho S r (Fintype.card n) k)
        = fun k : ℕ => ((Fintype.card n).factorial : ℝ)
          * Real.exp (lam S r (Fintype.card n) ^ 2)
          * (primeTerm S 0 k
            * Real.exp (S * Real.sqrt 2 * lam S r (Fintype.card n) * Real.log k)) := by
      funext k
      unfold rho
      ring
    rw [e1, tsum_mul_left]
    have h := tsum_prime_pow_le hS (S * Real.sqrt 2 * lam S r (Fintype.card n))
    have e2 : 2 * (S * Real.sqrt 2 * lam S r (Fintype.card n)) ^ 2 / S ^ 2
        = 4 * lam S r (Fintype.card n) ^ 2 := by
      rw [mul_pow, sigma_sq]
      field_simp
      ring
    rw [e2] at h
    have hcoef : (0 : ℝ) ≤ ((Fintype.card n).factorial : ℝ)
        * Real.exp (lam S r (Fintype.card n) ^ 2) := by positivity
    have hexp5 : Real.exp (lam S r (Fintype.card n) ^ 2)
        * Real.exp (4 * lam S r (Fintype.card n) ^ 2)
        = Real.exp (5 * lam S r (Fintype.card n) ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    calc ((Fintype.card n).factorial : ℝ) * Real.exp (lam S r (Fintype.card n) ^ 2)
          * ∑' k : ℕ, primeTerm S 0 k
            * Real.exp (S * Real.sqrt 2 * lam S r (Fintype.card n) * Real.log k)
        ≤ ((Fintype.card n).factorial : ℝ) * Real.exp (lam S r (Fintype.card n) ^ 2)
          * (Real.exp (4 * lam S r (Fintype.card n) ^ 2) * primeB (S / Real.sqrt 2)) :=
          mul_le_mul_of_nonneg_left h hcoef
      _ = ((Fintype.card n).factorial : ℝ) * Real.exp (5 * lam S r (Fintype.card n) ^ 2)
          * primeB (S / Real.sqrt 2) := by
          rw [← hexp5]; ring
  have hcoef2 : 0 ≤ S / Real.sqrt Real.pi := by positivity
  have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htsum hcoef2) hN
  linarith

end Topimatic.TightCharge

