/- Principal attachment: T7; location: Proof.
Used by the 33 anchors: none (outside the closure of the 33 anchors).
Role: support of T7, attached to its link of the schema path; not a proved step of the path. -/
import Proof.«7_The_E_cycle».«71_Presence».T13_06_IntermediateCross
import Proof.«5_The_P_cycle».«53_Returning_readings».T07_11_TightCharge
import Proof.«5_The_P_cycle».«51_Barrier_for_upper_bounds».T04_01_PropositionN

/-! Two tight packets, far from each other: the norm and the charge of the whole block.

The block is indexed by `m ⊕ n`: centres `Sum.elim cx cy`, demand `Sum.elim x y`. The centres
`cx` lie in a window of radius `r` around `c₀`, the centres `cy` in a window of radius `r`
around `c₀'`. We write `δ = (c₀ − c₀')/(S√2)`.

* `cross`: the cross term `Σ_{i,j} a_i b_j e^{−((cx_i − cy_j)/2)²/S²}`;
* `norm_sum`, `charge_sum`: norm and charge of the block = packet + packet + 2·cross term;
* `cross_le`: `2·|cross a b| ≤ gapE·(dx!·N(a) + dy!·N(b))`, for ALL real vectors `a`, `b`
  (hence also for the rotated demands), with
  `gapE = exp(−δ²/2 + |δ|(λx + λy) + λx·λy)`; `cross_eps`: the same with
  `eps = gapE·(dx! + dy!)`;
* `norm_ge`, `norm_le`, `charge_two_le`, `Charge_two_le`: under a bound `ε` on the cross
  term, `(1 − ε)(N(x) + N(y)) ≤ geoNorm ≤ (1 + ε)(N(x) + N(y))` and
  `Charge ≤ (1 + ε)(Charge(x) + Charge(y))`;
* `Charge_tight_le`: the charge of the primes on a tight packet is dominated by its norm
  (a variant of `TightCharge.quad_ge_tight`, which did not export it; same proof).

No ζ for the norm and the cross term; the prime series enters only in `Charge`.
Attachment: T7 and T10 (tool), T13 (moments). No equivalence. -/

noncomputable section

open Matrix Topimatic

namespace Topimatic.IntermediateBlocks

open ConePinch ApproxPinchZeta EmergenceReturn RigidityFull XorTight TightMoments TightCharge

variable {m n : Type*} [Fintype m] [Fintype n]

/-! ### The cross term and the decompositions -/

/-- The cross term between two packets. -/
def cross (S : ℝ) (cx : m → ℝ) (cy : n → ℝ) (a : m → ℝ) (b : n → ℝ) : ℝ :=
  ∑ i, ∑ j, a i * b j * Real.exp (-((cx i - cy j) / 2) ^ 2 / S ^ 2)

/-- **The norm of the block**: the two packets, plus twice the cross term. -/
theorem norm_sum (S : ℝ) (cx : m → ℝ) (cy : n → ℝ) (a : m → ℝ) (b : n → ℝ) :
    geoNorm S (Sum.elim cx cy) (Sum.elim a b)
      = geoNorm S cx a + geoNorm S cy b + 2 * cross S cx cy a b := by
  have hsym : ∑ j, ∑ i, b j * a i * Real.exp (-((cy j - cx i) / 2) ^ 2 / S ^ 2)
      = cross S cx cy a b := by
    unfold cross
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [show ((cy j - cx i) / 2) ^ 2 = ((cx i - cy j) / 2) ^ 2 by ring]
    ring
  unfold geoNorm
  rw [qf_expand, qf_expand, qf_expand]
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, geo, Finset.sum_add_distrib]
  rw [hsym]
  unfold cross
  ring

omit [Fintype m] [Fintype n] in
lemma cosv_sum (cx : m → ℝ) (cy : n → ℝ) (x : m → ℝ) (y : n → ℝ) (θ : ℝ) :
    cosv (Sum.elim cx cy) (Sum.elim x y) θ = Sum.elim (cosv cx x θ) (cosv cy y θ) := by
  funext k
  cases k <;> rfl

omit [Fintype m] [Fintype n] in
lemma sinv_sum (cx : m → ℝ) (cy : n → ℝ) (x : m → ℝ) (y : n → ℝ) (θ : ℝ) :
    sinv (Sum.elim cx cy) (Sum.elim x y) θ = Sum.elim (sinv cx x θ) (sinv cy y θ) := by
  funext k
  cases k <;> rfl

/-- **The charge of the block**: the two packets, plus twice the cross term of the rotated
demands. -/
theorem charge_sum (S : ℝ) (cx : m → ℝ) (cy : n → ℝ) (x : m → ℝ) (y : n → ℝ) (θ : ℝ) :
    charge S (Sum.elim cx cy) (Sum.elim x y) θ
      = charge S cx x θ + charge S cy y θ + 2 * cross S cx cy (cosv cx x θ) (cosv cy y θ) := by
  have h := norm_sum S cx cy (cosv cx x θ) (cosv cy y θ)
  rw [← cosv_sum] at h
  exact h

/-! ### The cross term by moments -/

/-- The separation factor: `exp(−δ²/2 + |δ|(λx + λy) + λx·λy)`. -/
def gapE (S r : ℝ) (dx dy : ℕ) (δ : ℝ) : ℝ :=
  Real.exp (-δ ^ 2 / 2 + |δ| * (lam S r dx + lam S r dy) + lam S r dx * lam S r dy)

lemma expo_cross {S σ : ℝ} (hS : S ≠ 0) (hσ : σ ≠ 0) (hσ2 : σ ^ 2 = 2 * S ^ 2) (u v w : ℝ) :
    -((u - v + w) / 2) ^ 2 / S ^ 2
      = -(w / σ) ^ 2 / 2 + (-(u / σ) ^ 2 / 2 + -(w / σ) * (u / σ))
        + (-(v / σ) ^ 2 / 2 + w / σ * (v / σ)) + u / σ * (v / σ) := by
  have h : -(w / σ) ^ 2 / 2 + (-(u / σ) ^ 2 / 2 + -(w / σ) * (u / σ))
        + (-(v / σ) ^ 2 / 2 + w / σ * (v / σ)) + u / σ * (v / σ)
      = -(u - v + w) ^ 2 / (2 * σ ^ 2) := by
    field_simp
    ring
  rw [h, hσ2]
  field_simp

/-- The cross term, read at the nodes of the two packets: the kernel `e^{α_i β_j}` on tilted
weights. -/
theorem cross_eq {S : ℝ} (hS : 0 < S) (cx : m → ℝ) (cy : n → ℝ) (a : m → ℝ) (b : n → ℝ)
    (c₀ c₀' : ℝ) :
    cross S cx cy a b
      = Real.exp (-((c₀ - c₀') / (S * Real.sqrt 2)) ^ 2 / 2)
        * ∑ i, ∑ j,
          (weights S cx a c₀ i
              * Real.exp (-((c₀ - c₀') / (S * Real.sqrt 2)) * nodes S cx c₀ i))
            * (weights S cy b c₀' j
              * Real.exp ((c₀ - c₀') / (S * Real.sqrt 2) * nodes S cy c₀' j))
            * Real.exp (nodes S cx c₀ i * nodes S cy c₀' j) := by
  have hσ : S * Real.sqrt 2 ≠ 0 := by positivity
  unfold cross
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hkey : Real.exp (-((cx i - cy j) / 2) ^ 2 / S ^ 2)
      = Real.exp (-((c₀ - c₀') / (S * Real.sqrt 2)) ^ 2 / 2)
        * (Real.exp (-((cx i - c₀) / (S * Real.sqrt 2)) ^ 2 / 2)
          * Real.exp (-((c₀ - c₀') / (S * Real.sqrt 2)) * ((cx i - c₀) / (S * Real.sqrt 2))))
        * (Real.exp (-((cy j - c₀') / (S * Real.sqrt 2)) ^ 2 / 2)
          * Real.exp ((c₀ - c₀') / (S * Real.sqrt 2) * ((cy j - c₀') / (S * Real.sqrt 2))))
        * Real.exp ((cx i - c₀) / (S * Real.sqrt 2) * ((cy j - c₀') / (S * Real.sqrt 2))) := by
    simp only [← Real.exp_add]
    congr 1
    rw [show cx i - cy j = (cx i - c₀) - (cy j - c₀') + (c₀ - c₀') by ring]
    exact expo_cross hS.ne' hσ (sigma_sq S) _ _ _
  rw [hkey]
  unfold weights nodes
  ring

/-- **The cross term of two tight packets, all signs**, dominated by the two norms. Holds for
all real vectors `a`, `b`: the demand, or the demand rotated by a prime. -/
theorem cross_le {S r : ℝ} (hS : 0 < S) (hr : 0 ≤ r) (cx : m → ℝ) (cy : n → ℝ) (c₀ c₀' : ℝ)
    (hx : ∀ i, |cx i - c₀| ≤ r) (hy : ∀ j, |cy j - c₀'| ≤ r) (a : m → ℝ) (b : n → ℝ) :
    2 * |cross S cx cy a b|
      ≤ gapE S r (Fintype.card m) (Fintype.card n) ((c₀ - c₀') / (S * Real.sqrt 2))
        * (((Fintype.card m).factorial : ℝ) * geoNorm S cx a
          + ((Fintype.card n).factorial : ℝ) * geoNorm S cy b) := by
  have hσ : 0 < S * Real.sqrt 2 := by positivity
  have hRx : ∀ i, |nodes S cx c₀ i| ≤ r / (S * Real.sqrt 2) := by
    intro i
    unfold nodes
    rw [abs_div, abs_of_pos hσ]
    exact div_le_div_of_nonneg_right (hx i) hσ.le
  have hRy : ∀ j, |nodes S cy c₀' j| ≤ r / (S * Real.sqrt 2) := by
    intro j
    unfold nodes
    rw [abs_div, abs_of_pos hσ]
    exact div_le_div_of_nonneg_right (hy j) hσ.le
  set δ : ℝ := (c₀ - c₀') / (S * Real.sqrt 2) with hδ
  have h := cross_moments_le (weights S cx a c₀) (nodes S cx c₀) (weights S cy b c₀')
    (nodes S cy c₀') (div_nonneg hr hσ.le) hRx (div_nonneg hr hσ.le) hRy δ
  rw [← norm_eq_form hS, ← norm_eq_form hS] at h
  have hg : gapE S r (Fintype.card m) (Fintype.card n) δ
      = Real.exp (-δ ^ 2 / 2)
        * Real.exp (|δ| * (lam S r (Fintype.card m) + lam S r (Fintype.card n))
          + lam S r (Fintype.card m) * lam S r (Fintype.card n)) := by
    unfold gapE
    rw [← Real.exp_add]
    congr 1
    ring
  rw [cross_eq hS cx cy a b c₀ c₀', ← hδ, abs_mul, abs_of_pos (Real.exp_pos _), hg]
  have := mul_le_mul_of_nonneg_left h (Real.exp_pos (-δ ^ 2 / 2)).le
  unfold lam
  refine le_trans (le_of_eq ?_) (le_trans this (le_of_eq ?_)) <;> ring

/-- The relative weight of the cross term. -/
def eps (S r : ℝ) (dx dy : ℕ) (δ : ℝ) : ℝ :=
  gapE S r dx dy δ * ((dx.factorial : ℝ) + (dy.factorial : ℝ))

/-- The cross term weighs at most `eps` times the sum of the two norms. -/
theorem cross_eps {S r : ℝ} (hS : 0 < S) (hr : 0 ≤ r) (cx : m → ℝ) (cy : n → ℝ) (c₀ c₀' : ℝ)
    (hx : ∀ i, |cx i - c₀| ≤ r) (hy : ∀ j, |cy j - c₀'| ≤ r) (a : m → ℝ) (b : n → ℝ) :
    2 * |cross S cx cy a b|
      ≤ eps S r (Fintype.card m) (Fintype.card n) ((c₀ - c₀') / (S * Real.sqrt 2))
        * (geoNorm S cx a + geoNorm S cy b) := by
  refine (cross_le hS hr cx cy c₀ c₀' hx hy a b).trans ?_
  have hNa := geoNorm_nonneg hS cx a
  have hNb := geoNorm_nonneg hS cy b
  have hg : 0 ≤ gapE S r (Fintype.card m) (Fintype.card n) ((c₀ - c₀') / (S * Real.sqrt 2)) :=
    (Real.exp_pos _).le
  have hfx : (0 : ℝ) ≤ ((Fintype.card m).factorial : ℝ) := by positivity
  have hfy : (0 : ℝ) ≤ ((Fintype.card n).factorial : ℝ) := by positivity
  unfold eps
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hg
  nlinarith [mul_nonneg hfx hNb, mul_nonneg hfy hNa]

/-! ### Norm and charge of the block, under a bound on the cross term -/

section SubBound

variable {S ε : ℝ} {cx : m → ℝ} {cy : n → ℝ}

/-- The norm of the block is at least `(1 − ε)` times the sum of the norms of the packets. -/
theorem norm_ge
    (hcr : ∀ (a : m → ℝ) (b : n → ℝ),
      2 * |cross S cx cy a b| ≤ ε * (geoNorm S cx a + geoNorm S cy b)) (x : m → ℝ) (y : n → ℝ) :
    (1 - ε) * (geoNorm S cx x + geoNorm S cy y) ≤ geoNorm S (Sum.elim cx cy) (Sum.elim x y) := by
  rw [norm_sum]
  have h := hcr x y
  have := neg_abs_le (cross S cx cy x y)
  linarith

/-- The norm of the block is at most `(1 + ε)` times the sum of the norms of the packets. -/
theorem norm_le
    (hcr : ∀ (a : m → ℝ) (b : n → ℝ),
      2 * |cross S cx cy a b| ≤ ε * (geoNorm S cx a + geoNorm S cy b)) (x : m → ℝ) (y : n → ℝ) :
    geoNorm S (Sum.elim cx cy) (Sum.elim x y) ≤ (1 + ε) * (geoNorm S cx x + geoNorm S cy y) := by
  rw [norm_sum]
  have h := hcr x y
  have := le_abs_self (cross S cx cy x y)
  linarith

/-- The charge of the block at angle `θ` is at most `(1 + ε)` times the sum of the charges. -/
theorem charge_two_le
    (hcr : ∀ (a : m → ℝ) (b : n → ℝ),
      2 * |cross S cx cy a b| ≤ ε * (geoNorm S cx a + geoNorm S cy b)) (x : m → ℝ) (y : n → ℝ)
    (θ : ℝ) :
    charge S (Sum.elim cx cy) (Sum.elim x y) θ
      ≤ (1 + ε) * (charge S cx x θ + charge S cy y θ) := by
  rw [charge_sum]
  have h := hcr (cosv cx x θ) (cosv cy y θ)
  have := le_abs_self (cross S cx cy (cosv cx x θ) (cosv cy y θ))
  have e1 : geoNorm S cx (cosv cx x θ) = charge S cx x θ := rfl
  have e2 : geoNorm S cy (cosv cy y θ) = charge S cy y θ := rfl
  rw [e1, e2] at h
  linarith

/-- **The charge of the primes on the block** is at most `(1 + ε)` times the sum of the charges
of the packets. -/
theorem Charge_two_le (hS : 0 < S)
    (hcr : ∀ (a : m → ℝ) (b : n → ℝ),
      2 * |cross S cx cy a b| ≤ ε * (geoNorm S cx a + geoNorm S cy b)) (x : m → ℝ) (y : n → ℝ) :
    Charge S (Sum.elim cx cy) (Sum.elim x y) ≤ (1 + ε) * (Charge S cx x + Charge S cy y) := by
  have hσ : 0 ≤ S / Real.sqrt Real.pi := by positivity
  have hle : ∑' k : ℕ, primeTerm S 0 k
        * charge S (Sum.elim cx cy) (Sum.elim x y) (Real.log k / 2)
      ≤ ∑' k : ℕ, (1 + ε) * (primeTerm S 0 k * charge S cx x (Real.log k / 2)
          + primeTerm S 0 k * charge S cy y (Real.log k / 2)) :=
    Summable.tsum_le_tsum
      (fun k => by
        have := mul_le_mul_of_nonneg_left (charge_two_le hcr x y (Real.log k / 2))
          (primeTerm_zero_nonneg S k)
        linarith)
      (summable_charge hS _ _)
      (((summable_charge hS cx x).add (summable_charge hS cy y)).mul_left _)
  rw [tsum_mul_left, Summable.tsum_add (summable_charge hS cx x) (summable_charge hS cy y)]
    at hle
  have := mul_le_mul_of_nonneg_left hle hσ
  unfold Charge
  linarith

end SubBound

/-! ### The charge of the primes on a tight packet -/

/-- **The charge of the primes on a tight packet is dominated by its norm.** This is the content
of `TightCharge.quad_ge_tight`, exported for the charge alone (same proof). -/
theorem Charge_tight_le {S r : ℝ} (hS : 0 < S) (hr : 0 ≤ r) (c v : n → ℝ) (c₀ : ℝ)
    (hc : ∀ i, |c i - c₀| ≤ r) :
    Charge S c v
      ≤ S / Real.sqrt Real.pi
          * (((Fintype.card n).factorial : ℝ) * Real.exp (5 * lam S r (Fintype.card n) ^ 2)
              * primeB (S / Real.sqrt 2))
          * geoNorm S c v := by
  have hN := geoNorm_nonneg hS c v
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
  have hσ : 0 ≤ S / Real.sqrt Real.pi := by positivity
  have hle : ∑' k : ℕ, primeTerm S 0 k * charge S c v (Real.log k / 2)
      ≤ ∑' k : ℕ, primeTerm S 0 k * rho S r (Fintype.card n) k * geoNorm S c v :=
    Summable.tsum_le_tsum
      (fun k => by
        have := mul_le_mul_of_nonneg_left (hρ k) (primeTerm_zero_nonneg S k)
        linarith)
      (summable_charge hS c v) (hsum.mul_right _)
  rw [tsum_mul_right] at hle
  have h1 := mul_le_mul_of_nonneg_left hle hσ
  have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htsum hσ) hN
  unfold Charge
  linarith

end Topimatic.IntermediateBlocks

