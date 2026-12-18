/- Principal attachment: T7; location: Proof.
Used by the 33 anchors: none (outside the closure of the 33 anchors).
Role: support of T7, attached to its link of the schema path; not a proved step of the path. -/
import Proof.«5_The_P_cycle».«53_Returning_readings».T07_05_ApproxPinchZeta
import Proof.«2_Emergence».T16_21_OrderTwo
import Proof.«5_The_P_cycle».«51_Barrier_for_upper_bounds».T04_01_PropositionN

/-! The XOR on an arbitrary block, read through the primes: the rotation of the demand.

For a block of centres `c`, real coefficients `v` of arbitrary signs and a width `S`, the form
of the prime matrix reads, with no hypothesis on the zeros,

  `quad (primeMatrix S c) v = smoothForm − Charge + Blessed`,

where each prime power `k` rotates the demand by the angle `c · log k / 2`:
`a_k = v · cos(c log k / 2)`, `b_k = v · sin(c log k / 2)`, and
  `Charge = (S/√π) Σ_k w_k · N(a_k)`,  `Blessed = (S/√π) Σ_k w_k · N(b_k)`,
with `N` the geometric norm (the Gram matrix of the Gaussians, `geo`), `w_k = primeTerm S 0 k ≥ 0`.
Both series have nonnegative terms.

This file proves:
* `rotation_point`, `tw_eq`: the algebra of the rotation;
* `quad_eq`: the identity above (`smoothForm`: poles, archimedean place, `log π`);
* `quad_ge_charge`: lower bound by the load alone;
* `quad_ge_ratio`: if the load of each prime is at most `ρ_k · N`, the form is at least the
  smooth part minus `(S/√π) Σ w_k ρ_k · N`.

Not proved here: any bound `ρ_k` for a signed demand on three or more terms, or the lower
bound of the smooth part. -/

noncomputable section

open Matrix Topimatic

namespace Topimatic.XorTight

open ConePinch ApproxPinchZeta EmergenceReturn RigidityFull

variable {n : Type*} [Fintype n]

/-! ## The rotated demand -/

/-- The real part of the demand rotated by the angle `θ · c`. -/
def cosv (c v : n → ℝ) (θ : ℝ) : n → ℝ := fun k => v k * Real.cos (θ * c k)

/-- Its imaginary part. -/
def sinv (c v : n → ℝ) (θ : ℝ) : n → ℝ := fun k => v k * Real.sin (θ * c k)

/-- The geometric norm of the demand. -/
def geoNorm (S : ℝ) (c v : n → ℝ) : ℝ := qf (geo S c) v

/-- The load at angle `θ`: the norm of the real part of the rotated demand. -/
def charge (S : ℝ) (c v : n → ℝ) (θ : ℝ) : ℝ := qf (geo S c) (cosv c v θ)

/-- The blessed part at angle `θ`: the norm of its imaginary part. -/
def blessed (S : ℝ) (c v : n → ℝ) (θ : ℝ) : ℝ := qf (geo S c) (sinv c v θ)

/-- The twisted norm at angle `θ`. -/
def tw (S : ℝ) (c v : n → ℝ) (θ : ℝ) : ℝ := charge S c v θ + blessed S c v θ

lemma qf_expand (W : Matrix n n ℝ) (v : n → ℝ) : qf W v = ∑ i, ∑ j, v i * v j * W i j := by
  simp only [qf, dotProduct, mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma geoNorm_nonneg {S : ℝ} (hS : 0 < S) (c v : n → ℝ) : 0 ≤ geoNorm S c v := geo_psd hS c v

lemma charge_nonneg {S : ℝ} (hS : 0 < S) (c v : n → ℝ) (θ : ℝ) : 0 ≤ charge S c v θ :=
  geo_psd hS c _

lemma blessed_nonneg {S : ℝ} (hS : 0 < S) (c v : n → ℝ) (θ : ℝ) : 0 ≤ blessed S c v θ :=
  geo_psd hS c _

/-- **The rotation at one point.** The prime form at frequency `L` is the load minus the blessed
part at angle `L/2`. -/
theorem rotation_point (S : ℝ) (c v : n → ℝ) (L : ℝ) :
    ∑ i, ∑ j, v i * v j * geo S c i j * Real.cos ((c i + c j) / 2 * L)
      = charge S c v (L / 2) - blessed S c v (L / 2) := by
  unfold charge blessed
  rw [qf_expand, qf_expand, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : (c i + c j) / 2 * L = L / 2 * c i + L / 2 * c j := by ring
  rw [e, Real.cos_add]
  unfold cosv sinv
  ring

/-- The twisted norm, expanded. -/
theorem tw_eq (S : ℝ) (c v : n → ℝ) (θ : ℝ) :
    tw S c v θ = ∑ i, ∑ j, v i * v j * geo S c i j * Real.cos (θ * (c i - c j)) := by
  unfold tw charge blessed
  rw [qf_expand, qf_expand, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : θ * (c i - c j) = θ * c i - θ * c j := by ring
  rw [e, Real.cos_sub]
  unfold cosv sinv
  ring


omit [Fintype n] in
lemma geo_le_one (S : ℝ) (c : n → ℝ) (i j : n) : geo S c i j ≤ 1 := by
  unfold geo
  apply Real.exp_le_one_iff.mpr
  have : 0 ≤ ((c i - c j) / 2) ^ 2 / S ^ 2 := by positivity
  have e : -((c i - c j) / 2) ^ 2 / S ^ 2 = -(((c i - c j) / 2) ^ 2 / S ^ 2) := by ring
  rw [e]
  linarith

omit [Fintype n] in
lemma geo_pos (S : ℝ) (c : n → ℝ) (i j : n) : 0 < geo S c i j := Real.exp_pos _

/-- The mass of the demand. -/
def mass (v : n → ℝ) : ℝ := ∑ i, ∑ j, |v i| * |v j|

/-- The twisted norm is at most the mass, at every angle. -/
lemma tw_le_mass (S : ℝ) (c v : n → ℝ) (θ : ℝ) : tw S c v θ ≤ mass v := by
  rw [tw_eq]
  unfold mass
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  have h1 : |v i * v j * geo S c i j * Real.cos (θ * (c i - c j))| ≤ |v i| * |v j| := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (geo_pos S c i j)]
    calc |v i| * |v j| * geo S c i j * |Real.cos (θ * (c i - c j))|
        ≤ |v i| * |v j| * 1 * 1 := by
          gcongr
          · exact geo_le_one S c i j
          · exact Real.abs_cos_le_one _
      _ = |v i| * |v j| := by ring
  exact (le_abs_self _).trans h1

lemma charge_le_tw {S : ℝ} (hS : 0 < S) (c v : n → ℝ) (θ : ℝ) : charge S c v θ ≤ tw S c v θ := by
  unfold tw
  linarith [blessed_nonneg hS c v θ]

lemma blessed_le_tw {S : ℝ} (hS : 0 < S) (c v : n → ℝ) (θ : ℝ) : blessed S c v θ ≤ tw S c v θ := by
  unfold tw
  linarith [charge_nonneg hS c v θ]


/-! ## The two prime series -/

/-- The smooth part of the form: poles, archimedean place, `log π` term. -/
def smoothForm (S : ℝ) (c v : n → ℝ) : ℝ :=
  ∑ i, ∑ j, v i * v j * geo S c i j * OrderTwo.smoothPart S ((c i + c j) / 2)

/-- **The prime load** on the demand. -/
def Charge (S : ℝ) (c v : n → ℝ) : ℝ :=
  S / Real.sqrt Real.pi * ∑' k : ℕ, primeTerm S 0 k * charge S c v (Real.log k / 2)

/-- **The prime blessing** on the demand. -/
def Blessed (S : ℝ) (c v : n → ℝ) : ℝ :=
  S / Real.sqrt Real.pi * ∑' k : ℕ, primeTerm S 0 k * blessed S c v (Real.log k / 2)

lemma summable_charge {S : ℝ} (hS : 0 < S) (c v : n → ℝ) :
    Summable (fun k : ℕ => primeTerm S 0 k * charge S c v (Real.log k / 2)) :=
  Summable.of_nonneg_of_le
    (fun k => mul_nonneg (primeTerm_zero_nonneg S k) (charge_nonneg hS c v _))
    (fun k => mul_le_mul_of_nonneg_left
      ((charge_le_tw hS c v _).trans (tw_le_mass S c v _)) (primeTerm_zero_nonneg S k))
    ((summable_primeTerm_zero hS).mul_right (mass v))

lemma summable_blessed {S : ℝ} (hS : 0 < S) (c v : n → ℝ) :
    Summable (fun k : ℕ => primeTerm S 0 k * blessed S c v (Real.log k / 2)) :=
  Summable.of_nonneg_of_le
    (fun k => mul_nonneg (primeTerm_zero_nonneg S k) (blessed_nonneg hS c v _))
    (fun k => mul_le_mul_of_nonneg_left
      ((blessed_le_tw hS c v _).trans (tw_le_mass S c v _)) (primeTerm_zero_nonneg S k))
    ((summable_primeTerm_zero hS).mul_right (mass v))

lemma Charge_nonneg {S : ℝ} (hS : 0 < S) (c v : n → ℝ) : 0 ≤ Charge S c v :=
  mul_nonneg (by positivity)
    (tsum_nonneg fun k => mul_nonneg (primeTerm_zero_nonneg S k) (charge_nonneg hS c v _))

lemma Blessed_nonneg {S : ℝ} (hS : 0 < S) (c v : n → ℝ) : 0 ≤ Blessed S c v :=
  mul_nonneg (by positivity)
    (tsum_nonneg fun k => mul_nonneg (primeTerm_zero_nonneg S k) (blessed_nonneg hS c v _))

/-- The prime sum over the block, prime by prime. -/
lemma prime_block {S : ℝ} (hS : 0 < S) (c v : n → ℝ) :
    ∑ i, ∑ j, v i * v j * geo S c i j * ∑' k : ℕ, primeTerm S ((c i + c j) / 2) k
      = ∑' k : ℕ, primeTerm S 0 k
          * (charge S c v (Real.log k / 2) - blessed S c v (Real.log k / 2)) := by
  have hs : ∀ i j, Summable (fun k : ℕ =>
      v i * v j * geo S c i j * primeTerm S ((c i + c j) / 2) k) :=
    fun i j => (summable_primeTerm hS _).mul_left _
  have h1 : ∀ i, ∑ j, v i * v j * geo S c i j * ∑' k : ℕ, primeTerm S ((c i + c j) / 2) k
      = ∑' k : ℕ, ∑ j, v i * v j * geo S c i j * primeTerm S ((c i + c j) / 2) k := by
    intro i
    rw [Summable.tsum_finsetSum fun j _ => hs i j]
    exact Finset.sum_congr rfl fun j _ => (tsum_mul_left).symm
  simp_rw [h1]
  rw [← Summable.tsum_finsetSum fun i _ => summable_sum fun j _ => hs i j]
  refine tsum_congr fun k => ?_
  rw [← rotation_point, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [OrderTwo.primeTerm_eq_cos S ((c i + c j) / 2) k]
  ring

/-- **The prime form on an arbitrary block**, with arbitrary signs, without hypothesis: the
smooth part, minus the prime load, plus the prime blessing. -/
theorem quad_eq {S : ℝ} (hS : 0 < S) (c v : n → ℝ) :
    quad (primeMatrix S c) v = smoothForm S c v - Charge S c v + Blessed S c v := by
  have hq : quad (primeMatrix S c) v
      = ∑ i, ∑ j, v i * v j * (geo S c i j * primeSmoothedDensity S ((c i + c j) / 2)) := by
    have := qf_expand (primeMatrix S c) v
    unfold qf at this
    unfold quad
    rw [this]
    rfl
  have hpv : ∀ m : ℝ, primeSmoothedDensity S m
      = OrderTwo.smoothPart S m - S / Real.sqrt Real.pi * ∑' k : ℕ, primeTerm S m k :=
    fun m => rfl
  have hsplit : ∑ i, ∑ j, v i * v j * (geo S c i j * primeSmoothedDensity S ((c i + c j) / 2))
      = smoothForm S c v - S / Real.sqrt Real.pi
          * ∑ i, ∑ j, v i * v j * geo S c i j * ∑' k : ℕ, primeTerm S ((c i + c j) / 2) k := by
    unfold smoothForm
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hpv]
    ring
  rw [hq, hsplit, prime_block hS]
  unfold Charge Blessed
  have hsub : ∑' k : ℕ, primeTerm S 0 k
        * (charge S c v (Real.log k / 2) - blessed S c v (Real.log k / 2))
      = ∑' k : ℕ, primeTerm S 0 k * charge S c v (Real.log k / 2)
        - ∑' k : ℕ, primeTerm S 0 k * blessed S c v (Real.log k / 2) := by
    rw [← Summable.tsum_sub (summable_charge hS c v) (summable_blessed hS c v)]
    exact tsum_congr fun k => by ring
  rw [hsub]
  ring


/-- The form is bounded below by the smooth part minus the load. -/
theorem quad_ge_charge {S : ℝ} (hS : 0 < S) (c v : n → ℝ) :
    smoothForm S c v - Charge S c v ≤ quad (primeMatrix S c) v := by
  rw [quad_eq hS]
  linarith [Blessed_nonneg hS c v]


/-- **The lower bound by a load ratio.** If, for each `k`, the load of the demand at angle
`log k / 2` is at most `ρ k` times its norm, the form is bounded below by the smooth part minus
`(S/√π) (Σ_k w_k ρ_k)` times the norm. No hypothesis on the zeros. -/
theorem quad_ge_ratio {S : ℝ} (hS : 0 < S) (c v : n → ℝ) (ρ : ℕ → ℝ)
    (hsum : Summable (fun k : ℕ => primeTerm S 0 k * ρ k))
    (hρ : ∀ k : ℕ, charge S c v (Real.log k / 2) ≤ ρ k * geoNorm S c v) :
    smoothForm S c v - S / Real.sqrt Real.pi * (∑' k : ℕ, primeTerm S 0 k * ρ k) * geoNorm S c v
      ≤ quad (primeMatrix S c) v := by
  refine le_trans ?_ (quad_ge_charge hS c v)
  have hσ : 0 ≤ S / Real.sqrt Real.pi := by positivity
  have hle : ∑' k : ℕ, primeTerm S 0 k * charge S c v (Real.log k / 2)
      ≤ ∑' k : ℕ, primeTerm S 0 k * ρ k * geoNorm S c v :=
    Summable.tsum_le_tsum
      (fun k => by
        have := mul_le_mul_of_nonneg_left (hρ k) (primeTerm_zero_nonneg S k)
        linarith)
      (summable_charge hS c v) (hsum.mul_right _)
  rw [tsum_mul_right] at hle
  have h1 : Charge S c v
      ≤ S / Real.sqrt Real.pi * (∑' k : ℕ, primeTerm S 0 k * ρ k) * geoNorm S c v := by
    unfold Charge
    have := mul_le_mul_of_nonneg_left hle hσ
    linarith
  linarith


end Topimatic.XorTight

