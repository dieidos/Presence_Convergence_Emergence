/- Principal attachment: T7; location: Proof.
Used by the 33 anchors: none (outside the closure of the 33 anchors).
Role: support of T7, attached to its link of the schema path; not a proved step of the path. -/
import Proof.«5_The_P_cycle».«53_Returning_readings».T07_04_ConePinch
import Proof.«5_The_P_cycle».«54_Almost_all_centres».A04_01_AnalyticBounds
import Proof.«6_The_C_cycle».«64_Collective_reception».A12_12_SchurMirrorIdentity

/-! The approximate pinch for ζ. The arithmetic matrix is `W_ij = G_ij · k(m_ij)`, where
`G_ij = e^{−((c_i − c_j)/2)²/S²}` is the geometric Gram matrix of the translates and `m_ij` the
midpoint of the two centres. If the smoothed density is bounded on the midpoints, `k₋ ≤ k(m_ij) ≤ k₊` with
`k₋ > 0`, then for two nonnegative vectors `p`, `q` and any number of centres:
  `(k₋ · pᵀWq)² ≤ k₊² · Q(p) · Q(q)`   and   `k₋ · Q(p − q) ≥ −(k₊ − k₋)(Q(p) + Q(q))`.
No hypothesis on the zeros. The exact pinch of RH is the case `k₊ = k₋`. -/

noncomputable section

open Matrix MeasureTheory Topimatic.ClauseC

namespace Topimatic.ApproxPinchZeta

open ConePinch EmergenceReturn

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The geometric Gram matrix of the translates of width `S`. -/
def geo (S : ℝ) (c : n → ℝ) : Matrix n n ℝ :=
  fun i j => Real.exp (-((c i - c j) / 2) ^ 2 / S ^ 2)

/-- The real translate. -/
def tr (S a x : ℝ) : ℝ := Real.exp (-((x - a) ^ 2) / (2 * S ^ 2))

lemma tr_mul {S : ℝ} (hS : 0 < S) (a b x : ℝ) :
    tr S a x * tr S b x
      = Real.exp (-((a - b) / 2) ^ 2 / S ^ 2) * ew S (x - (a + b) / 2) := by
  unfold tr ew
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  field_simp
  ring

lemma integral_tr_mul {S : ℝ} (hS : 0 < S) (a b : ℝ) :
    ∫ x, tr S a x * tr S b x
      = Real.exp (-((a - b) / 2) ^ 2 / S ^ 2) * (S * Real.sqrt Real.pi) := by
  simp_rw [tr_mul hS]
  rw [integral_const_mul, integral_sub_right_eq_self (fun x => ew S x), integral_ew hS]

lemma integrable_tr_mul {S : ℝ} (hS : 0 < S) (a b : ℝ) :
    Integrable (fun x => tr S a x * tr S b x) := by
  simp_rw [tr_mul hS]
  exact ((integrable_ew hS).comp_sub_right ((a + b) / 2)).const_mul _

omit [DecidableEq n] in
/-- **The geometric Gram matrix is positive semidefinite**: it is the `L²` Gram matrix of the
translates. -/
theorem geo_psd {S : ℝ} (hS : 0 < S) (c v : n → ℝ) : 0 ≤ qf (geo S c) v := by
  have hpos : 0 < S * Real.sqrt Real.pi := mul_pos hS (Real.sqrt_pos.mpr Real.pi_pos)
  have hsq : ∀ x, (∑ i, v i * tr S (c i) x) ^ 2
      = ∑ i, ∑ j, v i * v j * (tr S (c i) x * tr S (c j) x) := by
    intro x
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hint : ∫ x, (∑ i, v i * tr S (c i) x) ^ 2
      = (S * Real.sqrt Real.pi) * qf (geo S c) v := by
    simp_rw [hsq]
    rw [integral_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ =>
      (integrable_tr_mul hS (c i) (c j)).const_mul _]
    simp_rw [integral_finset_sum _ fun j _ => (integrable_tr_mul hS _ _).const_mul _,
      integral_const_mul, integral_tr_mul hS]
    unfold qf geo dotProduct mulVec dotProduct
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h0 : 0 ≤ ∫ x, (∑ i, v i * tr S (c i) x) ^ 2 := integral_nonneg fun x => sq_nonneg _
  rw [hint] at h0
  exact nonneg_of_mul_nonneg_right h0 hpos

omit [Fintype n] [DecidableEq n] in
lemma geo_symm (S : ℝ) (c : n → ℝ) : (geo S c).IsSymm := by
  ext i j
  simp only [geo, transpose_apply]
  congr 1
  ring

omit [Fintype n] [DecidableEq n] in
lemma primeMatrix_eq (S : ℝ) (c : n → ℝ) (i j : n) :
    primeMatrix S c i j = geo S c i j * primeSmoothedDensity S ((c i + c j) / 2) := rfl

omit [DecidableEq n] in
/-- **The approximate pinch for ζ**, at every width, for any number of centres. -/
theorem approx_pinch_zeta {S : ℝ} (hS : 0 < S) (c : n → ℝ) {km kp : ℝ} (hkm : 0 < km)
    (hlow : ∀ i j, km ≤ primeSmoothedDensity S ((c i + c j) / 2))
    (hup : ∀ i j, primeSmoothedDensity S ((c i + c j) / 2) ≤ kp)
    (p q : n → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) :
    (km * bf (primeMatrix S c) p q) ^ 2
      ≤ kp ^ 2 * (qf (primeMatrix S c) p * qf (primeMatrix S c) q) := by
  have hg : ∀ i j, 0 ≤ geo S c i j := fun i j => (Real.exp_pos _).le
  refine approx_pinch (primeMatrix S c) (geo S c) (geo_symm S c) (geo_psd hS c) hg hkm
    (fun i j => ?_) (fun i j => ?_) p q hp hq
  · rw [primeMatrix_eq, mul_comm]
    exact mul_le_mul_of_nonneg_left (hlow i j) (hg i j)
  · rw [primeMatrix_eq, mul_comm kp]
    exact mul_le_mul_of_nonneg_left (hup i j) (hg i j)


end Topimatic.ApproxPinchZeta

