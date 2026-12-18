/- Principal attachment: T7; location: Proof.
Used by the 33 anchors: none (outside the closure of the 33 anchors).
Role: support of T7, attached to its link of the schema path; not a proved step of the path. -/
import Mathlib

/-! From the same-sign cone to signed coefficients: the pinch in the cone.
For a real symmetric matrix `W`, positivity on all vectors is equivalent to an inequality between
any two nonnegative vectors:
  `∀ v, 0 ≤ vᵀWv`  ⇔  `∀ p, q ≥ 0, 2 pᵀWq ≤ pᵀWp + qᵀWq`.
Every signed vector is the difference of two nonnegative vectors, `v = v⁺ − v⁻`: the question of
opposite signs is internal to the cone, asked of two of its elements.
If moreover the entries of `W` are nonnegative, `pᵀWp + qᵀWq ≤ (p+q)ᵀW(p+q)`: the reading of the
sum is pinched between additivity and the triangle inequality.
Also: Cauchy–Schwarz and the approximate pinch, uniform in the number of coordinates.
Linear algebra only: no hypothesis on the zeros. -/

open Matrix

namespace Topimatic.ConePinch

variable {n : Type*} [Fintype n]

/-- The quadratic form of a matrix. -/
def qf (W : Matrix n n ℝ) (v : n → ℝ) : ℝ := v ⬝ᵥ W *ᵥ v

/-- The bilinear form. -/
def bf (W : Matrix n n ℝ) (p q : n → ℝ) : ℝ := p ⬝ᵥ W *ᵥ q

lemma bf_comm (W : Matrix n n ℝ) (hW : W.IsSymm) (p q : n → ℝ) : bf W p q = bf W q p := by
  unfold bf
  rw [dotProduct_mulVec, ← mulVec_transpose, hW.eq, dotProduct_comm]

/-- The form of a difference of two vectors. -/
lemma qf_sub (W : Matrix n n ℝ) (hW : W.IsSymm) (p q : n → ℝ) :
    qf W (p - q) = qf W p + qf W q - 2 * bf W p q := by
  have h := bf_comm W hW p q
  unfold qf bf at *
  simp only [mulVec_sub, dotProduct_sub, sub_dotProduct]
  linarith

/-- The form of a sum of two vectors. -/
lemma qf_add (W : Matrix n n ℝ) (hW : W.IsSymm) (p q : n → ℝ) :
    qf W (p + q) = qf W p + qf W q + 2 * bf W p q := by
  have h := bf_comm W hW p q
  unfold qf bf at *
  simp only [mulVec_add, dotProduct_add, add_dotProduct]
  linarith

/-- **The pinch in the cone.** Signed positivity is equivalent to an inequality between two
nonnegative vectors. -/
theorem signed_iff_cone_pinch (W : Matrix n n ℝ) (hW : W.IsSymm) :
    (∀ v : n → ℝ, 0 ≤ qf W v) ↔
      ∀ p q : n → ℝ, (∀ i, 0 ≤ p i) → (∀ i, 0 ≤ q i) → 2 * bf W p q ≤ qf W p + qf W q := by
  constructor
  · intro h p q _ _
    have := h (p - q)
    rw [qf_sub W hW] at this
    linarith
  · intro h v
    have hv : v = (fun i => max (v i) 0) - fun i => max (-v i) 0 := by
      funext i
      simp only [Pi.sub_apply]
      rcases le_total 0 (v i) with hi | hi
      · rw [max_eq_left hi, max_eq_right (by linarith)]; ring
      · rw [max_eq_right hi, max_eq_left (by linarith)]; ring
    rw [hv, qf_sub W hW]
    have := h (fun i => max (v i) 0) (fun i => max (-v i) 0)
      (fun i => le_max_right _ _) (fun i => le_max_right _ _)
    linarith

/-- With nonnegative entries, two nonnegative vectors add up: `pᵀWq ≥ 0`. -/
theorem bf_nonneg_of_entries (W : Matrix n n ℝ) (hpos : ∀ i j, 0 ≤ W i j) (p q : n → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) : 0 ≤ bf W p q := by
  unfold bf dotProduct mulVec dotProduct
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hp i)
    (Finset.sum_nonneg fun j _ => mul_nonneg (hpos i j) (hq j))

/-- **The two jaws.** With nonnegative entries, for two nonnegative vectors:
`pᵀWp + qᵀWq ≤ (p+q)ᵀW(p+q)` always; and signed positivity is equivalent to
`(p+q)ᵀW(p+q) ≤ 2 (pᵀWp + qᵀWq)`. -/
theorem sum_pinched (W : Matrix n n ℝ) (hW : W.IsSymm) (hpos : ∀ i j, 0 ≤ W i j) :
    (∀ p q : n → ℝ, (∀ i, 0 ≤ p i) → (∀ i, 0 ≤ q i) → qf W p + qf W q ≤ qf W (p + q)) ∧
    ((∀ v : n → ℝ, 0 ≤ qf W v) ↔
      ∀ p q : n → ℝ, (∀ i, 0 ≤ p i) → (∀ i, 0 ≤ q i) →
        qf W (p + q) ≤ 2 * (qf W p + qf W q)) := by
  constructor
  · intro p q hp hq
    rw [qf_add W hW]
    linarith [bf_nonneg_of_entries W hpos p q hp hq]
  · rw [signed_iff_cone_pinch W hW]
    constructor
    · intro h p q hp hq
      rw [qf_add W hW]; linarith [h p q hp hq]
    · intro h p q hp hq
      have := h p q hp hq
      rw [qf_add W hW] at this; linarith

/-! ## The approximate pinch, uniform in the number of terms -/

lemma qf_smul (W : Matrix n n ℝ) (t : ℝ) (p : n → ℝ) : qf W (t • p) = t ^ 2 * qf W p := by
  unfold qf
  simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

lemma bf_smul (W : Matrix n n ℝ) (t : ℝ) (p q : n → ℝ) : bf W (t • p) q = t * bf W p q := by
  unfold bf
  simp only [smul_dotProduct, smul_eq_mul]

/-- Cauchy–Schwarz for a positive semidefinite form. -/
theorem cauchy_schwarz (G : Matrix n n ℝ) (hG : G.IsSymm) (hpsd : ∀ v, 0 ≤ qf G v)
    (p q : n → ℝ) : bf G p q ^ 2 ≤ qf G p * qf G q := by
  have hquad : ∀ t : ℝ, 0 ≤ qf G p * (t * t) + 2 * bf G p q * t + qf G q := by
    intro t
    have h := hpsd (t • p + q)
    rw [qf_add G hG, qf_smul, bf_smul] at h
    nlinarith
  have hd := discrim_le_zero hquad
  unfold discrim at hd
  nlinarith

/-- On nonnegative vectors, the bilinear form is monotone in the entries. -/
lemma bf_mono (W W' : Matrix n n ℝ) (h : ∀ i j, W i j ≤ W' i j) (p q : n → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) : bf W p q ≤ bf W' p q := by
  unfold bf dotProduct mulVec dotProduct
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (h i j) (hq j)) (hp i)

lemma bf_smul_matrix (k : ℝ) (G : Matrix n n ℝ) (p q : n → ℝ) :
    bf (k • G) p q = k * bf G p q := by
  unfold bf
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- **The approximate pinch.** Let `G` be a positive semidefinite form with nonnegative entries
(the geometric Gram matrix) and `W` bounded entrywise, `k₋ G ≤ W ≤ k₊ G`, `k₋ > 0`. Then for two
nonnegative vectors, whatever their number of coordinates, `(k₋ · pᵀWq)² ≤ k₊² · pᵀWp · qᵀWq`.
The factor `(k₊/k₋)²` does not depend on the number of terms; the exact pinch is `k₊ = k₋`. -/
theorem approx_pinch (W G : Matrix n n ℝ) (hG : G.IsSymm) (hpsd : ∀ v, 0 ≤ qf G v)
    (hGpos : ∀ i j, 0 ≤ G i j) {km kp : ℝ} (hkm : 0 < km)
    (hlow : ∀ i j, km * G i j ≤ W i j) (hup : ∀ i j, W i j ≤ kp * G i j)
    (p q : n → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) :
    (km * bf W p q) ^ 2 ≤ kp ^ 2 * (qf W p * qf W q) := by
  have hGpq : 0 ≤ bf G p q := bf_nonneg_of_entries G hGpos p q hp hq
  have hWpos : ∀ i j, 0 ≤ W i j := fun i j => (mul_nonneg hkm.le (hGpos i j)).trans (hlow i j)
  have hWpq : 0 ≤ bf W p q := bf_nonneg_of_entries W hWpos p q hp hq
  have hup' : bf W p q ≤ kp * bf G p q := by
    have := bf_mono W (kp • G) (fun i j => by simpa using hup i j) p q hp hq
    rwa [bf_smul_matrix] at this
  have hlowp : km * qf G p ≤ qf W p := by
    have := bf_mono (km • G) W (fun i j => by simpa using hlow i j) p p hp hp
    rwa [bf_smul_matrix] at this
  have hlowq : km * qf G q ≤ qf W q := by
    have := bf_mono (km • G) W (fun i j => by simpa using hlow i j) q q hq hq
    rwa [bf_smul_matrix] at this
  have hcs := cauchy_schwarz G hG hpsd p q
  have hGp : 0 ≤ qf G p := hpsd p
  have hGq : 0 ≤ qf G q := hpsd q
  have hkp : 0 ≤ kp * bf G p q := hWpq.trans hup'
  have h1 : (km * bf W p q) ^ 2 ≤ (km * (kp * bf G p q)) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hkm.le hWpq) (mul_le_mul_of_nonneg_left hup' hkm.le) 2
  have h2 : (km * (kp * bf G p q)) ^ 2 ≤ kp ^ 2 * ((km * qf G p) * (km * qf G q)) := by
    have := mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ kp ^ 2 * km ^ 2)
    nlinarith
  have h3 : (km * qf G p) * (km * qf G q) ≤ qf W p * qf W q :=
    mul_le_mul hlowp hlowq (mul_nonneg hkm.le hGq) ((mul_nonneg hkm.le hGp).trans hlowp)
  exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 (sq_nonneg kp)))

end Topimatic.ConePinch

