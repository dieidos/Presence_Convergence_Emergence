/- Principal attachment: T7; location: Proof.
Used by the 33 anchors: none (outside the closure of the 33 anchors).
Role: support of T7, attached to its link of the schema path; not a proved step of the path. -/
import Proof.«5_The_P_cycle».«53_Returning_readings».T07_16_ConeCross
import Proof.«7_The_E_cycle».«74_Band_squares».T12_11_SeparatedBlocksFinal
import Proof.«5_The_P_cycle».«53_Returning_readings».T07_22_IntermediateAnyBlock

/-! The cross term of ζ on the cone: two demands of the same sign held together.

`Proof/5_The_P_cycle/53_Returning_readings/T07_16_ConeCross.lean` names the two jaws of the cone: the cross term `pᵀWq`, and XOR, the
form of the difference. An entry of the prime matrix is the smoothed density read at the centre of two
terms, `k_S((c_i + c_j)/2)`, damped by the geometric factor (`Wm_apply`). So the cross term of
two demands of the cone is governed by the one-term smoothed density at the centres. (The MAND of the
root, `AliciaHeart.mandDiagonal`, is another object: the return of an occurrence under the
mirror. Nothing here concerns it.)

* `smoothedDensity_high`: `S/(8√π) ≤ k_S(c)` for every `c ≥ height S` (the step of
  `SeparatedBlocksFinal.separated_block_all_widths`, exported);
* `entry_high`: `S/(8√π)·geo ≤ primeMatrix` entry by entry, for centres above `height S`;
* `crossTerm_high_margin`: **the cross term of ζ dominates `S/(8√π)` times the geometric cross
  term**, on the cone, at every width `S > 0`, for centres above `height S`;
* `pinch_of_psd`, `crossTerm_held`: above `Tcone S N`, for all signed demands,
  `crossTerm(p, q)² ≤ qf(p)·qf(q)`.

`height S` is the height of ONE term: it does not depend on the number of terms. The first
five statements are uniform in the number of terms; `crossTerm_held` is not (`Tcone S N`).

Attachment: T16 (the bracket), T7 (the entry is the smoothed density at the centre), the cone of P-C-E.
No equivalence. No hypothesis on the zeros. -/

noncomputable section

open Matrix Topimatic

namespace Topimatic.IntermediateBlocks

open ConePinch ApproxPinchZeta XorTight EmergenceReturn RigidityFull ConeCross EmergenceBound
open SeparatedBlocks SeparatedBlocksFinal

variable {n : Type*} [Fintype n]

/-- The bilinear form, expanded. -/
lemma bf_expand (W : Matrix n n ℝ) (p q : n → ℝ) : bf W p q = ∑ i, ∑ j, p i * q j * W i j := by
  simp only [bf, dotProduct, mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-! ### The cross term above the height of one term -/

/-- **The smoothed density of one term above its height**, at every width. -/
theorem smoothedDensity_high {S c : ℝ} (hS : 0 < S) (hc : height S ≤ c) :
    S / (8 * Real.sqrt Real.pi) ≤ k ZetaSpectrum.spectrum.γ S c := by
  have hq : 0 ≤ S / (2 * Real.sqrt Real.pi) := by positivity
  have hh := height_spec hS
  have hwin := bracket_wins hS
  have hmono := bracket_mono hS (le_refl (1 : ℝ)) hh hc
  have hk := k_ge_bracket ZetaSpectrum.spectrum (c := c) (κ := 1) hS one_pos (by linarith)
  have h1 : S / (2 * Real.sqrt Real.pi) * (1 / 4)
      ≤ S / (2 * Real.sqrt Real.pi) * (bracket S 1 c - 2 * primeB S) :=
    mul_le_mul_of_nonneg_left (by linarith) hq
  have e : S / (8 * Real.sqrt Real.pi) = S / (2 * Real.sqrt Real.pi) * (1 / 4) := by
    field_simp; ring
  rw [e]
  linarith

variable [DecidableEq n]

omit [Fintype n] [DecidableEq n] in
/-- **Entry by entry**: above the height of one term, the prime matrix dominates `S/(8√π)`
times the geometric Gram matrix. -/
theorem entry_high {S : ℝ} (hS : 0 < S) (c : n → ℝ) (hlo : ∀ i, height S ≤ c i) (i j : n) :
    S / (8 * Real.sqrt Real.pi) * geo S c i j ≤ primeMatrix S c i j := by
  rw [primeMatrix_eq_Wm S hS, Wm_apply _ S hS.ne']
  have hk := smoothedDensity_high hS (c := (c i + c j) / 2) (by linarith [hlo i, hlo j])
  have hg : 0 ≤ Real.exp (-((c i - c j) / 2) ^ 2 / S ^ 2) := (Real.exp_pos _).le
  have := mul_le_mul_of_nonneg_left hk hg
  unfold geo
  linarith

omit [DecidableEq n] in
/-- **The cross term of ζ dominates the geometric cross term**, on the cone, at every width, above the
height of one term. Uniform in the number of terms. No hypothesis on the zeros. -/
theorem crossTerm_high_margin {S : ℝ} (hS : 0 < S) (c : n → ℝ) (hlo : ∀ i, height S ≤ c i)
    (p q : n → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) :
    S / (8 * Real.sqrt Real.pi) * bf (geo S c) p q ≤ crossTerm (primeMatrix S c) p q := by
  unfold crossTerm
  rw [bf_expand, bf_expand, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have h := mul_le_mul_of_nonneg_left (entry_high hS c hlo i j) (mul_nonneg (hp i) (hq j))
  linarith



/-! ### The cross term held by the two -/

omit [DecidableEq n] in
/-- For a symmetric nonnegative form, the cross term is held by the two: Cauchy–Schwarz. -/
theorem pinch_of_psd (W : Matrix n n ℝ) (hW : W.IsSymm) (hpsd : ∀ v : n → ℝ, 0 ≤ qf W v)
    (p q : n → ℝ) : bf W p q ^ 2 ≤ qf W p * qf W q := by
  have hexp : ∀ t : ℝ, qf W (fun i => p i + t * q i)
      = qf W q * (t * t) + 2 * bf W p q * t + qf W p := by
    intro t
    have hc := bf_comm W hW q p
    rw [bf_expand W q p, bf_expand W p q] at hc
    rw [qf_expand, qf_expand W q, qf_expand W p, bf_expand]
    have e : ∀ i j, (p i + t * q i) * (p j + t * q j) * W i j
        = q i * q j * W i j * (t * t) + p i * q j * W i j * t + q i * p j * W i j * t
          + p i * p j * W i j := by
      intro i j; ring
    simp_rw [e, Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [hc]
    ring
  have hd := discrim_le_zero (a := qf W q) (b := 2 * bf W p q) (c := qf W p) fun t => by
    rw [← hexp t]; exact hpsd _
  unfold discrim at hd
  nlinarith

omit [DecidableEq n] in
/-- **Above the height `Tcone S N`, the cross term is held by the two**, for all signed demands:
`crossTerm(p, q)² ≤ qf(p)·qf(q)`. This is `xor_high`, said through the cross term. -/
theorem crossTerm_held {S : ℝ} (hS : 0 < S) (c : n → ℝ)
    (h : ∀ i, Tcone S (Fintype.card n) ≤ c i) (p q : n → ℝ) :
    crossTerm (primeMatrix S c) p q ^ 2 ≤ qf (primeMatrix S c) p * qf (primeMatrix S c) q :=
  pinch_of_psd _ (ConePinchZeta.primeMatrix_symm hS c) (fun v => xor_high hS c h v) p q

end Topimatic.IntermediateBlocks

