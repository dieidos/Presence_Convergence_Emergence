/- The Gram certificate gives T12 its two hypotheses: blocks + rest ⇒ bound on the band (T12_02).
Principal attachment: T12; location: Proof.
Used by the 33 anchors: none. -/
import Proof.«7_The_E_cycle».«74_Band_squares».T12_16_GramCheck
import Proof.«7_The_E_cycle».«74_Band_squares».T12_02_SchurBounds

/-! # T12 · The Gram certificate: blocks + rest ⇒ bound, checked by the kernel

A Gram certificate gives T12 its two hypotheses, in integers.
* **Blocks.** With a uniform shift `σ` and a factor `C` carried by the band `k ≤ i < k + b`, the matrix
  `T = σ I + Cᵀ C` satisfies `BlockSum b n T σ`: `T − σ I` is the sum of the rank-one squares
  `c_k c_kᵀ`, each on `b` consecutive terms (Proposition 7.4.a). For `b = n` there is no band condition.
* **Rest.** On the boxes of the entries, every row of `W − T` has `Σ_j |W i j − T i j| ≤ (σ − μ) / 2^P`:
  this is what `gramCheck` verifies, with the exact residual `E`.
Then `blocks_low`, `rest_rowsum` and `weyl_bound` (T12_02) give `W ⪰ (μ / 2^P) I`.
No `sorry`, no `axiom`, no `native_decide`. -/

open Finset

namespace Topimatic.GramCertificate

/-- The factor restricted to the band `k ≤ i < k + b` (outside, zero by construction). -/
def bandC (b : ℕ) (C : ℕ → ℕ → ℤ) (k i : ℕ) : ℤ := if k ≤ i ∧ i < k + b then C k i else 0

theorem listSum_range (f : ℕ → ℝ) (n : ℕ) : ((List.range n).map f).sum = ∑ k ∈ range n, f k := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

/-- A rank-one square `c cᵀ` is positive semidefinite. -/
theorem qform_rank_one_nonneg (c : ℕ → ℝ) (N : ℕ) (x : ℕ → ℝ) :
    0 ≤ qform N (fun i j => c i * c j) x := by
  have h : qform N (fun i j => c i * c j) x = (∑ i ∈ range N, c i * x i) ^ 2 := by
    unfold qform
    rw [sq, sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [h]; exact sq_nonneg _

/-- **T12 · The Gram certificate, blocks and bound.** If `gramCheck` accepts a uniform shift `σ` and a
factor carried by the band of width `b`, then for every symmetric `W` in the boxes:
`T = σ I + Cᵀ C` is a sum of blocks on `b` consecutive terms (`BlockSum`), and `W ⪰ (μ / 2^P) I`. -/
theorem gramCheck_blocks {n P q b : ℕ} {M R C : ℕ → ℕ → ℤ} {σ μ : ℤ}
    (hc : gramCheck n P q M R (fun _ => σ) (bandC b C) μ = true) (W : ℕ → ℕ → ℝ)
    (hWs : ∀ i j, W i j = W j i)
    (hW : ∀ i < n, ∀ j < n, |W i j - (symm M i j : ℝ) / 2 ^ P| ≤ |(symm R i j : ℝ)| / 2 ^ P) :
    BlockSum b n (fun i j => (if i = j then (σ : ℝ) / 2 ^ P else 0) +
        ∑ k ∈ range n, (bandC b C k i : ℝ) / 2 ^ q * ((bandC b C k j : ℝ) / 2 ^ q)) ((σ : ℝ) / 2 ^ P) ∧
      ∀ x, (μ : ℝ) / 2 ^ P * ∑ i ∈ range n, x i ^ 2 ≤ qform n W x := by
  set D : ℝ := 2 ^ P with hD
  set Q : ℝ := 4 ^ q with hQ
  have hD0 : 0 < D := by positivity
  have hQ0 : 0 < Q := by positivity
  have hQ2 : Q = (2 ^ q) ^ 2 := by rw [hQ, ← pow_mul, mul_comm, pow_mul]; norm_num
  set E : ℕ → ℕ → ℤ := resid n P q M (fun _ => σ) (bandC b C) with hEdef
  set c : ℕ → ℕ → ℝ := fun k i => (bandC b C k i : ℝ) / 2 ^ q with hc'
  set T : ℕ → ℕ → ℝ := fun i j => (if i = j then (σ : ℝ) / D else 0) + ∑ k ∈ range n, c k i * c k j
    with hT
  -- blocks
  have hblocks : BlockSum b n T ((σ : ℝ) / D) := by
    refine ⟨(List.range n).map (fun k => (k, fun i j => c k i * c k j)), ?_, ?_⟩
    · intro p hp
      obtain ⟨k, -, rfl⟩ := List.mem_map.mp hp
      refine ⟨fun i j hij => ?_, fun N x => qform_rank_one_nonneg (c k) N x⟩
      have hi : c k i ≠ 0 := left_ne_zero_of_mul hij
      have hj : c k j ≠ 0 := right_ne_zero_of_mul hij
      have bi : bandC b C k i ≠ 0 := fun h => hi (by simp [hc', h])
      have bj : bandC b C k j ≠ 0 := fun h => hj (by simp [hc', h])
      have h1 : k ≤ i ∧ i < k + b := by
        by_contra h; exact bi (by simp [bandC, h])
      have h2 : k ≤ j ∧ j < k + b := by
        by_contra h; exact bj (by simp [bandC, h])
      exact ⟨h1.1, h1.2, h2.1, h2.2⟩
    · intro i _ j _
      rw [List.map_map, listSum_range]
      simp only [hT, Function.comp]
      split_ifs <;> ring
  -- the row check, over the reals
  have hrow : ∀ i < n, ∑ j ∈ range n, (|(symm R i j : ℝ)| / D + |(E i j : ℝ)| / (D * Q)) ≤
      ((σ : ℝ) - μ) / D := by
    intro i hi
    have h := (allBelow_iff _ n).mp hc i hi
    rw [decide_eq_true_eq] at h
    unfold rowMargin at h
    rw [sumTo_eq] at h
    have h' : ((μ * 4 ^ q : ℤ) : ℝ) ≤ ((σ * 4 ^ q - ∑ j ∈ range n,
        (|symm R i j| * 4 ^ q + |resid n P q M (fun _ => σ) (bandC b C) i j|) : ℤ) : ℝ) := by
      exact_mod_cast h
    push_cast at h'
    rw [← hQ] at h'
    have hsum : ∑ j ∈ range n, (|(symm R i j : ℝ)| / D + |(E i j : ℝ)| / (D * Q)) =
        (∑ j ∈ range n, (|(symm R i j : ℝ)| * Q + |(E i j : ℝ)|)) / (D * Q) := by
      rw [sum_div]
      exact sum_congr rfl fun j _ => by field_simp
    have hσ : ((σ : ℝ) - μ) / D = ((σ : ℝ) - μ) * Q / (D * Q) := by field_simp
    rw [hsum, hσ, div_le_div_iff_of_pos_right (mul_pos hD0 hQ0)]
    have : ∑ j ∈ range n, (|(symm R i j : ℝ)| * Q + |(E i j : ℝ)|) ≤ (σ - μ) * Q := by
      simp only [hEdef] at h' ⊢; linarith
    linarith
  -- the midpoint is `T` plus the residual
  have hdec : ∀ i j, (symm M i j : ℝ) / D = T i j + (E i j : ℝ) / (D * Q) := by
    intro i j
    have hE : (E i j : ℝ) = ((symm M i j : ℝ) - (if i = j then (σ : ℝ) else 0)) * Q -
        D * ∑ k ∈ range n, (bandC b C k i : ℝ) * (bandC b C k j : ℝ) := by
      simp only [hEdef, resid, gram, sumTo_eq]
      push_cast
      rw [hQ, hD]
    have hcc : ∑ k ∈ range n, c k i * c k j =
        (∑ k ∈ range n, (bandC b C k i : ℝ) * (bandC b C k j : ℝ)) / Q := by
      rw [sum_div, hQ2]
      exact sum_congr rfl fun k _ => by simp only [hc']; field_simp
    simp only [hT]
    rw [hcc, hE]
    split_ifs <;> field_simp <;> ring
  -- the rest
  have hTs : ∀ i j, T i j = T j i := by
    intro i j
    simp only [hT]
    by_cases h : i = j
    · subst h; rfl
    · rw [if_neg h, if_neg (Ne.symm h), zero_add, zero_add]
      exact sum_congr rfl fun k _ => mul_comm _ _
  have hsymR : ∀ i j, W i j - T i j = W j i - T j i := fun i j => by rw [hWs, hTs]
  have hr : ∀ i < n, ∑ j ∈ range n, |W i j - T i j| ≤ ((σ : ℝ) - μ) / D := by
    intro i hi
    refine le_trans (sum_le_sum fun j hj => ?_) (hrow i hi)
    have hb := hW i hi j (mem_range.mp hj)
    have e : W i j - T i j = (W i j - (symm M i j : ℝ) / D) + (E i j : ℝ) / (D * Q) := by
      rw [hdec]; ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add hb (le_of_eq ?_))
    rw [abs_div, abs_of_pos (mul_pos hD0 hQ0)]
  refine ⟨hblocks, fun x => ?_⟩
  have h := BandSchur.weyl_bound n W T ((σ : ℝ) / D) (((σ : ℝ) - μ) / D)
    (BandSchur.blocks_low b T _ hblocks) (BandSchur.rest_rowsum n _ hsymR _ hr) x
  have e : (σ : ℝ) / D - ((σ : ℝ) - μ) / D = (μ : ℝ) / D := by ring
  rwa [e] at h

/-- The Weil form of two wheels, `Q_S(F_a, F_b) = Σ_ρ F_a(γ_ρ) F_b(γ_ρ)` (real part), `F_c = g(· − c) + g(· + c)`. -/
noncomputable def wheelForm {ι : Type*} (Z : Spectrum ι) (S a b : ℝ) : ℝ :=
  ∑' i, ((g S (Z.γ i - a) + g S (Z.γ i + a)) * (g S (Z.γ i - b) + g S (Z.γ i + b))).re

/-- The matrix of the smoothed density on wheels is symmetric (`mul_comm`, term by term). -/
theorem wheelForm_symm {ι : Type*} (Z : Spectrum ι) (S a b : ℝ) : wheelForm Z S a b = wheelForm Z S b a :=
  tsum_congr fun i => by rw [mul_comm]


end Topimatic.GramCertificate
