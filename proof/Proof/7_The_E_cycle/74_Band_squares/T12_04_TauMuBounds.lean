/- Principal attachment: T12; location: Proof.
Used by the 33 anchors: none (outside the closure of the 33 anchors).
Role: support of T12, attached to its link of the schema path; not a proved step of the path. -/
import Proof.«6_The_C_cycle».«64_Collective_reception».A12_02_BudgetA12

/-! The bound on `τ` left open by `BudgetA12.budget_A12`, and two diagonal-dominance lemmas toward the bound on `μ`.

Lineage. `Precision.precision` overlaps Theorem Q (`thmQV_theoremQ`,
`thmQV_corollaryQ1`, file `T01_01_Foundation`), which already states
`Q(G) ≥ Σ_{|Re γ| ≤ H} G(γ)² − ε_S(L)·‖a‖₁²` under the Trudgian count. The bound on `τ` below is
the same `ε_S(L)` (`thmQV_eps`), obtained by the same lemma `thmQV_far_sum`.

* `tail_le`: under `TrudgianWindowCount`, for `|p| ≤ H − L`, `tail Z S H p ≤ thmQV_eps ν H S L`.
* `form_ge_of_dom`, `sum_sq_mulVec_ge`: a diagonally dominant matrix bounds its form, and does not contract.
  No bound on `μ` itself is stated here. -/

noncomputable section

open Matrix Topimatic

namespace Topimatic.TauMuBounds

open RigidityFull Precision

variable {ι n : Type*} [Fintype n] [DecidableEq n]

/-! ### The bound on `τ` -/

omit [Fintype n] [DecidableEq n] in
/-- **The far capture of a translate is at most `ε_S(L)`.** -/
theorem tail_le (Z : Spectrum ι) {ν : ℝ → ℝ} {H S L p : ℝ} (hC : TrudgianWindowCount Z ν H)
    (hS : 0 < S) (hL : 0 ≤ L) (hp : |p| ≤ H - L)
    (hsum : Summable (fun n : ℕ => ν (H + n) * Real.exp (-(L + n) ^ 2 / S ^ 2))) :
    tail Z S H p ≤ thmQV_eps ν H S L := by
  classical
  have hS2 : (0 : ℝ) < S ^ 2 := by positivity
  set w : ℕ → ℝ := fun n => Real.exp (1 / (4 * S ^ 2)) * Real.exp (-(L + n) ^ 2 / S ^ 2) with hw
  have hw0 : ∀ n, 0 ≤ w n := fun n => by positivity
  have hwsum : Summable (fun n : ℕ => ν (H + n) * w n) := by
    refine (hsum.mul_left (Real.exp (1 / (4 * S ^ 2)))).congr fun n => ?_
    simp only [hw]; ring
  have htsw : ∑' n : ℕ, ν (H + n) * w n
      = Real.exp (1 / (4 * S ^ 2)) * ∑' n : ℕ, ν (H + n) * Real.exp (-(L + n) ^ 2 / S ^ 2) := by
    rw [← tsum_mul_left]; congr 1; funext n; simp only [hw]; ring
  set φ : ι → ℝ := fun i => ‖g S (Z.γ i - p)‖ ^ 2 with hφ
  have hφw : ∀ i (n : ℕ), H + n ≤ |(Z.γ i).re| → φ i ≤ w n := by
    intro i n hi
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hb := norm_g_sub_le S p hS.ne' (Z.γ i) (Z.strip i)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hb 2
    have hdist : L + n ≤ |(Z.γ i).re - p| := by
      have h1 : |(Z.γ i).re| - |p| ≤ |(Z.γ i).re - p| := abs_sub_abs_le_abs_sub _ _
      linarith
    have hsq2 : (L + n) ^ 2 ≤ ((Z.γ i).re - p) ^ 2 := by
      rw [← sq_abs ((Z.γ i).re - p)]
      exact pow_le_pow_left₀ (by linarith) hdist 2
    have e : (Real.exp (1 / (8 * S ^ 2))
          * Real.exp (-(((Z.γ i).re - p) ^ 2) * (1 / (2 * S ^ 2)))) ^ 2
        = Real.exp (1 / (4 * S ^ 2)) * Real.exp (-(((Z.γ i).re - p) ^ 2) / S ^ 2) := by
      rw [sq, mul_mul_mul_comm, ← Real.exp_add, ← Real.exp_add]
      congr 2
      · field_simp; ring
      · field_simp; ring
    rw [e] at hsq
    have hmono : Real.exp (-(((Z.γ i).re - p) ^ 2) / S ^ 2)
        ≤ Real.exp (-(L + n) ^ 2 / S ^ 2) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) hS2.le)
    exact hsq.trans (mul_le_mul_of_nonneg_left hmono (Real.exp_pos _).le)
  set f : ι → ℝ := fun i => if |(Z.γ i).re| ≤ H then 0 else ‖g S (Z.γ i - p)‖ ^ 2 with hf
  have hf0 : 0 ≤ f := by
    intro i; simp only [hf, Pi.zero_apply]; split_ifs
    · exact le_rfl
    · positivity
  have hfin : ∀ u : Finset ι, ∑ i ∈ u, f i ≤ 2 * ∑' n : ℕ, ν (H + n) * w n := by
    intro u
    have h1 : ∑ i ∈ u, f i ≤ ∑ i ∈ u.filter (fun i => H < |(Z.γ i).re|), φ i := by
      rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun i _ => ?_
      simp only [hf]
      by_cases hi : |(Z.γ i).re| ≤ H
      · rw [if_pos hi, if_neg (not_lt.mpr hi)]
      · rw [if_neg hi, if_pos (not_le.mp hi)]
    exact h1.trans (thmQV_far_sum Z hC w hw0 hwsum φ hφw _
      (fun i hi => (Finset.mem_filter.mp hi).2))
  have htot := Real.tsum_le_of_sum_le hf0 hfin
  rw [htsw] at htot
  unfold tail thmQV_eps
  linarith

/-! ### Toward the bound on `μ`: diagonal dominance -/

/-- The off-diagonal part of a matrix. -/
def offDiag (M : n → n → ℝ) (k l : n) : ℝ := if l = k then 0 else M k l

/-- **The form of a diagonally dominant matrix.** If, for each row `k`,
`M k k − ½·Σ_l (|offDiag M k l| + |offDiag M l k|) ≥ m`, then `m·Σ v_k² ≤ Σ_k v_k·Σ_l M k l v_l`. -/
lemma form_ge_of_dom (M : n → n → ℝ) {m : ℝ}
    (hdom : ∀ k, m ≤ M k k - 1 / 2 * ∑ l, (|offDiag M k l| + |offDiag M l k|)) (v : n → ℝ) :
    m * ∑ k, v k ^ 2 ≤ ∑ k, v k * ∑ l, M k l * v l := by
  set s : ℝ := ∑ k, v k ^ 2 with hs
  set B : ℝ := ∑ k, v k * ∑ l, M k l * v l with hB
  -- row k: diagonal plus off-diagonal
  have hrow : ∀ k, ∑ l, M k l * v l = M k k * v k + ∑ l, offDiag M k l * v l := by
    intro k
    have : ∀ l, M k l * v l = (if l = k then M k k * v k else 0) + offDiag M k l * v l := by
      intro l
      unfold offDiag
      by_cases h : l = k
      · subst h; simp
      · simp [h]
    rw [Finset.sum_congr rfl fun l _ => this l, Finset.sum_add_distrib,
      Finset.sum_ite_eq' Finset.univ k]
    simp
  have hterm : ∀ k l, -(|offDiag M k l| * ((v k ^ 2 + v l ^ 2) / 2)) ≤ v k * (offDiag M k l * v l) := by
    intro k l
    have h1 : |v k * (offDiag M k l * v l)| ≤ |offDiag M k l| * ((v k ^ 2 + v l ^ 2) / 2) := by
      rw [show v k * (offDiag M k l * v l) = offDiag M k l * (v k * v l) by ring, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      exact abs_le.mpr ⟨by nlinarith [sq_nonneg (v k + v l)], by nlinarith [sq_nonneg (v k - v l)]⟩
    linarith [neg_abs_le (v k * (offDiag M k l * v l))]
  have hswap : ∑ k, ∑ l, |offDiag M k l| * v l ^ 2 = ∑ k, ∑ l, |offDiag M l k| * v k ^ 2 :=
    Finset.sum_comm
  have hB1 : m * s ≤ B := by
    have e1 : B = ∑ k, M k k * v k ^ 2 + ∑ k, ∑ l, v k * (offDiag M k l * v l) := by
      rw [hB, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hrow k, mul_add, Finset.mul_sum]
      ring
    have e2 : ∑ k, ∑ l, -(|offDiag M k l| * ((v k ^ 2 + v l ^ 2) / 2))
        ≤ ∑ k, ∑ l, v k * (offDiag M k l * v l) :=
      Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => hterm k l
    have e3 : ∑ k, ∑ l, -(|offDiag M k l| * ((v k ^ 2 + v l ^ 2) / 2))
        = -(1 / 2) * ∑ k, (∑ l, (|offDiag M k l| + |offDiag M l k|)) * v k ^ 2 := by
      have a1 : ∑ k, ∑ l, -(|offDiag M k l| * ((v k ^ 2 + v l ^ 2) / 2))
          = -(1 / 2) * (∑ k, ∑ l, |offDiag M k l| * v k ^ 2 + ∑ k, ∑ l, |offDiag M k l| * v l ^ 2) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        ring
      rw [a1, hswap, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_add_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      ring
    have e4 : m * s ≤ ∑ k, (M k k - 1 / 2 * ∑ l, (|offDiag M k l| + |offDiag M l k|)) * v k ^ 2 := by
      rw [hs, Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hdom k) (sq_nonneg _)
    have e5 : ∑ k, (M k k - 1 / 2 * ∑ l, (|offDiag M k l| + |offDiag M l k|)) * v k ^ 2
        = ∑ k, M k k * v k ^ 2
          + -(1 / 2) * ∑ k, (∑ l, (|offDiag M k l| + |offDiag M l k|)) * v k ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [e1]
    linarith
  exact hB1

/-- **A diagonally dominant matrix does not contract.** If, for each row `k`,
`M k k − ½·Σ_l (|offDiag M k l| + |offDiag M l k|) ≥ m ≥ 0`, then `m²·Σ v_k² ≤ Σ_k (Σ_l M k l v_l)²`
(the row-sum argument of `BandSchur.rest_rowsum`, on an index type). -/
lemma sum_sq_mulVec_ge (M : n → n → ℝ) {m : ℝ} (hm : 0 ≤ m)
    (hdom : ∀ k, m ≤ M k k - 1 / 2 * ∑ l, (|offDiag M k l| + |offDiag M l k|)) (v : n → ℝ) :
    m ^ 2 * ∑ k, v k ^ 2 ≤ ∑ k, (∑ l, M k l * v l) ^ 2 := by
  set s : ℝ := ∑ k, v k ^ 2 with hs
  set T : ℝ := ∑ k, (∑ l, M k l * v l) ^ 2 with hT
  set B : ℝ := ∑ k, v k * ∑ l, M k l * v l with hB
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun k _ => sq_nonneg _
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun k _ => sq_nonneg _
  have hB1 : m * s ≤ B := form_ge_of_dom M hdom v
  -- Cauchy–Schwarz
  have hcs : B ^ 2 ≤ s * T := by
    have := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset n) v (fun k => ∑ l, M k l * v l)
    simpa [hB, hs, hT] using this
  have hB0 : 0 ≤ m * s := mul_nonneg hm hs0
  have hsq : (m * s) ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ hB0 hB1 2
  rcases hs0.eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]; exact hT0
  · have h : s * (m ^ 2 * s) ≤ s * T := by nlinarith
    exact le_of_mul_le_mul_left h hpos

/-- The witness matrix: the value of the translate centered at `c l` at the witness zero of `k`. -/
def Mw (Z : Spectrum ι) (S : ℝ) (c : n → ℝ) (z : n → ι) (k l : n) : ℝ :=
  Real.exp (-(((Z.γ (z k)).re - c l) ^ 2) / (2 * S ^ 2))

omit [DecidableEq n] in
lemma Gv_real (S : ℝ) (c v : n → ℝ) (x : ℝ) :
    Gv S c v (x : ℂ) = ((∑ l, v l * Real.exp (-((x - c l) ^ 2) / (2 * S ^ 2)) : ℝ) : ℂ) := by
  unfold Gv
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Complex.ofReal_sub, g_ofReal, Complex.ofReal_mul]


end Topimatic.TauMuBounds

