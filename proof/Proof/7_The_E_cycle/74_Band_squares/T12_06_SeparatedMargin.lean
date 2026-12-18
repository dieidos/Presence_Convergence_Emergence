/- Principal attachment: T12; location: Proof.
Used by the 33 anchors: none (outside the closure of the 33 anchors).
Role: support of T12, attached to its link of the schema path; not a proved step of the path. -/
import Proof.«7_The_E_cycle».«74_Band_squares».T12_05_DenseBlocks

/-! The margin of a block with separated centres, as a function of three numbers: the width `S`, the
radius `δ` within which each centre has its witness zero, the minimal gap `g` between two centres.

* `separated_margin`: diagonal dominance of the witness table, with margin
  `m = exp(−δ²/(2S²)) − (card − 1)·exp(−(g − δ)²/(2S²))`;
* `separated_block_blessed`: under Platt–Trudgian and Trudgian's count, if `2δ < g` and `m ≥ 0`,
  `(m² − ε_S(L)·card)·Σ v² ≤ Q(G)`, for arbitrary signs.

The margin depends only on `δ/S`, `g/S` and the number of terms: the width follows the gap
between zeros. The factor `card − 1` is crude (it counts every neighbour at the same price). -/

noncomputable section

open Matrix Topimatic

namespace Topimatic.SeparatedMargin

open RigidityFull Precision TauMuBounds DenseBlocks

variable {ι n : Type*} [Fintype n] [DecidableEq n]

/-- **The margin of a block with separated centres.** -/
theorem separated_margin (Z : Spectrum ι) {S δ g : ℝ} (hS : 0 < S) (_hδ : 0 ≤ δ) (hδg : δ ≤ g)
    (c : n → ℝ) (z : n → ι) (hprox : ∀ k, |(Z.γ (z k)).re - c k| ≤ δ)
    (hsep : ∀ k l, k ≠ l → g ≤ |c k - c l|) (k : n) :
    Real.exp (-(δ ^ 2) / (2 * S ^ 2))
        - ((Fintype.card n : ℝ) - 1) * Real.exp (-((g - δ) ^ 2) / (2 * S ^ 2))
      ≤ Mw Z S c z k k - 1 / 2 * ∑ l, (|offDiag (Mw Z S c z) k l| + |offDiag (Mw Z S c z) l k|) := by
  have hS2 : (0 : ℝ) < 2 * S ^ 2 := by positivity
  set b : ℝ := Real.exp (-((g - δ) ^ 2) / (2 * S ^ 2)) with hb
  have hb0 : 0 ≤ b := (Real.exp_pos _).le
  -- the diagonal
  have hdiag : Real.exp (-(δ ^ 2) / (2 * S ^ 2)) ≤ Mw Z S c z k k := by
    unfold Mw
    refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ hS2.le)
    have h1 : ((Z.γ (z k)).re - c k) ^ 2 ≤ δ ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hprox k) 2
    linarith
  -- off the diagonal: a witness is far from the other centres
  have hoff : ∀ a l : n, a ≠ l → Mw Z S c z a l ≤ b := by
    intro a l hal
    unfold Mw
    refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ hS2.le)
    have h1 : g - δ ≤ |(Z.γ (z a)).re - c l| := by
      have h2 : |c a - c l| ≤ |c a - (Z.γ (z a)).re| + |(Z.γ (z a)).re - c l| :=
        abs_sub_le _ _ _
      have h3 : |c a - (Z.γ (z a)).re| ≤ δ := by rw [abs_sub_comm]; exact hprox a
      linarith [hsep a l hal]
    have h4 : (g - δ) ^ 2 ≤ ((Z.γ (z a)).re - c l) ^ 2 := by
      rw [← sq_abs ((Z.γ (z a)).re - c l)]
      exact pow_le_pow_left₀ (by linarith) h1 2
    linarith
  have hpos : ∀ a l : n, 0 ≤ Mw Z S c z a l := fun a l => (Real.exp_pos _).le
  have hterm : ∀ l, |offDiag (Mw Z S c z) k l| + |offDiag (Mw Z S c z) l k|
      ≤ 2 * b - (if l = k then 2 * b else 0) := by
    intro l
    unfold offDiag
    by_cases h : l = k
    · subst h; simp
    · have h' : k ≠ l := fun e => h e.symm
      rw [if_neg h, if_neg h', if_neg h, abs_of_nonneg (hpos _ _), abs_of_nonneg (hpos _ _)]
      linarith [hoff k l h', hoff l k h]
  have hsum : ∑ l, (|offDiag (Mw Z S c z) k l| + |offDiag (Mw Z S c z) l k|)
      ≤ ((Fintype.card n : ℝ) - 1) * (2 * b) := by
    refine (Finset.sum_le_sum fun l _ => hterm l).trans (le_of_eq ?_)
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_ite_eq' Finset.univ k]
    simp only [Finset.mem_univ, if_true, Finset.card_univ, nsmul_eq_mul]
    ring
  linarith

/-- **The block with separated centres is blessed.** -/
theorem separated_block_blessed (Z : Spectrum ι) {ν : ℝ → ℝ} {H S L δ g : ℝ} (hPT : PlattTrudgian Z H)
    (hC : TrudgianWindowCount Z ν H) (hS : 0 < S) (hL : 0 ≤ L)
    (hν : ∀ j : ℕ, 0 ≤ ν (H + j))
    (hsum : Summable (fun j : ℕ => ν (H + j) * Real.exp (-(L + j) ^ 2 / S ^ 2)))
    (hδ : 0 ≤ δ) (hδg : 2 * δ < g)
    (c : n → ℝ) (hc : ∀ k, |c k| ≤ H - L) (z : n → ι)
    (hzH : ∀ k, |(Z.γ (z k)).re| ≤ H) (hprox : ∀ k, |(Z.γ (z k)).re - c k| ≤ δ)
    (hsep : ∀ k l, k ≠ l → g ≤ |c k - c l|)
    (hm : 0 ≤ Real.exp (-(δ ^ 2) / (2 * S ^ 2))
        - ((Fintype.card n : ℝ) - 1) * Real.exp (-((g - δ) ^ 2) / (2 * S ^ 2))) (v : n → ℝ) :
    ((Real.exp (-(δ ^ 2) / (2 * S ^ 2))
        - ((Fintype.card n : ℝ) - 1) * Real.exp (-((g - δ) ^ 2) / (2 * S ^ 2))) ^ 2
      - thmQV_eps ν H S L * (Fintype.card n : ℝ)) * ∑ k, v k ^ 2 ≤ quad (Wm Z S c) v := by
  have hz : Function.Injective z := by
    intro a l hal
    by_contra hne
    have h1 := hsep a l hne
    have h2 : |c a - c l| ≤ |c a - (Z.γ (z a)).re| + |(Z.γ (z a)).re - c l| := abs_sub_le _ _ _
    have h3 : |c a - (Z.γ (z a)).re| ≤ δ := by rw [abs_sub_comm]; exact hprox a
    have h4 : |(Z.γ (z a)).re - c l| ≤ δ := by rw [hal]; exact hprox l
    linarith
  exact blessed_of_sigma Z hPT hC hS hL hν hsum c hc z hz hzH
    (fun w => sum_sq_mulVec_ge (Mw Z S c z) hm
      (fun k => separated_margin Z hS hδ (by linarith) c z hprox hsep k) w) v

end Topimatic.SeparatedMargin

