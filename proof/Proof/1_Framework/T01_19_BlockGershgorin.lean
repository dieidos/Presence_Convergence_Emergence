/- Principal attachment: T1; location: Proof.
Used by the 33 anchors: none (the gluing lemma, block Gershgorin, of § 2.2). -/
import Mathlib

/-! # The gluing lemma (block Gershgorin)

Let `W` be a real matrix on the indices `Σ w, b w`, divided into blocks `W_vw`. Suppose each diagonal
block satisfies `W_ww ⪰ μ_w I`, each cross block is bounded by `β_vw` (`|xᵀ W_vw y| ≤ β_vw ‖x‖ ‖y‖`,
the best `β_vw` being the operator norm `‖W_vw‖`), with `β` symmetric, and `Σ_{v ≠ w} β_vw < μ_w` for
every `w`. Then `xᵀ W x > 0` for every `x ≠ 0`: `W` is positive definite.
Proof: bound `xᵀWx` from below block by block, then apply `2ab ≤ a² + b²` to the cross blocks.
No `sorry`, no `axiom`. -/

open Finset

namespace Topimatic.BlockGershgorin

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {b : κ → Type*} [∀ w, Fintype (b w)]

/-- The pairing of the block `W_vw` with the restrictions of `x` to the blocks `v` and `w`. -/
def blockForm (W : (Σ w, b w) → (Σ w, b w) → ℝ) (x : (Σ w, b w) → ℝ) (v w : κ) : ℝ :=
  ∑ i : b v, ∑ j : b w, W ⟨v, i⟩ ⟨w, j⟩ * x ⟨v, i⟩ * x ⟨w, j⟩

/-- The squared norm of the restriction of `x` to the block `w`. -/
def blockSq (x : (Σ w, b w) → ℝ) (w : κ) : ℝ := ∑ i : b w, x ⟨w, i⟩ ^ 2

omit [DecidableEq κ] in
lemma form_eq_sum_blocks (W : (Σ w, b w) → (Σ w, b w) → ℝ) (x : (Σ w, b w) → ℝ) :
    ∑ p, ∑ q, W p q * x p * x q = ∑ v, ∑ w, blockForm W x v w := by
  unfold blockForm
  simp only [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun v _ => Finset.sum_comm

omit [Fintype κ] [DecidableEq κ] in
lemma blockSq_nonneg (x : (Σ w, b w) → ℝ) (w : κ) : 0 ≤ blockSq x w :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- **The gluing lemma (block Gershgorin).** -/
theorem block_gershgorin (W : (Σ w, b w) → (Σ w, b w) → ℝ) (μ : κ → ℝ) (β : κ → κ → ℝ)
    (hdiag : ∀ (w : κ) (x : (Σ w, b w) → ℝ), μ w * blockSq x w ≤ blockForm W x w w)
    (hcross : ∀ (v w : κ), v ≠ w → ∀ x : (Σ w, b w) → ℝ,
      |blockForm W x v w| ≤ β v w * Real.sqrt (blockSq x v) * Real.sqrt (blockSq x w))
    (hβ0 : ∀ v w, 0 ≤ β v w) (hβ : ∀ v w, β v w = β w v)
    (hgap : ∀ w, ∑ v ∈ univ.erase w, β v w < μ w)
    (x : (Σ w, b w) → ℝ) (hx : x ≠ 0) :
    0 < ∑ p, ∑ q, W p q * x p * x q := by
  set n : κ → ℝ := fun w => Real.sqrt (blockSq x w) with hn
  have hn2 : ∀ w, n w ^ 2 = blockSq x w := fun w => Real.sq_sqrt (blockSq_nonneg x w)
  -- each cross block is at least `−β_vw (n_v² + n_w²)/2`
  have hoff : ∀ v w, v ≠ w → -(β v w * (blockSq x v + blockSq x w) / 2) ≤ blockForm W x v w := by
    intro v w hvw
    have h1 := neg_abs_le (blockForm W x v w)
    have h2 := hcross v w hvw x
    have h3 : n v * n w ≤ (blockSq x v + blockSq x w) / 2 := by
      rw [← hn2 v, ← hn2 w]; nlinarith [sq_nonneg (n v - n w)]
    have h4 : β v w * (n v * n w) ≤ β v w * ((blockSq x v + blockSq x w) / 2) :=
      mul_le_mul_of_nonneg_left h3 (hβ0 v w)
    have h5 : β v w * Real.sqrt (blockSq x v) * Real.sqrt (blockSq x w) = β v w * (n v * n w) := by
      simp only [hn]; ring
    linarith
  -- the sum of the cross lower bounds, regrouped by block
  have hswap : ∑ v, ∑ w ∈ univ.erase v, β v w * (blockSq x v + blockSq x w) / 2
      = ∑ w, (∑ v ∈ univ.erase w, β v w) * blockSq x w := by
    have hsplit : ∑ v, ∑ w ∈ univ.erase v, β v w * (blockSq x v + blockSq x w) / 2
        = (∑ v, ∑ w ∈ univ.erase v, β v w * blockSq x v) / 2
          + (∑ v, ∑ w ∈ univ.erase v, β v w * blockSq x w) / 2 := by
      rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun w _ => by ring
    -- off-diagonal sums as sums over all pairs with an indicator
    have hind : ∀ f : κ → κ → ℝ, ∑ v, ∑ w ∈ univ.erase v, f v w
        = ∑ v, ∑ w, if v = w then 0 else f v w := by
      intro f
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← Finset.add_sum_erase univ _ (mem_univ v), if_pos rfl, zero_add]
      exact Finset.sum_congr rfl fun w hw => by rw [if_neg (Ne.symm (ne_of_mem_erase hw))]
    have hA : ∑ v, ∑ w ∈ univ.erase v, β v w * blockSq x v
        = ∑ w, (∑ v ∈ univ.erase w, β v w) * blockSq x w := by
      rw [hind]
      have : ∀ w, (∑ v ∈ univ.erase w, β v w) * blockSq x w
          = ∑ v ∈ univ.erase w, β w v * blockSq x w := by
        intro w; rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun v _ => by rw [hβ]
      simp only [this]
      rw [hind (fun w v => β w v * blockSq x w)]
    have hB : ∑ v, ∑ w ∈ univ.erase v, β v w * blockSq x w
        = ∑ w, (∑ v ∈ univ.erase w, β v w) * blockSq x w := by
      rw [hind]
      have : ∀ w, (∑ v ∈ univ.erase w, β v w) * blockSq x w
          = ∑ v ∈ univ.erase w, β v w * blockSq x w := fun w => Finset.sum_mul _ _ _
      simp only [this]
      rw [hind (fun w v => β v w * blockSq x w), Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
      by_cases h : v = w
      · rw [if_pos h, if_pos h.symm]
      · rw [if_neg h, if_neg (Ne.symm h)]
    rw [hsplit, hA, hB]; ring
  -- the lower bound `Σ_w (μ_w − Σ_{v≠w} β_vw) n_w²`
  have hlow : ∑ w, (μ w - ∑ v ∈ univ.erase w, β v w) * blockSq x w
      ≤ ∑ p, ∑ q, W p q * x p * x q := by
    rw [form_eq_sum_blocks]
    have hrow : ∀ v, μ v * blockSq x v - ∑ w ∈ univ.erase v, β v w * (blockSq x v + blockSq x w) / 2
        ≤ ∑ w, blockForm W x v w := by
      intro v
      rw [← Finset.add_sum_erase univ _ (mem_univ v)]
      have hd := hdiag v x
      have ho : -(∑ w ∈ univ.erase v, β v w * (blockSq x v + blockSq x w) / 2)
          ≤ ∑ w ∈ univ.erase v, blockForm W x v w := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun w hw => ?_
        have := hoff v w (Ne.symm (ne_of_mem_erase hw))
        linarith
      linarith
    have := Finset.sum_le_sum fun v (_ : v ∈ univ) => hrow v
    rw [Finset.sum_sub_distrib, hswap, ← Finset.sum_sub_distrib] at this
    refine le_trans (le_of_eq ?_) this
    exact Finset.sum_congr rfl fun w _ => by ring
  -- some block of `x` is nonzero
  obtain ⟨p, hp⟩ : ∃ p, x p ≠ 0 := by
    by_contra h; push Not at h; exact hx (funext h)
  have hpos : 0 < blockSq x p.1 :=
    Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨p.2, mem_univ _, by simpa using pow_pos (abs_pos.mpr hp) 2⟩
  refine lt_of_lt_of_le ?_ hlow
  refine Finset.sum_pos' (fun w _ => mul_nonneg (by linarith [hgap w]) (blockSq_nonneg x w))
    ⟨p.1, mem_univ _, mul_pos (by linarith [hgap p.1]) hpos⟩


end Topimatic.BlockGershgorin
