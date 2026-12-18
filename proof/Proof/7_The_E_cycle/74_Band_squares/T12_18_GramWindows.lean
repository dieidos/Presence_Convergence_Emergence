/- Windows by the margin (§ 7.4), glued by block Gershgorin (T1, `block_gershgorin`, T01_19); serves T5 and T12.
Principal attachment: T12; location: Proof.
Used by the 33 anchors: none. -/
import Proof.«7_The_E_cycle».«74_Band_squares».T12_17_GramBlocks
import Proof.«1_Framework».T01_19_BlockGershgorin

/-! # Windows certified by the Gram certificate, glued by block Gershgorin

On indices `Σ w, Fin (n w)` divided into windows, each diagonal block is known in boxes and carries a
Gram certificate accepted by `gramCheck`; the cross blocks are bounded by `β v w` (in the sense of the
gluing lemma `block_gershgorin`). If `Σ_{v ≠ w} β v w < μ w / 2^P` for every window, the whole matrix is
positive definite. The diagonal hypothesis of the gluing lemma is no longer assumed: it is proved by the
kernel, window by window, from the boxes of the entries.
No `sorry`, no `axiom`, no `native_decide`. -/

open Finset

namespace Topimatic.GramCertificate

/-- `gramCheck_blocks` (T12), on the indices `Fin n`, for a symmetric `W`. -/
theorem gramCheck_sound_fin {n P q b : ℕ} {M R C : ℕ → ℕ → ℤ} {σ μ : ℤ}
    (hc : gramCheck n P q M R (fun _ => σ) (bandC b C) μ = true) (W : Fin n → Fin n → ℝ)
    (hWs : ∀ i j, W i j = W j i)
    (hW : ∀ i j : Fin n, |W i j - (symm M i j : ℝ) / 2 ^ P| ≤ |(symm R i j : ℝ)| / 2 ^ P)
    (x : Fin n → ℝ) :
    (μ : ℝ) / 2 ^ P * ∑ i, x i ^ 2 ≤ ∑ i, ∑ j, W i j * x i * x j := by
  set W' : ℕ → ℕ → ℝ := fun i j => if h : i < n ∧ j < n then W ⟨i, h.1⟩ ⟨j, h.2⟩ else 0 with hW'
  set x' : ℕ → ℝ := fun i => if h : i < n then x ⟨i, h⟩ else 0 with hx'
  have hbox : ∀ i < n, ∀ j < n, |W' i j - (symm M i j : ℝ) / 2 ^ P| ≤ |(symm R i j : ℝ)| / 2 ^ P := by
    intro i hi j hj
    simpa [hW', hi, hj] using hW ⟨i, hi⟩ ⟨j, hj⟩
  have hWs' : ∀ i j, W' i j = W' j i := by
    intro i j
    simp only [hW']
    by_cases h : i < n ∧ j < n
    · rw [dif_pos h, dif_pos ⟨h.2, h.1⟩, hWs]
    · rw [dif_neg h, dif_neg (fun h' => h ⟨h'.2, h'.1⟩)]
  have h := (gramCheck_blocks hc W' hWs' hbox).2 x'
  unfold qform at h
  simp only [Finset.sum_range] at h
  simpa [hW', hx', Fin.is_lt] using h

/-- **Gram windows, glued.** Each window is certified by `gramCheck` on the boxes of its entries; the
cross blocks are bounded by `β`; the gap condition closes the gluing. -/
theorem gram_windows_posDef {κ : Type*} [Fintype κ] [DecidableEq κ] (nw : κ → ℕ) (P q : ℕ)
    (M R C : κ → ℕ → ℕ → ℤ) (σ : κ → ℤ) (μ : κ → ℤ)
    (hc : ∀ w, gramCheck (nw w) P q (M w) (R w) (fun _ => σ w) (bandC (nw w) (C w)) (μ w) = true)
    (W : (Σ w, Fin (nw w)) → (Σ w, Fin (nw w)) → ℝ) (hWs : ∀ p q, W p q = W q p)
    (hbox : ∀ w (i j : Fin (nw w)),
      |W ⟨w, i⟩ ⟨w, j⟩ - (symm (M w) i j : ℝ) / 2 ^ P| ≤ |(symm (R w) i j : ℝ)| / 2 ^ P)
    (β : κ → κ → ℝ)
    (hcross : ∀ (v w : κ), v ≠ w → ∀ x : (Σ w, Fin (nw w)) → ℝ,
      |BlockGershgorin.blockForm W x v w| ≤
        β v w * Real.sqrt (BlockGershgorin.blockSq x v) * Real.sqrt (BlockGershgorin.blockSq x w))
    (hβ0 : ∀ v w, 0 ≤ β v w) (hβ : ∀ v w, β v w = β w v)
    (hgap : ∀ w, ∑ v ∈ univ.erase w, β v w < (μ w : ℝ) / 2 ^ P)
    (x : (Σ w, Fin (nw w)) → ℝ) (hx : x ≠ 0) :
    0 < ∑ p, ∑ q, W p q * x p * x q := by
  refine BlockGershgorin.block_gershgorin W (fun w => (μ w : ℝ) / 2 ^ P) β ?_ hcross hβ0 hβ hgap x hx
  intro w x
  exact gramCheck_sound_fin (hc w) (fun i j => W ⟨w, i⟩ ⟨w, j⟩) (fun i j => hWs _ _) (hbox w) (fun i => x ⟨w, i⟩)


/-- **Gram windows, glued, with the margin `μc`.** Under the same certificates and cross bounds, if
`Σ_{v ≠ w} β v w < μ w / 2^P − μc` for every window, then `μc ‖x‖² ≤ xᵀ W x`. -/
theorem gram_windows_margin {κ : Type*} [Fintype κ] [DecidableEq κ] (nw : κ → ℕ) (P q : ℕ)
    (M R C : κ → ℕ → ℕ → ℤ) (σ : κ → ℤ) (μ : κ → ℤ)
    (hc : ∀ w, gramCheck (nw w) P q (M w) (R w) (fun _ => σ w) (bandC (nw w) (C w)) (μ w) = true)
    (W : (Σ w, Fin (nw w)) → (Σ w, Fin (nw w)) → ℝ) (hWs : ∀ p q, W p q = W q p)
    (hbox : ∀ w (i j : Fin (nw w)),
      |W ⟨w, i⟩ ⟨w, j⟩ - (symm (M w) i j : ℝ) / 2 ^ P| ≤ |(symm (R w) i j : ℝ)| / 2 ^ P)
    (β : κ → κ → ℝ)
    (hcross : ∀ (v w : κ), v ≠ w → ∀ x : (Σ w, Fin (nw w)) → ℝ,
      |BlockGershgorin.blockForm W x v w| ≤
        β v w * Real.sqrt (BlockGershgorin.blockSq x v) * Real.sqrt (BlockGershgorin.blockSq x w))
    (hβ0 : ∀ v w, 0 ≤ β v w) (hβ : ∀ v w, β v w = β w v) (μc : ℝ)
    (hgap : ∀ w, ∑ v ∈ univ.erase w, β v w < (μ w : ℝ) / 2 ^ P - μc)
    (x : (Σ w, Fin (nw w)) → ℝ) :
    μc * ∑ p, x p ^ 2 ≤ ∑ p, ∑ q, W p q * x p * x q := by
  classical
  set V : (Σ w, Fin (nw w)) → (Σ w, Fin (nw w)) → ℝ := fun p q => W p q - if p = q then μc else 0
    with hV
  have hform : ∀ y : (Σ w, Fin (nw w)) → ℝ,
      ∑ p, ∑ q, V p q * y p * y q = ∑ p, ∑ q, W p q * y p * y q - μc * ∑ p, y p ^ 2 := by
    intro y
    simp only [hV, sub_mul, sum_sub_distrib, ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true,
      mul_sum]
    congr 1
    exact sum_congr rfl fun p _ => by ring
  by_cases hx : x = 0
  · subst hx; simp
  have hdiag : ∀ (w : κ) (y : (Σ w, Fin (nw w)) → ℝ),
      ((μ w : ℝ) / 2 ^ P - μc) * BlockGershgorin.blockSq y w ≤ BlockGershgorin.blockForm V y w w := by
    intro w y
    have h := gramCheck_sound_fin (hc w) (fun i j => W ⟨w, i⟩ ⟨w, j⟩) (fun i j => hWs _ _) (hbox w) (fun i => y ⟨w, i⟩)
    have e : BlockGershgorin.blockForm V y w w =
        BlockGershgorin.blockForm W y w w - μc * BlockGershgorin.blockSq y w := by
      simp only [BlockGershgorin.blockForm, BlockGershgorin.blockSq, hV, Sigma.mk.inj_iff, heq_eq_eq,
        true_and, sub_mul, sum_sub_distrib, ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true, mul_sum]
      congr 1
      exact sum_congr rfl fun i _ => by ring
    rw [e, sub_mul]
    simp only [BlockGershgorin.blockForm, BlockGershgorin.blockSq] at h ⊢
    linarith
  have hcrossV : ∀ (v w : κ), v ≠ w → ∀ y : (Σ w, Fin (nw w)) → ℝ,
      |BlockGershgorin.blockForm V y v w| ≤
        β v w * Real.sqrt (BlockGershgorin.blockSq y v) * Real.sqrt (BlockGershgorin.blockSq y w) := by
    intro v w hvw y
    have e : BlockGershgorin.blockForm V y v w = BlockGershgorin.blockForm W y v w := by
      simp only [BlockGershgorin.blockForm, hV, Sigma.mk.inj_iff, hvw, false_and, if_false, sub_zero]
    rw [e]; exact hcross v w hvw y
  have hpos := BlockGershgorin.block_gershgorin V (fun w => (μ w : ℝ) / 2 ^ P - μc) β hdiag hcrossV
    hβ0 hβ hgap x hx
  rw [hform] at hpos
  linarith


end Topimatic.GramCertificate
