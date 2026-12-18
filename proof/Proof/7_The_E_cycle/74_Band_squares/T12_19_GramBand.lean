/- The Gram certificate on a long band (Observation 7.4.b, 360 wheels), read by T12.
Principal attachment: T12; location: Proof.
Used by the 33 anchors: none. -/
import Proof.«7_The_E_cycle».«74_Band_squares».T12_17_GramBlocks

/-! # T12 · The Gram certificate on a long band: near entries in boxes, far rows bounded

For long stretches only the entries `|i − j| < K` are known in boxes (the midpoints `Mb i d` and radii
`Rb i d` of the entry `(i, i + d)`, `d < K`); beyond, each row carries a bound `far i` of the sum of the
`|W i j|`, `|i − j| ≥ K`. The certificate is a uniform shift `σ` and a factor carried by the band of width
`B ≤ K`. The verifier `gramBandCheck` only visits the window `|i − j| < K` of each row, and the factor on
the `B` terms that meet it: its cost is linear in `n`.

Soundness (`gramBand_blocks`) is T12, as in `gramCheck_blocks`: `σ I + Cᵀ C` is a sum of squares on `B`
consecutive terms (`BlockSum`), and the rest `W − T` is bounded row by row (near entries by the boxes and
the exact residual, far entries by `far`), whence `W ⪰ (μ / 2^P) I` by `weyl_bound` (T12_02).
No `sorry`, no `axiom`, no `native_decide`. -/

open Finset

namespace Topimatic.GramCertificate

/-- The two indices are near: `|i − j| < K`. -/
def near (K i j : ℕ) : Prop := i < j + K ∧ j < i + K

instance (K i j : ℕ) : Decidable (near K i j) := by unfold near; infer_instance

/-- The upper triangle read from the band data: the entry `(i, j)`, `i ≤ j < i + K`. -/
def bandUp (K : ℕ) (Mb : ℕ → ℕ → ℤ) (i j : ℕ) : ℤ := if i ≤ j ∧ j - i < K then Mb i (j - i) else 0

/-- `(Cᵀ C) i j` on the only terms the band can carry, `max i j + 1 − B ≤ k ≤ min i j`. -/
def gramW (B : ℕ) (C : ℕ → ℕ → ℤ) (i j : ℕ) : ℤ :=
  sumTo (fun t => bandC B C (max i j + 1 - B + t) i * bandC B C (max i j + 1 - B + t) j)
    (min i j + 1 - (max i j + 1 - B))

/-- The exact residual on the band. -/
def residB (P q K B : ℕ) (Mb : ℕ → ℕ → ℤ) (σ : ℤ) (C : ℕ → ℕ → ℤ) (i j : ℕ) : ℤ :=
  (symm (bandUp K Mb) i j - if i = j then σ else 0) * 4 ^ q - 2 ^ P * gramW B C i j

/-- The margin of the row `i` (units `2^-(P + 2q)`): only the window `|i − j| < K` is visited. -/
def rowMarginB (n P q K B : ℕ) (Mb Rb : ℕ → ℕ → ℤ) (far : ℕ → ℤ) (σ : ℤ) (C : ℕ → ℕ → ℤ) (i : ℕ) : ℤ :=
  σ * 4 ^ q - sumTo (fun t => |symm (bandUp K Rb) i (i + 1 - K + t)| * 4 ^ q +
      |residB P q K B Mb σ C i (i + 1 - K + t)|) (min n (i + K) - (i + 1 - K)) - far i * 4 ^ q

/-- **The band verifier.** -/
def gramBandCheck (n P q K B : ℕ) (Mb Rb : ℕ → ℕ → ℤ) (far : ℕ → ℤ) (σ : ℤ) (C : ℕ → ℕ → ℤ)
    (μ : ℤ) : Bool :=
  allBelow (fun i => decide (μ * 4 ^ q ≤ rowMarginB n P q K B Mb Rb far σ C i)) n

theorem sumTo_shift (f : ℕ → ℤ) (lo hi : ℕ) :
    sumTo (fun t => f (lo + t)) (hi - lo) = ∑ j ∈ Ico lo hi, f j := by
  rw [sumTo_eq, sum_Ico_eq_sum_range]

/-- The band factor only meets the terms `max i j + 1 − B ≤ k ≤ min i j`. -/
theorem gramW_eq (n B : ℕ) (C : ℕ → ℕ → ℤ) {i j : ℕ} (hi : i < n) (hj : j < n) :
    gramW B C i j = gram n (bandC B C) i j := by
  unfold gramW gram
  rw [sumTo_shift (fun k => bandC B C k i * bandC B C k j), sumTo_eq]
  refine sum_subset (fun k hk => ?_) (fun k hk hk' => ?_)
  · rw [mem_Ico] at hk; rw [mem_range]; omega
  · rw [mem_Ico] at hk'
    unfold bandC
    by_cases h1 : k ≤ i ∧ i < k + B
    · by_cases h2 : k ≤ j ∧ j < k + B
      · exact absurd ⟨by omega, by omega⟩ hk'
      · rw [if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]

/-- The near indices of a row are the window `[i + 1 − K, min n (i + K))`. -/
theorem near_filter (n K i : ℕ) (_hK : 0 < K) :
    (range n).filter (fun j => near K i j) = Ico (i + 1 - K) (min n (i + K)) := by
  ext j; simp only [mem_filter, mem_range, mem_Ico, near]; omega

/-- **T12 · The Gram certificate on a long band.** If `gramBandCheck` accepts, then for every symmetric
`W` whose near entries lie in the boxes and whose far rows are bounded by `far`: `σ I + Cᵀ C` is a sum of
blocks on `B` consecutive terms, and `W ⪰ (μ / 2^P) I`. -/
theorem gramBand_blocks {n P q K B : ℕ} {Mb Rb C : ℕ → ℕ → ℤ} {far : ℕ → ℤ} {σ μ : ℤ}
    (hBK : B ≤ K) (hB : 0 < B)
    (hc : gramBandCheck n P q K B Mb Rb far σ C μ = true) (W : ℕ → ℕ → ℝ)
    (hWs : ∀ i j, W i j = W j i)
    (hnear : ∀ i < n, ∀ j < n, near K i j →
      |W i j - (symm (bandUp K Mb) i j : ℝ) / 2 ^ P| ≤ |(symm (bandUp K Rb) i j : ℝ)| / 2 ^ P)
    (hfar : ∀ i < n, ∑ j ∈ (range n).filter (fun j => ¬ near K i j), |W i j| ≤ (far i : ℝ) / 2 ^ P) :
    BlockSum B n (fun i j => (if i = j then (σ : ℝ) / 2 ^ P else 0) +
        ∑ k ∈ range n, (bandC B C k i : ℝ) / 2 ^ q * ((bandC B C k j : ℝ) / 2 ^ q)) ((σ : ℝ) / 2 ^ P) ∧
      ∀ x, (μ : ℝ) / 2 ^ P * ∑ i ∈ range n, x i ^ 2 ≤ qform n W x := by
  have hK : 0 < K := lt_of_lt_of_le hB hBK
  set D : ℝ := 2 ^ P with hD
  set Q : ℝ := 4 ^ q with hQ
  have hD0 : 0 < D := by positivity
  have hQ0 : 0 < Q := by positivity
  have hQ2 : Q = (2 ^ q) ^ 2 := by rw [hQ, ← pow_mul, mul_comm, pow_mul]; norm_num
  set c : ℕ → ℕ → ℝ := fun k i => (bandC B C k i : ℝ) / 2 ^ q with hc'
  set T : ℕ → ℕ → ℝ := fun i j => (if i = j then (σ : ℝ) / D else 0) + ∑ k ∈ range n, c k i * c k j
    with hT
  -- blocks (as in `gramCheck_blocks`)
  have hblocks : BlockSum B n T ((σ : ℝ) / D) := by
    refine ⟨(List.range n).map (fun k => (k, fun i j => c k i * c k j)), ?_, ?_⟩
    · intro p hp
      obtain ⟨k, -, rfl⟩ := List.mem_map.mp hp
      refine ⟨fun i j hij => ?_, fun N x => qform_rank_one_nonneg (c k) N x⟩
      have hi : c k i ≠ 0 := left_ne_zero_of_mul hij
      have hj : c k j ≠ 0 := right_ne_zero_of_mul hij
      have bi : bandC B C k i ≠ 0 := fun h => hi (by simp [hc', h])
      have bj : bandC B C k j ≠ 0 := fun h => hj (by simp [hc', h])
      have h1 : k ≤ i ∧ i < k + B := by
        by_contra h; exact bi (by simp [bandC, h])
      have h2 : k ≤ j ∧ j < k + B := by
        by_contra h; exact bj (by simp [bandC, h])
      exact ⟨h1.1, h1.2, h2.1, h2.2⟩
    · intro i _ j _
      rw [List.map_map, listSum_range]
      simp only [hT, Function.comp]
      split_ifs <;> ring
  set E : ℕ → ℕ → ℤ := residB P q K B Mb σ C with hEdef
  -- the midpoint is `T` plus the residual, on the indices below `n`
  have hdec : ∀ i < n, ∀ j < n, (symm (bandUp K Mb) i j : ℝ) / D = T i j + (E i j : ℝ) / (D * Q) := by
    intro i hi j hj
    have hE : (E i j : ℝ) = ((symm (bandUp K Mb) i j : ℝ) - (if i = j then (σ : ℝ) else 0)) * Q -
        D * ∑ k ∈ range n, (bandC B C k i : ℝ) * (bandC B C k j : ℝ) := by
      simp only [hEdef, residB]
      rw [gramW_eq n B C hi hj]
      simp only [gram, sumTo_eq]
      push_cast
      rw [hQ, hD]
    have hcc : ∑ k ∈ range n, c k i * c k j =
        (∑ k ∈ range n, (bandC B C k i : ℝ) * (bandC B C k j : ℝ)) / Q := by
      rw [sum_div, hQ2]
      exact sum_congr rfl fun k _ => by simp only [hc']; field_simp
    simp only [hT]
    rw [hcc, hE]
    split_ifs <;> field_simp <;> ring
  -- far from the diagonal, `T` vanishes
  have hTfar : ∀ i j, ¬ near K i j → T i j = 0 := by
    intro i j hij
    have hne : i ≠ j := fun h => hij (by subst h; unfold near; omega)
    simp only [hT, if_neg hne, zero_add]
    refine sum_eq_zero fun k _ => ?_
    simp only [hc']
    unfold bandC
    by_cases h1 : k ≤ i ∧ i < k + B
    · by_cases h2 : k ≤ j ∧ j < k + B
      · exact absurd ⟨by omega, by omega⟩ hij
      · rw [if_neg h2]; simp
    · rw [if_neg h1]; simp
  -- the row check, over the reals
  have hrow : ∀ i < n, ∑ j ∈ Ico (i + 1 - K) (min n (i + K)),
      (|(symm (bandUp K Rb) i j : ℝ)| / D + |(E i j : ℝ)| / (D * Q)) + (far i : ℝ) / D ≤
      ((σ : ℝ) - μ) / D := by
    intro i hi
    have h := (allBelow_iff _ n).mp hc i hi
    rw [decide_eq_true_eq] at h
    unfold rowMarginB at h
    rw [sumTo_shift (fun j => |symm (bandUp K Rb) i j| * 4 ^ q + |residB P q K B Mb σ C i j|)] at h
    have h' : ((μ * 4 ^ q : ℤ) : ℝ) ≤ ((σ * 4 ^ q - ∑ j ∈ Ico (i + 1 - K) (min n (i + K)),
        (|symm (bandUp K Rb) i j| * 4 ^ q + |residB P q K B Mb σ C i j|) - far i * 4 ^ q : ℤ) : ℝ) := by
      exact_mod_cast h
    push_cast at h'
    rw [← hQ] at h'
    have hsum : ∑ j ∈ Ico (i + 1 - K) (min n (i + K)),
        (|(symm (bandUp K Rb) i j : ℝ)| / D + |(E i j : ℝ)| / (D * Q)) + (far i : ℝ) / D =
        (∑ j ∈ Ico (i + 1 - K) (min n (i + K)), (|(symm (bandUp K Rb) i j : ℝ)| * Q + |(E i j : ℝ)|) +
          (far i : ℝ) * Q) / (D * Q) := by
      rw [add_div, sum_div]
      congr 1
      · exact sum_congr rfl fun j _ => by field_simp
      · field_simp
    have hσ : ((σ : ℝ) - μ) / D = ((σ : ℝ) - μ) * Q / (D * Q) := by field_simp
    rw [hsum, hσ, div_le_div_iff_of_pos_right (mul_pos hD0 hQ0)]
    simp only [hEdef] at h' ⊢
    linarith
  -- the rest, row by row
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
    rw [← sum_filter_add_sum_filter_not (range n) (fun j => near K i j)]
    have hfarT : ∑ j ∈ (range n).filter (fun j => ¬ near K i j), |W i j - T i j| =
        ∑ j ∈ (range n).filter (fun j => ¬ near K i j), |W i j| :=
      sum_congr rfl fun j hj => by rw [hTfar i j (mem_filter.mp hj).2, sub_zero]
    have hnearT : ∑ j ∈ (range n).filter (fun j => near K i j), |W i j - T i j| ≤
        ∑ j ∈ Ico (i + 1 - K) (min n (i + K)),
          (|(symm (bandUp K Rb) i j : ℝ)| / D + |(E i j : ℝ)| / (D * Q)) := by
      rw [← near_filter n K i hK]
      refine sum_le_sum fun j hj => ?_
      have hjn := mem_range.mp (mem_filter.mp hj).1
      have hb := hnear i hi j hjn (mem_filter.mp hj).2
      have e : W i j - T i j = (W i j - (symm (bandUp K Mb) i j : ℝ) / D) + (E i j : ℝ) / (D * Q) := by
        rw [hdec i hi j hjn]; ring
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add hb (le_of_eq ?_))
      rw [abs_div, abs_of_pos (mul_pos hD0 hQ0)]
    rw [hfarT]
    linarith [hfar i hi, hrow i hi]
  refine ⟨hblocks, fun x => ?_⟩
  have h := BandSchur.weyl_bound n W T ((σ : ℝ) / D) (((σ : ℝ) - μ) / D)
    (BandSchur.blocks_low B T _ hblocks) (BandSchur.rest_rowsum n _ hsymR _ hr) x
  have e : (σ : ℝ) / D - ((σ : ℝ) - μ) / D = (μ : ℝ) / D := by ring
  rwa [e] at h


/-! ## Data in a binary tree: each lookup costs `log n` steps in the kernel -/

/-- A binary tree of rows, indexed by the bits of the row number. -/
inductive RowTree
  | nil
  | leaf (v : List ℤ)
  | node (l r : RowTree)

/-- The row `i`: even indices on the left, odd on the right. -/
def RowTree.get : RowTree → ℕ → List ℤ
  | .nil, _ => []
  | .leaf v, _ => v
  | .node l r, i => if i % 2 = 0 then l.get (i / 2) else r.get (i / 2)

/-- The entry `(i, d)` of a tree of rows. -/
def RowTree.get2 (t : RowTree) (i d : ℕ) : ℤ := (t.get i).getD d 0

end Topimatic.GramCertificate
