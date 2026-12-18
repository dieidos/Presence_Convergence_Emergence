/- The Gram certificate checked by the kernel, read by T12 (band squares).
Principal attachment: T12; location: Proof.
Used by the 33 anchors: none. -/
import Mathlib

/-! # The Gram certificate: `W ⪰ μ I` checked by the kernel

The entries of a real matrix `W` are known only in boxes: `|W i j − M i j / 2^P| ≤ |R i j| / 2^P`, with
`M` and `R` integer matrices, read symmetrically from their upper triangles (`symm`). A certificate is a
shift vector `s` and an integer matrix `C` (scale `2^q`). The verifier computes, in integers only,
the exact residual
  `E i j = (M i j − δ_ij s i) 4^q − 2^P (Cᵀ C) i j`,
and checks, row by row, `μ 4^q ≤ s i 4^q − Σ_j (|R i j| 4^q + |E i j|)`.

This file holds only what the kernel runs, and the lemmas that read it (`sumTo_eq`, `allBelow_iff`,
`symm_comm`, `resid_comm`). Soundness is T12: `gramCheck_blocks` (GramBlocks) reads an accepted
certificate, with a uniform shift `σ`, as blocks `σ I + Cᵀ C` plus a rest bounded row by row, and
concludes with `weyl_bound` (T12_02). No eigenvalue enters. The certificate need not be the exact
Cholesky factor: any `C` whose residual is small enough is accepted, and a wrong one is refused.
No `sorry`, no `axiom`, no `native_decide`. -/

open Finset

namespace Topimatic.GramCertificate

/-- `f 0 + ⋯ + f (k − 1)`, by recursion (this is what the kernel runs). -/
def sumTo (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | k + 1 => sumTo f k + f k

theorem sumTo_eq (f : ℕ → ℤ) (k : ℕ) : sumTo f k = ∑ i ∈ range k, f i := by
  induction k with
  | zero => simp [sumTo]
  | succ k ih => rw [sumTo, ih, sum_range_succ]

/-- `p 0 && ⋯ && p (k − 1)`, by recursion. -/
def allBelow (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | k + 1 => allBelow p k && p k

theorem allBelow_iff (p : ℕ → Bool) (k : ℕ) : allBelow p k = true ↔ ∀ i < k, p i = true := by
  induction k with
  | zero => simp [allBelow]
  | succ k ih =>
    rw [allBelow, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h, hk⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact h i hi
      · exact hk
    · intro h
      exact ⟨fun i hi => h i (Nat.lt_succ_of_lt hi), h k (Nat.lt_succ_self k)⟩

/-- The symmetric reading of an upper triangle. -/
def symm (f : ℕ → ℕ → ℤ) (i j : ℕ) : ℤ := if i ≤ j then f i j else f j i

theorem symm_comm (f : ℕ → ℕ → ℤ) (i j : ℕ) : symm f i j = symm f j i := by
  unfold symm
  by_cases h1 : i ≤ j <;> by_cases h2 : j ≤ i
  · rw [if_pos h1, if_pos h2, le_antisymm h1 h2]
  · rw [if_pos h1, if_neg h2]
  · rw [if_neg h1, if_pos h2]
  · omega

/-- `(Cᵀ C) i j`, on the indices below `n`. -/
def gram (n : ℕ) (C : ℕ → ℕ → ℤ) (i j : ℕ) : ℤ := sumTo (fun k => C k i * C k j) n

/-- The exact residual `E i j = (M i j − δ_ij s i) 4^q − 2^P (Cᵀ C) i j`. -/
def resid (n P q : ℕ) (M : ℕ → ℕ → ℤ) (s : ℕ → ℤ) (C : ℕ → ℕ → ℤ) (i j : ℕ) : ℤ :=
  (symm M i j - if i = j then s i else 0) * 4 ^ q - 2 ^ P * gram n C i j

/-- The margin of the row `i`, in units `2^-(P + 2q)`. -/
def rowMargin (n P q : ℕ) (M R : ℕ → ℕ → ℤ) (s : ℕ → ℤ) (C : ℕ → ℕ → ℤ) (i : ℕ) : ℤ :=
  s i * 4 ^ q - sumTo (fun j => |symm R i j| * 4 ^ q + |resid n P q M s C i j|) n

/-- **The verifier.** Every row keeps the margin `μ` (in units `2^-P`). -/
def gramCheck (n P q : ℕ) (M R : ℕ → ℕ → ℤ) (s : ℕ → ℤ) (C : ℕ → ℕ → ℤ) (μ : ℤ) : Bool :=
  allBelow (fun i => decide (μ * 4 ^ q ≤ rowMargin n P q M R s C i)) n

theorem resid_comm (n P q : ℕ) (M : ℕ → ℕ → ℤ) (s : ℕ → ℤ) (C : ℕ → ℕ → ℤ) (i j : ℕ) :
    resid n P q M s C i j = resid n P q M s C j i := by
  unfold resid gram
  rw [symm_comm M i j]
  have hg : (fun k => C k i * C k j) = (fun k => C k j * C k i) := funext fun k => mul_comm _ _
  rw [hg]
  by_cases h : i = j
  · subst h; rfl
  · rw [if_neg h, if_neg (Ne.symm h)]


end Topimatic.GramCertificate
