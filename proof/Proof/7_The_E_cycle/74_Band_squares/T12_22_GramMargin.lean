/- Windows by the margin (§ 7.4) with any certified window, glued by `windows_by_margin` (T12_15).
Principal attachment: T12; location: Proof.
Used by the 33 anchors: none. -/
import Proof.«7_The_E_cycle».«74_Band_squares».T12_19_GramBand
import Proof.«1_Framework».T01_19_BlockGershgorin
import Proof.«7_The_E_cycle».«74_Band_squares».T12_15_WindowsByMargin

/-! # T12 · Windows by the margin, each window certified by a Gram certificate

The statement of § 7.4 (`windows_by_margin`, T12_15): on wheels divided into windows, if each window
satisfies `W_w ⪰ μ_w I` and the cross row sums are bounded by `r_w`, then `W ⪰ μ_c I` for
`μ_c ≤ μ_w − r_w`. Here the window bound `μ_w` is not assumed: it is any of the Gram theorems
(`gramCheck_blocks`, `gramBand_blocks`, `gramCheck_scaled`), read on `Fin n` by `fin_of_nat_form`.
The cross row sums `Σ_{j ∉ w} |W i j| ≤ r_w` are the hypothesis (the published crude bound of the entries).
No `sorry`, no `axiom`, no `native_decide`. -/

open Finset

namespace Topimatic.GramCertificate

/-- **From a form on `ℕ` to `Fin n`.** A bound `c ‖x‖² ≤ qform n W' x` for every `x : ℕ → ℝ`, with `W'`
extending `Wl : Fin n → Fin n → ℝ`, holds for every `x : Fin n → ℝ`. -/
theorem fin_of_nat_form {n : ℕ} (Wl : Fin n → Fin n → ℝ) (W' : ℕ → ℕ → ℝ)
    (hext : ∀ i j : Fin n, W' i j = Wl i j) (c : ℝ)
    (h : ∀ x : ℕ → ℝ, c * ∑ i ∈ range n, x i ^ 2 ≤ qform n W' x) (x : Fin n → ℝ) :
    c * ∑ i, x i ^ 2 ≤ ∑ i, ∑ j, Wl i j * x i * x j := by
  set x' : ℕ → ℝ := fun i => if h : i < n then x ⟨i, h⟩ else 0 with hx'
  have hq := h x'
  unfold qform at hq
  simp only [Finset.sum_range] at hq
  simpa [hx', Fin.is_lt, hext] using hq

/-- **T12 · Windows by the margin, with certified windows.** -/
theorem gram_windows_by_margin {κ : Type*} [Fintype κ] [DecidableEq κ] (nw : κ → ℕ)
    (W : (Σ w, Fin (nw w)) → (Σ w, Fin (nw w)) → ℝ) (hWs : ∀ p q, W p q = W q p)
    (μ r : κ → ℝ) (μc : ℝ)
    (hloc : ∀ w (x : Fin (nw w) → ℝ), μ w * ∑ i, x i ^ 2 ≤ ∑ i, ∑ j, W ⟨w, i⟩ ⟨w, j⟩ * x i * x j)
    (hr : ∀ p, ∑ q ∈ univ.filter (fun q : Σ w, Fin (nw w) => q.1 ≠ p.1), |W p q| ≤ r p.1)
    (hμc : ∀ w, μc ≤ μ w - r w) (x : (Σ w, Fin (nw w)) → ℝ) :
    μc * ∑ p, x p ^ 2 ≤ ∑ p, ∑ q, W p q * x p * x q := by
  classical
  refine BlockGershgorin.windows_by_margin W Sigma.fst μ r (fun p q => |W p q|) μc ?_
    (fun p q _ => le_refl _) (fun p q => by simp only; rw [hWs]) hr hμc x
  intro w y hy
  have hz : ∀ v (i : Fin (nw v)), v ≠ w → y ⟨v, i⟩ = 0 := fun v i h => hy ⟨v, i⟩ h
  rw [BlockGershgorin.form_eq_sum_blocks]
  have hblk : ∑ v, ∑ v', BlockGershgorin.blockForm W y v v' = BlockGershgorin.blockForm W y w w := by
    rw [sum_eq_single w, sum_eq_single w]
    · intro v' _ hv'
      unfold BlockGershgorin.blockForm
      exact sum_eq_zero fun i _ => sum_eq_zero fun j _ => by rw [hz v' j hv', mul_zero]
    · intro h; exact absurd (mem_univ _) h
    · intro v _ hv
      refine sum_eq_zero fun v' _ => ?_
      unfold BlockGershgorin.blockForm
      exact sum_eq_zero fun i _ => sum_eq_zero fun j _ => by rw [hz v i hv]; ring
    · intro h; exact absurd (mem_univ _) h
  have hsq : ∑ p, y p ^ 2 = ∑ i, y ⟨w, i⟩ ^ 2 := by
    rw [Fintype.sum_sigma, sum_eq_single w]
    · intro v _ hv; exact sum_eq_zero fun i _ => by rw [hz v i hv]; ring
    · intro h; exact absurd (mem_univ _) h
  rw [hblk, hsq]
  exact hloc w (fun i => y ⟨w, i⟩)


end Topimatic.GramCertificate
