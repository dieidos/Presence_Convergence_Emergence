/- Principal attachment: T15; location: Proof.
Used by the 33 anchors: none (outside the closure of the 33 anchors).
Role: support of T15, attached to its link of the schema path; not a proved step of the path. -/
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_16_Inflection
import Proof.«2_Emergence».T16_20_LowRange

/-! The statements of the Foundation note and the leads, each under a checked statement.

Lead 8 (Foundation, "three statements ready for Lean"):
  * `emergence_of_contraction`: a contracted defect and a displacement bounded by the defect give
    an emergent point, of zero defect, with rate `K δ₀ λⁿ/(1 − λ)`;
  * `residual_rank_le`: realising the residual requires at least `rank(S)` new dimensions.
    (The equivalence "extension ⇔ positive residual" is in `Proof/`, via the pivots.) -/

open Filter Topology

noncomputable section

namespace Topimatic.Leads

/-! ## Lead 8 -/


lemma defect_geometric {δ : ℕ → ℝ} {lam : ℝ} (hl : 0 ≤ lam) (h : ∀ n, δ (n + 1) ≤ lam * δ n) :
    ∀ n, δ n ≤ lam ^ n * δ 0 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    calc δ (n + 1) ≤ lam * δ n := h n
      _ ≤ lam * (lam ^ n * δ 0) := mul_le_mul_of_nonneg_left ih hl
      _ = lam ^ (n + 1) * δ 0 := by ring

/-- **Defect correction, real displacement, emergence.** -/
theorem emergence_of_contraction {X : Type*} [MetricSpace X] [CompleteSpace X] (s : ℕ → X)
    (D : X → ℝ) (hD : Continuous D) (hD0 : ∀ x, 0 ≤ D x) {lam K : ℝ} (hl0 : 0 ≤ lam)
    (hl1 : lam < 1) (hK : 0 ≤ K) (hc : ∀ n, D (s (n + 1)) ≤ lam * D (s n))
    (hm : ∀ n, dist (s n) (s (n + 1)) ≤ K * D (s n)) :
    ∃ x, Tendsto s atTop (𝓝 x) ∧ D x = 0
      ∧ ∀ n, dist (s n) x ≤ K * D (s 0) * lam ^ n / (1 - lam) := by
  have hgeo := defect_geometric (δ := fun n => D (s n)) hl0 hc
  have hu : ∀ n, dist (s n) (s (n + 1)) ≤ K * D (s 0) * lam ^ n := fun n => by
    have := mul_le_mul_of_nonneg_left (hgeo n) hK
    calc dist (s n) (s (n + 1)) ≤ K * D (s n) := hm n
      _ ≤ K * (lam ^ n * D (s 0)) := this
      _ = K * D (s 0) * lam ^ n := by ring
  have hcau := cauchySeq_of_le_geometric lam (K * D (s 0)) hl1 hu
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcau
  refine ⟨x, hx, ?_, dist_le_of_le_geometric_of_tendsto lam (K * D (s 0)) hl1 hu hx⟩
  have h1 : Tendsto (fun n => D (s n)) atTop (𝓝 (D x)) := (hD.tendsto x).comp hx
  have h0 : Tendsto (fun n => lam ^ n * D (s 0)) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one hl0 hl1).mul_const (D (s 0))
    simpa using this
  have h2 : Tendsto (fun n => D (s n)) atTop (𝓝 0) :=
    squeeze_zero (fun n => hD0 _) hgeo h0
  exact tendsto_nhds_unique h1 h2

/-- Realising a residual `S = Cᵀ C` with `k` dimensions requires `rank(S) ≤ k`. -/
theorem residual_rank_le {n k : Type*} [Fintype n] [Fintype k] (C : Matrix k n ℝ) :
    (C.transpose * C).rank ≤ Fintype.card k :=
  (Matrix.rank_mul_le_right _ _).trans (Matrix.rank_le_card_height _)

/-! ## Lead 7 -/


/-! ## Lead 2 -/


/-! ## Lead 4 -/


/-! ## Lead 5 -/


end Topimatic.Leads

