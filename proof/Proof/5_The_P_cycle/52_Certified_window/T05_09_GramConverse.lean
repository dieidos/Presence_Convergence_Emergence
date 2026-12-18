/- Principal attachment: T5; location: Proof.
Used by the 33 anchors: none (Corollary Q.1, the converse by the Gram matrix of the verified zeros). -/
import Proof.«5_The_P_cycle».«52_Certified_window».T05_03_TrudgianCounts
import Mathlib.Algebra.Order.Chebyshev

/-! # Corollary Q.1, the converse

Let `λ` bound the Gram form of the `n` translates on the verified zeros from below:
`λ ‖a‖₂² ≤ Σ_{|Re γ| ≤ H} G(γ)² = aᵀΓa` (the best such `λ` is `λ_min(Γ)`). Then
`Q_S(G) ≥ (λ − n ε_S(L)) ‖a‖₂²`, and `Q_S(G) > 0` for every `a ≠ 0` as soon as `λ > n ε_S(L)`.
Proof: Theorem Q, and `‖a‖₁² ≤ n ‖a‖₂²`. No `sorry`, no `axiom`. -/

open Real Complex

namespace Topimatic.TrudgianWindow

open Topimatic

variable {ι : Type*}

lemma thmQV_eps_nonneg_rs {H S L : ℝ} (hH : 29 ≤ H) : 0 ≤ thmQV_eps nuTrudgian H S L := by
  unfold thmQV_eps
  refine mul_nonneg (by positivity) (tsum_nonneg fun n => mul_nonneg ?_ (Real.exp_pos _).le)
  have := nuTrudgian_ge_one (show 2 * Real.pi ≤ H + n by
    linarith [Real.pi_lt_d2, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  linarith

/-- **Corollary Q.1, the converse by the Gram matrix.** -/
theorem corollaryQ1_converse_rs (Z : Spectrum ι) {H S L : ℝ} (hH : 29 ≤ H)
    (hPT : PlattTrudgian Z H) (hTS : TrudgianS Z ThetaGap.rsTheta EmergenceBound.trudE 28) (hS : 0 < S) (hL : 0 < L)
    (cs : Finset ℝ) (a : ℝ → ℝ) (hcs : ∀ c ∈ cs, |c| ≤ H - L) (lam : ℝ)
    (hgram : lam * ∑ c ∈ cs, a c ^ 2
      ≤ ∑ i ∈ (finite_re_le Z H).toFinset, ((transl S cs a (Z.γ i)) ^ 2).re) :
    (lam - cs.card * thmQV_eps nuTrudgian H S L) * ∑ c ∈ cs, a c ^ 2
        ≤ Q Z.γ (transl S cs a) ∧
      (cs.card * thmQV_eps nuTrudgian H S L < lam → (∃ c ∈ cs, a c ≠ 0) →
        0 < Q Z.γ (transl S cs a)) := by
  have hQ := (thmQV_theoremQ_rs Z hH hPT hTS hS hL cs a hcs).2
  have hε := thmQV_eps_nonneg_rs (S := S) (L := L) hH
  have hcauchy : (∑ c ∈ cs, |a c|) ^ 2 ≤ cs.card * ∑ c ∈ cs, a c ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := cs) (f := fun c => |a c|)
    simpa only [sq_abs] using h
  have hmain : (lam - cs.card * thmQV_eps nuTrudgian H S L) * ∑ c ∈ cs, a c ^ 2
      ≤ Q Z.γ (transl S cs a) := by
    have h2 : thmQV_eps nuTrudgian H S L * (∑ c ∈ cs, |a c|) ^ 2
        ≤ thmQV_eps nuTrudgian H S L * (cs.card * ∑ c ∈ cs, a c ^ 2) :=
      mul_le_mul_of_nonneg_left hcauchy hε
    nlinarith [hQ, hgram, h2]
  refine ⟨hmain, fun hlam ha => ?_⟩
  have hpos : 0 < ∑ c ∈ cs, a c ^ 2 := by
    obtain ⟨c, hc, hac⟩ := ha
    exact Finset.sum_pos' (fun c _ => sq_nonneg _) ⟨c, hc, by positivity⟩
  have : 0 < (lam - cs.card * thmQV_eps nuTrudgian H S L) * ∑ c ∈ cs, a c ^ 2 :=
    mul_pos (by linarith) hpos
  linarith


end Topimatic.TrudgianWindow
