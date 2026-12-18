/- Principal attachment: T1; location: Proof.
Used by the 33 anchors: none (Theorem B, the blindness of the covering, with multiplicity). -/
import Proof.«1_Framework».T01_01_Foundation

/-! # Theorem B: the covering is blind to configurations with multiplicity

Under the hypotheses of the barrier (`a Ω < 2π`), the covering is constant on `ℂ`. Hence two
configurations of points counted with multiplicity (multisets) with the same total number of points
have the same total covering, whatever their positions and multiplicities. No `sorry`, no `axiom`. -/

namespace Topimatic

/-- **Theorem B, with multiplicity.** -/
theorem barrier_blind_multiset (φ : ℝ → ℂ) (Ω a : ℝ) (hφ : ContDiff ℝ 2 φ)
    (hc : HasCompactSupport φ) (hΩ : tsupport φ ⊆ Set.Icc (-Ω) Ω) (ha : 0 < a)
    (hNy : a * Ω < 2 * Real.pi) (A B : Multiset ℂ) (hAB : Multiset.card A = Multiset.card B) :
    (A.map (covering (PW φ) a)).sum = (B.map (covering (PW φ) a)).sum := by
  simp only [barrier φ Ω a hφ hc hΩ ha hNy, Multiset.map_const', Multiset.sum_replicate, hAB]


end Topimatic
