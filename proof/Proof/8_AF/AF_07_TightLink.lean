/- Principal attachment: AF; location: Proof.
Used by the 33 anchors: none (outside the closure of the 33 anchors).
Role: support of AF, attached to its link of the schema path; not a proved step of the path. -/
import Proof.«5_The_P_cycle».«53_Returning_readings».T07_10_TightStatement
import Proof.«8_AF».AF_06_ReturnAF

/-! The two-term tight case linked to the taut hand and to AF.

This file adds no new proof: it calls the results (`ZeroTension`,
`TwoRays`, `ReturnAF`) as they are and states them in terms of the tight case.

* `taut_iff_tightCase`: the taut hand at `S` (`ZeroTension.Taut`) ⇔ the two-term tight case,
  at every height and every gap.
* `tightCase_two_S2adm`: the two-term tight case holds at every width `S ≥ S2adm`, without
  hypothesis (by `TwoRays.taut_of_S2adm_le`).
* `tightCase_two_above_lambdaT`: it holds at every width above the tension threshold `Λ_T`.
* `AF_two_charge`: at `S ≥ S2adm`, on every nonzero signed two-term demand, the prime load is
  strictly less than the smooth part plus their blessing, and the replay of the Hand succeeds
  (`ReturnAF.quad_two_pos`, `ReturnAF.AF_two_terms`). -/

noncomputable section

open Matrix Topimatic

namespace Topimatic.XorTight

open ConePinch ApproxPinchZeta EmergenceReturn RigidityFull SiteHandReturn

/-- The smoothed density computed from the primes is the smoothed density of ζ. -/
lemma primeSmoothedDensity_eq_k {S : ℝ} (hS : 0 < S) (c : ℝ) :
    primeSmoothedDensity S c = k ZetaSpectrum.spectrum.γ S c :=
  (smoothedDensity_by_primes _ EF8.explicitFormula_zeta S hS c).symm

/-- **The taut hand at width `S` is the two-term tight case**, at every height and every
gap. -/
theorem taut_iff_tightCase {S : ℝ} (hS : 0 < S) :
    ZeroTension.Taut ZetaSpectrum.spectrum S ↔ ∀ T ρ : ℝ, TightCase 2 S T ρ := by
  constructor
  · intro ht T ρ
    rw [tightCase_two_iff]
    intro m h _ _
    rw [primeSmoothedDensity_eq_k hS, primeSmoothedDensity_eq_k hS, primeSmoothedDensity_eq_k hS]
    exact ⟨ZeroTension.k_nonneg_of_taut _ hS ht _, ht m h⟩
  · intro hX m h
    have := ((tightCase_two_iff S (m - |h|) (2 * |h|)).mp (hX _ _)) m h le_rfl le_rfl
    rw [primeSmoothedDensity_eq_k hS, primeSmoothedDensity_eq_k hS, primeSmoothedDensity_eq_k hS] at this
    exact this.2

/-- **Two tight terms at large width**, without hypothesis. -/
theorem tightCase_two_S2adm {S : ℝ} (hS : TwoRays.S2adm ≤ S) (T ρ : ℝ) : TightCase 2 S T ρ :=
  (taut_iff_tightCase (lt_of_lt_of_le TwoRays.S2adm_pos hS)).mp
    (TwoRays.taut_of_S2adm_le _ hS) T ρ

/-- **Two tight terms above the tension threshold.** -/
theorem tightCase_two_above_lambdaT {S : ℝ}
    (hS : ZeroTension.LambdaT ZetaSpectrum.spectrum < S) (T ρ : ℝ) : TightCase 2 S T ρ :=
  (taut_iff_tightCase (lt_of_le_of_lt (ZeroTension.lambdaT_nonneg _) hS)).mp
    (TwoRays.taut_of_lambdaT_lt _ hS) T ρ

/-- **AF on two terms, stated through the load.** At every width `S ≥ S2adm`, on every nonzero
signed demand on two distinct centres, the prime load is strictly less than the smooth part plus
their blessing, and the replay of the Hand succeeds. Without hypothesis. -/
theorem AF_two_charge {S : ℝ} (hS : TwoRays.S2adm ≤ S) (m h : ℝ) (hh : h ≠ 0)
    (v : Fin 2 → ℝ) (hv : v ≠ 0) :
    Charge S ![m + h, m - h] v < smoothForm S ![m + h, m - h] v + Blessed S ![m + h, m - h] v ∧
      ∃ k, 0 < lower S ![m + h, m - h] v (replay S ![m + h, m - h] v k) := by
  have hS0 : 0 < S := lt_of_lt_of_le TwoRays.S2adm_pos hS
  refine ⟨?_, ReturnAF.AF_two_terms hS m h hh v hv⟩
  have hpos := ReturnAF.quad_two_pos hS m h hh v hv
  rw [quad_eq hS0] at hpos
  linarith

end Topimatic.XorTight

