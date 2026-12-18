/- Principal attachment: AF; location: Proof.
Used by the 33 anchors: none; support of AF, imported by its link AF_23_FinalLink (not a proved step of the path).
The complete signed replay succeeds on every request iff cofinal dyadic widths are admissible.
AF_20 uses it. -/
import Proof.«6_The_C_cycle».«61_Alicias_classes».T08_07_HeartReturns
import Proof.«1_Framework».T01_11_EightForms

open Classical Topimatic
noncomputable section
namespace Topimatic.TopimaticsFinal

section SiteReplay
open RigidityFull EmergenceReturn SiteHandReturn TopimaticsDiagram

theorem universal_replay_iff (S : ℝ) (hS : 0 < S) :
    (∀ (F : Finset ℝ) (a : ℝ → ℝ), (∃ c ∈ F, a c ≠ 0) →
      ∃ r : ℕ, 0 < SiteHandReturn.lower S (fun c : F => (c : ℝ)) (fun c => a c)
        (replay S (fun c : F => (c : ℝ)) (fun c => a c) r)) ↔
      (∀ N : ℕ, ∃ n ≥ N, ∀ c : ℝ, 0 ≤ k ZetaSpectrum.spectrum.γ (AdmissibleWidth.dyadicWidth n) c) := by
  rw [← AliciaHeart.closure_iff_cofinal_Sadm, AliciaHeart.zeta_closure_iff_RH,
    EightForms.rh_iff_primeSmoothedDensity_pos ZetaSpectrum.spectrum S hS]
  apply forall_congr'
  intro F
  apply forall_congr'
  intro a
  apply forall_congr'
  intro _
  rw [TopimaticsContracts.replay_success_iff S hS, primeMatrix_eq_Wm S hS, quad_Wm _ S hS]
  have hg : Gv S (fun c : F => (c : ℝ)) (fun c => a c) = transl S F a := by
    funext z
    exact Finset.sum_coe_sort F (fun c => (a c : ℂ) * g S (z - c))
  rw [hg]
  change (0 < spectralReading S F a) ↔ 0 < arithmeticReading S F a
  rw [zeros_to_primes S hS]

end SiteReplay

end Topimatic.TopimaticsFinal

