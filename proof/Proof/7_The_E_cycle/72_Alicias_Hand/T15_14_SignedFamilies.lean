/- Principal attachment: T15; location: Proof.
Used by the 33 anchors: none (it comes after the anchors; used by Proof/5_The_P_cycle/Alicia_03_HandGesturesPCE).
Signed families of the Hand; its declarations keep the namespace `Topimatic.ProofEntries.ClosedHand`. -/
import Proof.«8_AF».AF_17_Topimatics
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_13_PivotCertificate
import Proof.«5_The_P_cycle».«51_Barrier_for_upper_bounds».T04_01_PropositionN

/-! Signed pairs, neighbourhoods of a coordinate axis, and distant extensions. Public names retain the ClosedHand namespace. -/
open Classical Topimatic
noncomputable section
namespace Topimatic.ProofEntries.ClosedHand
open Topimatic.RigidityFull Filter Topology

open TopimaticsDiagram

private theorem large_diagonal (S : ℝ) (hS : 0 < S) (target : ℝ) :
    ∃ H > (0:ℝ), ∀ t ≥ H, target ≤ k ZetaSpectrum.spectrum.γ S t := by
  let p := S / (2 * Real.sqrt Real.pi)
  have hp : 0 < p := by dsimp [p]; positivity
  let L := HalfNotchBound.Cpsi + Real.log Real.pi + 2 * primeB S
  let R := target + 2 * Real.exp ((1 / 4) / S^2)
  refine ⟨Real.exp (2 * (L + R / p)), Real.exp_pos _, ?_⟩
  intro t ht
  have ht0 := (Real.exp_pos _).trans_le ht
  have hlog : 2 * (L + R / p) ≤ Real.log (1 + |t|) := by
    rw [← Real.log_exp (2 * (L + R / p))]
    apply Real.log_le_log (Real.exp_pos _)
    rw [abs_of_pos ht0]
    linarith only [ht]
  have hR : R ≤ p * (Real.log (1 + |t|)/2 - L) := by
    rw [mul_comm p, ← div_le_iff₀ hp]
    linarith only [hlog]
  have hpol : Real.exp ((1/4 - t^2)/S^2) ≤ Real.exp ((1/4)/S^2) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith [sq_nonneg t]) (sq_nonneg S))
  have h := HalfNotchBound.k_ge_cran ZetaSpectrum.spectrum EF8.explicitFormula_zeta hS t
  dsimp [L,p,R] at hR
  linarith only [hR,hpol,h]

/-- The complete signed form on two opposite centres is bounded below by the coefficient norm. -/
theorem symmetric_pair_smoothedDensity (S : ℝ) (hS : 0 < S) :
    ∃ H > (0:ℝ), ∀ t ≥ H, ∀ a : ℝ → ℝ,
      (a t)^2 + (a (-t))^2 ≤ arithmeticReading S {t,-t} a := by
  classical
  obtain ⟨H,hH,hdiag⟩ := large_diagonal S hS (|k ZetaSpectrum.spectrum.γ S 0| + 1)
  refine ⟨H,hH,?_⟩
  intro t ht a
  have ht0 : 0 < t := hH.trans_le ht
  have hne : t ≠ -t := by linarith
  have hd := hdiag t ht
  let m := Real.exp (-(t^2)/S^2) * k ZetaSpectrum.spectrum.γ S 0
  have he : Real.exp (-(t^2)/S^2) ≤ 1 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg t)) (sq_nonneg S))
  have hm : |m| ≤ |k ZetaSpectrum.spectrum.γ S 0| := by
    dsimp [m]
    rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (abs_nonneg _) he
  have hminus : 0 ≤ k ZetaSpectrum.spectrum.γ S t - 1 - m := by linarith [le_abs_self m]
  have hplus : 0 ≤ k ZetaSpectrum.spectrum.γ S t - 1 + m := by linarith [neg_abs_le m]
  rw [primes_to_zeros S hS]
  change _ ≤ Q ZetaSpectrum.spectrum.γ (transl S {t,-t} a)
  rw [PresenceAlign.Q_transl_expand ZetaSpectrum.spectrum S hS]
  simp only [Finset.sum_pair hne, sub_self, zero_pow (by decide : 2 ≠ 0), neg_zero,
    zero_div, Real.exp_zero, mul_one, add_neg_cancel, neg_add_cancel, sub_neg_eq_add]
  have hh : (t + t)/2 = t := by ring
  have hhn : (-t + -t)/2 = -t := by ring
  have hp : -((t+t)^2)/(4*S^2) = -(t^2)/S^2 := by ring
  have hn : -((-t-t)^2)/(4*S^2) = -(t^2)/S^2 := by ring
  simp only [hh,hhn,hp,hn, EmergenceBound.k_even ZetaSpectrum.spectrum EF8.explicitFormula_zeta hS t]
  dsimp [m] at hplus hminus
  nlinarith only [mul_nonneg (sq_nonneg (a t + a (-t))) hplus,
    mul_nonneg (sq_nonneg (a t - a (-t))) hminus]


open Filter Topology Matrix RigidityFull EmergenceReturn AliciaHandPivot in
/-- One finite prime cutoff works throughout a neighbourhood on the prescribed family. -/
theorem certificate_near_axis {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι → ℝ)
    (j : ι) (x : ℝ) (hx : x ≠ 0) :
    ∃ (N : ℕ) (δ : ℝ), 0 < δ ∧ ∀ v : ι → ℝ,
      dist v (Pi.single j x) < δ → 0 < primeCutBudget AdmissibleWidth.Sadm c v N := by
  classical
  let b : ι → ℝ := Pi.single j x
  have hprod (i l : ι) : 0 ≤ b i * b l := by
    by_cases hi : j = i <;> by_cases hl : j = l <;> simp_all [b, mul_self_nonneg]
  have hb : b ≠ 0 := by
    intro hz
    have h := congrFun hz j
    exact hx (by simpa [b] using h)
  obtain ⟨N,hN⟩ := primeCut_emergence_success c b hprod hb
  have hc : Continuous (fun v : ι → ℝ => primeCutBudget AdmissibleWidth.Sadm c v N) := by
    unfold primeCutBudget quad mulVec dotProduct
    fun_prop
  have he := hc.continuousAt (x := b) (Ioi_mem_nhds hN)
  obtain ⟨δ,hδ,hu⟩ := Metric.eventually_nhds_iff.mp he
  exact ⟨N,δ,hδ,fun v hv => hu hv⟩

section ActiveFilling
open Matrix EmergenceReturn Transmission
variable {m : Type*} [Fintype m] [DecidableEq m]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]


open MeasureTheory


end ActiveFilling

end Topimatic.ProofEntries.ClosedHand
