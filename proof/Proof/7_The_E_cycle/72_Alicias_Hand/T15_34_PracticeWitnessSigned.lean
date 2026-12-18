/- Principal attachment: T15; location: Proof.
Used by the 33 anchors: none (Proposition of practice (iii); the value of the witness; the two
signed results of the Hand read on Q_ζ). -/
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_14_SignedFamilies
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_02_MirrorReflection
import Proof.«6_The_C_cycle».«64_Collective_reception».A10_06_ClosedVerdict
import Proof.«1_Framework».T01_04_UnboundedZeros
import Proof.«9_Conclusion».A08_02_Signature

/-! # The practice under RH, the value of the witness, and the signed results on `Q_ζ`

* `positive_verdict_of_RH`: under RH, every nonzero combination of translates has `Q_S(G) > 0`,
  and its closed verdict is the positive one from some rank on (Proposition of practice (iii)).
* `witness_value`: at the witness `t_χ`, `−8M sin²θ = −8M δ²/(δ² + t_χ²)`.
* `certificate_near_axis_zeta`, `symmetric_pair_smoothedDensity_zeta`: the two signed results of the Hand,
  with the bound read on the smoothed density `Q_ζ` itself. No `sorry`, no `axiom`. -/

open Filter Topology

namespace Topimatic.PracticeWitness

open RigidityFull AliciaHandPivot EmergenceReturn AdmissibleWidth

variable {ι : Type*}

/-- **Proposition of practice (iii).** Under RH, a combination with some nonzero coefficient has a
positive smoothed density, and its closed verdict is positive from some rank on. -/
theorem positive_verdict_of_RH (Z : Spectrum ι) (h : RiemannHypothesis) {S : ℝ} (hS : 0 < S)
    (cs : Finset ℝ) (a : ℝ → ℝ) (ha : ∃ c ∈ cs, a c ≠ 0)
    (rank : ℕ → ℕ) (progress : Tendsto rank atTop atTop) :
    0 < Q Z.γ (transl S cs a) ∧
      ∀ᶠ t in atTop, PointOne.verdictC S cs a (rank t) = .positive := by
  have hG : ∃ i, transl S cs a (Z.γ i) ≠ 0 := by
    set c : cs → ℝ := fun x => x.1 with hc
    set v : cs → ℝ := fun x => a x.1 with hv
    have hinj : Function.Injective c := Subtype.val_injective
    have hv0 : v ≠ 0 := by
      obtain ⟨c0, hc0, ha0⟩ := ha
      intro hz
      exact ha0 (by simpa [hv] using congrFun hz ⟨c0, hc0⟩)
    obtain ⟨i, hi⟩ := exists_Gv_ne Z (ZeroHeights.zerosUnbounded Z) S hS c hinj v hv0
    refine ⟨i, ?_⟩
    have e : Gv S c v (Z.γ i) = transl S cs a (Z.γ i) := by
      unfold Gv transl
      exact Finset.sum_coe_sort cs (fun x => (a x : ℂ) * g S (Z.γ i - x))
    rwa [← e]
  have hQ : 0 < Q Z.γ (transl S cs a) := by
    rw [form_eq_of_pure Z.γ (pure_of_RH Z h) S cs a]
    obtain ⟨i, hi⟩ := hG
    exact (summable_norm_transl Z S hS cs a).tsum_pos (fun j => by positivity) i
      (pow_pos (norm_pos_iff.mpr hi) 2)
  exact ⟨hQ, (PointOne.verdictC_resolves_along Z hS cs a rank progress).1 hQ⟩

/-- **Witness theorem, the value.** At the witness `t_χ` (`θ = χ = arctan(δ/t)`),
`−8M sin²θ = −8M δ²/(δ² + t_χ²)`. -/
theorem witness_value (S δ t M : ℝ) (ht : 0 < t) (hχ : PairBridge.AtChi S δ t) :
    -8 * M * Real.sin (t * δ / S ^ 2) ^ 2 = -8 * M * (δ ^ 2 / (δ ^ 2 + t ^ 2)) := by
  unfold PairBridge.AtChi at hχ
  rw [hχ, Real.sin_arctan, div_pow, Real.sq_sqrt (by positivity)]
  field_simp
  ring

/-- **The first signed result of the Hand, read on `Q_ζ`.** Near an axis of a prescribed family,
one prime cutoff gives `0 < B_M(v) ≤ Q_ζ(G_v)` in a whole neighbourhood. -/
theorem certificate_near_axis_zeta {κ : Type*} [Fintype κ] [DecidableEq κ] (c : κ → ℝ)
    (j : κ) (x : ℝ) (hx : x ≠ 0) :
    ∃ (N : ℕ) (δ : ℝ), 0 < δ ∧ ∀ v : κ → ℝ, dist v (Pi.single j x) < δ →
      0 < primeCutBudget Sadm c v N ∧
        primeCutBudget Sadm c v N ≤ Q ZetaSpectrum.spectrum.γ (Gv Sadm c v) := by
  obtain ⟨N, δ, hδ, hcert⟩ := ProofEntries.ClosedHand.certificate_near_axis c j x hx
  refine ⟨N, δ, hδ, fun v hv => ⟨hcert v hv, ?_⟩⟩
  calc primeCutBudget Sadm c v N ≤ quad (primeMatrix Sadm c) v :=
        primeCutBudget_le Sadm Sadm_pos c v N
    _ = quad (Wm ZetaSpectrum.spectrum Sadm c) v := by rw [primeMatrix_eq_Wm Sadm Sadm_pos c]
    _ = Q ZetaSpectrum.spectrum.γ (Gv Sadm c v) := quad_Wm _ Sadm Sadm_pos c v

/-- **The second signed result of the Hand, read on `Q_ζ`.** On two opposite centres `±t` with
`t ≥ H(S)`, `Q_ζ((u + v) g_S(· − t) + (u − v) g_S(· + t)) ≥ 2(u² + v²)`, that is
`Q_ζ(uG₊ + vG₋) ≥ 2(u² + v²)` with `G± = g_S(· − t) ± g_S(· + t)`. -/
theorem symmetric_pair_smoothedDensity_zeta (S : ℝ) (hS : 0 < S) :
    ∃ H > (0 : ℝ), ∀ t ≥ H, ∀ u v : ℝ,
      2 * (u ^ 2 + v ^ 2) ≤ Q ZetaSpectrum.spectrum.γ
        (transl S {t, -t} (fun c => if c = t then u + v else u - v)) := by
  obtain ⟨H, hH, hvol⟩ := ProofEntries.ClosedHand.symmetric_pair_smoothedDensity S hS
  refine ⟨H, hH, fun t ht u v => ?_⟩
  have htne : -t ≠ t := by linarith [hH.trans_le ht]
  have h1 := hvol t ht (fun c => if c = t then u + v else u - v)
  have h2 : TopimaticsDiagram.arithmeticReading S {t, -t} (fun c => if c = t then u + v else u - v)
      = Q ZetaSpectrum.spectrum.γ (transl S {t, -t} (fun c => if c = t then u + v else u - v)) := by
    rw [PresenceAlign.smoothedDensity_by_primes_transl _ ZetaUnconditional.explicitFormula_zeta S hS]
    rfl
  have h1' : (u + v) ^ 2 + (u - v) ^ 2
      ≤ TopimaticsDiagram.arithmeticReading S {t, -t} (fun c => if c = t then u + v else u - v) := by
    simpa [htne] using h1
  rw [← h2]
  nlinarith [h1']


end Topimatic.PracticeWitness
