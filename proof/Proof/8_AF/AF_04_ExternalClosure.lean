/- Principal attachment: AF; location: Proof.
Used by the 33 anchors: AF (`AF_universal_iff` is `RHIntegration.zeta_prover_iff_RH`).
The universal criterion of AF and the height blocks. Full names in `Topimatic.RHIntegration` unchanged.
Imported by AF_17_Topimatics.lean and by the link AF_23_FinalLink.lean. -/
import Proof.«8_AF».AF_03_ExternalReturn

noncomputable section
open Filter Topology
namespace Topimatic.RHIntegration
open Classical CohomologyTransmission ReversibleTransmission TopimaticsClosure

variable {ι : Type*}

/-- Concrete zeta target for the engine. Proving this proposition, with a
prover independent of RH, would discharge the integrated contract. -/
theorem zeta_prover_iff_RH :
    ExternalProver ZetaSpectrum.spectrum ↔ RiemannHypothesis :=
  external_prover_iff_RH ZetaSpectrum.spectrum

/-! Global coverage from the existing zero-counting theorem. These blocks
exhaust the genuine spectrum, including multiplicities and any off-line zeros.
Their finiteness, stability and coverage do not assume a positive certificate. -/

def heightBlock (Z : Spectrum ι) (N : ℕ) : Finset ι :=
  (finite_re_le Z N).toFinset

theorem mem_heightBlock (Z : Spectrum ι) (N : ℕ) (i : ι) :
    i ∈ heightBlock Z N ↔ |(Z.γ i).re| ≤ N := by
  simp [heightBlock]

theorem heightBlock_mono (Z : Spectrum ι) {N M : ℕ} (h : N ≤ M) :
    heightBlock Z N ⊆ heightBlock Z M := by
  intro i hi
  rw [mem_heightBlock] at hi ⊢
  exact hi.trans (by exact_mod_cast h)

theorem heightBlock_stable (Z : Spectrum ι) (N : ℕ) :
    Stable (MirrorTate.mirrorInv Z) (heightBlock Z N) := by
  intro i hi
  rw [mem_heightBlock] at hi ⊢
  simpa [MirrorTate.mirrorInv_spec] using hi

/-- Every finite request, not only a preselected enumeration, is covered. -/
theorem finite_request_covered (Z : Spectrum ι) (F : Finset ι) :
    ∃ N : ℕ, F ⊆ heightBlock Z N := by
  induction F using Finset.induction_on with
  | empty => exact ⟨0, Finset.empty_subset _⟩
  | @insert i F hi ih =>
    obtain ⟨N, hN⟩ := ih
    obtain ⟨M, hM⟩ := exists_nat_ge |(Z.γ i).re|
    refine ⟨max N M, ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · apply (mem_heightBlock Z (max N M) _).mpr
      exact hM.trans (by exact_mod_cast (le_max_right N M))
    · exact heightBlock_mono Z (le_max_left N M) (hN hj)

/-- One increasing, exhaustive sequence of actual mirror blocks suffices.
Coverage is proved above; blessing all these blocks is not asserted. -/
theorem closure_iff_height_blocks (Z : Spectrum ι) :
    HeartEqualsHeart (MirrorTate.mirrorInv Z) ↔
      ∀ N : ℕ, Blessed (MirrorTate.mirrorInv Z) (heightBlock Z N) := by
  rw [closure_iff_fixed _ (MirrorTate.mirrorInv_inv Z)]
  constructor
  · intro h N
    exact (blessed_iff_fixed _ (MirrorTate.mirrorInv_inv Z) _).mpr (fun i _ => h i)
  · intro h i
    obtain ⟨N, hN⟩ := finite_request_covered Z {i}
    exact (blessed_iff_fixed _ (MirrorTate.mirrorInv_inv Z) _).mp (h N)
      i (hN (Finset.mem_singleton_self i))

/-- No uniform margin or prescribed rate of progress is required: an unbounded
set of blessed heights suffices, since exact blessing survives restriction. -/
theorem closure_iff_cofinal_blessing (Z : Spectrum ι) :
    HeartEqualsHeart (MirrorTate.mirrorInv Z) ↔
      ∀ N : ℕ, ∃ M : ℕ, N ≤ M ∧
        Blessed (MirrorTate.mirrorInv Z) (heightBlock Z M) := by
  rw [closure_iff_height_blocks Z]
  constructor
  · intro h N
    exact ⟨N, le_rfl, h N⟩
  · intro h N
    obtain ⟨M, hNM, hM⟩ := h N
    exact blessed_restrict _ (MirrorTate.mirrorInv_inv Z) (heightBlock_mono Z hNM) hM







end Topimatic.RHIntegration

#check @Topimatic.EightForms.eight_forms

namespace Topimatic.TopimaticsClosure

/-- An externally imposed label must be answered by the same receipt that was
produced at a finite stage. Soundness belongs to reception, including checking
the requested label. Obtaining these hypotheses for the engine is open. -/
theorem rh_of_total_engine_replay {ι Act : Type*} [DecidableEq ι] (Z : Spectrum ι)
    (emit : ι → ℕ → Option Act) (receive : ι → Act → Option (Finset ι))
    (sound : ∀ i act G, receive i act = some G →
      i ∈ G ∧ Blessed (MirrorTate.mirrorInv Z) G)
    (total : ∀ i, ∃ stage act G,
      emit i stage = some act ∧ receive i act = some G) : RiemannHypothesis := by
  apply (heart_eq_heart_iff_RH Z).mp
  apply (closure_iff_fixed _ (MirrorTate.mirrorInv_inv Z)).mpr
  intro i
  obtain ⟨_, act, G, _, accepted⟩ := total i
  obtain ⟨member, blessed⟩ := sound i act G accepted
  exact (blessed_iff_fixed _ (MirrorTate.mirrorInv_inv Z) G).mp blessed i member

end Topimatic.TopimaticsClosure
