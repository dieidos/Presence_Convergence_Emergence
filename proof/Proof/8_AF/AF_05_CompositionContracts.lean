/- Principal attachment: AF; location: Proof.
Used by the 33 anchors: A12, A13, A6, A9, AF. -/
import Proof.«8_AF».AF_03_ExternalReturn
import Proof.«8_AF».AF_04_ExternalClosure

/-!
Typed connections for the 33-object diagram. These theorems compose existing
proofs; they do not identify a drawing with a proof of universal positivity.
In particular, cohomological composition retains BOTH extension certificates.
-/
noncomputable section
open Matrix Filter Topology
namespace Topimatic.TopimaticsContracts
open RigidityFull EmergenceReturn SiteHandReturn CohomologyTransmission
open Classical

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- Exact completeness of the adaptive site's positive verdict, for one request. -/
theorem replay_success_iff (S : ℝ) (hS : 0 < S) (c v : n → ℝ) :
    (∃ k, 0 < lower S c v (replay S c v k)) ↔
      0 < quad (primeMatrix S c) v := by
  constructor
  · rintro ⟨k, hk⟩
    exact (finite_certificate_iff S hS c v).mp ⟨replay S c v k, hk⟩
  · intro hp
    obtain ⟨N, hN⟩ := (finite_certificate_iff S hS c v).mpr hp
    exact ⟨N, replay_finds_certificate S c v N hN⟩

omit [DecidableEq n] in
/-- The same criterion after the Hand has returned the Schur direction. -/
theorem residual_replay_iff (S : ℝ) (hS : 0 < S) (c : m ⊕ n → ℝ)
    [Invertible (old S c)] (y : n → ℝ) :
    (∃ k, 0 < lower S c (residualLift (old S c) (cross S c) y)
      (replay S c (residualLift (old S c) (cross S c) y) k)) ↔
    0 < quad (added S c-(cross S c)ᴴ*(old S c)⁻¹*cross S c) y := by
  rw [replay_success_iff S hS, ← finite_certificate_iff S hS,
    residual_certificate_iff S hS]

omit [DecidableEq n] in
/-- The mixed, signed residual is certified from an independently checked
Schur budget. No positivity of the whole zeta form is a premise. -/
theorem signed_budget_returns (S : ℝ) (hS : 0 < S) (c : m ⊕ n → ℝ)
    [Invertible (old S c)] (C : Matrix m n ℝ) (a η κ : ℝ) (ha : 0 < a)
    (hbudget : 0 < κ-η^2/a)
    (hcoercive : ∀ x : m → ℝ, a*(x ⬝ᵥ x) ≤ x ⬝ᵥ (old S c *ᵥ x))
    (herror : ∀ y : n → ℝ,
      (CollectiveTransmission.error (old S c) (cross S c) C *ᵥ y) ⬝ᵥ
        (CollectiveTransmission.error (old S c) (cross S c) C *ᵥ y) ≤ η^2*(y ⬝ᵥ y))
    (hrem : ∀ y : n → ℝ, κ*(y ⬝ᵥ y) ≤ y ⬝ᵥ
      (CollectiveTransmission.remainder (old S c) (cross S c) C (added S c) *ᵥ y))
    (y : n → ℝ) (hy : y ≠ 0) :
    ∃ k, 0 < lower S c (residualLift (old S c) (cross S c) y)
      (replay S c (residualLift (old S c) (cross S c) y) k) := by
  apply (residual_replay_iff S hS c y).mpr
  have hb := CollectiveTransmission.residual_lower_bound (old S c) (cross S c) C
    (added S c) (old_hermitian S hS c) a η κ ha hcoercive herror hrem y
  have hypos : 0 < y ⬝ᵥ y := by
    simpa only [star_trivial] using dotProduct_star_self_pos_iff.mpr hy
  exact (mul_pos hbudget hypos).trans_le hb

/-- A newly proved composition law for successive maximal H0 extensions.
It works on distinct values; index multiplicities remain in MirrorTate. -/
theorem maximal_growth_composes (F G H : Finset ℂ) (hFG : F ⊆ G) (hGH : G ⊆ H)
    (hfirst : h0dim G-h0dim F = (G \ F).card)
    (hsecond : h0dim H-h0dim G = (H \ G).card) :
    h0dim H-h0dim F = (H \ F).card := by
  apply (maximal_increment_iff F H (Finset.Subset.trans hFG hGH)).mpr
  intro z hz
  by_cases hzG : z ∈ G
  · exact (maximal_increment_iff F G hFG).mp hfirst z
      (Finset.mem_sdiff.mpr ⟨hzG, (Finset.mem_sdiff.mp hz).2⟩)
  · exact (maximal_increment_iff G H hGH).mp hsecond z
      (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hz).1, hzG⟩)

/-- Composition of positive transmission is obtained from the cohomology,
not merely from the injection of old classes. -/
theorem positive_transmission_composes (F G H : Finset ℂ) (hFG : F ⊆ G) (hGH : G ⊆ H)
    (hF : ∀ z ∈ F, (starRingEnd ℂ) z ∈ F)
    (hG : ∀ z ∈ G, (starRingEnd ℂ) z ∈ G)
    (hH : ∀ z ∈ H, (starRingEnd ℂ) z ∈ H)
    (hfirst : TransmitsMirror (MirrorTate.conjOn (G \ F) (difference_stable F G hF hG)))
    (hsecond : TransmitsMirror (MirrorTate.conjOn (H \ G) (difference_stable G H hG hH))) :
    TransmitsMirror (MirrorTate.conjOn (H \ F) (difference_stable F H hF hH)) := by
  apply (maximal_increment_iff_positive_transmission F H (Finset.Subset.trans hFG hGH) _).mp
  exact maximal_growth_composes F G H hFG hGH
    ((maximal_increment_iff_positive_transmission F G hFG _).mpr hfirst)
    ((maximal_increment_iff_positive_transmission G H hGH _).mpr hsecond)

omit [DecidableEq n] in
/-- Presence gives the actual arithmetic form and retains the full mirror defect. -/
theorem arithmetic_defect (S : ℝ) (hS : 0 < S) (c v : n → ℝ) :
    quad (Gam ZetaSpectrum.spectrum S c) v - quad (primeMatrix S c) v =
      2 * ∑' i, (Gv S c v (ZetaSpectrum.spectrum.γ i)).im^2 := by
  rw [primeMatrix_eq_Wm S hS]
  exact matrix_defect _ S hS c v

/-- Convex return alone cannot create a positive margin out of two
nonpositive margins on the same target. This is not a statement about RH. -/
theorem blend_no_positive_creation {X : Type*} [Fintype X] [DecidableEq X]
    {σ : X → X} (p q : ReversibleTransmission.MirrorProposal σ)
    (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) (hp : p.margin ≤ 0) (hq : q.margin ≤ 0) :
    (p.blend q t h0 h1).margin ≤ 0 := by
  rw [ReversibleTransmission.blend_margin]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h1) hp)
    (mul_nonpos_of_nonneg_of_nonpos h0 hq)


/-- A5/A6 guard: even eventual strict positivity of a continuous polynomial
does not give positivity everywhere. This is not a counterexample for zeta. -/
theorem eventual_positive_not_global :
    (∀ᶠ x : ℝ in atTop, 0 < x^2-1) ∧ ¬ (∀ x : ℝ, 0 ≤ x^2-1) := by
  constructor
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    nlinarith
  · intro h
    have := h 0
    norm_num at this



/-- AF's universal obstruction, expressed in the SAME adaptive site protocol.
If RH is false, every positive old block admits an extension direction for
which every tail-corrected reading is strictly negative. -/
theorem final_return_obstruction (S : ℝ) (hS : 0 < S) (c : m → ℝ)
    [Invertible (primeMatrix S c)] (hA : (primeMatrix S c).PosDef)
    (hnot : ¬ RiemannHypothesis) :
    ∃ (cs : Finset ℝ) (y : cs → ℝ), ∀ N,
      lower S (ConvergenceReturn.centres c cs)
        (residualLift (primeMatrix S c) (cross S (ConvergenceReturn.centres c cs)) y) N < 0 := by
  obtain ⟨cs, y, hy⟩ := ConvergenceReturn.negative_return_of_not_RH S hS c hA hnot
  have hold : old S (ConvergenceReturn.centres c cs) = primeMatrix S c := by
    ext i j
    rfl
  refine ⟨cs, y, fun N => ?_⟩
  apply negative_persists S hS
  rw [← prime_blocks S hS, hold, schur_pullback _ _ _ (primeMatrix_hermitian S hS c)]
  exact hy

end Topimatic.TopimaticsContracts
