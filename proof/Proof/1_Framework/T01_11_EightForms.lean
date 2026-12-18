/- Principal attachment: T1; location: Proof.
Used by the 33 anchors: none; support of T1, imported by its link T01_16_Link (not a proved step of the path).
-/
import Proof.«1_Framework».T01_10_Equivalences
import Proof.«5_The_P_cycle».«53_Returning_readings».T07_02_PrimePositivityCriterion
import Proof.«1_Framework».T01_05_NormBound
import Proof.«4_Entry_before_P».«42_Density_and_rigidity».T03_03_NondegenerateForm
import Proof.«7_The_E_cycle».«71_Presence».T13_01_PlaceValuation

/-!
# EightForms: the eight equivalent forms of RH, in four families

No `sorry`, no `axiom`. Each form is proved equivalent to `RiemannHypothesis` (Mathlib's definition).

* On the zeros: (i) no void; (ii) `Ĥ⁰` full, the mirror acting trivially.
* On a single translate, at every width: (iii) the Hand closed at every notch.
* On combinations, at a fixed width `S`, the inequality (Corollary D′): (iv) `Q_S(G) ≥ 0`, zero side;
  (v) the same quantity computed from the primes; (vi) the form computed from the primes is positive
  definite (`rh_iff_primeSmoothedDensity_pos`, new here); (vii) the gauge read on the opens tends to `0` along
  the sieve (`rh_iff_gauge_tendsto_zero`), in three variants: that gauge, the gauge that fills step
  by step (`rh_iff_gaugeMin_tendsto_zero`), and its contraction at a rate `λ < 1` along an extension
  (`rh_iff_contraction`).
* On combinations, at a fixed width, the equality: (viii) `Q_S(G) = ‖ΦG‖²`.
-/

open Topimatic Topimatic.RigidityFull Filter Topology

noncomputable section

namespace Topimatic.EightForms

variable {ι : Type*}

/-- **Form (vi).** At a fixed width `S > 0`, RH holds iff the Weil form computed from the primes is
positive definite on finite real combinations of translates. -/
theorem rh_iff_primeSmoothedDensity_pos (Z : Spectrum ι) (S : ℝ) (hS : 0 < S) :
    RiemannHypothesis ↔ ∀ (cs : Finset ℝ) (a : ℝ → ℝ), (∃ c ∈ cs, a c ≠ 0) →
      0 < MirrorPrimes.primeSmoothedDensity S cs a := by
  have hEF := HandChain.explicitFormula_all Z
  have hQ : ∀ (cs : Finset ℝ) (a : ℝ → ℝ),
      Q Z.γ (transl S cs a) = MirrorPrimes.primeSmoothedDensity S cs a :=
    fun cs a => PresenceAlign.smoothedDensity_by_primes_transl Z hEF S hS cs a
  constructor
  · rintro hRH cs a ⟨c, hc, hac⟩
    rw [← hQ, (FormBound.form_eq_iff_RH Z S hS).mpr hRH cs a]
    set v : cs → ℝ := fun c => a c with hvdef
    have hv0 : v ≠ 0 := fun e => hac (by simpa [hvdef] using congrFun e ⟨c, hc⟩)
    have hP := ZeroHeights.Gam_posDef_free Z S hS (fun c : cs => (c : ℝ)) Subtype.val_injective
    have hpos := hP.dotProduct_mulVec_pos hv0
    have hq : quad (Gam Z S (fun c : cs => (c : ℝ))) v
        = dotProduct (star v) ((Gam Z S (fun c : cs => (c : ℝ))).mulVec v) := by
      simp [quad, star_trivial]
    rw [← hq, quad_Gam Z S hS] at hpos
    simpa only [NonDegenerate.transl_eq_Gv, hvdef] using hpos
  · intro h
    refine (PrimeConjecture.rh_iff_primeSmoothedDensity_nonneg Z S hS).mpr fun cs a => ?_
    by_cases hz : ∃ c ∈ cs, a c ≠ 0
    · exact (h cs a hz).le
    · push Not at hz
      have h0 : MirrorPrimes.primeSmoothedDensity S cs a = 0 := by
        unfold MirrorPrimes.primeSmoothedDensity
        exact Finset.sum_eq_zero fun c hc => by simp [hz c hc]
      rw [h0]

open Classical in
/-- **The eight forms, in four families.** -/
theorem eight_forms (Z : Spectrum ι) (S₀ : ℝ → ℝ) (H : ℝ) (hS₀ : ∀ c, 0 < S₀ c)
    (hbelow : ∀ i, |(Z.γ i).re| < H → (Z.γ i).im = 0) (S : ℝ) (hS : 0 < S) :
    -- on the zeros
    ((RiemannHypothesis ↔ HandChain.NoVoid Z.γ) ∧
      (RiemannHypothesis ↔ ∀ (F : Finset ι) (hF : ∀ i ∈ F, MirrorTate.mirrorInv Z i ∈ F),
        Nat.card (MirrorTate.H0 (MirrorTate.mirOn Z F hF)) = 2 ^ Nat.card F)) ∧
    -- on a single translate, at every width
    (RiemannHypothesis ↔ ∀ δ : ℝ, 0 < δ → HandClosedAt Z.γ S₀ H δ) ∧
    -- on combinations at width `S`: the inequality
    ((RiemannHypothesis ↔ ∀ (cs : Finset ℝ) (a : ℝ → ℝ), 0 ≤ Q Z.γ (transl S cs a)) ∧
      (RiemannHypothesis ↔ ∀ (cs : Finset ℝ) (a : ℝ → ℝ), 0 ≤ MirrorPrimes.primeSmoothedDensity S cs a) ∧
      (RiemannHypothesis ↔ ∀ (cs : Finset ℝ) (a : ℝ → ℝ), (∃ c ∈ cs, a c ≠ 0) →
        0 < MirrorPrimes.primeSmoothedDensity S cs a) ∧
      ((RiemannHypothesis ↔ ∀ (cs : Finset ℝ) (a : ℝ → ℝ),
          Tendsto (fun N => PlaceZariskiSite.gaugeOn S cs a (PlaceZariskiSite.sieveOpen N)) atTop (𝓝 0)) ∧
        (RiemannHypothesis ↔ ∀ (cs : Finset ℝ) (a : ℝ → ℝ),
          Tendsto (PlaceZariskiSite.gaugeMin S cs a) atTop (𝓝 0)) ∧
        (RiemannHypothesis ↔ ∀ (cs : Finset ℝ) (a : ℝ → ℝ), ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧
          ∃ φ : ℕ → ℕ, StrictMono φ ∧
            ∀ k, PlaceZariskiSite.gaugeMin S cs a (φ (k + 1)) ≤ lam * PlaceZariskiSite.gaugeMin S cs a (φ k)))) ∧
    -- on combinations at width `S`: the equality
    (RiemannHypothesis ↔ ∀ (cs : Finset ℝ) (a : ℝ → ℝ),
      Q Z.γ (transl S cs a) = ∑' i, ‖transl S cs a (Z.γ i)‖ ^ 2) := by
  obtain ⟨_, hvoid, htate, hhand, _, hQ⟩ := HandChain.chain Z S₀ H hS₀ hbelow
  exact ⟨⟨hvoid, htate⟩, hhand,
    ⟨hQ S hS, PrimeConjecture.rh_iff_primeSmoothedDensity_nonneg Z S hS, rh_iff_primeSmoothedDensity_pos Z S hS,
      ⟨PlaceZariskiSite.rh_iff_gauge_tendsto_zero Z (HandChain.explicitFormula_all Z) hS,
        PlaceZariskiSite.rh_iff_gaugeMin_tendsto_zero Z (HandChain.explicitFormula_all Z) hS,
        PlaceZariskiSite.rh_iff_contraction Z (HandChain.explicitFormula_all Z) hS⟩⟩,
    (FormBound.form_eq_iff_RH Z S hS).symm⟩

end Topimatic.EightForms

