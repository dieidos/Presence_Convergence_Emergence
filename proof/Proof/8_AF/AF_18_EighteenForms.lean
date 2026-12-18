/- Principal attachment: AF; location: Proof.
Used by the 33 anchors: none. Proved in full (no `sorry`, no new axiom); not imported by the 33 anchors, so outside their closure; cited by the article.
Role: support of AF, attached to its link of the schema path; not a proved step of the path. -/
import Proof.«8_AF».AF_11_AdmissibleWidth
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_20_CentreConvexity
import Proof.«5_The_P_cycle».«54_Almost_all_centres».T06_02_KContinuity
import Proof.«8_AF».AF_15_PairMomentCertificate
import Proof.«8_AF».AF_01_UniversalClosure
import Proof.«1_Framework».T01_11_EightForms
import Proof.«8_AF».AF_17_Topimatics
import Proof.«6_The_C_cycle».«61_Alicias_classes».T08_03_Orbits
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_14_SignedFamilies
import Proof.«7_The_E_cycle».«71_Presence».T13_02_PairMoments
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_13_PivotCertificate
import Proof.«1_Framework».T01_14_EmptyPalm
import Proof.«1_Framework».T01_02_ZetaSpectrum

/-! Attribution validated by the author.
Eighteen equivalent forms of the Riemann hypothesis: one for the introduction, one per theorem
of the Topimatics diagram (T1 to T16), one for the conclusion.
Sixteen are theorems already proved in `Proof/`, restated here as a single statement each.
Two are new, for the theorems that carried none: T5 (the window, at every height) and T6 (the bad
centres, of measure zero), together with the continuity of `k` in the centre.
Each vertex T of the diagram is a theorem fixed by `Proof/8_AF/AF_17_Topimatics.lean`; the form
kept here is its universal statement, the one equivalent to RH. The conclusion is the theorem of
the article's Conclusion, the closed chain. Edge AF carries the same form as T2.
Each is an equivalence: proving the right-hand side of any single one would prove the hypothesis.
Attached variants, not counted: convexity in the precision under T14, convexity in the centre
under T15. There remain eighteen forms. -/

noncomputable section

open Topimatic MeasureTheory

namespace Topimatic.EighteenForms

variable {ι : Type*}

/-! ## The eighteen forms -/

/-- **Introduction.** All zeros lie on the line. -/
theorem intro (Z : Spectrum ι) : RiemannHypothesis ↔ Pure Z.γ :=
  ⟨pure_of_RH Z, RH_of_pure Z⟩

open Classical in
/-- **T1 · Relation and closure.** ❤ = ♡. -/
theorem T1 (Z : Spectrum ι) :
    RiemannHypothesis ↔ TopimaticsClosure.HeartEqualsHeart (MirrorTate.mirrorInv Z) :=
  (TopimaticsClosure.heart_eq_heart_iff_RH Z).symm

/-- **T2 · Resumption of the return.** `T02 := ReversibleTransmission.resumption_success`: faithful
proposals whose margin tends to a strictly positive limit make the transmission emerge. Its
universal statement: every finite stable block has such a sequence (the "link from the
resumption to the final theorem" of the Conclusion). -/
theorem T2 (Z : Spectrum ι) : RiemannHypothesis ↔ RHIntegration.ExternalProver Z :=
  (RHIntegration.external_prover_iff_RH Z).symm

/-- **T3 · Density and rigidity.** The normalised ratio stays uniformly away from `−1`. -/
theorem T3 (Z : Spectrum ι) (S : ℝ) (hS : 0 < S) :
    RiemannHypothesis ↔ ∃ ε : ℝ, 0 < ε ∧ ∀ (cs : Finset ℝ) (a : ℝ → ℝ),
      (-1 + ε) * (∑' i, ‖transl S cs a (Z.γ i)‖ ^ 2) ≤ Q Z.γ (transl S cs a) :=
  AliciaAudit.rh_iff_uniform_lower_gap Z S hS

/-- **T4 · Barrier of upper bounds.** The Hand closed at every notch below `½`. -/
theorem T4 (Z : Spectrum ι) (S₀ : ℝ → ℝ) (hS₀ : ∀ c, 0 < S₀ c) :
    RiemannHypothesis ↔ ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → HandClosedAt Z.γ S₀ 0 δ :=
  HbelowFree.rh_iff_below_half_free Z S₀ hS₀

/-- **T5 · Certified window.** The sign holds on the window `[H₀, H₀ + 10]`, at every height
and every width. This is frontier A5: passing from the window to all windows. -/
theorem T5 (Z : Spectrum ι) :
    RiemannHypothesis ↔ ∀ S : ℝ, 0 < S → ∀ H₀ : ℝ, ∀ c ∈ Set.Icc H₀ (H₀ + 10), 0 ≤ k Z.γ S c :=
  ⟨fun h S hS _ c _ => (implicationIII_iff_RH Z).mpr h S hS c,
    fun h => (implicationIII_iff_RH Z).mp fun S hS c => h S hS c c ⟨le_rfl, by linarith⟩⟩

/-- **T6 · Almost all centres.** At every width, the bad centres have measure zero.
This is frontier A6: the article proves density zero; measure zero is equivalent to RH. -/
theorem T6 (Z : Spectrum ι) :
    RiemannHypothesis ↔ ∀ S : ℝ, 0 < S → volume {c : ℝ | k Z.γ S c < 0} = 0 := by
  constructor
  · intro h S hS
    have hempty : {c : ℝ | k Z.γ S c < 0} = ∅ := by
      ext c
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      exact (implicationIII_iff_RH Z).mpr h S hS c
    rw [hempty, measure_empty]
  · intro h
    refine (implicationIII_iff_RH Z).mp fun S hS c => ?_
    have hopen : IsOpen {c : ℝ | k Z.γ S c < 0} :=
      isOpen_lt (KContinuity.continuous_k Z hS) continuous_const
    have hemp := (hopen.measure_eq_zero_iff volume).mp (h S hS)
    by_contra hneg
    have hc : c ∈ {c : ℝ | k Z.γ S c < 0} := not_le.mp hneg
    rw [hemp] at hc
    exact hc

/-- **T7 · Return of the readings.** The smoothed density computed from the primes is nonnegative. -/
theorem T7 (Z : Spectrum ι) (S : ℝ) (hS : 0 < S) :
    RiemannHypothesis ↔ ∀ (cs : Finset ℝ) (a : ℝ → ℝ), 0 ≤ MirrorPrimes.primeSmoothedDensity S cs a :=
  PrimeConjecture.rh_iff_primeSmoothedDensity_nonneg Z S hS

/-- **T8 · Alicia classes.** `Ĥ⁰` is full on every finite stable set. -/
theorem T8 (Z : Spectrum ι) :
    RiemannHypothesis ↔ ∀ (F : Finset ι) (hF : ∀ i ∈ F, MirrorTate.mirrorInv Z i ∈ F),
      Nat.card (MirrorTate.H0 (MirrorTate.mirOn Z F hF)) = 2 ^ Nat.card F :=
  MirrorTate.rh_iff_tate_full Z

/-- **T9 · Positive transmission.** The mirror is transmitted positively on every stable block. -/
theorem T9 (Z : Spectrum ι) :
    RiemannHypothesis ↔ ∀ (F : Finset ι) (hF : ∀ i ∈ F, MirrorTate.mirrorInv Z i ∈ F),
      CohomologyTransmission.TransmitsMirror (MirrorTate.mirOn Z F hF) :=
  CohomologyTransmission.rh_iff_positive_cohomology Z

/-- **T10 · Collective reception.** Every new term has a strictly positive pivot. -/
theorem T10 (Z : Spectrum ι) (S : ℝ) (hS : 0 < S) :
    RiemannHypothesis ↔ ∀ (n : ℕ) (c : ℕ → ℝ), Set.InjOn c (Set.Iio n) →
      BandSchur.PivotsPos (NewPivots.Bw Z S c) (List.range n) :=
  NewPivots.rh_iff_new_pivots Z S hS

/-- **T11 · Transport of the margin.** The gauge contracts along an extension. -/
theorem T11 (Z : Spectrum ι) {S : ℝ} (hS : 0 < S) :
    RiemannHypothesis ↔ ∀ (cs : Finset ℝ) (a : ℝ → ℝ), ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∀ j, PlaceZariskiSite.gaugeMin S cs a (φ (j + 1)) ≤ lam * PlaceZariskiSite.gaugeMin S cs a (φ j) :=
  PlaceZariskiSite.rh_iff_contraction Z (HandChain.explicitFormula_all Z) hS

/-- **T12 · Squares on a band.** The form is a sum of squares: blessing equals grasping. -/
theorem T12 (Z : Spectrum ι) (S : ℝ) (hS : 0 < S) :
    RiemannHypothesis ↔ ∀ (cs : Finset ℝ) (a : ℝ → ℝ),
      Q Z.γ (transl S cs a) = ∑' i, ‖transl S cs a (Z.γ i)‖ ^ 2 :=
  (FormBound.form_eq_iff_RH Z S hS).symm

/-- **T13 · Presence.** The exact defect, made explicit, vanishes for every combination. -/
theorem T13 (Z : Spectrum ι) (S : ℝ) (hS : 0 < S) :
    RiemannHypothesis ↔ ∀ (cs : Finset ℝ) (a : ℝ → ℝ),
      ∑' i, ((transl S cs a (Z.γ i)).im) ^ 2 = 0 :=
  (SignedGluing.all_defects_zero_iff_RH Z S hS).symm

/-- **T14 · Convergence.** The descent `S ↦ S/√n` meets no negative smoothed density. -/
theorem T14 (Z : Spectrum ι) {S : ℝ} (hS : 0 < S) :
    RiemannHypothesis ↔ ∀ n : ℕ, 1 ≤ n → ∀ c : ℝ, 0 ≤ k Z.γ (S / Real.sqrt n) c :=
  Closure.rh_iff_descent_nonneg Z hS

/-- Variant of T14, not counted: convexity in the precision. At the same centre, the smoothed density at
the harmonic-mean width is below the geometric mean of the two smoothed densities. -/
theorem T14_precision (Z : Spectrum ι) :
    RiemannHypothesis ↔ PrecisionClosure.PrecisionConvex Z :=
  PrecisionClosure.rh_iff_precisionConvex Z

/-- **T15 · Alicia's Hand.** The Hand closed at every notch. -/
theorem T15 (Z : Spectrum ι) (S₀ : ℝ → ℝ) (hS₀ : ∀ c, 0 < S₀ c) :
    RiemannHypothesis ↔ ∀ δ : ℝ, 0 < δ → HandClosedAt Z.γ S₀ 0 δ :=
  hand_corollary Z S₀ 0 hS₀ fun _ h => absurd h (not_lt.mpr (abs_nonneg _))

/-- Variant of T15, not counted: convexity in the centre, the two-term minor of the arithmetic
matrix: the hand held out everywhere, no hollowed palm. -/
theorem T15_centre (Z : Spectrum ι) :
    RiemannHypothesis ↔ CentreConvexity.CentreConvex Z :=
  CentreConvexity.rh_iff_centreConvex Z

/-- **T16 · Emergence.** The constant `Λ_R` vanishes. -/
theorem T16 (Z : Spectrum ι) : RiemannHypothesis ↔ LambdaR Z.γ = 0 :=
  (AdmissibleWidth.lambdaR_eq_zero_iff_RH Z).symm

/-- **Conclusion · Topimatics theorem.** The statement of the article's Conclusion
(`Palindrome.palindrome_closure`): at a fixed width, the chain closes. Implication III of the
Hand, `Ĥ⁰` maximal everywhere, positive transmission, the new pivots and the uniform barrier
above `−N` hold together, or none does. -/
theorem conclusion (Z : Spectrum ι) (S : ℝ) (hS : 0 < S) :
    RiemannHypothesis ↔ ImplicationIII Z.γ ∧ Palindrome.Full Z ∧ Palindrome.PositiveMemory Z
      ∧ Palindrome.Extensions Z S ∧ Palindrome.Gap Z S :=
  Palindrome.palindrome_closure Z S hS

end Topimatic.EighteenForms

