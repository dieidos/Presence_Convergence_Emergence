/- Part 8 of the proof; location: Proof.
Principal attachment: T1; location: Proof.
Used by the 33 anchors: none (it names the anchors of its block; the path is in 000_RiemannHypothesisPractice.lean).
Topimatics: T1, T16, A8, A15. A reading block: A8 and A15 touch neither T1 nor T16; they are the passages of E towards P and C.
It imports the links of its four objects and reads Entry 8 (Topimatic.ProofEntries.ExactMirror), which takes up the form of T12 and the closure ❤ = ♡ of T1.
Like the seven other Parts it reads its four anchors, which keep their hypotheses; no object is claimed to imply another.
Unlike them it also carries statements of its own: the eight formulations and their reversibility, the closure,
the statements of `TopimaticsFinal`, the order of an occurrence (`OccurrenceOrder`) and
`rh_of_total_named_order_receipts`, a variant of the theorem of receipts. None of them is a step of the path.
It also brings into the compiled proof, by import only, three supports that are not steps of the path:
the generic verifier of the second Hand (cycle C: AliciaGenericCell, AliciaVerificationRectangleCount, AliciaVerificationRectangleVerifier; level A,
sound under the soundness of the boxes on their panels), the prime jet of the fixed verification rectangle (AliciaJetPanels), and the
strengthening of T12 for the third Hand (SeparatedBlocksUniform: a loss independent of the number of terms).
It also imports three short statements cited by the article: extending a realization while keeping what is acquired
(RealizationExtension, second Hand, T10), the three terms (ThreeTerms, T3) and the positive reference of the primes
(PrimeReference, first Hand, T7).
It also imports the rank attained in the extension of a realization (RealizationRank, second Hand, T10); the
receipt of order for a multiple copy (AliciaOrderReceipt, second Hand, T8);
the sheaf of places for an arbitrary placement, whose restriction is the transmission
from hand to hand (PlaceSheaf, PlaceSheafHands, T8); the count of the zeros of the derivative and its reader
(AliciaDerivativeCount, T13; AliciaDerivativeVerifier, A10); step G5 of level B (AliciaPrimeJetGeneric, T13).
The arithmetic of the reader at a scale and an enclosure of pi read from the piece, and the existence
of sound boxes for every verification rectangle (ScaledPieces, SpanWidth, QBoundWidth, ScaledVerifier, ContourGeometry, BoxAround,
SumWidth, SoundPanelsExist, ScaledReader, A10), the binary format with its proved round trip (BinaryPiece, A10);
the verification of the Riemann hypothesis up to a height by wide and thin cuts (VerifiedHeight, A10);
the test of the boxes of a piece in slices, with the soundness of the boxes it accepts and the theorem of
receipts it yields (BoxSlicedTest, A10);
the bound on the large circle of the jet, which removes the hypothesis `large` from the theorems of the jet
(JetLargeCircle, T13);
the public prover of the kernel, which covers every occurrence if and only if RH, with no premise
(PublicProverConverse, A10);
the states PCE and the morphisms DANS (PCEMorphisms, T16).
The theorem of receipts (EngineReceipts), its instances (AliciaReceiptInstance, AliciaOrderInstance) and its converse
(AliciaReceiptConverse, AliciaScaledConverse, AliciaBinaryConverse) are imported by the root 000, which brings
`receipts_iff_closure_full` into its import cone. -/
import Proof.«1_Framework».T01_16_Link
import Proof.«6_The_C_cycle».«61_Alicias_classes».T08_15_AliciaReadingMirror
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_31_AliciaCheckedContours
import Proof.«7_The_E_cycle».«71_Presence».T13_11_AliciaPrimeJet
import Proof.«7_The_E_cycle».«71_Presence».T13_12_AliciaPrimeJetGeneric
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_32_AliciaJetPanels
import Proof.«6_The_C_cycle».«61_Alicias_classes».T08_13_AliciaGenericCell
import Proof.«6_The_C_cycle».«60_Second_Hand».T13_09_AliciaVerificationRectangleCount
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_08_AliciaVerificationRectangleVerifier
import Proof.«7_The_E_cycle».«70_Third_Hand».T12_13_SeparatedBlocksUniform
import Proof.«6_The_C_cycle».«60_Second_Hand».T10_04_RealizationExtension
import Proof.«4_Entry_before_P».«42_Density_and_rigidity».T03_05_ThreeTerms
import Proof.«5_The_P_cycle».«50_First_Hand».T07_26_PrimeReference
import Proof.«6_The_C_cycle».«60_Second_Hand».T10_05_RealizationRank
import Proof.«6_The_C_cycle».«60_Second_Hand».T08_14_AliciaOrderReceipt
import Proof.«6_The_C_cycle».«60_Second_Hand».T13_10_AliciaDerivativeCount
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_09_AliciaDerivativeVerifier
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_15_ScaledPieces
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_16_SpanWidth
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_18_QBoundWidth
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_19_ScaledVerifier
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_13_ContourGeometry
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_17_BoxAround
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_22_SumWidth
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_23_SoundPanelsExist
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_21_ScaledReader
import Proof.«2_Emergence».T16_48_PCEMorphisms
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_20_BinaryPiece
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_26_VerifiedHeight
import Proof.«6_The_C_cycle».«60_Second_Hand».T08_16_PlaceSheaf
import Proof.«6_The_C_cycle».«60_Second_Hand».T08_17_PlaceSheafHands
import Proof.«6_The_C_cycle».«61_Alicias_classes».T08_11_Blessing
import Proof.«2_Emergence».T16_47_Link
import Proof.«9_Conclusion».A08_03_Link
import Proof.«9_Conclusion».A15_02_Link
import Proof.«9_Conclusion».«Alicia_08_HeartClosurePCE»
import Proof.«4_Entry_before_P».«Alicia_01_VoidPCE»
import Proof.«5_The_P_cycle».«Alicia_02_CohomologyPCE»
import Proof.«5_The_P_cycle».«Alicia_03_HandGesturesPCE»
import Proof.«6_The_C_cycle».«Alicia_04_CollectiveTransmissionPCE»
import Proof.«6_The_C_cycle».«Alicia_05_BlessingPCE»
import Proof.«7_The_E_cycle».«Alicia_06_PositiveExtensionPCE»
import Proof.«7_The_E_cycle».«Alicia_07_ResumptionPCE»
import Proof.«8_AF».AF_15_PairMomentCertificate
import Proof.«8_AF».AF_01_UniversalClosure
import Proof.«1_Framework».T01_02_ZetaSpectrum
import Proof.«6_The_C_cycle».«61_Alicias_classes».T08_07_HeartReturns
import Proof.«6_The_C_cycle».«61_Alicias_classes».T08_09_HandTransfer
import Proof.«8_AF».AF_04_ExternalClosure
import Proof.«8_AF».AF_17_Topimatics
import Proof.«8_AF».AF_02_UniversalReplay
import Proof.«8_AF».AF_20_ReplaySucceeds
import Proof.«6_The_C_cycle».«61_Alicias_classes».T08_06_HandToHand
import Proof.«6_The_C_cycle».«64_Collective_reception».A10_06_ClosedVerdict
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_42_BoxSlicedTest
import Proof.«7_The_E_cycle».«71_Presence».T13_13_JetLargeCircle
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_73_PublicProverConverse

/-! # Part 8. Topimatics: T1, T16, A8, A15. A reading block: A8 and A15 touch neither T1 nor T16; they are the passages of E towards P and C. -/

#check @Topimatic.TopimaticsDiagram.T01
#check @Topimatic.TopimaticsDiagram.T16
#check @Topimatic.TopimaticsDiagram.A08
#check @Topimatic.TopimaticsDiagram.A15

/-! Entry 8: one of the eight equivalent formulations of RH, read in four roles. -/
#check @Topimatic.ProofEntries.ExactMirror.Presence
#check @Topimatic.ProofEntries.ExactMirror.Convergence
#check @Topimatic.ProofEntries.ExactMirror.Emergence
#check @Topimatic.ProofEntries.ExactMirror.Alicia

/-! ## The eight formulations of T1 and the closure ❤ = ♡
These declarations
use the eight Entries, so they stay in Proof. -/

open Topimatic
noncomputable section
namespace Topimatic.ProofEntries
variable {ι : Type*}

def property (i : Fin 8) (Z : Spectrum ι) (S₀ : ℝ → ℝ) (H S : ℝ) : Prop :=
  match i.val with
  | 0 => NoVoid.Property Z S₀ H S
  | 1 => FullCohomology.Property Z S₀ H S
  | 2 => ClosedHand.Property Z S₀ H S
  | 3 => SpectralPositivity.Property Z S₀ H S
  | 4 => PrimePositivity.Property Z S₀ H S
  | 5 => StrictPrimePositivity.Property Z S₀ H S
  | 6 => VanishingGauge.Property Z S₀ H S
  | _ => ExactMirror.Property Z S₀ H S

theorem rh_iff_property (i : Fin 8) (Z : Spectrum ι) (S₀ : ℝ → ℝ) (H : ℝ) (hS₀ : ∀ c, 0 < S₀ c)
    (hbelow : ∀ i, |(Z.γ i).re| < H → (Z.γ i).im = 0) (S : ℝ) (hS : 0 < S) :
    RiemannHypothesis ↔ property i Z S₀ H S := by
  fin_cases i
  · exact NoVoid.rh_iff Z S₀ H hS₀ hbelow S hS
  · exact FullCohomology.rh_iff Z S₀ H hS₀ hbelow S hS
  · exact ClosedHand.rh_iff Z S₀ H hS₀ hbelow S hS
  · exact SpectralPositivity.rh_iff Z S₀ H hS₀ hbelow S hS
  · exact PrimePositivity.rh_iff Z S₀ H hS₀ hbelow S hS
  · exact StrictPrimePositivity.rh_iff Z S₀ H hS₀ hbelow S hS
  · exact VanishingGauge.rh_iff Z S₀ H hS₀ hbelow S hS
  · exact ExactMirror.rh_iff Z S₀ H hS₀ hbelow S hS

/-- Any two formulations are interchangeable under the same setup.
This proves neither formulation without an additional premise. -/
theorem reversible (i j : Fin 8) (Z : Spectrum ι) (S₀ : ℝ → ℝ) (H : ℝ) (hS₀ : ∀ c, 0 < S₀ c)
    (hbelow : ∀ i, |(Z.γ i).re| < H → (Z.γ i).im = 0) (S : ℝ) (hS : 0 < S) :
    property i Z S₀ H S ↔ property j Z S₀ H S :=
  (rh_iff_property i Z S₀ H hS₀ hbelow S hS).symm.trans
    (rh_iff_property j Z S₀ H hS₀ hbelow S hS)

inductive Role
  | presence | convergence | emergence | alicia
  deriving DecidableEq, Fintype

/-- The existing final T15–T16 contract retains its hypotheses. -/
abbrev final_link := @TopimaticsDiagram.AF_universal_iff

end Topimatic.ProofEntries

/-! Central assembly: ❤ = ♡ iff each of the eight RH formulations.
No positive extension is asserted without its original hypotheses. -/
open Classical Topimatic
noncomputable section
namespace Topimatic.AliciaHeart
abbrev Closure := @TopimaticsClosure.HeartEqualsHeart
abbrev Blessed := @TopimaticsClosure.Blessed
abbrev empty_blessed := @TopimaticsClosure.empty_blessed

variable {ι : Type*} [DecidableEq ι]

theorem closure_iff_formulation (i : Fin 8) (Z : Spectrum ι)
    (S₀ : ℝ → ℝ) (H : ℝ) (hS₀ : ∀ c, 0 < S₀ c)
    (hbelow : ∀ i, |(Z.γ i).re| < H → (Z.γ i).im = 0) (S : ℝ) (hS : 0 < S) :
    TopimaticsClosure.HeartEqualsHeart (MirrorTate.mirrorInv Z) ↔
      ProofEntries.property i Z S₀ H S :=
  (TopimaticsClosure.heart_eq_heart_iff_RH Z).trans
    (ProofEntries.rh_iff_property i Z S₀ H hS₀ hbelow S hS)

theorem closure_iff_all_formulations (Z : Spectrum ι)
    (S₀ : ℝ → ℝ) (H : ℝ) (hS₀ : ∀ c, 0 < S₀ c)
    (hbelow : ∀ i, |(Z.γ i).re| < H → (Z.γ i).im = 0) (S : ℝ) (hS : 0 < S) :
    TopimaticsClosure.HeartEqualsHeart (MirrorTate.mirrorInv Z) ↔
      ∀ i : Fin 8, ProofEntries.property i Z S₀ H S := by
  constructor
  · intro h i
    exact (closure_iff_formulation i Z S₀ H hS₀ hbelow S hS).mp h
  · intro h
    exact (closure_iff_formulation 0 Z S₀ H hS₀ hbelow S hS).mpr (h 0)
section MAND
open MirrorTate

private abbrev Z := ZetaSpectrum.spectrum

/-- The finite test on AF can be read through any selected entry. A
negative endpoint excludes that formulation; a successful receipt stays local. -/
theorem tested_pair_for_formulation (entry : Fin 8) (S₀ : ℝ → ℝ) (H S : ℝ)
    (hS₀ : ∀ c, 0 < S₀ c) (hbelow : ∀ l, |(Z.γ l).re| < H → (Z.γ l).im = 0)
    (hS : 0 < S) {i j : ZetaSpectrum.Idx}
    (distinct : i ≠ j)
    (stable : TopimaticsClosure.Stable (mirrorInv Z) {i,j})
    (height : i.1.val.im = j.1.val.im) (a c b w ε : ℚ)
    (ac : a ≤ c) (cb : c ≤ b) (pos : 0 < w)
    (centre : ‖Z.γ i + Z.γ j - 2*((c:ℝ):ℂ)‖ ≤ (w:ℝ))
    (L U : ℝ)
    (lo : L ≤ (2*((Z.γ i)^2+(Z.γ j)^2)-(Z.γ i + Z.γ j)^2).re)
    (hi : (2*((Z.γ i)^2+(Z.γ j)^2)-(Z.γ i + Z.γ j)^2).re ≤ U)
    (width : U-L ≤ (w:ℝ)^2/2) (target : 4*w*(b-a+w) < ε) :
    ({i,j} : Finset ZetaSpectrum.Idx).card = 2 ∧ ((U < 0 ∧ ¬ ProofEntries.property entry Z S₀ H S) ∨ (0 ≤ U ∧
      ReleasedDiskReceipt a b ε {i,j})) := by
  obtain ⟨two, outcomes⟩ := TopimaticsDiagram.AF_moment_return distinct stable height a c b w ε
    ac cb pos centre L U lo hi width target
  refine ⟨two, outcomes.imp ?_ id⟩
  rintro ⟨neg,notRH⟩
  exact ⟨neg,fun h => notRH ((ProofEntries.rh_iff_property entry Z S₀ H hS₀ hbelow S hS).mpr h)⟩

end MAND

end Topimatic.AliciaHeart


/-! Presence, Convergence, Emergence: the practice of RH.
Topimatics assembles the eight formulations; Alicia's ❤ = ♡ specifies the
exhaustive positive extension contract. Their equivalence is the final connection.
The 33-object diagram and its restricted edge contracts are in `AF_17_Topimatics`.
This does not construct an unconditional universal arithmetic prover. -/
open Classical Topimatic
noncomputable section
namespace Topimatic.TopimaticsFinal
variable {ι : Type*} [DecidableEq ι]

theorem topimatics_iff_heart (Z : Spectrum ι) (S₀ : ℝ → ℝ) (H : ℝ)
    (hS₀ : ∀ c, 0 < S₀ c)
    (hbelow : ∀ i, |(Z.γ i).re| < H → (Z.γ i).im = 0) (S : ℝ) (hS : 0 < S) :
    (∀ i : Fin 8, ProofEntries.property i Z S₀ H S) ↔
      TopimaticsClosure.HeartEqualsHeart (MirrorTate.mirrorInv Z) :=
  (AliciaHeart.closure_iff_all_formulations Z S₀ H hS₀ hbelow S hS).symm

abbrev heart_iff_RH := @AliciaHeart.zeta_closure_iff_RH

/-- At the original parameters of the eight entries, their conjunction for
zeta is equivalent to arbitrarily fine receipts on every stable double cell. -/
theorem eight_iff_double_cell_receipts (S₀ : ℝ → ℝ) (H : ℝ) (hS₀ : ∀ c, 0 < S₀ c)
    (hbelow : ∀ i, |(ZetaSpectrum.spectrum.γ i).re| < H → (ZetaSpectrum.spectrum.γ i).im = 0)
    (S : ℝ) (hS : 0 < S) :
    (∀ i : Fin 8, ProofEntries.property i ZetaSpectrum.spectrum S₀ H S) ↔
      AliciaHeart.DoubleCellReceipts := by
  have exactMirror := ProofEntries.ExactMirror.zeta_iff_double_cell_receipts S₀ H S hS
  constructor
  · exact fun h => exactMirror.mp (h 7)
  · intro receipts i
    exact (ProofEntries.reversible i 7 ZetaSpectrum.spectrum S₀ H hS₀ hbelow S hS).mpr
      (exactMirror.mpr receipts)

local notation "Zζ" => ZetaSpectrum.spectrum

/-- The five conclusions of Theorem F give the exhaustive contracts for the same
zeta spectrum and width. The reverse direction uses success on every signed request. -/
theorem palindrome_iff_heart_entries_replay (S₀ : ℝ → ℝ) (H S : ℝ) (hS : 0 < S)
    (hS₀ : ∀ c, 0 < S₀ c)
    (hbelow : ∀ i, |(ZetaSpectrum.spectrum.γ i).re| < H → (ZetaSpectrum.spectrum.γ i).im = 0) :
    (ImplicationIII ZetaSpectrum.spectrum.γ ∧ Palindrome.Full Zζ ∧ Palindrome.PositiveMemory Zζ ∧
      Palindrome.Extensions Zζ S ∧ Palindrome.Gap Zζ S) ↔
    (TopimaticsClosure.HeartEqualsHeart (MirrorTate.mirrorInv Zζ) ∧
      RHIntegration.ExternalProver Zζ ∧ (∀ i : Fin 8, ProofEntries.property i Zζ S₀ H S) ∧
      AliciaHeart.DoubleCellReceipts ∧
      ∀ (F : Finset ℝ) (a : ℝ → ℝ), (∃ c ∈ F, a c ≠ 0) →
        ∃ r : ℕ, 0 < SiteHandReturn.lower S (fun c : F => (c : ℝ)) (fun c => a c)
          (SiteHandReturn.replay S (fun c : F => (c : ℝ)) (fun c => a c) r)) := by
  classical
  constructor
  · intro h
    have rh := (Palindrome.palindrome_closure Zζ S hS).mpr h
    have heart := AliciaHeart.zeta_closure_iff_RH.mpr rh
    exact ⟨heart, RHIntegration.zeta_prover_iff_RH.mpr rh,
      (topimatics_iff_heart Zζ S₀ H hS₀ hbelow S hS).mpr heart,
      AliciaHeart.rh_iff_small_receipts_on_double_cells.mp rh,
      (ReplaySucceeds.replay_always_iff_RH S hS).mpr rh⟩
  · rintro ⟨_, _, _, _, replay⟩
    exact (Palindrome.palindrome_closure Zζ S hS).mp
      ((ReplaySucceeds.replay_always_iff_RH S hS).mp replay)

/-- For the ideal verdict at one positive width, the absence of a Negative verdict on every
test is equivalent to blessing the initial height block and each successive slice. -/
theorem no_negativeVerdict_iff_blessed_slices (S : ℝ) (hS : 0 < S) :
    (∀ (F : Finset ℝ) (a : ℝ → ℝ) (m : ℕ), PointOne.verdictC S F a m ≠ .negative) ↔
      TopimaticsClosure.Blessed (MirrorTate.mirrorInv Zζ) (RHIntegration.heightBlock Zζ 0) ∧
      ∀ n, TopimaticsClosure.Blessed (MirrorTate.mirrorInv Zζ) (HandToHand.slice Zζ n) :=
  (PointOne.rh_iff_no_negativeVerdict S hS).symm.trans HandToHand.zeta_slices_iff_RH.symm

/-- Each requested occurrence may use its own stable precedent. The first n gifts bless their
union with the acquired block and retain the energy of every earlier request prefix. -/
theorem blessed_request_prefix (F₀ : Finset ZetaSpectrum.Idx)
    (acquired : TopimaticsClosure.Blessed (MirrorTate.mirrorInv Zζ) F₀)
    (request : ℕ → ZetaSpectrum.Idx) (n : ℕ)
    (gifts : ∀ k < n, ∃ (D : Finset ZetaSpectrum.Idx)
      (stable : TopimaticsClosure.Stable (MirrorTate.mirrorInv Zζ) D) (member : request k ∈ D),
      AliciaHandTransfer.namedClass D stable ⟨request k, member⟩ ≠ 0) :
    let stage := fun m => F₀ ∪ (Finset.range m).image request
    TopimaticsClosure.Blessed (MirrorTate.mirrorInv Zζ) (stage n) ∧
      ∀ m ≤ n, stage m ⊆ stage n ∧
        ∀ x : ZetaSpectrum.Idx → ℝ, (∀ i, i ∉ stage m → x i = 0) →
          (∑ i ∈ stage n, x i * x (MirrorTate.mirrorInv Zζ i)) =
            ∑ i ∈ stage m, x i * x (MirrorTate.mirrorInv Zζ i) := by
  classical
  have fixed : ∀ i ∈ (Finset.range n).image request, MirrorTate.mirrorInv Zζ i = i := by
    intro i hi
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨D, stable, member, gift⟩ := gifts k (Finset.mem_range.mp hk)
    have value := (AliciaHeart.mandClass_on_zeta_block D stable ⟨request k, member⟩).mp gift
    by_contra moved
    simp [AliciaHeart.mandDiagonal_eq, moved] at value
  refine ⟨(TopimaticsClosure.respond_union _ (MirrorTate.mirrorInv_inv Zζ) F₀ _ acquired fixed).2.2, ?_⟩
  intro m hm
  have retained := Finset.union_subset_union (Finset.Subset.rfl (s := F₀))
    (Finset.image_subset_image (f := request) (Finset.range_mono hm))
  exact ⟨retained, TopimaticsClosure.preserve_old_energy _ _ _ retained⟩


end Topimatic.TopimaticsFinal


namespace Topimatic.OccurrenceOrder

open MirrorTate AliciaHeart
abbrev Point := {s : ℂ // ZetaSpectrum.IsNT s}
local notation "σ" => mirrorInv ZetaSpectrum.spectrum

/-- Count all copies of the specified physical point in an exhaustive cell. -/
theorem fibre_count (F : Finset ZetaSpectrum.Idx) (z : Point)
    (covers : ∀ i : ZetaSpectrum.Idx, i.1.val = z.val → i ∈ F) :
    (F.filter (fun i => i.1.val = z.val)).card = (analyticOrderAt riemannZeta z.val).toNat := by
  classical
  let e : ↥(F.filter (fun i => i.1.val = z.val)) ≃
      {i : ZetaSpectrum.Idx // 1/2 + Complex.I * ZetaSpectrum.gam i = z.val} :=
    Equiv.subtypeEquivRight fun i => by
      rw [Finset.mem_filter, ZetaSpectrum.rho_gam]
      exact ⟨And.right, fun h => ⟨covers i h, h⟩⟩
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using
    (Nat.card_congr e).trans (ZetaSpectrum.card_fibre z.property)

theorem order_of_single_support (F : Finset ZetaSpectrum.Idx) (z : Point)
    (exactCell : ∀ i : ZetaSpectrum.Idx, i ∈ F ↔ i.1.val = z.val) :
    (analyticOrderAt riemannZeta z.val).toNat = F.card := by
  classical
  have h := fibre_count F z (fun i => (exactCell i).mpr)
  have allAt : F.filter (fun i => i.1.val = z.val) = F :=
    Finset.filter_true_of_mem fun i hi => (exactCell i).mp hi
  rwa [allAt, eq_comm] at h

/-- Vanishing through degree |F|-1 at the given point supplies the missing
lower bound; counting the entire containing cell supplies the upper bound. -/
theorem order_of_count_and_jet (F : Finset ZetaSpectrum.Idx) (z : Point)
    (covers : ∀ i : ZetaSpectrum.Idx, i.1.val = z.val → i ∈ F)
    (jet : ∀ k < F.card, iteratedDeriv k riemannZeta z.val = 0) :
    (analyticOrderAt riemannZeta z.val).toNat = F.card := by
  classical
  have analytic := ZetaSpectrum.analyticOnNhd_zeta z.val z.property.ne_one
  have lower := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero analytic).mpr jet
  apply Nat.le_antisymm
  · rw [← fibre_count F z covers]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  · simpa using ENat.toNat_le_toNat lower (ZetaSpectrum.order_ne_top z.property.ne_one)

/-- A certified lower order and a strict fibre majority suffice for the
requested zero-based slot, even when the cell also contains other points. -/
theorem receipt_of_majority_lower_order (F : Finset ZetaSpectrum.Idx)
    (stable : TopimaticsClosure.Stable σ F) (z : Point)
    (covers : ∀ i : ZetaSpectrum.Idx, i.1.val = z.val → i ∈ F)
    (m k : ℕ) (lower : m ≤ (analyticOrderAt riemannZeta z.val).toNat)
    (majority : F.card < 2 * m) (requested : k < m) :
    ∃ (slot : Fin (analyticOrderAt riemannZeta z.val).toNat)
       (mem : (⟨z,slot⟩ : ZetaSpectrum.Idx) ∈ F),
       slot.val = k ∧ AliciaHandTransfer.namedClass F stable ⟨⟨z,slot⟩,mem⟩ ≠ 0 := by
  let slot : Fin (analyticOrderAt riemannZeta z.val).toNat := ⟨k, lt_of_lt_of_le requested lower⟩
  let i : ZetaSpectrum.Idx := ⟨z,slot⟩
  have mem := covers i rfl
  refine ⟨slot, mem, rfl, (mandClass_on_zeta_block F stable ⟨i,mem⟩).mpr ?_⟩
  have diag := mand_return_of_order_count stable i covers
    (by change F.card < 2 * (analyticOrderAt riemannZeta z.val).toNat; omega)
  change mandDiagonal σ i ≠ 0
  rw [diag]
  norm_num


/-- Produce a class for precisely the requested natural copy number. Existence
of such a named receipt is equivalent to the finite ordinal test. -/
theorem receipt_iff_copy_in_range (F : Finset ZetaSpectrum.Idx) (stable : TopimaticsClosure.Stable σ F)
    (z : Point) (covers : ∀ i : ZetaSpectrum.Idx, i.1.val = z.val → i ∈ F)
    (order : (analyticOrderAt riemannZeta z.val).toNat = F.card) (k : ℕ) :
    (∃ (slot : Fin (analyticOrderAt riemannZeta z.val).toNat)
       (mem : (⟨z,slot⟩ : ZetaSpectrum.Idx) ∈ F),
       slot.val = k ∧ AliciaHandTransfer.namedClass F stable ⟨⟨z,slot⟩,mem⟩ ≠ 0) ↔ k < F.card := by
  constructor
  · rintro ⟨slot, _, rfl, _⟩
    exact order ▸ slot.isLt
  · intro hk
    exact receipt_of_majority_lower_order F stable z covers F.card k order.ge (by omega) hk


/-- On an exhaustive cell, summing point orders for a power counts each source
occurrence exactly n times. The set of physical points can have any cardinality. -/
theorem power_count_on_cell (F : Finset ZetaSpectrum.Idx) (n : ℕ)
    (exhaustive : ∀ i ∈ F, ∀ j : ZetaSpectrum.Idx, j.1.val = i.1.val → j ∈ F) :
    (∑ z ∈ F.image (fun i : ZetaSpectrum.Idx => i.1.val),
      analyticOrderNatAt (riemannZeta ^ n) z) = n * F.card := by
  classical
  let point := fun i : ZetaSpectrum.Idx => i.1.val
  rw [Finset.card_eq_sum_card_image point F, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z hz
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
  rw [analyticOrderNatAt_pow (ZetaSpectrum.analyticOnNhd_zeta i.1.val i.1.property.ne_one),
    nsmul_eq_mul]
  exact congrArg (n * ·) (fibre_count F i.1 (exhaustive i hi)).symm

/-- A square count of two forces one source occurrence in the entire stable
cell. Its named class is blessed. Square slots 0 and 1 return to this same
source, distinguished by their remainders; every larger slot is absent. -/
theorem square_two_named_return (F : Finset ZetaSpectrum.Idx)
    (stable : TopimaticsClosure.Stable σ F)
    (exhaustive : ∀ i ∈ F, ∀ j : ZetaSpectrum.Idx, j.1.val = i.1.val → j ∈ F)
    (two : (∑ z ∈ F.image (fun i : ZetaSpectrum.Idx => i.1.val),
      analyticOrderNatAt (riemannZeta ^ 2) z) = 2) :
    ∃ (i : ZetaSpectrum.Idx) (hi : i ∈ F), F = {i} ∧
      AliciaHandTransfer.namedClass F stable ⟨i,hi⟩ ≠ 0 ∧
      analyticOrderNatAt riemannZeta i.1.val = 1 ∧
      analyticOrderNatAt (riemannZeta ^ 2) i.1.val = 2 ∧
      ∀ k : ℕ, (k < analyticOrderNatAt (riemannZeta ^ 2) i.1.val ↔ k / 2 = 0) ∧
        2 * (k / 2) + k % 2 = k := by
  classical
  rw [power_count_on_cell F 2 exhaustive] at two
  have one : F.card = 1 := by omega
  obtain ⟨i, cell⟩ := Finset.card_eq_one.mp one
  have hi : i ∈ F := cell ▸ Finset.mem_singleton_self i
  have upper := (fibre_count F i.1 (exhaustive i hi)).symm.trans_le
    (Finset.card_le_card (Finset.filter_subset _ _))
  have pos := i.1.property.order_pos
  have simple : analyticOrderNatAt riemannZeta i.1.val = 1 := by
    change (analyticOrderAt riemannZeta i.1.val).toNat = 1
    omega
  have square : analyticOrderNatAt (riemannZeta ^ 2) i.1.val = 2 := by
    calc
      _ = 2 • analyticOrderNatAt riemannZeta i.1.val :=
        analyticOrderNatAt_pow (ZetaSpectrum.analyticOnNhd_zeta i.1.val i.1.property.ne_one) 2
      _ = 2 := by simp [simple]
  refine ⟨i, hi, cell, AliciaHandTransfer.namedClass_ne_zero_of_singleton F stable i hi one,
    simple, square, ?_⟩
  intro k
  rw [square]
  omega


/-- A contour proving that the derivative has no zero in the cell supplies
this pointwise premise for every zero there, even if the cell contains several
distinct zeros. The only valid zero-based copy at each such point is zero. -/
theorem copies_of_derivative_nonzero (z : Point) (hd : deriv riemannZeta z.val ≠ 0) :
    analyticOrderNatAt riemannZeta z.val = 1 ∧
      ∀ k : ℕ, (∃ slot : Fin (analyticOrderNatAt riemannZeta z.val), slot.val = k) ↔ k = 0 := by
  have order := AnalyticAt.analyticOrderAt_eq_one_of_zero_deriv_ne_zero
    (ZetaSpectrum.analyticOnNhd_zeta z.val z.property.ne_one) z.property.1 hd
  have simple : analyticOrderNatAt riemannZeta z.val = 1 := by
    simp [analyticOrderNatAt, order]
  refine ⟨simple, ?_⟩
  rw [simple]
  intro k
  constructor
  · rintro ⟨slot, rfl⟩
    exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ slot.isLt)
  · rintro rfl
    exact ⟨0, rfl⟩


/-- A single exact polynomial identity identifies all the occurrences in the
cell, with their algebraic multiplicities, at the prescribed point. -/
theorem order_of_cell_polynomial (F : Finset ZetaSpectrum.Idx) (z : Point)
    (covers : ∀ i : ZetaSpectrum.Idx, i.1.val = z.val → i ∈ F)
    (identity : (∏ i ∈ F, (Polynomial.X - Polynomial.C i.1.val)) =
      (Polynomial.X - Polynomial.C z.val) ^ F.card) :
    (analyticOrderAt riemannZeta z.val).toNat = F.card := by
  classical
  apply order_of_single_support F z
  intro i
  refine ⟨fun hi => ?_, covers i⟩
  have atRoot := congrArg (Polynomial.eval i.1.val) identity
  simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_pow] at atRoot
  have vanishes : (∏ j ∈ F, (i.1.val - j.1.val)) = 0 :=
    Finset.prod_eq_zero hi (sub_self _)
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero (vanishes.symm.trans atRoot).symm)

/-- A proof of count preservation in arbitrarily small cells around the *same*
point identifies the entire fibre there. A finite sequence of sampled counts
does not supply the universally quantified premise. -/
theorem order_of_shrinking_counts (F : Finset ZetaSpectrum.Idx) (z : Point)
    (covers : ∀ i : ZetaSpectrum.Idx, i.1.val = z.val → i ∈ F)
    (shrink : ∀ ε : ℝ, 0 < ε → ∃ G : Finset ZetaSpectrum.Idx,
      G ⊆ F ∧ G.card = F.card ∧ ∀ i ∈ G, dist i.1.val z.val < ε) :
    (analyticOrderAt riemannZeta z.val).toNat = F.card := by
  apply order_of_single_support F z
  intro i
  refine ⟨fun hi => ?_, covers i⟩
  by_contra h
  obtain ⟨G, sub, card, near⟩ := shrink _ (dist_pos.mpr h)
  have same : G = F := Finset.eq_of_subset_of_card_le sub card.ge
  exact (lt_irrefl _) (near i (same ▸ hi))

/-- The analytic order at the certified point determines all lower derivatives
and a receipt for each requested copy of a mirror-stable cell. -/
theorem jet_and_receipt_of_order (F : Finset ZetaSpectrum.Idx) (stable : TopimaticsClosure.Stable σ F)
    (z : Point) (covers : ∀ i : ZetaSpectrum.Idx, i.1.val = z.val → i ∈ F)
    (order : (analyticOrderAt riemannZeta z.val).toNat = F.card) (k : ℕ) :
    (∀ j < F.card, iteratedDeriv j riemannZeta z.val = 0) ∧
    ((∃ (slot : Fin (analyticOrderAt riemannZeta z.val).toNat)
        (mem : (⟨z,slot⟩ : ZetaSpectrum.Idx) ∈ F),
        slot.val = k ∧ AliciaHandTransfer.namedClass F stable ⟨⟨z,slot⟩,mem⟩ ≠ 0) ↔ k < F.card) := by
  refine ⟨?_, receipt_iff_copy_in_range F stable z covers order k⟩
  apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero
    (ZetaSpectrum.analyticOnNhd_zeta z.val z.property.ne_one)).mp
  rw [← order]
  exact ENat.coe_toNat_le_self _


/-- T13 and T14 supply an exhaustive stable double cell at a common height.
One exact zero at its critical midpoint lets Alicia infer the second copy.
The derivative vanishing follows from the order; there is no derivative input. -/
theorem order_two_of_alicia_midpoint (i j : ZetaSpectrum.Idx) (distinct : i ≠ j)
    (stable : TopimaticsClosure.Stable σ {i,j}) (t : ℝ)
    (height : ∀ k ∈ ({i,j} : Finset _), k.1.val.im = t)
    (covers : ∀ k : ZetaSpectrum.Idx, k.1.val = (⟨1/2,t⟩ : ℂ) → k ∈ ({i,j} : Finset _))
    (zero : riemannZeta (⟨1/2,t⟩ : ℂ) = 0) :
    (analyticOrderAt riemannZeta (⟨1/2,t⟩ : ℂ)).toNat = 2 := by
  let z : Point := ⟨⟨1/2,t⟩, zero, by norm_num, by norm_num⟩
  have mark := (AliciaBlessingAudit.collective_iff_midpoint_zero i j distinct stable t height covers).mpr zero
  have blessed := (AliciaBlessingAudit.zeta_two_topimatics _ stable (Finset.card_pair distinct)).mp mark
  have fixed := (TopimaticsClosure.blessed_iff_fixed _ (mirrorInv_inv _) _).mp blessed
  have same : ∀ k : ZetaSpectrum.Idx, k ∈ ({i,j} : Finset _) ↔ k.1.val = z.val := by
    intro k
    refine ⟨fun hk => ?_, covers k⟩
    have axis := (mirrorInv_fixed_iff ZetaSpectrum.spectrum k).mp (fixed k hk)
    change (ZetaSpectrum.gam k).im = 0 at axis
    rw [ZetaSpectrum.gam_im] at axis
    exact Complex.ext (by change k.1.val.re = 1/2; linarith) (height k hk)
  exact (order_of_single_support _ z same).trans (Finset.card_pair distinct)


/-- In an exhaustive stable pair an exactly vanishing real discriminant
identifies both copies and the analytic order at their recovered midpoint. -/
theorem order_two_of_zero_discriminant (i j : ZetaSpectrum.Idx) (distinct : i ≠ j)
    (stable : TopimaticsClosure.Stable σ {i,j})
    (covers : ∀ k : ZetaSpectrum.Idx, k.1.val = i.1.val → k ∈ ({i,j} : Finset _))
    (zeroD : AliciaBlessingAudit.momentDiscriminant (ZetaSpectrum.gam i) (ZetaSpectrum.gam j) = 0) :
    i.1.val = j.1.val ∧
    i.1.val = 1/2 + Complex.I * ((ZetaSpectrum.gam i + ZetaSpectrum.gam j) / 2) ∧
    (analyticOrderAt riemannZeta i.1.val).toNat = 2 := by
  classical
  have mark := (AliciaBlessingAudit.double_mark_iff_moment i j distinct stable).mpr zeroD.ge
  have blessed := (AliciaBlessingAudit.zeta_two_topimatics _ stable (Finset.card_pair distinct)).mp mark
  have fixed := (TopimaticsClosure.blessed_iff_fixed _ (mirrorInv_inv _) _).mp blessed
  have hi : (ZetaSpectrum.gam i).im = 0 :=
    (mirrorInv_fixed_iff ZetaSpectrum.spectrum i).mp (fixed i (by simp))
  have hj : (ZetaSpectrum.gam j).im = 0 :=
    (mirrorInv_fixed_iff ZetaSpectrum.spectrum j).mp (fixed j (by simp))
  unfold AliciaBlessingAudit.momentDiscriminant at zeroD
  rw [show ∀ u v : ℂ, 2*(u^2+v^2)-(u+v)^2 = (u-v)^2 by intros; ring] at zeroD
  simp [pow_two, Complex.mul_re, hi, hj] at zeroD
  have eqGam : ZetaSpectrum.gam i = ZetaSpectrum.gam j := by
    apply Complex.ext
    · nlinarith
    · rw [hi, hj]
  have same : i.1.val = j.1.val := by
    rw [← ZetaSpectrum.rho_gam i, ← ZetaSpectrum.rho_gam j, eqGam]
  refine ⟨same, ?_, ?_⟩
  · rw [← eqGam, ← ZetaSpectrum.rho_gam i]
    ring
  · apply (order_of_single_support _ i.1 ?_).trans (Finset.card_pair distinct)
    intro k
    refine ⟨fun hk => ?_, covers k⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · rfl
    · exact same.symm


/-- On one height, a polynomial square is nonnegative on every horizontal
displacement. Its value at the requested point is one. Its contour trace
therefore bounds the number of copies at that point, even in a mixed cell. -/
theorem order_le_quartic_trace (F : Finset ZetaSpectrum.Idx) (z : Point)
    (covers : ∀ i : ZetaSpectrum.Idx, i.1.val = z.val → i ∈ F)
    (height : ∀ i ∈ F, i.1.val.im = z.val.im) (a : ℝ) :
    ((analyticOrderAt riemannZeta z.val).toNat : ℝ) ≤
      ∑ i ∈ F, ((1 - (a : ℂ) * (i.1.val-z.val)^2)^2).re := by
  classical
  let w := fun i : ZetaSpectrum.Idx => ((1 - (a : ℂ) * (i.1.val-z.val)^2)^2).re
  let D := F.filter (fun i => i.1.val = z.val)
  have mass : (∑ i ∈ D, w i) = (D.card : ℝ) := by
    calc
      _ = ∑ _i ∈ D, (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro i hi
        have eqp := (Finset.mem_filter.mp hi).2
        simp [w, eqp]
      _ = _ := by simp
  rw [← fibre_count F z covers, ← mass]
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
  intro i hi _
  have realDiff : i.1.val - z.val = ((i.1.val.re-z.val.re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [height i hi]
  dsimp [w]
  rw [realDiff]
  norm_cast
  positivity


/-- The label requested by the caller is blessed from the order certificate
in the accepted act. Total finite production and replay of those acts imply RH. -/
theorem rh_of_total_named_order_receipts {Act : Type*}
    (emit : ZetaSpectrum.Idx → ℕ → Option Act)
    (read : ZetaSpectrum.Idx → Act → Option (Finset ZetaSpectrum.Idx))
    (checked : ∀ i act F, read i act = some F →
      TopimaticsClosure.Stable σ F ∧ (∀ j : ZetaSpectrum.Idx, j.1.val = i.1.val → j ∈ F) ∧
      (analyticOrderAt riemannZeta i.1.val).toNat = F.card)
    (total : ∀ i, ∃ stage act F, emit i stage = some act ∧ read i act = some F) :
    RiemannHypothesis := by
  classical
  let receive := fun (i : ZetaSpectrum.Idx) (act : Act) =>
    (read i act).map (fun _ => ({i} : Finset ZetaSpectrum.Idx))
  apply TopimaticsClosure.rh_of_total_engine_replay ZetaSpectrum.spectrum emit receive
  · intro i act G accepted
    cases h : read i act with
    | none => simp [receive, h] at accepted
    | some F =>
      have same : ({i} : Finset ZetaSpectrum.Idx) = G := by simpa [receive, h] using accepted
      subst G
      obtain ⟨stable, covers, order⟩ := checked i act F h
      have pos := i.1.property.order_pos
      have diag := mand_return_of_order_count stable i covers (by omega)
      have fixed : σ i = i := by
        by_contra moved
        simp [mandDiagonal_eq, moved] at diag
      refine ⟨Finset.mem_singleton_self _, (TopimaticsClosure.blessed_iff_fixed σ
        (mirrorInv_inv ZetaSpectrum.spectrum) {i}).mpr ?_⟩
      intro j hj
      simpa only [Finset.mem_singleton.mp hj] using fixed
  · intro i
    obtain ⟨stage, act, F, produced, accepted⟩ := total i
    exact ⟨stage, act, {i}, produced, by simp [receive, accepted]⟩


end Topimatic.OccurrenceOrder

/-! Attachments of the files below, each checked on the diagram: `T08_22` and
`T08_23` read the edge T8 -> T10; `T15_38`, `T15_39` and `AF_25` read AF (T15 -> T16); `T15_40`
reads T13 -> T15 and T15 -> T14. -/
example : (8, 10) ∈ Topimatic.TopimaticsDiagram.edges := by decide
example : (15, 16) ∈ Topimatic.TopimaticsDiagram.edges := by decide
example : (13, 15) ∈ Topimatic.TopimaticsDiagram.edges := by decide
example : (15, 14) ∈ Topimatic.TopimaticsDiagram.edges := by decide
