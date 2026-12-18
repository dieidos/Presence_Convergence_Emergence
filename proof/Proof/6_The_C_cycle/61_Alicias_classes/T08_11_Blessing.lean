/- Principal attachment: T8; location: Proof.
Used by the 33 anchors: none; support of T8, imported by its link (attachments in the diagram of the article: T8, T9, AF).
Cited by the article and by its diagram. -/
import Proof.«8_AF».AF_17_Topimatics
import Proof.«6_The_C_cycle».«61_Alicias_classes».T08_10_FibreReceipts
import Proof.«6_The_C_cycle».«61_Alicias_classes».T08_07_HeartReturns
import Proof.«6_The_C_cycle».«61_Alicias_classes».T08_09_HandTransfer
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_13_PivotCertificate
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Lagrange
import Proof.«7_The_E_cycle».«71_Presence».T13_02_PairMoments
import Proof.«4_Entry_before_P».«42_Density_and_rigidity».T03_01_OneWidthDensity

/-! Audit of the blessing of the Hand of Alicia.

The original signed reading Q, its equality with the spectral grasp, and
the retention of an already checked certificate are distinct statements.
This file makes the finite cohomological part and its extension explicit.
It adds corollaries, not a new numbered fundamental theorem.

`fixedPart` is a subblock of spectral INDICES, not a maximal positive
subspace of an arbitrary quadratic form. In particular, a free orbit has
a symmetric positive direction even though it contributes no H0 class.
No RH assumption, oracle or new axiom is used in the structural results.
-/
noncomputable section
namespace Topimatic.AliciaBlessingAudit
open Classical Finset TopimaticsClosure

variable {ι : Type*} [DecidableEq ι]

/-- All fixed indices already present in the request. This is not a decision
procedure for locating zeta zeros. -/
def fixedPart (σ : ι → ι) (F : Finset ι) : Finset ι :=
  F.filter (fun i => σ i = i)

theorem part_blessed (σ : ι → ι) (hinv : Function.Involutive σ) (F : Finset ι) :
    Blessed σ (fixedPart σ F) := by
  apply (blessed_iff_fixed σ hinv _).mpr
  intro i hi
  exact (mem_filter.mp hi).2

/-- This is the greatest block of fixed points in F, including overlapping requests. -/
theorem blessed_subblock_iff (σ : ι → ι) (hinv : Function.Involutive σ)
    (K F : Finset ι) (hKF : K ⊆ F) :
    Blessed σ K ↔ K ⊆ fixedPart σ F := by
  rw [blessed_iff_fixed σ hinv K]
  constructor
  · intro h i hi
    exact mem_filter.mpr ⟨hKF hi, h i hi⟩
  · intro h i hi
    exact (mem_filter.mp (h hi)).2

theorem part_monotone (σ : ι → ι) {F G : Finset ι} (hFG : F ⊆ G) :
    fixedPart σ F ⊆ fixedPart σ G :=
  filter_subset_filter _ hFG

/-- The fixed occurrences received up to height n. -/
def blessedHeightBlock (Z : Spectrum ι) (n : ℕ) : Finset ι :=
  fixedPart (MirrorTate.mirrorInv Z) (RHIntegration.heightBlock Z n)

/-- Each stage is blessed, and the increasing chain eventually contains exactly the fixed occurrences. -/
theorem blessed_height_chain (Z : Spectrum ι) :
    (∀ n, Blessed (MirrorTate.mirrorInv Z) (blessedHeightBlock Z n)) ∧
    Monotone (blessedHeightBlock Z) ∧
    ∀ i, (∃ n, i ∈ blessedHeightBlock Z n) ↔ MirrorTate.mirrorInv Z i = i := by
  refine ⟨fun n => part_blessed _ (MirrorTate.mirrorInv_inv Z) _,
    fun _ _ h => part_monotone _ (RHIntegration.heightBlock_mono Z h), ?_⟩
  intro i
  constructor
  · rintro ⟨n, hi⟩
    exact (mem_filter.mp hi).2
  · intro fixed
    obtain ⟨n, hn⟩ := RHIntegration.finite_request_covered Z {i}
    exact ⟨n, mem_filter.mpr ⟨hn (mem_singleton_self i), fixed⟩⟩


theorem part_union (σ : ι → ι) (F G : Finset ι) :
    fixedPart σ (F ∪ G) = fixedPart σ F ∪ fixedPart σ G := by
  ext i
  simp [fixedPart, or_and_right]

/-- The same fixed-index part restricts to the overlap of two hands. -/
theorem part_inter (σ : ι → ι) (F G : Finset ι) :
    fixedPart σ (F ∩ G) = fixedPart σ F ∩ fixedPart σ G := by
  ext i
  simp only [fixedPart, mem_filter, mem_inter]
  tauto

/-- A precedent singleton certifies a common part for any family of receivers
containing the requested label, even when their other labels differ. -/
theorem shared_part_of_precedent_count {J : Type*} (σ : ι → ι) (D : Finset ι)
    (stable : Stable σ D) (one : D.card = 1) (i : ι) (hd : i ∈ D)
    (hands : J → Finset ι) (shared : ∀ j, i ∈ hands j) :
    i ∈ fixedPart σ D ∧ ∀ j, i ∈ fixedPart σ (hands j) := by
  obtain ⟨k,hk⟩ := card_eq_one.mp one
  have fix : σ i = i := (mem_singleton.mp (hk ▸ stable i hd)).trans
    (mem_singleton.mp (hk ▸ hd)).symm
  exact ⟨mem_filter.mpr ⟨hd,fix⟩,fun j => mem_filter.mpr ⟨shared j,fix⟩⟩

/-- For a one-occurrence cell, the overlap with its image and the size of their union
both detect whether the selected occurrence is fixed. -/
theorem singleton_mirror_lens (σ : ι → ι) (D : Finset ι) (i : ι)
    (one : D.card = 1) (requested : i ∈ D) :
    (σ i = i ↔ i ∈ D ∩ D.image σ) ∧
    (σ i = i ↔ (D ∪ D.image σ).card = 1) ∧
    (σ i ≠ i ↔ (D ∪ D.image σ).card = 2) := by
  obtain ⟨j, rfl⟩ := card_eq_one.mp one
  have same := mem_singleton.mp requested
  subst j
  by_cases fixed : σ i = i
  · simp [fixed]
  · simp [fixed, card_pair (Ne.symm fixed)]


/-- A named occurrence in an imposed cell D can join the acquired block F
when its enclosing stable block E has count one. Energy on old coefficients is preserved. -/
theorem respond_to_counted_enclosure (σ : ι → ι) (hinv : Function.Involutive σ)
    (F D E : Finset ι) (acquired : Blessed σ F) (enclosed : D ⊆ E)
    (stable : Stable σ E) (one : E.card = 1) (i : ι) (requested : i ∈ D) :
    F ⊆ F ∪ {i} ∧ i ∈ F ∪ {i} ∧ Blessed σ (F ∪ {i}) ∧
      ∀ x : ι → ℝ, (∀ j, j ∉ F → x j = 0) →
        (∑ j ∈ F ∪ {i}, x j * x (σ j)) = ∑ j ∈ F, x j * x (σ j) := by
  have member := enclosed requested
  have fixed : σ i = i := card_le_one_iff.mp one.le (stable i member) member
  obtain ⟨retained, covered, blessed⟩ := respond_union σ hinv F {i} acquired (by simpa using fixed)
  exact ⟨retained, covered (mem_singleton_self i), blessed, preserve_old_energy σ F _ retained⟩


/-- Heredity retains every old class and counts exactly the new fixed indices. -/
theorem part_increment (σ : ι → ι) (F G : Finset ι) (hFG : F ⊆ G) :
    (fixedPart σ G).card - (fixedPart σ F).card =
      (fixedPart σ (G \ F)).card := by
  have he : fixedPart σ (G \ F) = fixedPart σ G \ fixedPart σ F := by
    ext i
    simp only [fixedPart, mem_filter, mem_sdiff]
    tauto
  rw [he, card_sdiff_of_subset (part_monotone σ hFG)]

/-- Link to the already constructed Tate cohomology, with spectral multiplicities
kept as separate indices. Cardinal 2^p is its F2 coordinate dimension p. -/
theorem part_cohomology_card (σ : ι → ι) (hinv : Function.Involutive σ)
    (F : Finset ι) (hF : Stable σ F) :
    Nat.card (MirrorTate.H0 (onBlock σ F hF)) = 2^(fixedPart σ F).card := by
  rw [MirrorTate.tate_H0_card _ (onBlock_involutive σ hinv F hF)]
  let e : {x : F // onBlock σ F hF x = x} ≃ ↥(fixedPart σ F) :=
    { toFun := fun x => ⟨x.val.val, mem_filter.mpr
        ⟨x.val.property, congrArg Subtype.val x.property⟩⟩
      invFun := fun x => ⟨⟨x.val, (mem_filter.mp x.property).1⟩,
        Subtype.ext (mem_filter.mp x.property).2⟩
      left_inv := fun x => by apply Subtype.ext; rfl
      right_inv := fun x => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

theorem maximal_increment_iff_new_fixed (σ : ι → ι) (F G : Finset ι)
    (hFG : F ⊆ G) :
    (fixedPart σ G).card - (fixedPart σ F).card = (G \ F).card ↔
      ∀ i ∈ G \ F, σ i = i := by
  rw [part_increment σ F G hFG]
  exact card_filter_eq_iff

/-- The actual universal growth request: every finite stable extension, rather
than a chosen chain of successful extensions. -/
def UniversalMaximalGrowth (σ : ι → ι) : Prop :=
  ∀ F G : Finset ι, Stable σ F → Stable σ G → F ⊆ G →
    (fixedPart σ G).card - (fixedPart σ F).card = (G \ F).card

theorem universal_growth_iff_heart (σ : ι → ι) (hinv : Function.Involutive σ) :
    UniversalMaximalGrowth σ ↔ HeartEqualsHeart σ := by
  rw [closure_iff_fixed σ hinv]
  constructor
  · intro h i
    have hG : Stable σ {i, σ i} := by
      intro j hj
      simp only [mem_insert, mem_singleton] at hj ⊢
      rcases hj with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl (hinv i)
    have hg := h ∅ {i, σ i} (by intro j hj; simp at hj) hG (empty_subset _)
    have hf := (maximal_increment_iff_new_fixed σ ∅ {i, σ i} (empty_subset _)).mp hg
    exact hf i (by simp)
  · intro h F G _ _ hFG
    apply (maximal_increment_iff_new_fixed σ F G hFG).mpr
    exact fun i _ => h i

/-- No hidentify or positive-margin premise is needed for this equivalence.
It does not assert either of its two equivalent propositions. -/
theorem zeta_universal_growth_iff_RH :
    UniversalMaximalGrowth (MirrorTate.mirrorInv ZetaSpectrum.spectrum) ↔
      RiemannHypothesis :=
  (universal_growth_iff_heart _ (MirrorTate.mirrorInv_inv _)).trans
    (heart_eq_heart_iff_RH ZetaSpectrum.spectrum)

/-- Match the earlier distinct-value version of the dimension. -/
theorem conjugate_part_card (F : Finset ℂ) :
    (fixedPart (starRingEnd ℂ) F).card = CohomologyTransmission.h0dim F := by
  simp only [fixedPart, CohomologyTransmission.h0dim, Complex.conj_eq_iff_im]

/-- Nonempty retained blessing together with a free pair: a structural model,
not a claim that zeta possesses an off-line zero. -/
def oneFixedOnePair : Option Bool → Option Bool := Option.map Bool.not

theorem oneFixedOnePair_involutive : Function.Involutive oneFixedOnePair := by
  intro i
  cases i with
  | none => rfl
  | some b => cases b <;> rfl

theorem retained_blessing_with_free_pair :
    Blessed oneFixedOnePair {none} ∧
    Subsingleton (MirrorTate.H1 oneFixedOnePair) ∧
    ¬ UniversalMaximalGrowth oneFixedOnePair := by
  refine ⟨?_, MirrorTate.tate_H1_trivial _ oneFixedOnePair_involutive, ?_⟩
  · apply (blessed_iff_fixed _ oneFixedOnePair_involutive _).mpr
    intro i hi
    have hi' : i = none := mem_singleton.mp hi
    subst i
    rfl
  · intro h
    have hf := (closure_iff_fixed _ oneFixedOnePair_involutive).mp
      ((universal_growth_iff_heart _ oneFixedOnePair_involutive).mp h)
    have bad := hf (some false)
    cases bad

end Topimatic.AliciaBlessingAudit


-- Types, not names alone, decide what the existing blessing proves.
#check @Topimatic.SignedGluing.defect_identity
#check @Topimatic.PresenceAlign.form_eq_iff_pure
#check @Topimatic.ReversibleTransmission.blessing_survives_extension
#check @Topimatic.ReversibleTransmission.received_maximal_growth
#check @Topimatic.ReversibleTransmission.heart_calls_external
#check @Topimatic.AliciaHandPivot.finger_certificate_iff
#check @Topimatic.TopimaticsClosure.response_exists_iff


namespace Topimatic.AliciaBlessingAudit

open Classical MirrorTate
variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- Proposition ♡ on one multiplicity label, with both readings of the
MAND retained. Unequal squared readings detect exactly its Tate class. -/
theorem mand_class_iff_polarisation (σ : Y → Y) (hσ : Function.Involutive σ) (i : Y) :
    let e : Y → ℝ := fun j => if j = i then 1 else 0
    (QuotientAddGroup.mk (AliciaHeart.mandOrbitRepresentative σ hσ i) : H0 σ) ≠ 0 ↔
      (∑ j, (e j + e (σ j))^2) ≠ ∑ j, (e j - e (σ j))^2 := by
  dsimp only
  rw [AliciaHeart.mandOrbitClass_ne_zero_iff]
  let e : Y → ℝ := fun j => if j = i then 1 else 0
  have diag : AliciaHeart.mandDiagonal σ i = ∑ j, e j * e (σ j) := by
    rw [AliciaHeart.mandDiagonal_eq, Finset.sum_eq_single i]
    · by_cases h : σ i = i <;> simp [e,h]
    · intro j _ h
      simp [e,h]
    · simp
  change AliciaHeart.mandDiagonal σ i ≠ 0 ↔
    (∑ j, (e j + e (σ j))^2) ≠ ∑ j, (e j - e (σ j))^2
  rw [diag, polarisation e (fun j => e (σ j))]
  constructor
  · intro h he
    apply h
    rw [he, sub_self]
  · intro h he
    apply h
    linarith


/-- The constant integral representative, defined before any fixed point is known. -/
def ones (σ : Y → Y) : (Dif σ).ker := ⟨fun _ => 1, by
  rw [AddMonoidHom.mem_ker]; funext y; simp [Dif_apply]⟩

theorem mark_nonzero (σ : Y → Y) (hs : Function.Involutive σ) :
    (QuotientAddGroup.mk (ones σ) : H0 σ) ≠ 0 ↔ ∃ i, σ i=i := by
  rw [ne_eq,QuotientAddGroup.eq_zero_iff,← red_ker σ hs,AddMonoidHom.mem_ker]
  constructor
  · contrapose!
    intro h
    funext i
    exact (h i.val i.property).elim
  · rintro ⟨i,hi⟩ h
    have he := congrFun h ⟨i,hi⟩
    simp [red,ones] at he

theorem two_cell_blessing (σ : Y → Y) (hs : Function.Involutive σ)
    (n : (Finset.univ : Finset Y).card=2) :
    (QuotientAddGroup.mk (ones σ) : H0 σ) ≠ 0 ↔ CohomologyTransmission.TransmitsMirror σ := by
  rw [mark_nonzero σ hs,CohomologyTransmission.transmitsMirror_iff_fixed σ hs]
  constructor
  · rintro ⟨i,hi⟩ y
    by_cases h : y=i
    · simpa [h] using hi
    · have hsy : σ y ≠ i := fun eq => h (hs.injective (eq.trans hi.symm))
      have hcnt : ((Finset.univ : Finset Y).erase i).card≤1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i),n]
      exact Finset.card_le_one.mp hcnt (σ y) (by simp [hsy]) y (by simp [h])
  · intro hf
    have hne : (Finset.univ : Finset Y).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨i,_⟩ := hne
    exact ⟨i,hf i⟩


theorem zeta_two_topimatics (C : Finset ZetaSpectrum.Idx)
    (stable : TopimaticsClosure.Stable (mirrorInv ZetaSpectrum.spectrum) C)
    (hc : C.card = 2) :
    (QuotientAddGroup.mk (ones (mirOn ZetaSpectrum.spectrum C stable)) :
      H0 (mirOn ZetaSpectrum.spectrum C stable)) ≠ 0 ↔
    TopimaticsClosure.Blessed (mirrorInv ZetaSpectrum.spectrum) C := by
  classical
  rw [two_cell_blessing _ (mirOn_inv _ _ _) (by simpa using hc),
      CohomologyTransmission.transmitsMirror_iff_fixed _ (mirOn_inv _ _ _),
      TopimaticsClosure.blessed_iff_fixed _ (mirrorInv_inv _)]
  constructor
  · intro h i hi
    exact congrArg Subtype.val (h ⟨i,hi⟩)
  · intro h i
    exact Subtype.ext (h i i.property)

private abbrev Zζ := ZetaSpectrum.spectrum
local notation "σζ" => mirrorInv Zζ

/-- Every failure of closure is already visible on its two-index orbit. -/
theorem rh_iff_all_double_marks :
    RiemannHypothesis ↔ ∀ (C : Finset ZetaSpectrum.Idx) (hs : TopimaticsClosure.Stable σζ C),
      C.card = 2 → (QuotientAddGroup.mk (ones (mirOn Zζ C hs)) : H0 (mirOn Zζ C hs)) ≠ 0 := by
  classical
  rw [← TopimaticsClosure.heart_eq_heart_iff_RH Zζ,
    TopimaticsClosure.closure_iff_fixed _ (mirrorInv_inv Zζ)]
  constructor
  · intro hf C hs hn
    exact (zeta_two_topimatics C hs hn).mpr
      ((TopimaticsClosure.blessed_iff_fixed _ (mirrorInv_inv Zζ) C).mpr (fun i _ => hf i))
  · intro hall i
    by_contra hn
    let C : Finset ZetaSpectrum.Idx := {i, σζ i}
    have hs : TopimaticsClosure.Stable σζ C := by
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | h
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      · rw [Finset.mem_singleton.mp h, mirrorInv_inv]
        exact Finset.mem_insert_self _ _
    have hc : C.card = 2 := by simp [C, Ne.symm hn]
    have hb := (zeta_two_topimatics C hs hc).mp (hall C hs hc)
    exact hn ((TopimaticsClosure.blessed_iff_fixed _ (mirrorInv_inv Zζ) C).mp hb i (by simp [C]))

/-- All notches at height zero give exactly the cohomological mark on every
stable two-index request. The half-notch theorem alone has a smaller domain. -/
theorem all_notches_iff_double_marks (S₀ : ℝ → ℝ) (hS₀ : ∀ c, 0 < S₀ c) :
    (∀ δ : ℝ, 0 < δ → HandClosedAt Zζ.γ S₀ 0 δ) ↔
      ∀ (C : Finset ZetaSpectrum.Idx) (hs : TopimaticsClosure.Stable σζ C),
        C.card = 2 → (QuotientAddGroup.mk (ones (mirOn Zζ C hs)) : H0 (mirOn Zζ C hs)) ≠ 0 :=
  (HbelowFree.hand_corollary_free Zζ S₀ hS₀).symm.trans rh_iff_all_double_marks


/-- Discriminant in the ordinate coordinate ρ = 1/2 + iγ. Multiplicities are retained. -/
def momentDiscriminant (u v : ℂ) : ℝ := (2*(u^2 + v^2) - (u+v)^2).re

theorem momentDiscriminant_center (u v : ℂ) (a : ℝ) :
    momentDiscriminant (u-a) (v-a) = momentDiscriminant u v := by
  unfold momentDiscriminant
  congr 1
  ring

private theorem discriminant_formula (u v : ℂ) :
    momentDiscriminant u v = (u.re-v.re)^2 - (u.im-v.im)^2 := by
  unfold momentDiscriminant
  rw [show 2*(u^2+v^2)-(u+v)^2=(u-v)^2 by ring]
  simp [pow_two, Complex.mul_re]

/-- The open critical strip gives the same coarse lower bound at every height. -/
theorem double_moment_gt_neg_one (i j : ZetaSpectrum.Idx) :
    -1 < momentDiscriminant (Zζ.γ i) (Zζ.γ j) := by
  obtain ⟨hi₁,hi₂⟩ := abs_lt.mp (Zζ.strip i)
  obtain ⟨hj₁,hj₂⟩ := abs_lt.mp (Zζ.strip j)
  have hs := sq_lt_sq' (show -(1:ℝ) < (Zζ.γ i).im - (Zζ.γ j).im by linarith)
    (show (Zζ.γ i).im - (Zζ.γ j).im < 1 by linarith)
  rw [discriminant_formula]
  nlinarith [sq_nonneg ((Zζ.γ i).re - (Zζ.γ j).re)]

/-- The first two power sums detect the canonical class even at a double real zero. -/
theorem double_mark_iff_moment (i j : ZetaSpectrum.Idx) (hne : i ≠ j)
    (hs : TopimaticsClosure.Stable σζ {i,j}) :
    (QuotientAddGroup.mk (ones (mirOn Zζ {i,j} hs)) : H0 (mirOn Zζ {i,j} hs)) ≠ 0 ↔
      0 ≤ momentDiscriminant (Zζ.γ i) (Zζ.γ j) := by
  classical
  rw [zeta_two_topimatics _ hs (by simp [hne]), TopimaticsClosure.blessed_iff_fixed _ (mirrorInv_inv Zζ),
    discriminant_formula]
  constructor
  · intro hf
    have hi := (mirrorInv_fixed_iff Zζ i).mp (hf i (by simp))
    have hj := (mirrorInv_fixed_iff Zζ j).mp (hf j (by simp))
    simpa [hi,hj] using sq_nonneg ((Zζ.γ i).re-(Zζ.γ j).re)
  · intro hd
    have hi : σζ i=i := by
      by_contra hn
      have hpair := hs i (Finset.mem_insert_self _ _)
      have hij : σζ i=j := Finset.mem_singleton.mp ((Finset.mem_insert.mp hpair).resolve_left hn)
      have hc := mirrorInv_spec Zζ i
      rw [hij] at hc
      have he : (Zζ.γ j).re=(Zζ.γ i).re := by simp [hc]
      have him : (Zζ.γ j).im= -(Zζ.γ i).im := by simp [hc]
      have hni : (Zζ.γ i).im ≠ 0 := fun h => hn ((mirrorInv_fixed_iff Zζ i).mpr h)
      rw [he,him,sub_self] at hd
      nlinarith [sq_pos_of_ne_zero hni]
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact hi
    · have hj := hs j (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have hnj : σζ j ≠ i := fun h => hne ((show Function.Involutive σζ from mirrorInv_inv Zζ).injective (h.trans hi.symm)).symm
      rw [Finset.mem_singleton.mp hk]
      exact Finset.mem_singleton.mp ((Finset.mem_insert.mp hj).resolve_left hnj)

/-- A horizontal cut preserves the mirror. A singleton count below the cut
therefore detects the canonical class in the original block at any height. -/
theorem mark_of_singleton_height_cut (C : Finset ZetaSpectrum.Idx)
    (hs : TopimaticsClosure.Stable σζ C) (q : ℚ)
    (hcount : (C.filter (fun k => (Zζ.γ k).re < (q:ℝ))).card = 1) :
    (QuotientAddGroup.mk (ones (mirOn Zζ C hs)) : H0 (mirOn Zζ C hs)) ≠ 0 := by
  classical
  obtain ⟨a,ha⟩ := Finset.card_eq_one.mp hcount
  have haMem : a ∈ C.filter (fun k => (Zζ.γ k).re < (q:ℝ)) := by rw [ha]; simp
  obtain ⟨hC,hlt⟩ := Finset.mem_filter.mp haMem
  have hmirror : σζ a ∈ C.filter (fun k => (Zζ.γ k).re < (q:ℝ)) :=
    Finset.mem_filter.mpr ⟨hs a hC, by simpa [mirrorInv_spec] using hlt⟩
  rw [ha,Finset.mem_singleton] at hmirror
  exact (mark_nonzero _ (mirOn_inv _ _ _)).mpr ⟨⟨a,hC⟩,Subtype.ext hmirror⟩

/-- Exact scope of counting below a rational height on a two-index request.
Coincident complex ordinates account for the fixed multiple-root case. -/
theorem double_mark_iff_height_cut_or_coincidence (i j : ZetaSpectrum.Idx) (hne : i ≠ j)
    (hs : TopimaticsClosure.Stable σζ {i,j}) :
    (QuotientAddGroup.mk (ones (mirOn Zζ {i,j} hs)) : H0 (mirOn Zζ {i,j} hs)) ≠ 0 ↔
      (∃ q : ℚ, (({i,j} : Finset _).filter (fun k => (Zζ.γ k).re < (q:ℝ))).card = 1) ∨
        Zζ.γ i = Zζ.γ j := by
  classical
  constructor
  · intro hm
    have hf := (TopimaticsClosure.blessed_iff_fixed _ (mirrorInv_inv Zζ) _).mp
      ((zeta_two_topimatics _ hs (by simp [hne])).mp hm)
    rcases lt_trichotomy (Zζ.γ i).re (Zζ.γ j).re with h | h | h
    · obtain ⟨q,hlo,hhi⟩ := exists_rat_btwn h
      exact Or.inl ⟨q, by simp [Finset.filter_insert, Finset.filter_singleton, hlo, not_lt.mpr hhi.le]⟩
    · exact Or.inr (Complex.ext h (((mirrorInv_fixed_iff Zζ i).mp (hf i (by simp))).trans
        ((mirrorInv_fixed_iff Zζ j).mp (hf j (by simp))).symm))
    · obtain ⟨q,hlo,hhi⟩ := exists_rat_btwn h
      exact Or.inl ⟨q, by simp [Finset.filter_insert, Finset.filter_singleton, hlo, not_lt.mpr hhi.le]⟩
  · rintro (⟨q,hq⟩ | he)
    · exact mark_of_singleton_height_cut _ hs q hq
    · exact (double_mark_iff_moment i j hne hs).mpr (by simp [discriminant_formula,he])


/-- The mirror preserves height. RH is equivalent to that height determining
the complex zero, with separate multiplicity indices still allowed. -/
theorem rh_iff_height_determines_ordinate :
    RiemannHypothesis ↔ ∀ i j : ZetaSpectrum.Idx,
      (Zζ.γ i).re = (Zζ.γ j).re → Zζ.γ i = Zζ.γ j := by
  rw [← TopimaticsClosure.heart_eq_heart_iff_RH Zζ,
      TopimaticsClosure.closure_iff_fixed _ (mirrorInv_inv Zζ)]
  constructor
  · intro fixed i j same
    exact Complex.ext same (((mirrorInv_fixed_iff Zζ i).mp (fixed i)).trans
      ((mirrorInv_fixed_iff Zζ j).mp (fixed j)).symm)
  · intro unique i
    have same : (Zζ.γ (σζ i)).re = (Zζ.γ i).re := by rw [mirrorInv_spec]; rfl
    exact (mirrorInv_fixed_iff Zζ i).mpr
      (Complex.conj_eq_iff_im.mp ((mirrorInv_spec Zζ i).symm.trans (unique _ _ same)))


/-- Attempting to use the density of the prime tests to isolate a single
multiplicity slot fails already on these two coordinates. The same bound
holds for the two sides of an exchanged orbit. -/
theorem probe_error_on_two_occurrences (i j : ZetaSpectrum.Idx) (distinct : i ≠ j)
    (related : Zζ.γ j = Zζ.γ i ∨ Zζ.γ j = (starRingEnd ℂ) (Zζ.γ i))
    (S : ℝ) (cs : Finset ℝ) (a : ℝ → ℝ) :
    1/2 ≤ ∑ k ∈ ({i,j} : Finset _),
      ‖transl S cs a (Zζ.γ k) - (if k = i then (1:ℂ) else 0)‖^2 := by
  classical
  let w := transl S cs a (Zζ.γ i)
  have hn : ‖transl S cs a (Zζ.γ j)‖ = ‖w‖ := by
    rcases related with he | he
    · rw [he]
    · simp [he, PresenceAlign.transl_conj, w]
  simp only [Finset.sum_insert (Finset.notMem_singleton.mpr distinct),
    Finset.sum_singleton, if_neg distinct.symm, sub_zero, hn]
  change 1/2 ≤ ‖w-1‖^2 + ‖w‖^2
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, sub_zero]
  nlinarith [sq_nonneg (w.re - 1/2), sq_nonneg w.im]


/-- One-sided bounds at every tolerance decide even a zero discriminant. The
bounds may all be strictly negative; soundness concerns the same two indices. -/
theorem double_mark_of_arbitrarily_small_loss (i j : ZetaSpectrum.Idx) (hne : i ≠ j)
    (hs : TopimaticsClosure.Stable σζ {i,j}) (lower : ℕ → ℝ)
    (hsound : ∀ n, lower n ≤ momentDiscriminant (Zζ.γ i) (Zζ.γ j))
    (hreach : ∀ ε : ℝ, 0 < ε → ∃ n, -ε ≤ lower n) :
    (QuotientAddGroup.mk (ones (mirOn Zζ {i,j} hs)) : H0 (mirOn Zζ {i,j} hs)) ≠ 0 := by
  apply (double_mark_iff_moment i j hne hs).mpr
  by_contra! hneg
  obtain ⟨n,hn⟩ := hreach (-momentDiscriminant (Zζ.γ i) (Zζ.γ j) / 2) (by linarith)
  linarith [hsound n]


/-- Exhausting the two-index tests is sufficient even if ζ has multiple zeros. -/
theorem rh_iff_all_double_moments :
    RiemannHypothesis ↔ ∀ i j : ZetaSpectrum.Idx, i ≠ j →
      TopimaticsClosure.Stable σζ {i,j} → 0 ≤ momentDiscriminant (Zζ.γ i) (Zζ.γ j) := by
  rw [rh_iff_all_double_marks]
  constructor
  · intro marks i j hij hs
    exact (double_mark_iff_moment i j hij hs).mp (marks _ hs (by simp [hij]))
  · intro moments C hs hn
    obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp hn
    exact (double_mark_iff_moment i j hij hs).mpr (moments i j hij hs)


/-- The universal sign on two-index cells is exactly the article's Implication III. -/
theorem emergence_iff_all_double_moments :
    ImplicationIII Zζ.γ ↔ ∀ i j : ZetaSpectrum.Idx, i ≠ j →
      TopimaticsClosure.Stable σζ {i,j} → 0 ≤ momentDiscriminant (Zζ.γ i) (Zζ.γ j) :=
  (implicationIII_iff_RH Zζ).trans rh_iff_all_double_moments

open MeasureTheory in
/-- For an isolated conjugate pair, divide its second moment by its mass (Presence)
and remove the variance added by Gaussian smoothing. The result survives every
change of positive width and equals the signed discriminant. -/
theorem gaussian_pair_discriminant (S δ : ℝ) (hS : 0 < S) :
    4 * ((∫ u : ℝ, (u : ℂ)^2 * Moments.pairK S δ u) /
      (∫ u : ℝ, Moments.pairK S δ u)).re - 2*S^2 =
      momentDiscriminant (⟨0,δ⟩ : ℂ) (⟨0,-δ⟩ : ℂ) := by
  rw [Moments.pair_second S δ hS, Moments.pair_mass S δ hS, discriminant_formula]
  have hn : (2 * ((Real.sqrt Real.pi * S : ℝ) : ℂ)) ≠ 0 := by
    exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (by positivity))
  have he : (S : ℂ)^2 / 2 - (δ : ℂ)^2 = ((S^2 / 2 - δ^2 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [mul_div_cancel_left₀ _ hn, he, Complex.ofReal_re]
  change 4*(S^2 / 2 - δ^2) - 2*S^2 = (0-0)^2 - (δ-(-δ))^2
  ring

open Topimatic Topimatic.TwoLevels
theorem hand_fibre_zero {ι : Type*} (F : Finset ι) (d : ι → ℝ) {S : ℝ} (hs : 0 < S)
    (strip : ∀ i ∈ F, |d i| < 1/2) :
    (∑ i ∈ F, ((Gm S (S^2) ((d i : ℂ)*Complex.I))^2).re) = 0 ↔
    ∀ i ∈ F, d i = 0 := by
  let a := fun i => 2 * Real.exp (((d i)^2-(S^2)^2)/(2*S^2)) * Real.sin (d i)
  have phase (i : ι) : S^2 * d i / S^2 = d i := by field_simp [hs.ne']
  have row (i : ι) : ((Gm S (S^2) ((d i : ℂ)*Complex.I))^2).re = -(a i)^2 := by
    rw [Gm_on_pair _ _ _ hs.ne', phase]
    change ((((a i : ℝ) : ℂ)*Complex.I)^2).re = -(a i)^2
    simp [pow_two,Complex.mul_re,Complex.mul_im]
  simp_rw [row]
  rw [Finset.sum_neg_distrib, neg_eq_zero, Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (a i))]
  constructor
  · intro h i hi
    have hz : a i = 0 := by have := h i hi; nlinarith
    have sn : Real.sin (d i) = 0 := (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (by norm_num) (Real.exp_ne_zero _))
    obtain ⟨hl,hu⟩ := abs_lt.mp (strip i hi)
    rcases lt_trichotomy (d i) 0 with hn|he|hp
    · have u := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr hn) (show -(d i) < Real.pi by linarith [Real.pi_gt_three])
      rw [Real.sin_neg,sn] at u
      linarith
    · exact he
    · have u := Real.sin_pos_of_pos_of_lt_pi hp (show d i < Real.pi by linarith [Real.pi_gt_three])
      linarith
  · intro h i hi
    simp [a,h i hi]

open AliciaHeart MirrorTate in
theorem hand_fibre_classes (F : Finset ZetaSpectrum.Idx) (x S : ℝ) (hs : 0 < S)
    (stable : TopimaticsClosure.Stable (mirrorInv ZetaSpectrum.spectrum) F)
    (height : ∀ i ∈ F, i.1.val.im = x)
    (strip : ∀ i ∈ F, |(ZetaSpectrum.spectrum.γ i).im| < 1/2) :
    (∑ i ∈ F, ((Gm S (S^2) (ZetaSpectrum.spectrum.γ i - (x:ℂ)))^2).re) = 0 ↔
      ∀ i : F, (QuotientAddGroup.mk (mandOrbitRepresentative (mirOn ZetaSpectrum.spectrum F stable)
        (mirOn_inv ZetaSpectrum.spectrum F stable) i) : H0 (mirOn ZetaSpectrum.spectrum F stable)) ≠ 0 := by
  let d := fun i : ZetaSpectrum.Idx => (ZetaSpectrum.spectrum.γ i).im
  have cent (i : ZetaSpectrum.Idx) (hi : i ∈ F) :
      ZetaSpectrum.spectrum.γ i - (x:ℂ) = (d i : ℂ)*Complex.I := by
    apply Complex.ext <;> simp [d,EF5.gam_re,height i hi]
  rw [Finset.sum_congr rfl (fun i hi => by rw [cent i hi]), hand_fibre_zero F d hs strip]
  rw [← Topimatic.ProofEntries.FullCohomology.centred_second_iff_orbit_classes stable height]
  have row (i : ZetaSpectrum.Idx) (hi : i ∈ F) :
      ((ZetaSpectrum.spectrum.γ i - (x:ℂ))^2).re = -(d i)^2 := by
    rw [cent i hi]; generalize d i = v; simp [pow_two, Complex.mul_re, Complex.mul_im]
  rw [Finset.sum_congr rfl row, Finset.sum_neg_distrib, neg_eq_zero,
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (d i))]
  simp
open AliciaHeart MirrorTate in
theorem hand_fibre_nonneg (F : Finset ZetaSpectrum.Idx) (x S : ℝ) (hs : 0 < S)
    (stable : TopimaticsClosure.Stable (mirrorInv ZetaSpectrum.spectrum) F)
    (height : ∀ i ∈ F, i.1.val.im = x) :
    0 ≤ (∑ i ∈ F, ((Gm S (S^2) (ZetaSpectrum.spectrum.γ i - (x:ℂ)))^2).re) ↔
      ∀ i : F, (QuotientAddGroup.mk (mandOrbitRepresentative (mirOn ZetaSpectrum.spectrum F stable)
        (mirOn_inv ZetaSpectrum.spectrum F stable) i) : H0 (mirOn ZetaSpectrum.spectrum F stable)) ≠ 0 := by
  rw [← hand_fibre_classes F x S hs stable height (fun i _ => ZetaSpectrum.spectrum.strip i)]
  have sign : (∑ i ∈ F, ((Gm S (S^2) (ZetaSpectrum.spectrum.γ i - (x:ℂ)))^2).re) ≤ 0 := by
    apply Finset.sum_nonpos
    intro i hi
    let d := (ZetaSpectrum.spectrum.γ i).im
    have h : ZetaSpectrum.spectrum.γ i - (x:ℂ) = (d:ℂ)*Complex.I := by
      apply Complex.ext <;> simp [d,EF5.gam_re,height i hi]
    rw [h,Gm_on_pair _ _ _ hs.ne']
    generalize (2 * Real.exp ((d^2-(S^2)^2)/(2*S^2)) * Real.sin (S^2*d/S^2)) = v
    simp [pow_two,Complex.mul_re,Complex.mul_im,mul_self_nonneg]
  exact ⟨fun h => le_antisymm sign h, fun h => h.ge⟩

open Classical AliciaHeart MirrorTate in
theorem double_midpoint_hand (i j : ZetaSpectrum.Idx) (S : ℝ) (hs : 0 < S)
    (stable : TopimaticsClosure.Stable (mirrorInv ZetaSpectrum.spectrum) {i,j}) :
    let Z := ZetaSpectrum.spectrum
    let x := ((Z.γ i).re + (Z.γ j).re)/2
    0 ≤ (∑ k ∈ ({i,j} : Finset _), ((Gm S (S^2) (Z.γ k - (x:ℂ)))^2).re) ↔
      ∀ k : ({i,j} : Finset _), (QuotientAddGroup.mk (mandOrbitRepresentative (mirOn Z {i,j} stable)
        (mirOn_inv Z {i,j} stable) k) : H0 (mirOn Z {i,j} stable)) ≠ 0 := by
  classical
  dsimp only
  let Z := ZetaSpectrum.spectrum
  let x := ((Z.γ i).re + (Z.γ j).re)/2
  obtain ⟨p,d⟩ := AliciaHeart.stable_pair_real_moments stable
  by_cases h : (Z.γ i).re = (Z.γ j).re
  · apply hand_fibre_nonneg _ x S hs stable
    intro k hk
    simp only [Finset.mem_insert,Finset.mem_singleton] at hk
    rw [← EF5.gam_re]
    rcases hk with rfl|rfl <;> dsimp only [x] <;> linarith
  · have plus : (Z.γ i).im + (Z.γ j).im = 0 := p
    rw [show 2*((Z.γ i)^2+(Z.γ j)^2)-(Z.γ i+Z.γ j)^2 = (Z.γ i-Z.γ j)^2 by ring] at d
    have prod : ((Z.γ i).re-(Z.γ j).re)*((Z.γ i).im-(Z.γ j).im) = 0 := by
      simpa [sq,Complex.mul_im,two_mul,add_eq_zero_iff_eq_neg] using (by
        change (((Z.γ i-Z.γ j)^2).im) = 0 at d
        simp only [sq, Complex.mul_im,Complex.sub_re,Complex.sub_im] at d
        nlinarith : ((Z.γ i).re-(Z.γ j).re)*((Z.γ i).im-(Z.γ j).im) = 0)
    have diff := (mul_eq_zero.mp prod).resolve_left (sub_ne_zero.mpr h)
    have fixed (k : ZetaSpectrum.Idx) (hk : k ∈ ({i,j}:Finset _)) : (Z.γ k).im = 0 := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hk
      rcases hk with rfl|rfl <;> linarith
    constructor
    · intro _ k
      apply (AliciaHeart.mandClass_on_zeta_block _ stable k).mpr
      have eqr : k.val.1.val.re = 1/2 := by
        have him := fixed k k.property
        have hg : (Z.γ k.val).im = 1/2-k.val.1.val.re := ZetaSpectrum.gam_im k.val
        linarith
      simp [AliciaHeart.mandDiagonal_occurrence, eqr]
    · intro _
      apply Finset.sum_nonneg
      intro k hk
      have axis : Z.γ k - (x:ℂ) = (((Z.γ k).re-x:ℝ):ℂ) := by
        apply Complex.ext <;> simp [fixed k hk]
      rw [axis]
      have realg (u : ℝ) : TwoLevels.g S (u:ℂ) = (Real.exp (-(u^2)/(2*S^2)):ℂ) := by
        simp [TwoLevels.g]
      let y := (Z.γ k).re-x
      change 0 ≤ ((Gm S (S^2) (y:ℂ))^2).re
      unfold Gm
      rw [← Complex.ofReal_sub,← Complex.ofReal_add,realg,realg,← Complex.ofReal_sub,← Complex.ofReal_pow]
      exact sq_nonneg _

/-- On two distinct labels the signed midpoint test detects the collective
unit before any receiving block or individual label is chosen. -/
theorem midpoint_iff_collective (i j : ZetaSpectrum.Idx) (hne : i ≠ j)
    (S : ℝ) (hs : 0 < S) (stable : TopimaticsClosure.Stable σζ {i,j}) :
    let x := ((Zζ.γ i).re + (Zζ.γ j).re)/2
    0 ≤ ∑ k ∈ ({i,j} : Finset _), ((Gm S (S^2) (Zζ.γ k - (x:ℂ)))^2).re ↔
      (QuotientAddGroup.mk (ones (mirOn Zζ {i,j} stable)) : H0 (mirOn Zζ {i,j} stable)) ≠ 0 := by
  dsimp only
  refine (double_midpoint_hand i j S hs stable).trans ?_
  rw [two_cell_blessing _ (mirOn_inv _ _ _) (by
    rw [Finset.card_univ, Fintype.card_coe, Finset.card_pair hne]),
    CohomologyTransmission.transmitsMirror_iff_fixed _ (mirOn_inv _ _ _)]
  simp only [AliciaHeart.mandOrbitClass_ne_zero_iff, AliciaHeart.mandDiagonal_eq]
  simp

/-- Figure 4: on the original two labels the midpoint Hand and the PCE
moment certificate decide the same collective mark, at every positive width. -/
theorem midpoint_hand_iff_discriminant (i j : ZetaSpectrum.Idx) (hne : i ≠ j)
    (stable : TopimaticsClosure.Stable σζ {i,j}) (S : ℝ) (hs : 0 < S) :
    let x := ((Zζ.γ i).re + (Zζ.γ j).re)/2
    0 ≤ ∑ k ∈ ({i,j} : Finset _), ((Gm S (S^2) (Zζ.γ k - (x:ℂ)))^2).re ↔
      0 ≤ momentDiscriminant (Zζ.γ i) (Zζ.γ j) :=
  (midpoint_iff_collective i j hne S hs stable).trans (double_mark_iff_moment i j hne stable)

/-- Descent on an open cover of the place space for the class of a fixed
request (the label may be moved by the mirror). The intermediate spectral
blocks may differ on each open. Compatibility follows from three_hands. -/
theorem place_descent_named_hand {J : Type*}
    (U : J → TopologicalSpace.Opens PlaceZariskiSite.PlaceSpace)
    (F E : Finset ZetaSpectrum.Idx) (D : J → Finset ZetaSpectrum.Idx)
    (f : TopimaticsClosure.Stable σζ F) (e : TopimaticsClosure.Stable σζ E)
    (d : ∀ a, TopimaticsClosure.Stable σζ (D a))
    (i : ZetaSpectrum.Idx) (hf : i ∈ F) (he : i ∈ E) (hd : ∀ a, i ∈ D a) :
    ∃! sectionValue : (↥(iSup U)) → H0 (mirOn Zζ E e),
      ∀ (x : ↥(iSup U)) (a : J), x.val ∈ U a →
        sectionValue x = AliciaHandTransfer.transmit (D a) E (d a) e
          (AliciaHandTransfer.transmit F (D a) f (d a) (AliciaHandTransfer.namedClass F f ⟨i,hf⟩)) := by
  let direct := AliciaHandTransfer.transmit F E f e (AliciaHandTransfer.namedClass F f ⟨i,hf⟩)
  have path (a : J) := AliciaHandTransfer.three_hands F (D a) f (d a) E e i hf (hd a) he
  refine ⟨fun _ => direct, ?_, ?_⟩
  · intro x a _
    exact (path a).symm
  · intro other agrees
    funext x
    obtain ⟨a,ha⟩ := TopologicalSpace.Opens.mem_iSup.mp x.property
    exact (agrees x a ha).trans (path a)

/-- The arithmetic bound on a two-open overlap and the class received
there use their respective existing gluing laws. -/
theorem place_overlap_hand (U V : TopologicalSpace.Opens PlaceZariskiSite.PlaceSpace)
    (S c a b d : ℝ) (hs : 0 < S)
    (hu : a ≤ PlaceZariskiSite.smoothedDensityOn S c U) (hv : b ≤ PlaceZariskiSite.smoothedDensityOn S c V)
    (huv : PlaceZariskiSite.smoothedDensityOn S c (U ⊔ V) ≤ d)
    (F E D : Finset ZetaSpectrum.Idx)
    (f : TopimaticsClosure.Stable σζ F) (e : TopimaticsClosure.Stable σζ E)
    (g : TopimaticsClosure.Stable σζ D) (i : ZetaSpectrum.Idx)
    (hf : i ∈ F) (hd : i ∈ D) (he : i ∈ E) :
    a+b-d ≤ PlaceZariskiSite.smoothedDensityOn S c (U ⊓ V) ∧
      AliciaHandTransfer.transmit D E g e
        (AliciaHandTransfer.transmit F D f g (AliciaHandTransfer.namedClass F f ⟨i,hf⟩)) =
      AliciaHandTransfer.namedClass E e ⟨i,he⟩ := by
  exact ⟨ReversibleTransmission.place_gluing_lower S c a b d hs U V hu hv huv,
    (AliciaHandTransfer.three_hands F D f g E e i hf hd he).trans
      (AliciaHandTransfer.transmit_namedClass F E f e i hf he)⟩

/-- T13 and T14 certify the collective discriminant. On the same pair,
T15 gives the unique received section for either request, nonzero everywhere. -/
theorem place_descent_of_pair_moments {J : Type*}
    (U : J → TopologicalSpace.Opens PlaceZariskiSite.PlaceSpace)
    (i j : ZetaSpectrum.Idx) (hne : i ≠ j)
    (f : TopimaticsClosure.Stable σζ {i,j})
    (moments : 0 ≤ momentDiscriminant (Zζ.γ i) (Zζ.γ j))
    (k : ↥({i,j} : Finset _)) (E : Finset ZetaSpectrum.Idx)
    (e : TopimaticsClosure.Stable σζ E) (he : k.val ∈ E)
    (D : J → Finset ZetaSpectrum.Idx) (d : ∀ a, TopimaticsClosure.Stable σζ (D a))
    (hd : ∀ a, k.val ∈ D a) :
    ∃! s : (↥(iSup U)) → H0 (mirOn Zζ E e),
      (∀ (x : ↥(iSup U)) (a : J), x.val ∈ U a →
        s x = AliciaHandTransfer.transmit (D a) E (d a) e
          (AliciaHandTransfer.transmit {i,j} (D a) f (d a)
            (AliciaHandTransfer.namedClass {i,j} f k))) ∧ ∀ x, s x ≠ 0 := by
  have sign := (midpoint_hand_iff_discriminant i j hne f 1 zero_lt_one).mpr moments
  have nz := (double_midpoint_hand i j 1 zero_lt_one f).mp sign k
  obtain ⟨s,agrees,unique⟩ := place_descent_named_hand U {i,j} E D f e d k.val k.property he hd
  refine ⟨s, ⟨agrees, ?_⟩, fun t ht => unique t ht.1⟩
  intro x
  obtain ⟨a,ha⟩ := TopologicalSpace.Opens.mem_iSup.mp x.property
  rw [agrees x a ha, AliciaHandTransfer.three_hands {i,j} (D a) f (d a) E e k.val k.property (hd a) he]
  exact (AliciaHandTransfer.transmission_keeps_verdict {i,j} E f e k.val k.property he).mpr nz


/-- A counted cut witnesses the unit independently of any signed reading. -/
theorem midpoint_nonneg_of_counted_cut (i j : ZetaSpectrum.Idx) (hne : i ≠ j)
    (stable : TopimaticsClosure.Stable σζ {i,j}) (q : ℚ)
    (count : (({i,j} : Finset _).filter (fun k => (Zζ.γ k).re < (q:ℝ))).card = 1)
    (S : ℝ) (hs : 0 < S) :
    let x := ((Zζ.γ i).re + (Zζ.γ j).re)/2
    0 ≤ ∑ k ∈ ({i,j} : Finset _), ((Gm S (S^2) (Zζ.γ k - (x:ℂ)))^2).re :=
  (midpoint_iff_collective i j hne S hs stable).mpr
    (mark_of_singleton_height_cut _ stable q count)

/-- At common height a collective witness forces a flat signed reading. -/
theorem flat_of_collective_at_height (i j : ZetaSpectrum.Idx) (hne : i ≠ j)
    (stable : TopimaticsClosure.Stable σζ {i,j}) (x S : ℝ) (hs : 0 < S)
    (height : ∀ k ∈ ({i,j} : Finset _), k.1.val.im = x)
    (mark : (QuotientAddGroup.mk (ones (mirOn Zζ {i,j} stable)) :
      H0 (mirOn Zζ {i,j} stable)) ≠ 0) :
    (∑ k ∈ ({i,j} : Finset _), ((Gm S (S^2) (Zζ.γ k - (x:ℂ)))^2).re) = 0 := by
  have fixed := (TopimaticsClosure.blessed_iff_fixed _ (mirrorInv_inv Zζ) _).mp
    ((zeta_two_topimatics _ stable (Finset.card_pair hne)).mp mark)
  apply (hand_fibre_classes _ x S hs stable height (fun k _ => Zζ.strip k)).mpr
  intro k
  exact (AliciaHeart.mandClass_on_zeta_block _ stable k).mpr
    (by simp [AliciaHeart.mandDiagonal_eq, fixed k.val k.property])

/-- For an exhaustive common-height double cell, a single point evaluation
detects the collective class, even when a horizontal cut cannot separate slots. -/
theorem collective_iff_midpoint_zero (i j : ZetaSpectrum.Idx) (hne : i ≠ j)
    (stable : TopimaticsClosure.Stable σζ {i,j}) (x : ℝ)
    (height : ∀ k ∈ ({i,j} : Finset _), k.1.val.im = x)
    (covers : ∀ k : ZetaSpectrum.Idx, k.1.val = (⟨1/2,x⟩ : ℂ) → k ∈ ({i,j} : Finset _)) :
    (QuotientAddGroup.mk (ones (mirOn Zζ {i,j} stable)) : H0 (mirOn Zζ {i,j} stable)) ≠ 0 ↔
      riemannZeta (⟨1/2,x⟩ : ℂ) = 0 := by
  constructor
  · intro mark
    have fix := (TopimaticsClosure.blessed_iff_fixed _ (mirrorInv_inv Zζ) _).mp
      ((zeta_two_topimatics _ stable (Finset.card_pair hne)).mp mark) i (by simp)
    have axis := (mirrorInv_fixed_iff Zζ i).mp fix
    change (ZetaSpectrum.gam i).im = 0 at axis
    rw [ZetaSpectrum.gam_im] at axis
    have eqp : i.1.val = (⟨1/2,x⟩ : ℂ) := Complex.ext (by change i.1.val.re = 1/2; linarith)
      (height i (by simp))
    exact eqp ▸ i.1.property.1
  · intro hz
    have nt : ZetaSpectrum.IsNT (⟨1/2,x⟩ : ℂ) := ⟨hz, by norm_num, by norm_num⟩
    let k := ZetaSpectrum.pt nt
    have hk := covers k rfl
    apply (mark_nonzero _ (mirOn_inv _ _ _)).mpr
    refine ⟨⟨k,hk⟩, Subtype.ext ?_⟩
    change σζ k = k
    apply (mirrorInv_fixed_iff Zζ k).mpr
    change (ZetaSpectrum.gam k).im = 0
    rw [ZetaSpectrum.gam_im]
    exact sub_self _

/-- A nonzero value anywhere certified at the common midpoint decides the
strictly concave alternative at every positive scale. -/
theorem negative_iff_midpoint_ne_zero (i j : ZetaSpectrum.Idx) (hne : i ≠ j)
    (stable : TopimaticsClosure.Stable σζ {i,j}) (x S : ℝ) (hs : 0 < S)
    (height : ∀ k ∈ ({i,j} : Finset _), k.1.val.im = x)
    (covers : ∀ k : ZetaSpectrum.Idx, k.1.val = (⟨1/2,x⟩ : ℂ) → k ∈ ({i,j} : Finset _)) :
    (∑ k ∈ ({i,j} : Finset _), ((Gm S (S^2) (Zζ.γ k - (x:ℂ)))^2).re) < 0 ↔
      riemannZeta (⟨1/2,x⟩ : ℂ) ≠ 0 := by
  have hi : (Zζ.γ i).re = x := (EF5.gam_re i).trans (height i (by simp))
  have hj : (Zζ.γ j).re = x := (EF5.gam_re j).trans (height j (by simp))
  have mid := midpoint_iff_collective i j hne S hs stable
  dsimp only at mid
  rw [hi,hj,show (x+x)/2=x by ring] at mid
  exact not_le.symm.trans
    (not_congr (mid.trans (collective_iff_midpoint_zero i j hne stable x height covers)))

/-- The other hand certifies just one shared occurrence in its own block.
The receiver builds the orthogonal residual of the entire double cell from
the real heights, without taking a square root of the requested pivot. -/
theorem pair_residual_of_external_blessing (i j : ZetaSpectrum.Idx) (hne : i ≠ j)
    (f : TopimaticsClosure.Stable σζ {i,j})
    (D : Finset ZetaSpectrum.Idx) (d : TopimaticsClosure.Stable σζ D)
    (k : ↥({i,j} : Finset _)) (hd : k.val ∈ D)
    (gift : AliciaHandTransfer.namedClass D d ⟨k.val,hd⟩ ≠ 0) :
    let r := ((Zζ.γ i).re-(Zζ.γ j).re)/2
    (QuotientAddGroup.mk (ones (mirOn Zζ {i,j} f)) : H0 (mirOn Zζ {i,j} f)) ≠ 0 ∧
      momentDiscriminant (Zζ.γ i) (Zζ.γ j)/2 = r^2 + (-r)^2 := by
  have nz := (AliciaHandTransfer.transmission_keeps_verdict D {i,j} d f k.val hd k.property).mpr gift
  rw [AliciaHandTransfer.transmit_namedClass D {i,j} d f k.val hd k.property] at nz
  have diag := (AliciaHeart.mandClass_on_zeta_block {i,j} f k).mp nz
  have fixed : σζ k.val = k.val := by
    by_contra miss
    simp [AliciaHeart.mandDiagonal_eq,miss] at diag
  have mark := (mark_nonzero _ (mirOn_inv Zζ {i,j} f)).mpr ⟨k,Subtype.ext fixed⟩
  have both := (TopimaticsClosure.blessed_iff_fixed _ (mirrorInv_inv Zζ) _).mp
    ((zeta_two_topimatics _ f (Finset.card_pair hne)).mp mark)
  refine ⟨mark,?_⟩
  rw [discriminant_formula, (mirrorInv_fixed_iff Zζ i).mp (both i (by simp)),
    (mirrorInv_fixed_iff Zζ j).mp (both j (by simp))]
  ring

/-- A singleton count in the precedent is sufficient; no class or sign is input. -/
theorem pair_residual_of_external_count (i j : ZetaSpectrum.Idx) (hne : i ≠ j)
    (f : TopimaticsClosure.Stable σζ {i,j})
    (D : Finset ZetaSpectrum.Idx) (d : TopimaticsClosure.Stable σζ D)
    (k : ↥({i,j} : Finset _)) (hd : k.val ∈ D) (count : D.card = 1) :
    let r := ((Zζ.γ i).re-(Zζ.γ j).re)/2
    (QuotientAddGroup.mk (ones (mirOn Zζ {i,j} f)) : H0 (mirOn Zζ {i,j} f)) ≠ 0 ∧
      momentDiscriminant (Zζ.γ i) (Zζ.γ j)/2 = r^2 + (-r)^2 := by
  have nz := (AliciaHandTransfer.counted_contact_three_hands D D d d D d k.val hd count hd hd).2
  simp only [AliciaHandTransfer.transmit_namedClass D D d d k.val hd hd] at nz
  exact pair_residual_of_external_blessing i j hne f D d k hd nz

/-- If closure fails, one and the same two-label orbit is missed by every
sound precedent, regardless of how a precedent was chosen or subsequently relayed. -/
theorem open_heart_has_unanswered_orbit
    (openHeart : ¬ TopimaticsClosure.HeartEqualsHeart σζ) :
    ∃ i : ZetaSpectrum.Idx, σζ i ≠ i ∧
      ∀ (D : Finset ZetaSpectrum.Idx) (d : TopimaticsClosure.Stable σζ D)
        (k : ZetaSpectrum.Idx) (hd : k ∈ D), (k = i ∨ k = σζ i) →
          AliciaHandTransfer.namedClass D d ⟨k,hd⟩ = 0 := by
  classical
  rw [TopimaticsClosure.closure_iff_fixed _ (mirrorInv_inv Zζ)] at openHeart
  push Not at openHeart
  obtain ⟨i, moved⟩ := openHeart
  refine ⟨i,moved,?_⟩
  intro D d k hd member
  have nk : σζ k ≠ k := by
    rcases member with rfl | rfl
    · exact moved
    · rw [mirrorInv_inv]
      exact Ne.symm moved
  by_contra nz
  have h := (AliciaHeart.mandClass_on_zeta_block D d ⟨k,hd⟩).mp nz
  simp [AliciaHeart.mandDiagonal_eq,nk] at h

/-- Success on either label of each requested mirror orbit suffices for closure. -/
theorem closure_of_orbit_precedents
    (answers : ∀ i : ZetaSpectrum.Idx, ∃ (D : Finset ZetaSpectrum.Idx)
      (d : TopimaticsClosure.Stable σζ D) (k : ZetaSpectrum.Idx) (hd : k ∈ D),
      (k = i ∨ k = σζ i) ∧ AliciaHandTransfer.namedClass D d ⟨k,hd⟩ ≠ 0) :
    TopimaticsClosure.HeartEqualsHeart σζ := by
  by_contra openHeart
  obtain ⟨i,_,miss⟩ := open_heart_has_unanswered_orbit openHeart
  obtain ⟨D,d,k,hd,member,nz⟩ := answers i
  exact nz (miss D d k hd member)

/-- Every receiver may become the next precedent on the same requested label. -/
theorem replay_named_gift (i : ZetaSpectrum.Idx) (D : ℕ → Finset ZetaSpectrum.Idx)
    (d : ∀ n, TopimaticsClosure.Stable σζ (D n)) (member : ∀ n, i ∈ D n)
    (c : ∀ n, H0 (mirOn Zζ (D n) (d n)))
    (start : c 0 = AliciaHandTransfer.namedClass (D 0) (d 0) ⟨i,member 0⟩)
    (step : ∀ n, c (n+1) = AliciaHandTransfer.transmit (D n) (D (n+1)) (d n) (d (n+1)) (c n)) :
    ∀ n, c n = AliciaHandTransfer.namedClass (D n) (d n) ⟨i,member n⟩ ∧
      (c n ≠ 0 ↔ c 0 ≠ 0) := by
  intro n
  induction n with
  | zero => exact ⟨start,Iff.rfl⟩
  | succ n ih =>
    rw [step n,ih.1]
    exact ⟨AliciaHandTransfer.transmit_namedClass _ _ _ _ i (member n) (member (n+1)),
      (AliciaHandTransfer.transmission_keeps_verdict _ _ _ _ i (member n) (member (n+1))).trans
        (ih.1 ▸ ih.2)⟩

/-- Logical completeness of the precedent criterion. A singleton witness
obtained from closure is extensional and does not compute a prime receipt. -/
theorem heart_iff_orbit_precedents :
    TopimaticsClosure.HeartEqualsHeart σζ ↔
      ∀ i : ZetaSpectrum.Idx, ∃ (D : Finset ZetaSpectrum.Idx)
        (d : TopimaticsClosure.Stable σζ D) (k : ZetaSpectrum.Idx) (hd : k ∈ D),
        (k = i ∨ k = σζ i) ∧ AliciaHandTransfer.namedClass D d ⟨k,hd⟩ ≠ 0 := by
  refine ⟨?_,closure_of_orbit_precedents⟩
  intro closed i
  have fixed := (TopimaticsClosure.closure_iff_fixed _ (mirrorInv_inv Zζ)).mp closed
  have stable : TopimaticsClosure.Stable σζ {i} := fun k hk => by simpa only [fixed k] using hk
  have hi : i ∈ ({i} : Finset _) := Finset.mem_singleton_self i
  refine ⟨{i}, stable, i, hi, Or.inl rfl, ?_⟩
  exact (AliciaHeart.mandClass_on_zeta_block {i} stable ⟨i,hi⟩).mpr
    (by simp [AliciaHeart.mandDiagonal_eq, fixed i])

/-- Unconditional pointwise construction: the requested orbit is the least
stable block. Any precedent on either label gives exactly its canonical verdict. -/
theorem canonical_response_for_every_request (i : ZetaSpectrum.Idx) :
    ∃ (D : Finset ZetaSpectrum.Idx) (d : TopimaticsClosure.Stable σζ D) (hi : i ∈ D),
      D = {i, σζ i} ∧
      (∀ (F : Finset ZetaSpectrum.Idx), TopimaticsClosure.Stable σζ F → i ∈ F → D ⊆ F) ∧
      (AliciaHandTransfer.namedClass D d ⟨i,hi⟩ ≠ 0 ↔ i.1.val.re = 1/2) ∧
      ∀ (F : Finset ZetaSpectrum.Idx) (f : TopimaticsClosure.Stable σζ F)
        (k : ZetaSpectrum.Idx) (hk : k ∈ F), (k = i ∨ k = σζ i) →
        (AliciaHandTransfer.namedClass F f ⟨k,hk⟩ ≠ 0 ↔
         AliciaHandTransfer.namedClass D d ⟨i,hi⟩ ≠ 0) := by
  classical
  let D : Finset ZetaSpectrum.Idx := {i, σζ i}
  have d : TopimaticsClosure.Stable σζ D := by
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | h
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    · rw [Finset.mem_singleton.mp h, mirrorInv_inv]
      exact Finset.mem_insert_self _ _
  have hi : i ∈ D := Finset.mem_insert_self _ _
  refine ⟨D,d,hi,rfl,?_,?_,?_⟩
  · intro F f h k hk
    rcases Finset.mem_insert.mp hk with rfl | he
    · exact h
    · rw [Finset.mem_singleton.mp he]; exact f i h
  · rw [AliciaHandTransfer.namedClass, AliciaHeart.mandClass_on_zeta_block,
        AliciaHeart.mandDiagonal_occurrence]
    change ((if i.1.val.re = 1/2 then (1:ℝ) else 0) ≠ 0) ↔ _
    by_cases axis : i.1.val.re = 1/2 <;> simp [axis]
  · intro F f k hk orbit
    rw [AliciaHandTransfer.namedClass, AliciaHandTransfer.namedClass,
      AliciaHeart.mandClass_on_zeta_block, AliciaHeart.mandClass_on_zeta_block]
    change AliciaHeart.mandDiagonal σζ k ≠ 0 ↔ AliciaHeart.mandDiagonal σζ i ≠ 0
    rcases orbit with rfl | rfl
    · rfl
    · simp only [AliciaHeart.mandDiagonal_eq, mirrorInv_inv]
      rw [eq_comm (a := i) (b := σζ i)]

/-- This is the two-slot moment expression on (i, M i), including
the repeated argument when the actual orbit is a singleton. -/
theorem mirror_pair_pivot (i : ZetaSpectrum.Idx) :
    momentDiscriminant (Zζ.γ i) (Zζ.γ (σζ i))/2 = -2*((Zζ.γ i).im)^2 := by
  rw [discriminant_formula, mirrorInv_spec]
  simp only [Complex.conj_re, Complex.conj_im]
  ring

/-- An unnormalised block sum cannot hide a moved label by cancellation.
It is enough to approach zero on blocks containing each requested label;
the blocks and their precision may both depend on the request. -/
theorem closure_of_aggregate_mirror_budgets
    (budget : ∀ (i : ZetaSpectrum.Idx) (ε : ℝ), 0 < ε →
      ∃ F : Finset ZetaSpectrum.Idx, i ∈ F ∧
        -ε ≤ ∑ k ∈ F, momentDiscriminant (Zζ.γ k) (Zζ.γ (σζ k))/2) :
    TopimaticsClosure.HeartEqualsHeart σζ := by
  apply (TopimaticsClosure.closure_iff_fixed _ (mirrorInv_inv Zζ)).mpr
  intro i
  apply (mirrorInv_fixed_iff Zζ i).mpr
  by_contra moved
  have pos := sq_pos_of_ne_zero moved
  obtain ⟨F,hi,h⟩ := budget i _ pos
  simp_rw [mirror_pair_pivot] at h
  have other : (∑ k ∈ F.erase i, -2*((Zζ.γ k).im)^2) ≤ 0 :=
    Finset.sum_nonpos (fun k _ => by nlinarith [sq_nonneg ((Zζ.γ k).im)])
  rw [← Finset.sum_erase_add _ _ hi] at h
  linarith

/-- The same real centre is used in both measurements, possibly a different
one in each height bin. No fixed-point hypothesis enters the identity. -/
theorem aggregate_pivot_from_height_moments (F : Finset ZetaSpectrum.Idx)
    (c : ZetaSpectrum.Idx → ℝ) :
    (∑ k ∈ F, momentDiscriminant (Zζ.γ k) (Zζ.γ (σζ k))/2) =
      2*((∑ k ∈ F, ((Zζ.γ k - (c k : ℂ))^2).re) -
        ∑ k ∈ F, ((Zζ.γ k).re-c k)^2) := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [mirror_pair_pivot]
  simp only [pow_two, Complex.mul_re, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, sub_zero]
  ring

/-- Numerical interface: the analytic moment needs a lower bound, the
height-only moment an upper bound, on exactly the same occurrence set. -/
theorem aggregate_receipt_lower (F : Finset ZetaSpectrum.Idx) (c : ZetaSpectrum.Idx → ℝ)
    {lo hi : ℝ} (analytic : lo ≤ ∑ k ∈ F, ((Zζ.γ k - (c k : ℂ))^2).re)
    (heights : (∑ k ∈ F, ((Zζ.γ k).re-c k)^2) ≤ hi) :
    2*(lo-hi) ≤ ∑ k ∈ F, momentDiscriminant (Zζ.γ k) (Zζ.γ (σζ k))/2 := by
  rw [aggregate_pivot_from_height_moments F c]
  linarith

/-- A disk in ordinate coordinates has centre (t,b), with signed horizontal
offset b in the rotated coordinate. Its reflected-centre moment and the
radius bound control every labelled contribution, without mirror stability. -/
theorem disk_mirror_pivot_lower (F : Finset ZetaSpectrum.Idx) (t b R lo : ℝ)
    (inside : ∀ k ∈ F, ((Zζ.γ k).re-t)^2 + ((Zζ.γ k).im-b)^2 ≤ R^2)
    (analytic : lo ≤ ∑ k ∈ F, ((Zζ.γ k - (⟨t,-b⟩ : ℂ))^2).re) :
    lo + F.card*(2*b^2-R^2) ≤ ∑ k ∈ F, momentDiscriminant (Zζ.γ k) (Zζ.γ (σζ k))/2 := by
  calc
    _ ≤ (∑ k ∈ F, ((Zζ.γ k - (⟨t,-b⟩ : ℂ))^2).re) + F.card*(2*b^2-R^2) :=
      by linarith only [analytic]
    _ = ∑ k ∈ F, (((Zζ.γ k - (⟨t,-b⟩ : ℂ))^2).re + (2*b^2-R^2)) := by
      rw [Finset.sum_add_distrib]; simp; ring
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro k hk
      rw [mirror_pair_pivot]
      simp only [pow_two, Complex.mul_re, Complex.sub_re, Complex.sub_im]
      nlinarith [inside k hk]

theorem disk_mirror_pivot_upper (F : Finset ZetaSpectrum.Idx) (t b hi : ℝ)
    (analytic : (∑ k ∈ F, ((Zζ.γ k - (⟨t,-b⟩ : ℂ))^2).re) ≤ hi) :
    (∑ k ∈ F, momentDiscriminant (Zζ.γ k) (Zζ.γ (σζ k))/2) ≤ min 0 (hi + F.card*(2*b^2)) := by
  apply le_min
  · apply Finset.sum_nonpos
    intro k _
    rw [mirror_pair_pivot]
    nlinarith [sq_nonneg ((Zζ.γ k).im)]
  calc
    _ ≤ ∑ k ∈ F, (((Zζ.γ k - (⟨t,-b⟩ : ℂ))^2).re + 2*b^2) := by
      apply Finset.sum_le_sum
      intro k _
      rw [mirror_pair_pivot]
      simp only [pow_two, Complex.mul_re, Complex.sub_re, Complex.sub_im]
      nlinarith [sq_nonneg ((Zζ.γ k).re-t),sq_nonneg ((Zζ.γ k).im-b)]
    _ = (∑ k ∈ F, ((Zζ.γ k - (⟨t,-b⟩ : ℂ))^2).re) + F.card*(2*b^2) := by
      rw [Finset.sum_add_distrib]; simp
    _ ≤ _ := by linarith only [analytic]

/-- On a stable double cell the collective discriminant gives the whole
mirror-pivot sum, even at a repeated point, with no horizontal separation. -/
theorem double_aggregate_eq_min (i j : ZetaSpectrum.Idx) (hne : i ≠ j)
    (stable : TopimaticsClosure.Stable σζ {i,j}) :
    (∑ k ∈ ({i,j} : Finset _), momentDiscriminant (Zζ.γ k) (Zζ.γ (σζ k))/2) =
      min 0 (momentDiscriminant (Zζ.γ i) (Zζ.γ j)) := by
  classical
  rw [Finset.sum_pair hne, mirror_pair_pivot, mirror_pair_pivot, discriminant_formula]
  by_cases fixed : σζ i = i
  · have fj : σζ j = j := by
      rcases Finset.mem_insert.mp (stable j (by simp)) with h | h
      · exact (hne ((show Function.Involutive σζ from mirrorInv_inv Zζ).injective (fixed.trans h.symm))).elim
      · exact Finset.mem_singleton.mp h
    rw [(mirrorInv_fixed_iff Zζ i).mp fixed,(mirrorInv_fixed_iff Zζ j).mp fj]
    simp [sq_nonneg]
  · have swap := Finset.mem_singleton.mp ((Finset.mem_insert.mp (stable i (by simp))).resolve_left fixed)
    have reflected := mirrorInv_spec Zζ i
    rw [swap] at reflected
    rw [reflected]
    simp only [Complex.conj_re, Complex.conj_im, sub_self, zero_pow (by decide : 2 ≠ 0), zero_sub]
    rw [min_eq_right (neg_nonpos.mpr (sq_nonneg _))]
    ring

/-- On any finite stable block, a polynomial test of degree below the
number of distinct ordinates detects every moved label. Its Hermitian
square is a polynomial, hence uses only ordinary contour moments. -/
theorem block_fixed_iff_polynomial_moments (F : Finset ZetaSpectrum.Idx)
    (stable : TopimaticsClosure.Stable σζ F) :
    TopimaticsClosure.Blessed σζ F ↔
      ∀ P : Polynomial ℂ, P.degree < (F.image Zζ.γ).card →
        0 ≤ ∑ k ∈ F, ((P * P.map (starRingEnd ℂ)).eval (Zζ.γ k)).re := by
  classical
  rw [TopimaticsClosure.blessed_iff_fixed _ (mirrorInv_inv Zζ)]
  have row (P : Polynomial ℂ) (k : ZetaSpectrum.Idx) :
      ((P * P.map (starRingEnd ℂ)).eval (Zζ.γ k)).re =
      (P.eval (Zζ.γ k) * (starRingEnd ℂ) (P.eval (Zζ.γ (σζ k)))).re := by
    rw [Polynomial.eval_mul]
    have h := Polynomial.eval_map_apply (p := P) (starRingEnd ℂ) (Zζ.γ (σζ k))
    rw [mirrorInv_spec, Complex.conj_conj] at h
    rw [h,mirrorInv_spec]
  constructor
  · intro fixed P _
    apply Finset.sum_nonneg
    intro k hk
    rw [row, fixed k hk, Complex.mul_conj]
    exact Complex.normSq_nonneg _
  · intro positive
    let nodes := F.image Zζ.γ
    let data := fun z : ℂ => (⟨0,z.im⟩ : ℂ)
    let P := Lagrange.interpolate nodes id data
    have inj : Set.InjOn id (nodes : Set ℂ) := Function.injective_id.injOn
    have value (k : ZetaSpectrum.Idx) (hk : k ∈ F) : P.eval (Zζ.γ k) = data (Zζ.γ k) :=
      Lagrange.eval_interpolate_at_node data inj (Finset.mem_image_of_mem _ hk)
    have nonneg := positive P (Lagrange.degree_interpolate_lt data inj)
    have terms (k : ZetaSpectrum.Idx) (hk : k ∈ F) :
        ((P * P.map (starRingEnd ℂ)).eval (Zζ.γ k)).re = -((Zζ.γ k).im^2) := by
      rw [row,value k hk,value (σζ k) (stable k hk),mirrorInv_spec]
      simp [data,Complex.mul_re,pow_two]
    rw [Finset.sum_congr rfl terms, Finset.sum_neg_distrib] at nonneg
    have zero : (∑ k ∈ F, (Zζ.γ k).im^2) = 0 := by
      have := Finset.sum_nonneg (s := F) (fun k _ => sq_nonneg (Zζ.γ k).im)
      linarith
    intro k hk
    apply (mirrorInv_fixed_iff Zζ k).mpr
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (Zζ.γ k).im)).mp zero k hk
    nlinarith

/-- An exact moment recurrence implies a polynomial vanishes at every
distinct ordinate. Nonzero multiplicities survive the interpolation. -/
theorem support_roots_of_moment_recurrence (F : Finset ZetaSpectrum.Idx) (Q : Polynomial ℂ)
    (recurrence : ∀ P : Polynomial ℂ, P.degree < (F.card : WithBot ℕ) →
      ∑ k ∈ F, (P * Q).eval (Zζ.γ k) = 0) :
    ∀ i ∈ F, Q.eval (Zζ.γ i) = 0 := by
  classical
  intro i hi
  let z := Zζ.γ i
  let nodes := F.image Zζ.γ
  let indicator := fun y : ℂ => if y = z then (1:ℂ) else 0
  let P := Lagrange.interpolate nodes id indicator
  have inj : Set.InjOn id (nodes : Set ℂ) := Function.injective_id.injOn
  have size : nodes.card ≤ F.card := Finset.card_image_le
  have sumZero := recurrence P ((Lagrange.degree_interpolate_lt indicator inj).trans_le
    (by exact_mod_cast size))
  have term (k : ZetaSpectrum.Idx) (hk : k ∈ F) :
      (P*Q).eval (Zζ.γ k) = if Zζ.γ k = z then Q.eval z else 0 := by
    rw [Polynomial.eval_mul]
    have ev : P.eval (Zζ.γ k) = indicator (Zζ.γ k) :=
      Lagrange.eval_interpolate_at_node indicator inj (Finset.mem_image_of_mem _ hk)
    rw [ev]
    by_cases h : Zζ.γ k = z <;> simp [indicator,h]
  rw [Finset.sum_congr rfl term, ← Finset.sum_filter] at sumZero
  simp only [Finset.sum_const, nsmul_eq_mul] at sumZero
  have count := Finset.card_pos.mpr (show (F.filter (fun k => Zζ.γ k = z)).Nonempty from
    ⟨i,Finset.mem_filter.mpr ⟨hi,rfl⟩⟩)
  exact (mul_eq_zero.mp sumZero).resolve_left (by exact_mod_cast count.ne')

/-- A recurrence certified on the entire block permits a smaller positivity
test. Its degree bound does not discard repeated labels from the sums. -/
theorem block_fixed_of_recurrence_and_moments (F : Finset ZetaSpectrum.Idx)
    (stable : TopimaticsClosure.Stable σζ F) (Q : Polynomial ℂ) (nonzero : Q ≠ 0)
    (recurrence : ∀ P : Polynomial ℂ, P.degree < (F.card : WithBot ℕ) →
      ∑ k ∈ F, (P * Q).eval (Zζ.γ k) = 0)
    (positive : ∀ P : Polynomial ℂ, P.degree < (Q.natDegree : WithBot ℕ) →
      0 ≤ ∑ k ∈ F, ((P * P.map (starRingEnd ℂ)).eval (Zζ.γ k)).re) :
    TopimaticsClosure.Blessed σζ F := by
  classical
  have bound : (F.image Zζ.γ).card ≤ Q.natDegree := by
    apply Polynomial.card_le_degree_of_subset_roots
    intro z hz
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp (show z ∈ F.image Zζ.γ from hz)
    exact (Polynomial.mem_roots nonzero).mpr (support_roots_of_moment_recurrence F Q recurrence k hk)
  apply (block_fixed_iff_polynomial_moments F stable).mpr
  intro P deg
  exact positive P (deg.trans_le (by exact_mod_cast bound))

/-- Only N monomial traces are needed to certify the recurrence for N
labels. Each trace is a finite combination of ordinary contour moments. -/
theorem recurrence_of_monomial_traces (F : Finset ZetaSpectrum.Idx) (Q : Polynomial ℂ)
    (traces : ∀ n < F.card, ∑ k ∈ F, (Zζ.γ k)^n * Q.eval (Zζ.γ k) = 0)
    (P : Polynomial ℂ) (deg : P.degree < (F.card : WithBot ℕ)) :
    ∑ k ∈ F, (P*Q).eval (Zζ.γ k) = 0 := by
  by_cases hp : P = 0
  · simp [hp]
  have size := (Polynomial.natDegree_lt_iff_degree_lt hp).mpr deg
  simp only [Polynomial.eval_mul, Polynomial.eval_eq_sum_range' size, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro n hn
  rw [← Finset.mul_sum, traces n (Finset.mem_range.mp hn), mul_zero]

/-- The leading moment matrix at the *distinct* support size is invertible
even off the critical line. Positive multiplicities need only be nonzero. -/
theorem support_hankel_nonsingular {d : ℕ} (z : Fin d → ℂ) (inj : Function.Injective z)
    (m : Fin d → ℕ) (weight : ∀ k, 0 < m k) :
    (Matrix.of (fun a b : Fin d => ∑ k, (m k : ℂ)*z k^(a.val+b.val))).det ≠ 0 := by
  classical
  let V := Matrix.vandermonde z
  have factor :
      Matrix.of (fun a b : Fin d => ∑ k, (m k : ℂ)*z k^(a.val+b.val)) =
        V.transpose * Matrix.diagonal (fun k => (m k : ℂ)) * V := by
    ext a b
    rw [Matrix.of_apply, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply, V, Matrix.vandermonde_apply, pow_add]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [factor, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal]
  have hv := Matrix.det_vandermonde_ne_zero_iff.mpr inj
  have hm : ∏ k, (m k : ℂ) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun k _ => by exact_mod_cast (weight k).ne')
  exact mul_ne_zero (mul_ne_zero hv hm) hv

open scoped Matrix in
/-- From the exact moments, the monic recurrence of support size d has
unique coefficients. The right-hand side uses only moments d through 2d-1. -/
theorem support_recurrence_unique {d : ℕ} (z : Fin d → ℂ) (inj : Function.Injective z)
    (m : Fin d → ℕ) (weight : ∀ k, 0 < m k) :
    let p := fun n : ℕ => ∑ k, (m k : ℂ)*z k^n
    ∃! c : Fin d → ℂ, ∀ a : Fin d,
      (∑ b : Fin d, p (a.val+b.val)*c b) = -p (a.val+d) := by
  dsimp only
  let H := Matrix.of (fun a b : Fin d => ∑ k, (m k : ℂ)*z k^(a.val+b.val))
  let rhs := fun a : Fin d => -(∑ k, (m k : ℂ)*z k^(a.val+d))
  have hu : IsUnit H.det := isUnit_iff_ne_zero.mpr (support_hankel_nonsingular z inj m weight)
  have inverse := Matrix.nonsing_inv_mul H hu
  refine ⟨H⁻¹ *ᵥ rhs, ?_, ?_⟩
  · intro a
    exact congrFun (show H *ᵥ (H⁻¹ *ᵥ rhs) = rhs by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv H hu, Matrix.one_mulVec]) a
  · intro c eqn
    have h : H *ᵥ c = rhs := funext eqn
    rw [← h, Matrix.mulVec_mulVec, inverse, Matrix.one_mulVec]

/-- Newton's recurrence evaluated on all the labels, including repeated
ordinates. For k>0 the left coefficient is invertible in the complex field. -/
theorem labelled_newton_identity {I : Type*} [Fintype I] (z : I → ℂ) (k : ℕ) :
    (k : ℂ) * (Finset.univ.val.map z).esymm k =
      (-1:ℂ)^(k+1) * ∑ a ∈ (Finset.antidiagonal k).filter (fun a => a.1 < k),
        (-1:ℂ)^a.1 * (Finset.univ.val.map z).esymm a.1 * (∑ i, z i^a.2) := by
  classical
  have h := congrArg (MvPolynomial.aeval z : MvPolynomial I ℂ →ₐ[ℂ] ℂ)
    (MvPolynomial.mul_esymm_eq_sum I ℂ k)
  simpa only [map_mul, map_pow, map_sum, map_neg, map_one, map_natCast,
    MvPolynomial.aeval_esymm_eq_multiset_esymm, MvPolynomial.psum, MvPolynomial.aeval_X] using h

/-- In the centred dimensionless coordinate even all positive-order power
sums, each supplied with a common absolute tolerance, admit a moved-pair
model near a double fixed label. This is a statement about moment data. -/
theorem exchanged_pair_within_moment_tolerance (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1/2 ∧
      momentDiscriminant (⟨0,δ⟩ : ℂ) (⟨0,-δ⟩ : ℂ) < 0 ∧
      ∀ n : ℕ, 0 < n → ‖(⟨0,δ⟩ : ℂ)^n + (⟨0,-δ⟩ : ℂ)^n‖ < ε := by
  let δ := min (ε/4) (1/4)
  have pos : 0 < δ := lt_min (by linarith) (by norm_num)
  have small : δ ≤ 1/4 := min_le_right _ _
  have prec : δ ≤ ε/4 := min_le_left _ _
  refine ⟨δ,pos,by linarith,?_,?_⟩
  · rw [discriminant_formula]
    change (0-0:ℝ)^2-(δ- -δ)^2 < 0
    nlinarith [sq_pos_of_pos pos]
  · intro n hn
    have a : (⟨0,δ⟩ : ℂ) = (δ:ℂ)*Complex.I := by apply Complex.ext <;> simp
    have b : (⟨0,-δ⟩ : ℂ) = -((δ:ℂ)*Complex.I) := by apply Complex.ext <;> simp
    have size : ‖(δ:ℂ)*Complex.I‖ = δ := by simp [Real.norm_eq_abs,abs_of_pos pos]
    have power : δ^n ≤ δ := by
      obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      rw [pow_succ]
      exact mul_le_of_le_one_left pos.le (pow_le_one₀ pos.le (by linarith))
    calc
      _ ≤ ‖(⟨0,δ⟩ : ℂ)^n‖ + ‖(⟨0,-δ⟩ : ℂ)^n‖ := norm_add_le _ _
      _ = δ^n + δ^n := by rw [a,b,norm_pow,norm_pow,norm_neg,size]
      _ < ε := by linarith

/-- On the whole place-side smoothed density, a finite floor may depend on the
centre. It only has to hold eventually along the one chosen width ladder. -/
theorem rh_of_eventual_place_floor (S : ℝ) (hS : 0 < S)
    (floor : ∀ c : ℝ, ∃ B : ℝ, ∀ᶠ n : ℕ in Filter.atTop,
      B ≤ PlaceZariskiSite.smoothedDensityOn (S / Real.sqrt n) c ⊥) : RiemannHypothesis := by
  apply RH_of_pure Zζ
  apply ConvergenceFull.pure_of_pointwise_eventual_floor Zζ S hS
  intro c
  obtain ⟨B,hB⟩ := floor c
  refine ⟨B,?_⟩
  filter_upwards [hB,Filter.eventually_ge_atTop 1] with n hn hn1
  have hpos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  rwa [PlaceZariskiSite.smoothedDensityOn_bot_zeta (div_pos hS (Real.sqrt_pos.mpr hpos))] at hn

/-- For each sufficiently fine width the place cutoff can range over its
own cofinal subsequence. The floor is fixed first, for each centre. -/
theorem rh_iff_signed_sieve_floor (S : ℝ) (hS : 0 < S) :
    RiemannHypothesis ↔ ∀ c : ℝ, ∃ B : ℝ, ∀ᶠ n : ℕ in Filter.atTop,
      ∃ᶠ N : ℕ in Filter.atTop, B ≤ PlaceZariskiSite.smoothedDensityOn (S / Real.sqrt n) c (PlaceZariskiSite.sieveOpen N) := by
  constructor
  · intro rh c
    refine ⟨-1,?_⟩
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    have limit := PlaceZariskiSite.smoothedDensityOn_sieve_tendsto Zζ EF8.explicitFormula_zeta
      (div_pos hS (Real.sqrt_pos.mpr hn')) c
    have hk := k_nonneg_of_pure Zζ.γ (pure_of_RH Zζ rh) (S/Real.sqrt n) c
    exact (limit.eventually (lt_mem_nhds (by linarith : -1 < k Zζ.γ (S/Real.sqrt n) c))).frequently.mono
      (fun _ h => h.le)
  · intro floors
    apply rh_of_eventual_place_floor S hS
    intro c
    obtain ⟨B,h⟩ := floors c
    refine ⟨B,?_⟩
    filter_upwards [h, Filter.eventually_ge_atTop 1] with n hn hpos
    have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hs := div_pos hS (Real.sqrt_pos.mpr hn')
    rw [PlaceZariskiSite.smoothedDensityOn_bot_zeta hs]
    exact le_of_tendsto_of_tendsto_of_frequently tendsto_const_nhds
      (PlaceZariskiSite.smoothedDensityOn_sieve_tendsto Zζ EF8.explicitFormula_zeta hs c) hn


end Topimatic.AliciaBlessingAudit

namespace Topimatic.AliciaBlessingAudit.Cell1323

open Classical Complex Filter Topology MirrorTate
open scoped Interval

private abbrev Z := ZetaSpectrum.spectrum
def lo : ℂ := ⟨-1/2, 13⟩
def hi : ℂ := ⟨3/2, 23⟩
private def box := [[lo.re,hi.re]] ×ℂ [[lo.im,hi.im]]
private lemma in_box (s : ℂ) : s ∈ box ↔
    (-1/2 ≤ s.re ∧ s.re ≤ 3/2) ∧ 13 ≤ s.im ∧ s.im ≤ 23 := by
  simp [box,lo,hi,Set.uIcc_of_le (show (-1/2:ℝ) ≤ 3/2 by norm_num),
    Set.uIcc_of_le (show (13:ℝ) ≤ 23 by norm_num),Complex.mem_reProdIm]

private lemma boundary_mem {lo hi s : ℂ} (hb : EF.OnBoundary lo hi s) :
    s ∈ [[lo.re,hi.re]] ×ℂ [[lo.im,hi.im]] := by
  rcases hb with ⟨hx, hy|hy⟩ | ⟨hy, hx|hx⟩
  · exact ⟨hx,hy ▸ Set.left_mem_uIcc⟩
  · exact ⟨hx,hy ▸ Set.right_mem_uIcc⟩
  · exact ⟨hx ▸ Set.left_mem_uIcc,hy⟩
  · exact ⟨hx ▸ Set.right_mem_uIcc,hy⟩

private def zeros : Finset ℂ := ((EF3.zeros_finite 0 26).toFinset).filter (· ∈ box)

private lemma mem_zeros (s : ℂ) : s ∈ zeros ↔ s ∈ box ∧ xi s = 0 := by
  classical
  simp only [zeros,Finset.mem_filter,Set.Finite.mem_toFinset,Set.mem_setOf_eq]
  refine ⟨fun h => ⟨h.2,h.1.2⟩,fun ⟨hb,hz⟩ => ⟨⟨?_,hz⟩,hb⟩⟩
  obtain ⟨hx,hy⟩ := (in_box s).mp hb
  rw [Metric.mem_closedBall,dist_zero_right]
  have h1 : |s.re| ≤ 2 := abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have h2 : |s.im| ≤ 23 := abs_le.mpr ⟨by linarith [hy.1],hy.2⟩
  linarith [Complex.norm_le_abs_re_add_abs_im s]

/-- The requested indices, including multiplicity, before any numerical counting. -/
def indices : Finset ZetaSpectrum.Idx :=
  (RHIntegration.heightBlock Z 23).filter (fun i => 13 ≤ (Z.γ i).re)

lemma mem_indices (i : ZetaSpectrum.Idx) :
    i ∈ indices ↔ 13 ≤ (Z.γ i).re ∧ (Z.γ i).re ≤ 23 := by
  simp only [indices,Finset.mem_filter,RHIntegration.mem_heightBlock,abs_le]
  push_cast
  exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨by linarith [h.1],h.2⟩,h.1⟩⟩

lemma indices_stable : TopimaticsClosure.Stable (mirrorInv Z) indices := by
  intro i hi'
  simpa [mem_indices,mirrorInv_spec] using (mem_indices i).mp hi'

private lemma idx_zeros (i : ZetaSpectrum.Idx) : i.1.1 ∈ zeros ↔ i ∈ indices := by
  rw [mem_zeros,in_box,mem_indices,EF5.gam_re]
  have hz := EF5.xi_eq_zero_of_isNT i.1.2
  have hx := i.1.2.2
  constructor
  · exact fun h => h.1.2
  · exact fun h => ⟨⟨⟨by linarith [hx.1],by linarith [hx.2]⟩,h⟩,hz⟩

/-- The nonvanishing unit in ζ = ξ · unit on the upper half-plane. -/
private def unitFactor (s : ℂ) := (Gammaℝ s)⁻¹ / (s*(s-1))

private theorem unit_regular {s : ℂ} (hs : 0 < s.im) :
    AnalyticAt ℂ unitFactor s ∧ unitFactor s ≠ 0 ∧
    riemannZeta =ᶠ[𝓝 s] xi * unitFactor := by
  have hn : s ≠ 0 := by rintro rfl; simp at hs
  have ho : s ≠ 1 := by rintro rfl; simp at hs
  have hg : Gammaℝ s ≠ 0 := by
    rintro h; obtain ⟨n,rfl⟩ := Gammaℝ_eq_zero_iff.mp h; simp at hs
  refine ⟨(differentiable_Gammaℝ_inv.analyticAt s).div (by fun_prop)
    (mul_ne_zero hn (sub_ne_zero.mpr ho)),div_ne_zero (inv_ne_zero hg) (mul_ne_zero hn (sub_ne_zero.mpr ho)),?_⟩
  filter_upwards [eventually_ne_nhds hn,eventually_ne_nhds ho] with z hz0 hz1
  exact zeta_eq_xi_mul z hz0 hz1

private lemma zeta_xi_rect {lo hi : ℂ}
    (hpos : ∀ {s : ℂ}, s ∈ [[lo.re,hi.re]] ×ℂ [[lo.im,hi.im]] → 0 < s.im) (h : ℂ → ℂ) (hh : Differentiable ℂ h)
    (hb : ∀ s, EF.OnBoundary lo hi s → riemannZeta s ≠ 0) :
    EF.rectInt (fun s => h s * logDeriv riemannZeta s) lo hi =
    EF.rectInt (fun s => h s * logDeriv xi s) lo hi := by
  have ha {s : ℂ} (hs : s ∈ [[lo.re,hi.re]] ×ℂ [[lo.im,hi.im]]) : AnalyticAt ℂ (fun z => h z * logDeriv unitFactor z) s := by
    have ⟨hu,hn,_⟩ := unit_regular (hpos hs)
    exact (hh.analyticAt s).mul (hu.deriv.div hu hn)
  have hn {s : ℂ} (hs : EF.OnBoundary lo hi s) : xi s ≠ 0 := by
    have ⟨_,_,he⟩ := unit_regular (hpos (boundary_mem hs))
    have := hb s hs
    rw [he.self_of_nhds,Pi.mul_apply] at this
    exact left_ne_zero_of_mul this
  calc
    _ = EF.rectInt (fun s => h s * logDeriv xi s + h s * logDeriv unitFactor s) lo hi := by
      apply EF.rectInt_congr
      intro s hs
      have ⟨hu,hunit,he⟩ := unit_regular (hpos (boundary_mem hs))
      rw [show logDeriv riemannZeta s = logDeriv (xi * unitFactor) s from
        congrArg₂ HDiv.hDiv he.deriv_eq he.self_of_nhds]
      change h s * logDeriv (fun z => xi z * unitFactor z) s = _
      rw [logDeriv_mul s (hn hs) hunit (differentiable_xi s) hu.differentiableAt,mul_add]
    _ = _ := by
      rw [EF.rectInt_add, EF.rectInt_eq_zero (fun s hs => (ha hs).differentiableAt.differentiableWithinAt),add_zero]
      · exact EF.rectIntegrable_of_continuousAt (fun s hs => (hh s).continuousAt.mul
          (((differentiable_xi.analyticAt s).deriv.continuousAt).div (differentiable_xi s).continuousAt (hn hs)))
      · exact EF.rectIntegrable_of_continuousAt (fun _ hs => (ha (boundary_mem hs)).continuousAt)

/-- Argument principle on any rectangle above the real axis. The finite
sets identify all enclosed zeros and the corresponding occurrence labels. -/
theorem weighted_rectangle_sum {lo hi : ℂ} {zeros : Finset ℂ} {indices : Finset ZetaSpectrum.Idx}
    (positive : ∀ {s : ℂ}, s ∈ [[lo.re,hi.re]] ×ℂ [[lo.im,hi.im]] → 0 < s.im)
    (mem_zeros : ∀ s, s ∈ zeros ↔ s ∈ [[lo.re,hi.re]] ×ℂ [[lo.im,hi.im]] ∧ xi s = 0)
    (idx_zeros : ∀ i : ZetaSpectrum.Idx, i.1.1 ∈ zeros ↔ i ∈ indices)
    (inside : ∀ {s : ℂ}, s ∈ zeros →
      lo.re < s.re ∧ s.re < hi.re ∧ lo.im < s.im ∧ s.im < hi.im)
    (h : ℂ → ℂ) (hh : Differentiable ℂ h)
    (hb : ∀ s, EF.OnBoundary lo hi s → riemannZeta s ≠ 0) :
    EF.rectInt (fun s => h s * logDeriv riemannZeta s) lo hi =
      2*Real.pi*I*∑ i ∈ indices, h i.1.1 := by
  classical
  rw [zeta_xi_rect positive h hh hb]
  obtain ⟨G,L,hG,hG0,hL,hFG,hcount⟩ := EF5a.factor ([[lo.re,hi.re]] ×ℂ [[lo.im,hi.im]]) zeros _ xi differentiable_xi
    (fun s hs h0 => (mem_zeros s).mpr ⟨hs,h0⟩) (fun s _ => EF3.xi_order_ne_top s) rfl
  have eqf : xi = fun u => G u * EF.polyL L u := funext hFG
  rw [eqf,EF.rectInt_logDeriv_prod hh hG (fun s hs => hG0 s hs) L (fun s hs => inside (hL s hs))]
  congr 1
  rw [Finset.sum_list_map_count,
    Finset.sum_subset (s₁:=L.toFinset) (s₂:=zeros)
      (fun s hs => hL s (List.mem_toFinset.mp hs))
      (fun s _ hs => by rw [List.count_eq_zero.mpr (fun h => hs (List.mem_toFinset.mpr h)),zero_smul])]
  calc
    _ = ∑ s ∈ zeros, (analyticOrderAt xi s).toNat • h s :=
      Finset.sum_congr rfl fun s hs => by rw [hcount s hs]
    _ = _ := by
      rw [EF5.finsum_eq_tsum _ (fun s hs => EF5.isNT_of_xi ((mem_zeros s).mp hs).2),
        tsum_eq_sum (s:=indices) (fun i hi' => if_neg (fun h => hi' ((idx_zeros i).mp h)))]
      exact Finset.sum_congr rfl (fun i hi' => if_pos ((idx_zeros i).mpr hi'))


/-- Weighted argument principle for the actual ζ on the motor's exact rectangle.
The sole side condition excludes zeros on the integration path. -/
theorem rectangle_sum (h : ℂ → ℂ) (hh : Differentiable ℂ h)
    (hb : ∀ s, EF.OnBoundary lo hi s → riemannZeta s ≠ 0) :
    EF.rectInt (fun s => h s * logDeriv riemannZeta s) lo hi =
      2*Real.pi*I*∑ i ∈ indices, h i.1.1 := by
  classical
  have inside {s : ℂ} (hs : s ∈ zeros) :
      lo.re < s.re ∧ s.re < hi.re ∧ lo.im < s.im ∧ s.im < hi.im := by
    have ⟨hsR,hzero⟩ := (mem_zeros s).mp hs
    have hnt := EF5.isNT_of_xi hzero
    have hside : s.im ≠ lo.im ∧ s.im ≠ hi.im :=
      ⟨fun e => (hb s (Or.inl ⟨hsR.1,Or.inl e⟩)) hnt.1,
       fun e => (hb s (Or.inl ⟨hsR.1,Or.inr e⟩)) hnt.1⟩
    have ⟨_,b,c⟩ := (in_box s).mp hsR
    change (-1:ℝ)/2<s.re ∧ s.re<3/2 ∧ (13:ℝ)<s.im ∧ s.im<23
    exact ⟨by linarith [hnt.2.1],by linarith [hnt.2.2],lt_of_le_of_ne b hside.1.symm,lt_of_le_of_ne c hside.2⟩
  apply weighted_rectangle_sum (zeros := zeros) _ mem_zeros idx_zeros inside h hh hb
  intro s hs
  linarith [((in_box s).mp hs).2.1]

/-- Weighted logarithmic-derivative integral in the exact normalization used by the motor. -/
def contourMoment (k : ℕ) : ℂ :=
  EF.rectInt (fun s => (-I*(s-1/2)-18)^k * logDeriv riemannZeta s) lo hi / (2*Real.pi*I)

theorem moment_eq (hb : ∀ s, EF.OnBoundary lo hi s → riemannZeta s ≠ 0) (k : ℕ) :
    contourMoment k = ∑ i ∈ indices, (Z.γ i-18)^k := by
  unfold contourMoment
  rw [rectangle_sum _ (by fun_prop) hb,mul_div_cancel_left₀]
  · rfl
  · exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero

theorem mark_of_contour (hb : ∀ s, EF.OnBoundary lo hi s → riemannZeta s ≠ 0)
    (nlo : 1676/1000 ≤ (contourMoment 0).re) (nhi : (contourMoment 0).re ≤ 2324/1000)
    (p1lo : -2161/1000 ≤ (contourMoment 1).re) (p1hi : (contourMoment 1).re ≤ 475/1000)
    (p2lo : 18782/1000 ≤ (contourMoment 2).re) :
    indices.card = 2 ∧ (QuotientAddGroup.mk (ones (mirOn Z indices indices_stable)) :
      H0 (mirOn Z indices indices_stable)) ≠ 0 := by
  classical
  have e₀ : (contourMoment 0).re=indices.card := by simp [moment_eq hb]
  rw [e₀] at nlo nhi
  have l : (1 : ℕ) < indices.card := by exact_mod_cast (show (1 : ℝ) < indices.card by linarith)
  have u : indices.card<(3:ℕ) := by exact_mod_cast (show (indices.card:ℝ)<3 by linarith)
  have hn : indices.card=2 := by omega
  refine ⟨hn,?_⟩
  obtain ⟨i,j,hij,hpair⟩ := Finset.card_eq_two.mp hn
  have hs : TopimaticsClosure.Stable (mirrorInv Z) {i,j} := hpair ▸ indices_stable
  suffices hp : TopimaticsClosure.Blessed (mirrorInv Z) {i,j} from
    (zeta_two_topimatics indices indices_stable hn).mpr (by simpa only [hpair] using hp)
  apply (zeta_two_topimatics _ hs (by simp [hij])).mp
  apply (double_mark_iff_moment _ _ hij hs).mpr
  rw [← momentDiscriminant_center (Z.γ i) (Z.γ j) 18]
  let a := Z.γ i - 18
  let b := Z.γ j - 18
  have e₁ : contourMoment 1 = a+b := by simp [moment_eq hb,hpair,hij,a,b]; ring
  have e₂ : contourMoment 2 = a^2+b^2 := by simp [moment_eq hb,hpair,hij,a,b]
  rw [e₁] at p1lo p1hi
  rw [e₂] at p2lo
  have hbound : (a+b).re^2 ≤ (2161/1000:ℝ)^2 := by
    nlinarith [mul_nonneg (show 0≤2161/1000-(a+b).re by linarith)
      (show 0≤2161/1000+(a+b).re by linarith)]
  change 0 ≤ (2*(a^2+b^2)-(a+b)^2).re
  rw [Complex.sub_re,two_mul,Complex.add_re,pow_two (a+b),Complex.mul_re]
  nlinarith [sq_nonneg (a+b).im]


/-- A single certified line zero already detects the unit class, even before the full count. -/
theorem mark_of_line_zero {t : ℝ} (ht : 13 ≤ t ∧ t ≤ 23)
    (hz : riemannZeta (1/2 + (t:ℂ)*I)=0) :
    (QuotientAddGroup.mk (ones (mirOn Z indices indices_stable)) :
      H0 (mirOn Z indices indices_stable)) ≠ 0 := by
  let z : ℂ := 1/2 + (t:ℂ)*I
  have hnt : ZetaSpectrum.IsNT z :=
    ⟨hz,by norm_num [z],by norm_num [z]⟩
  let i : ZetaSpectrum.Idx := ⟨⟨z,hnt⟩,⟨0,hnt.order_pos⟩⟩
  have hγ : Z.γ i = (t:ℂ) := by
    change -I*(1/2+(t:ℂ)*I-1/2)=(t:ℂ)
    linear_combination (-(t:ℂ)) * I_sq
  have hi : i ∈ indices := (mem_indices i).mpr (by simpa [hγ] using ht)
  apply (mark_nonzero _ (mirOn_inv Z indices indices_stable)).mpr
  exact ⟨⟨i,hi⟩,Subtype.ext ((mirrorInv_fixed_iff Z i).mpr (by simp [hγ]))⟩

end Topimatic.AliciaBlessingAudit.Cell1323

namespace Topimatic.AliciaBlessingAudit
open Classical TopimaticsClosure
private abbrev heightZ := ZetaSpectrum.spectrum

/-- Operational height of a received site: every index in the requested height block is covered. -/
def coversHeight (F : Finset ZetaSpectrum.Idx) (H : ℕ) := RHIntegration.heightBlock heightZ H ⊆ F

/-- The site witnessing success may vary with the requested height. -/
theorem closure_of_received_heights {Requests : Type*} (sites : Requests → Finset ZetaSpectrum.Idx)
    (receive : ∀ H, ∃ r, coversHeight (sites r) H ∧ Blessed (MirrorTate.mirrorInv heightZ) (sites r)) :
    HeartEqualsHeart (MirrorTate.mirrorInv heightZ) := by
  apply (RHIntegration.closure_iff_cofinal_blessing heightZ).mpr
  intro H
  obtain ⟨r,cover,cert⟩ := receive H
  exact ⟨H,le_rfl,blessed_restrict _ (MirrorTate.mirrorInv_inv heightZ) cover cert⟩

/-- For a real change of origin and scale on the same two ordinates, the discriminant
scales quadratically. A height shift alone cannot decide a different zeta cell. -/
theorem momentDiscriminant_affine (u v : ℂ) (a b : ℝ) :
    momentDiscriminant (a*u+b) (a*v+b) = a^2 * momentDiscriminant u v := by
  rw [discriminant_formula,discriminant_formula]
  simp [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
  ring

/-- How much of a real two-point moment budget is preserved on a new cell.
p,q are the first two power sums; e,f bound their changes in a common frame. -/
theorem transported_moment_budget (p q p' q' e f : ℝ)
    (h₁ : |p'-p| ≤ e) (h₂ : |q'-q| ≤ f) :
    (2*q-p^2) - (2*f + 2 * |p| * e + e^2) ≤ 2*q'-p'^2 := by
  have h := abs_le.mp h₂
  have he := (abs_nonneg _).trans h₁
  have hsq : (p'-p)^2 ≤ e^2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h₁ 2
  have hprod : p*(p'-p) ≤ |p| * e := calc
    _ ≤ |p*(p'-p)| := le_abs_self _
    _ ≤ _ := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left h₁ (abs_nonneg _)
  nlinarith [h.1,hsq,hprod]


/-- Approximate the two moments in the same frame. A certified Schur budget
at every requested tolerance suffices even when the true pivot is zero. -/
theorem moment_fill_of_budgets (p q : ℝ)
    (budget : ∀ ε : ℝ, 0 < ε → ∃ a b e f : ℝ,
      |p-a| ≤ e ∧ |q-b| ≤ f ∧
      -ε ≤ b-a^2/2 - (f + |a| * e + e^2/2)) :
    Transmission.Transmits 2 p q := by
  apply (Transmission.transmits_iff_residual 2 p q (by norm_num)).mpr
  by_contra! neg
  obtain ⟨a,b,e,f,hp,hq,near⟩ := budget (-(q-p^2/2)/2) (by linarith)
  have sound := transported_moment_budget a b p q e f hp hq
  linarith


end Topimatic.AliciaBlessingAudit
