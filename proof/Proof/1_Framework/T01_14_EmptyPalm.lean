/- Principal attachment: T1; location: Proof.
Used by the 33 anchors: none; support of T1, imported by its link T01_16_Link (not a proved step of the path). -/
import Proof.«2_Emergence».T16_12_SignedCoverageAudit

/-! Direct finite connection of Alicia's Hand and cohomology, without passing
through RH. The lift (H1 = 0) does not imply full H0 or positive transmission (despite the file name, this is not the empty palm of `empty_palm`). -/
noncomputable section
namespace Topimatic.AliciaDirections
open CohomologyTransmission HandTransmission

variable {X : Type*} [Fintype X] [DecidableEq X]

omit [DecidableEq X] in
/-- What empty H1 positively supplies: every antisymmetric integral direction
has a lift through the finger 1-sigma. The representative need not vanish and
no assertion about its real mirror energy follows from being a boundary. -/
theorem empty_palm_lifts_direction (σ : X → X) (hinv : Function.Involutive σ)
    (f : X → ℤ) (hf : MirrorTate.Nrm σ f = 0) :
    ∃ g : X → ℤ, MirrorTate.Dif σ g = f := by
  let v : (MirrorTate.Nrm σ).ker := ⟨f, hf⟩
  letI : Subsingleton (MirrorTate.H1 σ) := MirrorTate.tate_H1_trivial σ hinv
  have hv : (QuotientAddGroup.mk v : MirrorTate.H1 σ) = 0 := Subsingleton.elim _ _
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf,
    AddMonoidHom.mem_range] at hv
  exact hv

/-- A missing full-rank cohomology reading is equivalent to an explicit negative
mirror direction. This finite link needs no RH assumption or equivalence through RH. -/
theorem cohomology_deficit_iff_negative (σ : X → X) (hinv : Function.Involutive σ) :
    Nat.card (MirrorTate.H0 σ) ≠ 2^Nat.card X ↔
      ∃ v : X → ℝ, mirrorEnergy σ v = -2 ∧ dotProduct v v = 2 := by
  constructor
  · intro h
    have hn : ¬ ∀ i, σ i=i := fun hf =>
      h ((MirrorTate.tate_H0_full_iff σ hinv).mpr hf)
    push Not at hn
    obtain ⟨i, hi⟩ := hn
    exact exchanged_probe σ hinv i hi
  · rintro ⟨v, hv, _⟩ hf
    have hfixed := (MirrorTate.tate_H0_full_iff σ hinv).mp hf
    have hp := (mirror_nonnegative_iff_fixed σ hinv).mpr hfixed v
    rw [hv] at hp
    norm_num at hp

/-- Positive mirror transmission is equivalent to the lift condition (H1 = 0)
together with full H0, for a finite involution. -/
theorem empty_palm_alignment_iff (σ : X → X) (hinv : Function.Involutive σ) :
    (Subsingleton (MirrorTate.H1 σ) ∧ Nat.card (MirrorTate.H0 σ) = 2^Nat.card X) ↔
      TransmitsMirror σ := by
  have hp := MirrorTate.tate_H1_trivial σ hinv
  rw [transmitsMirror_iff_fixed σ hinv, ← MirrorTate.tate_H0_full_iff σ hinv]
  exact ⟨And.right, fun h => ⟨hp, h⟩⟩

/-- A complete two-point test of the proposed lift implication.
H1 and H0 are both trivial, yet the mirror has both a positive and a negative direction.
This is a permutation model, not an assertion that zeta has such a pair. -/
theorem empty_palm_with_both_directions :
    Subsingleton (MirrorTate.H1 Bool.not) ∧
    Nat.card (MirrorTate.H0 Bool.not) = 1 ∧
    mirrorEnergy Bool.not (fun _ => (1 : ℝ)) = 2 ∧
    (∃ v : Bool → ℝ, mirrorEnergy Bool.not v = -2 ∧ dotProduct v v = 2) ∧
    ¬ TransmitsMirror Bool.not := by
  have hinv : Function.Involutive Bool.not := by intro b; cases b <;> rfl
  have hcard : Nat.card (MirrorTate.H0 Bool.not) = 1 := by
    letI : IsEmpty {b : Bool // Bool.not b = b} := ⟨fun b => by
      obtain ⟨b, hb⟩ := b
      cases b <;> cases hb⟩
    rw [MirrorTate.tate_H0_card Bool.not hinv]
    simp
  refine ⟨MirrorTate.tate_H1_trivial Bool.not hinv, hcard, ?_,
    exchanged_probe Bool.not hinv false (by decide), ?_⟩
  · norm_num [mirrorEnergy, Fintype.sum_bool]
  · rw [transmitsMirror_iff_fixed Bool.not hinv]
    intro h
    have hh := h false
    cases hh


omit [DecidableEq X] in
/-- The Hand represents every real signed vector by its symmetric and
antisymmetric readings. `mirrorEnergy` is the existing name of a quadratic
form; no physical energy or dissipation model is asserted here. -/
theorem signed_hand_form (σ : X → X) (v : X → ℝ) :
    mirrorEnergy σ v =
      (∑ i, ((v i + v (σ i)) / 2)^2) -
      (∑ i, ((v i - v (σ i)) / 2)^2) := by
  rw [← Finset.sum_sub_distrib]
  unfold mirrorEnergy
  apply Finset.sum_congr rfl
  intro i _
  ring

omit [DecidableEq X] in
/-- Reconstruction gives positivity exactly when the symmetric reading
dominates the antisymmetric reading; reconstruction alone does not give this bound. -/
theorem signed_hand_nonnegative_iff (σ : X → X) (v : X → ℝ) :
    0 ≤ mirrorEnergy σ v ↔
      (∑ i, ((v i - v (σ i)) / 2)^2) ≤
      (∑ i, ((v i + v (σ i)) / 2)^2) := by
  rw [signed_hand_form]
  exact sub_nonneg

omit [DecidableEq X] in
/-- Empty H1 provides an integral lift, with an exact signed quadratic reading.
Being zero as a cohomology class does not erase the representative's value. -/
theorem empty_palm_lift_form (σ : X → X) (hinv : Function.Involutive σ)
    (f : X → ℤ) (hf : MirrorTate.Nrm σ f = 0) :
    ∃ g : X → ℤ, MirrorTate.Dif σ g = f ∧
      mirrorEnergy σ (fun i => (f i : ℝ)) = -(∑ i, (f i : ℝ)^2) := by
  obtain ⟨g, hg⟩ := empty_palm_lifts_direction σ hinv f hf
  refine ⟨g, hg, ?_⟩
  unfold mirrorEnergy
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hi : f i + f (σ i) = 0 := congrFun hf i
  have hr : (f i : ℝ) + (f (σ i) : ℝ) = 0 := by exact_mod_cast hi
  change (f i : ℝ) * (f (σ i) : ℝ) = -(f i : ℝ)^2
  have hs : (f (σ i) : ℝ) = -(f i : ℝ) := by linarith
  rw [hs]
  ring

omit [DecidableEq X] in
/-- A nonzero antisymmetric integral direction is transmitted by the fingers
with strictly negative mirror energy, despite its vanishing H1 class. -/
theorem nonzero_empty_palm_lift_negative (σ : X → X)
    (hinv : Function.Involutive σ) (f : X → ℤ)
    (hf : MirrorTate.Nrm σ f = 0) (hne : f ≠ 0) :
    ∃ g : X → ℤ, MirrorTate.Dif σ g = f ∧
      mirrorEnergy σ (fun i => (f i : ℝ)) < 0 := by
  obtain ⟨g, hg, he⟩ := empty_palm_lift_form σ hinv f hf
  refine ⟨g, hg, ?_⟩
  rw [he]
  have hex : ∃ i, f i ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (funext h)
  obtain ⟨i, hi⟩ := hex
  have hir : (f i : ℝ) ≠ 0 := by exact_mod_cast hi
  have hp : 0 < ∑ j, (f j : ℝ)^2 :=
    Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hir⟩
  linarith


/-- The exact finite cohomological condition for the signed Hand to be nonnegative
in every direction (antisymmetric part ≤ symmetric part) is full H0. -/
theorem all_signed_hand_nonnegative_iff_full_H0 (σ : X → X)
    (hinv : Function.Involutive σ) :
    (∀ v : X → ℝ,
      (∑ i, ((v i - v (σ i)) / 2)^2) ≤
      (∑ i, ((v i + v (σ i)) / 2)^2)) ↔
      Nat.card (MirrorTate.H0 σ) = 2^Nat.card X := by
  simp_rw [← signed_hand_nonnegative_iff]
  exact (mirror_nonnegative_iff_fixed σ hinv).trans
    (MirrorTate.tate_H0_full_iff σ hinv).symm

end Topimatic.AliciaDirections
