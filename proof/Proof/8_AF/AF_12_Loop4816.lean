/- Principal attachment: AF; location: Proof.
Used by the 33 anchors: none. Proved in full (no `sorry`, no new axiom); not imported by the 33 anchors, so outside their closure; cited by the article.
Role: support of AF, attached to its link of the schema path; not a proved step of the path. -/
import Proof.«1_Framework».T01_01_Foundation
import Proof.«8_AF».AF_10_Mirror
import Proof.«1_Framework».T01_10_Equivalences
import Proof.«2_Emergence».T16_03_CertifiedBounds
import Proof.«2_Emergence».T16_05_VariableNotch
import Proof.«2_Emergence».T16_06_HalfNotchCriteria
import Proof.«1_Framework».T01_09_ZetaFormulaTransfer
import Proof.«8_AF».AF_11_AdmissibleWidth

/-! The inner loop 4-8-16. Starting point, in the author's words: "to prove one of the right-hand sides
of the eighteen forms, one must show the inner loop of the triangulated points, closed on
itself: 4-8-16."

Reading confirmed by the author: the points are the vertices T4, T8 and T16 of
the diagram of the article, with the right-hand sides of their forms in
`Proof/8_AF/AF_18_EighteenForms.lean`:
* T4 · the Hand closed at every notch below ½, on the whole line (`M4`);
* T8 · `Ĥ⁰` full on every finite stable set (`M8`);
* T16 · `Λ_R = 0` (`M16`).

Part one: the triangle. Its three sides are proved as direct implications between right-hand
sides, each by exactly one of the three operations:
* 4 → 8 by Convergence (Theorem R, `pure_of_k_nonneg`), then the mirror reading;
* 8 → 16 by Presence (each zero on the line weighs positively, `k_nonneg_of_pure`);
* 16 → 4 by Emergence (propagation to large widths, Lemma H, `propagation`).
The loop is therefore closed. It proves no vertex: a loop of implications transmits the false
as well as the true.

Part two: the loop as a round. A round taking notch δ to notch δ/2, or admissible width S to S/2,
would start from what is proved (notch ½; width `Sadm`) and give every notch. The existence of
such a round is equivalent to RH. It is not proved. -/

noncomputable section

open Topimatic

namespace Topimatic.Loop4816

variable {ι : Type*}

/-! ## The three vertices: the right-hand sides of the forms T4, T8 and T16 -/

/-- **T4.** The Hand closed at every notch below ½, at every center (`H = 0`). Right-hand side of
`EighteenForms.T4`. -/
def M4 (γ : ι → ℂ) (S₀ : ℝ → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → HandClosedAt γ S₀ 0 δ

open Classical in
/-- **T8.** `Ĥ⁰` full on every finite set stable under the mirror. Right-hand side of
`EighteenForms.T8`. -/
def M8 (Z : Spectrum ι) : Prop :=
  ∀ (F : Finset ι) (hF : ∀ i ∈ F, MirrorTate.mirrorInv Z i ∈ F),
    Nat.card (MirrorTate.H0 (MirrorTate.mirOn Z F hF)) = 2 ^ Nat.card F

/-- **T16.** The constant `Λ_R` vanishes. Right-hand side of `EighteenForms.T16`. -/
def M16 (γ : ι → ℂ) : Prop := LambdaR γ = 0

/-! ## The common passage: Implication III, `k_S(c) ≥ 0` everywhere -/

/-- T4 gives Implication III, with no property of the spectrum: for given `S` and `c`, a small
enough notch covers width `S` at center `c`. -/
theorem implIII_of_M4 {γ : ι → ℂ} {S₀ : ℝ → ℝ} (hS₀ : ∀ c, 0 < S₀ c) (h : M4 γ S₀) :
    ImplicationIII γ := by
  intro S hS c
  have ha : 0 < S₀ |c| := hS₀ |c|
  have h2a : 0 < 2 * S₀ |c| := by linarith
  set δ : ℝ := min (1 / 4) (S / (2 * S₀ |c|)) with hδ
  have hδpos : 0 < δ := lt_min (by norm_num) (div_pos hS h2a)
  have hδhalf : δ < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hδS : 2 * δ * S₀ |c| ≤ S := by
    have h1 : δ ≤ S / (2 * S₀ |c|) := min_le_right _ _
    have h2 : δ * (2 * S₀ |c|) ≤ S := (le_div_iff₀ h2a).mp h1
    calc 2 * δ * S₀ |c| = δ * (2 * S₀ |c|) := by ring
      _ ≤ S := h2
  have hc := h δ hδpos hδhalf
  unfold HandClosedAt PincerAt at hc
  exact hc c (abs_nonneg c) S hδS

/-- Implication III gives T4, with no property of the spectrum. -/
theorem M4_of_implIII {γ : ι → ℂ} {S₀ : ℝ → ℝ} (hS₀ : ∀ c, 0 < S₀ c) (h : ImplicationIII γ) :
    M4 γ S₀ := by
  intro δ hδ _
  unfold HandClosedAt PincerAt
  intro c _ S hS
  have hpos : 0 < 2 * δ * S₀ |c| := mul_pos (mul_pos two_pos hδ) (hS₀ |c|)
  exact h S (lt_of_lt_of_le hpos hS) c

/-- Implication III gives T16, with no property of the spectrum. -/
theorem M16_of_implIII {γ : ι → ℂ} (h : ImplicationIII γ) : M16 γ := by
  unfold M16
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    have := EmergenceBound.lambdaR_le (γ := γ) (S := ε) hε (h ε hε)
    linarith
  · exact Real.sInf_nonneg fun _ hx => hx.1.le

/-- **Emergence.** T16 gives Implication III. The spectrum is needed here, but no hypothesis on
the position of the zeros: an admissible width exists (`admissible_nonempty`), and positivity
rises to large widths (`propagation`, Lemma H). -/
theorem implIII_of_M16 (Z : Spectrum ι) (h : M16 Z.γ) : ImplicationIII Z.γ := by
  intro S hS c
  have hlt : sInf {S : ℝ | 0 < S ∧ ∀ c, 0 ≤ k Z.γ S c} < S := by
    have e : LambdaR Z.γ = sInf {S : ℝ | 0 < S ∧ ∀ c, 0 ≤ k Z.γ S c} := rfl
    rw [← e, show LambdaR Z.γ = 0 from h]
    exact hS
  obtain ⟨a, ha, haS⟩ := exists_lt_of_csInf_lt (AdmissibleWidth.admissible_nonempty Z) hlt
  exact propagation Z a S ha.1 haS ha.2 c

open Classical in
/-- **The mirror.** T8 reads purity: `Ĥ⁰` is full exactly when the mirror fixes every zero, that
is, when every zero is on the line. Same proof as `MirrorTate.rh_iff_tate_full`, without the
detour through the Mathlib definition. -/
theorem M8_iff_pure (Z : Spectrum ι) : M8 Z ↔ Pure Z.γ := by
  unfold M8
  constructor
  · intro h i
    have hF : ∀ j ∈ ({i, MirrorTate.mirrorInv Z i} : Finset ι),
        MirrorTate.mirrorInv Z j ∈ ({i, MirrorTate.mirrorInv Z i} : Finset ι) := by
      intro j hj
      rw [Finset.mem_insert, Finset.mem_singleton] at hj
      rw [Finset.mem_insert, Finset.mem_singleton]
      rcases hj with hj | hj
      · right; rw [hj]
      · left; rw [hj, MirrorTate.mirrorInv_inv]
    have hfull := (MirrorTate.tate_H0_full_iff _ (MirrorTate.mirOn_inv Z _ hF)).mp (h _ hF)
    have := congrArg Subtype.val (hfull ⟨i, Finset.mem_insert_self _ _⟩)
    exact (MirrorTate.mirrorInv_fixed_iff Z i).mp this
  · intro h F hF
    rw [MirrorTate.tate_H0_full_iff _ (MirrorTate.mirOn_inv Z F hF)]
    intro i
    exact Subtype.ext ((MirrorTate.mirrorInv_fixed_iff Z i.1).mpr (h i.1))

/-! ## The three sides of the triangle -/

/-- **Side 4 → 8, by Convergence.** The Hand closed below ½ gives `k_S(c) ≥ 0` everywhere;
Theorem R (a deviation has a negative witness) gives purity; the mirror reads it in `Ĥ⁰`. -/
theorem side_4_8 (Z : Spectrum ι) {S₀ : ℝ → ℝ} (hS₀ : ∀ c, 0 < S₀ c) (h : M4 Z.γ S₀) : M8 Z :=
  (M8_iff_pure Z).mpr (pure_of_k_nonneg Z (implIII_of_M4 hS₀ h))

/-- **Side 8 → 16, by Presence.** `Ĥ⁰` full gives purity; each zero on the line then weighs
positively in each translate; every width is admissible and `Λ_R = 0`. -/
theorem side_8_16 (Z : Spectrum ι) (h : M8 Z) : M16 Z.γ :=
  M16_of_implIII fun S _ c => k_nonneg_of_pure Z.γ ((M8_iff_pure Z).mp h) S c

/-- **Side 16 → 4, by Emergence.** `Λ_R = 0` and propagation give every width; the Hand is then
closed at every notch. -/
theorem side_16_4 (Z : Spectrum ι) {S₀ : ℝ → ℝ} (hS₀ : ∀ c, 0 < S₀ c) (h : M16 Z.γ) :
    M4 Z.γ S₀ :=
  M4_of_implIII hS₀ (implIII_of_M16 Z h)


/-- The three vertices are equivalent to one another through the triangle alone, without going
through the Mathlib definition `RiemannHypothesis`. -/
theorem triangle (Z : Spectrum ι) {S₀ : ℝ → ℝ} (hS₀ : ∀ c, 0 < S₀ c) :
    (M4 Z.γ S₀ ↔ M8 Z) ∧ (M8 Z ↔ M16 Z.γ) ∧ (M16 Z.γ ↔ M4 Z.γ S₀) :=
  ⟨⟨side_4_8 Z hS₀, fun h => side_16_4 Z hS₀ (side_8_16 Z h)⟩,
    ⟨side_8_16 Z, fun h => side_4_8 Z hS₀ (side_16_4 Z hS₀ h)⟩,
    ⟨side_16_4 Z hS₀, fun h => side_8_16 Z (side_4_8 Z hS₀ h)⟩⟩


/-- Each vertex is equivalent to RH (reminder: these are the forms T4, T8, T16). -/
theorem vertices_iff_RH (Z : Spectrum ι) {S₀ : ℝ → ℝ} (hS₀ : ∀ c, 0 < S₀ c) :
    (RiemannHypothesis ↔ M4 Z.γ S₀) ∧ (RiemannHypothesis ↔ M8 Z) ∧
      (RiemannHypothesis ↔ M16 Z.γ) := by
  have h8 : RiemannHypothesis ↔ M8 Z := ⟨fun h => (M8_iff_pure Z).mpr (pure_of_RH Z h),
    fun h => RH_of_pure Z ((M8_iff_pure Z).mp h)⟩
  exact ⟨h8.trans (triangle Z hS₀).1.symm, h8, h8.trans (triangle Z hS₀).2.1⟩


/-! ## The loop as a round: from notch δ to notch δ/2 -/






/-! ## The loop as a round: from width S to width S/2 (T16 side) -/






/-! ## The contracting round, in the sense of topimatic geometry

Topimatic geometry states Convergence as a contraction of the defect,
`δ(F_{k+1}) ≤ λ·δ(F_k)` with `0 < λ < 1`, and Emergence as the fixed point reached. Read on widths
(reading to be confirmed): the defect is the admissible width, and the round multiplies it by `λ`.
The widening round (`λ ≥ 1`) is proved: it is Emergence. The narrowing round (`λ < 1`) is
equivalent to RH, whatever `λ`. -/





end Topimatic.Loop4816

