/- Second Hand (cycle C, reception) and the return; edge served: A10 (soundness of a checked reading); part of the convergence of the boxes for the public prover.
Principal attachment: A10; location: Proof.
Used by the 33 anchors: none. -/
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_28_BoxBallSound

/-! # Polynomials whose coefficients depend continuously on the centre

The exact approximant of a panel is a polynomial in `v` whose coefficients are functions of
the centre `c` of the panel. The choice of the number of panels needs a bound of these
coefficients that is uniform in the centre, over the contour. A family of coefficient lists is
*continuous* (`PCont`) when it is, centre by centre, the list of the values of finitely many
continuous functions. This file proves that continuity is kept by the operations on polynomials
of the evaluator (`padd`, `pscale`, `pmul`), and that the coefficients of a continuous family
are bounded on a compact set (`PCont.bounded`).

No `sorry`, no `axiom`. -/

namespace Topimatic.PublicProver
open BoxCheck

/-- A family of coefficient lists whose entries are finitely many continuous functions. -/
def PCont (F : ℂ → List ℂ) : Prop :=
  ∃ fs : List (ℂ → ℂ), (∀ c, F c = fs.map (· c)) ∧ ∀ f ∈ fs, Continuous f

theorem PCont.congr {F G : ℂ → List ℂ} (h : PCont F) (e : ∀ c, G c = F c) : PCont G := by
  obtain ⟨fs, eF, hf⟩ := h
  exact ⟨fs, fun c => (e c).trans (eF c), hf⟩

theorem PCont.nil : PCont (fun _ => ([] : List ℂ)) :=
  ⟨[], fun _ => rfl, fun _ h => by simp at h⟩

theorem PCont.cons {f : ℂ → ℂ} {F : ℂ → List ℂ} (hf : Continuous f) (hF : PCont F) :
    PCont (fun c => f c :: F c) := by
  obtain ⟨fs, eF, hfs⟩ := hF
  refine ⟨f :: fs, fun c => by simp only [eF c, List.map_cons], fun g hg => ?_⟩
  rcases List.mem_cons.mp hg with rfl | hg
  · exact hf
  · exact hfs g hg

theorem pcont_map (fs : List (ℂ → ℂ)) (h : ∀ f ∈ fs, Continuous f) :
    PCont (fun c => fs.map (· c)) :=
  ⟨fs, fun _ => rfl, h⟩

private theorem padd_aux : ∀ (fs gs : List (ℂ → ℂ)), (∀ f ∈ fs, Continuous f) →
    (∀ g ∈ gs, Continuous g) → PCont (fun c => padd (fs.map (· c)) (gs.map (· c)))
  | [], gs, _, hg => (pcont_map gs hg).congr fun c => by simp [padd]
  | a :: fs, [], hf, _ => (pcont_map (a :: fs) hf).congr fun c => by simp [padd]
  | a :: fs, b :: gs, hf, hg => by
    have ih := padd_aux fs gs (fun f m => hf f (List.mem_cons_of_mem _ m))
      (fun g m => hg g (List.mem_cons_of_mem _ m))
    have h0 : Continuous (fun c => a c + b c) :=
      (hf a List.mem_cons_self).add (hg b List.mem_cons_self)
    exact (PCont.cons h0 ih).congr fun c => by simp [padd]

theorem PCont.padd {A B : ℂ → List ℂ} (hA : PCont A) (hB : PCont B) :
    PCont (fun c => padd (A c) (B c)) := by
  obtain ⟨fs, eA, hf⟩ := hA
  obtain ⟨gs, eB, hg⟩ := hB
  exact (padd_aux fs gs hf hg).congr fun c => by rw [eA c, eB c]

theorem PCont.pscale {a : ℂ → ℂ} {B : ℂ → List ℂ} (ha : Continuous a) (hB : PCont B) :
    PCont (fun c => pscale (a c) (B c)) := by
  obtain ⟨gs, eB, hg⟩ := hB
  refine ⟨gs.map fun g c => a c * g c, fun c => ?_, fun f hf => ?_⟩
  · simp only [eB c]
    unfold BoxCheck.pscale
    simp [List.map_map, Function.comp_def]
  · obtain ⟨g, hg', rfl⟩ := List.mem_map.mp hf
    exact ha.mul (hg g hg')

private theorem pmul_aux {B : ℂ → List ℂ} (hB : PCont B) :
    ∀ (fs : List (ℂ → ℂ)), (∀ f ∈ fs, Continuous f) →
      PCont (fun c => pmul (fs.map (· c)) (B c))
  | [], _ => PCont.nil.congr fun c => by simp [pmul]
  | a :: fs, hf => by
    have ih := pmul_aux hB fs fun f m => hf f (List.mem_cons_of_mem _ m)
    have h1 := PCont.pscale (hf a List.mem_cons_self) hB
    exact (h1.padd (PCont.cons (continuous_const : Continuous fun _ : ℂ => (0 : ℂ)) ih)).congr fun c => by simp [pmul]

theorem PCont.pmul {A B : ℂ → List ℂ} (hA : PCont A) (hB : PCont B) :
    PCont (fun c => pmul (A c) (B c)) := by
  obtain ⟨fs, eA, hf⟩ := hA
  exact (pmul_aux hB fs hf).congr fun c => by rw [eA c]

/-- **The coefficients of a continuous family are bounded on a compact set.** -/
theorem PCont.bounded {F : ℂ → List ℂ} (hF : PCont F) {S : Set ℂ} (hS : IsCompact S) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ c ∈ S, ∀ a ∈ F c, ‖a‖ ≤ B := by
  obtain ⟨fs, eF, hf⟩ := hF
  have key : ∀ (fs : List (ℂ → ℂ)), (∀ f ∈ fs, Continuous f) →
      ∃ B : ℝ, 0 ≤ B ∧ ∀ c ∈ S, ∀ f ∈ fs, ‖f c‖ ≤ B := by
    intro fs
    induction fs with
    | nil => intro _; exact ⟨0, le_rfl, fun _ _ _ h => by simp at h⟩
    | cons g gs ih =>
      intro hf
      obtain ⟨B, B0, hB⟩ := ih fun f m => hf f (List.mem_cons_of_mem _ m)
      obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn (hf g List.mem_cons_self).continuousOn
      refine ⟨max B C, le_max_of_le_left B0, fun c hc f hfm => ?_⟩
      rcases List.mem_cons.mp hfm with rfl | hfm
      · exact (hC c hc).trans (le_max_right _ _)
      · exact (hB c hc f hfm).trans (le_max_left _ _)
  obtain ⟨B, B0, hB⟩ := key fs hf
  refine ⟨B, B0, fun c hc a ha => ?_⟩
  rw [eF c] at ha
  obtain ⟨f, hfm, rfl⟩ := List.mem_map.mp ha
  exact hB c hc f hfm


end Topimatic.PublicProver
