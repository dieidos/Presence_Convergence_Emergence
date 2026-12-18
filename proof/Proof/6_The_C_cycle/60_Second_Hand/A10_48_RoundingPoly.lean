/- Second Hand (cycle C, reception) and the return; edge served: A10 (soundness of a checked reading); part of the convergence of the boxes for the public prover.
Principal attachment: A10; location: Proof.
Used by the 33 anchors: none. -/
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_46_Rounding
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_31_BoxHeads

/-! # The rounding vanishes: polynomials in balls

A polynomial of the evaluator is a list of complex balls, coefficient by coefficient. A family
of such lists is *tame* (`LTame`) when it is, index by index, the list of the values of finitely
many tame families of balls: the length does not depend on the index, and every coefficient is
tame. This file proves that tameness is kept by the operations on ball polynomials of
`A10_28_BoxBallSound`: `bpadd`, `bpscale`, `bpmul`, `bpshift`, `bpderiv`, and by the sum `csumB`
of the grouped heads; and that the bound `pabsUB` of a tame polynomial stays bounded.

No `sorry`, no `axiom`. -/

namespace Topimatic.PublicProver
open BoxCheck Filter

variable {ι : Type*} {l : Filter ι} {prec : ι → ℕ}

/-- A family of ball polynomials whose coefficients are finitely many tame families. -/
def LTame (l : Filter ι) (prec : ι → ℕ) (F : ι → List CBall) : Prop :=
  ∃ fs : List (ι → CBall), (∀ i, F i = fs.map (· i)) ∧ ∀ f ∈ fs, CTame l prec f

theorem LTame.congr {F G : ι → List CBall} (h : LTame l prec F) (e : ∀ i, G i = F i) :
    LTame l prec G := by
  obtain ⟨fs, eF, hf⟩ := h
  exact ⟨fs, fun i => (e i).trans (eF i), hf⟩

theorem LTame.nil : LTame l prec (fun _ => ([] : List CBall)) :=
  ⟨[], fun _ => rfl, fun _ h => by simp at h⟩

theorem LTame.cons {f : ι → CBall} {F : ι → List CBall} (hf : CTame l prec f)
    (hF : LTame l prec F) : LTame l prec (fun i => f i :: F i) := by
  obtain ⟨fs, eF, hfs⟩ := hF
  refine ⟨f :: fs, fun i => by simp only [eF i, List.map_cons], fun g hg => ?_⟩
  rcases List.mem_cons.mp hg with rfl | hg
  · exact hf
  · exact hfs g hg

/-- A tame list read as families. -/
theorem ltame_map (fs : List (ι → CBall)) (h : ∀ f ∈ fs, CTame l prec f) :
    LTame l prec (fun i => fs.map (· i)) :=
  ⟨fs, fun _ => rfl, h⟩

private theorem padd_aux : ∀ (fs gs : List (ι → CBall)), (∀ f ∈ fs, CTame l prec f) →
    (∀ g ∈ gs, CTame l prec g) →
    LTame l prec (fun i => bpadd (fs.map (· i)) (gs.map (· i)))
  | [], gs, _, hg => (ltame_map gs hg).congr fun i => by simp [bpadd]
  | a :: fs, [], hf, _ => (ltame_map (a :: fs) hf).congr fun i => by simp [bpadd]
  | a :: fs, b :: gs, hf, hg => by
    have ih := padd_aux fs gs (fun f m => hf f (List.mem_cons_of_mem _ m))
      (fun g m => hg g (List.mem_cons_of_mem _ m))
    have h0 : CTame l prec (fun i => cadd (a i) (b i)) :=
      (hf a List.mem_cons_self).add (hg b List.mem_cons_self)
    exact (LTame.cons h0 ih).congr fun i => by simp [bpadd]

theorem LTame.padd {A B : ι → List CBall} (hA : LTame l prec A) (hB : LTame l prec B) :
    LTame l prec (fun i => bpadd (A i) (B i)) := by
  obtain ⟨fs, eA, hf⟩ := hA
  obtain ⟨gs, eB, hg⟩ := hB
  exact (padd_aux fs gs hf hg).congr fun i => by rw [eA i, eB i]

theorem LTame.pscale (hp : Tendsto prec l atTop) {a : ι → CBall} {B : ι → List CBall}
    (ha : CTame l prec a) (hB : LTame l prec B) :
    LTame l prec (fun i => bpscale (prec i) (a i) (B i)) := by
  obtain ⟨gs, eB, hg⟩ := hB
  refine ⟨gs.map fun g i => cmul (prec i) (a i) (g i), fun i => ?_, fun f hf => ?_⟩
  · simp only [eB i]
    simp [bpscale, List.map_map, Function.comp_def]
  · obtain ⟨g, hg', rfl⟩ := List.mem_map.mp hf
    exact ha.mul hp (hg g hg')

private theorem pmul_aux (hp : Tendsto prec l atTop) {B : ι → List CBall}
    (hB : LTame l prec B) : ∀ (fs : List (ι → CBall)), (∀ f ∈ fs, CTame l prec f) →
    LTame l prec (fun i => bpmul (prec i) (fs.map (· i)) (B i))
  | [], _ => LTame.nil.congr fun i => by simp [bpmul]
  | a :: fs, hf => by
    have ih := pmul_aux hp hB fs fun f m => hf f (List.mem_cons_of_mem _ m)
    have h1 := LTame.pscale hp (hf a List.mem_cons_self) hB
    exact (h1.padd (LTame.cons (ctame_zero hp) ih)).congr fun i => by simp [bpmul]

theorem LTame.pmul (hp : Tendsto prec l atTop) {A B : ι → List CBall}
    (hA : LTame l prec A) (hB : LTame l prec B) :
    LTame l prec (fun i => bpmul (prec i) (A i) (B i)) := by
  obtain ⟨fs, eA, hf⟩ := hA
  exact (pmul_aux hp hB fs hf).congr fun i => by rw [eA i]

private theorem pshift_aux (hp : Tendsto prec l atTop) {C : ι → CBall} (hC : CTame l prec C) :
    ∀ (fs : List (ι → CBall)), (∀ f ∈ fs, CTame l prec f) →
    LTame l prec (fun i => bpshift (prec i) (C i) (fs.map (· i)))
  | [], _ => LTame.nil.congr fun i => by simp [bpshift]
  | a :: fs, hf => by
    have ih := pshift_aux hp hC fs fun f m => hf f (List.mem_cons_of_mem _ m)
    have hlin : LTame l prec (fun i => [C i, oneC (prec i)]) :=
      LTame.cons hC (LTame.cons (ctame_one hp) LTame.nil)
    have h1 : LTame l prec (fun i => [a i]) := LTame.cons (hf a List.mem_cons_self) LTame.nil
    exact (h1.padd (hlin.pmul hp ih)).congr fun i => by simp [bpshift]

theorem LTame.pshift (hp : Tendsto prec l atTop) {C : ι → CBall} {A : ι → List CBall}
    (hC : CTame l prec C) (hA : LTame l prec A) :
    LTame l prec (fun i => bpshift (prec i) (C i) (A i)) := by
  obtain ⟨fs, eA, hf⟩ := hA
  exact (pshift_aux hp hC fs hf).congr fun i => by rw [eA i]

private theorem pderiv_aux (hp : Tendsto prec l atTop) :
    ∀ (fs : List (ι → CBall)), (∀ f ∈ fs, CTame l prec f) →
    LTame l prec (fun i => bpderiv (fs.map (· i)))
  | [], _ => LTame.nil.congr fun i => by simp [bpderiv]
  | a :: fs, hf => by
    have hfs : ∀ f ∈ fs, CTame l prec f := fun f m => hf f (List.mem_cons_of_mem _ m)
    have ih := pderiv_aux hp fs hfs
    exact ((ltame_map fs hfs).padd (LTame.cons (ctame_zero hp) ih)).congr fun i => by
      simp [bpderiv]

theorem LTame.pderiv (hp : Tendsto prec l atTop) {A : ι → List CBall} (hA : LTame l prec A) :
    LTame l prec (fun i => bpderiv (A i)) := by
  obtain ⟨fs, eA, hf⟩ := hA
  exact (pderiv_aux hp fs hf).congr fun i => by rw [eA i]

/-- The sum of a tame list of balls is tame. -/
theorem LTame.csum (hp : Tendsto prec l atTop) {A : ι → List CBall} (hA : LTame l prec A) :
    CTame l prec (fun i => csumB (A i)) := by
  obtain ⟨fs, eA, hf⟩ := hA
  have key : ∀ (fs : List (ι → CBall)), (∀ f ∈ fs, CTame l prec f) →
      CTame l prec (fun i => csumB (fs.map (· i))) := by
    intro fs
    induction fs with
    | nil => intro _; simpa [csumB] using ctame_zero (l := l) hp
    | cons a fs ih =>
      intro hf
      have := (hf a List.mem_cons_self).add (ih fun f m => hf f (List.mem_cons_of_mem _ m))
      simpa [csumB] using this
  have e : (fun i => csumB (A i)) = fun i => csumB (fs.map (· i)) := by
    funext i; rw [eA i]
  rw [e]
  exact key fs hf

/-! ## The bound of a polynomial stays bounded -/

theorem bdd_const (c : ℝ) : Bdd l prec (fun _ => c) := by
  refine ⟨max c 0, le_max_right _ _, .of_forall fun i => ?_⟩
  have q : (1 : ℝ) ≤ 2 ^ prec i := one_le_pow₀ (by norm_num)
  have h0 : (0 : ℝ) ≤ max c 0 := le_max_right _ _
  have h1 : c ≤ max c 0 := le_max_left _ _
  have := mul_le_mul_of_nonneg_left q h0
  linarith

theorem CTame.cnormUB_bdd {f : ι → CBall} (hf : CTame l prec f) :
    Bdd l prec (fun i => (cnormUB (f i) : ℝ)) := by
  refine (((hf.1.mag.add hf.1.rad.bdd).add (hf.2.mag.add hf.2.rad.bdd))).mono (.of_forall fun i => ?_)
  simp only [cnormUB]
  push_cast
  exact le_rfl

/-- The Horner bound `pabsUB` of a tame polynomial, on a disc of bounded radius, stays bounded. -/
theorem LTame.pabsUB_bdd {A : ι → List CBall} (hA : LTame l prec A) {δ : ι → ℕ}
    (hδ : Bdd l prec (fun i => (δ i : ℝ))) :
    Bdd l prec (fun i => (pabsUB (prec i) (δ i) (A i) : ℝ)) := by
  obtain ⟨fs, eA, hf⟩ := hA
  have key : ∀ (fs : List (ι → CBall)), (∀ f ∈ fs, CTame l prec f) →
      Bdd l prec (fun i => (pabsUB (prec i) (δ i) (fs.map (· i)) : ℝ)) := by
    intro fs
    induction fs with
    | nil =>
      intro _
      exact (bdd_const 0).mono (.of_forall fun i => by simp [pabsUB])
    | cons a fs ih =>
      intro hf
      have h1 := (hf a List.mem_cons_self).cnormUB_bdd
      have h2 := hδ.mul_div (ih fun f m => hf f (List.mem_cons_of_mem _ m))
        fun _ => Nat.cast_nonneg _
      refine ((h1.add h2).add (bdd_const 1)).mono (.of_forall fun i => ?_)
      have := Nat.cast_div_le (α := ℝ) (m := δ i * pabsUB (prec i) (δ i) (fs.map (· i)))
        (n := 2 ^ prec i)
      simp only [List.map_cons, pabsUB]
      push_cast at this ⊢
      linarith
  have e : (fun i => (pabsUB (prec i) (δ i) (A i) : ℝ)) =
      fun i => (pabsUB (prec i) (δ i) (fs.map (· i)) : ℝ) := by
    funext i; rw [eA i]
  rw [e]
  exact key fs hf


end Topimatic.PublicProver
