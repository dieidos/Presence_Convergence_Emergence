/- Second Hand (cycle C, reception) and the return; edge served: A10 (soundness of a checked reading), with T15 for the panels of Alicia's Hand; part of the convergence of the boxes for the public prover.
Principal attachment: A10; location: Proof.
Used by the 33 anchors: none. -/
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_48_RoundingPoly
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_34_BoxSide

/-! # The rounding vanishes: the grouped heads of a panel

The heads of a panel are the terms `n^(-s)`, `n < N`, grouped by the evaluator: each base
carries a ball of `n^(-c)`, a ball of `log n` and the balls of the coefficients
`(-log n)^j / j!`. A family of such data is tame (`HeadTame`) when each of its balls is. This
file proves that the ball polynomial of the grouped heads (`headApproxB`), value and derivatives
of order at most two, is then tame: its coefficients have a vanishing radius.

No `sorry`, no `axiom`. -/

namespace Topimatic.PublicProver
open BoxCheck Filter

variable {ι : Type*} {l : Filter ι} {prec : ι → ℕ}

/-- A family of lists of real balls whose entries are finitely many tame families. -/
def BTame (l : Filter ι) (prec : ι → ℕ) (E : ι → List Ball) : Prop :=
  ∃ es : List (ι → Ball), (∀ i, E i = es.map (· i)) ∧ ∀ e ∈ es, Tame l prec e

/-- An entry of a tame list of real balls, read with a default, is tame. -/
theorem BTame.getD (hp : Tendsto prec l atTop) {E : ι → List Ball} (hE : BTame l prec E)
    (j : ℕ) : Tame l prec (fun i => (E i).getD j zeroB) := by
  obtain ⟨es, eE, he⟩ := hE
  rcases h : es[j]? with _ | e
  · have e0 : (fun i => (E i).getD j zeroB) = fun _ => zeroB := by
      funext i
      rw [eE i]
      simp [List.getD_eq_getElem?_getD, List.getElem?_map, h]
    rw [e0]
    exact tame_zeroB hp
  · have e1 : (fun i => (E i).getD j zeroB) = e := by
      funext i
      rw [eE i]
      simp [List.getD_eq_getElem?_getD, List.getElem?_map, h]
    rw [e1]
    exact he e (List.mem_of_getElem? h)

/-- The data of one head, as a family: all its balls are tame. -/
structure HeadTame (l : Filter ι) (prec : ι → ℕ) (h : ι → HeadB) : Prop where
  Z : CTame l prec (fun i => (h i).Z)
  L : Tame l prec (fun i => (h i).L)
  E : BTame l prec (fun i => (h i).E)

theorem HeadTame.Zi (hp : Tendsto prec l atTop) {h : ι → HeadB} (hh : HeadTame l prec h)
    (k : ℕ) : CTame l prec (fun i => (h i).Zi (prec i) k) := by
  rcases k with _ | _ | k
  · exact hh.Z
  · exact hh.Z.scale hp hh.L
  · exact (hh.Z.scale hp hh.L).scale hp hh.L

/-- A family of lists of heads whose entries are finitely many tame families. -/
def HsTame (l : Filter ι) (prec : ι → ℕ) (H : ι → List HeadB) : Prop :=
  ∃ hs : List (ι → HeadB), (∀ i, H i = hs.map (· i)) ∧ ∀ h ∈ hs, HeadTame l prec h

/-- The grouped coefficients of the heads are tame. -/
theorem UcoefB_tame (hp : Tendsto prec l atTop) {H : ι → List HeadB} (hH : HsTame l prec H)
    (K k : ℕ) : LTame l prec (fun i => UcoefB (prec i) K k (H i)) := by
  obtain ⟨hs, eH, hh⟩ := hH
  refine ⟨(List.range K).map fun j i =>
      csumB ((H i).map fun h => cscale (prec i) (h.Zi (prec i) k) (h.E.getD j zeroB)),
    fun i => by simp [UcoefB, List.map_map, Function.comp_def], fun f hf => ?_⟩
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hf
  refine LTame.csum hp ⟨hs.map fun h i =>
      cscale (prec i) ((h i).Zi (prec i) k) ((h i).E.getD j zeroB),
    fun i => by simp [eH i, List.map_map, Function.comp_def], fun g hg => ?_⟩
  obtain ⟨h, hh', rfl⟩ := List.mem_map.mp hg
  exact ((hh h hh').Zi hp k).scale hp ((hh h hh').E.getD hp j)

/-- The coefficients in `v` of `(c + v) - 1`, in balls, are tame. -/
theorem sMinusOneAt_tame (hp : Tendsto prec l atTop) {C : ι → CBall} (hC : CTame l prec C) :
    LTame l prec (fun i => sMinusOneAt (prec i) (C i)) :=
  (LTame.cons (hC.add (ctame_one hp).neg) (LTame.cons (ctame_one hp) LTame.nil)).congr
    fun _ => rfl

/-- **The ball polynomial of the grouped heads is tame**, for the value and the derivatives. -/
theorem headApproxB_tame (hp : Tendsto prec l atTop) {C : ι → CBall} (hC : CTame l prec C)
    {H : ι → List HeadB} (hH : HsTame l prec H) (K k : ℕ) :
    LTame l prec (fun i => headApproxB (prec i) K (C i) (H i) k) := by
  have s := sMinusOneAt_tame hp hC
  have two : CTame l prec (fun i => (⟨⟨false, 2 * 2 ^ prec i, 0⟩, zeroB⟩ : CBall)) :=
    CTame.ofReal hp (tame_natCast hp 2)
  rcases k with _ | _ | k
  · exact (s.pmul hp (UcoefB_tame hp hH K 0)).congr fun _ => rfl
  · exact ((UcoefB_tame hp hH K 0).padd
      (LTame.pscale hp (ctame_one hp).neg (s.pmul hp (UcoefB_tame hp hH K 1)))).congr
      fun _ => rfl
  · exact ((LTame.pscale hp two.neg (UcoefB_tame hp hH K 1)).padd
      (s.pmul hp (UcoefB_tame hp hH K 2))).congr fun _ => rfl

/-- The coefficients `(-ℓ)^j / j!` of one base, computed by `expB`, are tame. -/
theorem expB_tame (hp : Tendsto prec l atTop) {L : ι → Ball} (hL : Tame l prec L) :
    ∀ (n j : ℕ) {t : ι → Ball}, Tame l prec t →
      BTame l prec (fun i => expB (prec i) (L i) j n (t i))
  | 0, _, _, _ => ⟨[], fun _ => rfl, fun _ h => by simp at h⟩
  | n + 1, j, t, ht => by
    obtain ⟨es, e, h⟩ := expB_tame hp hL n (j + 1) ((ht.mul hp hL.neg).divNat hp (j + 1))
    refine ⟨t :: es, fun i => ?_, fun g hg => ?_⟩
    · have := e i
      simp only [expB, List.map_cons] at this ⊢
      rw [this]
    · rcases List.mem_cons.mp hg with rfl | hg
      · exact ht
      · exact h g hg


end Topimatic.PublicProver
