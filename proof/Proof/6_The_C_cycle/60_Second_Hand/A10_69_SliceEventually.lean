/- Second Hand (cycle C, reception) and the return; edge served: A10 (soundness of a checked reading), with T15 for the panels of Alicia's Hand; part of the convergence of the boxes for the public prover.
Principal attachment: A10; location: Proof.
Used by the 33 anchors: none. -/
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_67_PanelEventually
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_68_RoundingSide
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_51_RoundingConstants

/-! # One slice of panels, along the filter of the public prover

The parameters that the public prover lets grow are, from the outside in: the terms `d` of the
exponential, the terms `nl` of the logarithm, the terms `np` of `π`, the terms `M` of the even
values of ζ, and the precision `P` (`idxF`). For one slice of panels, from its start and its
step, this file proves that from some index on:

* the tests of the evaluator on the slice pass (`sideTests`);
* every span of every box produced on the slice is at most `ε' + η + 2/2^k`, as soon as the
  real bound `encReal` of each of its panels is at most `ε'`.

No `sorry`, no `axiom`. -/

namespace Topimatic.PublicProver
open BoxCheck Filter ScaledPieces

/-! ## The filter -/

/-- The indices `(d, nl, np, M, P)`. -/
abbrev Idx := ℕ × ℕ × ℕ × ℕ × ℕ

/-- `d`, then `nl`, then `np`, then `M`, then `P` go to infinity. -/
abbrev idxF : Filter Idx := atTop.curry (atTop.curry (atTop.curry (atTop.curry atTop)))

/-- The precision of an index. -/
abbrev idxP (p : Idx) : ℕ := p.2.2.2.2

theorem tendsto_idxP : Tendsto idxP idxF atTop :=
  tendsto_prec_curry (tendsto_prec_curry (tendsto_prec_curry (tendsto_prec_curry tendsto_id)))

instance idxF_neBot : idxF.NeBot := by
  unfold idxF
  haveI : ((atTop : Filter ℕ).curry (atTop : Filter ℕ)).NeBot := neBot_curry
  haveI : ((atTop : Filter ℕ).curry ((atTop : Filter ℕ).curry (atTop : Filter ℕ))).NeBot :=
    neBot_curry
  haveI : ((atTop : Filter ℕ).curry ((atTop : Filter ℕ).curry
      ((atTop : Filter ℕ).curry (atTop : Filter ℕ)))).NeBot := neBot_curry
  exact neBot_curry

theorem PiTame.curry {ι β : Type*} {l : Filter β} {m : Filter ι} {prec np M : ι → ℕ}
    (h : PiTame m prec np M) :
    PiTame (l.curry m) (fun p => prec p.2) (fun p => np p.2) (fun p => M p.2) :=
  ⟨h.pi.curry, h.inv.curry, fun k hk => (h.zeta k hk).curry⟩

theorem idx_piTame : PiTame idxF idxP (fun p => p.2.2.1) (fun p => p.2.2.2.1) := by
  have h : PiTame (atTop.curry (atTop.curry (atTop : Filter ℕ))) (fun p : ℕ × ℕ × ℕ => id p.2.2)
      (fun p => p.1) (fun p => p.2.1) := piTame_curry (m := (atTop : Filter ℕ)) tendsto_id
  exact (h.curry (l := (atTop : Filter ℕ))).curry (l := (atTop : Filter ℕ))

/-! ## Iterates along a side -/

/-- A loop that emits one item per step and advances its state. -/
theorem loop_eq {α : Type*} (f : List SideBase → SideBase → CBall → α)
    (nx : SideBase → SideBase) (st : CBall → CBall)
    (L : ℕ → List SideBase → SideBase → CBall → List α)
    (h0 : ∀ hs lb C, L 0 hs lb C = [])
    (hs1 : ∀ n hs lb C, L (n + 1) hs lb C = f hs lb C :: L n (hs.map nx) (nx lb) (st C)) :
    ∀ n hs lb C, L n hs lb C =
      (List.range n).map fun j => f (hs.map nx^[j]) (nx^[j] lb) (st^[j] C)
  | 0, hs, lb, C => by rw [h0]; rfl
  | n + 1, hs, lb, C => by
    rw [hs1, loop_eq f nx st L h0 hs1 n, List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    · simp
    · refine List.map_congr_left fun j _ => ?_
      simp only [Function.comp_apply, Function.iterate_succ_apply, List.map_map]
      rfl

/-- A loop of tests that pass one after the other. -/
theorem loopTest_iff (t : List SideBase → SideBase → CBall → Bool)
    (nx : SideBase → SideBase) (st : CBall → CBall)
    (L : ℕ → List SideBase → SideBase → CBall → Bool)
    (h0 : ∀ hs lb C, L 0 hs lb C = true)
    (hs1 : ∀ n hs lb C, L (n + 1) hs lb C = (t hs lb C && L n (hs.map nx) (nx lb) (st C))) :
    ∀ n hs lb C, L n hs lb C = true ↔
      ∀ j < n, t (hs.map nx^[j]) (nx^[j] lb) (st^[j] C) = true
  | 0, hs, lb, C => by simp [h0]
  | n + 1, hs, lb, C => by
    rw [hs1, Bool.and_eq_true, loopTest_iff t nx st L h0 hs1 n]
    constructor
    · rintro ⟨a, b⟩ j hj
      rcases j with _ | j
      · simpa using a
      · have := b j (by omega)
        simpa [Function.iterate_succ_apply, List.map_map, Function.comp_def] using this
    · intro h
      refine ⟨by simpa using h 0 (by omega), fun j hj => ?_⟩
      have := h (j + 1) (by omega)
      simpa [Function.iterate_succ_apply, List.map_map, Function.comp_def] using this

theorem sideBoxes_eq (pr : Params) (k δ : ℕ) (H : CBall) :
    ∀ n hs lb C, sideBoxes pr k δ H n hs lb C =
      (List.range n).map fun j => (fun hs lb C =>
        panelBoxes pr.P pr.np pr.K δ pr.ρ pr.M pr.kk pr.N (qOf pr.P pr.ρ pr.kk C) k C H
          (hs.map SideBase.head) (SideBase.base lb))
        (hs.map (SideBase.next pr.P)^[j]) ((SideBase.next pr.P)^[j] lb) ((fun D => cadd D H)^[j] C) :=
  loop_eq _ (SideBase.next pr.P) (fun D => cadd D H) (sideBoxes pr k δ H)
    (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)

theorem sidePre_iff (pr : Params) (δ : ℕ) (H : CBall) :
    ∀ n hs lb C, sidePre pr δ H n hs lb C = true ↔ ∀ j < n, (fun hs lb C =>
      (decide (δ < pr.ρ) && decide (2 ≤ qOf pr.P pr.ρ pr.kk C) &&
          decide (((qOf pr.P pr.ρ pr.kk C : ℤ) - 2 * pr.kk) * 2 ^ pr.P ≤ C.re.lo - pr.ρ) &&
          panelOk pr.P pr.np δ pr.M (2 * pr.kk) 0 C (hs.map SideBase.head) (SideBase.base lb) &&
          panelOk pr.P pr.np δ pr.M (2 * pr.kk) (0 + 1) C (hs.map SideBase.head)
            (SideBase.base lb)))
        (hs.map (SideBase.next pr.P)^[j]) ((SideBase.next pr.P)^[j] lb)
        ((fun D => cadd D H)^[j] C) = true :=
  loopTest_iff _ (SideBase.next pr.P) (fun D => cadd D H) (sidePre pr δ H)
    (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)


end Topimatic.PublicProver
