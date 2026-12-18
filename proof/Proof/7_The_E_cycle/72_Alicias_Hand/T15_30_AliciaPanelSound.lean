/- T15. Turn the regularized ζ and derivative enclosures on each recorded
panel into zero-free boundary and normalized winding bounds.
Principal attachment: T15; location: Proof. -/
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_25_AliciaContourPanels
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_29_AliciaPanelQuotient

noncomputable section

namespace Topimatic.AliciaContourPanels
open AliciaContourPiece Complex

/-- The remaining analytic input. Each closed panel is checked at every
point, for the function as well as for its complex derivative. -/
def Sampled (p : Panel) (g : Segment) : Prop :=
  ∀ t ∈ Set.Icc (0:ℝ) 1, p.value.contains (regularized (g.point t)) ∧
    p.derivative.contains (deriv regularized (g.point t))

private theorem nozero_parts {ps : List Panel} {gs : List Segment}
    (h : List.Forall₂ Sampled ps gs)
    (sep : ∀ p ∈ ps, p.value.excludesZero = true) :
    ∀ g ∈ gs, ∀ t ∈ Set.Icc (0:ℝ) 1, regularized (g.point t) ≠ 0 := by
  induction h with
  | nil => simp
  | @cons p g ps gs head _ ih =>
    intro s hs t ht
    rcases List.mem_cons.mp hs with rfl | hs
    · exact Box.ne_zero_of_contains (sep p (by simp)) (head t ht).1
    · exact ih (fun q hq => sep q (List.mem_cons_of_mem _ hq)) _ hs t ht

private theorem integrated_bound {p : Panel} {flow : Flow} {g : Segment} {s : Span}
    (sample : Sampled p g) (sep : p.value.excludesZero = true)
    (direction : flow.complex = g.dz) (cert : qBound p flow = some s) :
    s.contains (g.integral normalized).re := by
  have nz (t : ℝ) (ht : t ∈ Set.Icc 0 1) := Box.ne_zero_of_contains sep (sample t ht).1
  have contained (t : ℝ) (ht : t ∈ Set.Icc 0 1) :
      s.contains (panelValue g.start g.dz t).re := by
    obtain ⟨hz,hw⟩ := sample t ht
    simpa [direction, panelValue, Segment.point, logDeriv] using qBound_sound cert hz hw
  have h := panel_integral_real nz contained
  simpa [Span.contains, Segment.integral, normalized, panelValue, Segment.point, mul_div_assoc] using h

private theorem ordered_bounds {ps : List Panel} {gs : List Segment} {fs : List Flow}
    (samples : List.Forall₂ Sampled ps gs)
    (sep : ∀ p ∈ ps, p.value.excludesZero = true)
    (directions : fs.map Flow.complex = gs.map Segment.dz) :
    List.Forall₂ (fun (pf : Panel × Flow) x => ∀ s, qBound pf.1 pf.2 = some s → s.contains x)
      (ps.zip fs) (gs.map (fun g => (g.integral normalized).re)) := by
  induction samples generalizing fs with
  | nil => simp
  | @cons p g ps gs sample _ ih =>
    cases fs with
    | nil => simp at directions
    | cons f fs =>
      simp only [List.map_cons, List.cons.injEq] at directions
      refine List.Forall₂.cons (fun s hs => integrated_bound sample (sep _ (by simp)) directions.1 hs) ?_
      exact ih (fun q hq => sep _ (List.mem_cons_of_mem _ hq)) directions.2

/-- Offsets read from the four groups of the exact dyadic record agree
with the directed geometric displacements. The upper height is rational. -/
theorem flows_match (top : ℚ) (n : ℕ) :
    (flows top n).map Flow.complex =
      (contourParts (⟨3/8,20⟩ : ℂ) (⟨5/8,top⟩ : ℂ) n).map Segment.dz := by
  rw [contourParts_dz]
  simp only [flows, List.map_append, List.map_replicate]
  have conv (x y : ℚ) : (AliciaContourPiece.Flow.mk x y).complex = (x:ℂ) + (y:ℂ)*I := by
    apply Complex.ext <;> simp [AliciaContourPiece.Flow.complex]
  have horiz : (AliciaContourPiece.Flow.mk (1 / (4*(n:ℚ))) 0).complex = (↑((5:ℝ)/8-3/8) : ℂ)/n := by
    rw [conv]
    push_cast
    simp [div_eq_mul_inv, mul_inv_rev]; ring
  have vert : (AliciaContourPiece.Flow.mk 0 ((top-20)/n)).complex = (↑((top:ℝ)-20):ℂ)*I/n := by
    rw [conv]
    push_cast
    simp [div_eq_mul_inv]; ring
  have horiz' : (AliciaContourPiece.Flow.mk (-(1 / (4*(n:ℚ)))) 0).complex = (↑((3:ℝ)/8-5/8) : ℂ)/n := by
    rw [conv]
    push_cast
    simp [div_eq_mul_inv, mul_inv_rev]; ring
  have vert' : (AliciaContourPiece.Flow.mk 0 (-((top-20)/n))).complex = (↑(20-(top:ℝ)):ℂ)*I/n := by
    rw [conv]
    push_cast
    simp [div_eq_mul_inv]; ring
  rw [horiz, vert, horiz', vert']

/-- A sound sample on every panel suffices. The integral column of the
archive is not a premise: the real bounds are recomputed from f and f′. -/
theorem checked_winding {lo hi : ℂ} {n count : ℕ} {fs : List Flow} (hn : 0 < n)
    (c : CheckedContour count) (checked : Recomputed (c.panels.zip fs) count)
    (samples : List.Forall₂ Sampled c.panels (contourParts lo hi n))
    (directions : fs.map Flow.complex = (contourParts lo hi n).map Segment.dz) :
    (∀ z, EF.OnBoundary lo hi z → regularized z ≠ 0) ∧
    checked.span.contains (EF.rectInt (logDeriv regularized) lo hi / (2*Real.pi*I)).re := by
  have nz := nozero_parts samples c.separated
  refine ⟨clear_of_parts hn nz, ?_⟩
  have enclosed := sumQBound_sound (ordered_bounds samples c.separated directions) checked.sum_eq
  rw [← winding_as_panels hn nz]
  have sumRe (gs : List Segment) : (gs.map (fun (g : Segment) => (g.integral normalized).re)).sum =
      (gs.map (fun (g : Segment) => g.integral normalized)).sum.re := by
    induction gs with
    | nil => simp
    | cons g gs ih => simp [ih]
  rwa [← sumRe]

end Topimatic.AliciaContourPanels
