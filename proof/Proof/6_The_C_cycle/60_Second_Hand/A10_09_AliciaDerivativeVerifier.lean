/- Second Hand (cycle C, reception); edge served: A10 (soundness of a checked reading),
with T13 for the counts and T8 for the orders.
Principal attachment: A10; location: Proof.
The generic reader for the pieces whose function on the contour is the derivative
`d/ds[(s-1)ζ(s)]`. The arithmetic of the reader is the same as for `(s-1)ζ(s)`
(`readCut`): boxes that exclude zero and a recomputed span that isolates the claimed count.
Soundness (level A), for every verification rectangle: if the boxes are sound on their panels, the count
read is the number of zeros of the derivative in the rectangle, with multiplicity
(`derivative_count_sound`), and a count of zero makes every zero of ζ in the cell simple
(`simple_of_derivative_cut`).
The panel lemmas are those of `AliciaContourPanels` and `T15_30_AliciaPanelSound`, stated here for
any entire function. Soundness of the boxes remains the premise, as for ζ.
Simplicity does not place a zero on the line. Not imported by the path. -/
import Proof.«6_The_C_cycle».«60_Second_Hand».T13_10_AliciaDerivativeCount
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_08_AliciaVerificationRectangleVerifier

noncomputable section

namespace Topimatic.AliciaVerificationRectangle
open Lean AliciaContourPiece AliciaContourPanels Complex

namespace EntirePanels

/-- Sound boxes on a panel, for an entire function `F`: the value box holds `F` and the
derivative box holds `F'` at every point of the closed panel. -/
def Sampled (F : ℂ → ℂ) (p : Panel) (g : Segment) : Prop :=
  ∀ t ∈ Set.Icc (0:ℝ) 1, p.value.contains (F (g.point t)) ∧
    p.derivative.contains (deriv F (g.point t))

def normalized (F : ℂ → ℂ) (z : ℂ) : ℂ := logDeriv F z / (2 * Real.pi * I)

def panelValue (F : ℂ → ℂ) (start dz : ℂ) (t : ℝ) : ℂ :=
  dz * logDeriv F (start + t * dz) / (2 * Real.pi * I)

variable {F : ℂ → ℂ}

theorem panel_integral_real (hF : Differentiable ℂ F) {start dz : ℂ} {lo hi : ℝ}
    (nozero : ∀ t ∈ Set.Icc (0 : ℝ) 1, F (start + t * dz) ≠ 0)
    (enclosed : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      lo ≤ (panelValue F start dz t).re ∧ (panelValue F start dz t).re ≤ hi) :
    lo ≤ (∫ t in (0 : ℝ)..1, panelValue F start dz t).re ∧
      (∫ t in (0 : ℝ)..1, panelValue F start dz t).re ≤ hi := by
  apply integrated_coordinate (coord := Complex.reCLM) _ enclosed
  intro t ht
  have nonzero := nozero t ht
  have ana := hF.analyticAt (start + t * dz)
  have hlog : ContinuousAt (logDeriv F) (start + t * dz) :=
    ana.deriv.continuousAt.div ana.continuousAt nonzero
  have line : Continuous (fun u : ℝ => start + u * dz) := by fun_prop
  have along : ContinuousAt (fun u : ℝ => logDeriv F (start + u * dz)) t :=
    ContinuousAt.comp (g := logDeriv F) (f := fun u : ℝ => start + u * dz) hlog line.continuousAt
  exact ((continuousAt_const.mul along).div_const _).continuousWithinAt

theorem clear_of_parts {lo hi : ℂ} {n : ℕ} (hn : 0 < n)
    (clear : ∀ p ∈ contourParts lo hi n, ∀ t ∈ Set.Icc (0:ℝ) 1, F (p.point t) ≠ 0) :
    ∀ z, EF.OnBoundary lo hi z → F z ≠ 0 := by
  intro z hz
  obtain ⟨p,hp,t,ht,rfl⟩ := boundary_covered hn hz
  exact clear p hp t ht

private theorem horizontal_integral (a b y : ℝ) (f : ℂ → ℂ) :
    (horizontal a b y).integral f = ∫ x in a..b, f (x + y * I) := by
  simpa [horizontal,Segment.point, add_comm] using
    integral_affine (Segment.mk ((y:ℂ)*I) 1) f a b

private theorem vertical_integral (a b x : ℝ) (f : ℂ → ℂ) :
    (vertical a b x).integral f = I * ∫ y in a..b, f (x + y * I) := by
  calc
    _ = ∫ y in a..b, I * f (x + y * I) := integral_affine (Segment.mk x I) f a b
    _ = _ := intervalIntegral.integral_const_mul I _

theorem winding_as_panels (hF : Differentiable ℂ F) {lo hi : ℂ} {n : ℕ} (hn : 0 < n)
    (clear : ∀ p ∈ contourParts lo hi n, ∀ t ∈ Set.Icc (0:ℝ) 1, F (p.point t) ≠ 0) :
    ((contourParts lo hi n).map (fun p => p.integral (normalized F))).sum =
    EF.rectInt (logDeriv F) lo hi / (2*Real.pi*I) := by
  have side_cont (s) (hs : s ∈ sides lo hi) :
      ContinuousOn (fun t => normalized F (s.point t)) (Set.Icc 0 1) := by
    intro t ht
    obtain ⟨p,hp,v,hv,e⟩ := s.point_covered hn ht
    have nz := clear p (List.mem_flatMap.mpr ⟨s,hs,hp⟩) v hv
    rw [← e] at nz
    have ana := hF.analyticAt (s.point t)
    have hlog : ContinuousAt (logDeriv F) (s.point t) :=
      ana.deriv.continuousAt.div ana.continuousAt nz
    have line : Continuous s.point := by unfold Segment.point; fun_prop
    have along : ContinuousAt (fun u => logDeriv F (s.point u)) t :=
      ContinuousAt.comp (g := logDeriv F) (f := s.point) hlog line.continuousAt
    exact (along.div_const _).continuousWithinAt
  have one (s) (hs : s ∈ sides lo hi) := s.sum_parts (normalized F) hn (side_cont s hs)
  calc
    _ = ((sides lo hi).map (fun p => p.integral (normalized F))).sum := by
      simp only [contourParts, sides, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      rw [one _ (by simp [sides]), one _ (by simp [sides]), one _ (by simp [sides]),
        one _ (by simp [sides])]
      simp
    _ = EF.rectInt (normalized F) lo hi := by
      simp only [sides,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
        horizontal_integral,vertical_integral,EF.rectInt, smul_eq_mul]
      rw [intervalIntegral.integral_symm (f := fun x : ℝ => normalized F (x + hi.im * I)) lo.re hi.re,
          intervalIntegral.integral_symm (f := fun y : ℝ => normalized F (lo.re + y * I)) lo.im hi.im]
      ring
    _ = _ := by
      let K : ℂ := 2 * Real.pi * I
      have h (g : ℝ → ℂ) (a b : ℝ) :
          (∫ x in a..b, normalized F (g x)) = (∫ x in a..b, logDeriv F (g x)) / K :=
        intervalIntegral.integral_div K _
      unfold EF.rectInt
      rw [h (fun x : ℝ => x + lo.im * I), h (fun x : ℝ => x + hi.im * I),
        h (fun y : ℝ => hi.re + y * I), h (fun y : ℝ => lo.re + y * I)]
      simp only [K, smul_eq_mul]
      ring

private theorem nozero_parts {ps : List Panel} {gs : List Segment}
    (h : List.Forall₂ (Sampled F) ps gs)
    (sep : ∀ p ∈ ps, p.value.excludesZero = true) :
    ∀ g ∈ gs, ∀ t ∈ Set.Icc (0:ℝ) 1, F (g.point t) ≠ 0 := by
  induction h with
  | nil => simp
  | @cons p g ps gs head _ ih =>
    intro s hs t ht
    rcases List.mem_cons.mp hs with rfl | hs
    · exact Box.ne_zero_of_contains (sep p (by simp)) (head t ht).1
    · exact ih (fun q hq => sep q (List.mem_cons_of_mem _ hq)) _ hs t ht

private theorem integrated_bound (hF : Differentiable ℂ F) {p : Panel} {flow : Flow}
    {g : Segment} {s : Span}
    (sample : Sampled F p g) (sep : p.value.excludesZero = true)
    (direction : flow.complex = g.dz) (cert : qBound p flow = some s) :
    s.contains (g.integral (normalized F)).re := by
  have nz (t : ℝ) (ht : t ∈ Set.Icc 0 1) := Box.ne_zero_of_contains sep (sample t ht).1
  have contained (t : ℝ) (ht : t ∈ Set.Icc 0 1) :
      s.contains (panelValue F g.start g.dz t).re := by
    obtain ⟨hz,hw⟩ := sample t ht
    simpa [direction, panelValue, Segment.point, logDeriv] using qBound_sound cert hz hw
  have h := panel_integral_real hF nz contained
  simpa [Span.contains, Segment.integral, normalized, panelValue, Segment.point, mul_div_assoc]
    using h

private theorem ordered_bounds (hF : Differentiable ℂ F) {ps : List Panel} {gs : List Segment}
    {fs : List Flow}
    (samples : List.Forall₂ (Sampled F) ps gs)
    (sep : ∀ p ∈ ps, p.value.excludesZero = true)
    (directions : fs.map Flow.complex = gs.map Segment.dz) :
    List.Forall₂ (fun (pf : Panel × Flow) x => ∀ s, qBound pf.1 pf.2 = some s → s.contains x)
      (ps.zip fs) (gs.map (fun g => (g.integral (normalized F)).re)) := by
  induction samples generalizing fs with
  | nil => simp
  | @cons p g ps gs sample _ ih =>
    cases fs with
    | nil => simp at directions
    | cons f fs =>
      simp only [List.map_cons, List.cons.injEq] at directions
      refine List.Forall₂.cons
        (fun s hs => integrated_bound hF sample (sep _ (by simp)) directions.1 hs) ?_
      exact ih (fun q hq => sep _ (List.mem_cons_of_mem _ hq)) directions.2

/-- **The checked winding, for any entire function.** -/
theorem checked_winding (hF : Differentiable ℂ F) {lo hi : ℂ} {n count : ℕ} {fs : List Flow}
    (hn : 0 < n) (c : CheckedContour count) (checked : Recomputed (c.panels.zip fs) count)
    (samples : List.Forall₂ (Sampled F) c.panels (contourParts lo hi n))
    (directions : fs.map Flow.complex = (contourParts lo hi n).map Segment.dz) :
    (∀ z, EF.OnBoundary lo hi z → F z ≠ 0) ∧
    checked.span.contains (EF.rectInt (logDeriv F) lo hi / (2*Real.pi*I)).re := by
  have nz := nozero_parts samples c.separated
  refine ⟨clear_of_parts hn nz, ?_⟩
  have enclosed := sumQBound_sound (ordered_bounds hF samples c.separated directions)
    checked.sum_eq
  rw [← winding_as_panels hF hn nz]
  have sumRe (gs : List Segment) : (gs.map (fun (g : Segment) => (g.integral (normalized F)).re)).sum =
      (gs.map (fun (g : Segment) => g.integral (normalized F))).sum.re := by
    induction gs with
    | nil => simp
    | cons g gs ih => simp [ih]
  rwa [← sumRe]

end EntirePanels

/-! ## The reader of the derivative pieces -/

private def field (obj : Json) (key : String) : Option Json := (obj.getObjVal? key).toOption

private def ratField (obj : Json) (key : String) : Option ℚ := do
  parseRat (← (← field obj key).getStr?.toOption)

private def natField (obj : Json) (key : String) : Option ℕ := do
  (← field obj key).getNat?.toOption

private def readVerificationRectangle (obj : Json) : Option (ℚ × ℚ × List ℚ) := do
  let m ← field obj "verification_rectangle"
  let w ← ratField m "half_width"
  let lo ← ratField m "bottom"
  let cs ← (← field m "cuts").getArr?.toOption
  let cuts ← cs.toList.mapM (fun j => do parseRat (← j.getStr?.toOption))
  return (w, lo, cuts)

/-- The generic reader of the derivative pieces: the verification rectangle under `verification_rectangle`, one table per
declared cut, the function on the contour `d/ds[(s-1)*zeta(s)]`. -/
def receiveDerivative (raw : String) : Option Evidence := do
  let obj ← (Json.parse raw).toOption
  guard (field obj "scale" == some (toJson scale))
  guard (field obj "function_on_contour" == some (Json.str "d/ds[(s-1)*zeta(s)]"))
  guard (field obj "orientation" == some (Json.str "counterclockwise_from_bottom_left_corner"))
  let (w, lo, declared) ← readVerificationRectangle obj
  let perSide ← natField obj "blocks_per_side"
  let contours ← (← field obj "contours").getArr?.toOption
  let cuts ← contours.toList.mapM (readCut w lo perSide)
  guard (cuts.map (·.top) == declared)
  if hw : 0 < w then
    if hl : 0 < lo then return ⟨w, lo, hw, hl, cuts⟩ else none
  else none

/-- Sound boxes on every panel of a cut of a derivative piece: they hold the derivative of
`(s-1)ζ(s)` and its own derivative (off `s = 1`, `entireRegularized` is `(s-1)ζ(s)`). -/
def CheckedCut.DerivSound {w a : ℚ} (c : CheckedCut w a) : Prop :=
  List.Forall₂ (EntirePanels.Sampled (deriv entireRegularized)) c.contour.panels
    (contourParts (cornerLo w a) (cornerHi w c.top) c.blocks)

/-- **Count of the zeros of the derivative, for every verification rectangle.** For an accepted cut of a
derivative piece whose boxes are sound, the count read is the number of zeros of
`d/ds[(s-1)ζ(s)]` in the closed rectangle below the cut, with multiplicity. -/
theorem derivative_count_sound {w a : ℚ} (hw : 0 < w) (c : CheckedCut w a)
    (sound : c.DerivSound) :
    ∃ Zs : Finset ℂ,
      (∀ s, s ∈ Zs ↔ s ∈ Rect (cornerLo w a) (cornerHi w c.top) ∧ deriv entireRegularized s = 0) ∧
      ∑ ρ ∈ Zs, (analyticOrderAt (deriv entireRegularized) ρ).toNat = c.count := by
  have hF := differentiable_deriv_entireRegularized
  obtain ⟨clear, inside⟩ := EntirePanels.checked_winding hF c.positive c.contour c.recomputed
    sound (flows_match w a c.top c.blocks)
  have hp : deriv entireRegularized (cornerLo (w:ℝ) (a:ℝ)) ≠ 0 :=
    clear _ (.inl ⟨Set.left_mem_uIcc, .inl rfl⟩)
  let Zs := (zeros_finite hF hp (isCompact_rect (cornerLo (w:ℝ) (a:ℝ))
    (cornerHi (w:ℝ) (c.top:ℝ)))).toFinset
  have hZs : ∀ s, s ∈ Zs ↔ s ∈ Rect (cornerLo (w:ℝ) (a:ℝ)) (cornerHi (w:ℝ) (c.top:ℝ)) ∧
      deriv entireRegularized s = 0 := fun s => by simp [Zs]
  refine ⟨Zs, hZs, ?_⟩
  have hre : (cornerLo (w:ℝ) (a:ℝ)).re ≤ (cornerHi (w:ℝ) (c.top:ℝ)).re := by
    change (1:ℝ)/2 - w ≤ 1/2 + w
    have : (0:ℝ) < w := by exact_mod_cast hw
    linarith
  have him : (cornerLo (w:ℝ) (a:ℝ)).im ≤ (cornerHi (w:ℝ) (c.top:ℝ)).im := by
    change (a:ℝ) ≤ c.top
    exact_mod_cast c.above
  have sum := rectInt_logDeriv_eq_sum hF hre him clear Zs hZs
  rw [sum] at inside
  have two : (2 * Real.pi * I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  rw [mul_div_cancel_left₀ _ two] at inside
  exact Span.count_eq c.recomputed.isolated (by simpa using inside)

/-- **The receipt of simplicity read from a derivative piece, for every verification rectangle.** An accepted
cut with sound boxes and count zero leaves every zero of ζ below it simple. -/
theorem simple_of_derivative_cut {w a : ℚ} (hw : 0 < w) (ha : 0 < a) (c : CheckedCut w a)
    (sound : c.DerivSound) (none : c.count = 0) :
    ∀ i ∈ below w a c.top, (analyticOrderAt riemannZeta i.1.val).toNat = 1 := by
  obtain ⟨Zs, hZs, sum⟩ := derivative_count_sound hw c sound
  have ha' : (0:ℝ) < a := by exact_mod_cast ha
  have hat : (a:ℝ) ≤ c.top := by exact_mod_cast c.above
  apply simple_of_derivative_free ha' hat
  intro s hs zero
  have ne1 : s ≠ 1 := by
    rintro rfl
    have h2 : (1:ℂ).im ∈ Set.Icc (a:ℝ) c.top := Set.uIcc_of_le hat ▸ hs.2
    simp at h2
    linarith [h2.1]
  rw [← deriv_entireRegularized_eq ne1] at zero
  have nat := sum.trans none
  have term := (Finset.sum_eq_zero_iff.mp nat) s ((hZs s).mpr ⟨hs, zero⟩)
  have hF := differentiable_deriv_entireRegularized
  have pos : analyticOrderAt (deriv entireRegularized) s ≠ 0 := fun h0 =>
    ((hF.analyticAt s).analyticOrderAt_eq_zero.mp h0) zero
  have hp : deriv entireRegularized (cornerLo (w:ℝ) (a:ℝ)) ≠ 0 := by
    obtain ⟨clear, _⟩ := EntirePanels.checked_winding hF c.positive c.contour c.recomputed
      sound (flows_match w a c.top c.blocks)
    exact clear _ (.inl ⟨Set.left_mem_uIcc, .inl rfl⟩)
  rcases ENat.toNat_eq_zero.mp term with h | h
  · exact pos h
  · exact order_ne_top_of_ne hF hp s h

end Topimatic.AliciaVerificationRectangle
