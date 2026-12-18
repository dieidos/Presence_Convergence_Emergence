/- Second Hand (cycle C, reception); edge served: A10 (soundness of a checked reading),
with T13 for the counts.
Principal attachment: A10; location: Proof.
The reading of a cut whose boxes are at the scale `2^k` declared by the piece, with the
enclosure `π₀` of `1/(2π)` declared by the piece. Soundness, for every verification rectangle: if the boxes
hold `(s-1)ζ(s)` and its derivative on their panels, and `π₀` holds `1/(2π)`, the count read
is the number of occurrences of ζ in the cell (`count_soundAt`). The function on the contour
is `entireRegularized`, which is `(s-1)ζ(s)` off `s = 1`; the contours of a verification rectangle lie above
the real axis. Not imported by the path. -/
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_18_QBoundWidth
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_09_AliciaDerivativeVerifier

noncomputable section

namespace Topimatic.ScaledPieces
open Complex AliciaContourPiece AliciaContourPanels AliciaVerificationRectangle AliciaVerificationRectangle.EntirePanels

/-- Sound boxes on a panel at scale `2^k`, for a function `F`. -/
def SampledAt (k : ℕ) (F : ℂ → ℂ) (p : Panel) (g : Segment) : Prop :=
  ∀ t ∈ Set.Icc (0:ℝ) 1, containsAt k p.value (F (g.point t)) ∧
    containsAt k p.derivative (deriv F (g.point t))

variable {F : ℂ → ℂ}

theorem nozero_partsAt {k : ℕ} {ps : List Panel} {gs : List Segment}
    (h : List.Forall₂ (SampledAt k F) ps gs)
    (sep : ∀ p ∈ ps, p.value.excludesZero = true) :
    ∀ g ∈ gs, ∀ t ∈ Set.Icc (0:ℝ) 1, F (g.point t) ≠ 0 := by
  induction h with
  | nil => simp
  | @cons p g ps gs head _ ih =>
    intro s hs t ht
    rcases List.mem_cons.mp hs with rfl | hs
    · exact ne_zero_of_containsAt (sep p (by simp)) (head t ht).1
    · exact ih (fun q hq => sep q (List.mem_cons_of_mem _ hq)) _ hs t ht

private theorem integrated_boundAt (hF : Differentiable ℂ F) {k : ℕ} {π₀ : Span}
    (hπ : π₀.contains (1 / (2 * Real.pi))) {p : Panel} {flow : Flow} {g : Segment} {s : Span}
    (sample : SampledAt k F p g) (sep : p.value.excludesZero = true)
    (direction : flow.complex = g.dz) (cert : qBound k π₀ p flow = some s) :
    s.contains (g.integral (EntirePanels.normalized F)).re := by
  have nz (t : ℝ) (ht : t ∈ Set.Icc 0 1) := ne_zero_of_containsAt sep (sample t ht).1
  have contained (t : ℝ) (ht : t ∈ Set.Icc 0 1) :
      s.contains (EntirePanels.panelValue F g.start g.dz t).re := by
    obtain ⟨hz, hw⟩ := sample t ht
    simpa [direction, EntirePanels.panelValue, Segment.point, logDeriv] using qBound_sound hπ cert hz hw
  have h := panel_integral_real hF nz contained
  simpa [Span.contains, Segment.integral, EntirePanels.normalized, EntirePanels.panelValue, Segment.point, mul_div_assoc]
    using h

private theorem ordered_boundsAt (hF : Differentiable ℂ F) {k : ℕ} {π₀ : Span}
    (hπ : π₀.contains (1 / (2 * Real.pi))) {ps : List Panel} {gs : List Segment}
    {fs : List Flow}
    (samples : List.Forall₂ (SampledAt k F) ps gs)
    (sep : ∀ p ∈ ps, p.value.excludesZero = true)
    (directions : fs.map Flow.complex = gs.map Segment.dz) :
    List.Forall₂ (fun (pf : Panel × Flow) x => ∀ s, qBound k π₀ pf.1 pf.2 = some s → s.contains x)
      (ps.zip fs) (gs.map (fun g => (g.integral (EntirePanels.normalized F)).re)) := by
  induction samples generalizing fs with
  | nil => simp
  | @cons p g ps gs sample _ ih =>
    cases fs with
    | nil => simp at directions
    | cons f fs =>
      simp only [List.map_cons, List.cons.injEq] at directions
      refine List.Forall₂.cons
        (fun s hs => integrated_boundAt hF hπ sample (sep _ (by simp)) directions.1 hs) ?_
      exact ih (fun q hq => sep _ (List.mem_cons_of_mem _ hq)) directions.2

/-- **The recomputed span holds the winding**, for any entire function, any scale and any
right enclosure of `1/(2π)`. -/
theorem winding_spanAt (hF : Differentiable ℂ F) {k : ℕ} {π₀ : Span}
    (hπ : π₀.contains (1 / (2 * Real.pi))) {lo hi : ℂ} {n : ℕ} {ps : List Panel}
    {fs : List Flow} {s : Span} (hn : 0 < n)
    (samples : List.Forall₂ (SampledAt k F) ps (contourParts lo hi n))
    (sep : ∀ p ∈ ps, p.value.excludesZero = true)
    (directions : fs.map Flow.complex = (contourParts lo hi n).map Segment.dz)
    (sum : sumQBound k π₀ (ps.zip fs) = some s) :
    (∀ z, EF.OnBoundary lo hi z → F z ≠ 0) ∧
    s.contains (EF.rectInt (logDeriv F) lo hi / (2*Real.pi*I)).re := by
  have nz := nozero_partsAt samples sep
  refine ⟨clear_of_parts hn nz, ?_⟩
  have enclosed := sumQBound_sound (ordered_boundsAt hF hπ samples sep directions) sum
  rw [← winding_as_panels hF hn nz]
  have sumRe (gs : List Segment) :
      (gs.map (fun (g : Segment) => (g.integral (EntirePanels.normalized F)).re)).sum =
      (gs.map (fun (g : Segment) => g.integral (EntirePanels.normalized F))).sum.re := by
    induction gs with
    | nil => simp
    | cons g gs ih => simp [ih]
  rwa [← sumRe]

/-- One cut of a verification rectangle, read at scale `2^k` with the enclosure `π₀`. -/
structure CheckedCutAt (k : ℕ) (π₀ : Span) (w a : ℚ) where
  top : ℚ
  blocks : ℕ
  count : ℕ
  positive : 0 < blocks
  above : a ≤ top
  contour : CheckedContourAt k count
  length : contour.panels.length = 4 * blocks
  recomputed : Recomputed k π₀ (contour.panels.zip (flows w a top blocks)) count

/-- The premise of the reading: sound boxes for `(s-1)ζ(s)` and its derivative on every
panel, and a right enclosure of `1/(2π)`. -/
def CheckedCutAt.Sound {k : ℕ} {π₀ : Span} {w a : ℚ} (c : CheckedCutAt k π₀ w a) : Prop :=
  π₀.contains (1 / (2 * Real.pi)) ∧
  List.Forall₂ (SampledAt k entireRegularized) c.contour.panels
    (contourParts (cornerLo w a) (cornerHi w c.top) c.blocks)

private lemma im_pos_of_boundary {w a t : ℝ} (ha : 0 < a) (hat : a ≤ t) {s : ℂ}
    (hb : EF.OnBoundary (cornerLo w a) (cornerHi w t) s) : 0 < s.im := by
  have hs := boundary_in_rect hb
  have h2 : s.im ∈ Set.Icc a t := Set.uIcc_of_le hat ▸ hs.2
  exact lt_of_lt_of_le ha h2.1

private lemma ne_one_of_im_pos' {s : ℂ} (h : 0 < s.im) : s ≠ 1 := by
  rintro rfl; simp at h

/-- **Counts at any scale, for every verification rectangle.** -/
theorem count_soundAt {k : ℕ} {π₀ : Span} {w a : ℚ} (hw : 0 < w) (ha : 0 < a)
    (c : CheckedCutAt k π₀ w a) (sound : c.Sound) :
    (below w a c.top).card = c.count := by
  have ha' : (0:ℝ) < a := by exact_mod_cast ha
  have hat : (a:ℝ) ≤ c.top := by exact_mod_cast c.above
  obtain ⟨clear, inside⟩ := winding_spanAt differentiable_entireRegularized sound.1
    c.positive sound.2 c.contour.separated (flows_match w a c.top c.blocks) c.recomputed.sum_eq
  have eq : ∀ s, EF.OnBoundary (cornerLo w a) (cornerHi w c.top) s →
      entireRegularized =ᶠ[nhds s] regularized := fun s hb =>
    entireRegularized_eventuallyEq (ne_one_of_im_pos' (im_pos_of_boundary ha' hat hb))
  have clear' : ∀ s, EF.OnBoundary (cornerLo w a) (cornerHi w c.top) s → regularized s ≠ 0 :=
    fun s hb => by rw [← (eq s hb).eq_of_nhds]; exact clear s hb
  have same : EF.rectInt (logDeriv entireRegularized) (cornerLo w a) (cornerHi w c.top) =
      EF.rectInt (logDeriv regularized) (cornerLo w a) (cornerHi w c.top) :=
    EF.rectInt_congr fun s hb => by
      have h := eq s hb
      rw [logDeriv_apply, logDeriv_apply, h.deriv_eq, h.eq_of_nhds]
  have card := winding_eq_card (w := (w:ℝ)) (a := (a:ℝ)) (t := (c.top:ℝ))
    (by exact_mod_cast hw) ha' hat clear'
  rw [same, card] at inside
  exact Span.count_eq c.recomputed.isolated (by simpa using inside)

end Topimatic.ScaledPieces
