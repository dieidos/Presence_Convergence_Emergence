/- Second Hand (cycle C, reception); edge served: A10 (soundness of a checked reading),
with T13 for the counts and T8 for the fixity.
Principal attachment: A10; location: Proof.
A reader that takes its verification rectangle from the piece itself: half-width, lower height, and for
each cut its upper height, its number of panels and its claimed count. It checks in exact
arithmetic that every value box excludes zero and that the bounds recomputed from the boxes
of f and f' isolate the claimed integer. Soundness (level A): if the boxes are sound on
their panels, the counts are those of ζ, and thin slices are fixed under the mirror.
Steps G3 and G4 of the generic verifier. Not imported by the path. -/
import Proof.«6_The_C_cycle».«60_Second_Hand».T13_09_AliciaVerificationRectangleCount
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_30_AliciaPanelSound
import Lean.Data.Json

namespace Topimatic.AliciaVerificationRectangle
open Lean AliciaContourPiece AliciaContourPanels MirrorTate TopimaticsClosure

/-- Directed displacements of the `4n` panels, counter-clockwise from the lower left corner. -/
def flows (w a top : ℚ) (n : ℕ) : List Flow :=
  let dx : ℚ := 2*w/n
  let dy : ℚ := (top-a)/n
  List.replicate n ⟨dx,0⟩ ++ List.replicate n ⟨0,dy⟩ ++
    List.replicate n ⟨-dx,0⟩ ++ List.replicate n ⟨0,-dy⟩

/-- The rational displacements agree with the geometric ones, for every verification rectangle. -/
theorem flows_match (w a top : ℚ) (n : ℕ) :
    (flows w a top n).map Flow.complex =
      (contourParts (cornerLo w a) (cornerHi w top) n).map Segment.dz := by
  rw [contourParts_dz]
  simp only [flows, List.map_append, List.map_replicate]
  have conv (x y : ℚ) : (AliciaContourPiece.Flow.mk x y).complex = (x:ℂ) + (y:ℂ)*Complex.I := by
    apply Complex.ext <;> simp [Flow.complex]
  have e1 : (AliciaContourPiece.Flow.mk (2*w/n) 0).complex =
      (((cornerHi (w:ℝ) (top:ℝ)).re-(cornerLo (w:ℝ) (a:ℝ)).re : ℝ):ℂ) / n := by
    rw [conv]
    simp only [cornerLo, cornerHi]
    push_cast
    ring
  have e2 : (AliciaContourPiece.Flow.mk 0 ((top-a)/n)).complex =
      (((cornerHi (w:ℝ) (top:ℝ)).im-(cornerLo (w:ℝ) (a:ℝ)).im : ℝ):ℂ) * Complex.I / n := by
    rw [conv]
    simp only [cornerLo, cornerHi]
    push_cast
    ring
  have e3 : (AliciaContourPiece.Flow.mk (-(2*w/n)) 0).complex =
      (((cornerLo (w:ℝ) (a:ℝ)).re-(cornerHi (w:ℝ) (top:ℝ)).re : ℝ):ℂ) / n := by
    rw [conv]
    simp only [cornerLo, cornerHi]
    push_cast
    ring
  have e4 : (AliciaContourPiece.Flow.mk 0 (-((top-a)/n))).complex =
      (((cornerLo (w:ℝ) (a:ℝ)).im-(cornerHi (w:ℝ) (top:ℝ)).im : ℝ):ℂ) * Complex.I / n := by
    rw [conv]
    simp only [cornerLo, cornerHi]
    push_cast
    ring
  rw [e1, e2, e3, e4]

/-- One cut of a verification rectangle, as accepted by the reader: its height, its panels and its count,
with the arithmetic facts the reader has established. -/
structure CheckedCut (w a : ℚ) where
  top : ℚ
  blocks : ℕ
  count : ℕ
  positive : 0 < blocks
  above : a ≤ top
  contour : CheckedContour count
  length : contour.panels.length = 4*blocks
  recomputed : Recomputed (contour.panels.zip (flows w a top blocks)) count

/-- What the reader returns: the verification rectangle it has read and its checked cuts. -/
structure Evidence where
  halfWidth : ℚ
  lo : ℚ
  width_pos : 0 < halfWidth
  lo_pos : 0 < lo
  cuts : List (CheckedCut halfWidth lo)

/-- A rational written as an integer or as `numerator/denominator`. -/
def parseRat (s : String) : Option ℚ :=
  match s.splitOn "/" with
  | [n] => n.toInt?.map (fun z => (z : ℚ))
  | [n, d] => do
    let z ← n.toInt?
    let k ← d.toNat?
    guard (0 < k)
    return (z : ℚ) / k
  | _ => none

private def field (obj : Json) (key : String) : Option Json := (obj.getObjVal? key).toOption

private def ratField (obj : Json) (key : String) : Option ℚ := do
  parseRat (← (← field obj key).getStr?.toOption)

private def natField (obj : Json) (key : String) : Option ℕ := do
  (← field obj key).getNat?.toOption

private def readBox (v : Json) : Option Box := do
  let #[a,b,c,d] ← v.getArr?.toOption | none
  let box := Box.mk (← a.getInt?.toOption) (← b.getInt?.toOption)
    (← c.getInt?.toOption) (← d.getInt?.toOption)
  guard box.ordered
  return box

private def readPanel (v : Json) : Option Panel := do
  let #[a,b,c] ← v.getArr?.toOption | none
  return ⟨← readBox a, ← readBox b, ← readBox c⟩

/-- Read one cut. Nothing is compared with a constant of a particular verification rectangle: the height
and the count are those written in the piece, and the count must be isolated twice, by the
archived contributions and by the bounds recomputed here from the boxes of f and f'. -/
def readCut (w a : ℚ) (perSide : ℕ) (obj : Json) : Option (CheckedCut w a) := do
  guard (ratField obj "bottom" == some a)
  let top ← ratField obj "top"
  let sub ← natField obj "subdivisions"
  let count ← natField obj "count"
  let rows ← (← field obj "panels").getArr?.toOption
  let claimed ← readBox (← field obj "normalised_integral")
  let ps ← rows.toList.mapM readPanel
  guard (sumPanels ps == claimed)
  let blocks := perSide * sub
  if hb : 0 < blocks then
    if ha : a ≤ top then
      if hs : ∀ p ∈ ps, p.value.excludesZero = true then
        if hi : isolates (sumPanels ps) count then
          if len : ps.length = 4*blocks then
            let r ← recompute (ps.zip (flows w a top blocks)) count
            return ⟨top, blocks, count, hb, ha, ⟨ps, hs, hi⟩, len, r⟩
          else none
        else none
      else none
    else none
  else none

/-- Half-width, lower height and, when declared, the list of cuts. The generic format
declares them under `verification_rectangle`; the piece archived with the sealed acts of heights 20 to 26
carries them in `source.parent` and declares no list of cuts. -/
private def readVerificationRectangle (obj : Json) : Option (ℚ × ℚ × Option (List ℚ)) :=
  match field obj "verification_rectangle" with
  | some m => do
    let w ← ratField m "half_width"
    let lo ← ratField m "bottom"
    let cs ← (← field m "cuts").getArr?.toOption
    let cuts ← cs.toList.mapM (fun j => do parseRat (← j.getStr?.toOption))
    return (w, lo, some cuts)
  | none => do
    let parent ← field (← field obj "source") "parent"
    let #[loJ, _, wJ] ← parent.getArr?.toOption | none
    return (← parseRat (← wJ.getStr?.toOption), ← parseRat (← loJ.getStr?.toOption), none)

/-- The generic reader. The verification rectangle is read from the piece, one table per cut in
`contours`; when the verification rectangle declares its cuts, the tables must follow them in order. -/
def receive (raw : String) : Option Evidence := do
  let obj ← (Json.parse raw).toOption
  guard (field obj "scale" == some (toJson scale))
  guard (field obj "function_on_contour" == some (Json.str "(s-1)*zeta(s)"))
  guard (field obj "orientation" == some (Json.str "counterclockwise_from_bottom_left_corner"))
  let (w, lo, declared) ← readVerificationRectangle obj
  let perSide ← natField obj "blocks_per_side"
  let contours ← (← field obj "contours").getArr?.toOption
  let cuts ← contours.toList.mapM (readCut w lo perSide)
  let ordered : Bool := match declared with
    | some heights => cuts.map (·.top) == heights
    | none => true
  guard ordered
  if hw : 0 < w then
    if hl : 0 < lo then return ⟨w, lo, hw, hl, cuts⟩ else none
  else none

/-- Sound boxes on every panel of a cut. This is the analytic premise of level A. -/
def CheckedCut.Sound {w a : ℚ} (c : CheckedCut w a) : Prop :=
  List.Forall₂ Sampled c.contour.panels
    (contourParts (cornerLo w a) (cornerHi w c.top) c.blocks)

local notation "σ" => mirrorInv ZetaSpectrum.spectrum

/-- **Counts.** For any verification rectangle and any accepted cut whose boxes are sound, the number of
occurrences of ζ in the rectangle below the cut, with multiplicity, is the count read. -/
theorem count_sound {w a : ℚ} (hw : 0 < w) (ha : 0 < a) (c : CheckedCut w a) (sound : c.Sound) :
    (below w a c.top).card = c.count := by
  have h := checked_winding c.positive c.contour c.recomputed sound (flows_match w a c.top c.blocks)
  have card := winding_eq_card (w := (w:ℝ)) (a := (a:ℝ)) (t := (c.top:ℝ))
    (by exact_mod_cast hw) (by exact_mod_cast ha) (by exact_mod_cast c.above) h.1
  have inside := h.2
  rw [card] at inside
  exact Span.count_eq c.recomputed.isolated (by simpa using inside)

/-- **A thin cell is fixed.** A cut whose count is at most one has its occurrence on the line. -/
theorem fixed_below_thin_cut {w a : ℚ} (hw : 0 < w) (ha : 0 < a) (c : CheckedCut w a)
    (sound : c.Sound) (thin : c.count ≤ 1) : ∀ i ∈ below w a c.top, σ i = i := by
  intro i hi
  have card := count_sound hw ha c sound
  have stable := below_stable (w:ℝ) (a:ℝ) (c.top:ℝ)
  exact Finset.card_le_one.mp (by omega) _ (stable i hi) _ hi

/-- **A thin slice is fixed.** Between two accepted cuts whose counts differ by at most one,
every occurrence is on the line. -/
theorem fixed_between_cuts {w a : ℚ} (hw : 0 < w) (ha : 0 < a) (c c' : CheckedCut w a)
    (order : c.top ≤ c'.top) (sound : c.Sound) (sound' : c'.Sound) (thin : c'.count ≤ c.count + 1) :
    ∀ i ∈ below w a c'.top, ¬ (ZetaSpectrum.spectrum.γ i).re < c.top → σ i = i := by
  classical
  intro i hi high
  have lowCard := count_sound hw ha c sound
  have highCard := count_sound hw ha c' sound'
  have split := Finset.card_filter_add_card_filter_not (s := below (w:ℝ) (a:ℝ) (c'.top:ℝ))
    (fun i => (ZetaSpectrum.spectrum.γ i).re < (c.top:ℝ))
  rw [filter_below (show (c.top:ℝ) ≤ c'.top by exact_mod_cast order)] at split
  exact AliciaGenericCell.fixed_of_thin_part _ (below_stable _ _ _)
    (fun i => ¬ (ZetaSpectrum.spectrum.γ i).re < (c.top:ℝ))
    (fun i => by simp only [AliciaGenericCell.height_kept]) (by omega) i
    (Finset.mem_filter.mpr ⟨hi, high⟩)

/-- **Two cuts.** For any verification rectangle: an upper cut of count two and a lower cut of count one,
both with sound boxes, bless the cell and name the unique lower occurrence. The cell of
heights 20 to 26 cut at 23 is the instance `w = 1/8`, `a = 20`. -/
theorem two_cuts_sound {w a : ℚ} (hw : 0 < w) (ha : 0 < a) (lower upper : CheckedCut w a)
    (order : lower.top ≤ upper.top) (sound : lower.Sound) (sound' : upper.Sound)
    (one : lower.count = 1) (two : upper.count = 2) :
    Blessed σ (below w a upper.top) ∧
    ∃! i : ZetaSpectrum.Idx, i ∈ below w a upper.top ∧
      (ZetaSpectrum.spectrum.γ i).re < lower.top := by
  classical
  apply AliciaGenericCell.blessed_of_two_counts _ (below_stable _ _ _) (lower.top:ℝ)
    ((count_sound hw ha upper sound').trans two)
  have part := filter_below (w := (w:ℝ)) (a := (a:ℝ))
    (show (lower.top:ℝ) ≤ upper.top by exact_mod_cast order)
  have card := (count_sound hw ha lower sound).trans one
  rw [← part] at card
  convert card

end Topimatic.AliciaVerificationRectangle
