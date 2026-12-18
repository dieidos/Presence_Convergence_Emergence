/- Second Hand (cycle C, reception); edge served: A10.
Principal attachment: A10; location: Tools (a command-line tool with a `main`, beside the proof
like CheckContourPiece.lean; not a module of the library Proof).
Command-line run of the generic reader on one or several pieces. For each piece it prints
the verification rectangle read and, for each cut, its height, its panels, the recomputed interval and the
isolated integer; then one line per slice between consecutive cuts, and whether the cell is
blessed; or `rejected`.
The conclusions printed for the slices are those of `fixed_below_thin_cut`,
`fixed_between_cuts` and `two_cuts_sound` (Proof/6_The_C_cycle/60_Second_Hand/A10_08_AliciaVerificationRectangleVerifier.lean): they hold if the
boxes are sound on their panels, which this reader does not check (level A).
Usage, from the Lean project folder: lake env lean --run <path>/CheckVerificationRectanglePiece.lean <piece.json> ...
Not imported by the path. -/
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_08_AliciaVerificationRectangleVerifier

open Topimatic.AliciaVerificationRectangle

/-- Height and count of each cut, sorted by height. -/
def sortedCuts (e : Evidence) : List (ℚ × ℕ) :=
  (e.cuts.map (fun c => (c.top, c.count))).mergeSort (fun a b => a.1 ≤ b.1)

/-- One line per slice; returns whether every slice holds at most one occurrence. -/
def reportSlices (lo : ℚ) (cuts : List (ℚ × ℕ)) : IO Bool := do
  let mut below := lo
  let mut seen : ℕ := 0
  let mut thin := true
  for (top, count) in cuts do
    if count < seen then
      IO.println s!"  slice from {below} to {top}: counts decrease ({seen} then {count}); not concluded"
      thin := false
    else
      let n := count - seen
      let verdict :=
        if n = 0 then "empty"
        else if n = 1 then "fixed under the mirror"
        else "not concluded"
      IO.println s!"  slice from {below} to {top}: count {n}; {verdict}"
      if 1 < n then thin := false
    below := top
    seen := count
  return thin

def main (paths : List String) : IO UInt32 := do
  for path in paths do
    -- the folder and file name only, so that the output does not depend on where it is run
    let fp := System.FilePath.mk path
    let name := s!"{(fp.parent.bind (·.fileName)).getD "."}/{fp.fileName.getD path}"
    match receive (← IO.FS.readFile path) with
    | some e =>
      IO.println s!"{name}: accepted; half-width {e.halfWidth}, lower height {e.lo}, {e.cuts.length} cuts"
      for c in e.cuts do
        IO.println s!"  cut at {c.top}: {c.contour.panels.length} panels, interval [{c.recomputed.span.lo.toFloat}, {c.recomputed.span.hi.toFloat}], integer {c.count}"
      let thin ← reportSlices e.lo (sortedCuts e)
      if thin then
        IO.println "  cell: blessed (every slice holds at most one occurrence)"
      else
        IO.println "  cell: not concluded (a slice holds more than one occurrence, or the counts decrease)"
    | none => IO.println s!"{name}: rejected"
  IO.println "accepted pieces: arithmetic verified; the conclusions hold if the boxes are sound on each panel (level A)"
  return 0
