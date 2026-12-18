/- Command-line check of a verification up to a height (`verified_up_to_of_cuts`). Every piece
of the directory is read by `receiveScaled`; pieces of half-width at least 1/2 are wide, the
others thin. For each wide piece [a, T] of count N, the thin cuts lying in [a, T] must form a
contiguous chain from a to T, each of count at most one, with counts adding up to N. Prints one
line per wide piece and the verified range.
Usage, from the Lean project folder: lake env lean --run <path>/CheckVerifiedHeight.lean <directory>
(the folder of the pieces; the current folder by default) -/
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_21_ScaledReader
open Topimatic.ScaledPieces

structure Cut where
  w : ℚ
  lo : ℚ
  top : ℚ
  count : ℕ

/-- Follow the chain of thin cuts from `a` to `T`. -/
partial def chain (thin : List Cut) (a T : ℚ) (acc : List Cut) : Option (List Cut) :=
  if a == T then some acc.reverse
  else match thin.find? (fun c => c.lo == a && c.top ≤ T) with
    | some c => chain thin c.top T (c :: acc)
    | none => none

def main (args : List String) : IO Unit := do
  let dir := args.headD "."
  let entries ← System.FilePath.readDir dir
  let mut cuts : List Cut := []
  let mut refused : List String := []
  for e in entries do
    if e.path.extension == some "json" && e.fileName != "band.json" then
      let raw ← IO.FS.readFile e.path
      match receiveScaled raw with
      | some ev =>
        for c in ev.cuts do
          cuts := ⟨ev.halfWidth, ev.lo, c.top, c.count⟩ :: cuts
      | none => refused := e.fileName :: refused
  let wide := (cuts.filter (fun c => c.w ≥ 1/2)).mergeSort (fun x y => x.lo ≤ y.lo)
  let thin := cuts.filter (fun c => c.w < 1/2)
  IO.println s!"pieces read: {cuts.length} cuts ({wide.length} wide, {thin.length} thin); refused: {refused}"
  let mut ok := true
  for c in wide do
    match chain thin c.lo c.top [] with
    | some ch =>
      let s := (ch.map (·.count)).foldl (· + ·) 0
      let thinOk := ch.all (fun x => x.count ≤ 1)
      let good := s == c.count && thinOk
      if !good then ok := false
      IO.println s!"wide [{c.lo}, {c.top}] count {c.count} | thin cells {ch.length}, sum {s}, all ≤ 1: {thinOk} | {if good then "verified" else "NOT VERIFIED"}"
    | none =>
      if c.count == 0 then
        IO.println s!"wide [{c.lo}, {c.top}] count 0 | no thin cell needed | verified"
      else
        ok := false
        IO.println s!"wide [{c.lo}, {c.top}] count {c.count} | thin chain broken | NOT VERIFIED"
  let lo := (wide.map (·.lo)).foldl min (wide.headD ⟨0,0,0,0⟩).lo
  let hi := (wide.map (·.top)).foldl max 0
  let contiguous := (wide.zip (wide.drop 1)).all (fun p => p.1.top == p.2.lo)
  IO.println s!"wide pieces contiguous: {contiguous}"
  IO.println s!"summary: {if ok && contiguous && refused.isEmpty then s!"every occurrence with height in ({lo}, {hi}) is on the critical line, under the soundness of the boxes and of the enclosure of pi" else "NOT VERIFIED"}"
