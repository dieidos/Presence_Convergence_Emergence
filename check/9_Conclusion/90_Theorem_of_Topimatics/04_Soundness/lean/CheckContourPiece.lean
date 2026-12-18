import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_31_AliciaCheckedContours

open Topimatic.AliciaPalindromeReceipt

def main (paths : List String) : IO UInt32 := do
  let (receipt, path) ← match paths with
    | [path] => pure (expected.compress, path)
    | [receipt, path] => do pure (← IO.FS.readFile receipt, path)
    | _ => throw (IO.userError "expected [receipt path] followed by contour supplement path")
  match receiveContours receipt (← IO.FS.readFile path) with
  | some e =>
    IO.println s!"parent: {e.piece.parent.panels.length} panels, interval [{e.parent.span.lo}, {e.parent.span.hi}], integer 2"
    IO.println s!"lower: {e.piece.lower.panels.length} panels, interval [{e.lower.span.lo}, {e.lower.span.hi}], integer 1"
    IO.println "arithmetic verified; pointwise analytic value and derivative enclosures required"
    return 0
  | none => IO.eprintln "rejected"; return 1
