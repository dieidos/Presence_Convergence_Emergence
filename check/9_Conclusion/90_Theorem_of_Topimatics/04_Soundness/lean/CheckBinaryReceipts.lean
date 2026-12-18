/- Command-line check of the binary receipts: for each zero number 1 to 100, its binary piece f is read
by `receiveBin`, the reader whose round trip is proved (`receiveBin_encode`). The pieces are kept once,
in the verified height up to 238: the map `f_pieces_in_up_to_238.json` gives, for each zero number,
the file `fine_MMM.bin` that holds the same bytes. Prints one line per zero number and a summary.
Usage, from the Lean project folder:
  lake env lean --run <path>/CheckBinaryReceipts.lean <folder up_to_238_binary> <map>
-/
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_20_BinaryPiece
import Lean.Data.Json
open Topimatic.ScaledPieces

def pad3 (n : Nat) : String :=
  let s := toString n
  String.ofList (List.replicate (3 - s.length) '0') ++ s

def main (args : List String) : IO Unit := do
  let dir := args.getD 0 "."
  let mapPath := args.getD 1 "f_pieces_in_up_to_238.json"
  let map ← match Lean.Json.parse (← IO.FS.readFile mapPath) with
    | .ok j => pure j
    | .error e => throw (IO.userError s!"map {mapPath}: {e}")
  let mut ok := 0
  for n in [1:101] do
    let fine := (map.getObjValAs? String s!"zero_{pad3 n}").toOption.getD ""
    let file := s!"{dir}/{fine}.bin"
    let line ← try
        let bytes ← IO.FS.readBinFile file
        match receiveBin bytes.data.toList with
        | some e =>
          pure s!"accepted, w = {e.w}, lo = {e.a}, k = {e.k}, top = {e.cut.top}, count = {e.cut.count}, panels = {e.cut.contour.panels.length}"
        | none => pure "REFUSED"
      catch _ => pure "missing"
    if line.startsWith "accepted" then ok := ok + 1
    IO.println s!"zero {pad3 n} ({fine}) | {line}"
  IO.println s!"summary: binary receipts accepted {ok}/100"
