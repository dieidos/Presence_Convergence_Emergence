/- Command-line check of the receipts of the engine: for each zero number a to b (by default 1 to 100), the piece f
is read by `receiveScaled` (the function (s-1)ζ(s), scale and enclosure of π read from the piece)
and its twin f' by `receiveDerivative` (the derivative). Prints one line per zero number and a summary.
The pieces f are kept once, in the verified height up to 238: the map `f_pieces_in_up_to_238.json`
gives, for each zero number, the file `fine_MMM` that holds the same bytes.
Usage, from the Lean project folder:
  lake env lean --run <path>/CheckHundredReceipts.lean <folder of the f' pieces> <folder up_to_238> <map> [a b]
(the zero numbers a to b, with 1 ≤ a ≤ b ≤ 100; 1 and 100 by default)
-/
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_21_ScaledReader
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_09_AliciaDerivativeVerifier
import Lean.Data.Json
open Topimatic.ScaledPieces Topimatic.AliciaVerificationRectangle

def pad3 (n : Nat) : String :=
  let s := toString n
  String.ofList (List.replicate (3 - s.length) '0') ++ s

def main (args : List String) : IO Unit := do
  let dirD := args.getD 0 "."
  let dirF := args.getD 1 "."
  let mapPath := args.getD 2 "f_pieces_in_up_to_238.json"
  let a := (args.getD 3 "1").toNat!
  let b := (args.getD 4 "100").toNat!
  if a < 1 || b < a || 100 < b then
    throw (IO.userError s!"zero numbers {a} to {b}: need 1 ≤ a ≤ b ≤ 100")
  let map ← match Lean.Json.parse (← IO.FS.readFile mapPath) with
    | .ok j => pure j
    | .error e => throw (IO.userError s!"map {mapPath}: {e}")
  let mut okF := 0
  let mut okD := 0
  for n in [a:b+1] do
    let fine := (map.getObjValAs? String s!"zero_{pad3 n}").toOption.getD ""
    let fF := s!"{dirF}/{fine}.json"
    let fD := s!"{dirD}/zero_{pad3 n}_f_prime.json"
    let lineF ← try
        let raw ← IO.FS.readFile fF
        match receiveScaled raw with
        | some e =>
          let cuts := e.cuts.map (fun c => (c.top, c.count))
          pure (some s!"f: accepted, w = {e.halfWidth}, lo = {e.lo}, k = {e.k}, cuts = {cuts}")
        | none => pure (some "f: REFUSED")
      catch _ => pure none
    let lineD ← try
        let raw ← IO.FS.readFile fD
        match receiveDerivative raw with
        | some e =>
          let cuts := e.cuts.map (fun c => (c.top, c.count))
          pure (some s!"f': accepted, cuts = {cuts}")
        | none => pure (some "f': REFUSED")
      catch _ => pure none
    if (lineF.getD "").startsWith "f: accepted" then okF := okF + 1
    if (lineD.getD "").startsWith "f': accepted" then okD := okD + 1
    IO.println s!"zero {pad3 n} ({fine}) | {lineF.getD "f: missing"} | {lineD.getD "f': missing"}"
  IO.println s!"summary: f accepted {okF}/{b + 1 - a}, f' accepted {okD}/{b + 1 - a}"
