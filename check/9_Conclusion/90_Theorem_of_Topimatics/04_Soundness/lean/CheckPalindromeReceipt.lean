import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_27_AliciaPalindromeReceipt

def main (paths : List String) : IO UInt32 := do
  let [path] := paths | throw (IO.userError "expected one receipt path")
  match Topimatic.AliciaPalindromeReceipt.readCounts (← IO.FS.readFile path) with
  | some (n,m) => IO.println s!"accepted parent={n} lower={m} local=0"; return 0
  | none => IO.eprintln "rejected"; return 1
