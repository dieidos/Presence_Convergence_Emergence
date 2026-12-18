import Proof.«6_The_C_cycle».«64_Collective_reception».A10_06_ClosedVerdict

open Topimatic.PointOne

private def base : RationalRequest := ⟨2, ![(14:ℚ),21], ![(1:ℚ),-1]⟩
private def padded (x : ℚ) : RationalRequest := ⟨3, ![(14:ℚ),21,x], ![(1:ℚ),-1,0]⟩
private def cancel : RationalRequest := ⟨2, ![(2/3:ℚ),2/3], ![(1/5:ℚ),-1/5]⟩

private def printCodes : IO Unit := do
  for (name, r) in [("base", base), ("inner", padded (-62)), ("outer", padded (-63)),
                    ("cancel", cancel)] do
    IO.println s!"{name} {Encodable.encode (r, (73 : ℕ))}"

#eval printCodes
