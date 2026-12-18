import Proof.«6_The_C_cycle».«64_Collective_reception».A10_06_ClosedVerdict

open Topimatic Topimatic.PointOne

namespace CalendarIntegrationChecks

private def expected (r : RationalRequest) (m : ℕ) : Lean.Json :=
  Lean.Json.mkObj [
    ("m", toString m),
    ("terms", Lean.Json.arr <| (List.ofFn fun j : Fin r.1 =>
      Lean.Json.mkObj [("center", toString (r.2.1 j)), ("coeff", toString (r.2.2 j))]).toArray)]

private def row (s : ℕ) (r : Option (RationalRequest × ℕ)) : Lean.Json :=
  Lean.Json.mkObj [("s", toString s), ("request", match r with
    | none => Lean.Json.null
    | some (q,m) => expected q m)]

private def probes : List (RationalRequest × ℕ) := [
  (⟨1, ![(7/11 : ℚ)], ![(-3/8 : ℚ)]⟩, 11),
  (⟨2, ![(-2/3 : ℚ), -2/3], ![(1/5 : ℚ), -1/5]⟩, 3),
  (⟨2, ![(0 : ℚ), 1], ![(0 : ℚ), 0]⟩, 18446744073709551617)]

private def run : IO Unit := do
  for s in List.range 256 do
    IO.println (row s (requestAt s)).compress
  for pair in probes do
    -- encodek identifies this rank. Expected values are the original pair.
    IO.println (row (Encodable.encode pair) (some pair)).compress

#eval run

end CalendarIntegrationChecks
