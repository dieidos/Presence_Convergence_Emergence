/- Principal attachment: A10; location: Proof.
The request calendar of the closed-verdict schedule: the decoding of an ordinal into a
rational request, its JSON reply, and the line reader used by the command-line decoder
(A10_14_RequestCalendar.lean among the readers). Not imported by the path. -/
import Mathlib.Data.Rat.Encodable
import Mathlib.Logic.Encodable.Pi
import Lean.Data.Json

namespace Topimatic.RequestCalendar

/-- The ordered centres and coefficients used by the closed-verdict schedule. -/
abbrev RationalRequest := (n : ℕ) × ((Fin n → ℚ) × (Fin n → ℚ))

def requestAt (s : ℕ) : Option (RationalRequest × ℕ) := Encodable.decode s

def replyFor (s : ℕ) (entry : Option (RationalRequest × ℕ)) : Lean.Json :=
  let request := match entry with
    | none => Lean.Json.null
    | some (r, m) =>
      let terms := (List.finRange r.1).map fun j => Lean.Json.mkObj [
        ("center", toString (r.2.1 j)), ("coeff", toString (r.2.2 j))]
      Lean.Json.mkObj [("m", toString m), ("terms", .arr terms.toArray)]
  Lean.Json.mkObj [("s", toString s), ("request", request)]

def response (s : ℕ) : Lean.Json := replyFor s (requestAt s)

private def emit (out : IO.FS.Stream) (s : ℕ) : IO Unit := do
  out.putStrLn (response s).compress
  out.flush

/-- Accept one canonical ASCII natural per LF or CRLF line. An unterminated final
number is accepted at EOF. Reading bytes also rejects malformed UTF-8 and embedded NUL. -/
def run (input out : IO.FS.Stream) : IO Unit := do
  let mut value : ℕ := 0
  let mut hasDigit := false
  let mut afterCR := false
  let invalid := IO.userError "expected one canonical ASCII decimal natural per line"
  repeat
    let bytes ← input.read 1
    if bytes.isEmpty then
      if afterCR then throw invalid
      if hasDigit then emit out value
      return
    let byte := bytes[0]!
    if byte == 10 then
      unless hasDigit do throw invalid
      emit out value
      value := 0
      hasDigit := false
      afterCR := false
    else if afterCR then
      throw invalid
    else if byte == 13 then
      unless hasDigit do throw invalid
      afterCR := true
    else if 48 ≤ byte && byte ≤ 57 then
      if hasDigit && value == 0 then throw invalid
      value := 10 * value + (byte.toNat - 48)
      hasDigit := true
    else
      throw invalid

end Topimatic.RequestCalendar
