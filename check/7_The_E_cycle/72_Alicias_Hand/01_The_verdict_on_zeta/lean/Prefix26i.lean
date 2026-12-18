import Proof.«6_The_C_cycle».«64_Collective_reception».A10_06_ClosedVerdict

open Topimatic Topimatic.PointOne

namespace Prefix26i

def decode (s : ℕ) : Option (RationalRequest × ℕ) := Encodable.decode s

example (s : ℕ) : decode s = requestAt s := rfl

def listing (entry : RationalRequest × ℕ) :=
  (entry.1.1, List.ofFn entry.1.2.1, List.ofFn entry.1.2.2, entry.2)

#eval (List.range 32).map fun s => (s, (decode s).map listing)

def probes :=
  [1302408906694924819487312308, 3216389776353381805189295008126412611678458956303081774]

#eval probes.map fun s => (s, (decode s).map listing)

def witness : RationalRequest := ⟨2, ![(14 : ℚ), 21], ![(1 : ℚ), -1]⟩

def witnessCode := Encodable.encode (witness, (73 : ℕ))

example : requestAt witnessCode = some (witness, 73) := Encodable.encodek _

#eval witnessCode
#eval (decode witnessCode).map listing

end Prefix26i
