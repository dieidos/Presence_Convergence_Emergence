import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.Basic

namespace AliciaPowerCopies

theorem first_slot_in_power {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z)
    (n k : ℕ) (positive : 0 < n) :
    n * k < analyticOrderNatAt (f ^ n) z ↔ k < analyticOrderNatAt f z := by
  rw [analyticOrderNatAt_pow hf, nsmul_eq_mul]
  exact Nat.mul_lt_mul_left positive

/-- Every slot belongs to a block of n in the chosen zero-based numbering. -/
theorem power_slot {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z)
    (n j : ℕ) (hn : 0 < n) :
    j < analyticOrderNatAt (f ^ n) z ↔ j / n < analyticOrderNatAt f z := by
  rw [analyticOrderNatAt_pow hf, nsmul_eq_mul, Nat.div_lt_iff_lt_mul hn, Nat.mul_comm]
  simp

theorem cube_slot {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) (j : ℕ) :
    j < analyticOrderNatAt (f ^ 3) z ↔ j / 3 < analyticOrderNatAt f z :=
  power_slot hf 3 j (by decide)

#print axioms first_slot_in_power
/-- Reconstruct the imposed slot from its source slot and position in the block. -/
theorem slot_return (j n : ℕ) : n * (j / n) + j % n = j := by
  simpa [Nat.add_comm] using Nat.mod_add_div j n

#print axioms slot_return
#print axioms power_slot
#print axioms cube_slot

end AliciaPowerCopies

/-- Check the archived engine replay against Lean natural-number arithmetic. The two
journals are in `power_copies/`; the second is read with `--return`. -/
def main (args : List String) : IO Unit := do
  let (path, returning) ← match args with
    | [path] => pure (path, false)
    | [path, "--return"] => pure (path, true)
    | _ => throw (IO.userError "expected replay journal path [--return]")
  let journal ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile path))
  let mut source := ""
  for k in (if returning then [2, 3, 4] else [3, 4]) do
    let replay ← IO.ofExcept (journal.getObjVal? (toString k))
    let receipt ← IO.ofExcept (replay.getObjVal? "recomputed_receipt")
    let request ← IO.ofExcept (receipt.getObjVal? "request")
    let n ← IO.ofExcept (request.getObjValAs? Nat "power")
    let copy ← IO.ofExcept (request.getObjValAs? Nat "copy")
    let order ← IO.ofExcept (receipt.getObjValAs? Nat "source_order")
    let sourceCopy ← IO.ofExcept (receipt.getObjValAs? Nat "human_source_copy")
    let slot ← IO.ofExcept (receipt.getObjValAs? Nat "lean_index")
    let verdict ← IO.ofExcept (receipt.getObjValAs? String "decision")
    let sealed ← IO.ofExcept (replay.getObjValAs? Bool "second_seal_verified")
    let expected := if k - 1 < n * order then "copy_welcomed" else "copy_absent"
    unless sealed && n == 3 && copy == k && order == 1 && slot == k - 1 &&
        sourceCopy == slot / n + 1 && verdict == expected do
      throw (IO.userError s!"disagreement on copy {k}")
    if returning then
      let evidence ← IO.ofExcept (receipt.getObjVal? "euclidean_return")
      let r ← IO.ofExcept (evidence.getObjValAs? Nat "remainder")
      let recovered ← IO.ofExcept (evidence.getObjValAs? Nat "reconstructed_copy")
      let hash ← IO.ofExcept (request.getObjValAs? String "source_sha256")
      unless hash.length == 64 && (source.isEmpty || source == hash) && r == slot % n &&
          r < n && recovered == n * (sourceCopy - 1) + r + 1 && recovered == copy do
        throw (IO.userError s!"invalid return for copy {k}")
      source := hash
    IO.println s!"ζ³ {copy} / ζ {sourceCopy} : {verdict}"

