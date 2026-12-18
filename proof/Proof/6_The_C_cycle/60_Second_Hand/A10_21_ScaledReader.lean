/- Second Hand (cycle C, reception); edge served: A10 (soundness of a checked reading).
Principal attachment: A10; location: Proof.
The generic reader of the pieces that declare their scale and their enclosure of `π`. The
piece carries `scale` (a power of two `2^k`), `pi_low` and `pi_high` (rationals enclosing
`1/(2π)`, as strings), and the fields of the generic format. The arithmetic is that of
`receive`, at the declared scale and with the declared enclosure; that the boxes and the
enclosure are right is the premise `CheckedCutAt.Sound`. Not imported by the path. -/
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_19_ScaledVerifier
import Lean.Data.Json

namespace Topimatic.ScaledPieces
open Lean AliciaContourPiece AliciaVerificationRectangle

/-- What the reader returns: the verification rectangle, the declared scale and enclosure, the checked cuts. -/
structure EvidenceAt where
  halfWidth : ℚ
  lo : ℚ
  k : ℕ
  piSpan : Span
  width_pos : 0 < halfWidth
  lo_pos : 0 < lo
  cuts : List (CheckedCutAt k piSpan halfWidth lo)

private def field (obj : Json) (key : String) : Option Json := (obj.getObjVal? key).toOption

private def ratField (obj : Json) (key : String) : Option ℚ := do
  parseRat (← (← field obj key).getStr?.toOption)

private def natField (obj : Json) (key : String) : Option ℕ := do
  (← field obj key).getNat?.toOption

private def readBox (v : Json) : Option Box := do
  let #[a,b,c,d] ← v.getArr?.toOption | none
  let box := Box.mk (← a.getInt?.toOption) (← b.getInt?.toOption)
    (← c.getInt?.toOption) (← d.getInt?.toOption)
  guard box.ordered
  return box

private def readPanel (v : Json) : Option Panel := do
  let #[a,b,c] ← v.getArr?.toOption | none
  return ⟨← readBox a, ← readBox b, ← readBox c⟩

/-- Read one cut at the declared scale and with the declared enclosure. -/
def readCutAt (k : ℕ) (π₀ : Span) (w a : ℚ) (perSide : ℕ) (obj : Json) :
    Option (CheckedCutAt k π₀ w a) := do
  guard (ratField obj "bottom" == some a)
  let top ← ratField obj "top"
  let sub ← natField obj "subdivisions"
  let count ← natField obj "count"
  let rows ← (← field obj "panels").getArr?.toOption
  let claimed ← readBox (← field obj "normalised_integral")
  let ps ← rows.toList.mapM readPanel
  guard (sumPanels ps == claimed)
  let blocks := perSide * sub
  if hb : 0 < blocks then
    if ha : a ≤ top then
      if hs : ∀ p ∈ ps, p.value.excludesZero = true then
        if hi : isolatesAt k (sumPanels ps) count then
          if len : ps.length = 4*blocks then
            let r ← recompute k π₀ (ps.zip (flows w a top blocks)) count
            return ⟨top, blocks, count, hb, ha, ⟨ps, hs, hi⟩, len, r⟩
          else none
        else none
      else none
    else none
  else none

/-- The reader. The scale is `2^k` for the `k` with `2^k = echelle`. -/
def receiveScaled (raw : String) : Option EvidenceAt := do
  let obj ← (Json.parse raw).toOption
  let e ← natField obj "scale"
  let k := Nat.log2 e
  guard (2 ^ k == e)
  let pb ← ratField obj "pi_low"
  let ph ← ratField obj "pi_high"
  guard (field obj "function_on_contour" == some (Json.str "(s-1)*zeta(s)"))
  guard (field obj "orientation" == some (Json.str "counterclockwise_from_bottom_left_corner"))
  let m ← field obj "verification_rectangle"
  let w ← ratField m "half_width"
  let lo ← ratField m "bottom"
  let cs ← (← field m "cuts").getArr?.toOption
  let declared ← cs.toList.mapM (fun j => do parseRat (← j.getStr?.toOption))
  let perSide ← natField obj "blocks_per_side"
  let contours ← (← field obj "contours").getArr?.toOption
  let cuts ← contours.toList.mapM (readCutAt k ⟨pb, ph⟩ w lo perSide)
  guard (cuts.map (·.top) == declared)
  if hw : 0 < w then
    if hl : 0 < lo then return ⟨w, lo, k, ⟨pb, ph⟩, hw, hl, cuts⟩ else none
  else none

end Topimatic.ScaledPieces
