/- Topimatics T15. Exact dyadic checks on the motor's two contour tables.
Principal attachment: T15; location: Proof. -/
import Mathlib.Tactic
import Lean.Data.Json

namespace Topimatic.AliciaContourPiece
open Lean

def scale : ℤ := 2 ^ 48

/-- Bounds are integer numerators with the common positive denominator `scale`. -/
structure Box where
  reLo : ℤ
  reHi : ℤ
  imLo : ℤ
  imHi : ℤ
  deriving BEq, DecidableEq, Repr

def Box.ordered (b : Box) : Bool := b.reLo ≤ b.reHi && b.imLo ≤ b.imHi

def Box.excludesZero (b : Box) : Bool :=
  b.reHi < 0 || 0 < b.reLo || b.imHi < 0 || 0 < b.imLo

def Box.contains (b : Box) (z : ℂ) : Prop :=
  b.reLo ≤ (scale : ℝ) * z.re ∧ (scale : ℝ) * z.re ≤ b.reHi ∧
  b.imLo ≤ (scale : ℝ) * z.im ∧ (scale : ℝ) * z.im ≤ b.imHi

theorem Box.ne_zero_of_contains {b : Box} {z : ℂ}
    (excluded : b.excludesZero) (inside : b.contains z) : z ≠ 0 := by
  rintro rfl
  simp [Box.contains] at inside
  simp only [Box.excludesZero, Bool.or_eq_true, decide_eq_true_eq] at excluded
  rcases excluded with ((h | h) | h) | h <;> exact_mod_cast (by omega : False)

def Box.add (a b : Box) : Box :=
  ⟨a.reLo + b.reLo, a.reHi + b.reHi, a.imLo + b.imLo, a.imHi + b.imHi⟩


structure Panel where
  value : Box
  derivative : Box
  contribution : Box
  deriving Repr

def sumPanels : List Panel → Box
  | [] => ⟨0, 0, 0, 0⟩
  | p :: ps => p.contribution.add (sumPanels ps)


def isolates (b : Box) (n : ℕ) : Prop :=
  ((n : ℤ)-1)*scale < b.reLo ∧ b.reLo ≤ (n : ℤ)*scale ∧
  (n : ℤ)*scale ≤ b.reHi ∧ b.reHi < ((n : ℤ)+1)*scale ∧ b.imLo ≤ 0 ∧ 0 ≤ b.imHi

instance (b : Box) (n : ℕ) : Decidable (isolates b n) := by unfold isolates; infer_instance

structure CheckedContour (count : ℕ) where
  panels : List Panel
  separated : ∀ p ∈ panels, p.value.excludesZero = true
  isolated : isolates (sumPanels panels) count

theorem CheckedContour.count_eq_of_enclosure {count : ℕ} (c : CheckedContour count) (n : ℕ)
    (inside : (sumPanels c.panels).contains (n : ℂ)) : n = count := by
  obtain ⟨lo,hi,_,_⟩ := inside
  obtain ⟨a,_,_,b,_,_⟩ := c.isolated
  have hl : (sumPanels c.panels).reLo ≤ scale * (n : ℤ) := by exact_mod_cast lo
  have hu : scale * (n : ℤ) ≤ (sumPanels c.panels).reHi := by exact_mod_cast hi
  norm_num [scale, sub_mul, add_mul] at a b hl hu
  omega

structure CheckedPiece where
  parent : CheckedContour 2
  lower : CheckedContour 1
  parent_length : parent.panels.length = 512
  lower_length : lower.panels.length = 128

private def parseBox (v : Json) : Option Box := do
  let #[a,b,c,d] ← v.getArr?.toOption | none
  let box := Box.mk (← a.getInt?.toOption) (← b.getInt?.toOption)
    (← c.getInt?.toOption) (← d.getInt?.toOption)
  guard box.ordered
  return box

private def parsePanel (v : Json) : Option Panel := do
  let #[a,b,c] ← v.getArr?.toOption | none
  return ⟨← parseBox a, ← parseBox b, ← parseBox c⟩

private def readContour (obj : Json) (top : String) (subdivisions count : ℕ) :
    Option {c : CheckedContour count // c.panels.length = 4*16*subdivisions} := do
  let rows ← (obj.getObjVal? "panels").toOption
  let bounds ← (obj.getObjVal? "normalised_integral").toOption
  guard <| obj == Json.mkObj [("bottom", "20"), ("top", top), ("subdivisions", toJson subdivisions),
    ("count", toJson count), ("panels", rows), ("normalised_integral", bounds)]
  let arr ← rows.getArr?.toOption
  let ps ← arr.toList.mapM parsePanel
  let claimed ← parseBox bounds
  guard (sumPanels ps == claimed)
  if len : ps.length = 4*16*subdivisions then
    if hs : ∀ p ∈ ps, p.value.excludesZero = true then
      if hi : isolates (sumPanels ps) count then return ⟨⟨ps, hs, hi⟩, len⟩ else none
    else none
  else none

/-- Accept the exact verification rectangle and the two arithmetically consistent tables. -/
def readPiece (expectedSource : Json) (raw : String) : Option CheckedPiece := do
  let obj ← (Json.parse raw).toOption
  let contours ← (obj.getObjVal? "contours").toOption
  guard <| obj == Json.mkObj [("source", expectedSource), ("scale", toJson scale),
    ("function_on_contour", "(s-1)*zeta(s)"), ("orientation", "counterclockwise_from_bottom_left_corner"),
    ("blocks_per_side", toJson 16), ("anchor", toJson ["20", "23"]), ("degree", toJson 120),
    ("prime_cutoff", toJson 200000), ("bits", toJson 384), ("prime_powers", toJson 18120),
    ("contours", contours)]
  let #[parent,lower] ← contours.getArr?.toOption | none
  let parent ← readContour parent "26" 8 2
  let lower ← readContour lower "23" 2 1
  return ⟨parent.val, lower.val, parent.property, lower.property⟩

end Topimatic.AliciaContourPiece
