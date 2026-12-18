/- Principal attachment: T8; location: Proof.
Finite application of the blessing calculation to two readings on named fields. -/
import Proof.«6_The_C_cycle».«61_Alicias_classes».T08_11_Blessing

/-! A local mirror compares two readings of one utterance or one control pair.
Only occurrences active at either endpoint belong to its block. -/
namespace Topimatic.AliciaReadingMirror
open AliciaBlessingAudit TopimaticsClosure

variable {K V : Type*} [DecidableEq K] [DecidableEq V]

def occurrence (a : K → V) (k : K) : K × V := (k, a k)

def block [Fintype K] (a b : K → V) : Finset (K × V) :=
  Finset.univ.image (occurrence a) ∪ Finset.univ.image (occurrence b)

theorem mem_block [Fintype K] (a b : K → V) (k : K) (v : V) :
    (k,v) ∈ block a b ↔ v = a k ∨ v = b k := by
  simp [block, occurrence, eq_comm]

def mirror (a b : K → V) (p : K × V) : K × V :=
  (p.1, Equiv.swap (a p.1) (b p.1) p.2)

omit [DecidableEq K] in
theorem involutive (a b : K → V) : Function.Involutive (mirror a b) := by
  rintro ⟨k,v⟩
  simp [mirror]

theorem stable [Fintype K] (a b : K → V) : Stable (mirror a b) (block a b) := by
  rintro ⟨k,v⟩ h
  rcases (mem_block a b k v).mp h with h | h <;> subst v <;> simp [mirror, mem_block]

/-- The fixed labels are exactly the common named values, including an open value. -/
theorem blessed_named [Fintype K] (a b : K → V) (k : K) (v : V) :
    (k,v) ∈ fixedPart (mirror a b) (block a b) ↔ v = a k ∧ a k = b k := by
  rw [fixedPart, Finset.mem_filter, mem_block]
  constructor
  · rintro ⟨h,hfix⟩
    rcases h with h | h <;> subst v <;> simp_all [mirror, eq_comm]
  · rintro ⟨rfl,h⟩
    simp [mirror,h]

theorem tate_card [Fintype K] (a b : K → V) :
    Nat.card (MirrorTate.H0 (onBlock (mirror a b) (block a b) (stable a b))) =
        2 ^ (Finset.univ.filter (fun k => a k = b k)).card := by
  rw [part_cohomology_card _ (involutive a b) _ (stable a b)]
  have parts : fixedPart (mirror a b) (block a b) =
      (Finset.univ.filter (fun k => a k = b k)).image (occurrence a) := by
    ext ⟨k,v⟩
    simp [blessed_named, occurrence, and_comm, eq_comm]
  rw [parts, Finset.card_image_of_injective]
  intro x y h
  exact congrArg Prod.fst h

/-- Both values are kept on a changed field, in time order. -/
def receipt (a b : K → V) (k : K) : Option (V × V) :=
  if a k = b k then none else some (a k, b k)

def applyEntry (old : V) : Option (V × V) → Option V
  | none => some old
  | some (v,w) => if old = v then some w else none

omit [DecidableEq K] in
theorem replay (a b : K → V) (k : K) :
    applyEntry (a k) (receipt a b k) = some (b k) ∧
    applyEntry (b k) ((receipt a b k).map Prod.swap) = some (a k) := by
  by_cases h : a k = b k <;> simp [applyEntry, receipt, h]


end Topimatic.AliciaReadingMirror
