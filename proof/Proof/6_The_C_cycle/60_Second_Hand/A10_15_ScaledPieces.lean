/- Second Hand (cycle C, reception); edge served: A10 (soundness of a checked reading).
Principal attachment: A10; location: Proof.
The arithmetic of the reader with its two precisions as parameters: the scale `2^k` of the
dyadic boxes and an enclosure of `1/(2π)` declared by the piece; that this enclosure is
right is a premise, like the soundness of the boxes. The boxes, panels and spans of
`AliciaContourPiece` are reused as they stand; what depends on the scale (containment,
isolation, the spans read from a box, the outward rounding) and on the enclosure of `π`
(the recomputed quotient) is restated here. At `k = 48` with the enclosure
`[1/(2·3.1416), 1/(2·3.1415)]`, it is the reader of `T15_29_AliciaPanelQuotient`.
Not imported by the path. -/
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_29_AliciaPanelQuotient

namespace Topimatic.ScaledPieces
open Complex AliciaContourPiece

/-- The common denominator `2^k`. -/
def sc (k : ℕ) : ℤ := 2 ^ k

theorem sc_pos (k : ℕ) : 0 < sc k := by unfold sc; positivity

/-- A box holds `z` at scale `2^k`. -/
def containsAt (k : ℕ) (b : Box) (z : ℂ) : Prop :=
  b.reLo ≤ (sc k : ℝ) * z.re ∧ (sc k : ℝ) * z.re ≤ b.reHi ∧
  b.imLo ≤ (sc k : ℝ) * z.im ∧ (sc k : ℝ) * z.im ≤ b.imHi


theorem ne_zero_of_containsAt {k : ℕ} {b : Box} {z : ℂ}
    (excluded : b.excludesZero) (inside : containsAt k b z) : z ≠ 0 := by
  rintro rfl
  simp [containsAt] at inside
  simp only [Box.excludesZero, Bool.or_eq_true, decide_eq_true_eq] at excluded
  rcases excluded with ((h | h) | h) | h <;> exact_mod_cast (by omega : False)

/-- The real and imaginary spans read from a box at scale `2^k`. -/
def reSpan (k : ℕ) (b : Box) : Span := ⟨b.reLo / sc k, b.reHi / sc k⟩
def imSpan (k : ℕ) (b : Box) : Span := ⟨b.imLo / sc k, b.imHi / sc k⟩

theorem contains_parts {k : ℕ} {b : Box} {z : ℂ} (h : containsAt k b z) :
    (reSpan k b).contains z.re ∧ (imSpan k b).contains z.im := by
  rcases h with ⟨a, b', c, d⟩
  have pos : (0 : ℝ) < sc k := by exact_mod_cast sc_pos k
  simpa [Span.contains, reSpan, imSpan, div_le_iff₀ pos, le_div_iff₀ pos, mul_comm] using
    And.intro (And.intro a b') (And.intro c d)


/-- Real part of `dz·f'/f/(2πi)`, recomputed from the two input boxes at scale `2^k`,
with the declared enclosure `π₀` of `1/(2π)`. -/
def qBound (k : ℕ) (π₀ : Span) (p : Panel) (flow : Flow) : Option Span := do
  let a := reSpan k p.value
  let b := imSpan k p.value
  let x := reSpan k p.derivative
  let y := imSpan k p.derivative
  let denom := a.sq.add b.sq
  guard (0 < denom.lo)
  let dot := (x.mul a).add (y.mul b)
  let cross := (y.mul a).add (x.mul b).neg
  let oriented := ((Span.point flow.re).mul cross).add ((Span.point flow.im).mul dot)
  return (oriented.mul denom.invPos).mul π₀

private theorem real_integrand (flow : Flow) (z w : ℂ) :
    (flow.complex * (w/z) / (2 * (Real.pi : ℂ) * I)).re =
    (((flow.re : ℝ)*(w.im*z.re - w.re*z.im) + (flow.im : ℝ)*(w.re*z.re + w.im*z.im)) *
    (z.re*z.re + z.im*z.im)⁻¹) * (1/(2*Real.pi)) := by
  simp [Flow.complex, Complex.mul_re, Complex.mul_im,
    Complex.normSq_apply, div_eq_mul_inv, mul_inv_rev]
  field_simp [Real.pi_ne_zero]
  ring

theorem qBound_sound {k : ℕ} {π₀ : Span} (hπ : π₀.contains (1 / (2 * Real.pi)))
    {p : Panel} {flow : Flow} {s : Span} {z w : ℂ}
    (checked : qBound k π₀ p flow = some s) (hz : containsAt k p.value z)
    (hw : containsAt k p.derivative w) :
    s.contains (flow.complex * (w/z) / (2 * (Real.pi : ℂ) * I)).re := by
  obtain ⟨a, b⟩ := contains_parts hz
  obtain ⟨x, y⟩ := contains_parts hw
  have d := Span.contains_add (Span.contains_sq a) (Span.contains_sq b)
  by_cases positive : 0 < ((reSpan k p.value).sq.add (imSpan k p.value).sq).lo
  · simp [qBound, positive, guard] at checked
    subst s
    rw [real_integrand, sub_eq_add_neg]
    apply Span.contains_mul _ hπ
    apply Span.contains_mul _ (Span.contains_invPos d positive)
    apply Span.contains_add
    · exact Span.contains_mul (Span.contains_point _) (Span.contains_add
        (Span.contains_mul y a) (Span.contains_neg (Span.contains_mul x b)))
    · exact Span.contains_mul (Span.contains_point _) (Span.contains_add
        (Span.contains_mul x a) (Span.contains_mul y b))
  · simp [qBound, positive, guard] at checked

/-- Outward rounding to the denominator `2^k`. -/
def snap (k : ℕ) (s : Span) : Span :=
  ⟨(⌊s.lo * sc k⌋ : ℤ) / sc k, (⌈s.hi * sc k⌉ : ℤ) / sc k⟩

theorem contains_snap {k : ℕ} {s : Span} {x : ℝ} (h : s.contains x) : (snap k s).contains x := by
  have pos : (0 : ℚ) < sc k := by exact_mod_cast sc_pos k
  have lo : (snap k s).lo ≤ s.lo := (div_le_iff₀ pos).mpr (Int.floor_le _)
  have hi : s.hi ≤ (snap k s).hi := (le_div_iff₀ pos).mpr (Int.le_ceil _)
  exact ⟨(Rat.cast_le.mpr lo).trans h.1, h.2.trans (Rat.cast_le.mpr hi)⟩

def sumQBound (k : ℕ) (π₀ : Span) : List (Panel × Flow) → Option Span
  | [] => some (Span.point 0)
  | (p, f) :: ps => do
    let b ← qBound k π₀ p f
    let rest ← sumQBound k π₀ ps
    return (snap k b).add rest

theorem sumQBound_sound {k : ℕ} {π₀ : Span} {pairs : List (Panel × Flow)} {terms : List ℝ}
    {s : Span}
    (sound : List.Forall₂
      (fun pf x => ∀ b, qBound k π₀ pf.1 pf.2 = some b → b.contains x) pairs terms)
    (checked : sumQBound k π₀ pairs = some s) : s.contains terms.sum := by
  induction sound generalizing s with
  | nil =>
    simp [sumQBound] at checked
    subst s
    simp [Span.point, Span.contains]
  | @cons pf x pairs terms ht _ ih =>
    cases hb : qBound k π₀ pf.1 pf.2 with
    | none => simp [sumQBound, hb] at checked
    | some b =>
      cases hr : sumQBound k π₀ pairs with
      | none => simp [sumQBound, hb, hr] at checked
      | some rest =>
        simp [sumQBound, hb, hr] at checked
        subst s
        exact Span.contains_add (contains_snap (ht _ hb)) (ih hr)

/-- The archived column of contributions isolates the count, at scale `2^k`. -/
def isolatesAt (k : ℕ) (b : Box) (n : ℕ) : Prop :=
  ((n : ℤ)-1)*sc k < b.reLo ∧ b.reLo ≤ (n : ℤ)*sc k ∧
  (n : ℤ)*sc k ≤ b.reHi ∧ b.reHi < ((n : ℤ)+1)*sc k ∧ b.imLo ≤ 0 ∧ 0 ≤ b.imHi

instance (k : ℕ) (b : Box) (n : ℕ) : Decidable (isolatesAt k b n) := by
  unfold isolatesAt; infer_instance

structure CheckedContourAt (k : ℕ) (count : ℕ) where
  panels : List Panel
  separated : ∀ p ∈ panels, p.value.excludesZero = true
  isolated : isolatesAt k (sumPanels panels) count

structure Recomputed (k : ℕ) (π₀ : Span) (pairs : List (Panel × Flow)) (count : ℕ) where
  span : Span
  sum_eq : sumQBound k π₀ pairs = some span
  isolated : span.isolatesNat count

def recompute (k : ℕ) (π₀ : Span) (pairs : List (Panel × Flow)) (n : ℕ) :
    Option (Recomputed k π₀ pairs n) :=
  match h : sumQBound k π₀ pairs with
  | none => none
  | some s => if hi : s.isolatesNat n then some ⟨s, h, hi⟩ else none

end Topimatic.ScaledPieces
