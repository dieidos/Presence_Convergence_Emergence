/- Second Hand (cycle C, reception); edge served: A10 (integrity of a receipt).
Principal attachment: A10; location: Proof.
A minimal binary format for a cut, with a writer and a reader whose round trip is proved:
`relire (dessiner ℓ) = ℓ`. Natural numbers are written in base 128 (seven bits per byte, the
high bit marks continuation), integers through the even/odd folding of their sign, rationals as
numerator and denominator, lists with their length first. The reader `receiveBin` redoes the
checks of the generic reader (positive panels, height above the base, boxes excluding zero,
isolation of the archived column, length, recomputed span) at the declared scale and with
the declared enclosure of `1/(2π)`; it reads back every checked cut that has been written
(`receiveBin_encode`). Not imported by the path. -/
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_19_ScaledVerifier

namespace Topimatic.ScaledPieces
open AliciaContourPiece AliciaVerificationRectangle

/-! ## Natural numbers, integers, rationals -/

def encNat (n : ℕ) : List UInt8 :=
  if n < 128 then [UInt8.ofNat n] else UInt8.ofNat (n % 128 + 128) :: encNat (n / 128)
termination_by n
decreasing_by omega

def decNat : List UInt8 → Option (ℕ × List UInt8)
  | [] => none
  | b :: rest =>
    if b.toNat < 128 then some (b.toNat, rest)
    else match decNat rest with
      | some (m, r) => some (b.toNat - 128 + 128 * m, r)
      | none => none

theorem decNat_encNat (n : ℕ) (rest : List UInt8) :
    decNat (encNat n ++ rest) = some (n, rest) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [encNat]
    by_cases h : n < 128
    · have hs : n < UInt8.size := by simp [UInt8.size]; omega
      simp [h, decNat, UInt8.toNat_ofNat_of_lt' hs]
    · have hs : n % 128 + 128 < UInt8.size := by simp [UInt8.size]; omega
      have hd : n / 128 < n := Nat.div_lt_self (by omega) (by norm_num)
      simp only [h, if_false, List.cons_append, decNat, UInt8.toNat_ofNat_of_lt' hs,
        ih (n / 128) hd]
      have : ¬ (n % 128 + 128 < 128) := by omega
      simp only [this, if_false, Option.some.injEq, Prod.mk.injEq, and_true]
      omega

def foldInt (z : ℤ) : ℕ := if 0 ≤ z then 2 * z.toNat else 2 * (-z).toNat - 1

def unfoldInt (m : ℕ) : ℤ := if m % 2 = 0 then ((m / 2 : ℕ) : ℤ) else -(((m + 1) / 2 : ℕ) : ℤ)

theorem unfoldInt_foldInt (z : ℤ) : unfoldInt (foldInt z) = z := by
  unfold foldInt unfoldInt
  by_cases h : 0 ≤ z
  · simp only [h, if_true]
    have : 2 * z.toNat % 2 = 0 := by omega
    simp only [this, if_true]
    omega
  · simp only [h, if_false]
    have : (2 * (-z).toNat - 1) % 2 ≠ 0 := by omega
    simp only [this, if_false]
    omega

def encInt (z : ℤ) : List UInt8 := encNat (foldInt z)

def decInt (bs : List UInt8) : Option (ℤ × List UInt8) := do
  let (m, r) ← decNat bs
  return (unfoldInt m, r)

theorem decInt_encInt (z : ℤ) (rest : List UInt8) :
    decInt (encInt z ++ rest) = some (z, rest) := by
  simp [decInt, encInt, decNat_encNat, unfoldInt_foldInt]

def encRat (q : ℚ) : List UInt8 := encInt q.num ++ encNat q.den

def decRat (bs : List UInt8) : Option (ℚ × List UInt8) := do
  let (z, r) ← decInt bs
  let (d, r) ← decNat r
  return ((z : ℚ) / d, r)

theorem decRat_encRat (q : ℚ) (rest : List UInt8) :
    decRat (encRat q ++ rest) = some (q, rest) := by
  simp [decRat, encRat, List.append_assoc, decInt_encInt, decNat_encNat, Rat.num_div_den]

/-! ## Boxes, panels, lists -/

def encBox (b : Box) : List UInt8 :=
  encInt b.reLo ++ (encInt b.reHi ++ (encInt b.imLo ++ encInt b.imHi))

def decBox (bs : List UInt8) : Option (Box × List UInt8) := do
  let (a, r) ← decInt bs
  let (b, r) ← decInt r
  let (c, r) ← decInt r
  let (d, r) ← decInt r
  return (⟨a, b, c, d⟩, r)

theorem decBox_encBox (b : Box) (rest : List UInt8) :
    decBox (encBox b ++ rest) = some (b, rest) := by
  simp [decBox, encBox, List.append_assoc, decInt_encInt]

def encPanel (p : Panel) : List UInt8 :=
  encBox p.value ++ (encBox p.derivative ++ encBox p.contribution)

def decPanel (bs : List UInt8) : Option (Panel × List UInt8) := do
  let (a, r) ← decBox bs
  let (b, r) ← decBox r
  let (c, r) ← decBox r
  return (⟨a, b, c⟩, r)

theorem decPanel_encPanel (p : Panel) (rest : List UInt8) :
    decPanel (encPanel p ++ rest) = some (p, rest) := by
  simp [decPanel, encPanel, List.append_assoc, decBox_encBox]

def encPanels : List Panel → List UInt8
  | [] => []
  | p :: ps => encPanel p ++ encPanels ps

def decPanels : ℕ → List UInt8 → Option (List Panel × List UInt8)
  | 0, r => some ([], r)
  | n + 1, r => do
    let (p, r) ← decPanel r
    let (ps, r) ← decPanels n r
    return (p :: ps, r)

theorem decPanels_encPanels (ps : List Panel) (rest : List UInt8) :
    decPanels ps.length (encPanels ps ++ rest) = some (ps, rest) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp [decPanels, encPanels, List.append_assoc, decPanel_encPanel, ih]

/-! ## A cut -/

/-- Write a cut: half-width, base, scale exponent, enclosure of `1/(2π)`, height, panels per
side, count, number of panels, panels. -/
def encCut (w a : ℚ) (k : ℕ) (π₀ : Span) (top : ℚ) (blocks count : ℕ) (ps : List Panel) :
    List UInt8 :=
  encRat w ++ (encRat a ++ (encNat k ++ (encRat π₀.lo ++ (encRat π₀.hi ++ (encRat top ++
    (encNat blocks ++ (encNat count ++ (encNat ps.length ++ encPanels ps))))))))

def decCut (bs : List UInt8) :
    Option (ℚ × ℚ × ℕ × Span × ℚ × ℕ × ℕ × List Panel) := do
  let (w, r) ← decRat bs
  let (a, r) ← decRat r
  let (k, r) ← decNat r
  let (pl, r) ← decRat r
  let (ph, r) ← decRat r
  let (top, r) ← decRat r
  let (blocks, r) ← decNat r
  let (count, r) ← decNat r
  let (n, r) ← decNat r
  let (ps, _) ← decPanels n r
  return (w, a, k, ⟨pl, ph⟩, top, blocks, count, ps)

theorem decCut_encCut (w a : ℚ) (k : ℕ) (π₀ : Span) (top : ℚ) (blocks count : ℕ)
    (ps : List Panel) :
    decCut (encCut w a k π₀ top blocks count ps) = some (w, a, k, π₀, top, blocks, count, ps) := by
  have h := decPanels_encPanels ps []
  rw [List.append_nil] at h
  simp [decCut, encCut, decRat_encRat, decNat_encNat, h]

/-- Rebuild a checked cut from its data, redoing every check of the generic reader. -/
def mkCut (k : ℕ) (π₀ : Span) (w a top : ℚ) (blocks count : ℕ) (ps : List Panel) :
    Option (CheckedCutAt k π₀ w a) :=
  if hb : 0 < blocks then
    if ha : a ≤ top then
      if hs : ∀ p ∈ ps, p.value.excludesZero = true then
        if hi : isolatesAt k (sumPanels ps) count then
          if len : ps.length = 4 * blocks then
            match recompute k π₀ (ps.zip (flows w a top blocks)) count with
            | some r => some ⟨top, blocks, count, hb, ha, ⟨ps, hs, hi⟩, len, r⟩
            | none => none
          else none
        else none
      else none
    else none
  else none

theorem recompute_some {k : ℕ} {π₀ : Span} {pairs : List (Panel × Flow)} {n : ℕ}
    (r : Recomputed k π₀ pairs n) : ∃ r', recompute k π₀ pairs n = some r' := by
  unfold recompute
  split
  · next h => rw [r.sum_eq] at h; cases h
  · next s h =>
    rw [r.sum_eq] at h
    cases h
    exact ⟨_, dif_pos r.isolated⟩

theorem mkCut_of {k : ℕ} {π₀ : Span} {w a : ℚ} (c : CheckedCutAt k π₀ w a) :
    ∃ c', mkCut k π₀ w a c.top c.blocks c.count c.contour.panels = some c' ∧
      c'.top = c.top ∧ c'.blocks = c.blocks ∧ c'.count = c.count ∧
      c'.contour.panels = c.contour.panels := by
  obtain ⟨r', hr'⟩ := recompute_some c.recomputed
  refine ⟨⟨c.top, c.blocks, c.count, c.positive, c.above,
    ⟨c.contour.panels, c.contour.separated, c.contour.isolated⟩, c.length, r'⟩,
    ?_, rfl, rfl, rfl, rfl⟩
  unfold mkCut
  rw [dif_pos c.positive, dif_pos c.above, dif_pos c.contour.separated,
    dif_pos c.contour.isolated, dif_pos c.length]
  simp only [hr']

/-- What the binary reader returns. -/
structure EvidenceBin where
  w : ℚ
  a : ℚ
  k : ℕ
  piSpan : Span
  width_pos : 0 < w
  lo_pos : 0 < a
  cut : CheckedCutAt k piSpan w a

/-- The binary reader. -/
def receiveBin (bs : List UInt8) : Option EvidenceBin := do
  let (w, a, k, π₀, top, blocks, count, ps) ← decCut bs
  if hw : 0 < w then
    if ha : 0 < a then
      match mkCut k π₀ w a top blocks count ps with
      | some c => some ⟨w, a, k, π₀, hw, ha, c⟩
      | none => none
    else none
  else none

/-- The bytes of a checked cut. -/
def encodeCut {k : ℕ} {π₀ : Span} {w a : ℚ} (c : CheckedCutAt k π₀ w a) : List UInt8 :=
  encCut w a k π₀ c.top c.blocks c.count c.contour.panels

/-- **Round trip.** The binary reader reads back every checked cut that has been written, with
the same verification rectangle, scale, enclosure, height, panels per side, count and panels. -/
theorem receiveBin_encode {k : ℕ} {π₀ : Span} {w a : ℚ} (hw : 0 < w) (ha : 0 < a)
    (c : CheckedCutAt k π₀ w a) :
    ∃ c' : CheckedCutAt k π₀ w a, receiveBin (encodeCut c) = some ⟨w, a, k, π₀, hw, ha, c'⟩ ∧
      c'.top = c.top ∧ c'.blocks = c.blocks ∧ c'.count = c.count ∧
      c'.contour.panels = c.contour.panels := by
  obtain ⟨c', hc', ht, hb, hn, hp⟩ := mkCut_of c
  refine ⟨c', ?_, ht, hb, hn, hp⟩
  unfold receiveBin encodeCut
  rw [decCut_encCut]
  simp only [Option.bind_eq_bind, Option.bind_some, dif_pos hw, dif_pos ha, hc']

/-- Soundness depends only on the fields that the round trip keeps. -/
theorem sound_of_fields {k : ℕ} {π₀ : Span} {w a : ℚ} (c c' : CheckedCutAt k π₀ w a)
    (ht : c'.top = c.top) (hb : c'.blocks = c.blocks)
    (hp : c'.contour.panels = c.contour.panels) (h : c.Sound) : c'.Sound := by
  unfold CheckedCutAt.Sound at h ⊢
  rw [ht, hb, hp]
  exact h

end Topimatic.ScaledPieces
