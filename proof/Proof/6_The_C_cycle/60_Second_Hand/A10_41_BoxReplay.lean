/- Second Hand (cycle C, reception); edge served: A10 (soundness of a checked reading), with T15 for
the panels of Alicia's Hand.
Principal attachment: A10; location: Proof.
Used by the 33 anchors: none.
Box check, step 10: the replay. The bytes of a piece written as one natural-number literal per
panel, and the test of a single panel of a piece, for the replay of a random draw. -/
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_40_BoxGate

open Set Filter Topology

namespace Topimatic.BoxCheck
open Topimatic.AliciaContourPiece Topimatic.ScaledPieces Topimatic.AliciaContourPanels
  Topimatic.AliciaVerificationRectangle EulerMaclaurin

/-! ### Bytes from literals -/

/-- The `n` low bytes of `x`, least significant first. -/
def unpack : ℕ → ℕ → List UInt8
  | 0, _ => []
  | n + 1, x => UInt8.ofNat (x % 256) :: unpack n (x / 256)

/-- The bytes of a list of chunks `(length, little-endian value)`. -/
def bytesOf : List (ℕ × ℕ) → List UInt8
  | [] => []
  | (n, x) :: r => unpack n x ++ bytesOf r

/-! ### One panel of a piece -/

/-- Start and step of side `m` (counter-clockwise from the lower left corner), `n` panels. -/
def sideData (w a top : ℚ) (n : ℕ) : ℕ → ℚ × ℚ × ℚ × ℚ
  | 0 => (1 / 2 - w, a, 2 * w / n, 0)
  | 1 => (1 / 2 + w, a, 0, (top - a) / n)
  | 2 => (1 / 2 + w, top, -(2 * w) / n, 0)
  | _ => (1 / 2 - w, top, 0, -(top - a) / n)

/-- The test of panel `i` of a cut, computed at its own centre. -/
def panelOkAt (pr : Params) (ord k : ℕ) (π₀ : Span) (w a top : ℚ) (n : ℕ) (ps : List Panel)
    (i : ℕ) : Bool :=
  decide (0 < pr.K) && decide (ord ≤ 1) && decide (1 ≤ pr.M) && decide (1 ≤ pr.N) &&
    decide (pr.kk ≠ 0) && decide (0 < pr.d) && (piOkB π₀.lo π₀.hi || piOkP pr.P pr.np π₀.lo π₀.hi) && decide (0 < n) &&
    match ps[i]? with
    | some p =>
      sideOk pr ord k
        ((sideData w a top n (i / n)).1 + (i % n : ℕ) * (sideData w a top n (i / n)).2.2.1)
        ((sideData w a top n (i / n)).2.1 + (i % n : ℕ) * (sideData w a top n (i / n)).2.2.2)
        (sideData w a top n (i / n)).2.2.1 (sideData w a top n (i / n)).2.2.2 [p]
    | none => false

/-- **One panel.** If its test passes, its boxes hold the function and its derivative at every
point `start + (i % n + t)·step`, `t ∈ [0, 1]`, of side `i / n`, and the declared enclosure holds
`1/(2π)`. -/
theorem panelOkAt_sound {pr : Params} {ord k : ℕ} {π₀ : Span} {w a top : ℚ} {n : ℕ}
    {ps : List Panel} {i : ℕ} (hok : panelOkAt pr ord k π₀ w a top n ps i = true) :
    π₀.contains (1 / (2 * Real.pi)) ∧ ∃ p, ps[i]? = some p ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      containsAt k p.value (zrD ord
        (qc (sideData w a top n (i / n)).1 (sideData w a top n (i / n)).2.1 +
          (((i % n : ℕ) + t : ℝ) : ℂ) *
            qc (sideData w a top n (i / n)).2.2.1 (sideData w a top n (i / n)).2.2.2)) ∧
      containsAt k p.derivative (zrD (ord + 1)
        (qc (sideData w a top n (i / n)).1 (sideData w a top n (i / n)).2.1 +
          (((i % n : ℕ) + t : ℝ) : ℂ) *
            qc (sideData w a top n (i / n)).2.2.1 (sideData w a top n (i / n)).2.2.2)) := by
  simp only [panelOkAt, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hK, hord⟩, hM⟩, hN⟩, hkk⟩, hd⟩, hpi⟩, _⟩, hside⟩ := hok
  have hpi' : π₀.contains (1 / (2 * Real.pi)) := by
    rcases Bool.or_eq_true_iff.mp hpi with h | h
    · exact piOkB_sound h
    · exact piOkP_sound h
  refine ⟨hpi', ?_⟩
  cases hp : ps[i]? with
  | none => rw [hp] at hside; exact absurd hside (by simp)
  | some p =>
    rw [hp] at hside
    refine ⟨p, rfl, fun t ht => ?_⟩
    have key := sideOk_sound hK hord hM hN hkk hd hside 0 (by simp) ht
    have e : ∀ sx sy hx hy : ℚ, ∀ j : ℕ,
        qc (sx + (j : ℚ) * hx) (sy + (j : ℚ) * hy) + (((0 : ℕ) + t : ℝ) : ℂ) * qc hx hy =
          qc sx sy + (((j : ℕ) + t : ℝ) : ℂ) * qc hx hy := by
      intro sx sy hx hy j
      apply Complex.ext <;> simp [qc] <;> ring
    simp only [List.getElem_cons_zero] at key
    rw [e] at key
    exact key

/-- The test of panel `i` of a binary piece of `(s-1)ζ(s)`. -/
def VerifyPanelBinWith (pr : Params) (bytes : ByteArray) (i : ℕ) : Bool :=
  match decCut bytes.data.toList with
  | some (w, a, k, π₀, top, blocks, _, ps) => panelOkAt pr 0 k π₀ w a top blocks ps i
  | none => false

/-- The test of panel `i` of a binary piece of the derivative (label « DZ »). -/
def VerifyPanelDerivWith (pr : Params) (bytes : ByteArray) (i : ℕ) : Bool :=
  match bytes.data.toList with
  | 0x44 :: 0x5A :: rest =>
    match decCut rest with
    | some (w, a, k, π₀, top, blocks, _, ps) => panelOkAt pr 1 k π₀ w a top blocks ps i
    | none => false
  | _ => false

end Topimatic.BoxCheck

