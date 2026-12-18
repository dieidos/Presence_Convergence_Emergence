/- Second Hand (cycle C, reception); edge served: A10 (soundness of a checked reading), with T15 for
the panels of Alicia's Hand.
Principal attachment: A10; location: Proof.
Used by the 33 anchors: none.
Box check, step 9: the bytes. The binary reader of the pieces gives the cut; the test of the cut
is run on what it reads. Soundness: if the test passes on the bytes, the boxes of every cut read
from these bytes are sound (`BinSound`, and `BinDerivSound` for a piece of the derivative). The
soundness of the boxes is then no longer a hypothesis of the theorem of receipts, for the pieces
that the test accepts. -/
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_38_BoxPiece
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_39_DerivativeBinaryGate

open Set Filter Topology

namespace Topimatic.BoxCheck
open Topimatic Topimatic.AliciaContourPiece Topimatic.ScaledPieces Topimatic.AliciaContourPanels
  Topimatic.AliciaVerificationRectangle EulerMaclaurin

/-! ### What the binary reader read -/

theorem mkCut_fields {k : ℕ} {π₀ : Span} {w a top : ℚ} {blocks count : ℕ} {ps : List Panel}
    {c : CheckedCutAt k π₀ w a} (h : mkCut k π₀ w a top blocks count ps = some c) :
    c.top = top ∧ c.blocks = blocks ∧ c.count = count ∧ c.contour.panels = ps := by
  unfold mkCut at h
  split_ifs at h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    exact ⟨rfl, rfl, rfl, rfl⟩
  · exact absurd h (by simp)

/-- The cut read by `receiveBin` is the cut decoded by `decCut`. -/
theorem decCut_of_receiveBin {bs : List UInt8} {e : EvidenceBin} (h : receiveBin bs = some e) :
    decCut bs = some (e.w, e.a, e.k, e.piSpan, e.cut.top, e.cut.blocks, e.cut.count,
      e.cut.contour.panels) := by
  unfold receiveBin at h
  cases hdec : decCut bs with
  | none => rw [hdec] at h; simp at h
  | some tup =>
    obtain ⟨w, a, k, π₀, top, blocks, count, ps⟩ := tup
    rw [hdec] at h
    simp only [Option.bind_eq_bind, Option.bind_some] at h
    by_cases hw : 0 < w
    · by_cases ha : 0 < a
      · rw [dif_pos hw, dif_pos ha] at h
        cases hm : mkCut k π₀ w a top blocks count ps with
        | none => rw [hm] at h; simp at h
        | some c =>
          rw [hm] at h
          simp only [Option.some.injEq] at h
          subst h
          obtain ⟨h1, h2, h3, h4⟩ := mkCut_fields hm
          simp only [h1, h2, h3, h4]
      · rw [dif_pos hw, dif_neg ha] at h; simp at h
    · rw [dif_neg hw] at h; simp at h

/-! ### The test on the bytes -/

/-- The test of the cut decoded from the bytes: `ord = 0` for `(s-1)ζ(s)`, `1` for its
derivative. -/
def VerifyCut (pr : Params) (ord : ℕ) (bs : List UInt8) : Bool :=
  match decCut bs with
  | some (w, a, k, π₀, top, blocks, _, ps) => cutOk pr ord k π₀ w a top blocks ps
  | none => false

/-- The test of a binary piece of `(s-1)ζ(s)`, with given parameters. -/
def VerifyBoxesBinWith (pr : Params) (bytes : ByteArray) : Bool :=
  VerifyCut pr 0 bytes.data.toList

/-- The test of a binary piece of the derivative (label « DZ »), with given parameters. -/
def VerifyBoxesDerivWith (pr : Params) (bytes : ByteArray) : Bool :=
  match bytes.data.toList with
  | 0x44 :: 0x5A :: rest => VerifyCut pr 1 rest
  | _ => false

theorem verifyCut_sampled {pr : Params} {ord : ℕ} {bs : List UInt8} {e : EvidenceBin}
    (h : VerifyCut pr ord bs = true) (he : receiveBin bs = some e) :
    e.piSpan.contains (1 / (2 * Real.pi)) ∧
    List.Forall₂ (SampledAt e.k (zrD ord)) e.cut.contour.panels
      (contourParts (cornerLo e.w e.a) (cornerHi e.w e.cut.top) e.cut.blocks) := by
  unfold VerifyCut at h
  rw [decCut_of_receiveBin he] at h
  exact cutOk_sound h

/-- **The boxes of an accepted piece are sound.** For every value of the parameters: if the
test passes on the bytes, every cut read from them by `receiveBin` has sound boxes. -/
theorem verifyBoxesBinWith_sound {pr : Params} {bytes : ByteArray}
    (h : VerifyBoxesBinWith pr bytes = true) : BinSound bytes := by
  intro e he
  have := verifyCut_sampled h he
  rw [zrD_zero, zr_eq_entire] at this
  exact this

/-- **The boxes of an accepted piece of the derivative are sound.** -/
theorem verifyBoxesDerivWith_sound {pr : Params} {bytes : ByteArray}
    (h : VerifyBoxesDerivWith pr bytes = true) : BinDerivSound bytes := by
  intro e he
  unfold VerifyBoxesDerivWith at h
  unfold receiveBinDeriv at he
  split at h
  · next rest hb =>
    rw [hb] at he
    have := verifyCut_sampled h he
    rw [zrD_one, zr_eq_entire] at this
    exact this
  · exact absurd h (by simp)

/-! ### The parameters carried after the cut

The reader of the pieces ignores what follows the panels. A piece may carry there the
parameters of its own test; the test then depends on the bytes alone. -/

/-- What follows the cut in the bytes. -/
def cutRest (bs : List UInt8) : Option (List UInt8) := do
  let (_, r) ← decRat bs
  let (_, r) ← decRat r
  let (_, r) ← decNat r
  let (_, r) ← decRat r
  let (_, r) ← decRat r
  let (_, r) ← decRat r
  let (_, r) ← decNat r
  let (_, r) ← decNat r
  let (n, r) ← decNat r
  let (_, r) ← decPanels n r
  return r

def decParams (bs : List UInt8) : Option Params := do
  let (P, r) ← decNat bs
  let (K, r) ← decNat r
  let (N, r) ← decNat r
  let (kk, r) ← decNat r
  let (M, r) ← decNat r
  let (d, r) ← decNat r
  let (k₀, r) ← decNat r
  let (k₁, r) ← decNat r
  let (ρ, r) ← decNat r
  let (nl, r) ← decNat r
  let (np, _) ← decNat r
  return ⟨P, K, N, kk, M, d, k₀, k₁, ρ, nl, np⟩

end Topimatic.BoxCheck

