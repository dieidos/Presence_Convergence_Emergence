/- Second Hand (cycle C, reception); edge served: A10 (soundness of a checked reading), with T15 for
the panels of Alicia's Hand.
Principal attachment: A10; location: Proof.
Used by the 33 anchors: none.
Box check, step 11: a piece in slices. A long piece is tested by slices of `L` consecutive panels
of one side, each slice computed from its own start, so that each test is a separate statement
of bounded size. Soundness: if every slice of the four sides passes, the boxes of every cut read
from the bytes are sound. The test of a binary piece, `VerifyBoxesBin`, is this test in slices. -/
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_41_BoxReplay

open Set Filter Topology

namespace Topimatic.BoxCheck
open Topimatic Topimatic.AliciaContourPiece Topimatic.ScaledPieces Topimatic.AliciaContourPanels
  Topimatic.AliciaVerificationRectangle EulerMaclaurin

/-- The test of slice `c` (panels `c·L` to `c·L + L - 1`) of a side, from its own start. -/
def chunkOk (pr : Params) (ord k : ℕ) (sx sy hx hy : ℚ) (ps : List Panel) (L c : ℕ) : Bool :=
  sideOk pr ord k (sx + ((c * L : ℕ) : ℚ) * hx) (sy + ((c * L : ℕ) : ℚ) * hy) hx hy
    ((ps.drop (c * L)).take L)

theorem qc_shift (sx sy hx hy : ℚ) (J j : ℕ) (t : ℝ) :
    qc (sx + (J : ℚ) * hx) (sy + (J : ℚ) * hy) + (((j : ℕ) + t : ℝ) : ℂ) * qc hx hy =
      qc sx sy + ((((J + j : ℕ) : ℝ) + t : ℝ) : ℂ) * qc hx hy := by
  apply Complex.ext <;> simp [qc] <;> ring

/-- **A side from its slices.** -/
theorem sidePts_of_chunks {pr : Params} {ord k : ℕ} (hK : 0 < pr.K) (hord : ord ≤ 1)
    (hM : 1 ≤ pr.M) (hN : 1 ≤ pr.N) (hkk : pr.kk ≠ 0) (hd : 0 < pr.d) {sx sy hx hy : ℚ}
    {ps : List Panel} {L m : ℕ} (hL : 0 < L) (hm : ps.length ≤ m * L)
    (h : ∀ c < m, chunkOk pr ord k sx sy hx hy ps L c = true) :
    SidePts ord k sx sy hx hy ps := by
  intro i hi t ht
  have hc : i / L < m := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
  have hi' : i / L * L + i % L = i := Nat.div_add_mod' i L
  have hj : i % L < ((ps.drop (i / L * L)).take L).length := by
    rw [List.length_take, List.length_drop]
    have := Nat.mod_lt i hL
    omega
  have key := sideOk_sound hK hord hM hN hkk hd (h (i / L) hc) (i % L) hj ht
  have hget : ((ps.drop (i / L * L)).take L)[i % L]'hj = ps[i]'hi := by
    simp only [List.getElem_take, List.getElem_drop, hi']
  rw [hget, qc_shift, hi'] at key
  exact key

/-- The panels of side `s` of a cut with `n` panels per side. -/
def sideSlice (ps : List Panel) (n : ℕ) : ℕ → List Panel
  | 0 => ps.take n
  | 1 => (ps.drop n).take n
  | 2 => ((ps.drop n).drop n).take n
  | _ => ((ps.drop n).drop n).drop n

/-- The test of slice `c` of side `s` of a cut, with `m` slices of `L` panels per side: the
checks on the cut, then the slice. -/
def chunkData (pr : Params) (ord k : ℕ) (π₀ : Span) (w a top : ℚ) (n : ℕ) (ps : List Panel)
    (L m s c : ℕ) : Bool :=
  decide (0 < pr.K) && decide (ord ≤ 1) && decide (1 ≤ pr.M) && decide (1 ≤ pr.N) &&
    decide (pr.kk ≠ 0) && decide (0 < pr.d) &&
    (piOkB π₀.lo π₀.hi || piOkP pr.P pr.np π₀.lo π₀.hi) && decide (0 < n) &&
    decide (ps.length = 4 * n) && decide (0 < L) && decide (n ≤ m * L) &&
    chunkOk pr ord k (sideData w a top n s).1 (sideData w a top n s).2.1
      (sideData w a top n s).2.2.1 (sideData w a top n s).2.2.2 (sideSlice ps n s) L c

/-- **A cut from its slices.** If every slice of the four sides passes, the declared enclosure
holds `1/(2π)` and every panel is sampled on its segment of the contour. -/
theorem chunks_sampled {pr : Params} {ord k : ℕ} {π₀ : Span} {w a top : ℚ} {n : ℕ}
    {ps : List Panel} {L m : ℕ} (hm0 : 0 < m)
    (h : ∀ s < 4, ∀ c < m, chunkData pr ord k π₀ w a top n ps L m s c = true) :
    π₀.contains (1 / (2 * Real.pi)) ∧
    List.Forall₂ (SampledAt k (zrD ord)) ps (contourParts (cornerLo w a) (cornerHi w top) n) := by
  have side : ∀ s < 4, π₀.contains (1 / (2 * Real.pi)) ∧ 0 < n ∧ ps.length = 4 * n ∧
      SidePts ord k (sideData w a top n s).1 (sideData w a top n s).2.1
        (sideData w a top n s).2.2.1 (sideData w a top n s).2.2.2 (sideSlice ps n s) := by
    intro s hs
    have h0 := h s hs 0 hm0
    simp only [chunkData, Bool.and_eq_true, decide_eq_true_eq] at h0
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hK, hord⟩, hM⟩, hN⟩, hkk⟩, hd⟩, hpi⟩, hn⟩, hlen⟩, hL⟩, hmL⟩, _⟩ := h0
    have hpi' : π₀.contains (1 / (2 * Real.pi)) := by
      rcases Bool.or_eq_true_iff.mp hpi with h' | h'
      · exact piOkB_sound h'
      · exact piOkP_sound h'
    refine ⟨hpi', hn, hlen, ?_⟩
    have hslice : (sideSlice ps n s).length ≤ m * L := by
      have : (sideSlice ps n s).length = n := by
        rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3) with rfl | rfl | rfl | rfl <;>
          simp only [sideSlice, List.length_take, List.length_drop, hlen] <;> omega
      omega
    refine sidePts_of_chunks hK hord hM hN hkk hd hL hslice fun c hc => ?_
    have hc' := h s hs c hc
    simp only [chunkData, Bool.and_eq_true] at hc'
    exact hc'.2
  obtain ⟨hpi, hn, hlen, s0⟩ := side 0 (by norm_num)
  obtain ⟨_, _, _, s1⟩ := side 1 (by norm_num)
  obtain ⟨_, _, _, s2⟩ := side 2 (by norm_num)
  obtain ⟨_, _, _, s3⟩ := side 3 (by norm_num)
  exact ⟨hpi, contour_of_sides hn hlen s0 s1 s2 s3⟩

/-- The test of a cut in slices of `L` panels, on its data: every slice of the four sides. -/
def cutOkSliced (pr : Params) (ord k : ℕ) (π₀ : Span) (w a top : ℚ) (n : ℕ) (ps : List Panel)
    (L : ℕ) : Bool :=
  decide (0 < (n + L - 1) / L) &&
    (List.range 4).all fun s => (List.range ((n + L - 1) / L)).all fun c =>
      chunkData pr ord k π₀ w a top n ps L ((n + L - 1) / L) s c

theorem cutOkSliced_iff {pr : Params} {ord k : ℕ} {π₀ : Span} {w a top : ℚ} {n : ℕ}
    {ps : List Panel} {L : ℕ} :
    cutOkSliced pr ord k π₀ w a top n ps L = true ↔ 0 < (n + L - 1) / L ∧
      ∀ s < 4, ∀ c < (n + L - 1) / L,
        chunkData pr ord k π₀ w a top n ps L ((n + L - 1) / L) s c = true := by
  simp only [cutOkSliced, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]

/-- **One cut, in slices.** If the test passes, the declared enclosure holds `1/(2π)` and every
panel is sampled on its segment of the contour. -/
theorem cutOkSliced_sound {pr : Params} {ord k : ℕ} {π₀ : Span} {w a top : ℚ} {n : ℕ}
    {ps : List Panel} {L : ℕ} (h : cutOkSliced pr ord k π₀ w a top n ps L = true) :
    π₀.contains (1 / (2 * Real.pi)) ∧
    List.Forall₂ (SampledAt k (zrD ord)) ps (contourParts (cornerLo w a) (cornerHi w top) n) := by
  obtain ⟨hm0, hall⟩ := cutOkSliced_iff.mp h
  exact chunks_sampled hm0 hall

/-- The test of slice `c` of side `s` of the cut decoded from the bytes, with `m` slices of `L`
panels per side. -/
def VerifyChunk (pr : Params) (ord : ℕ) (bs : List UInt8) (L m s c : ℕ) : Bool :=
  match decCut bs with
  | some (w, a, k, π₀, top, n, _, ps) => chunkData pr ord k π₀ w a top n ps L m s c
  | none => false

/-- **A piece from its slices.** -/
theorem verifyChunks_sampled {pr : Params} {ord : ℕ} {bs : List UInt8} {L m : ℕ} (hm0 : 0 < m)
    {e : EvidenceBin} (he : receiveBin bs = some e)
    (h : ∀ s < 4, ∀ c < m, VerifyChunk pr ord bs L m s c = true) :
    e.piSpan.contains (1 / (2 * Real.pi)) ∧
    List.Forall₂ (SampledAt e.k (zrD ord)) e.cut.contour.panels
      (contourParts (cornerLo e.w e.a) (cornerHi e.w e.cut.top) e.cut.blocks) := by
  have hdec := decCut_of_receiveBin he
  refine chunks_sampled (pr := pr) (L := L) hm0 fun s hs c hc => ?_
  have := h s hs c hc
  unfold VerifyChunk at this
  rw [hdec] at this
  exact this

/-- **The boxes of a piece accepted slice by slice are sound.** -/
theorem verifyChunksBin_sound {pr : Params} {bytes : ByteArray} {L m : ℕ} (hm0 : 0 < m)
    (h : ∀ s < 4, ∀ c < m, VerifyChunk pr 0 bytes.data.toList L m s c = true) :
    BinSound bytes := by
  intro e he
  have := verifyChunks_sampled hm0 he h
  rw [zrD_zero, zr_eq_entire] at this
  exact this

/-- The test of a slice of a binary piece of the derivative (label « DZ »). -/
def VerifyChunkDeriv (pr : Params) (bytes : ByteArray) (L m s c : ℕ) : Bool :=
  match bytes.data.toList with
  | 0x44 :: 0x5A :: rest => VerifyChunk pr 1 rest L m s c
  | _ => false

/-- **The boxes of a piece of the derivative accepted slice by slice are sound.** -/
theorem verifyChunksDeriv_sound {pr : Params} {bytes : ByteArray} {L m : ℕ} (hm0 : 0 < m)
    (h : ∀ s < 4, ∀ c < m, VerifyChunkDeriv pr bytes L m s c = true) :
    BinDerivSound bytes := by
  intro e he
  unfold receiveBinDeriv at he
  have h00 := h 0 (by norm_num) 0 hm0
  unfold VerifyChunkDeriv at h00
  split at h00
  · next rest hb =>
    rw [hb] at he
    have h' : ∀ s < 4, ∀ c < m, VerifyChunk pr 1 rest L m s c = true := by
      intro s hs c hc
      have := h s hs c hc
      unfold VerifyChunkDeriv at this
      rw [hb] at this
      exact this
    have := verifyChunks_sampled hm0 he h'
    rw [zrD_one, zr_eq_entire] at this
    exact this
  · exact absurd h00 (by simp)

/-! ### The test of a whole piece, in slices, on the bytes alone

The number of slices is read from the bytes: no slice can be left out. -/

/-- The number of slices of `L` panels per side of the cut decoded from the bytes. -/
def sliceCount (bs : List UInt8) (L : ℕ) : ℕ :=
  match decCut bs with
  | some (_, _, _, _, _, n, _, _) => (n + L - 1) / L
  | none => 0

/-- Every slice of the four sides passes. -/
def VerifySliced (pr : Params) (ord : ℕ) (bs : List UInt8) (L : ℕ) : Bool :=
  decide (0 < sliceCount bs L) &&
    (List.range 4).all fun s => (List.range (sliceCount bs L)).all fun c =>
      VerifyChunk pr ord bs L (sliceCount bs L) s c

theorem verifySliced_iff {pr : Params} {ord : ℕ} {bs : List UInt8} {L : ℕ} :
    VerifySliced pr ord bs L = true ↔ 0 < sliceCount bs L ∧
      ∀ s < 4, ∀ c < sliceCount bs L, VerifyChunk pr ord bs L (sliceCount bs L) s c = true := by
  simp only [VerifySliced, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]

/-- From the statements of the slices to the test of the piece: `m` must be the number of slices
read from the bytes. -/
theorem verifySliced_of_slices {pr : Params} {ord : ℕ} {bs : List UInt8} {L m : ℕ}
    (hm : sliceCount bs L = m) (hm0 : 0 < m)
    (h : ∀ s < 4, ∀ c < m, VerifyChunk pr ord bs L m s c = true) :
    VerifySliced pr ord bs L = true := by
  subst hm
  exact verifySliced_iff.mpr ⟨hm0, h⟩

/-- The test of a binary piece of `(s-1)ζ(s)`, in slices of `L` panels. -/
def VerifyBoxesSlicedWith (pr : Params) (L : ℕ) (bytes : ByteArray) : Bool :=
  VerifySliced pr 0 bytes.data.toList L

/-- The test of a binary piece of the derivative (label « DZ »), in slices of `L` panels. -/
def VerifyBoxesDerivSlicedWith (pr : Params) (L : ℕ) (bytes : ByteArray) : Bool :=
  match bytes.data.toList with
  | 0x44 :: 0x5A :: rest => VerifySliced pr 1 rest L
  | _ => false

/-- The number of slices of a piece of the derivative. -/
def sliceCountDeriv (bytes : ByteArray) (L : ℕ) : ℕ :=
  match bytes.data.toList with
  | 0x44 :: 0x5A :: rest => sliceCount rest L
  | _ => 0

/-- From the statements of the slices to the test of a piece of the derivative. -/
theorem verifyDerivSliced_of_slices {pr : Params} {bytes : ByteArray} {L m : ℕ}
    (hm : sliceCountDeriv bytes L = m) (hm0 : 0 < m)
    (h : ∀ s < 4, ∀ c < m, VerifyChunkDeriv pr bytes L m s c = true) :
    VerifyBoxesDerivSlicedWith pr L bytes = true := by
  unfold VerifyBoxesDerivSlicedWith
  unfold sliceCountDeriv at hm
  have h00 := h 0 (by norm_num) 0 hm0
  unfold VerifyChunkDeriv at h00
  split at h00
  · next rest hb =>
    rw [hb] at hm
    have hm' : sliceCount rest L = m := hm
    refine verifySliced_of_slices hm' hm0 fun s hs c hc => ?_
    have := h s hs c hc
    unfold VerifyChunkDeriv at this
    rw [hb] at this
    exact this
  · exact absurd h00 (by simp)

/-- **`VerifyBoxesSlicedWith pr L bytes = true → BinSound bytes`.** -/
theorem verifyBoxesSlicedWith_sound {pr : Params} {L : ℕ} {bytes : ByteArray}
    (h : VerifyBoxesSlicedWith pr L bytes = true) : BinSound bytes := by
  obtain ⟨hm0, hall⟩ := verifySliced_iff.mp h
  exact verifyChunksBin_sound hm0 hall

/-- **`VerifyBoxesDerivSlicedWith pr L bytes = true → BinDerivSound bytes`.** -/
theorem verifyBoxesDerivSlicedWith_sound {pr : Params} {L : ℕ} {bytes : ByteArray}
    (h : VerifyBoxesDerivSlicedWith pr L bytes = true) : BinDerivSound bytes := by
  intro e he
  unfold VerifyBoxesDerivSlicedWith at h
  unfold receiveBinDeriv at he
  split at h
  · next rest hb =>
    rw [hb] at he
    obtain ⟨hm0, hall⟩ := verifySliced_iff.mp h
    have := verifyChunks_sampled hm0 he hall
    rw [zrD_one, zr_eq_entire] at this
    exact this
  · exact absurd h (by simp)

/-! ### The test of a binary piece

One test on the bytes alone. The parameters are read after the panels when the piece carries them
(the reader of the pieces ignores what follows the panels); otherwise they follow from the height
of the cut by a fixed rule. The slices have `sliceLen` panels. -/

/-- Panels per slice. -/
def sliceLen : ℕ := 16

/-- The parameters of a piece that carries none, from the height `top` of its cut. -/
def defaultParams (top : ℚ) : Params :=
  ⟨96, 8, (top.num / top.den + 1).toNat / 2 + 24, 9 + (top.num / top.den + 1).toNat / 26, 20, 24,
    Nat.log2 (((top.num / top.den + 1).toNat + 2) *
      (Nat.log2 ((top.num / top.den + 1).toNat / 2 + 24) + 1)) + 1,
    4, 2 ^ 94, 110, 0⟩

/-- The parameters of the test of the cut held by the bytes. -/
def paramsOf (bs : List UInt8) : Option Params :=
  match (cutRest bs).bind decParams with
  | some pr => some pr
  | none =>
    match decCut bs with
    | some (_, _, _, _, top, _, _, _) => some (defaultParams top)
    | none => none

/-- The parameters of the test of a piece of the derivative. -/
def paramsOfDeriv (bytes : ByteArray) : Option Params :=
  match bytes.data.toList with
  | 0x44 :: 0x5A :: rest => paramsOf rest
  | _ => none

/-- **The test of a binary piece of `(s-1)ζ(s)`**, on the bytes alone, in slices. -/
def VerifyBoxesBin (bytes : ByteArray) : Bool :=
  match paramsOf bytes.data.toList with
  | some pr => VerifyBoxesSlicedWith pr sliceLen bytes
  | none => false

/-- **The test of a binary piece of the derivative** (label « DZ »), on the bytes alone. -/
def VerifyBoxesDeriv (bytes : ByteArray) : Bool :=
  match paramsOfDeriv bytes with
  | some pr => VerifyBoxesDerivSlicedWith pr sliceLen bytes
  | none => false

/-- **`VerifyBoxesBin bytes = true → BinSound bytes`.** -/
theorem verifyBoxesBin_sound {bytes : ByteArray} (h : VerifyBoxesBin bytes = true) :
    BinSound bytes := by
  unfold VerifyBoxesBin at h
  split at h
  · exact verifyBoxesSlicedWith_sound h
  · exact absurd h (by simp)

/-- **`VerifyBoxesDeriv bytes = true → BinDerivSound bytes`.** -/
theorem verifyBoxesDeriv_sound {bytes : ByteArray} (h : VerifyBoxesDeriv bytes = true) :
    BinDerivSound bytes := by
  unfold VerifyBoxesDeriv at h
  split at h
  · exact verifyBoxesDerivSlicedWith_sound h
  · exact absurd h (by simp)

/-- From the parameters read on the bytes and the test in slices to the test of the piece. -/
theorem verifyBoxesBin_of {bytes : ByteArray} {pr : Params}
    (hp : paramsOf bytes.data.toList = some pr)
    (h : VerifyBoxesSlicedWith pr sliceLen bytes = true) : VerifyBoxesBin bytes = true := by
  unfold VerifyBoxesBin
  rw [hp]
  exact h

theorem verifyBoxesDeriv_of {bytes : ByteArray} {pr : Params}
    (hp : paramsOfDeriv bytes = some pr)
    (h : VerifyBoxesDerivSlicedWith pr sliceLen bytes = true) : VerifyBoxesDeriv bytes = true := by
  unfold VerifyBoxesDeriv
  rw [hp]
  exact h

/-! ### With the theorem of receipts -/

/-- **The theorem of receipts, the boxes checked.** A prover of binary receipts that the test
accepts and that cover every occurrence gives the Riemann hypothesis: the soundness of the boxes
is no longer a hypothesis. -/
theorem rh_of_verified_boxes (produce : ZetaSpectrum.Idx → ℕ → Option ByteArray)
    (verified : ∀ i n bytes, produce i n = some bytes → VerifyBoxesBin bytes = true)
    (coverage : ∀ i, ∃ n bytes, produce i n = some bytes ∧
      ∃ j, Reflects j i ∧ AcceptedBinRaw j bytes) : RiemannHypothesis :=
  receipts_iff_RH_bin_of_sound.mp ⟨produce, fun i n bytes hp =>
    verifyBoxesBin_sound (verified i n bytes hp), coverage⟩

/-- **Simplicity from a checked piece of the derivative.** A binary piece of the derivative that
the test accepts, with count `0`, makes every zero of ζ below its top simple. -/
theorem simple_of_verified_derivative {bytes : ByteArray} (h : VerifyBoxesDeriv bytes = true)
    {e : EvidenceBin} (he : receiveBinDeriv bytes.data.toList = some e) (none : e.cut.count = 0) :
    ∀ i ∈ below e.w e.a e.cut.top, (analyticOrderAt riemannZeta i.1.val).toNat = 1 :=
  simple_of_derivative_bin (verifyBoxesDeriv_sound h) he none

end Topimatic.BoxCheck

