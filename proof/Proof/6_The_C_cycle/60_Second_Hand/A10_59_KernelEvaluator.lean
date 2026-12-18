/- Second Hand (cycle C, reception) and the return; edge served: A10 (soundness of a checked reading), with T15 for the panels of Alicia's Hand; read at AF through T1 (❤ = ♡ ⇔ RH).
Principal attachment: A10; location: Proof.
Used by the 33 anchors: none. -/
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_44_KernelProver
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_45_ProverCode
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_42_BoxSlicedTest

/-! # The evaluator of the kernel, as a producer of boxes

The box check tests given boxes against the enclosure computed by its evaluator (`panelTest`,
`cutOk`). The public prover has to produce them. This file writes the producer and plugs it
into `BoxEvaluator`:

* `boxOfEnc`: the tightest box at the scale `2^k` around an enclosure over `2^P` (outward
  rounding); the test `boxOk` accepts it by construction (`boxOk_boxOfEnc`).
* `panelBoxes`, `sideBoxes`, `sidePanelsSliced`, `cutPanels`: the boxes of a panel, of a
  slice, of a side and of a cut, computed along the same path as the test (`sideLoop`), slice by
  slice of `sliceLen` panels.
* `kernelEvaluator`: the `BoxEvaluator` of the codes. Its test is the sliced test of the box
  check on the boxes it has produced, so its soundness is `cutOkSliced_sound`.
* `kernelPublicProver`: the public prover of the kernel, a `def`.
* `kernelPublicProver_sound`, `rh_of_kernelPublicProver`: what it returns has sound boxes, and
  if it covers every occurrence the Riemann hypothesis holds; both without hypothesis.
* `kernelPublicProver_covers_iff_RH`: coverage is equivalent to the Riemann hypothesis, under
  `kernelEvaluator.Shrinks` (the boxes of this evaluator can be made as narrow as wished).

No `sorry`, no `axiom`. -/

namespace Topimatic.PublicProver
open BoxCheck Complex AliciaContourPiece AliciaContourPanels ScaledPieces
open Topimatic.AliciaVerificationRectangle

/-- The tightest box at the scale `2^k` around an enclosure given over `2^P`. -/
def boxOfEnc (k P : ℕ) (E : Enc) : Box :=
  ⟨2 ^ k * E.reLo / 2 ^ P, -(-(2 ^ k * E.reHi) / 2 ^ P),
    2 ^ k * E.imLo / 2 ^ P, -(-(2 ^ k * E.imHi) / 2 ^ P)⟩

/-- The test of the box check accepts the produced box. -/
theorem boxOk_boxOfEnc (k P : ℕ) (E : Enc) : boxOk k P (boxOfEnc k P E) E = true := by
  have hp : (0 : ℤ) < 2 ^ P := by positivity
  have lo : ∀ x : ℤ, x / 2 ^ P * 2 ^ P ≤ x := fun x => Int.ediv_mul_le x hp.ne'
  have hi : ∀ x : ℤ, x ≤ -(-x / 2 ^ P) * 2 ^ P := fun x => by
    have := lo (-x)
    linarith
  simp only [boxOk, boxOfEnc, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨lo _, hi _⟩, lo _⟩, hi _⟩

/-- The two boxes of one panel of `(s-1)ζ(s)`, from the enclosures that `panelTest` tests. -/
def panelBoxes (P np K δ ρ M kk N q k : ℕ) (C DZ : CBall) (hs : List HeadB) (last : BaseData) :
    Panel :=
  ⟨boxOfEnc k P (polyImage P δ (panelApprox P np K M (2 * kk) 0 C hs last) DZ
      (panelErr P np K δ M (2 * kk) 0 C hs last +
        (remBounds P ρ δ (epsNum P np ρ kk N q C) 0).1)),
    boxOfEnc k P (polyImage P δ (panelApprox P np K M (2 * kk) (0 + 1) C hs last) DZ
      (panelErr P np K δ M (2 * kk) (0 + 1) C hs last +
        (remBounds P ρ δ (epsNum P np ρ kk N q C) 0).2)),
    ⟨0, 0, 0, 0⟩⟩

/-- The panels of one side, in order: produce, then advance every base by one step. -/
def sideBoxes (pr : Params) (k δ : ℕ) (H : CBall) :
    ℕ → List SideBase → SideBase → CBall → List Panel
  | 0, _, _, _ => []
  | n + 1, hs, lb, C =>
    panelBoxes pr.P pr.np pr.K δ pr.ρ pr.M pr.kk pr.N (qOf pr.P pr.ρ pr.kk C) k C H
        (hs.map SideBase.head) lb.base ::
      sideBoxes pr k δ H n (hs.map (SideBase.next pr.P)) (lb.next pr.P) (cadd C H)

/-- The panels of one side, from its start `(sx, sy)` and its step `(hx, hy)`. -/
def sidePanels (pr : Params) (k n : ℕ) (sx sy hx hy : ℚ) : List Panel :=
  sideBoxes pr k (cnormUB (qCBall pr.P hx hy) / 2 + 1) (qCBall pr.P hx hy) n
    ((List.range' 1 (pr.N - 1)).map (sideBaseB pr.P pr.K pr.d pr.k₀ pr.k₁ pr.nl
      (qCBall pr.P (sx + hx / 2) (sy + hy / 2)) (qCBall pr.P hx hy)))
    (sideBaseB pr.P pr.K pr.d pr.k₀ pr.k₁ pr.nl
      (qCBall pr.P (sx + hx / 2) (sy + hy / 2)) (qCBall pr.P hx hy) pr.N)
    (qCBall pr.P (sx + hx / 2) (sy + hy / 2))

/-- The panels of one side, slice by slice: every slice of `sliceLen` panels is computed from
its own start, as the test of the box check does. -/
def sidePanelsSliced (pr : Params) (k n : ℕ) (sx sy hx hy : ℚ) : List Panel :=
  (List.range ((n + sliceLen - 1) / sliceLen)).flatMap fun c =>
    sidePanels pr k sliceLen (sx + ((c * sliceLen : ℕ) : ℚ) * hx)
      (sy + ((c * sliceLen : ℕ) : ℚ) * hy) hx hy

/-- The panels of side `s` of a cut. -/
def cutSide (pr : Params) (k n : ℕ) (w a top : ℚ) (s : ℕ) : List Panel :=
  sidePanelsSliced pr k n (sideData w a top n s).1 (sideData w a top n s).2.1
    (sideData w a top n s).2.2.1 (sideData w a top n s).2.2.2

/-- The panels of a cut: the four sides, counter-clockwise from the lower left corner. -/
def cutPanels (pr : Params) (k n : ℕ) (w a top : ℚ) : List Panel :=
  cutSide pr k n w a top 0 ++ (cutSide pr k n w a top 1 ++
    (cutSide pr k n w a top 2 ++ cutSide pr k n w a top 3))

/-- The parameters of the evaluator carried by a code. -/
def Code.params (c : Code) : Params :=
  ⟨c.P, c.K, c.N, c.kk, c.M, c.d, c.k₀, c.k₁, c.ρ, c.nlog, c.np⟩

/-- The panels produced for a code. -/
def Code.panels (c : Code) : List Panel := cutPanels c.params c.scale c.n c.w c.a c.top

/-- **The evaluator of the kernel.** Its boxes are produced by the evaluator of the box check;
its test is the test of the box check on these boxes. -/
def kernelEvaluator : BoxEvaluator Code where
  w := Code.w
  a := Code.a
  top := Code.top
  scale := Code.scale
  blocks := Code.n
  piSpan c := ⟨c.piLo, c.piHi⟩
  boxes c := c.panels.map fun p => (p.value, p.derivative)
  ok c := cutOkSliced c.params 0 c.scale ⟨c.piLo, c.piHi⟩ c.w c.a c.top c.n c.panels sliceLen
  sound c h := by
    obtain ⟨hπ, hs⟩ := cutOkSliced_sound h
    refine ⟨hπ, ?_⟩
    have e : zrD 0 = entireRegularized := zrD_zero.trans zr_eq_entire
    rw [e] at hs
    rw [List.forall₂_map_left_iff]
    exact hs.imp fun p g hpg u hu => hpg u hu

/-- **The public prover of the kernel.** At rank `n`, the binary piece of the `n`-th code:
boxes produced by the evaluator, kept only if the test of the box check and the checks of the
reader pass. -/
def kernelPublicProver (n : ℕ) : Option ByteArray := kernelProver kernelEvaluator n

/-- What the public prover of the kernel returns has sound boxes. -/
theorem kernelPublicProver_sound {n : ℕ} {b : ByteArray} (h : kernelPublicProver n = some b) :
    BinSound b :=
  kernelProver_sound kernelEvaluator h

/-- If the public prover of the kernel covers every occurrence, the Riemann hypothesis holds. -/
theorem rh_of_kernelPublicProver
    (coverage : ∀ i, ∃ n b, kernelPublicProver n = some b ∧ acceptFull i b = true) :
    RiemannHypothesis :=
  rh_of_kernelProver kernelEvaluator coverage

/-- **Coverage by the public prover of the kernel is equivalent to the Riemann hypothesis**,
as soon as the boxes of the evaluator of the kernel shrink. -/
theorem kernelPublicProver_covers_iff_RH (shrink : kernelEvaluator.Shrinks) :
    (∀ i, ∃ n b, kernelPublicProver n = some b ∧ acceptFull i b = true) ↔ RiemannHypothesis :=
  kernelProver_covers_iff_RH kernelEvaluator shrink


end Topimatic.PublicProver
