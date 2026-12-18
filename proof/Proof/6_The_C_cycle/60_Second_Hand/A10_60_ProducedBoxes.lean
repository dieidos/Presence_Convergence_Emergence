/- Second Hand (cycle C, reception) and the return; edge served: A10 (soundness of a checked reading), with T15 for the panels of Alicia's Hand; part of the convergence of the boxes for the public prover.
Principal attachment: A10; location: Proof.
Used by the 33 anchors: none. -/
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_59_KernelEvaluator

/-! # The test of the box check on the produced boxes

The boxes produced by `cutPanels` pass the box tests (`boxOk`) by construction. What is left of
the sliced test `cutOkSliced` on them is the part that does not look at the boxes: the tests of
the evaluator itself (`sideTests`: the side data, the reduced arguments of the exponentials, the
discs of the remainder), slice by slice. `cutOkSliced_cutPanels` says so. The convergence of the boxes then only has to show that
these tests pass and that the produced boxes are narrow.

No `sorry`, no `axiom`. -/

namespace Topimatic.PublicProver
open BoxCheck Complex AliciaContourPiece AliciaContourPanels ScaledPieces
open Topimatic.AliciaVerificationRectangle

/-- The tests of the evaluator along one side, without the boxes. -/
def sidePre (pr : Params) (δ : ℕ) (H : CBall) : ℕ → List SideBase → SideBase → CBall → Bool
  | 0, _, _, _ => true
  | n + 1, hs, lb, C =>
    (decide (δ < pr.ρ) && decide (2 ≤ qOf pr.P pr.ρ pr.kk C) &&
        decide (((qOf pr.P pr.ρ pr.kk C : ℤ) - 2 * pr.kk) * 2 ^ pr.P ≤ C.re.lo - pr.ρ) &&
        panelOk pr.P pr.np δ pr.M (2 * pr.kk) 0 C (hs.map SideBase.head) lb.base &&
        panelOk pr.P pr.np δ pr.M (2 * pr.kk) (0 + 1) C (hs.map SideBase.head) lb.base) &&
      sidePre pr δ H n (hs.map (SideBase.next pr.P)) (lb.next pr.P) (cadd C H)

theorem length_sideBoxes (pr : Params) (k δ : ℕ) (H : CBall) :
    ∀ (n : ℕ) (hs : List SideBase) (lb : SideBase) (C : CBall),
      (sideBoxes pr k δ H n hs lb C).length = n
  | 0, _, _, _ => rfl
  | n + 1, hs, lb, C => by
    simp only [sideBoxes, List.length_cons, length_sideBoxes pr k δ H n]

/-- On the produced boxes, the loop of the box check is the loop of the tests of the evaluator. -/
theorem sideLoop_sideBoxes (pr : Params) (k δ : ℕ) (H : CBall) :
    ∀ (n : ℕ) (hs : List SideBase) (lb : SideBase) (C : CBall),
      sideLoop pr 0 k δ H hs lb C (sideBoxes pr k δ H n hs lb C) = sidePre pr δ H n hs lb C
  | 0, _, _, _ => rfl
  | n + 1, hs, lb, C => by
    simp only [sideBoxes, sideLoop, sidePre, panelTest, panelBoxes, boxOk_boxOfEnc,
      Bool.and_true, sideLoop_sideBoxes pr k δ H n]

/-- The tests of the evaluator on one side, from its start and its step. -/
def sideTests (pr : Params) (n : ℕ) (sx sy hx hy : ℚ) : Bool :=
  ((List.range' 1 pr.N).all fun b =>
      sideBaseBOk pr.P pr.k₀ pr.k₁ pr.nl (qCBall pr.P (sx + hx / 2) (sy + hy / 2))
        (qCBall pr.P hx hy) b) &&
    sidePre pr (cnormUB (qCBall pr.P hx hy) / 2 + 1) (qCBall pr.P hx hy) n
      ((List.range' 1 (pr.N - 1)).map (sideBaseB pr.P pr.K pr.d pr.k₀ pr.k₁ pr.nl
        (qCBall pr.P (sx + hx / 2) (sy + hy / 2)) (qCBall pr.P hx hy)))
      (sideBaseB pr.P pr.K pr.d pr.k₀ pr.k₁ pr.nl
        (qCBall pr.P (sx + hx / 2) (sy + hy / 2)) (qCBall pr.P hx hy) pr.N)
      (qCBall pr.P (sx + hx / 2) (sy + hy / 2))

theorem sideOk_sidePanels (pr : Params) (k n : ℕ) (sx sy hx hy : ℚ) :
    sideOk pr 0 k sx sy hx hy (sidePanels pr k n sx sy hx hy) = sideTests pr n sx sy hx hy := by
  unfold sideOk sidePanels sideTests
  rw [sideLoop_sideBoxes]

theorem length_sidePanels (pr : Params) (k n : ℕ) (sx sy hx hy : ℚ) :
    (sidePanels pr k n sx sy hx hy).length = n :=
  length_sideBoxes _ _ _ _ _ _ _ _

private theorem four_split {α : Type*} {A B C D : List α} {n : ℕ} (hA : A.length = n)
    (hB : B.length = n) (hC : C.length = n) :
    (A ++ (B ++ (C ++ D))).take n = A ∧ ((A ++ (B ++ (C ++ D))).drop n).take n = B ∧
      (((A ++ (B ++ (C ++ D))).drop n).drop n).take n = C ∧
      (((A ++ (B ++ (C ++ D))).drop n).drop n).drop n = D := by
  have d1 : (A ++ (B ++ (C ++ D))).drop n = B ++ (C ++ D) := List.drop_left' hA
  have d2 : (B ++ (C ++ D)).drop n = C ++ D := List.drop_left' hB
  refine ⟨List.take_left' hA, ?_, ?_, ?_⟩
  · rw [d1]; exact List.take_left' hB
  · rw [d1, d2]; exact List.take_left' hC
  · rw [d1, d2]; exact List.drop_left' hC

/-! ## Slices -/

theorem length_flatMap_range {α : Type*} (f : ℕ → List α) (L : ℕ)
    (hf : ∀ c, (f c).length = L) (m : ℕ) : ((List.range m).flatMap f).length = m * L := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e1 : ([m].flatMap f).length = L := by simp [hf]
    rw [List.range_succ, List.flatMap_append, List.length_append, ih, e1]
    ring

/-- Slice `c` of a list made of `m` pieces of the same length `L`. -/
theorem drop_take_flatMap {α : Type*} (f : ℕ → List α) (L : ℕ) (hf : ∀ c, (f c).length = L) :
    ∀ m c : ℕ, c < m → (((List.range m).flatMap f).drop (c * L)).take L = f c := by
  intro m
  induction m with
  | zero => intro c hc; omega
  | succ m ih =>
    intro c hc
    have hl := length_flatMap_range f L hf m
    have e1 : [m].flatMap f = f m := by simp
    rw [List.range_succ, List.flatMap_append, e1]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hc with h | rfl
    · have h1 : (c + 1) * L ≤ m * L := Nat.mul_le_mul_right L h
      have h2 : (c + 1) * L = c * L + L := Nat.succ_mul c L
      rw [List.drop_append_of_le_length (by omega),
        List.take_append_of_le_length (by rw [List.length_drop]; omega)]
      exact ih c h
    · rw [List.drop_left' hl, List.take_of_length_le (by rw [hf])]

theorem slices_of_mul (m : ℕ) : (m * sliceLen + sliceLen - 1) / sliceLen = m := by
  show (m * 16 + 16 - 1) / 16 = m
  omega

theorem length_cutSide (pr : Params) (k m : ℕ) (w a top : ℚ) (s : ℕ) :
    (cutSide pr k (m * sliceLen) w a top s).length = m * sliceLen := by
  unfold cutSide sidePanelsSliced
  rw [slices_of_mul]
  exact length_flatMap_range _ _ (fun _ => length_sidePanels _ _ _ _ _ _ _) m

/-- **On the produced boxes, the sliced test of a cut is the tests of the evaluator**, slice by
slice, for a number of panels per side that is a multiple of the length of a slice. -/
theorem cutOkSliced_cutPanels {pr : Params} {k : ℕ} {π₀ : Span} {w a top : ℚ} {m : ℕ}
    (hm : 0 < m) (hK : 0 < pr.K) (hM : 1 ≤ pr.M) (hN : 1 ≤ pr.N) (hkk : pr.kk ≠ 0)
    (hd : 0 < pr.d) (hπ : (piOkB π₀.lo π₀.hi || piOkP pr.P pr.np π₀.lo π₀.hi) = true)
    (tests : ∀ s < 4, ∀ c < m, sideTests pr sliceLen
      ((sideData w a top (m * sliceLen) s).1 +
        ((c * sliceLen : ℕ) : ℚ) * (sideData w a top (m * sliceLen) s).2.2.1)
      ((sideData w a top (m * sliceLen) s).2.1 +
        ((c * sliceLen : ℕ) : ℚ) * (sideData w a top (m * sliceLen) s).2.2.2)
      (sideData w a top (m * sliceLen) s).2.2.1 (sideData w a top (m * sliceLen) s).2.2.2 = true) :
    cutOkSliced pr 0 k π₀ w a top (m * sliceLen) (cutPanels pr k (m * sliceLen) w a top)
      sliceLen = true := by
  have hL : 0 < sliceLen := by decide
  have hlen : (cutPanels pr k (m * sliceLen) w a top).length = 4 * (m * sliceLen) := by
    simp only [cutPanels, List.length_append, length_cutSide]
    omega
  obtain ⟨e0, e1, e2, e3⟩ :
      (cutPanels pr k (m * sliceLen) w a top).take (m * sliceLen) =
        cutSide pr k (m * sliceLen) w a top 0 ∧
      ((cutPanels pr k (m * sliceLen) w a top).drop (m * sliceLen)).take (m * sliceLen) =
        cutSide pr k (m * sliceLen) w a top 1 ∧
      (((cutPanels pr k (m * sliceLen) w a top).drop (m * sliceLen)).drop
        (m * sliceLen)).take (m * sliceLen) = cutSide pr k (m * sliceLen) w a top 2 ∧
      (((cutPanels pr k (m * sliceLen) w a top).drop (m * sliceLen)).drop
        (m * sliceLen)).drop (m * sliceLen) = cutSide pr k (m * sliceLen) w a top 3 :=
    four_split (length_cutSide _ _ _ _ _ _ _) (length_cutSide _ _ _ _ _ _ _)
      (length_cutSide _ _ _ _ _ _ _)
  have hside : ∀ s < 4, sideSlice (cutPanels pr k (m * sliceLen) w a top) (m * sliceLen) s =
      cutSide pr k (m * sliceLen) w a top s := by
    intro s hs
    interval_cases s
    · exact e0
    · exact e1
    · exact e2
    · exact e3
  rw [cutOkSliced_iff, slices_of_mul]
  refine ⟨hm, fun s hs c hc => ?_⟩
  have hchunk : chunkOk pr 0 k (sideData w a top (m * sliceLen) s).1
      (sideData w a top (m * sliceLen) s).2.1 (sideData w a top (m * sliceLen) s).2.2.1
      (sideData w a top (m * sliceLen) s).2.2.2
      (cutSide pr k (m * sliceLen) w a top s) sliceLen c = true := by
    unfold chunkOk cutSide sidePanelsSliced
    rw [slices_of_mul,
      drop_take_flatMap _ _ (fun _ => length_sidePanels _ _ _ _ _ _ _) m c hc,
      sideOk_sidePanels]
    exact tests s hs c hc
  unfold chunkData
  rw [hside s hs, hchunk, hlen]
  simp [hK, hM, hN, hkk, hd, hπ, hm, hL]


end Topimatic.PublicProver
