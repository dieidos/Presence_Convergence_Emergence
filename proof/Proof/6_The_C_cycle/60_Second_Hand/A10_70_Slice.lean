/- Second Hand (cycle C, reception) and the return; edge served: A10 (soundness of a checked reading), with T15 for the panels of Alicia's Hand; part of the convergence of the boxes for the public prover.
Principal attachment: A10; location: Proof.
Used by the 33 anchors: none. -/
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_69_SliceEventually

/-! # One slice of panels passes, with narrow boxes

`slice_eventually`: for one slice of `n` panels from its start `(sx, sy)` and its step
`(hx, hy)`, with the parameters of the public prover at the index `p` (`prAt`), from some index
on the tests of the slice pass and every span of every box produced on it is at most
`ε' + η + 2/2^k`, as soon as the real bound of every panel is at most `ε'`.

No `sorry`, no `axiom`. -/

namespace Topimatic.PublicProver
open BoxCheck Filter ScaledPieces AliciaContourPiece

/-- The parameters of the evaluator at an index. -/
def prAt (N kk k₀ k₁ : ℕ) (p : Idx) : Params :=
  ⟨idxP p, 1, N, kk, p.2.2.2.1, p.1, k₀, k₁, 2 ^ idxP p / 4, p.2.1, p.2.2.1⟩

/-- The filter of `(np, M, P)`. -/
abbrev innerF : Filter (ℕ × ℕ × ℕ) := atTop.curry (atTop.curry atTop)

theorem tendsto_innerP : Tendsto (fun q : ℕ × ℕ × ℕ => q.2.2) innerF atTop :=
  tendsto_prec_curry (tendsto_prec_curry tendsto_id)

theorem qCBall_tame_inner (x y : ℚ) :
    CTame innerF (fun q => q.2.2) (fun q : ℕ × ℕ × ℕ => qCBall q.2.2 x y) :=
  qCBall_tame tendsto_innerP x y

/-- The tests of the data of one base pass. -/
theorem sideBaseBOk_eventually {k₀ k₁ b : ℕ} (hb : 1 ≤ b) {x y hx hy : ℚ}
    (hk₀ : |(-qc x y * (Real.log b : ℂ)).re| + |(-qc x y * (Real.log b : ℂ)).im| < 2 ^ k₀)
    (hk₁ : |(-qc hx hy * (Real.log b : ℂ)).re| + |(-qc hx hy * (Real.log b : ℂ)).im| < 2 ^ k₁) :
    ∀ᶠ p in idxF, sideBaseBOk (idxP p) k₀ k₁ p.2.1 (qCBall (idxP p) x y)
      (qCBall (idxP p) hx hy) b = true := by
  have hp' : Tendsto (fun q : ℕ × ℕ × ℕ × ℕ => q.2.2.2) (atTop.curry innerF) atTop :=
    tendsto_prec_curry tendsto_innerP
  have Lm := logNatB_tame tendsto_innerP hb
  have cL : ∀ᶠ q : ℕ × ℕ × ℕ × ℕ in atTop.curry innerF,
      (logNatB q.2.2.2 q.1 b).Contains q.2.2.2 (Real.log b) := by
    rw [eventually_curry_iff]
    exact .of_forall fun n => (logNatBOk_eventually tendsto_innerP hb).mono fun i h =>
      logNatB_sound hb h
  have pw : ∀ (u v : ℚ) (k : ℕ),
      |(-qc u v * (Real.log b : ℂ)).re| + |(-qc u v * (Real.log b : ℂ)).im| < 2 ^ k →
      ∀ᶠ q : ℕ × ℕ × ℕ × ℕ in atTop.curry innerF,
        npowOk q.2.2.2 k (logNatB q.2.2.2 q.1 b) (qCBall q.2.2.2 u v) = true := by
    intro u v k hk
    have hT := (qCBall_tame_inner u v).curry (l := (atTop : Filter ℕ))
    have cT : ∀ᶠ q : ℕ × ℕ × ℕ × ℕ in atTop.curry innerF,
        (qCBall q.2.2.2 u v).Contains q.2.2.2 (qc u v) :=
      .of_forall fun q => qCBall_sound _ u v
    exact cexpOk_eventually hp' (hT.neg.scale hp' Lm)
      ((cL.and cT).mono fun _ c => cscale_sound (cneg_sound c.2) c.1) hk
  have ok1 : ∀ᶠ q : ℕ × ℕ × ℕ × ℕ in atTop.curry innerF, logNatBOk q.2.2.2 b = true := by
    rw [eventually_curry_iff]
    exact .of_forall fun _ => logNatBOk_eventually tendsto_innerP hb
  have all : ∀ᶠ q : ℕ × ℕ × ℕ × ℕ in atTop.curry innerF,
      sideBaseBOk q.2.2.2 k₀ k₁ q.1 (qCBall q.2.2.2 x y) (qCBall q.2.2.2 hx hy) b = true := by
    filter_upwards [ok1, pw x y k₀ hk₀, pw hx hy k₁ hk₁] with q a c d
    simp [sideBaseBOk, a, c, d]
  unfold idxF
  rw [eventually_curry_iff]
  exact .of_forall fun _ => all

/-- The index of the terms of the exponential is eventually positive. -/
theorem d_pos_eventually : ∀ᶠ p in idxF, 0 < p.1 := by
  unfold idxF
  rw [eventually_curry_iff]
  filter_upwards [eventually_ge_atTop 1] with d hd
  exact .of_forall fun _ => hd

theorem next_iterate_n (P j : ℕ) (b : SideBase) : ((SideBase.next P)^[j] b).n = b.n := by
  induction j generalizing b with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply, ih]; rfl

theorem next_iterate_sound {P K j : ℕ} {s₀ h : ℂ} {b : SideBase} (hb : b.Sound P s₀ h K) :
    ((SideBase.next P)^[j] b).Sound P (s₀ + j * h) h K := by
  induction j generalizing b s₀ with
  | zero => simpa using hb
  | succ j ih =>
    rw [Function.iterate_succ_apply]
    have := ih (SideBase.next_sound hb)
    have e : s₀ + h + (j : ℂ) * h = s₀ + ((j + 1 : ℕ) : ℂ) * h := by push_cast; ring
    rw [e] at this
    exact this

theorem centre_iterate_contains {P : ℕ} {C H : CBall} {c h : ℂ} (hC : C.Contains P c)
    (hH : H.Contains P h) : ∀ j : ℕ, ((fun D => cadd D H)^[j] C).Contains P (c + j * h)
  | 0 => by simpa using hC
  | j + 1 => by
    rw [Function.iterate_succ_apply']
    have := cadd_sound (centre_iterate_contains hC hH j) hH
    convert this using 1
    push_cast
    ring

theorem centre_iterate_tame {ι : Type*} {l : Filter ι} {prec : ι → ℕ} {C H : ι → CBall}
    (hC : CTame l prec C) (hH : CTame l prec H) :
    ∀ j : ℕ, CTame l prec (fun i => (fun D => cadd D (H i))^[j] (C i))
  | 0 => by simpa using hC
  | j + 1 => by
    simp only [Function.iterate_succ_apply']
    exact (centre_iterate_tame hC hH j).add hH


/-- The number of terms of the even values of ζ is eventually positive. -/
theorem M_pos_eventually : ∀ᶠ p in idxF, 1 ≤ p.2.2.2.1 := by
  unfold idxF
  refine eventually_curry_iff.mpr (.of_forall fun _ => eventually_curry_iff.mpr
    (.of_forall fun _ => eventually_curry_iff.mpr (.of_forall fun _ => eventually_curry_iff.mpr ?_)))
  filter_upwards [eventually_ge_atTop 1] with M hM
  exact .of_forall fun _ => hM

/-- The real bound of the value box of a panel at the centre `c`. -/
noncomputable def boxReal0 (N kk Q : ℕ) (bs : List ℕ) (h c : ℂ) : ℝ :=
  encReal (panelExact bs (2 * kk) N 0 1 c) h (absSum h / 2)
    (panelErrReal c bs (2 * kk) N 0 1 (absSum h / 2) +
      ∑ q' ∈ Finset.Icc 2 Q, epsReal2 kk N q' (absSum (c - 1) + 1 / 4 + 1) (absSum c + 1 / 4 + 1))

/-- The real bound of the derivative box of a panel at the centre `c`. -/
noncomputable def boxReal1 (N kk Q : ℕ) (bs : List ℕ) (h c : ℂ) : ℝ :=
  encReal (panelExact bs (2 * kk) N 1 1 c) h (absSum h / 2)
    (panelErrReal c bs (2 * kk) N 1 1 (absSum h / 2) + 8 *
      ∑ q' ∈ Finset.Icc 2 Q, epsReal2 kk N q' (absSum (c - 1) + 1 / 4 + 1) (absSum c + 1 / 4 + 1))

/-- The four spans of the boxes of a panel are at most `w`. -/
def PanelNarrow (k : ℕ) (w : ℝ) (q : Panel) : Prop :=
  ((reSpan k q.value).width : ℝ) ≤ w ∧ ((imSpan k q.value).width : ℝ) ≤ w ∧
    ((reSpan k q.derivative).width : ℝ) ≤ w ∧ ((imSpan k q.derivative).width : ℝ) ≤ w

/-! ## The data of a base, at an index

Stated with explicit terms (no local definitions, no holes), so that the elaborator does not
unfold `sideBaseB`. -/

/-- The data of one base are tame along the indices. -/
theorem baseB_tame {k₀ k₁ b : ℕ} (hb : 1 ≤ b) {x y hx hy : ℚ}
    (hk₀ : |(-qc x y * (Real.log b : ℂ)).re| + |(-qc x y * (Real.log b : ℂ)).im| < 2 ^ k₀)
    (hk₁ : |(-qc hx hy * (Real.log b : ℂ)).re| + |(-qc hx hy * (Real.log b : ℂ)).im| < 2 ^ k₁) :
    SideTame idxF idxP (fun p => sideBaseB (idxP p) 1 p.1 k₀ k₁ p.2.1 (qCBall (idxP p) x y)
      (qCBall (idxP p) hx hy) b) := by
  have h1 := qCBall_tame_inner x y
  have h2 := qCBall_tame_inner hx hy
  have c1 : ∀ᶠ q in innerF, (qCBall q.2.2 x y).Contains q.2.2 (qc x y) :=
    .of_forall fun q => qCBall_sound q.2.2 x y
  have c2 : ∀ᶠ q in innerF, (qCBall q.2.2 hx hy).Contains q.2.2 (qc hx hy) :=
    .of_forall fun q => qCBall_sound q.2.2 hx hy
  have h := sideBaseB_tame (m := innerF) (prec := fun q : ℕ × ℕ × ℕ => q.2.2) tendsto_innerP (K := 1) hb
    h1 h2 c1 c2 hk₀ hk₁
  exact h

/-- The data of one base are eventually sound. -/
theorem baseB_sound {k₀ k₁ b : ℕ} (hb : 1 ≤ b) {x y hx hy : ℚ}
    (hk₀ : |(-qc x y * (Real.log b : ℂ)).re| + |(-qc x y * (Real.log b : ℂ)).im| < 2 ^ k₀)
    (hk₁ : |(-qc hx hy * (Real.log b : ℂ)).re| + |(-qc hx hy * (Real.log b : ℂ)).im| < 2 ^ k₁) :
    ∀ᶠ p in idxF, (sideBaseB (idxP p) 1 p.1 k₀ k₁ p.2.1 (qCBall (idxP p) x y)
      (qCBall (idxP p) hx hy) b).Sound (idxP p) (qc x y) (qc hx hy) 1 :=
  ((sideBaseBOk_eventually hb hk₀ hk₁).and d_pos_eventually).mono fun p h =>
    sideBaseB_sound h.2 (qCBall_sound (idxP p) x y) (qCBall_sound (idxP p) hx hy) hb h.1

/-! ## One panel -/

/-- **The `j`-th panel of a slice** passes its tests, with narrow boxes, from some index on. -/
theorem panel_at {N kk k₀ k₁ k Q j : ℕ} (hN : 1 ≤ N) {x y hx hy : ℚ}
    (hk₀ : ∀ b, 1 ≤ b → b ≤ N → |(-qc x y * (Real.log b : ℂ)).re| +
      |(-qc x y * (Real.log b : ℂ)).im| < 2 ^ k₀)
    (hk₁ : ∀ b, 1 ≤ b → b ≤ N → |(-qc hx hy * (Real.log b : ℂ)).re| +
      |(-qc hx hy * (Real.log b : ℂ)).im| < 2 ^ k₁)
    (hh8 : absSum (qc hx hy) < 1 / 8) (hlog : absSum (qc hx hy) / 2 * Real.log N < 1)
    (hre : 4 ≤ (qc x y + j * qc hx hy).re - 1 / 4 + 2 * kk)
    (hQ : (qc x y + j * qc hx hy).re + 2 * kk ≤ Q)
    {ε' η : ℝ} (hη : 0 < η)
    (hW0 : boxReal0 N kk Q (List.range' 1 (N - 1)) (qc hx hy) (qc x y + j * qc hx hy) ≤ ε')
    (hW1 : boxReal1 N kk Q (List.range' 1 (N - 1)) (qc hx hy) (qc x y + j * qc hx hy) ≤ ε') :
    ∀ᶠ p in idxF,
      (decide (cnormUB (qCBall (idxP p) hx hy) / 2 + 1 < 2 ^ idxP p / 4) &&
        decide (2 ≤ qOf (idxP p) (2 ^ idxP p / 4) kk
          ((fun D => cadd D (qCBall (idxP p) hx hy))^[j] (qCBall (idxP p) x y))) &&
        decide (((qOf (idxP p) (2 ^ idxP p / 4) kk
          ((fun D => cadd D (qCBall (idxP p) hx hy))^[j] (qCBall (idxP p) x y)) : ℤ) - 2 * kk) *
            2 ^ idxP p ≤
          ((fun D => cadd D (qCBall (idxP p) hx hy))^[j] (qCBall (idxP p) x y)).re.lo -
            (2 ^ idxP p / 4 : ℕ)) &&
        panelOk (idxP p) p.2.2.1 (cnormUB (qCBall (idxP p) hx hy) / 2 + 1) p.2.2.2.1 (2 * kk) 0
          ((fun D => cadd D (qCBall (idxP p) hx hy))^[j] (qCBall (idxP p) x y))
          (((List.range' 1 (N - 1)).map fun b q => ((SideBase.next (idxP q))^[j]
            (sideBaseB (idxP q) 1 q.1 k₀ k₁ q.2.1 (qCBall (idxP q) x y)
              (qCBall (idxP q) hx hy) b)).head).map (· p))
          ((SideBase.next (idxP p))^[j] (sideBaseB (idxP p) 1 p.1 k₀ k₁ p.2.1
            (qCBall (idxP p) x y) (qCBall (idxP p) hx hy) N)).base &&
        panelOk (idxP p) p.2.2.1 (cnormUB (qCBall (idxP p) hx hy) / 2 + 1) p.2.2.2.1 (2 * kk)
          (0 + 1) ((fun D => cadd D (qCBall (idxP p) hx hy))^[j] (qCBall (idxP p) x y))
          (((List.range' 1 (N - 1)).map fun b q => ((SideBase.next (idxP q))^[j]
            (sideBaseB (idxP q) 1 q.1 k₀ k₁ q.2.1 (qCBall (idxP q) x y)
              (qCBall (idxP q) hx hy) b)).head).map (· p))
          ((SideBase.next (idxP p))^[j] (sideBaseB (idxP p) 1 p.1 k₀ k₁ p.2.1
            (qCBall (idxP p) x y) (qCBall (idxP p) hx hy) N)).base) = true ∧
      PanelNarrow k (ε' + η + 2 / 2 ^ k)
        (panelBoxes (idxP p) p.2.2.1 1 (cnormUB (qCBall (idxP p) hx hy) / 2 + 1) (2 ^ idxP p / 4)
          p.2.2.2.1 kk N (qOf (idxP p) (2 ^ idxP p / 4) kk
            ((fun D => cadd D (qCBall (idxP p) hx hy))^[j] (qCBall (idxP p) x y))) k
          ((fun D => cadd D (qCBall (idxP p) hx hy))^[j] (qCBall (idxP p) x y))
          (qCBall (idxP p) hx hy)
          (((List.range' 1 (N - 1)).map fun b q => ((SideBase.next (idxP q))^[j]
            (sideBaseB (idxP q) 1 q.1 k₀ k₁ q.2.1 (qCBall (idxP q) x y)
              (qCBall (idxP q) hx hy) b)).head).map (· p))
          ((SideBase.next (idxP p))^[j] (sideBaseB (idxP p) 1 p.1 k₀ k₁ p.2.1
            (qCBall (idxP p) x y) (qCBall (idxP p) hx hy) N)).base) := by
  have hp := tendsto_idxP
  have tS : CTame idxF idxP (fun p => qCBall (idxP p) x y) := qCBall_tame hp x y
  have tH : CTame idxF idxP (fun p => qCBall (idxP p) hx hy) := qCBall_tame hp hx hy
  have cH : ∀ᶠ p in idxF, (qCBall (idxP p) hx hy).Contains (idxP p) (qc hx hy) :=
    .of_forall fun p => qCBall_sound (idxP p) hx hy
  have tC := centre_iterate_tame tS tH j
  have cC : ∀ᶠ p in idxF, ((fun D => cadd D (qCBall (idxP p) hx hy))^[j]
      (qCBall (idxP p) x y)).Contains (idxP p) (qc x y + j * qc hx hy) :=
    .of_forall fun p => centre_iterate_contains (qCBall_sound (idxP p) x y)
      (qCBall_sound (idxP p) hx hy) j
  have hhs : List.Forall₂ (fun g b => HeadTame idxF idxP g ∧ (∀ i, (g i).n = b) ∧
      ∀ᶠ i in idxF, (g i).Sound (idxP i) (qc x y + j * qc hx hy) 1)
      ((List.range' 1 (N - 1)).map fun b q => ((SideBase.next (idxP q))^[j]
        (sideBaseB (idxP q) 1 q.1 k₀ k₁ q.2.1 (qCBall (idxP q) x y)
          (qCBall (idxP q) hx hy) b)).head)
      (List.range' 1 (N - 1)) := by
    rw [List.forall₂_map_left_iff]
    refine List.forall₂_same.mpr fun b hb => ?_
    have hb' := List.mem_range'_1.mp hb
    have hb1 : 1 ≤ b := hb'.1
    have hbN : b ≤ N := by omega
    have tb := baseB_tame (x := x) (y := y) (hx := hx) (hy := hy) hb1 (hk₀ b hb1 hbN)
      (hk₁ b hb1 hbN)
    have tbj := (tb.nextN hp j).head
    refine ⟨tbj, fun i => ?_, ?_⟩
    · show ((SideBase.next (idxP i))^[j] (sideBaseB (idxP i) 1 i.1 k₀ k₁ i.2.1
        (qCBall (idxP i) x y) (qCBall (idxP i) hx hy) b)).n = b
      rw [next_iterate_n]
      rfl
    · exact (baseB_sound (x := x) (y := y) (hx := hx) (hy := hy) hb1 (hk₀ b hb1 hbN)
        (hk₁ b hb1 hbN)).mono fun i s => SideBase.head_sound (next_iterate_sound s)
  have tN := (baseB_tame (x := x) (y := y) (hx := hx) (hy := hy) hN (hk₀ N hN le_rfl)
    (hk₁ N hN le_rfl)).nextN hp j
  have hn : ∀ i, ((SideBase.next (idxP i))^[j] (sideBaseB (idxP i) 1 i.1 k₀ k₁ i.2.1
      (qCBall (idxP i) x y) (qCBall (idxP i) hx hy) N)).base.1 = N := fun i => by
    show ((SideBase.next (idxP i))^[j] (sideBaseB (idxP i) 1 i.1 k₀ k₁ i.2.1
      (qCBall (idxP i) x y) (qCBall (idxP i) hx hy) N)).n = N
    rw [next_iterate_n]
    rfl
  have hl : ∀ᶠ i in idxF, ((SideBase.next (idxP i))^[j] (sideBaseB (idxP i) 1 i.1 k₀ k₁ i.2.1
      (qCBall (idxP i) x y) (qCBall (idxP i) hx hy) N)).base.Sound (idxP i)
        (qc x y + j * qc hx hy) :=
    (baseB_sound (x := x) (y := y) (hx := hx) (hy := hy) hN (hk₀ N hN le_rfl)
      (hk₁ N hN le_rfl)).mono fun i s => SideBase.base_sound (next_iterate_sound s)
  have T := panel_tests_eventually (ι := Idx) (l := idxF) (prec := idxP)
    (np := fun p : Idx => p.2.2.1) (M := fun p : Idx => p.2.2.2.1) hp
    (kk := kk) hN tC cC tH cH hhs
    (fun b hb => by have := List.mem_range'_1.mp hb; omega) hn tN.L hl
    (ρ := fun p : Idx => 2 ^ idxP p / 4) (fun _ => rfl) hh8 hlog hre
  have W := panel_widths_eventually (ι := Idx) (l := idxF) (prec := idxP)
    (np := fun p : Idx => p.2.2.1) (M := fun p : Idx => p.2.2.2.1) hp
    idx_piTame M_pos_eventually (kk := kk) (Q := Q) (k := k) hN tC cC tH cH hhs hn tN.Z₀ tN.L hl
    (ρ := fun p : Idx => 2 ^ idxP p / 4) (fun _ => rfl) hh8 hre hQ hη
  unfold boxReal0 at hW0
  unfold boxReal1 at hW1
  filter_upwards [T, W] with p a b
  obtain ⟨w1, w2, w3, w4⟩ := b
  exact ⟨a, w1.trans (by linarith), w2.trans (by linarith), w3.trans (by linarith),
    w4.trans (by linarith)⟩


/-! ## One slice -/

/-- **One slice.** -/
theorem slice_eventually {N kk k₀ k₁ k Q n : ℕ} (hN : 1 ≤ N) {sx sy hx hy : ℚ}
    (hk₀ : ∀ b, 1 ≤ b → b ≤ N → |(-qc (sx + hx / 2) (sy + hy / 2) * (Real.log b : ℂ)).re| +
      |(-qc (sx + hx / 2) (sy + hy / 2) * (Real.log b : ℂ)).im| < 2 ^ k₀)
    (hk₁ : ∀ b, 1 ≤ b → b ≤ N → |(-qc hx hy * (Real.log b : ℂ)).re| +
      |(-qc hx hy * (Real.log b : ℂ)).im| < 2 ^ k₁)
    (hh8 : absSum (qc hx hy) < 1 / 8) (hlog : absSum (qc hx hy) / 2 * Real.log N < 1)
    (hre : ∀ j < n, 4 ≤ (qc (sx + hx / 2) (sy + hy / 2) + j * qc hx hy).re - 1 / 4 + 2 * kk)
    (hQ : ∀ j < n, (qc (sx + hx / 2) (sy + hy / 2) + j * qc hx hy).re + 2 * kk ≤ Q)
    {ε' η : ℝ} (hη : 0 < η)
    (hW : ∀ j < n,
      boxReal0 N kk Q (List.range' 1 (N - 1)) (qc hx hy)
        (qc (sx + hx / 2) (sy + hy / 2) + j * qc hx hy) ≤ ε' ∧
      boxReal1 N kk Q (List.range' 1 (N - 1)) (qc hx hy)
        (qc (sx + hx / 2) (sy + hy / 2) + j * qc hx hy) ≤ ε') :
    ∀ᶠ p in idxF, sideTests (prAt N kk k₀ k₁ p) n sx sy hx hy = true ∧
      ∀ q ∈ sidePanels (prAt N kk k₀ k₁ p) k n sx sy hx hy, PanelNarrow k (ε' + η + 2 / 2 ^ k) q := by
  have all := eventually_forall_list (List.range n) fun j hj =>
    have hj' := List.mem_range.mp hj
    panel_at (j := j) (k := k) hN hk₀ hk₁ hh8 hlog (hre j hj') (hQ j hj') hη (hW j hj').1
      (hW j hj').2
  have oks := eventually_forall_list (List.range' 1 N) fun b hb =>
    have hb' := List.mem_range'_1.mp hb
    sideBaseBOk_eventually hb'.1 (hk₀ b hb'.1 (by omega)) (hk₁ b hb'.1 (by omega))
  filter_upwards [all, oks] with p hpan hok
  constructor
  · unfold sideTests
    simp only [prAt, Bool.and_eq_true, List.all_eq_true]
    refine ⟨fun b hb => hok b hb, ?_⟩
    rw [sidePre_iff]
    intro j hj
    have := (hpan j (List.mem_range.mpr hj)).1
    simp only [List.map_map, Function.comp_def] at this ⊢
    exact this
  · intro q hq
    unfold sidePanels at hq
    simp only [prAt] at hq
    rw [sideBoxes_eq] at hq
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
    have := (hpan j hj).2
    simp only [List.map_map, Function.comp_def] at this ⊢
    exact this


end Topimatic.PublicProver
