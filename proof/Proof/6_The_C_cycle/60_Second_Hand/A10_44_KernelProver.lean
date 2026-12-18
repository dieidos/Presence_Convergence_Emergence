/- Second Hand (cycle C, reception) and the return; edge served: A10 (soundness of a checked reading), with T13 for the counts and T8 for the fixity; read at AF through T1 (❤ = ♡ ⇔ RH).
Principal attachment: A10; location: Proof.
Used by the 33 anchors: none. -/
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_43_PublicProver

/-! # The public prover of the kernel, on any evaluator of boxes

`PublicProver` fixes the search; this file fixes what is searched. A `BoxEvaluator` turns a code
into a verification rectangle, a scale, an enclosure of `1/(2π)`, a number of panels per side
and, for every panel, a box for the value and a box for the derivative, with a computable test
`ok` whose success implies that the boxes are sound. From it:

* `BoxEvaluator.build`: the binary piece of a code, a `def`. The count is recomputed from the
  boxes, the cut is rebuilt by the checks of the reader (`mkCut`), and its bytes are written
  (`encodeCut`); nothing is returned if a check fails.
* `kernelProver`: at rank `n`, the piece of the `n`-th code.
* `kernelProver_sound`: what it returns has sound boxes.
* `cut_of_small_boxes`: **the threshold.** For a verification rectangle whose contour does not
  vanish there is a width `ε > 0` such that sound boxes narrower than `ε`, at a scale fine
  enough for the number of panels, exclude zero and give a recomputed sum that isolates the
  number of occurrences in the cell. What is acquired (the minimum of `|F|` on the contour),
  minus the controlled cost (the width of the boxes), is the margin.
* `BoxEvaluator.Shrinks`: the boxes of the evaluator can be made as narrow as wished, at a
  scale as fine as wished, with a passing test. It bears on the evaluator alone.
* `kernelProver_covers_iff_RH`: under `Shrinks`, the public prover of the kernel covers every
  occurrence if and only if the Riemann hypothesis holds.

What this file does not say: it does not prove the Riemann hypothesis; it gives no bound on the
rank; coverage is claimed under the Riemann hypothesis only. No `sorry`, no `axiom`. -/

namespace Topimatic.PublicProver
open Complex AliciaContourPiece AliciaContourPanels MirrorTate TopimaticsClosure ScaledPieces
open Topimatic.AliciaVerificationRectangle

local notation "σ" => mirrorInv ZetaSpectrum.spectrum

/-- The two boxes of a panel hold the function and its derivative along a segment. -/
def BoxesAt (k : ℕ) (b : Box × Box) (g : Segment) : Prop :=
  ∀ u ∈ Set.Icc (0:ℝ) 1, containsAt k b.1 (entireRegularized (g.point u)) ∧
    containsAt k b.2 (deriv entireRegularized (g.point u))

/-- The four spans of the two boxes of a panel are at most `ε` wide. -/
def Narrow (k : ℕ) (ε : ℚ) (b : Box × Box) : Prop :=
  (reSpan k b.1).width ≤ ε ∧ (imSpan k b.1).width ≤ ε ∧
    (reSpan k b.2).width ≤ ε ∧ (imSpan k b.2).width ≤ ε

/-- The panels of a list of boxes, with an empty column of contributions. -/
def panelsOf (bs : List (Box × Box)) : List Panel := bs.map fun b => ⟨b.1, b.2, ⟨0, 0, 0, 0⟩⟩

/-- **An evaluator of boxes.** -/
structure BoxEvaluator (Code : Type) where
  w : Code → ℚ
  a : Code → ℚ
  top : Code → ℚ
  scale : Code → ℕ
  blocks : Code → ℕ
  piSpan : Code → Span
  boxes : Code → List (Box × Box)
  ok : Code → Bool
  sound : ∀ c, ok c = true → (piSpan c).contains (1 / (2 * Real.pi)) ∧
    List.Forall₂ (BoxesAt (scale c)) (boxes c)
      (contourParts (cornerLo (w c) (a c)) (cornerHi (w c) (top c)) (blocks c))

variable {Code : Type}

/-- The count read from the recomputed sum of a code: the integer just above its lower end. -/
def BoxEvaluator.count (E : BoxEvaluator Code) (c : Code) : ℕ :=
  match sumQBound (E.scale c) (E.piSpan c) ((panelsOf (E.boxes c)).zip
      (AliciaVerificationRectangle.flows (E.w c) (E.a c) (E.top c) (E.blocks c))) with
  | some S => ⌈S.lo⌉.toNat
  | none => 0

/-- The checked cut of a code, rebuilt by the checks of the reader. -/
def BoxEvaluator.cut (E : BoxEvaluator Code) (c : Code) :
    Option (CheckedCutAt (E.scale c) (E.piSpan c) (E.w c) (E.a c)) :=
  mkCut (E.scale c) (E.piSpan c) (E.w c) (E.a c) (E.top c) (E.blocks c) (E.count c)
    (withCount (E.scale c) (E.count c) (panelsOf (E.boxes c)))

/-- **The binary piece of a code**: the bytes of its cut, if the test of the evaluator and the
checks of the reader pass. -/
def BoxEvaluator.build (E : BoxEvaluator Code) (c : Code) : Option ByteArray :=
  if E.ok c = true ∧ 0 < E.w c ∧ 0 < E.a c then
    match E.cut c with
    | some cut => some (ByteArray.mk (encodeCut cut).toArray)
    | none => none
  else none

/-- **The public prover of the kernel.** At rank `n`, the binary piece of the `n`-th code. -/
def kernelProver [Denumerable Code] (E : BoxEvaluator Code) (n : ℕ) : Option ByteArray :=
  E.build (Denumerable.ofNat Code n)

/-! ## Soundness -/

theorem mkCut_fields {k : ℕ} {π₀ : Span} {w a top : ℚ} {blocks count : ℕ} {ps : List Panel}
    {c : CheckedCutAt k π₀ w a} (h : mkCut k π₀ w a top blocks count ps = some c) :
    c.top = top ∧ c.blocks = blocks ∧ c.contour.panels = ps := by
  unfold mkCut at h
  split_ifs at h
  split at h
  all_goals first | (cases h; exact ⟨rfl, rfl, rfl⟩) | cases h

theorem forall₂_panelsOf {k : ℕ} {bs : List (Box × Box)} {gs : List Segment}
    (h : List.Forall₂ (BoxesAt k) bs gs) :
    List.Forall₂ (SampledAt k entireRegularized) (panelsOf bs) gs := by
  unfold panelsOf
  rw [List.forall₂_map_left_iff]
  exact h

theorem forall₂_withCount_sampled {k N : ℕ} {ps : List Panel} {gs : List Segment}
    (h : List.Forall₂ (SampledAt k entireRegularized) ps gs) :
    List.Forall₂ (SampledAt k entireRegularized) (withCount k N ps) gs := by
  refine forall₂_withCount ?_ h
  intro p q g hv hd h u hu
  have := h u hu
  rw [← hv, ← hd]
  exact this

/-- The piece built from a code has sound boxes. -/
theorem BoxEvaluator.build_sound (E : BoxEvaluator Code) {c : Code} {b : ByteArray}
    (h : E.build c = some b) : BinSound b := by
  unfold BoxEvaluator.build at h
  split_ifs at h with hc
  obtain ⟨ok, hw, ha⟩ := hc
  cases hcut : E.cut c with
  | none => rw [hcut] at h; cases h
  | some cut =>
    rw [hcut] at h
    cases h
    obtain ⟨ft, fb, fp⟩ := mkCut_fields hcut
    obtain ⟨hπ, samples⟩ := E.sound c ok
    have sound : cut.Sound := by
      refine ⟨hπ, ?_⟩
      rw [ft, fb, fp]
      exact forall₂_withCount_sampled (forall₂_panelsOf samples)
    obtain ⟨c', hc', ht, hb, _, hp⟩ := receiveBin_encode hw ha cut
    intro e he
    have he' : receiveBin (encodeCut cut) = some e := by simpa using he
    rw [hc'] at he'
    cases he'
    exact sound_of_fields cut c' ht hb hp sound

/-- **Soundness of the public prover of the kernel.** -/
theorem kernelProver_sound [Denumerable Code] (E : BoxEvaluator Code) {n : ℕ} {b : ByteArray}
    (h : kernelProver E n = some b) : BinSound b :=
  E.build_sound h

/-- If it covers every occurrence, the Riemann hypothesis holds. -/
theorem rh_of_kernelProver [Denumerable Code] (E : BoxEvaluator Code)
    (coverage : ∀ i, ∃ n b, kernelProver E n = some b ∧ acceptFull i b = true) :
    RiemannHypothesis :=
  rh_of_full_verifier (fun _ => kernelProver E) coverage

/-! ## The threshold -/

private theorem forall₂_mem_left {α β : Type*} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → ∀ x ∈ l₁, ∃ y ∈ l₂, R x y
  | _, _, .nil, _, hx => by simp at hx
  | _, _, .cons h t, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_, List.mem_cons_self, h⟩
    · obtain ⟨y, hy, r⟩ := forall₂_mem_left t x hx
      exact ⟨y, List.mem_cons_of_mem _ hy, r⟩

private theorem span_ordered {s : Span} {y : ℝ} (h : s.contains y) : s.Ordered := by
  have := h.1.trans h.2
  show s.lo ≤ s.hi
  exact_mod_cast this

private theorem span_mag {s : Span} {y M : ℝ} {V ε : ℚ} (h : s.contains y) (hwid : s.width ≤ ε)
    (hε : ε ≤ 1) (hy : |y| ≤ M) (hV : M + 1 < V) : s.mag ≤ V := by
  have hq : s.hi - s.lo ≤ 1 := (show s.hi - s.lo ≤ ε from hwid).trans hε
  have hw' : (s.hi : ℝ) - s.lo ≤ 1 := by exact_mod_cast hq
  obtain ⟨y1, y2⟩ := abs_le.mp hy
  obtain ⟨l, u⟩ := h
  have a1 : |(s.lo : ℝ)| ≤ V := abs_le.mpr ⟨by linarith, by linarith⟩
  have a2 : |(s.hi : ℝ)| ≤ V := abs_le.mpr ⟨by linarith, by linarith⟩
  have : ((max |s.lo| |s.hi| : ℚ) : ℝ) ≤ V := by
    rw [Rat.cast_max, Rat.cast_abs, Rat.cast_abs]
    exact max_le a1 a2
  show max |s.lo| |s.hi| ≤ V
  exact_mod_cast this

private theorem span_away {s : Span} {y m : ℝ} {ρ ε : ℚ} (h : s.contains y) (hwid : s.width ≤ ε)
    (hερ : ε ≤ ρ) (hρ : (ρ : ℝ) < m / 4) (hy : m / 2 ≤ |y|) : ρ ≤ s.lo ∨ s.hi ≤ -ρ := by
  have hq : s.hi - s.lo ≤ ρ := (show s.hi - s.lo ≤ ε from hwid).trans hερ
  have hw' : (s.hi : ℝ) - s.lo ≤ ρ := by exact_mod_cast hq
  obtain ⟨l, u⟩ := h
  rcases le_total 0 y with y0 | y0
  · rw [abs_of_nonneg y0] at hy
    left
    have : (ρ : ℝ) ≤ s.lo := by linarith
    exact_mod_cast this
  · rw [abs_of_nonpos y0] at hy
    right
    have : ((s.hi : ℚ) : ℝ) ≤ ((-ρ : ℚ) : ℝ) := by push_cast; linarith
    exact_mod_cast this

private theorem excludes_of_away {k : ℕ} {b : Box} {ρ : ℚ} (hρ : 0 < ρ)
    (h : (ρ ≤ (reSpan k b).lo ∨ (reSpan k b).hi ≤ -ρ) ∨
      (ρ ≤ (imSpan k b).lo ∨ (imSpan k b).hi ≤ -ρ)) : b.excludesZero = true := by
  have s : (0 : ℚ) < sc k := by exact_mod_cast sc_pos k
  have pos : ∀ z : ℤ, ρ ≤ (z : ℚ) / sc k → 0 < z := by
    intro z hz
    have h1 : (0 : ℚ) < (z : ℚ) / sc k := lt_of_lt_of_le hρ hz
    have h2 : (z : ℚ) = (z : ℚ) / sc k * sc k := by field_simp
    have h3 : (0 : ℚ) < z := by rw [h2]; exact mul_pos h1 s
    exact_mod_cast h3
  have neg : ∀ z : ℤ, (z : ℚ) / sc k ≤ -ρ → z < 0 := by
    intro z hz
    have h1 : (z : ℚ) / sc k < 0 := lt_of_le_of_lt hz (by linarith)
    have h2 : (z : ℚ) = (z : ℚ) / sc k * sc k := by field_simp
    have h3 : (z : ℚ) < 0 := by rw [h2]; exact mul_neg_of_neg_of_pos h1 s
    exact_mod_cast h3
  simp only [Box.excludesZero, Bool.or_eq_true, decide_eq_true_eq]
  rcases h with (h | h) | (h | h)
  · exact Or.inl (Or.inl (Or.inr (pos _ h)))
  · exact Or.inl (Or.inl (Or.inl (neg _ h)))
  · exact Or.inr (pos _ h)
  · exact Or.inl (Or.inr (neg _ h))

private theorem big_coord {c : ℂ} {m : ℝ} (hm : 0 < m) (h : m ≤ ‖c‖) :
    m / 2 ≤ |c.re| ∨ m / 2 ≤ |c.im| := by
  by_contra hc
  rw [not_or, not_le, not_le] at hc
  have e : ‖c‖ ^ 2 = c.re ^ 2 + c.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have h1 : c.re ^ 2 < (m / 2) ^ 2 := by
    rw [← sq_abs]; exact pow_lt_pow_left₀ hc.1 (abs_nonneg _) two_ne_zero
  have h2 : c.im ^ 2 < (m / 2) ^ 2 := by
    rw [← sq_abs]; exact pow_lt_pow_left₀ hc.2 (abs_nonneg _) two_ne_zero
  have h3 : m ^ 2 ≤ ‖c‖ ^ 2 := pow_le_pow_left₀ hm.le h 2
  nlinarith

private theorem third_of (X ε : ℚ) (X0 : 0 ≤ X) (h : ε ≤ 1 / (3 * (X + 1))) :
    X * ε < 1 / 3 := by
  have h1 : X * ε ≤ X * (1 / (3 * (X + 1))) := mul_le_mul_of_nonneg_left h X0
  have h2 : X * (1 / (3 * (X + 1))) < 1 / 3 := by
    rw [mul_one_div, div_lt_iff₀ (by positivity)]
    linarith
  linarith

/-- **The threshold.** For a verification rectangle whose contour does not vanish, there is a
width `ε > 0` such that, for every number of panels per side, from some scale on, sound boxes
narrower than `ε`, with an enclosure of `1/(2π)` narrower than `ε`, all exclude zero and give a
recomputed sum that isolates the number of occurrences in the cell. -/
theorem cut_of_small_boxes {w a t : ℚ} (hw : 0 < w) (ha : 0 < a) (hat : a ≤ t)
    (clear : ∀ s, EF.OnBoundary (cornerLo w a) (cornerHi w t) s → regularized s ≠ 0) :
    ∃ ε : ℚ, 0 < ε ∧ ∀ n : ℕ, 0 < n → ∃ k₀ : ℕ, ∀ (k : ℕ) (π₀ : Span) (bs : List (Box × Box)),
      k₀ ≤ k → π₀.contains (1 / (2 * Real.pi)) → π₀.mag ≤ 1 → π₀.width ≤ ε →
      List.Forall₂ (BoxesAt k) bs (contourParts (cornerLo w a) (cornerHi w t) n) →
      (∀ b ∈ bs, Narrow k ε b) →
      (∀ p ∈ panelsOf bs, p.value.excludesZero = true) ∧
      ∃ S, sumQBound k π₀ ((panelsOf bs).zip (AliciaVerificationRectangle.flows w a t n)) = some S ∧
        S.isolatesNat (below w a t).card := by
  classical
  have ha' : (0:ℝ) < a := by exact_mod_cast ha
  have hat' : (a:ℝ) ≤ t := by exact_mod_cast hat
  have ne1 : ∀ s, EF.OnBoundary (cornerLo w a) (cornerHi w t) s → s ≠ 1 := by
    intro s hb
    have hs := boundary_in_rect hb
    have h2 : s.im ∈ Set.Icc (a:ℝ) t := Set.uIcc_of_le hat' ▸ hs.2
    rintro rfl
    simp at h2
    linarith [h2.1]
  have eq : ∀ s, EF.OnBoundary (cornerLo w a) (cornerHi w t) s →
      entireRegularized =ᶠ[nhds s] regularized := fun s hb =>
    entireRegularized_eventuallyEq (ne1 s hb)
  have clearF : ∀ s, EF.OnBoundary (cornerLo w a) (cornerHi w t) s → entireRegularized s ≠ 0 :=
    fun s hb => by rw [(eq s hb).eq_of_nhds]; exact clear s hb
  -- the minimum of |F| on the contour, and bounds of |F| and |F'|
  have hF := differentiable_entireRegularized
  have hK : IsCompact (boundarySet (cornerLo w a) (cornerHi w t)) := isCompact_boundary _ _
  have hne : (boundarySet (cornerLo w a) (cornerHi w t)).Nonempty := ⟨_, lo_mem_boundary _ _⟩
  have hFc : Continuous entireRegularized := hF.continuous
  have hD : Differentiable ℂ (deriv entireRegularized) :=
    fun s => ((hF.analyticAt s).deriv).differentiableAt
  have hDc : Continuous (deriv entireRegularized) := hD.continuous
  obtain ⟨z0, hz0, hmin⟩ := hK.exists_isMinOn hne (continuous_norm.comp hFc).continuousOn
  obtain ⟨m, hmdef⟩ : ∃ m : ℝ, m = ‖entireRegularized z0‖ := ⟨_, rfl⟩
  have hm : 0 < m := by rw [hmdef]; exact norm_pos_iff.mpr (clearF z0 hz0)
  have hmin' : ∀ z ∈ boundarySet (cornerLo w a) (cornerHi w t), m ≤ ‖entireRegularized z‖ :=
    fun z hz => by rw [hmdef]; exact isMinOn_iff.mp hmin z hz
  obtain ⟨M0, hM0⟩ := hK.exists_bound_of_continuousOn hFc.continuousOn
  obtain ⟨M1, hM1⟩ := hK.exists_bound_of_continuousOn hDc.continuousOn
  obtain ⟨V, hV⟩ := exists_rat_gt (M0 + 1)
  obtain ⟨D, hD'⟩ := exists_rat_gt (M1 + 1)
  have M00 : 0 ≤ M0 := (norm_nonneg _).trans (hM0 _ (lo_mem_boundary _ _))
  have M10 : 0 ≤ M1 := (norm_nonneg _).trans (hM1 _ (lo_mem_boundary _ _))
  have V0 : (0:ℚ) < V := by exact_mod_cast (show (0:ℝ) < V by linarith)
  have D0 : (0:ℚ) < D := by exact_mod_cast (show (0:ℝ) < D by linarith)
  obtain ⟨ρ, ρ0, ρm⟩ := exists_rat_btwn (show (0:ℝ) < m / 4 by linarith)
  have ρ0' : (0:ℚ) < ρ := by exact_mod_cast ρ0
  have μ0 : 0 < ρ * ρ := mul_pos ρ0' ρ0'
  have Per0 : (0:ℚ) ≤ 4 * w + 2 * (t - a) := by linarith
  obtain ⟨X, hX⟩ : ∃ X : ℚ, X = (4 * w + 2 * (t - a)) * (2 * V * D / (ρ * ρ)) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℚ, Y = (4 * w + 2 * (t - a)) *
      (8 * V * V * D / (ρ * ρ * (ρ * ρ)) + 2 * (V + D) / (ρ * ρ)) := ⟨_, rfl⟩
  have X0 : 0 ≤ X := by rw [hX]; positivity
  have Y0 : 0 ≤ Y := by rw [hY]; positivity
  -- the width
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℚ, ε = min (min (1 / (3 * (X + 1))) (1 / (3 * (Y + 1)))) (min ρ 1) :=
    ⟨_, rfl⟩
  have ε0 : 0 < ε := by
    rw [hεdef]
    exact lt_min (lt_min (by positivity) (by positivity)) (lt_min ρ0' one_pos)
  have εX : ε ≤ 1 / (3 * (X + 1)) := by
    rw [hεdef]; exact (min_le_left _ _).trans (min_le_left _ _)
  have εY : ε ≤ 1 / (3 * (Y + 1)) := by
    rw [hεdef]; exact (min_le_left _ _).trans (min_le_right _ _)
  have ερ : ε ≤ ρ := by rw [hεdef]; exact (min_le_right _ _).trans (min_le_left _ _)
  have ε1 : ε ≤ 1 := by rw [hεdef]; exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε, ε0, fun n n0 => ?_⟩
  -- the scale
  obtain ⟨k₀, hk₀⟩ := pow_unbounded_of_one_lt (24 * (n:ℚ) + 1) (by norm_num : (1:ℚ) < 2)
  refine ⟨k₀, fun k π₀ bs hk hπ mπ wπ samplesB narrow => ?_⟩
  have sk : (24 * (n:ℚ) + 1) < (sc k : ℚ) := by
    have h1 : (2:ℚ) ^ k₀ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
    have h2 : ((sc k : ℤ) : ℚ) = 2 ^ k := by simp [sc]
    rw [h2]
    linarith
  have sk0 : (0:ℚ) < sc k := by exact_mod_cast sc_pos k
  have zero_mem : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have oπ : π₀.Ordered := span_ordered hπ
  have samples := forall₂_panelsOf samplesB
  have len : (panelsOf bs).length = 4 * n := by
    rw [samples.length_eq, length_contourParts]
  -- the spans of each panel
  have spans : ∀ b ∈ bs,
      (reSpan k b.1).Ordered ∧ (imSpan k b.1).Ordered ∧
      (reSpan k b.2).Ordered ∧ (imSpan k b.2).Ordered ∧
      (reSpan k b.1).width ≤ ε ∧ (imSpan k b.1).width ≤ ε ∧
      (reSpan k b.2).width ≤ ε ∧ (imSpan k b.2).width ≤ ε ∧
      (reSpan k b.1).mag ≤ V ∧ (imSpan k b.1).mag ≤ V ∧
      (reSpan k b.2).mag ≤ D ∧ (imSpan k b.2).mag ≤ D ∧
      ρ * ρ ≤ ((reSpan k b.1).sq.add (imSpan k b.1).sq).lo ∧
      b.1.excludesZero = true := by
    intro b hb
    obtain ⟨g, hg, hbg⟩ := forall₂_mem_left samplesB b hb
    have g0 : g.point 0 ∈ boundarySet (cornerLo w a) (cornerHi w t) :=
      parts_on_boundary hg zero_mem
    obtain ⟨cv, cd⟩ := hbg 0 zero_mem
    obtain ⟨va, vb⟩ := contains_parts cv
    obtain ⟨dx, dy⟩ := contains_parts cd
    obtain ⟨wa, wb, wx, wy⟩ := narrow b hb
    have cm := hmin' _ g0
    have cM := hM0 _ g0
    have dM := hM1 _ g0
    have oa := span_ordered va
    have ob := span_ordered vb
    have big := big_coord hm cm
    have away : (ρ ≤ (reSpan k b.1).lo ∨ (reSpan k b.1).hi ≤ -ρ) ∨
        (ρ ≤ (imSpan k b.1).lo ∨ (imSpan k b.1).hi ≤ -ρ) := by
      rcases big with h | h
      · exact Or.inl (span_away va wa ερ ρm h)
      · exact Or.inr (span_away vb wb ερ ρm h)
    refine ⟨oa, ob, span_ordered dx, span_ordered dy, wa, wb, wx, wy,
      span_mag va wa ε1 ((abs_re_le_norm _).trans cM) hV,
      span_mag vb wb ε1 ((abs_im_le_norm _).trans cM) hV,
      span_mag dx wx ε1 ((abs_re_le_norm _).trans dM) hD',
      span_mag dy wy ε1 ((abs_im_le_norm _).trans dM) hD', ?_, excludes_of_away ρ0' away⟩
    have sqa : 0 ≤ (reSpan k b.1).sq.lo := le_max_left _ _
    have sqb : 0 ≤ (imSpan k b.1).sq.lo := le_max_left _ _
    show ρ * ρ ≤ (reSpan k b.1).sq.lo + (imSpan k b.1).sq.lo
    rcases away with h | h
    · linarith [sq_lo_ge oa ρ0' h]
    · linarith [sq_lo_ge ob ρ0' h]
  have sep : ∀ p ∈ panelsOf bs, p.value.excludesZero = true := by
    intro p hp
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hp
    exact (spans b hb).2.2.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨sep, ?_⟩
  -- the recomputed sum
  obtain ⟨S, hS, wS⟩ := sumQBound_width_of_panels (k := k) (π₀ := π₀) (w := w) (a := a) (t := t)
    (n := n) hw.le hat n0 len (ε := ε) (V := V) (D := D) (μ := ρ * ρ) (P := 1) ε0.le μ0 oπ mπ
    (by
      intro p hp
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hp
      obtain ⟨oa, ob, ox, oy, wa, wb, wx, wy, ma, mb, mx, my, den, _⟩ := spans b hb
      exact ⟨oa, ob, ox, oy, wa, wb, wx, wy, ma, mb, mx, my, den⟩)
  refine ⟨S, hS, ?_⟩
  -- its width is less than one
  have wid : S.width < 1 := by
    have e2 : (4 * w + 2 * (t - a)) *
        (2 * V * D / (ρ * ρ) * π₀.width +
          1 * ε * (8 * V * V * D / (ρ * ρ * (ρ * ρ)) + 2 * (V + D) / (ρ * ρ))) +
        4 * n * (2 / sc k) = X * π₀.width + Y * ε + 8 * n / sc k := by
      rw [hX, hY]; ring
    rw [e2] at wS
    have t1 : X * π₀.width < 1 / 3 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left wπ X0) (third_of X ε X0 εX)
    have t2 : Y * ε < 1 / 3 := third_of Y ε Y0 εY
    have t3 : 8 * (n:ℚ) / sc k < 1 / 3 := by
      rw [div_lt_iff₀ sk0]
      linarith
    linarith
  -- it holds the number of occurrences
  obtain ⟨_, inside⟩ := winding_spanAt differentiable_entireRegularized hπ n0 samples sep
    (flows_match w a t n) hS
  have same : EF.rectInt (logDeriv entireRegularized) (cornerLo w a) (cornerHi w t) =
      EF.rectInt (logDeriv regularized) (cornerLo w a) (cornerHi w t) :=
    EF.rectInt_congr fun s hb => by
      have h := eq s hb
      rw [logDeriv_apply, logDeriv_apply, h.deriv_eq, h.eq_of_nhds]
  have card := winding_eq_card (w := (w:ℝ)) (a := (a:ℝ)) (t := (t:ℝ))
    (by exact_mod_cast hw) ha' hat' clear
  rw [same, card] at inside
  have inside' : S.contains (((below w a t).card : ℕ) : ℝ) := by simpa using inside
  have l : S.lo ≤ ((below w a t).card : ℚ) := by exact_mod_cast inside'.1
  have u : ((below w a t).card : ℚ) ≤ S.hi := by exact_mod_cast inside'.2
  have wS' : S.hi - S.lo < 1 := wid
  exact ⟨by linarith, l, u, by linarith⟩

/-! ## The converse, under the shrinking of the boxes -/

/-- **The boxes of the evaluator shrink.** For every verification rectangle whose contour does
not vanish and every width `ε > 0`, there is a number of panels per side such that, at a scale
as fine as wished, some code of that rectangle passes the test of the evaluator, with boxes and
an enclosure of `1/(2π)` narrower than `ε`. This bears on the evaluator alone. -/
def BoxEvaluator.Shrinks (E : BoxEvaluator Code) : Prop :=
  ∀ (w a t : ℚ), 0 < w → 0 < a → a ≤ t →
    (∀ s, EF.OnBoundary (cornerLo w a) (cornerHi w t) s → regularized s ≠ 0) →
    ∀ ε : ℚ, 0 < ε → ∃ n : ℕ, 0 < n ∧ ∀ k₀ : ℕ, ∃ c : Code, E.ok c = true ∧
      E.w c = w ∧ E.a c = a ∧ E.top c = t ∧ E.blocks c = n ∧ k₀ ≤ E.scale c ∧
      (E.piSpan c).mag ≤ 1 ∧ (E.piSpan c).width ≤ ε ∧ ∀ b ∈ E.boxes c, Narrow (E.scale c) ε b

private theorem withCount_isolates' {k N : ℕ} {ps : List Panel} (h : zeroContribution ps)
    (hne : ps ≠ []) : isolatesAt k (sumPanels (withCount k N ps)) N := by
  cases ps with
  | nil => exact absurd rfl hne
  | cons p r => exact withCount_isolates fun q hq => h q (List.mem_cons_of_mem _ hq)

/-- Under the shrinking of the boxes, every verification rectangle whose contour does not vanish
has a code whose piece is built, is read back, has sound boxes and counts the cell. -/
theorem BoxEvaluator.reaches (E : BoxEvaluator Code) (shrink : E.Shrinks) {w a t : ℚ}
    (hw : 0 < w) (ha : 0 < a) (hat : a ≤ t)
    (clear : ∀ s, EF.OnBoundary (cornerLo w a) (cornerHi w t) s → regularized s ≠ 0) :
    ∃ (c : Code) (b : ByteArray), E.build c = some b ∧
      ∃ e : EvidenceBin, receiveBin b.data.toList = some e ∧ e.cut.Sound ∧
        e.w = w ∧ e.a = a ∧ e.cut.top = t ∧ e.cut.count = (below w a t).card := by
  obtain ⟨ε, ε0, hε⟩ := cut_of_small_boxes hw ha hat clear
  obtain ⟨n, n0, hn⟩ := shrink w a t hw ha hat clear ε ε0
  obtain ⟨k₀, hk₀⟩ := hε n n0
  obtain ⟨c, ok, ew, ea, et, en, hk, mπ, wπ, narrow⟩ := hn k₀
  obtain ⟨hπ, samplesB⟩ := E.sound c ok
  rw [ew, ea, et, en] at samplesB
  obtain ⟨sep, S, hS, iso⟩ := hk₀ (E.scale c) (E.piSpan c) (E.boxes c) hk hπ mπ wπ samplesB narrow
  have samples := forall₂_panelsOf samplesB
  have len : (panelsOf (E.boxes c)).length = 4 * n := by
    rw [samples.length_eq, length_contourParts]
  have hne : panelsOf (E.boxes c) ≠ [] := by
    intro h
    rw [h] at len
    simp at len
    omega
  have zc : zeroContribution (panelsOf (E.boxes c)) := by
    intro p hp
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hp
    rfl
  -- the count read from the sum
  have hcount : E.count c = (below w a t).card := by
    unfold BoxEvaluator.count
    rw [ew, ea, et, en, hS]
    obtain ⟨i1, i2, _, _⟩ := iso
    have : ⌈S.lo⌉ = (((below w a t).card : ℕ) : ℤ) := by
      rw [Int.ceil_eq_iff]
      exact ⟨by push_cast; linarith, by push_cast; linarith⟩
    simp [this]
  -- the cut
  have sep' : ∀ q ∈ withCount (E.scale c) (below w a t).card (panelsOf (E.boxes c)),
      q.value.excludesZero = true := by
    intro q hq
    obtain ⟨p', hp', hv, _⟩ := withCount_mem hq
    rw [hv]; exact sep p' hp'
  have clen : (withCount (E.scale c) (below w a t).card (panelsOf (E.boxes c))).length = 4 * n := by
    rw [withCount_length]; exact len
  have hsum : sumQBound (E.scale c) (E.piSpan c)
      ((withCount (E.scale c) (below w a t).card (panelsOf (E.boxes c))).zip
        (AliciaVerificationRectangle.flows w a t n)) = some S := by
    rw [sumQBound_withCount]; exact hS
  subst ew ea
  let c₀ : CheckedCutAt (E.scale c) (E.piSpan c) (E.w c) (E.a c) :=
    ⟨t, n, (below (E.w c) (E.a c) t).card, n0, hat,
      ⟨withCount (E.scale c) (below (E.w c) (E.a c) t).card (panelsOf (E.boxes c)), sep',
        withCount_isolates' zc hne⟩, clen, ⟨S, hsum, iso⟩⟩
  have sound₀ : c₀.Sound := ⟨hπ, forall₂_withCount_sampled samples⟩
  obtain ⟨c₁, hc₁, t₁, b₁, n₁, p₁⟩ := mkCut_of c₀
  have hcut : E.cut c = some c₁ := by
    unfold BoxEvaluator.cut
    rw [hcount, et, en]
    exact hc₁
  obtain ⟨c₂, hc₂, t₂, b₂, n₂, p₂⟩ := receiveBin_encode hw ha c₁
  refine ⟨c, ByteArray.mk (encodeCut c₁).toArray, ?_,
    ⟨E.w c, E.a c, E.scale c, E.piSpan c, hw, ha, c₂⟩, ?_, ?_, rfl, rfl, ?_, ?_⟩
  · unfold BoxEvaluator.build
    rw [if_pos ⟨ok, hw, ha⟩, hcut]
  · simpa using hc₂
  · exact sound_of_fields c₁ c₂ t₂ b₂ p₂ (sound_of_fields c₀ c₁ t₁ b₁ p₁ sound₀)
  · show c₂.top = t
    rw [t₂, t₁]
  · show c₂.count = (below (E.w c) (E.a c) t).card
    rw [n₂, n₁]

/-- **The constructive converse.** Under the Riemann hypothesis and the shrinking of the boxes,
the public prover of the kernel covers every occurrence. -/
theorem kernelProver_covers_of_RH [Denumerable Code] (E : BoxEvaluator Code)
    (shrink : E.Shrinks) (rh : RiemannHypothesis) (i : ZetaSpectrum.Idx) :
    ∃ n b, kernelProver E n = some b ∧ acceptFull i b = true := by
  classical
  obtain ⟨j, hj, nonneg⟩ := reflects_nonneg i
  have pos : 0 < (ZetaSpectrum.spectrum.γ j).re :=
    lt_of_le_of_ne nonneg (Ne.symm (Topimatic.re_ne_zero ZetaSpectrum.spectrum j))
  have fixed : σ j = j :=
    (mirrorInv_fixed_iff _ j).mpr (Topimatic.pure_of_RH ZetaSpectrum.spectrum rh j)
  obtain ⟨w, a, t, w0, a0, hat, clear, mem, card⟩ :=
    exists_isolating_verificationRectangle j fixed pos
  obtain ⟨c, b, hb, e, he, sound, hw, ha, ht, hcount⟩ := E.reaches shrink w0 a0 hat clear
  subst hw ha ht
  refine ⟨Encodable.encode c, b, ?_, ?_⟩
  · unfold kernelProver
    rw [Denumerable.ofNat_encode]
    exact hb
  · simp only [acceptFull, decide_eq_true_eq]
    refine ⟨j, hj, Or.inr (Or.inr (Or.inr ⟨e, he, sound, mem, ?_⟩))⟩
    omega

/-- **Coverage by the public prover of the kernel is equivalent to the Riemann hypothesis**,
under the shrinking of the boxes of the evaluator. -/
theorem kernelProver_covers_iff_RH [Denumerable Code] (E : BoxEvaluator Code)
    (shrink : E.Shrinks) :
    (∀ i, ∃ n b, kernelProver E n = some b ∧ acceptFull i b = true) ↔ RiemannHypothesis :=
  ⟨rh_of_kernelProver E, kernelProver_covers_of_RH E shrink⟩


end Topimatic.PublicProver
