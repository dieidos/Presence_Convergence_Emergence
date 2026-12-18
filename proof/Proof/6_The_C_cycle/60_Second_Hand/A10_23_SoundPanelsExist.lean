/- Second Hand (cycle C, reception); edge served: A10.
Principal attachment: A10; location: Proof.
**Sound boxes exist.** For any entire function that does not vanish on the contour of a
verification rectangle, there are a scale `2^k`, a number of panels per side, a rational enclosure of
`1/(2π)` and dyadic boxes holding the function and its derivative on every panel, all
excluding zero, whose recomputed sum has width less than one. The proof is compactness and
uniform continuity: the boxes shrink with the panels (contraction in `1/n`), the rounding
with the scale, and the part of `π` with the enclosure. No analysis of ζ enters.
Not imported by the path. -/
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_22_SumWidth
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_19_ScaledVerifier
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_13_ContourGeometry

noncomputable section

namespace Topimatic.ScaledPieces
open Complex AliciaContourPiece AliciaContourPanels AliciaVerificationRectangle

theorem length_contourParts (lo hi : ℂ) (n : ℕ) : (contourParts lo hi n).length = 4 * n := by
  simp [contourParts, sides, Segment.parts]
  ring

theorem length_flows (w a t : ℚ) (n : ℕ) : (AliciaVerificationRectangle.flows w a t n).length = 4 * n := by
  simp [AliciaVerificationRectangle.flows]; ring

/-- The panel built around the values of `F` and `F'` at the start of a segment. -/
def panelAround (k : ℕ) (F : ℂ → ℂ) (η : ℝ) (g : Segment) : Panel :=
  ⟨boxAround k (F (g.point 0)) η, boxAround k (deriv F (g.point 0)) η, ⟨0, 0, 0, 0⟩⟩

private lemma coord_close {z c : ℂ} {η : ℝ} (h : dist z c < η) :
    |z.re - c.re| ≤ η ∧ |z.im - c.im| ≤ η := by
  rw [Complex.dist_eq] at h
  exact ⟨((abs_re_le_norm (z - c)).trans h.le), ((abs_im_le_norm (z - c)).trans h.le)⟩

private lemma big_coord {c : ℂ} {m : ℝ} (hm : 0 < m) (h : m ≤ ‖c‖) :
    m / 2 ≤ |c.re| ∨ m / 2 ≤ |c.im| := by
  by_contra hc
  push Not at hc
  have e : ‖c‖ ^ 2 = c.re ^ 2 + c.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have h1 : c.re ^ 2 < (m/2) ^ 2 := by
    rw [← sq_abs]; exact pow_lt_pow_left₀ hc.1 (abs_nonneg _) two_ne_zero
  have h2 : c.im ^ 2 < (m/2) ^ 2 := by
    rw [← sq_abs]; exact pow_lt_pow_left₀ hc.2 (abs_nonneg _) two_ne_zero
  have h3 : m ^ 2 ≤ ‖c‖ ^ 2 := pow_le_pow_left₀ hm.le h 2
  nlinarith

theorem exists_sound_panels {F : ℂ → ℂ} (hF : Differentiable ℂ F) {w a t : ℚ}
    (hw : 0 < w) (hat : a ≤ t)
    (clear : ∀ s, EF.OnBoundary (cornerLo w a) (cornerHi w t) s → F s ≠ 0) :
    ∃ (k n : ℕ) (π₀ : Span) (ps : List Panel), 0 < n ∧
      ps.length = 4 * n ∧ (∀ p ∈ ps, p.value.excludesZero = true) ∧
      zeroContribution ps ∧
      List.Forall₂ (SampledAt k F) ps (contourParts (cornerLo w a) (cornerHi w t) n) ∧
      π₀.contains (1 / (2 * Real.pi)) ∧
      ∃ S, sumQBound k π₀ (ps.zip (AliciaVerificationRectangle.flows w a t n)) = some S ∧ S.width < 1 := by
  classical
  set lo : ℂ := cornerLo (w:ℝ) (a:ℝ)
  set hi : ℂ := cornerHi (w:ℝ) (t:ℝ)
  set K := boundarySet lo hi
  have hK : IsCompact K := isCompact_boundary lo hi
  have hne : K.Nonempty := ⟨lo, lo_mem_boundary lo hi⟩
  have hFc : Continuous F := hF.continuous
  have hD : Differentiable ℂ (deriv F) := fun s => ((hF.analyticAt s).deriv).differentiableAt
  have hDc : Continuous (deriv F) := hD.continuous
  -- the minimum of |F| on the contour, and bounds of |F| and |F'|
  obtain ⟨z0, hz0, hmin⟩ := hK.exists_isMinOn hne (continuous_norm.comp hFc).continuousOn
  set m := ‖F z0‖
  have hm : 0 < m := norm_pos_iff.mpr (clear z0 hz0)
  have hmin' : ∀ z ∈ K, m ≤ ‖F z‖ := fun z hz => isMinOn_iff.mp hmin z hz
  obtain ⟨M0, hM0⟩ := hK.exists_bound_of_continuousOn hFc.continuousOn
  obtain ⟨M1, hM1⟩ := hK.exists_bound_of_continuousOn hDc.continuousOn
  have uF := Metric.uniformContinuousOn_iff.mp (hK.uniformContinuousOn_of_continuous hFc.continuousOn)
  have uD := Metric.uniformContinuousOn_iff.mp (hK.uniformContinuousOn_of_continuous hDc.continuousOn)
  -- rational magnitudes
  obtain ⟨V, hV⟩ := exists_rat_gt (M0 + 1)
  obtain ⟨D, hD'⟩ := exists_rat_gt (M1 + 1)
  have M00 : 0 ≤ M0 := (norm_nonneg _).trans (hM0 lo (lo_mem_boundary lo hi))
  have M10 : 0 ≤ M1 := (norm_nonneg _).trans (hM1 lo (lo_mem_boundary lo hi))
  have V0 : (0:ℚ) < V := by exact_mod_cast (show (0:ℝ) < V by linarith)
  have D0 : (0:ℚ) < D := by exact_mod_cast (show (0:ℝ) < D by linarith)
  obtain ⟨ρ, ρ0, ρm⟩ := exists_rat_btwn (show (0:ℝ) < m / 4 by linarith)
  have ρ0' : (0:ℚ) < ρ := by exact_mod_cast ρ0
  set μ : ℚ := ρ * ρ
  have μ0 : 0 < μ := by positivity
  set Per : ℚ := 4 * w + 2 * (t - a)
  have Per0 : 0 ≤ Per := by have : (0:ℚ) ≤ t - a := by linarith
                            positivity
  set A : ℚ := 2 * V * D / μ
  set B : ℚ := 8 * V * V * D / (μ * μ) + 2 * (V + D) / μ
  have A0 : 0 ≤ A := by positivity
  have B0 : 0 ≤ B := by positivity
  -- the enclosure of 1/(2π)
  set wπ : ℚ := 1 / (3 * (Per * A + 1))
  have wπ0 : 0 < wπ := by positivity
  set x : ℝ := 1 / (2 * Real.pi)
  have x0 : 0 < x := by positivity
  have x1 : x < 1 := by
    simp only [x]; rw [div_lt_one (by positivity)]; linarith [Real.pi_gt_three]
  obtain ⟨pl, pl1, pl2⟩ := exists_rat_btwn
    (show max 0 (x - wπ / 2) < x from max_lt x0 (by linarith [(show (0:ℝ) < wπ by exact_mod_cast wπ0)]))
  obtain ⟨ph, ph1, ph2⟩ := exists_rat_btwn
    (show x < min 1 (x + wπ / 2) from lt_min x1 (by linarith [(show (0:ℝ) < wπ by exact_mod_cast wπ0)]))
  set π₀ : Span := ⟨pl, ph⟩
  have hπ : π₀.contains x := ⟨pl2.le, ph1.le⟩
  have pl0 : (0:ℚ) ≤ pl := by exact_mod_cast (le_max_left _ _).trans pl1.le
  have ph1' : (ph:ℚ) ≤ 1 := by exact_mod_cast ph2.le.trans (min_le_left _ _)
  have oπ : π₀.Ordered := by
    show pl ≤ ph; exact_mod_cast (pl2.trans ph1).le
  have mπ : π₀.mag ≤ 1 := by
    show max |pl| |ph| ≤ 1
    rw [abs_of_nonneg pl0, abs_of_nonneg (pl0.trans oπ)]
    exact max_le (oπ.trans ph1') ph1'
  have wπ' : π₀.width ≤ wπ := by
    show ph - pl ≤ wπ
    have h1 : (ph:ℝ) ≤ x + wπ / 2 := ph2.le.trans (min_le_right _ _)
    have h2 : x - wπ / 2 ≤ (pl:ℝ) := (le_max_right _ _).trans pl1.le
    exact_mod_cast (show (ph:ℝ) - pl ≤ wπ by linarith)
  -- the width of the boxes
  obtain ⟨PB, hPB⟩ : ∃ r : ℝ, r = ((Per * B : ℚ) : ℝ) := ⟨_, rfl⟩
  have PB0 : 0 ≤ PB := by rw [hPB]; exact_mod_cast mul_nonneg Per0 B0
  obtain ⟨ε, ε0, ε1⟩ := exists_rat_btwn (show (0:ℝ) < min (min (1 / (3 * (PB + 1))) (m / 2)) 1 by
    have : (0:ℝ) < 1 / (3 * (PB + 1)) := by positivity
    exact lt_min (lt_min this (by linarith)) one_pos)
  have εq : (0:ℚ) < ε := by exact_mod_cast ε0
  have εB : (ε:ℝ) ≤ 1 / (3 * (PB + 1)) := ε1.le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have εm : (ε:ℝ) ≤ m / 2 := ε1.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have ε1' : (ε:ℝ) ≤ 1 := ε1.le.trans (min_le_right _ _)
  set η : ℝ := ε / 4
  have η0 : 0 < η := by positivity
  have ηm : η ≤ m / 8 := by simp only [η]; linarith
  have η1 : η ≤ 1 / 4 := by simp only [η]; linarith
  obtain ⟨δ1, δ10, hδ1⟩ := uF η η0
  obtain ⟨δ2, δ20, hδ2⟩ := uD η η0
  set δ := min δ1 δ2
  have δ0 : 0 < δ := lt_min δ10 δ20
  -- the number of panels per side
  obtain ⟨N, hN⟩ := exists_nat_gt (halfPerimeter lo hi / δ)
  set n := N + 1
  have n0 : 0 < n := Nat.succ_pos N
  have hP : halfPerimeter lo hi / n < δ := by
    have hn : (0:ℝ) < n := by exact_mod_cast n0
    rw [div_lt_iff₀ hn]
    have := (div_lt_iff₀ δ0).mp hN
    have : (N:ℝ) < n := by exact_mod_cast Nat.lt_succ_self N
    nlinarith
  -- the scale
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (max (max ((4:ℝ) / ε) (8 / m)) ((24:ℝ) * n + 1)) one_lt_two
  have skr : (sc k : ℝ) = 2 ^ k := by simp [sc]
  have sk0 := sc_real_pos k
  have isc1 : 1 / (sc k : ℝ) ≤ ε / 4 := by
    rw [div_le_iff₀ sk0, skr]
    have := (le_max_left _ _).trans ((le_max_left _ _).trans hk.le)
    rw [div_le_iff₀ ε0] at this
    linarith
  have isc2 : 1 / (sc k : ℝ) ≤ m / 8 := by
    rw [div_le_iff₀ sk0, skr]
    have := (le_max_right _ _).trans ((le_max_left _ _).trans hk.le)
    rw [div_le_iff₀ hm] at this
    linarith
  have isc3 : (8 * n : ℚ) * (1 / sc k) < 1 / 3 := by
    have h1 : (24 * n + 1 : ℝ) < 2 ^ k := (le_max_right _ _).trans_lt hk
    have h2 : (8 * (n:ℝ)) * (1 / (sc k : ℝ)) < 1 / 3 := by
      rw [skr, ← div_eq_mul_one_div, div_lt_iff₀ (by positivity)]
      linarith
    have : (((8 * n : ℚ) * (1 / sc k) : ℚ) : ℝ) < ((1 / 3 : ℚ) : ℝ) := by
      push_cast; linarith
    exact Rat.cast_lt.mp this
  -- the panels
  set gs := contourParts lo hi n
  set ps := gs.map (panelAround k F η)
  have glen : gs.length = 4 * n := length_contourParts lo hi n
  -- facts on each segment
  have seg : ∀ g ∈ gs, ∀ u ∈ Set.Icc (0:ℝ) 1,
      g.point u ∈ K ∧ dist (g.point u) (g.point 0) < δ := by
    intro g hg u hu
    refine ⟨parts_on_boundary hg hu, ?_⟩
    rw [dist_eq_norm]
    exact ((part_point_sub g hu).trans (parts_dz hg)).trans_lt hP
  have zero_mem : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  -- the spans of each panel
  have spans : ∀ g ∈ gs,
      (reSpan k (panelAround k F η g).value).Ordered ∧ (imSpan k (panelAround k F η g).value).Ordered ∧
      (reSpan k (panelAround k F η g).derivative).Ordered ∧
      (imSpan k (panelAround k F η g).derivative).Ordered ∧
      (reSpan k (panelAround k F η g).value).width ≤ ε ∧ (imSpan k (panelAround k F η g).value).width ≤ ε ∧
      (reSpan k (panelAround k F η g).derivative).width ≤ ε ∧
      (imSpan k (panelAround k F η g).derivative).width ≤ ε ∧
      (reSpan k (panelAround k F η g).value).mag ≤ V ∧ (imSpan k (panelAround k F η g).value).mag ≤ V ∧
      (reSpan k (panelAround k F η g).derivative).mag ≤ D ∧
      (imSpan k (panelAround k F η g).derivative).mag ≤ D ∧
      μ ≤ ((reSpan k (panelAround k F η g).value).sq.add (imSpan k (panelAround k F η g).value).sq).lo ∧
      (panelAround k F η g).value.excludesZero = true := by
    intro g hg
    have g0 := (seg g hg 0 zero_mem).1
    set c := F (g.point 0)
    set d := deriv F (g.point 0)
    have cm : m ≤ ‖c‖ := hmin' _ g0
    have cM : ‖c‖ ≤ M0 := hM0 _ g0
    have dM : ‖d‖ ≤ M1 := hM1 _ g0
    have fa := reSpan_facts k c η
    have fb := imSpan_facts k c η
    have fx := reSpan_facts k d η
    have fy := imSpan_facts k d η
    have two : (2:ℝ) / sc k = 2 * (1 / sc k) := by ring
    have isc4 : 1 / (sc k : ℝ) ≤ 1 / 4 := by linarith
    have wid : ∀ (s : Span) (y : ℝ), SpanFacts s y η k → s.width ≤ ε := by
      intro s y h
      have h1 := h.width
      have : ((s.width : ℚ) : ℝ) ≤ ε := by simp only [η] at h1; linarith
      exact_mod_cast this
    have magc : ∀ (s : Span) (y : ℝ), SpanFacts s y η k → |y| ≤ ‖c‖ → s.mag ≤ V := by
      intro s y h hy
      have h1 := h.mag η0.le
      have : ((s.mag : ℚ) : ℝ) ≤ V := by linarith
      exact_mod_cast this
    have magd : ∀ (s : Span) (y : ℝ), SpanFacts s y η k → |y| ≤ ‖d‖ → s.mag ≤ D := by
      intro s y h hy
      have h1 := h.mag η0.le
      have : ((s.mag : ℚ) : ℝ) ≤ D := by linarith
      exact_mod_cast this
    have big := big_coord hm cm
    refine ⟨fa.ordered η0.le, fb.ordered η0.le, fx.ordered η0.le, fy.ordered η0.le,
      wid _ _ fa, wid _ _ fb, wid _ _ fx, wid _ _ fy, magc _ _ fa (abs_re_le_norm c),
      magc _ _ fb (abs_im_le_norm c), magd _ _ fx (abs_re_le_norm d),
      magd _ _ fy (abs_im_le_norm d), ?_, ?_⟩
    · -- the squared modulus is at least ρ²
      have sqa : 0 ≤ (reSpan k (boxAround k c η)).sq.lo := le_max_left _ _
      have sqb : 0 ≤ (imSpan k (boxAround k c η)).sq.lo := le_max_left _ _
      show ρ * ρ ≤ (reSpan k (boxAround k c η)).sq.lo + (imSpan k (boxAround k c η)).sq.lo
      have away : ∀ (s : Span) (y : ℝ), SpanFacts s y η k → m / 2 ≤ |y| →
          ρ ≤ s.lo ∨ s.hi ≤ -ρ := by
        intro s y h hy
        have l := h.lo_ge
        have u := h.hi_le
        rcases le_total 0 y with y0 | y0
        · rw [abs_of_nonneg y0] at hy
          left
          have : (ρ:ℝ) ≤ (s.lo : ℝ) := by linarith
          exact_mod_cast this
        · rw [abs_of_nonpos y0] at hy
          right
          have : ((s.hi : ℚ) : ℝ) ≤ -(ρ:ℝ) := by linarith
          exact_mod_cast this
      rcases big with h | h
      · linarith [sq_lo_ge (fa.ordered η0.le) ρ0' (away _ _ fa h)]
      · linarith [sq_lo_ge (fb.ordered η0.le) ρ0' (away _ _ fb h)]
    · exact boxAround_excludes (by
        rcases big with h | h
        · left; linarith
        · right; linarith)
  refine ⟨k, n, π₀, ps, n0, by simp [ps, glen], ?_, ?_, ?_, hπ, ?_⟩
  · intro p hp
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hp
    exact (spans g hg).2.2.2.2.2.2.2.2.2.2.2.2.2
  · intro p hp
    obtain ⟨g, _, rfl⟩ := List.mem_map.mp hp
    rfl
  · -- sound boxes
    have : List.Forall₂ (SampledAt k F) ps gs := by
      rw [List.forall₂_map_left_iff]
      apply List.forall₂_same.mpr
      intro g hg u hu
      obtain ⟨gu, du⟩ := seg g hg u hu
      have g0 := (seg g hg 0 zero_mem).1
      obtain ⟨r1, i1⟩ := coord_close (hδ1 _ gu _ g0 (du.trans_le (min_le_left _ _)))
      obtain ⟨r2, i2⟩ := coord_close (hδ2 _ gu _ g0 (du.trans_le (min_le_right _ _)))
      exact ⟨boxAround_contains r1 i1, boxAround_contains r2 i2⟩
    exact this
  · -- the recomputed sum
    set C : ℚ := A * wπ + 1 * ε * B
    have hW : ∀ pf ∈ ps.zip (AliciaVerificationRectangle.flows w a t n),
        ∃ s, qBound k π₀ pf.1 pf.2 = some s ∧ s.width ≤ (|pf.2.re| + |pf.2.im|) * C := by
      intro pf hpf
      have hp := List.of_mem_zip hpf |>.1
      obtain ⟨g, hg, hpg⟩ := List.mem_map.mp hp
      obtain ⟨oa, ob, ox, oy, wa, wb, wx, wy, ma, mb, mx, my, den, _⟩ := spans g hg
      rw [← hpg] at *
      obtain ⟨s, hs⟩ := qBound_isSome (π₀ := π₀) pf.2 (lt_of_lt_of_le μ0 den)
      refine ⟨s, hs, ?_⟩
      have := qBound_width hs εq.le μ0 oa ob ox oy wa wb wx wy ma mb mx my den oπ mπ
      refine this.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have : 2 * V * D / μ * π₀.width ≤ A * wπ :=
        mul_le_mul_of_nonneg_left wπ' A0
      simp only [C, A, B] at this ⊢
      linarith
    obtain ⟨S, hS, wS⟩ := sumQBound_exists (fun f => (|f.re| + |f.im|) * C) _ hW
    refine ⟨S, hS, ?_⟩
    have lens : ps.length = (AliciaVerificationRectangle.flows w a t n).length := by
      simp [ps, glen, length_flows]
    have e : ((ps.zip (AliciaVerificationRectangle.flows w a t n)).map
        (fun pf => (|pf.2.re| + |pf.2.im|) * C + 2 / sc k)).sum =
        ((AliciaVerificationRectangle.flows w a t n).map (fun f => (|f.re| + |f.im|) * C + 2 / sc k)).sum := by
      rw [show (fun pf : Panel × Flow => (|pf.2.re| + |pf.2.im|) * C + 2 / sc k) =
          (fun f : Flow => (|f.re| + |f.im|) * C + 2 / sc k) ∘ Prod.snd from rfl,
        ← List.map_map, List.map_snd_zip (by omega)]
    rw [e, flows_sum w a t n hw.le hat C (2 / sc k), if_neg n0.ne'] at wS
    have t1 : Per * (A * wπ) < 1 / 3 := by
      have : Per * A * wπ = Per * A / (3 * (Per * A + 1)) := by simp only [wπ]; ring
      have pa : 0 ≤ Per * A := mul_nonneg Per0 A0
      rw [← mul_assoc, this, div_lt_iff₀ (by positivity)]
      linarith
    have t2 : Per * (1 * ε * B) < 1 / 3 := by
      have h1 : PB * ε ≤ PB * (1 / (3 * (PB + 1))) := mul_le_mul_of_nonneg_left εB PB0
      have h2 : PB * (1 / (3 * (PB + 1))) < 1 / 3 := by
        rw [mul_one_div, div_lt_iff₀ (by positivity)]; linarith
      have h3 : ((Per * (1 * ε * B) : ℚ) : ℝ) = PB * ε := by rw [hPB]; push_cast; ring
      have : ((Per * (1 * ε * B) : ℚ) : ℝ) < ((1 / 3 : ℚ) : ℝ) := by
        rw [h3]; push_cast; linarith
      exact Rat.cast_lt.mp this
    have t3 : (4 * n : ℚ) * (2 / sc k) < 1 / 3 := by
      have : (4 * n : ℚ) * (2 / sc k) = (8 * n) * (1 / sc k) := by ring
      rw [this]; exact isc3
    have e2 : (4 * w + 2 * (t - a)) * C * 1 = Per * (A * wπ) + Per * (1 * ε * B) := by
      simp only [Per, C]; ring
    linarith

end Topimatic.ScaledPieces
