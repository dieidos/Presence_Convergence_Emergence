/- Second Hand (cycle C, reception) and the return; edge served: A10, with T8 for the orders.
Principal attachment: A10; location: Proof.
The converse of the theorem of receipts, with the receipt of order (`acceptWithOrder`).
* The zero as a place (`fixed_iff_cells`): an occurrence of positive height is fixed under
  the mirror if and only if, for every half-width, some cell of a verification rectangle holds it.
* The isolating verification rectangle (`exists_isolating_verificationRectangle`), unconditional: around every zero of the
  line of positive height there is a verification rectangle with rational data, a zero-free contour, whose
  cell is exactly the copies of that zero, so its count is the order of the zero.
* `Certifiable`, a hypothesis that is NOT proved, and expected false while the reader's scale
  stays fixed at `2^48` (see its docstring): for every verification rectangle with a zero-free contour,
  some bytes are read by the generic reader with a cut at that height and sound boxes. It
  contains the contraction of the recomputed span under subdivision, the floor set by the
  fixed scale `2^48` of the reader, and the round trip of the JSON format.
* Under `Certifiable`: coverage is equivalent to the Riemann hypothesis
  (`receipts_iff_RH`), hence to the closure ❤ = ♡ (`receipts_iff_closure`).
Imported by the root 000, which brings `receipts_iff_closure_full` into its import cone. -/
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_11_AliciaOrderInstance
import Proof.«6_The_C_cycle».«60_Second_Hand».T13_10_AliciaDerivativeCount

noncomputable section
open Complex Filter Topology
namespace Topimatic.AliciaVerificationRectangle
open AliciaContourPiece AliciaContourPanels MirrorTate TopimaticsClosure

local notation "σ" => mirrorInv ZetaSpectrum.spectrum

/-! ## The zero as a place -/

/-- **The zero as a place.** An occurrence of positive height is fixed if and only if, for
every half-width, a cell of some verification rectangle of that half-width holds it. -/
theorem fixed_iff_cells (i : ZetaSpectrum.Idx) (pos : 0 < (ZetaSpectrum.spectrum.γ i).re) :
    σ i = i ↔ ∀ w : ℚ, 0 < w → ∃ a t : ℚ, 0 < a ∧ i ∈ below w a t := by
  rw [mirrorInv_fixed_iff]
  constructor
  · intro h w hw
    obtain ⟨a, a0, a1⟩ := exists_rat_btwn pos
    obtain ⟨t, t1⟩ := exists_rat_gt (ZetaSpectrum.spectrum.γ i).re
    refine ⟨a, t, by exact_mod_cast a0, (mem_below _ _ _ i).mpr ⟨a1, t1, ?_⟩⟩
    rw [h, abs_zero]
    exact_mod_cast hw
  · intro h
    by_contra ne
    have hpos : 0 < |(ZetaSpectrum.spectrum.γ i).im| := abs_pos.mpr ne
    obtain ⟨w, w0, w1⟩ := exists_rat_btwn hpos
    obtain ⟨a, t, _, mem⟩ := h w (by exact_mod_cast w0)
    have := ((mem_below _ _ _ i).mp mem).2.2
    linarith

/-! ## The isolating verification rectangle -/

private lemma close {s ρ : ℂ} {d : ℝ} (h1 : |s.re - ρ.re| < d/2) (h2 : |s.im - ρ.im| < d/2) :
    dist s ρ < d := by
  rw [Complex.dist_eq]
  calc ‖s - ρ‖ ≤ |(s - ρ).re| + |(s - ρ).im| := Complex.norm_le_abs_re_add_abs_im _
    _ < d := by rw [Complex.sub_re, Complex.sub_im]; linarith

private lemma entireRegularized_two : entireRegularized 2 ≠ 0 := by
  rw [entireRegularized, Function.update_of_ne (by norm_num)]
  exact mul_ne_zero (by norm_num)
    (riemannZeta_ne_zero_of_one_lt_re (by norm_num))

/-- **The isolating verification rectangle.** Around every zero of the line of positive height there is a
verification rectangle (half-width, base, cut, all rational) whose contour does not meet a zero of
`(s-1)ζ(s)` and whose cell holds the occurrence and only the copies of its zero, so that the
count of the cell is the order of the zero. Unconditional. -/
theorem exists_isolating_verificationRectangle (i : ZetaSpectrum.Idx) (fixed : σ i = i)
    (pos : 0 < (ZetaSpectrum.spectrum.γ i).re) :
    ∃ w a t : ℚ, 0 < w ∧ 0 < a ∧ a ≤ t ∧
      (∀ s, EF.OnBoundary (cornerLo w a) (cornerHi w t) s → regularized s ≠ 0) ∧
      i ∈ below w a t ∧
      (below w a t).card = (analyticOrderAt riemannZeta i.1.val).toNat := by
  classical
  set ρ := i.1.val with hρdef
  have gre : (ZetaSpectrum.spectrum.γ i).re = ρ.im := EF5.gam_re i
  have gim : (ZetaSpectrum.spectrum.γ i).im = 1/2 - ρ.re := ZetaSpectrum.gam_im i
  have onLine : ρ.re = 1/2 := by
    have := (mirrorInv_fixed_iff _ i).mp fixed
    rw [gim] at this
    linarith
  have hγ : 0 < ρ.im := gre ▸ pos
  have hF := differentiable_entireRegularized
  obtain ⟨ε, ε0, hε⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (eventually_ne_zero hF entireRegularized_two ρ))
  set δ := min ε ρ.im with hδ
  have δ0 : 0 < δ := lt_min ε0 hγ
  have δε : δ ≤ ε := min_le_left _ _
  have δγ : δ ≤ ρ.im := min_le_right _ _
  obtain ⟨w, w0, w1⟩ := exists_rat_btwn (show (0:ℝ) < δ/2 by linarith)
  obtain ⟨a, a0, a1⟩ := exists_rat_btwn (show ρ.im - δ/2 < ρ.im by linarith)
  obtain ⟨t, t0, t1⟩ := exists_rat_btwn (show ρ.im < ρ.im + δ/2 by linarith)
  have apos : (0:ℝ) < a := by linarith
  have hat : (a:ℝ) ≤ t := by linarith
  -- every point of the closed rectangle is close to ρ
  have inRect (s : ℂ) (hs : s ∈ Rect (cornerLo w a) (cornerHi w t)) : dist s ρ < ε := by
    have h1 : s.re ∈ Set.Icc ((1:ℝ)/2 - w) (1/2 + w) :=
      Set.uIcc_of_le (show (1:ℝ)/2 - w ≤ 1/2 + w by linarith) ▸ hs.1
    have h2 : s.im ∈ Set.Icc (a:ℝ) t := Set.uIcc_of_le hat ▸ hs.2
    refine lt_of_lt_of_le (close (d := δ) ?_ ?_) δε
    · rw [onLine, abs_lt]; constructor <;> linarith [h1.1, h1.2]
    · rw [abs_lt]; constructor <;> linarith [h2.1, h2.2]
  -- a zero of ζ in the rectangle is ρ itself
  have only (s : ℂ) (hs : s ∈ Rect (cornerLo w a) (cornerHi w t)) (z : riemannZeta s = 0) :
      s = ρ := by
    by_contra ne
    have h2 : s.im ∈ Set.Icc (a:ℝ) t := Set.uIcc_of_le hat ▸ hs.2
    have s1 : s ≠ 1 := by
      rintro rfl
      simp at h2
      exact absurd h2.1 (not_le.mpr (by exact_mod_cast apos))
    apply hε (inRect s hs) ne
    rw [entireRegularized, Function.update_of_ne s1]
    simp [regularized, z]
  refine ⟨w, a, t, by exact_mod_cast w0, by exact_mod_cast apos, by exact_mod_cast hat, ?_, ?_, ?_⟩
  · intro s hb zero
    have hs := boundary_in_rect hb
    have h2 : s.im ∈ Set.Icc (a:ℝ) t := Set.uIcc_of_le hat ▸ hs.2
    have s1 : s ≠ 1 := by
      rintro rfl
      simp at h2
      exact absurd h2.1 (not_le.mpr (by exact_mod_cast apos))
    have z : riemannZeta s = 0 :=
      (mul_eq_zero.mp zero).resolve_left (sub_ne_zero.mpr s1)
    have e := only s hs z
    subst e
    rcases hb with ⟨_, hy | hy⟩ | ⟨_, hx | hx⟩
    · change ρ.im = a at hy; linarith
    · change ρ.im = t at hy; linarith
    · change ρ.re = 1/2 - w at hx; linarith
    · change ρ.re = 1/2 + w at hx; linarith
  · refine (mem_below _ _ _ i).mpr ⟨?_, ?_, ?_⟩
    · rw [gre]; exact a1
    · rw [gre]; exact t0
    · rw [gim, onLine, sub_self, abs_zero]; exact_mod_cast w0
  · have mem : i ∈ below w a t := (mem_below _ _ _ i).mpr ⟨by rw [gre]; exact a1,
      by rw [gre]; exact t0, by rw [gim, onLine, sub_self, abs_zero]; exact_mod_cast w0⟩
    rw [← fibre_card (below w a t) i (below_covers _ _ _ mem)]
    congr 1
    refine (Finset.filter_true_of_mem fun j hj => ?_).symm
    obtain ⟨x, y, z⟩ := (mem_below _ _ _ j).mp hj
    have gimj : (ZetaSpectrum.spectrum.γ j).im = 1/2 - j.1.val.re := ZetaSpectrum.gam_im j
    rw [EF5.gam_re j] at x y
    rw [gimj, abs_lt] at z
    apply only
    · refine ⟨?_, ?_⟩
      · rw [Set.uIcc_of_le (show (cornerLo (w:ℝ) a).re ≤ (cornerHi (w:ℝ) t).re by
          change (1:ℝ)/2 - w ≤ 1/2 + w; linarith)]
        change 1/2 - (w:ℝ) ≤ j.1.val.re ∧ j.1.val.re ≤ 1/2 + w
        constructor <;> linarith [z.1, z.2]
      · change j.1.val.im ∈ Set.uIcc (a:ℝ) t
        rw [Set.uIcc_of_le hat]
        exact ⟨x.le, y.le⟩
    · exact j.1.property.1

/-! ## The count does not depend on the budget -/

/-- **The budget is not read.** Two accepted cuts of the same verification rectangle and the same height,
with sound boxes, have the same count, whatever their numbers of subdivisions and whatever
pieces they come from: both are the number of occurrences in the cell. -/
theorem count_independent_of_budget {w a : ℚ} (hw : 0 < w) (ha : 0 < a)
    (c c' : CheckedCut w a) (top : c.top = c'.top) (sound : c.Sound) (sound' : c'.Sound) :
    c.count = c'.count := by
  have h := count_sound hw ha c sound
  have h' := count_sound hw ha c' sound'
  rw [top] at h
  omega

/-! ## The converse under the numerical completeness of the reader -/

/-- **Numerical completeness of the generic reader — a hypothesis, not proved.** For every
verification rectangle with a zero-free contour, some bytes are read by `receive` with that half-width and
base, and with a cut at that height whose boxes are sound. It is a statement on the reader:
the degree, anchor, radii and budget of a prover do not appear in it. A prover that
witnesses it must let them grow with the verification rectangle (the public prover's degree 120 and radius 32 stop
near height 150). The reader's scale `2^48` stays fixed; its rounding floor grows with the
number of panels, about `4 · panels / 2^48`. A contour at distance `d` from a zero needs about
`1/d` panels, so the floor exceeds one below `d ≈ 2^-46`; rational verification rectangles that close to a
zero exist. With the scale fixed, this hypothesis is therefore expected to be FALSE as stated,
and the theorems below that assume it say nothing until the reader reads its scale from the
piece. `A10_24_AliciaScaledConverse` does
this: its analytic part is proved (`certifiable_analytic`), and only the "bytes" part
(`Serializable`) remains a hypothesis. -/
def Certifiable : Prop :=
  ∀ w a t : ℚ, 0 < w → 0 < a → a ≤ t →
    (∀ s, EF.OnBoundary (cornerLo w a) (cornerHi w t) s → regularized s ≠ 0) →
    ∃ (bytes : ByteArray) (raw : String) (e : Evidence),
      String.fromUTF8? bytes = some raw ∧ receive raw = some e ∧
      e.halfWidth = w ∧ e.lo = a ∧ ∃ c ∈ e.cuts, c.top = t ∧ c.Sound

/-- Under `Certifiable` and the Riemann hypothesis, every occurrence has an accepted receipt. -/
theorem coverage_of_RH (cert : Certifiable) (rh : RiemannHypothesis) (i : ZetaSpectrum.Idx) :
    ∃ bytes, acceptWithOrder i bytes = true := by
  classical
  obtain ⟨j, hj, nonneg⟩ := reflects_nonneg i
  have pos : 0 < (ZetaSpectrum.spectrum.γ j).re :=
    lt_of_le_of_ne nonneg (Ne.symm (Topimatic.re_ne_zero ZetaSpectrum.spectrum j))
  have fixed : σ j = j :=
    (mirrorInv_fixed_iff _ j).mpr (Topimatic.pure_of_RH ZetaSpectrum.spectrum rh j)
  obtain ⟨w, a, t, w0, a0, hat, clear, mem, card⟩ := exists_isolating_verificationRectangle j fixed pos
  obtain ⟨bytes, raw, e, utf, recv, hw, ha, c, hc, ht, sound⟩ :=
    cert w a t w0 a0 hat clear
  have counted := count_sound e.width_pos e.lo_pos c sound
  have same : below (e.halfWidth : ℝ) (e.lo : ℝ) (c.top : ℝ) = below (w : ℝ) (a : ℝ) (t : ℝ) := by
    rw [ht, hw, ha]
  rw [same] at counted
  refine ⟨bytes, ?_⟩
  simp only [acceptWithOrder, decide_eq_true_eq]
  refine ⟨j, hj, Or.inr ⟨raw, e, utf, recv, c, hc, sound, Or.inl ⟨?_, by omega⟩⟩⟩
  rw [same]
  exact mem

/-- **The theorem of receipts and its converse, under `Certifiable`.** A prover whose
receipts cover every occurrence exists if and only if the Riemann hypothesis holds. -/
theorem receipts_iff_RH (cert : Certifiable) :
    (∃ produce : ZetaSpectrum.Idx → ℕ → Option ByteArray,
      ∀ i, ∃ n bytes, produce i n = some bytes ∧ acceptWithOrder i bytes = true) ↔
      RiemannHypothesis := by
  constructor
  · rintro ⟨produce, coverage⟩
    exact rh_of_order_verifier produce coverage
  · intro rh
    choose bytes hb using coverage_of_RH cert rh
    exact ⟨fun i _ => some (bytes i), fun i => ⟨0, bytes i, rfl, hb i⟩⟩

open Classical in
/-- **The receipts and the closure, under `Certifiable`.** Coverage by receipts is equivalent
to ❤ = ♡. -/
theorem receipts_iff_closure (cert : Certifiable) :
    (∃ produce : ZetaSpectrum.Idx → ℕ → Option ByteArray,
      ∀ i, ∃ n bytes, produce i n = some bytes ∧ acceptWithOrder i bytes = true) ↔
      HeartEqualsHeart σ :=
  (receipts_iff_RH cert).trans (heart_eq_heart_iff_RH ZetaSpectrum.spectrum).symm

end Topimatic.AliciaVerificationRectangle
