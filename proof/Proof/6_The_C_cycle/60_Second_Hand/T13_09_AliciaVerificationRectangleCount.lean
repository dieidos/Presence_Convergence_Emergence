/- Second Hand (cycle C, reception); vertex served: T13 (counting), through the edge A7.
Principal attachment: T13; location: Proof.
The argument principle on any verification rectangle: half-width `w` around the critical
line, heights from `a > 0` to `t`. The normalized contour integral of the logarithmic
derivative of `(s-1)ζ(s)` is the number of occurrences of ζ inside, with multiplicity.
Step G2 of the generic verifier; the constants 3/8, 5/8, 20, 26 of
`AliciaPalindromeReceipt.winding_eq_card` (`T15_28_AliciaContourCount`) are parameters here. Not imported by the path. -/
import Proof.«6_The_C_cycle».«61_Alicias_classes».T08_13_AliciaGenericCell
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_25_AliciaContourPanels

noncomputable section
open Complex Filter Topology
open scoped Interval
namespace Topimatic.AliciaVerificationRectangle
open AliciaContourPanels

/-- Lower left corner of a verification rectangle. -/
def cornerLo (w a : ℝ) : ℂ := ⟨1/2 - w, a⟩

/-- Upper right corner of a verification rectangle, cut at height `t`. -/
def cornerHi (w t : ℝ) : ℂ := ⟨1/2 + w, t⟩

/-- All occurrences of ζ, with multiplicity, in the open rectangle of half-width `w`
between the heights `a` and `t`. -/
def below (w a t : ℝ) : Finset ZetaSpectrum.Idx :=
  (RHIntegration.heightBlock ZetaSpectrum.spectrum ⌈max |a| |t|⌉₊).filter (fun i =>
    a < (ZetaSpectrum.spectrum.γ i).re ∧ (ZetaSpectrum.spectrum.γ i).re < t ∧
    |(ZetaSpectrum.spectrum.γ i).im| < w)

theorem mem_below (w a t : ℝ) (i : ZetaSpectrum.Idx) :
    i ∈ below w a t ↔ a < (ZetaSpectrum.spectrum.γ i).re ∧ (ZetaSpectrum.spectrum.γ i).re < t ∧
      |(ZetaSpectrum.spectrum.γ i).im| < w := by
  rw [below, Finset.mem_filter]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  rw [RHIntegration.mem_heightBlock]
  exact (abs_le_max_abs_abs h.1.le h.2.1.le).trans (Nat.le_ceil _)

/-- A verification rectangle is symmetric about the critical line: its cell is stable. -/
theorem below_stable (w a t : ℝ) :
    TopimaticsClosure.Stable (MirrorTate.mirrorInv ZetaSpectrum.spectrum) (below w a t) := by
  intro i hi
  apply (mem_below w a t _).mpr
  simpa [MirrorTate.mirrorInv_spec] using (mem_below w a t i).mp hi

/-- The part of a cell below a lower cut is the cell of that cut. -/
theorem filter_below {w a t t' : ℝ} (h : t ≤ t') :
    (below w a t').filter (fun i => (ZetaSpectrum.spectrum.γ i).re < t) = below w a t := by
  ext i
  rw [Finset.mem_filter, mem_below, mem_below]
  constructor
  · rintro ⟨⟨x, _, z⟩, u⟩
    exact ⟨x, u, z⟩
  · rintro ⟨x, y, z⟩
    exact ⟨⟨x, lt_of_lt_of_le y h, z⟩, y⟩

private lemma point_in_below {w a t : ℝ} (i : ZetaSpectrum.Idx) :
    i ∈ below w a t ↔ (1/2 - w < i.1.val.re ∧ i.1.val.re < 1/2 + w) ∧
      a < i.1.val.im ∧ i.1.val.im < t := by
  have re : (ZetaSpectrum.spectrum.γ i).re = i.1.val.im := EF5.gam_re i
  have im : (ZetaSpectrum.spectrum.γ i).im = 1/2 - i.1.val.re := ZetaSpectrum.gam_im i
  rw [mem_below, re, im, abs_lt]
  constructor
  · rintro ⟨x, y, z⟩
    exact ⟨⟨by linarith [z.2], by linarith [z.1]⟩, x, y⟩
  · rintro ⟨⟨x, y⟩, z, u⟩
    exact ⟨z, u, by constructor <;> linarith⟩

private abbrev Box (w a t : ℝ) : Set ℂ :=
  [[(cornerLo w a).re,(cornerHi w t).re]] ×ℂ [[(cornerLo w a).im,(cornerHi w t).im]]

private lemma in_box {w a t : ℝ} (hw : 0 ≤ w) (hat : a ≤ t) (s : ℂ) :
    s ∈ Box w a t ↔ (1/2 - w ≤ s.re ∧ s.re ≤ 1/2 + w) ∧ a ≤ s.im ∧ s.im ≤ t := by
  have hre : [[(cornerLo w a).re,(cornerHi w t).re]] = Set.Icc (1/2 - w) (1/2 + w) :=
    Set.uIcc_of_le (show (1:ℝ)/2 - w ≤ 1/2 + w by linarith)
  have him : [[(cornerLo w a).im,(cornerHi w t).im]] = Set.Icc a t := Set.uIcc_of_le hat
  change s.re ∈ [[(cornerLo w a).re,(cornerHi w t).re]] ∧
    s.im ∈ [[(cornerLo w a).im,(cornerHi w t).im]] ↔ _
  rw [hre, him, Set.mem_Icc, Set.mem_Icc]

private lemma interior_of_clear {w a t : ℝ} (hw : 0 ≤ w) (hat : a ≤ t)
    (clear : ∀ s, EF.OnBoundary (cornerLo w a) (cornerHi w t) s → regularized s ≠ 0)
    {s : ℂ} (hs : s ∈ Box w a t) (zero : riemannZeta s = 0) :
    (1/2 - w < s.re ∧ s.re < 1/2 + w) ∧ a < s.im ∧ s.im < t := by
  have off : ¬ EF.OnBoundary (cornerLo w a) (cornerHi w t) s := fun hb =>
    clear s hb (by simp [regularized, zero])
  obtain ⟨⟨xa,xb⟩,ya,yb⟩ := (in_box hw hat s).mp hs
  exact ⟨⟨xa.lt_of_ne (fun e => off (.inr ⟨hs.2,.inl e.symm⟩)),
           xb.lt_of_ne (fun e => off (.inr ⟨hs.2,.inr e⟩))⟩,
    ya.lt_of_ne (fun e => off (.inl ⟨hs.1,.inl e.symm⟩)),
    yb.lt_of_ne (fun e => off (.inl ⟨hs.1,.inr e⟩))⟩

/-- A rectangle above the real axis contains no pole. The factor `s-1` adds a function
holomorphic on the whole box to the logarithmic derivative. -/
private lemma remove_factor {w a t : ℝ} (hw : 0 ≤ w) (ha : 0 < a) (hat : a ≤ t)
    (clear : ∀ s, EF.OnBoundary (cornerLo w a) (cornerHi w t) s → regularized s ≠ 0) :
    EF.rectInt (logDeriv regularized) (cornerLo w a) (cornerHi w t) =
      EF.rectInt (logDeriv riemannZeta) (cornerLo w a) (cornerHi w t) := by
  have box_ne {s : ℂ} (hs : s ∈ Box w a t) : s ≠ 1 := by
    rintro rfl
    have low := ((in_box hw hat 1).mp hs).2.1
    rw [Complex.one_im] at low
    linarith
  have inBox {s : ℂ} (hb : EF.OnBoundary (cornerLo w a) (cornerHi w t) s) : s ∈ Box w a t := by
    rcases hb with ⟨hx,hy|hy⟩ | ⟨hy,hx|hx⟩
    · exact ⟨hx,hy ▸ Set.left_mem_uIcc⟩
    · exact ⟨hx,hy ▸ Set.right_mem_uIcc⟩
    · exact ⟨hx ▸ Set.left_mem_uIcc,hy⟩
    · exact ⟨hx ▸ Set.right_mem_uIcc,hy⟩
  have unitDiff {s : ℂ} (hs : s ∈ Box w a t) :
      DifferentiableAt ℂ (fun z : ℂ => 1 / (z-1)) s :=
    (differentiableAt_const (1 : ℂ)).div (by fun_prop) (sub_ne_zero.mpr (box_ne hs))
  calc
    _ = EF.rectInt (fun z : ℂ => 1/(z-1) + logDeriv riemannZeta z)
          (cornerLo w a) (cornerHi w t) := by
      apply EF.rectInt_congr
      intro s hb
      have hn := box_ne (inBox hb)
      have hz : riemannZeta s ≠ 0 := right_ne_zero_of_mul (clear s hb)
      change logDeriv (fun z : ℂ => (z-1)*riemannZeta z) s = _
      have hd : DifferentiableAt ℂ (fun z : ℂ => z-1) s := by fun_prop
      rw [logDeriv_mul (f := fun z : ℂ => z-1) (g := riemannZeta) s
        (sub_ne_zero.mpr hn) hz hd (differentiableAt_riemannZeta hn)]
      simp [logDeriv]
    _ = _ := by
      rw [EF.rectInt_add, EF.rectInt_eq_zero (fun s hs => (unitDiff hs).differentiableWithinAt),
        zero_add]
      · exact EF.rectIntegrable_of_continuousAt (fun _ hb => (unitDiff (inBox hb)).continuousAt)
      · apply EF.rectIntegrable_of_continuousAt
        intro s hb
        have ha' := ZetaSpectrum.analyticOnNhd_zeta s (box_ne (inBox hb))
        exact ha'.deriv.continuousAt.div ha'.continuousAt (right_ne_zero_of_mul (clear s hb))

/-- The argument principle for any verification rectangle: a zero-free boundary and
a positive lower height give the count of the cell, with multiplicity. -/
theorem winding_eq_card {w a t : ℝ} (hw : 0 < w) (ha : 0 < a) (hat : a ≤ t)
    (clear : ∀ s, EF.OnBoundary (cornerLo w a) (cornerHi w t) s → regularized s ≠ 0) :
    EF.rectInt (logDeriv regularized) (cornerLo w a) (cornerHi w t) / (2*Real.pi*I) =
      ((below w a t).card : ℂ) := by
  classical
  let zeros := (below w a t).image (fun i : ZetaSpectrum.Idx => i.1.val)
  have mem : ∀ s, s ∈ zeros ↔ s ∈ Box w a t ∧ xi s = 0 := by
    intro s
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨⟨x,y⟩,z,u⟩ := (point_in_below i).mp hi
      exact ⟨(in_box hw.le hat _).mpr ⟨⟨x.le,y.le⟩,z.le,u.le⟩,
        EF5.xi_eq_zero_of_isNT i.1.property⟩
    · rintro ⟨box,hz⟩
      let i := ZetaSpectrum.pt (EF5.isNT_of_xi hz)
      exact Finset.mem_image.mpr ⟨i,(point_in_below i).mpr
        (interior_of_clear hw.le hat clear box (EF5.isNT_of_xi hz).1),rfl⟩
  have idx : ∀ i : ZetaSpectrum.Idx, i.1.val ∈ zeros ↔ i ∈ below w a t := by
    intro i
    exact ⟨fun h => (point_in_below i).mpr
      (interior_of_clear hw.le hat clear ((mem _).mp h).1 i.1.property.1),
      fun h => Finset.mem_image.mpr ⟨i,h,rfl⟩⟩
  have integral := AliciaBlessingAudit.Cell1323.weighted_rectangle_sum
    (lo := cornerLo w a) (hi := cornerHi w t) (indices := below w a t) (zeros := zeros)
    (fun {s} hs => lt_of_lt_of_le ha (((in_box hw.le hat s).mp hs).2.1))
    mem idx (fun {s} hs => by
      obtain ⟨box,hz⟩ := (mem s).mp hs
      obtain ⟨⟨x,y⟩,z,u⟩ := interior_of_clear hw.le hat clear box (EF5.isNT_of_xi hz).1
      exact ⟨x,y,z,u⟩) (fun _ => (1:ℂ)) (differentiable_const _)
    (fun s hb => right_ne_zero_of_mul (clear s hb))
  rw [remove_factor hw.le ha hat clear]
  simp only [one_mul, Finset.sum_const, nsmul_eq_mul, mul_one] at integral
  rw [integral]
  field_simp [Complex.I_ne_zero,Real.pi_ne_zero]

end Topimatic.AliciaVerificationRectangle
