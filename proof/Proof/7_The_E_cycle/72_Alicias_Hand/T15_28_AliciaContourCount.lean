/- Topimatics T15. Interpret the motor's contour of (s-1)ζ(s) on the
parent and on its lower half in the coordinates of the imposed verification rectangle.
Principal attachment: T15; location: Proof. -/
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_27_AliciaPalindromeReceipt
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_26_AliciaContourPiece

noncomputable section
open Complex Filter Topology
open scoped Interval
namespace Topimatic.AliciaPalindromeReceipt

def cornerLo : ℂ := ⟨3/8,20⟩
def cornerHi (t : ℝ) : ℂ := ⟨5/8,t⟩
def regularized (s : ℂ) : ℂ := (s-1)*riemannZeta s
def winding (t : ℝ) : ℂ :=
  EF.rectInt (logDeriv regularized) cornerLo (cornerHi t) / (2*Real.pi*I)
def cutCell (t : ℝ) := parentCell.filter (fun i => (ZetaSpectrum.gam i).re < t)
def Clear (t : ℝ) := ∀ s, EF.OnBoundary cornerLo (cornerHi t) s → regularized s ≠ 0

private abbrev Box (t : ℝ) :=
  [[cornerLo.re,(cornerHi t).re]] ×ℂ [[cornerLo.im,(cornerHi t).im]]

private lemma in_box {t : ℝ} (ht : 20 ≤ t) (s : ℂ) :
    s ∈ Box t ↔ (3/8 ≤ s.re ∧ s.re ≤ 5/8) ∧ 20 ≤ s.im ∧ s.im ≤ t := by
  simp [Box,cornerLo,cornerHi,Set.uIcc_of_le ht,
    Set.uIcc_of_le (show (3:ℝ)/8 ≤ 5/8 by norm_num),Complex.mem_reProdIm]

private lemma point_in_cut {t : ℝ} (ht : t ≤ 26) (i : ZetaSpectrum.Idx) :
    i ∈ cutCell t ↔ (3/8 < i.1.val.re ∧ i.1.val.re < 5/8) ∧
      20 < i.1.val.im ∧ i.1.val.im < t := by
  rw [cutCell, Finset.mem_filter, mem_parentCell, ZetaSpectrum.gam_im, abs_lt]
  have re : (ZetaSpectrum.gam i).re = i.1.val.im := EF5.gam_re i
  rw [re]
  constructor
  · rintro ⟨⟨a,b,c⟩,d⟩
    exact ⟨⟨by linarith [c.2],by linarith [c.1]⟩,a,d⟩
  · rintro ⟨⟨a,b⟩,c,d⟩
    exact ⟨⟨c, by linarith, by constructor <;> linarith⟩,d⟩

private lemma interior_of_nonzero_boundary {t : ℝ} (ht : 20 ≤ t) (clear : Clear t)
    {s : ℂ} (hs : s ∈ Box t) (zero : riemannZeta s = 0) :
    (3/8 < s.re ∧ s.re < 5/8) ∧ 20 < s.im ∧ s.im < t := by
  have off : ¬ EF.OnBoundary cornerLo (cornerHi t) s := fun hb =>
    clear s hb (by simp [regularized, zero])
  obtain ⟨⟨xa,xb⟩,ya,yb⟩ := (in_box ht s).mp hs
  exact ⟨⟨xa.lt_of_ne (fun e => off (.inr ⟨hs.2,.inl e.symm⟩)),
           xb.lt_of_ne (fun e => off (.inr ⟨hs.2,.inr e⟩))⟩,
    ya.lt_of_ne (fun e => off (.inl ⟨hs.1,.inl e.symm⟩)),
    yb.lt_of_ne (fun e => off (.inl ⟨hs.1,.inr e⟩))⟩

/-- The positive-height rectangle contains no pole. The extra factor s-1
adds a function holomorphic on the whole box to the logarithmic derivative. -/
private lemma remove_factor {t : ℝ} (ht : 20 ≤ t) (clear : Clear t) :
    EF.rectInt (logDeriv regularized) cornerLo (cornerHi t) =
      EF.rectInt (logDeriv riemannZeta) cornerLo (cornerHi t) := by
  have box_ne {s : ℂ} (hs : s ∈ Box t) : s ≠ 1 := by
    rintro rfl
    have := ((in_box ht 1).mp hs).2.1
    norm_num at this
  have inBox {s : ℂ} (hb : EF.OnBoundary cornerLo (cornerHi t) s) : s ∈ Box t := by
    rcases hb with ⟨hx,hy|hy⟩ | ⟨hy,hx|hx⟩
    · exact ⟨hx,hy ▸ Set.left_mem_uIcc⟩
    · exact ⟨hx,hy ▸ Set.right_mem_uIcc⟩
    · exact ⟨hx ▸ Set.left_mem_uIcc,hy⟩
    · exact ⟨hx ▸ Set.right_mem_uIcc,hy⟩
  have unitDiff {s : ℂ} (hs : s ∈ Box t) :
      DifferentiableAt ℂ (fun z : ℂ => 1 / (z-1)) s :=
    (differentiableAt_const (1 : ℂ)).div (by fun_prop) (sub_ne_zero.mpr (box_ne hs))
  calc
    _ = EF.rectInt (fun z : ℂ => 1/(z-1) + logDeriv riemannZeta z) cornerLo (cornerHi t) := by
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
      rw [EF.rectInt_add, EF.rectInt_eq_zero (fun s hs => (unitDiff hs).differentiableWithinAt), zero_add]
      · exact EF.rectIntegrable_of_continuousAt (fun _ hb => (unitDiff (inBox hb)).continuousAt)
      · apply EF.rectIntegrable_of_continuousAt
        intro s hb
        have ha := ZetaSpectrum.analyticOnNhd_zeta s (box_ne (inBox hb))
        exact ha.deriv.continuousAt.div ha.continuousAt (right_ne_zero_of_mul (clear s hb))

theorem winding_eq_card {t : ℝ} (hlo : 20 ≤ t) (hhi : t ≤ 26) (clear : Clear t) :
    winding t = ((cutCell t).card : ℂ) := by
  classical
  let zeros := (cutCell t).image (fun i : ZetaSpectrum.Idx => i.1.val)
  have mem : ∀ s, s ∈ zeros ↔ s ∈ Box t ∧ xi s = 0 := by
    intro s
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨⟨a,b⟩,c,d⟩ := (point_in_cut hhi i).mp hi
      exact ⟨(in_box hlo _).mpr ⟨⟨a.le,b.le⟩,c.le,d.le⟩,EF5.xi_eq_zero_of_isNT i.1.property⟩
    · rintro ⟨box,hz⟩
      let i := ZetaSpectrum.pt (EF5.isNT_of_xi hz)
      exact Finset.mem_image.mpr ⟨i,(point_in_cut hhi i).mpr
        (interior_of_nonzero_boundary hlo clear box (EF5.isNT_of_xi hz).1),rfl⟩
  have idx : ∀ i : ZetaSpectrum.Idx, i.1.val ∈ zeros ↔ i ∈ cutCell t := by
    intro i
    exact ⟨fun h => (point_in_cut hhi i).mpr
      (interior_of_nonzero_boundary hlo clear ((mem _).mp h).1 i.1.property.1),
      fun h => Finset.mem_image.mpr ⟨i,h,rfl⟩⟩
  have integral := AliciaBlessingAudit.Cell1323.weighted_rectangle_sum
    (lo := cornerLo) (hi := cornerHi t) (indices := cutCell t) (zeros := zeros)
    (fun {s} hs => lt_of_lt_of_le (by norm_num : (0:ℝ)<20) (((in_box hlo s).mp hs).2.1))
    mem idx (fun {s} hs => by
      obtain ⟨box,hz⟩ := (mem s).mp hs
      obtain ⟨⟨a,b⟩,c,d⟩ := interior_of_nonzero_boundary hlo clear box (EF5.isNT_of_xi hz).1
      exact ⟨a,b,c,d⟩) (fun _ => (1:ℂ)) (differentiable_const _)
    (fun s hb => right_ne_zero_of_mul (clear s hb))
  rw [winding, remove_factor hlo clear]
  simp only [one_mul, Finset.sum_const, nsmul_eq_mul, mul_one] at integral
  rw [integral]
  field_simp [Complex.I_ne_zero,Real.pi_ne_zero]

theorem cutCell_parent : cutCell 26 = parentCell := by
  ext i
  exact Finset.mem_filter.trans ⟨And.left, fun hi => ⟨hi, ((mem_parentCell i).mp hi).2.1⟩⟩

/-- Use the isolated integers in the actual arithmetic supplement. The
analytic inputs concern only the two oriented contour integrals and boundary
nonvanishing. No spectral count is supplied. -/
theorem checked_from_windings {raw : String} (receipt : readCounts raw = some (2, 1))
    (piece : AliciaContourPiece.CheckedPiece) (cp : Clear 26) (cl : Clear 23)
    (enclParent : (AliciaContourPiece.sumPanels piece.parent.panels).contains (winding 26))
    (enclLower : (AliciaContourPiece.sumPanels piece.lower.panels).contains (winding 23)) :
    TopimaticsClosure.Blessed (MirrorTate.mirrorInv ZetaSpectrum.spectrum) parentCell ∧
    ∃! i : ZetaSpectrum.Idx, i ∈ parentCell ∧ (ZetaSpectrum.gam i).re < 23 := by
  rw [winding_eq_card (by norm_num) (by norm_num) cp, cutCell_parent] at enclParent
  rw [winding_eq_card (by norm_num) (by norm_num) cl] at enclLower
  exact checked_parent_cut receipt (piece.parent.count_eq_of_enclosure _ enclParent)
    (piece.lower.count_eq_of_enclosure _ enclLower)

end Topimatic.AliciaPalindromeReceipt
