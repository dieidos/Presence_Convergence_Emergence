/- Second Hand (cycle C, reception); edge served: A10.
Principal attachment: A10; location: Proof.
Widths of the interval operations of the reader: the width of a sum is the sum of the
widths, and the width of a product is at most `|a|·w(b) + |b|·w(a)`, where `|a|` is the
largest absolute value of an endpoint. These are the Lipschitz bounds that make the
recomputed span contract when the boxes shrink. Not imported by the path. -/
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_29_AliciaPanelQuotient

namespace Topimatic.AliciaContourPiece


def Span.width (s : Span) : ℚ := s.hi - s.lo
def Span.mag (s : Span) : ℚ := max |s.lo| |s.hi|
def Span.Ordered (s : Span) : Prop := s.lo ≤ s.hi

theorem Span.width_add (a b : Span) : (a.add b).width = a.width + b.width := by
  simp only [Span.width, Span.add]; ring

theorem Span.width_neg (a : Span) : a.neg.width = a.width := by
  simp only [Span.width, Span.neg]; ring

private theorem corner_diff {x x' y y' A B wa wb : ℚ} (hx : |x| ≤ A) (hy' : |y'| ≤ B)
    (dy : |y - y'| ≤ wb) (dx : |x - x'| ≤ wa) : x*y - x'*y' ≤ A*wb + B*wa := by
  have e : x*y - x'*y' = x*(y-y') + y'*(x-x') := by ring
  rw [e]
  have h1 : x*(y-y') ≤ A*wb := (le_abs_self _).trans (by
    rw [abs_mul]; exact mul_le_mul hx dy (abs_nonneg _) ((abs_nonneg _).trans hx))
  have h2 : y'*(x-x') ≤ B*wa := (le_abs_self _).trans (by
    rw [abs_mul]; exact mul_le_mul hy' dx (abs_nonneg _) ((abs_nonneg _).trans hy'))
  linarith

private theorem le_min4_add {c c1 c2 c3 c4 B : ℚ} (h1 : c ≤ c1 + B) (h2 : c ≤ c2 + B)
    (h3 : c ≤ c3 + B) (h4 : c ≤ c4 + B) : c ≤ min (min c1 c2) (min c3 c4) + B := by
  have : c - B ≤ min (min c1 c2) (min c3 c4) :=
    le_min (le_min (by linarith) (by linarith)) (le_min (by linarith) (by linarith))
  linarith

/-- **Width of a product.** -/
theorem Span.width_mul {a b : Span} (ha : a.Ordered) (hb : b.Ordered) :
    (a.mul b).width ≤ a.mag * b.width + b.mag * a.width := by
  have ha' : a.lo ≤ a.hi := ha
  have hb' : b.lo ≤ b.hi := hb
  have key : ∀ x, a.lo ≤ x ∧ x ≤ a.hi → ∀ x', a.lo ≤ x' ∧ x' ≤ a.hi →
      ∀ y, b.lo ≤ y ∧ y ≤ b.hi → ∀ y', b.lo ≤ y' ∧ y' ≤ b.hi →
      x*y ≤ x'*y' + (a.mag * b.width + b.mag * a.width) := by
    intro x hx x' hx' y hy y' hy'
    have mx : |x| ≤ a.mag := abs_le.mpr ⟨by
        have := neg_abs_le a.lo; have := le_max_left |a.lo| |a.hi|; unfold Span.mag; linarith [hx.1],
      by have := le_abs_self a.hi; have := le_max_right |a.lo| |a.hi|; unfold Span.mag; linarith [hx.2]⟩
    have my : |y'| ≤ b.mag := abs_le.mpr ⟨by
        have := neg_abs_le b.lo; have := le_max_left |b.lo| |b.hi|; unfold Span.mag; linarith [hy'.1],
      by have := le_abs_self b.hi; have := le_max_right |b.lo| |b.hi|; unfold Span.mag; linarith [hy'.2]⟩
    have dy : |y - y'| ≤ b.width := abs_sub_le_iff.mpr ⟨by unfold Span.width; linarith [hy.2, hy'.1],
      by unfold Span.width; linarith [hy.1, hy'.2]⟩
    have dx : |x - x'| ≤ a.width := abs_sub_le_iff.mpr ⟨by unfold Span.width; linarith [hx.2, hx'.1],
      by unfold Span.width; linarith [hx.1, hx'.2]⟩
    have := corner_diff mx my dy dx
    linarith
  have al : a.lo ≤ a.lo ∧ a.lo ≤ a.hi := ⟨le_rfl, ha'⟩
  have ah : a.lo ≤ a.hi ∧ a.hi ≤ a.hi := ⟨ha', le_rfl⟩
  have bl : b.lo ≤ b.lo ∧ b.lo ≤ b.hi := ⟨le_rfl, hb'⟩
  have bh : b.lo ≤ b.hi ∧ b.hi ≤ b.hi := ⟨hb', le_rfl⟩
  show max (max (a.lo*b.lo) (a.hi*b.lo)) (max (a.lo*b.hi) (a.hi*b.hi)) -
      min (min (a.lo*b.lo) (a.hi*b.lo)) (min (a.lo*b.hi) (a.hi*b.hi)) ≤ _
  rw [sub_le_iff_le_add]
  apply max_le (max_le ?_ ?_) (max_le ?_ ?_)
  · refine (le_min4_add (key _ al _ al _ bl _ bl) (key _ al _ ah _ bl _ bl)
      (key _ al _ al _ bl _ bh) (key _ al _ ah _ bl _ bh)).trans_eq (add_comm _ _)
  · refine (le_min4_add (key _ ah _ al _ bl _ bl) (key _ ah _ ah _ bl _ bl)
      (key _ ah _ al _ bl _ bh) (key _ ah _ ah _ bl _ bh)).trans_eq (add_comm _ _)
  · refine (le_min4_add (key _ al _ al _ bh _ bl) (key _ al _ ah _ bh _ bl)
      (key _ al _ al _ bh _ bh) (key _ al _ ah _ bh _ bh)).trans_eq (add_comm _ _)
  · refine (le_min4_add (key _ ah _ al _ bh _ bl) (key _ ah _ ah _ bh _ bl)
      (key _ ah _ al _ bh _ bh) (key _ ah _ ah _ bh _ bh)).trans_eq (add_comm _ _)


theorem Span.mag_nonneg (a : Span) : 0 ≤ a.mag := (abs_nonneg _).trans (le_max_left _ _)

theorem Span.mul_ordered (a b : Span) : (a.mul b).Ordered := by
  show min (min _ _) (min _ _) ≤ max (max _ _) (max _ _)
  exact (min_le_left _ _).trans ((min_le_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))

theorem Span.add_ordered {a b : Span} (ha : a.Ordered) (hb : b.Ordered) : (a.add b).Ordered := by
  show a.lo + b.lo ≤ a.hi + b.hi
  exact add_le_add ha hb

theorem Span.neg_ordered {a : Span} (ha : a.Ordered) : a.neg.Ordered := by
  show -a.hi ≤ -a.lo
  exact neg_le_neg ha

theorem Span.point_ordered (r : ℚ) : (Span.point r).Ordered := le_refl r

theorem Span.width_point (r : ℚ) : (Span.point r).width = 0 := sub_self r

theorem Span.mag_point (r : ℚ) : (Span.point r).mag = |r| := max_self _

theorem Span.mag_neg (a : Span) : a.neg.mag = a.mag := by
  simp only [Span.mag, Span.neg, abs_neg]; exact max_comm _ _

theorem Span.mag_add (a b : Span) : (a.add b).mag ≤ a.mag + b.mag := by
  unfold Span.mag Span.add
  apply max_le
  · exact (abs_add_le _ _).trans (add_le_add (le_max_left _ _) (le_max_left _ _))
  · exact (abs_add_le _ _).trans (add_le_add (le_max_right _ _) (le_max_right _ _))


theorem Span.mag_mul (a b : Span) : (a.mul b).mag ≤ a.mag * b.mag := by
  have c : ∀ x y, (|x| ≤ a.mag) → (|y| ≤ b.mag) → |x*y| ≤ a.mag * b.mag := fun x y hx hy => by
    rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) (Span.mag_nonneg a)
  have l1 := c a.lo b.lo (le_max_left _ _) (le_max_left _ _)
  have l2 := c a.hi b.lo (le_max_right _ _) (le_max_left _ _)
  have l3 := c a.lo b.hi (le_max_left _ _) (le_max_right _ _)
  have l4 := c a.hi b.hi (le_max_right _ _) (le_max_right _ _)
  rw [abs_le] at l1 l2 l3 l4
  unfold Span.mag Span.mul
  simp only
  apply max_le
  · rw [abs_le]; constructor
    · exact le_min (le_min l1.1 l2.1) (le_min l3.1 l4.1)
    · exact (min_le_left _ _).trans ((min_le_left _ _).trans l1.2)
  · rw [abs_le]; constructor
    · exact l1.1.trans ((le_max_left _ _).trans (le_max_left _ _))
    · exact max_le (max_le l1.2 l2.2) (max_le l3.2 l4.2)

theorem Span.sq_ordered (a : Span) : a.sq.Ordered := by
  show max 0 (a.mul a).lo ≤ (a.mul a).hi
  have h0 : 0 ≤ (a.mul a).hi := (mul_self_nonneg a.lo).trans
    ((le_max_left _ _).trans (le_max_left _ _))
  exact max_le h0 (Span.mul_ordered a a)

theorem Span.width_sq (a : Span) : a.sq.width ≤ (a.mul a).width := by
  show (a.mul a).hi - max 0 (a.mul a).lo ≤ (a.mul a).hi - (a.mul a).lo
  linarith [le_max_right (0:ℚ) (a.mul a).lo]


theorem Span.width_invPos {a : Span} (hp : 0 < a.lo) (ha : a.Ordered) :
    a.invPos.width ≤ a.width / (a.lo * a.lo) := by
  have hhi : 0 < a.hi := lt_of_lt_of_le hp ha
  show a.lo⁻¹ - a.hi⁻¹ ≤ (a.hi - a.lo) / (a.lo * a.lo)
  rw [inv_sub_inv hp.ne' hhi.ne']
  apply div_le_div_of_nonneg_left _ (by positivity)
  · exact mul_le_mul_of_nonneg_left ha hp.le
  · linarith [show a.lo ≤ a.hi from ha]

theorem Span.invPos_ordered {a : Span} (hp : 0 < a.lo) (ha : a.Ordered) : a.invPos.Ordered := by
  show a.hi⁻¹ ≤ a.lo⁻¹
  exact inv_anti₀ hp ha

theorem Span.mag_invPos {a : Span} (hp : 0 < a.lo) (ha : a.Ordered) :
    a.invPos.mag = a.lo⁻¹ := by
  have hhi : 0 < a.hi := lt_of_lt_of_le hp ha
  show max |a.hi⁻¹| |a.lo⁻¹| = a.lo⁻¹
  rw [abs_of_pos (inv_pos.mpr hhi), abs_of_pos (inv_pos.mpr hp)]
  exact max_eq_right (inv_anti₀ hp ha)

theorem Span.width_nonneg {a : Span} (ha : a.Ordered) : 0 ≤ a.width := sub_nonneg.mpr ha

end Topimatic.AliciaContourPiece
