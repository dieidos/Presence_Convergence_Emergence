/- Second Hand (cycle C, reception); edge served: A10.
Principal attachment: A10; location: Proof.
The width of the recomputed span of one panel. If the four spans read from the value and
derivative boxes have width at most `ε`, magnitudes at most `V` and `D`, and the squared
modulus of the value box is at least `μ > 0`, then the span of the panel has width at most
`(|dx| + |dy|) · (2VD/μ · w(π₀) + P · ε · (8V²D/μ² + 2(V+D)/μ))`, where `w(π₀)` and `P`
are the width and magnitude of the declared enclosure of `1/(2π)`. The width is
proportional to the length of the panel: summed over a contour, it is the perimeter times
a factor that tends to `2VD/μ · w(π₀)` as the boxes shrink. Not imported by the path. -/
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_15_ScaledPieces
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_16_SpanWidth

namespace Topimatic.ScaledPieces
open AliciaContourPiece

theorem qBound_width {k : ℕ} {π₀ : Span} {p : Panel} {flow : Flow} {s : Span}
    (checked : qBound k π₀ p flow = some s)
    {ε V D μ P : ℚ} (hε : 0 ≤ ε) (hμ : 0 < μ)
    (oa : (reSpan k p.value).Ordered) (ob : (imSpan k p.value).Ordered)
    (ox : (reSpan k p.derivative).Ordered) (oy : (imSpan k p.derivative).Ordered)
    (wa : (reSpan k p.value).width ≤ ε) (wb : (imSpan k p.value).width ≤ ε)
    (wx : (reSpan k p.derivative).width ≤ ε) (wy : (imSpan k p.derivative).width ≤ ε)
    (ma : (reSpan k p.value).mag ≤ V) (mb : (imSpan k p.value).mag ≤ V)
    (mx : (reSpan k p.derivative).mag ≤ D) (my : (imSpan k p.derivative).mag ≤ D)
    (den : μ ≤ ((reSpan k p.value).sq.add (imSpan k p.value).sq).lo)
    (oπ : π₀.Ordered) (mπ : π₀.mag ≤ P) :
    s.width ≤ (|flow.re| + |flow.im|) *
      (2*V*D/μ * π₀.width + P * ε * (8*V*V*D/(μ*μ) + 2*(V+D)/μ)) := by
  set a := reSpan k p.value
  set b := imSpan k p.value
  set x := reSpan k p.derivative
  set y := imSpan k p.derivative
  set dn := a.sq.add b.sq with hdn
  have dpos : 0 < dn.lo := lt_of_lt_of_le hμ den
  have hs : s = ((((Span.point flow.re).mul ((y.mul a).add (x.mul b).neg)).add
      ((Span.point flow.im).mul ((x.mul a).add (y.mul b)))).mul dn.invPos).mul π₀ := by
    simp [qBound, a, b, dn, dpos, guard] at checked
    exact checked.symm
  subst hs
  have V0 : 0 ≤ V := (Span.mag_nonneg a).trans ma
  have D0 : 0 ≤ D := (Span.mag_nonneg x).trans mx
  have P0 : 0 ≤ P := (Span.mag_nonneg π₀).trans mπ
  -- products of a derivative span and a value span
  have prodW : ∀ u v : Span, u.Ordered → v.Ordered → u.mag ≤ D → v.mag ≤ V →
      u.width ≤ ε → v.width ≤ ε → (u.mul v).width ≤ (V + D) * ε := by
    intro u v ou ov mu mv wu wv
    have h := Span.width_mul ou ov
    have := Span.mag_nonneg u
    have := Span.mag_nonneg v
    have := Span.width_nonneg ou
    have := Span.width_nonneg ov
    nlinarith
  have prodM : ∀ u v : Span, u.mag ≤ D → v.mag ≤ V → (u.mul v).mag ≤ D * V :=
    fun u v mu mv => (Span.mag_mul u v).trans
      (mul_le_mul mu mv (Span.mag_nonneg v) D0)
  -- dot and cross
  have wdot : ((x.mul a).add (y.mul b)).width ≤ 2 * ((V + D) * ε) := by
    rw [Span.width_add]
    linarith [prodW x a ox oa mx ma wx wa, prodW y b oy ob my mb wy wb]
  have mdot : ((x.mul a).add (y.mul b)).mag ≤ 2 * (D * V) :=
    (Span.mag_add _ _).trans (by linarith [prodM x a mx ma, prodM y b my mb])
  have odot : ((x.mul a).add (y.mul b)).Ordered :=
    Span.add_ordered (Span.mul_ordered _ _) (Span.mul_ordered _ _)
  have wcr : ((y.mul a).add (x.mul b).neg).width ≤ 2 * ((V + D) * ε) := by
    rw [Span.width_add, Span.width_neg]
    linarith [prodW y a oy oa my ma wy wa, prodW x b ox ob mx mb wx wb]
  have mcr : ((y.mul a).add (x.mul b).neg).mag ≤ 2 * (D * V) :=
    (Span.mag_add _ _).trans (by rw [Span.mag_neg]; linarith [prodM y a my ma, prodM x b mx mb])
  have ocr : ((y.mul a).add (x.mul b).neg).Ordered :=
    Span.add_ordered (Span.mul_ordered _ _) (Span.neg_ordered (Span.mul_ordered _ _))
  -- scaling by a point
  have pointW : ∀ (r : ℚ) (u : Span), u.Ordered → ((Span.point r).mul u).width ≤ |r| * u.width :=
    fun r u ou => (Span.width_mul (Span.point_ordered r) ou).trans
      (by rw [Span.mag_point, Span.width_point, mul_zero, add_zero])
  have pointM : ∀ (r : ℚ) (u : Span), ((Span.point r).mul u).mag ≤ |r| * u.mag :=
    fun r u => (Span.mag_mul _ _).trans (by rw [Span.mag_point])
  set Fl := |flow.re| + |flow.im|
  have Fl0 : 0 ≤ Fl := by positivity
  set cr := (y.mul a).add (x.mul b).neg
  set dt := (x.mul a).add (y.mul b)
  set orr := ((Span.point flow.re).mul cr).add ((Span.point flow.im).mul dt)
  have oor : orr.Ordered := Span.add_ordered (Span.mul_ordered _ _) (Span.mul_ordered _ _)
  have wor : orr.width ≤ Fl * (2 * ((V + D) * ε)) := by
    rw [Span.width_add]
    have h1 := pointW flow.re cr ocr
    have h2 := pointW flow.im dt odot
    have e1 : |flow.re| * cr.width ≤ |flow.re| * (2 * ((V + D) * ε)) :=
      mul_le_mul_of_nonneg_left wcr (abs_nonneg _)
    have e2 : |flow.im| * dt.width ≤ |flow.im| * (2 * ((V + D) * ε)) :=
      mul_le_mul_of_nonneg_left wdot (abs_nonneg _)
    simp only [Fl]
    nlinarith
  have mor : orr.mag ≤ Fl * (2 * (D * V)) := by
    refine (Span.mag_add _ _).trans ?_
    have h1 := pointM flow.re cr
    have h2 := pointM flow.im dt
    have e1 : |flow.re| * cr.mag ≤ |flow.re| * (2 * (D * V)) :=
      mul_le_mul_of_nonneg_left mcr (abs_nonneg _)
    have e2 : |flow.im| * dt.mag ≤ |flow.im| * (2 * (D * V)) :=
      mul_le_mul_of_nonneg_left mdot (abs_nonneg _)
    simp only [Fl]
    nlinarith
  -- the denominator and its inverse
  have odn : dn.Ordered := Span.add_ordered (Span.sq_ordered _) (Span.sq_ordered _)
  have wdn : dn.width ≤ 4 * (V * ε) := by
    rw [hdn, Span.width_add]
    have h1 := (Span.width_sq a).trans (Span.width_mul oa oa)
    have h2 := (Span.width_sq b).trans (Span.width_mul ob ob)
    have e1 : a.mag * a.width + a.mag * a.width ≤ 2 * (V * ε) := by
      nlinarith [Span.mag_nonneg a, Span.width_nonneg oa]
    have e2 : b.mag * b.width + b.mag * b.width ≤ 2 * (V * ε) := by
      nlinarith [Span.mag_nonneg b, Span.width_nonneg ob]
    linarith
  have oinv : dn.invPos.Ordered := Span.invPos_ordered dpos odn
  have winv : dn.invPos.width ≤ 4 * (V * ε) / (μ * μ) := by
    refine (Span.width_invPos dpos odn).trans ?_
    apply div_le_div₀ (by positivity) wdn (by positivity)
    exact mul_le_mul den den hμ.le dpos.le
  have minv : dn.invPos.mag ≤ 1 / μ := by
    rw [Span.mag_invPos dpos odn, one_div]
    exact inv_anti₀ hμ den
  -- the product with the inverse, then with the enclosure of 1/(2π)
  have ooi : (orr.mul dn.invPos).Ordered := Span.mul_ordered _ _
  have woi : (orr.mul dn.invPos).width ≤
      Fl * (2 * (D * V)) * (4 * (V * ε) / (μ * μ)) + 1 / μ * (Fl * (2 * ((V + D) * ε))) := by
    refine (Span.width_mul oor oinv).trans ?_
    exact add_le_add (mul_le_mul mor winv (Span.width_nonneg oinv) (by positivity))
      (mul_le_mul minv wor (Span.width_nonneg oor) (by positivity))
  have moi : (orr.mul dn.invPos).mag ≤ Fl * (2 * (D * V)) * (1 / μ) :=
    (Span.mag_mul _ _).trans (mul_le_mul mor minv (Span.mag_nonneg _) (by positivity))
  refine (Span.width_mul ooi oπ).trans ?_
  have t1 : (orr.mul dn.invPos).mag * π₀.width ≤ Fl * (2 * (D * V)) * (1 / μ) * π₀.width :=
    mul_le_mul_of_nonneg_right moi (Span.width_nonneg oπ)
  have t2 : π₀.mag * (orr.mul dn.invPos).width ≤
      P * (Fl * (2 * (D * V)) * (4 * (V * ε) / (μ * μ)) + 1 / μ * (Fl * (2 * ((V + D) * ε)))) :=
    mul_le_mul mπ woi (Span.width_nonneg ooi) P0
  have goal : Fl * (2 * (D * V)) * (1 / μ) * π₀.width +
      P * (Fl * (2 * (D * V)) * (4 * (V * ε) / (μ * μ)) + 1 / μ * (Fl * (2 * ((V + D) * ε)))) =
      Fl * (2*V*D/μ * π₀.width + P * ε * (8*V*V*D/(μ*μ) + 2*(V+D)/μ)) := by
    field_simp
    ring
  linarith

/-- Outward rounding adds at most `2/2^k` to a width. -/
theorem snap_width (k : ℕ) (s : Span) : (snap k s).width ≤ s.width + 2 / sc k := by
  have pos : (0 : ℚ) < sc k := by exact_mod_cast sc_pos k
  have lo : s.lo - 1 / sc k ≤ ((⌊s.lo * sc k⌋ : ℤ) : ℚ) / sc k := by
    rw [le_div_iff₀ pos, sub_mul, one_div_mul_cancel pos.ne']
    have := Int.lt_floor_add_one (s.lo * sc k)
    linarith
  have hi : ((⌈s.hi * sc k⌉ : ℤ) : ℚ) / sc k ≤ s.hi + 1 / sc k := by
    rw [div_le_iff₀ pos, add_mul, one_div_mul_cancel pos.ne']
    have := Int.ceil_lt_add_one (s.hi * sc k)
    linarith
  show ((⌈s.hi * sc k⌉ : ℤ) : ℚ) / sc k - ((⌊s.lo * sc k⌋ : ℤ) : ℚ) / sc k ≤
    s.hi - s.lo + 2 / sc k
  have e : (2 : ℚ) / sc k = 1 / sc k + 1 / sc k := by ring
  linarith

end Topimatic.ScaledPieces
