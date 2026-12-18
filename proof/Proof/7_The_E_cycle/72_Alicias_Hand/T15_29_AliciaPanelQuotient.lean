/- T15. Rational enclosure for the real part of an oriented panel's f'/f.
Principal attachment: T15; location: Proof. -/
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_26_AliciaContourPiece
import Mathlib.Analysis.Real.Pi.Bounds

namespace Topimatic.AliciaContourPiece
open Complex

structure Span where
  lo : ℚ
  hi : ℚ
  deriving Repr, DecidableEq

def Span.contains (s : Span) (x : ℝ) := (s.lo : ℝ) ≤ x ∧ x ≤ s.hi
def Span.add (a b : Span) : Span := ⟨a.lo+b.lo, a.hi+b.hi⟩
def Span.neg (a : Span) : Span := ⟨-a.hi, -a.lo⟩
def Span.mul (a b : Span) : Span :=
  ⟨min (min (a.lo*b.lo) (a.hi*b.lo)) (min (a.lo*b.hi) (a.hi*b.hi)),
   max (max (a.lo*b.lo) (a.hi*b.lo)) (max (a.lo*b.hi) (a.hi*b.hi))⟩
def Span.sq (a : Span) : Span := ⟨max 0 (a.mul a).lo, (a.mul a).hi⟩
def Span.invPos (a : Span) : Span := ⟨a.hi⁻¹, a.lo⁻¹⟩
def Span.point (r : ℚ) : Span := ⟨r,r⟩

theorem Span.contains_point (r : ℚ) : (Span.point r).contains r :=
  ⟨le_rfl,le_rfl⟩

theorem Span.contains_add {a b : Span} {x y : ℝ} (hx : a.contains x) (hy : b.contains y) :
    (a.add b).contains (x+y) := by
  simpa [Span.contains, Span.add] using And.intro (add_le_add hx.1 hy.1) (add_le_add hx.2 hy.2)

theorem Span.contains_neg {a : Span} {x : ℝ} (hx : a.contains x) :
    a.neg.contains (-x) := by
  simpa [Span.contains, Span.neg] using And.intro (neg_le_neg hx.2) (neg_le_neg hx.1)

private theorem scaled_segment {a b x : ℝ} (hx : a ≤ x ∧ x ≤ b) (y : ℝ) :
    min (a*y) (b*y) ≤ x*y ∧ x*y ≤ max (a*y) (b*y) := by
  rcases le_total 0 y with h | h
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right hx.1 h),
            (mul_le_mul_of_nonneg_right hx.2 h).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right hx.2 h),
            (mul_le_mul_of_nonpos_right hx.1 h).trans (le_max_left _ _)⟩

theorem Span.contains_mul {a b : Span} {x y : ℝ} (hx : a.contains x) (hy : b.contains y) :
    (a.mul b).contains (x*y) := by
  have u := scaled_segment hx (b.lo : ℝ)
  have v := scaled_segment hx (b.hi : ℝ)
  have w := scaled_segment hy x
  rw [mul_comm (b.lo : ℝ) x, mul_comm (b.hi : ℝ) x, mul_comm y x] at w
  exact_mod_cast And.intro ((min_le_min u.1 v.1).trans w.1) (w.2.trans (max_le_max u.2 v.2))

theorem Span.contains_sq {a : Span} {x : ℝ} (hx : a.contains x) :
    a.sq.contains (x*x) := by
  have h := Span.contains_mul hx hx
  exact_mod_cast And.intro (max_le (mul_self_nonneg x) h.1) h.2

theorem Span.contains_invPos {a : Span} {x : ℝ} (hx : a.contains x) (hp : 0 < a.lo) :
    a.invPos.contains x⁻¹ := by
  have hl : (0 : ℝ) < a.lo := by exact_mod_cast hp
  exact_mod_cast And.intro (inv_anti₀ (hl.trans_le hx.1) hx.2) (inv_anti₀ hl hx.1)

structure Flow where
  re : ℚ
  im : ℚ
  deriving Repr

def Flow.complex (s : Flow) : ℂ := ⟨s.re, s.im⟩

private def reSpan (b : Box) : Span := ⟨b.reLo/scale, b.reHi/scale⟩
private def imSpan (b : Box) : Span := ⟨b.imLo/scale, b.imHi/scale⟩

private theorem contains_parts {b : Box} {z : ℂ} (h : b.contains z) :
    (reSpan b).contains z.re ∧ (imSpan b).contains z.im := by
  rcases h with ⟨a,b',c,d⟩
  have pos : (0 : ℝ) < scale := by norm_num [scale]
  simpa [Span.contains, reSpan, imSpan, div_le_iff₀ pos, le_div_iff₀ pos, mul_comm] using
    And.intro (And.intro a b') (And.intro c d)

private def invTwoPi : Span := ⟨1/(2*3.1416), 1/(2*3.1415)⟩

private theorem contains_invTwoPi : invTwoPi.contains (1/(2*Real.pi)) := by
  have low : 1/(2*3.1416 : ℝ) ≤ 1/(2*Real.pi) :=
    one_div_le_one_div_of_le (by positivity) (by linarith [Real.pi_lt_d4])
  have high : 1/(2*Real.pi) ≤ 1/(2*3.1415 : ℝ) :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [Real.pi_gt_d4])
  constructor
  · convert low using 1; norm_num [invTwoPi]
  · convert high using 1; norm_num [invTwoPi]

/-- Real part of dz·f'/f/(2πi), recomputed solely from its two input boxes. -/
def qBound (p : Panel) (flow : Flow) : Option Span := do
  let a := reSpan p.value
  let b := imSpan p.value
  let x := reSpan p.derivative
  let y := imSpan p.derivative
  let denom := a.sq.add b.sq
  guard (0 < denom.lo)
  let dot := (x.mul a).add (y.mul b)
  let cross := (y.mul a).add (x.mul b).neg
  let oriented := ((Span.point flow.re).mul cross).add ((Span.point flow.im).mul dot)
  return (oriented.mul denom.invPos).mul invTwoPi

private theorem real_integrand (flow : Flow) (z w : ℂ) :
    (flow.complex * (w/z) / (2 * (Real.pi : ℂ) * I)).re =
    (((flow.re : ℝ)*(w.im*z.re - w.re*z.im) + (flow.im : ℝ)*(w.re*z.re + w.im*z.im)) *
    (z.re*z.re + z.im*z.im)⁻¹) * (1/(2*Real.pi)) := by
  simp [Flow.complex, Complex.mul_re, Complex.mul_im,
    Complex.normSq_apply, div_eq_mul_inv, mul_inv_rev]
  field_simp [Real.pi_ne_zero]
  ring

theorem qBound_sound {p : Panel} {flow : Flow} {s : Span} {z w : ℂ}
    (checked : qBound p flow = some s) (hz : p.value.contains z) (hw : p.derivative.contains w) :
    s.contains (flow.complex * (w/z) / (2 * (Real.pi : ℂ) * I)).re := by
  obtain ⟨a,b⟩ := contains_parts hz
  obtain ⟨x,y⟩ := contains_parts hw
  have d := Span.contains_add (Span.contains_sq a) (Span.contains_sq b)
  by_cases positive : 0 < ((reSpan p.value).sq.add (imSpan p.value).sq).lo
  · simp [qBound, positive, guard] at checked

    subst s
    rw [real_integrand, sub_eq_add_neg]
    apply Span.contains_mul _ contains_invTwoPi
    apply Span.contains_mul _ (Span.contains_invPos d positive)
    apply Span.contains_add
    · exact Span.contains_mul (Span.contains_point _) (Span.contains_add
        (Span.contains_mul y a) (Span.contains_neg (Span.contains_mul x b)))
    · exact Span.contains_mul (Span.contains_point _) (Span.contains_add
        (Span.contains_mul x a) (Span.contains_mul y b))
  · simp [qBound, positive, guard] at checked

/-- Round outward after each panel so all running sums have one dyadic denominator. -/
def Span.snap (s : Span) : Span :=
  ⟨(⌊s.lo * scale⌋ : ℤ)/scale, (⌈s.hi * scale⌉ : ℤ)/scale⟩

theorem Span.contains_snap {s : Span} {x : ℝ} (h : s.contains x) : s.snap.contains x := by
  have pos : (0 : ℚ) < scale := by norm_num [scale]
  have lo : s.snap.lo ≤ s.lo := (div_le_iff₀ pos).mpr (Int.floor_le _)
  have hi : s.hi ≤ s.snap.hi := (le_div_iff₀ pos).mpr (Int.le_ceil _)
  exact ⟨(Rat.cast_le.mpr lo).trans h.1, h.2.trans (Rat.cast_le.mpr hi)⟩

def flows (top : ℚ) (n : ℕ) : List Flow :=
  let dx : ℚ := 1 / (4*n)
  let dy : ℚ := (top-20)/n
  List.replicate n ⟨dx,0⟩ ++ List.replicate n ⟨0,dy⟩ ++
    List.replicate n ⟨-dx,0⟩ ++ List.replicate n ⟨0,-dy⟩

def sumQBound : List (Panel × Flow) → Option Span
  | [] => some (Span.point 0)
  | (p,f) :: ps => do
    let b ← qBound p f
    let rest ← sumQBound ps
    return b.snap.add rest

/-- Integration can provide each real normalized term inside its computed
span. No independently supplied integral-contribution column is used here. -/
theorem sumQBound_sound {pairs : List (Panel × Flow)} {terms : List ℝ} {s : Span}
    (sound : List.Forall₂ (fun pf x => ∀ b, qBound pf.1 pf.2 = some b → b.contains x) pairs terms)
    (checked : sumQBound pairs = some s) : s.contains terms.sum := by
  induction sound generalizing s with
  | nil =>
    simp [sumQBound] at checked
    subst s
    simp [Span.point,Span.contains]
  | @cons pf x pairs terms ht _ ih =>
    cases hb : qBound pf.1 pf.2 with
    | none => simp [sumQBound, hb] at checked
    | some b =>
      cases hr : sumQBound pairs with
      | none => simp [sumQBound, hb, hr] at checked
      | some rest =>
        simp [sumQBound, hb, hr] at checked
        subst s
        exact Span.contains_add (Span.contains_snap (ht _ hb)) (ih hr)

def Span.isolatesNat (s : Span) (n : ℕ) : Prop :=
  (n : ℚ)-1 < s.lo ∧ s.lo ≤ n ∧ (n : ℚ) ≤ s.hi ∧ s.hi < (n : ℚ)+1

instance (s : Span) (n : ℕ) : Decidable (s.isolatesNat n) := by unfold Span.isolatesNat; infer_instance

theorem Span.count_eq {s : Span} {n k : ℕ} (isolated : s.isolatesNat n)
    (h : s.contains (k : ℝ)) : k = n := by
  obtain ⟨a,_,_,b⟩ := isolated
  have l : (n : ℝ) - 1 < s.lo := by exact_mod_cast a
  have u : (s.hi : ℝ) < (n : ℝ) + 1 := by exact_mod_cast b
  have h₁ : n < k+1 := by exact_mod_cast (show (n : ℝ) < (k : ℝ)+1 by linarith [h.1])
  have h₂ : k < n+1 := by exact_mod_cast (show (k : ℝ) < (n : ℝ)+1 by linarith [h.2])
  omega


structure Recomputed (pairs : List (Panel × Flow)) (count : ℕ) where
  span : Span
  sum_eq : sumQBound pairs = some span
  isolated : span.isolatesNat count

def recompute (pairs : List (Panel × Flow)) (n : ℕ) : Option (Recomputed pairs n) :=
  match h : sumQBound pairs with
  | none => none
  | some s => if hi : s.isolatesNat n then some ⟨s, h, hi⟩ else none

def CheckedPiece.parentPairs (c : CheckedPiece) := c.parent.panels.zip (flows 26 128)
def CheckedPiece.lowerPairs (c : CheckedPiece) := c.lower.panels.zip (flows 23 32)

def checkQuotients (c : CheckedPiece) :
    Option (Recomputed c.parentPairs 2 × Recomputed c.lowerPairs 1) := do
  return (← recompute c.parentPairs 2, ← recompute c.lowerPairs 1)

end Topimatic.AliciaContourPiece
