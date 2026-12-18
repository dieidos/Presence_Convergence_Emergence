/- Second Hand (cycle C, reception); edge served: A10.
Principal attachment: A10; location: Proof.
The recomputed sum of a contour exists and its width is the sum of the panel widths plus
the rounding, and the flows of a verification rectangle sum to its perimeter. Also: a box that is away from
zero in one coordinate excludes zero, and the column of contributions can carry the count on
the first panel. Not imported by the path. -/
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_18_QBoundWidth
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_17_BoxAround
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_08_AliciaVerificationRectangleVerifier

noncomputable section

namespace Topimatic.ScaledPieces
open Complex AliciaContourPiece AliciaVerificationRectangle

theorem qBound_isSome {k : ℕ} {π₀ : Span} {p : Panel} (flow : Flow)
    (h : 0 < ((reSpan k p.value).sq.add (imSpan k p.value).sq).lo) :
    ∃ s, qBound k π₀ p flow = some s := ⟨_, by simp [qBound, h, guard]; rfl⟩

theorem sumQBound_exists {k : ℕ} {π₀ : Span} (W : Flow → ℚ) :
    ∀ pairs : List (Panel × Flow),
      (∀ pf ∈ pairs, ∃ s, qBound k π₀ pf.1 pf.2 = some s ∧ s.width ≤ W pf.2) →
      ∃ S, sumQBound k π₀ pairs = some S ∧
        S.width ≤ (pairs.map (fun pf => W pf.2 + 2 / sc k)).sum
  | [], _ => ⟨Span.point 0, rfl, by simp [Span.width, Span.point]⟩
  | pf :: ps, h => by
    obtain ⟨s, hs, ws⟩ := h pf (by simp)
    obtain ⟨S, hS, wS⟩ := sumQBound_exists W ps (fun q hq => h q (List.mem_cons_of_mem _ hq))
    refine ⟨(snap k s).add S, by simp [sumQBound, hs, hS], ?_⟩
    rw [Span.width_add, List.map_cons, List.sum_cons]
    have := snap_width k s
    linarith

theorem flows_sum (w a top : ℚ) (n : ℕ) (hw : 0 ≤ w) (ha : a ≤ top) (C e : ℚ) :
    ((AliciaVerificationRectangle.flows w a top n).map (fun f => (|f.re| + |f.im|) * C + e)).sum =
      (4 * w + 2 * (top - a)) * C * (if n = 0 then 0 else 1) + 4 * n * e := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [AliciaVerificationRectangle.flows]
  · have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
    have h1 : |2 * w / n| = 2 * w / n := abs_of_nonneg (by positivity)
    have h2 : |(top - a) / n| = (top - a) / n := abs_of_nonneg (div_nonneg (by linarith) (by positivity))
    simp only [AliciaVerificationRectangle.flows, List.map_append, List.sum_append, List.map_replicate, List.sum_replicate,
      nsmul_eq_mul, abs_neg, h1, h2, abs_zero, if_neg hn.ne']
    field_simp
    ring

/-- A box around `c`, with `η` and `1/2^k` small against `|c.re|` or `|c.im|`, excludes zero. -/
theorem boxAround_excludes {k : ℕ} {c : ℂ} {η : ℝ}
    (h : η + 1 / sc k ≤ |c.re| ∨ η + 1 / sc k ≤ |c.im|) :
    (boxAround k c η).excludesZero = true := by
  have s := sc_real_pos k
  have key : ∀ x : ℝ, η + 1 / sc k ≤ |x| →
      (⌈(sc k : ℝ) * (x + η)⌉ < 0 ∨ 0 < ⌊(sc k : ℝ) * (x - η)⌋) := by
    intro x hx
    rcases le_total 0 x with h0 | h0
    · right
      rw [abs_of_nonneg h0] at hx
      apply Int.floor_pos.mpr
      have : 1 / (sc k : ℝ) ≤ x - η := by linarith
      rwa [div_le_iff₀ s, mul_comm] at this
    · left
      rw [abs_of_nonpos h0] at hx
      have : (sc k : ℝ) * (x + η) ≤ -1 := by
        have : x + η ≤ -(1 / (sc k : ℝ)) := by linarith
        calc (sc k : ℝ) * (x + η) ≤ (sc k : ℝ) * (-(1 / (sc k : ℝ))) :=
              mul_le_mul_of_nonneg_left this s.le
          _ = -1 := by field_simp
      have := Int.ceil_le.mpr (show (sc k : ℝ) * (x + η) ≤ ((-1 : ℤ) : ℝ) by simpa using this)
      omega
  simp only [Box.excludesZero, boxAround, Bool.or_eq_true, decide_eq_true_eq]
  rcases h with h | h
  · rcases key c.re h with h' | h'
    · exact Or.inl (Or.inl (Or.inl h'))
    · exact Or.inl (Or.inl (Or.inr h'))
  · rcases key c.im h with h' | h'
    · exact Or.inl (Or.inr h')
    · exact Or.inr h'

/-- Put the count on the first panel's contribution. -/
def withCount (k : ℕ) (N : ℕ) : List Panel → List Panel
  | [] => []
  | p :: ps => { p with contribution := ⟨N * sc k, N * sc k, 0, 0⟩ } :: ps

def zeroContribution (ps : List Panel) : Prop := ∀ p ∈ ps, p.contribution = ⟨0, 0, 0, 0⟩

theorem sumPanels_zero {ps : List Panel} (h : zeroContribution ps) :
    sumPanels ps = ⟨0, 0, 0, 0⟩ := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [sumPanels]
    rw [h p (by simp), ih (fun q hq => h q (List.mem_cons_of_mem _ hq))]
    rfl

theorem withCount_isolates {k N : ℕ} {p : Panel} {ps : List Panel} (h : zeroContribution ps) :
    isolatesAt k (sumPanels (withCount k N (p :: ps))) N := by
  simp only [withCount, sumPanels]
  rw [sumPanels_zero h]
  have s := sc_pos k
  simp only [Box.add, add_zero]
  refine ⟨by nlinarith, le_refl _, le_refl _, by nlinarith, le_refl _, le_refl _⟩

theorem withCount_length (k N : ℕ) (ps : List Panel) : (withCount k N ps).length = ps.length := by
  cases ps <;> rfl


theorem withCount_mem {k N : ℕ} {ps : List Panel} {q : Panel} (hq : q ∈ withCount k N ps) :
    ∃ p ∈ ps, q.value = p.value ∧ q.derivative = p.derivative := by
  cases ps with
  | nil => simp [withCount] at hq
  | cons p ps =>
    simp only [withCount, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact ⟨p, by simp, rfl, rfl⟩
    · exact ⟨q, List.mem_cons_of_mem _ hq, rfl, rfl⟩

theorem sumQBound_withCount (k N : ℕ) (π₀ : Span) (ps : List Panel) (fs : List Flow) :
    sumQBound k π₀ ((withCount k N ps).zip fs) = sumQBound k π₀ (ps.zip fs) := by
  cases ps with
  | nil => rfl
  | cons p ps =>
    cases fs with
    | nil => rfl
    | cons f fs => simp [withCount, sumQBound, qBound]

theorem forall₂_withCount {k N : ℕ} {R : Panel → Segment → Prop}
    (hR : ∀ p q g, p.value = q.value → p.derivative = q.derivative → R p g → R q g)
    {ps : List Panel} {gs : List Segment} (h : List.Forall₂ R ps gs) :
    List.Forall₂ R (withCount k N ps) gs := by
  cases h with
  | nil => exact List.Forall₂.nil
  | @cons p g ps gs hd tl => exact List.Forall₂.cons (hR p _ g rfl rfl hd) tl

end Topimatic.ScaledPieces
