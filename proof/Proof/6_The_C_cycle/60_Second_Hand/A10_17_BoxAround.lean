/- Second Hand (cycle C, reception); edge served: A10.
Principal attachment: A10; location: Proof.
The dyadic box around a complex number `c` with radius `η` at scale `2^k`: it holds every
point within `η` of `c` in each coordinate, its spans have width at most `2η + 2/2^k` and
magnitude at most `‖c‖ + η + 1/2^k`, and, when `‖c‖ ≥ m` with `η, 1/2^k ≤ m/8`, it excludes
zero and its squared modulus is at least `(m/4)²`. Not imported by the path. -/
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_15_ScaledPieces
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_16_SpanWidth

noncomputable section

namespace Topimatic.ScaledPieces
open Complex AliciaContourPiece

def boxAround (k : ℕ) (c : ℂ) (η : ℝ) : Box :=
  ⟨⌊(sc k : ℝ) * (c.re - η)⌋, ⌈(sc k : ℝ) * (c.re + η)⌉,
   ⌊(sc k : ℝ) * (c.im - η)⌋, ⌈(sc k : ℝ) * (c.im + η)⌉⟩

theorem sc_real_pos (k : ℕ) : (0 : ℝ) < sc k := by exact_mod_cast sc_pos k

theorem boxAround_contains {k : ℕ} {c z : ℂ} {η : ℝ} (hre : |z.re - c.re| ≤ η)
    (him : |z.im - c.im| ≤ η) : containsAt k (boxAround k c η) z := by
  have s := sc_real_pos k
  rw [abs_le] at hre him
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (Int.floor_le _).trans (mul_le_mul_of_nonneg_left (by linarith) s.le)
  · exact (mul_le_mul_of_nonneg_left (by linarith) s.le).trans (Int.le_ceil _)
  · exact (Int.floor_le _).trans (mul_le_mul_of_nonneg_left (by linarith) s.le)
  · exact (mul_le_mul_of_nonneg_left (by linarith) s.le).trans (Int.le_ceil _)

/-- The span of rationals `⌊2^k (x-η)⌋/2^k`, `⌈2^k (x+η)⌉/2^k`, seen in the reals. -/
theorem round_bounds (k : ℕ) (x η : ℝ) :
    x - η - 1 / sc k ≤ (((⌊(sc k : ℝ) * (x - η)⌋ : ℤ) : ℚ) / sc k : ℚ) ∧
    ((((⌊(sc k : ℝ) * (x - η)⌋ : ℤ) : ℚ) / sc k : ℚ) : ℝ) ≤ x - η ∧
    x + η ≤ (((⌈(sc k : ℝ) * (x + η)⌉ : ℤ) : ℚ) / sc k : ℚ) ∧
    ((((⌈(sc k : ℝ) * (x + η)⌉ : ℤ) : ℚ) / sc k : ℚ) : ℝ) ≤ x + η + 1 / sc k := by
  have s := sc_real_pos k
  push_cast
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ s, sub_mul, one_div_mul_cancel s.ne']
    have := Int.lt_floor_add_one ((sc k : ℝ) * (x - η))
    nlinarith
  · rw [div_le_iff₀ s]
    have := Int.floor_le ((sc k : ℝ) * (x - η))
    linarith
  · rw [le_div_iff₀ s]
    have := Int.le_ceil ((sc k : ℝ) * (x + η))
    linarith
  · rw [div_le_iff₀ s, add_mul, one_div_mul_cancel s.ne']
    have := Int.ceil_lt_add_one ((sc k : ℝ) * (x + η))
    nlinarith

/-- The two spans of a box read at scale `2^k`, around one real coordinate `x`. -/
structure SpanFacts (s : Span) (x η : ℝ) (k : ℕ) : Prop where
  lo_ge : x - η - 1 / sc k ≤ (s.lo : ℝ)
  lo_le : (s.lo : ℝ) ≤ x - η
  hi_ge : x + η ≤ (s.hi : ℝ)
  hi_le : (s.hi : ℝ) ≤ x + η + 1 / sc k

theorem reSpan_facts (k : ℕ) (c : ℂ) (η : ℝ) :
    SpanFacts (reSpan k (boxAround k c η)) c.re η k := by
  obtain ⟨a, b, d, e⟩ := round_bounds k c.re η
  exact ⟨a, b, d, e⟩

theorem imSpan_facts (k : ℕ) (c : ℂ) (η : ℝ) :
    SpanFacts (imSpan k (boxAround k c η)) c.im η k := by
  obtain ⟨a, b, d, e⟩ := round_bounds k c.im η
  exact ⟨a, b, d, e⟩

variable {s : Span} {x η : ℝ} {k : ℕ}

theorem SpanFacts.ordered (h : SpanFacts s x η k) (hη : 0 ≤ η) : s.Ordered := by
  have : (s.lo : ℝ) ≤ s.hi := by linarith [h.lo_le, h.hi_ge]
  exact_mod_cast this

theorem SpanFacts.width (h : SpanFacts s x η k) : (s.width : ℝ) ≤ 2 * η + 2 / sc k := by
  have e : ((s.width : ℚ) : ℝ) = (s.hi : ℝ) - s.lo := by simp [Span.width]
  rw [e]
  have : (2 : ℝ) / sc k = 1 / sc k + 1 / sc k := by ring
  linarith [h.lo_ge, h.hi_le]

theorem SpanFacts.mag (h : SpanFacts s x η k) (hη : 0 ≤ η) :
    (s.mag : ℝ) ≤ |x| + η + 1 / sc k := by
  have s0 : 0 ≤ 1 / (sc k : ℝ) := by have := sc_real_pos k; positivity
  have e : ((s.mag : ℚ) : ℝ) = max |(s.lo : ℝ)| |(s.hi : ℝ)| := by
    simp [Span.mag]
  rw [e]
  have hx := neg_abs_le x
  have hx' := le_abs_self x
  apply max_le <;> rw [abs_le] <;> constructor <;>
    linarith [h.lo_ge, h.lo_le, h.hi_ge, h.hi_le]

/-- A span all of whose points are at distance at least `r > 0` from zero has a square of
lower end at least `r²`. -/
theorem sq_lo_ge {s : Span} (ho : s.Ordered) {r : ℚ} (hr : 0 < r)
    (h : r ≤ s.lo ∨ s.hi ≤ -r) : r * r ≤ s.sq.lo := by
  have ho' : s.lo ≤ s.hi := ho
  show r * r ≤ max 0 (s.mul s).lo
  refine le_trans ?_ (le_max_right _ _)
  show r * r ≤ min (min (s.lo*s.lo) (s.hi*s.lo)) (min (s.lo*s.hi) (s.hi*s.hi))
  rcases h with h | h
  · have l0 : 0 < s.lo := lt_of_lt_of_le hr h
    refine le_min (le_min ?_ ?_) (le_min ?_ ?_) <;> nlinarith
  · have h0 : s.hi < 0 := by linarith
    refine le_min (le_min ?_ ?_) (le_min ?_ ?_) <;> nlinarith

end Topimatic.ScaledPieces
