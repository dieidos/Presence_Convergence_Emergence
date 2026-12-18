/- Principal attachment: T7; location: Proof.
Used by the 33 anchors: A10, T10, T2. -/
import Mathlib.Tactic

/-! A small exact interface for the practice. Rational checks are executable.
Soundness for a real smoothed density requires a proved enclosure; this module does NOT
formalize Arb, the engine, or the computation of zeta enclosures. -/
namespace Topimatic.PracticeBridge

structure Bounds where
  lo : ℚ
  hi : ℚ
  deriving Repr

def Encloses (b : Bounds) (q : ℝ) : Prop := (b.lo : ℝ) ≤ q ∧ q ≤ (b.hi : ℝ)
def positiveCheck (b : Bounds) : Bool := decide (b.lo ≤ b.hi ∧ 0 < b.lo)
def negativeCheck (b : Bounds) : Bool := decide (b.lo ≤ b.hi ∧ b.hi < 0)

inductive Verdict where
  | positive | negative | undecided | invalid
  deriving Repr, DecidableEq

def verdict (b : Bounds) : Verdict :=
  if b.lo > b.hi then .invalid
  else if positiveCheck b then .positive
  else if negativeCheck b then .negative
  else .undecided

theorem positive_sound (b : Bounds) (q : ℝ)
    (he : Encloses b q) (hc : positiveCheck b = true) : 0 < q := by
  have hp : b.lo ≤ b.hi ∧ 0 < b.lo := of_decide_eq_true hc
  have hl : (0 : ℝ) < (b.lo : ℝ) := by exact_mod_cast hp.2
  exact lt_of_lt_of_le hl he.1


theorem positive_verdict_sound (b : Bounds) (q : ℝ)
    (he : Encloses b q) (hv : verdict b = .positive) : 0 < q := by
  apply positive_sound b q he
  unfold verdict at hv
  split_ifs at hv; simp_all


def Refines (fine coarse : Bounds) : Prop :=
  coarse.lo ≤ fine.lo ∧ fine.hi ≤ coarse.hi

theorem positive_survives_refinement (fine coarse : Bounds)
    (hr : Refines fine coarse) (hv : fine.lo ≤ fine.hi)
    (hc : positiveCheck coarse = true) : positiveCheck fine = true := by
  apply decide_eq_true
  have hp : coarse.lo ≤ coarse.hi ∧ 0 < coarse.lo := of_decide_eq_true hc
  exact ⟨hv, lt_of_lt_of_le hp.2 hr.1⟩


-- Kernel-checked rational examples; no native_decide or external oracle.
example : verdict ⟨26624/10000, 26625/10000⟩ = .positive := by norm_num [verdict, positiveCheck, negativeCheck]
example : verdict ⟨-9/10^13, -8/10^13⟩ = .negative := by norm_num [verdict, positiveCheck, negativeCheck]
example : verdict ⟨-1/10^12, 1/10^12⟩ = .undecided := by norm_num [verdict, positiveCheck, negativeCheck]
example : verdict ⟨1, -1⟩ = .invalid := by norm_num [verdict, positiveCheck, negativeCheck]

end Topimatic.PracticeBridge

