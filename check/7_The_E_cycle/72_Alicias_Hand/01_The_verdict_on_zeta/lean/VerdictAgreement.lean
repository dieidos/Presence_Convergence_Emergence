import Proof.«6_The_C_cycle».«64_Collective_reception».A10_06_ClosedVerdict

/-! A finite comparison of enclosures for the centre and radius used at the input
rank. A successful comparison certifies the verdict for that rank, including
`some .undecided`. An inconclusive comparison returns `none`. -/

namespace Topimatic.CalendarVerdict

open PointOne

noncomputable abbrev centerAt (S : ℝ) (r : RationalRequest) (m : ℕ) : ℝ :=
  QCalc S r.centres r.coeff (m + 8 + 1) m (S * ((m : ℝ) + 1)) ((m + 1) ^ 5)

noncomputable abbrev radiusAt (S : ℝ) (r : RationalRequest) (m : ℕ) : ℝ :=
  closedQRadius S r.centres r.coeff (m + 8) m (S * ((m : ℝ) + 1)) ((m + 1) ^ 5)

theorem inactive {S : ℝ} (r : RationalRequest) (m : ℕ) (hk : kappaN (m + 8) S ≤ 0) :
    verdictC S r.centres r.coeff m = .undecided := by
  simp [verdictC, not_lt.mpr hk]

private theorem closed_partition (A R : ℝ) (nonneg : 0 ≤ R) :
    (verdict A R = .positive ↔ R < A) ∧ (verdict A R = .negative ↔ A < -R) ∧
      (verdict A R = .undecided ↔ -R ≤ A ∧ A ≤ R) := by
  by_cases hi : R < A
  · have noLow : ¬ A < -R := by linarith
    simp [verdict, hi, noLow, not_le.mpr hi]
  · by_cases lo : A < -R
    · simp [verdict, hi, lo, not_le.mpr lo]
    · simp [verdict, hi, lo, le_of_not_gt hi, le_of_not_gt lo]

/-- Exact three-way partition once the gate opens, including its two closed endpoints. -/
theorem active {S : ℝ} (hS : 0 < S) (r : RationalRequest) (m : ℕ)
    (hk : 0 < kappaN (m + 8) S) :
    let A := centerAt S r m
    let R := radiusAt S r m
    let v := verdictC S r.centres r.coeff m
    (v = .positive ↔ R < A) ∧ (v = .negative ↔ A < -R) ∧
      (v = .undecided ↔ -R ≤ A ∧ A ≤ R) := by
  dsimp only
  have nonneg : 0 ≤ radiusAt S r m :=
    (abs_nonneg _).trans (ball_closed_sched ZetaSpectrum.spectrum hS r.centres r.coeff hk)
  unfold verdictC
  rw [if_pos hk]
  exact closed_partition (centerAt S r m) (radiusAt S r m) nonneg

/-- An exact endpoint equality is already enough, even when the gate is closed. -/
theorem endpoint {S : ℝ} (hS : 0 < S) (r : RationalRequest) (m : ℕ)
    (equal : centerAt S r m = radiusAt S r m ∨ centerAt S r m = -radiusAt S r m) :
    verdictC S r.centres r.coeff m = .undecided := by
  by_cases hk : 0 < kappaN (m + 8) S
  · apply (active hS r m hk).2.2.mpr
    have nonneg : 0 ≤ radiusAt S r m :=
      (abs_nonneg _).trans (ball_closed_sched ZetaSpectrum.spectrum hS r.centres r.coeff hk)
    rcases equal with h | h <;> constructor <;> linarith
  · exact inactive r m (le_of_not_gt hk)

/-- The zero test can use exact rational aggregation as in `ZeroVerdictAgreement`.
It applies to empty input, zero singletons and repeated cancellations alike. -/
theorem zero_ball (S : ℝ) (r : RationalRequest) (m : ℕ)
    (zero : ∀ c ∈ r.centres, r.coeff c = 0) :
    centerAt S r m = 0 ∧ radiusAt S r m = 0 ∧
      verdictC S r.centres r.coeff m = .undecided := by
  classical
  have hA : centerAt S r m = 0 := Finset.sum_eq_zero fun c hc =>
    Finset.sum_eq_zero fun c' _ => by simp [zero c hc]
  have hW : massW S r.centres r.coeff = 0 := Finset.sum_eq_zero fun c hc =>
    Finset.sum_eq_zero fun c' _ => by simp [zero c hc]
  have hR : radiusAt S r m = 0 := by simp [radiusAt, closedQRadius, hW]
  refine ⟨hA, hR, ?_⟩
  change (if 0 < kappaN (m + 8) S then verdict (centerAt S r m) (radiusAt S r m)
    else .undecided) = _
  simp [hA, hR, verdict]

/-- Exact rational endpoints permit both strict tests and closed-band inclusion. -/
structure Bounds where
  lo : ℚ
  hi : ℚ

def Bounds.encloses (b : Bounds) (x : ℝ) : Prop := (b.lo : ℝ) ≤ x ∧ x ≤ (b.hi : ℝ)

def classify (k a r : Bounds) : Option Verdict :=
  if k.hi ≤ 0 then some .undecided
  else if 0 < k.lo ∧ r.hi < a.lo then some .positive
  else if 0 < k.lo ∧ a.hi < -r.hi then some .negative
  else if -r.lo ≤ a.lo ∧ a.hi ≤ r.lo then some .undecided
  else none

/-- Certification requires true enclosures for the scheduled quantities, wherever
the endpoints came from. Inputs may have any length; zero-sum centres still occur
in the genuine `centreBound` inside `radiusAt`. -/
theorem classify_sound {S : ℝ} (hS : 0 < S) (req : RationalRequest) (m : ℕ)
    (k a r : Bounds) (hk : k.encloses (kappaN (m + 8) S))
    (ha : a.encloses (centerAt S req m)) (hr : r.encloses (radiusAt S req m))
    {v : Verdict} (decided : classify k a r = some v) :
    verdictC S req.centres req.coeff m = v := by
  unfold classify at decided
  split_ifs at decided with off pos neg band
  · cases decided
    exact inactive req m (hk.2.trans (by exact_mod_cast off))
  · cases decided
    have gate := lt_of_lt_of_le (show (0 : ℝ) < k.lo by exact_mod_cast pos.1) hk.1
    apply (active hS req m gate).1.mpr
    exact hr.2.trans_lt ((show (r.hi : ℝ) < a.lo by exact_mod_cast pos.2).trans_le ha.1)
  · cases decided
    have gate := lt_of_lt_of_le (show (0 : ℝ) < k.lo by exact_mod_cast neg.1) hk.1
    apply (active hS req m gate).2.1.mpr
    exact ha.2.trans_lt ((show (a.hi : ℝ) < -(r.hi : ℝ) by exact_mod_cast neg.2).trans_le
      (neg_le_neg hr.2))
  · cases decided
    by_cases gate : 0 < kappaN (m + 8) S
    · apply (active hS req m gate).2.2.mpr
      exact ⟨(neg_le_neg hr.1).trans ((show -(r.lo : ℝ) ≤ a.lo by exact_mod_cast band.1).trans ha.1),
        ha.2.trans ((show (a.hi : ℝ) ≤ r.lo by exact_mod_cast band.2).trans hr.1)⟩
    · exact inactive req m (le_of_not_gt gate)

open Filter Topology

/-- Honest enclosures along a refinement: both rational endpoints converge to the enclosed real. -/
structure Bounds.Refines {I : Type*} (b : I → Bounds) (l : Filter I) (x : ℝ) : Prop where
  honest : ∀ᶠ j in l, (b j).encloses x
  lower : Tendsto (fun j => ((b j).lo : ℝ)) l (𝓝 x)
  upper : Tendsto (fun j => ((b j).hi : ℝ)) l (𝓝 x)

private theorem classify_ne_none_of_test (k a r : Bounds)
    (hit : k.hi ≤ 0 ∨ (0 < k.lo ∧ r.hi < a.lo) ∨
      (0 < k.lo ∧ a.hi < -r.hi) ∨ (-r.lo ≤ a.lo ∧ a.hi ≤ r.lo)) :
    classify k a r ≠ none := by
  unfold classify
  split_ifs <;> simp_all

/-- At this fixed width and rank, honest refining bounds eventually recover the exact verdict
when the gate is strictly closed, or strictly open with the centre away from both endpoints. -/
theorem classify_eventually_eq_verdictC {I : Type*} {l : Filter I} {S : ℝ} (hS : 0 < S)
    (req : RationalRequest) (m : ℕ) (k a r : I → Bounds)
    (hk : Bounds.Refines k l (kappaN (m + 8) S))
    (ha : Bounds.Refines a l (centerAt S req m)) (hr : Bounds.Refines r l (radiusAt S req m))
    (separated : kappaN (m + 8) S < 0 ∨ (0 < kappaN (m + 8) S ∧
      centerAt S req m ≠ radiusAt S req m ∧ centerAt S req m ≠ -radiusAt S req m)) :
    ∀ᶠ j in l, classify (k j) (a j) (r j) = some (verdictC S req.centres req.coeff m) := by
  have decided : ∀ᶠ j in l, classify (k j) (a j) (r j) ≠ none := by
    rcases separated with off | ⟨gate, upper_ne, lower_ne⟩
    · filter_upwards [hk.upper.eventually_le_const off] with j h
      exact classify_ne_none_of_test _ _ _ (Or.inl (by exact_mod_cast h))
    · have gate_open : ∀ᶠ j in l, 0 < (k j).lo := by
        filter_upwards [hk.lower.eventually_const_lt gate] with j h
        exact_mod_cast h
      rcases lt_or_gt_of_ne upper_ne with below | above
      · rcases lt_or_gt_of_ne lower_ne with neg | inside
        · filter_upwards [gate_open, ha.upper.eventually_lt hr.upper.neg neg] with j hg h
          exact classify_ne_none_of_test _ _ _ (Or.inr (Or.inr (Or.inl ⟨hg, by exact_mod_cast h⟩)))
        · filter_upwards [hr.lower.neg.eventually_lt ha.lower inside, ha.upper.eventually_lt hr.lower below]
            with j left right
          exact classify_ne_none_of_test _ _ _
            (Or.inr (Or.inr (Or.inr ⟨by exact_mod_cast left.le, by exact_mod_cast right.le⟩)))
      · filter_upwards [gate_open, hr.upper.eventually_lt ha.lower above] with j hg h
        exact classify_ne_none_of_test _ _ _ (Or.inr (Or.inl ⟨hg, by exact_mod_cast h⟩))
  filter_upwards [decided, hk.honest, ha.honest, hr.honest] with j h hκ hA hR
  cases result : classify (k j) (a j) (r j) with
  | none => exact False.elim (h result)
  | some v => exact congrArg some (classify_sound hS req m _ _ _ hκ hA hR result).symm

#print axioms classify_eventually_eq_verdictC

/-- Enclosing the same endpoint from one side can stay inconclusive at every
positive tolerance. Convergence of such enclosures alone cannot certify equality. -/
theorem endpoint_can_stay_pending (ε : ℚ) (hε : 0 < ε) :
    classify ⟨1, 1⟩ ⟨1, 1 + ε⟩ ⟨1, 1⟩ = none := by
  have h : ¬ (1 + ε ≤ 1) := by linarith
  have h' : ¬ (1 + ε < -1) := by linarith
  norm_num [classify, h, h', hε]

example : classify ⟨1, 2⟩ ⟨1, 1⟩ ⟨1, 1⟩ = some .undecided := by decide
example : classify ⟨1, 2⟩ ⟨1, 2⟩ ⟨1, 1⟩ = none := by decide
example : classify ⟨-1, 1⟩ ⟨-1, 1⟩ ⟨1, 2⟩ = some .undecided := by decide
example : classify ⟨1, 2⟩ ⟨2, 3⟩ ⟨1, 1⟩ = some .positive := by decide
example : classify ⟨1, 2⟩ ⟨-3, -2⟩ ⟨1, 1⟩ = some .negative := by decide

#print axioms active
#print axioms zero_ball
#print axioms classify_sound

end Topimatic.CalendarVerdict
