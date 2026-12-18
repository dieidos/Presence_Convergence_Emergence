import Proof.«6_The_C_cycle».«64_Collective_reception».A10_06_ClosedVerdict
import Proof.«6_The_C_cycle».«64_Collective_reception».A10_14_RequestCalendar

namespace Topimatic.CalendarAudit

/-- Agreement at every ordinal, including a code which has no associated request. -/
theorem native_eq_spec (s : ℕ) :
    RequestCalendar.requestAt s = PointOne.requestAt s := rfl

/-- The JSON value handed to stdout is constructed from the formal entry at the same ordinal. -/
theorem response_eq_spec (s : ℕ) :
    RequestCalendar.response s = RequestCalendar.replyFor s (PointOne.requestAt s) := rfl

/-- The rank is the requested precision. The ordinal is the index consumed by the process. -/
theorem native_visits (r : PointOne.RationalRequest) (m : ℕ) :
    RequestCalendar.requestAt (Encodable.encode (r, m)) = some (r, m) :=
  Encodable.encodek _

/-- From any saved ordinal the remaining calendar still reaches arbitrarily high
precision for any prescribed rational family, including one seen before the save. -/
theorem fair_after_resume (start : ℕ) (r : PointOne.RationalRequest) (minimum : ℕ) :
    ∃ (s m : ℕ), start ≤ s ∧ minimum ≤ m ∧ RequestCalendar.requestAt s = some (r, m) := by
  let m := max start minimum
  have bound : m ≤ Encodable.encode (r, m) := by
    simpa only [Encodable.encode_prod_val, Encodable.encode_nat] using Nat.right_le_pair (Encodable.encode r) m
  exact ⟨Encodable.encode (r, m), m, (le_max_left _ _).trans bound, le_max_right _ _, native_visits r m⟩

/-- Exhaustive scanning from zero eventually visits every request at every precision.
The statement on the sign is about the mathematical verdict used in A10_06. -/
theorem rh_iff_no_scheduled_negativeVerdict (S : ℝ) (hS : 0 < S) :
    RiemannHypothesis ↔ ∀ (s : ℕ) (r : PointOne.RationalRequest) (m : ℕ),
      RequestCalendar.requestAt s = some (r, m) →
        PointOne.verdictC S r.centres r.coeff m ≠ .negative :=
  PointOne.rh_iff_no_scheduled_negativeVerdict S hS

/-- A contiguous traversal resumed at any ordinal retains the same ideal sign criterion. -/
theorem rh_iff_no_negativeVerdict_after_resume (start : ℕ) (S : ℝ) (hS : 0 < S) :
    RiemannHypothesis ↔ ∀ (offset : ℕ) (r : PointOne.RationalRequest) (m : ℕ),
      RequestCalendar.requestAt (start + offset) = some (r, m) →
        PointOne.verdictC S r.centres r.coeff m ≠ .negative := by
  apply PointOne.rh_iff_no_fair_negativeVerdict S hS (fun offset => RequestCalendar.requestAt (start + offset))
  intro r minimum
  obtain ⟨s, m, hs, hm, visit⟩ := fair_after_resume start r minimum
  exact ⟨s - start, m, hm, by simpa [Nat.add_sub_of_le hs] using visit⟩

#print axioms native_eq_spec
#print axioms response_eq_spec
#print axioms native_visits
#print axioms fair_after_resume
#print axioms rh_iff_no_scheduled_negativeVerdict
#print axioms rh_iff_no_negativeVerdict_after_resume

end Topimatic.CalendarAudit
