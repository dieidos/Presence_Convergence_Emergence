import Proof.«6_The_C_cycle».«64_Collective_reception».A10_06_ClosedVerdict
import Proof.«6_The_C_cycle».«64_Collective_reception».A10_14_RequestCalendar

open Topimatic Topimatic.PointOne

namespace Topimatic.CalendarZero

/-- The exact sum at one rational center, keeping repeated terms in the input. -/
def coeffQ (r : RationalRequest) (q : ℚ) : ℚ :=
  ∑ j : Fin r.1, if r.2.1 j = q then r.2.2 j else 0

theorem coe_coeffQ (r : RationalRequest) (q : ℚ) :
    (coeffQ r q : ℝ) = r.coeff (q : ℝ) := by
  classical
  unfold coeffQ RationalRequest.coeff
  push_cast
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> simp_all

/-- Cancellation at every input center gives a zero translate for every width. -/
theorem transl_of_cancel (r : RationalRequest)
    (cancel : ∀ j : Fin r.1, coeffQ r (r.2.1 j) = 0) (S : ℝ) (z : ℂ) :
    transl S r.centres r.coeff z = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro c hc
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hc
  rw [← coe_coeffQ, cancel]
  simp

/-- All stages of the exact closed verdict, for any spectrum satisfying its hypotheses. -/
theorem undecided_of_cancel {ι : Type*} (Z : Spectrum ι) (r : RationalRequest)
    (cancel : ∀ j : Fin r.1, coeffQ r (r.2.1 j) = 0) {S : ℝ} (hS : 0 < S) (m : ℕ) :
    verdictC S r.centres r.coeff m = .undecided := by
  apply zeroC_stays_undecided Z hS
  simp [Q, transl_of_cancel r cancel]

def repeated : RationalRequest :=
  ⟨2, fun _ => (-2/3 : ℚ), fun j => if j = 0 then (1/5 : ℚ) else -(1/5 : ℚ)⟩

theorem repeated_cancels : ∀ j : Fin repeated.1, coeffQ repeated (repeated.2.1 j) = 0 := by
  intro j
  change (∑ i : Fin 2, if (-2/3 : ℚ) = -2/3 then
    (if i = 0 then (1/5 : ℚ) else -(1/5 : ℚ)) else 0) = 0
  simp [Fin.sum_univ_two]

def repeatedCode : ℕ := Encodable.encode (repeated, (3 : ℕ))

theorem native_repeated :
    RequestCalendar.requestAt repeatedCode = some (repeated, 3) := Encodable.encodek _

theorem repeated_rank_three {S : ℝ} (hS : 0 < S) :
    verdictC S repeated.centres repeated.coeff 3 = .undecided :=
  undecided_of_cancel ZetaSpectrum.spectrum repeated repeated_cancels hS 3

#eval repeatedCode
#print axioms Topimatic.CalendarZero.repeated_rank_three
#print axioms Topimatic.CalendarZero.undecided_of_cancel

end Topimatic.CalendarZero
