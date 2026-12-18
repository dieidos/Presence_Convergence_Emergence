import Mathlib.Data.Nat.Pairing
import Proof.«6_The_C_cycle».«64_Collective_reception».A10_06_ClosedVerdict
import Proof.«8_AF».AF_04_ExternalClosure

/-! Effective interleaving of finite attempts. A single step and the local checker
must terminate. A machine as a whole may diverge. Its input can encode a request,
a candidate producer and its parameters; the outer fuel indexes its computation. -/

namespace Topimatic.FairSearch

variable {State Act Result : Type*}

/-- Left means a new state, right an emitted receipt. -/
def runFuel (step : State → Sum State Act) : ℕ → State → Option Act
  | 0, _ => none
  | fuel+1, state => match step state with
    | .inl next => runFuel step fuel next
    | .inr act => some act

/-- One total visit, retaining the job identity even if two jobs yield the same result.
An undecided or rejected candidate yields none. -/
def visit (attempt : ℕ → ℕ → Option Act) (check : ℕ → Act → Option Result)
    (s : ℕ) : Option (ℕ × Result) :=
  let (job,fuel) := Nat.unpair s
  match attempt job fuel with
  | none => none
  | some act => (check job act).map fun result => (job,result)

theorem at_pair (attempt : ℕ → ℕ → Option Act) (check : ℕ → Act → Option Result)
    (job fuel : ℕ) (result : Result) :
    visit attempt check (Nat.pair job fuel) = some (job,result) ↔
      ∃ act, attempt job fuel = some act ∧ check job act = some result := by
  simp only [visit, Nat.unpair_pair]
  cases ha : attempt job fuel with
  | none => simp
  | some act => cases hc : check job act <;> simp [hc]

/-- Pointwise rather than first-witness completeness; earlier successful jobs
and permanently undispatched receipts from other jobs do not suppress this one. -/
theorem discovery (attempt : ℕ → ℕ → Option Act) (check : ℕ → Act → Option Result)
    (job : ℕ) (result : Result) :
    (∃ s, visit attempt check s = some (job,result)) ↔
      ∃ fuel act, attempt job fuel = some act ∧ check job act = some result := by
  constructor
  · rintro ⟨s, hs⟩
    generalize coords : Nat.unpair s = p at *
    obtain ⟨j,fuel⟩ := p
    have pair := Nat.pair_eq_of_unpair_eq coords
    rw [← pair] at hs
    simp only [visit, Nat.unpair_pair] at hs
    cases h : attempt j fuel with
    | none => simp [h] at hs
    | some act =>
      cases g : check j act with
      | none => simp [h,g] at hs
      | some r =>
        simp [h,g] at hs
        obtain ⟨rfl,rfl⟩ := hs
        exact ⟨fuel,act,h,g⟩
  · rintro ⟨fuel,act,ha,hc⟩
    exact ⟨Nat.pair job fuel, (at_pair attempt check job fuel result).mpr ⟨act,ha,hc⟩⟩

open PointOne

/-- Localization of the numerical coverage assumption.  To certify a strict
exclusion, only three one-sided approximations have to improve together.
No assumption on convergence at endpoint equalities appears. -/
theorem separates_exclusion (k q r : ℝ) (gate : 0 < k) (gap : q < -r)
    (kLo qHi rHi : ℕ → ℝ)
    (arbitrarily_close : ∀ ε : ℝ, 0 < ε → ∃ b,
      k-ε ≤ kLo b ∧ qHi b ≤ q+ε ∧ rHi b ≤ r+ε) :
    ∃ b, 0 < kLo b ∧ qHi b < -rHi b := by
  let ε := min (k/2) (-(q+r)/4)
  have pos : 0 < ε := lt_min (by linarith) (by linarith)
  obtain ⟨b,hk,hq,hr⟩ := arbitrarily_close ε pos
  have smallK : ε ≤ k/2 := min_le_left _ _
  have smallGap : ε ≤ -(q+r)/4 := min_le_right _ _
  exact ⟨b,by linarith,by linarith⟩

/-- Only genuine *exclusions* need a finite receipt. The local procedures may
remain unresolved on other jobs. The coverage hypothesis is independent of
the search order; A10_06 supplies the existing equivalence with RH. -/
theorem rh_iff_never_emits_exclusion (S : ℝ) (hS : 0 < S)
    (attempt : ℕ → ℕ → Option Act) (check : ℕ → Act → Option Unit)
    (sound : ∀ j a, check j a = some () → ∃ r m,
      requestAt j = some (r,m) ∧ verdictC S r.centres r.coeff m = .negative)
    (covers : ∀ j (r : RationalRequest) m, requestAt j = some (r,m) →
      verdictC S r.centres r.coeff m = .negative →
      ∃ b a, attempt j b = some a ∧ check j a = some ()) :
    RiemannHypothesis ↔ ∀ s j, visit attempt check s ≠ some (j,()) := by
  rw [rh_iff_no_scheduled_negativeVerdict S hS]
  constructor
  · rintro never s j found
    obtain ⟨_,a,_,ok⟩ := (discovery attempt check j ()).mp ⟨s,found⟩
    obtain ⟨r,m,hj,hv⟩ := sound j a ok
    exact never j r m hj hv
  · intro never j r m hj hv
    obtain ⟨s,found⟩ := (discovery attempt check j ()).mpr (covers j r m hj hv)
    exact never s j found

/-- At a prescribed occurrence the jobs can be different local producers.
The scheduler provides no proof of the premise that every occurrence admits
a receipt; this is precisely the remaining mathematical requirement. -/
theorem rh_of_local_coverage {ι : Type*} [DecidableEq ι] (Z : Spectrum ι)
    (attempt : ι → ℕ → ℕ → Option Act) (receive : ι → Act → Option (Finset ι))
    (sound : ∀ i a G, receive i a = some G →
      i ∈ G ∧ TopimaticsClosure.Blessed (MirrorTate.mirrorInv Z) G)
    (covers : ∀ i, ∃ j b a G, attempt i j b = some a ∧ receive i a = some G) :
    RiemannHypothesis := by
  apply TopimaticsClosure.rh_of_total_engine_replay Z
    (fun i s => attempt i (Nat.unpair s).1 (Nat.unpair s).2) receive sound
  intro i
  obtain ⟨j,b,a,G,ha,hg⟩ := covers i
  exact ⟨Nat.pair j b,a,G,by simpa using ha,hg⟩

/-- Job 0 diverges; job 1 counts down from 3, then emits 17. -/
private def exampleAttempt (job fuel : ℕ) : Option ℕ :=
  runFuel (fun n => if job = 0 then Sum.inl n else
    if n = 0 then Sum.inr 17 else Sum.inl (n-1)) fuel 3

example : visit exampleAttempt (fun _ => some) (Nat.pair 1 4) = some (1,17) := by
  simp only [visit,Nat.unpair_pair]
  rfl
example : visit exampleAttempt (fun _ => some) (Nat.pair 0 100) = none := by
  simp only [visit,Nat.unpair_pair]
  rfl

#print axioms discovery
#print axioms separates_exclusion
#print axioms rh_iff_never_emits_exclusion
#print axioms rh_of_local_coverage

end Topimatic.FairSearch
