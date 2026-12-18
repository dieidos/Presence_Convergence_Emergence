/- Principal attachment: A12; location: Proof.
Used by the 33 anchors: none; support of A12, imported by its link A12_15_Link (not a proved step of the path).
The rational budget of the signed block LDLᵀ elimination (`budget_positive`, `finite_smoothedDensity_positive`), the prime cut and
its closed tail bound (`prime_cut_error`, `prime_tail_le_bound`). -/
import Proof.«6_The_C_cycle».«64_Collective_reception».A12_01_ArithmeticDefect
import Proof.«2_Emergence».T16_13_RootCertificates
import Proof.«6_The_C_cycle».«64_Collective_reception».A12_12_SchurMirrorIdentity
import Proof.«5_The_P_cycle».«53_Returning_readings».T07_24_VerdictSoundness
import Proof.«5_The_P_cycle».«51_Barrier_for_upper_bounds».T04_01_PropositionN

noncomputable section
namespace Topimatic.SignedGluingCases
def ell : ℝ := (260697655405 / 144115188075855872 : ℝ)
def coupling : ℝ := (0 / 1 : ℝ)
def err : ℝ := (5059920903 / 309485009821345068724781056 : ℝ)
theorem budget_positive : 0 < ell-coupling-2*err := by
  norm_num [ell, coupling, err]
theorem finite_smoothedDensity_positive (a b d : ℝ)
    (ha : ell-err ≤ a) (hd : ell-err ≤ d) (hb : |b| ≤ coupling+err) :
    ∀ x y : ℝ, x ≠ 0 ∨ y ≠ 0 → 0 < a*x^2+2*b*x*y+d*y^2 := by
  exact SignedGluing.positive_of_signed_budget a b d ell coupling err ha hd hb budget_positive

/-! The prime cut at `n ≤ N`: `prime_cut_error` bounds the gap between the prime sum and its cut by
the tail, and `prime_tail_le_bound` bounds the tail in closed form. -/
open MeasureTheory

def primeCut (S c : ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range (N+1), primeTerm S c n

def primeTail (S : ℝ) (N : ℕ) : ℝ :=
  ∑' n : ℕ, primeTerm S 0 (n+(N+1))

/-- The exact coefficient cutoff used by the numerical prover, with both signs retained. -/
theorem prime_cut_error {S : ℝ} (hS : 0 < S) (c : ℝ) (N : ℕ) :
    |primeSum S c-primeCut S c N| ≤ primeTail S N := by
  have hs := (summable_primeTerm hS c).sum_add_tsum_nat_add (N+1)
  have ht := (summable_nat_add_iff (N+1)).2 (summable_primeTerm hS c)
  have hb := (summable_nat_add_iff (N+1)).2 (summable_primeTerm_zero hS)
  have he : primeSum S c-primeCut S c N = ∑' n : ℕ, primeTerm S c (n+(N+1)) := by
    unfold primeSum primeCut
    linarith
  rw [he]
  exact (norm_tsum_le_tsum_norm ht.norm).trans
    (ht.norm.tsum_le_tsum (fun n => by
      rw [Real.norm_eq_abs]; exact abs_primeTerm_le S c _) hb)

def primeTailBound (S : ℝ) (N : ℕ) : ℝ :=
  -(Chebyshev.psi N) * EmergenceAlign.fX N S +
    EmergenceAlign.thetaXe N * (N * EmergenceAlign.fX N S + EmergenceAlign.tailI N S)

/-- The already-proved Bbar majorant supplies an unconditional closed tail.
No assumed remainder bound and no positivity of the zeta form enter here. -/
theorem prime_tail_le_bound {S : ℝ} (hS : 0 < S) {N : ℕ} (hN : 8 ≤ N) :
    primeTail S N ≤ primeTailBound S N := by
  have hs := (summable_primeTerm_zero hS).sum_add_tsum_nat_add (N+1)
  have hb := EmergenceAlign.primeB_le_Bbar_thetaX hS hN
  unfold primeB EmergenceAlign.Bbar at hb
  unfold primeTail primeTailBound
  linarith

/-! An interval lemma: for `x ∈ [a, b]`, `x · y` lies between `min(a·y, b·y)` and `max(a·y, b·y)`. -/
open PracticeBridge


end Topimatic.SignedGluingCases

