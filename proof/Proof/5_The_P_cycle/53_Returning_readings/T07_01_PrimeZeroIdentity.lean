/- Principal attachment: T7; location: Proof.
Used by the 33 anchors: A8, T1, T7. -/
import Proof.«9_Conclusion».A08_02_Signature
import Proof.«4_Entry_before_P».«42_Density_and_rigidity».T03_01_OneWidthDensity
import Proof.«7_The_E_cycle».«71_Presence».A07_02_GlobalCount
import Proof.«9_Conclusion».A08_01_TheoremS

/-!
# `Ĥ⁰` by the primes: what can be computed, and what cannot

Written for T13 (Presence), on the author's request (“Yes, write it”); a module of the `Proof` library. No `sorry`, no `axiom`.

`AF_10_Mirror.lean` (`tate_H0_card`) proves `|Ĥ⁰(C₂; ℤ^X)| = 2^p`, `p` the number of fixed points of the mirror. This
file supplies the two other ends.

* **The finite model.** `fixed_card_sCj`: the mirror `sCj` fixes exactly the `p` real points.
  `fixed_eq_count_minus_index`: `p = N − 2·ind₋(W)`, with `N = p + 2r` the number of points and `W`
  the matrix of the translates (Theorem S). With T8's `tate_H0_card`, `|Ĥ⁰| = 2^(N − 2·ind₋ W)`.
* **The true spectrum, by the primes.**
  * `count_eq_round`: when the error of Theorem A is below `1/2`, the count `N_int` is the rounding
    of the trace.
  * `count_by_primes`: that trace is computed by the primes, under `ExplicitFormula`.
  * `not_RH_of_negative_by_primes`: a negative smoothed density computed by the primes refutes RH.

**What this file does not give, and why.** On the true spectrum, `ind₋` of the matrix of a window
counts the pairs of all heights, not those of the window (`neg_index_le`); `Ĥ⁰` of a window is
therefore not computed by the primes without knowing the zeros outside. Only bounds are available.
-/

open Complex Topimatic Topimatic.PresenceLattice Topimatic.PresenceCount Topimatic.PresenceAlign

noncomputable section

namespace Topimatic.MirrorPrimes

/-! ## The finite model -/

section Model

variable {R P κ : Type*} [Fintype R] [Fintype P] [DecidableEq R] [DecidableEq P]
  [Fintype κ] [DecidableEq κ]

/-- The fixed points of the mirror are the real points. -/
def fixEquiv : {x : R ⊕ (P × Bool) // sCj x = x} ≃ R where
  toFun x := match x with
    | ⟨Sum.inl a, _⟩ => a
    | ⟨Sum.inr q, h⟩ => False.elim (by
        rcases q with ⟨j, b⟩
        cases b <;> simp [sCj] at h)
  invFun a := ⟨Sum.inl a, rfl⟩
  left_inv := by
    rintro ⟨x, h⟩
    rcases x with a | ⟨j, b⟩
    · rfl
    · exfalso
      cases b <;> simp [sCj] at h
  right_inv a := rfl

omit [Fintype P] [DecidableEq R] [DecidableEq P] in
/-- **`p`, the number of fixed points of the mirror, is the number of real points.** -/
theorem fixed_card_sCj :
    Nat.card {x : R ⊕ (P × Bool) // sCj x = x} = Fintype.card R := by
  rw [Nat.card_congr fixEquiv, Nat.card_eq_fintype_card]

omit [DecidableEq R] [DecidableEq P] in
/-- `N = p + 2r`. -/
theorem card_points : Fintype.card (R ⊕ (P × Bool)) = Fintype.card R + 2 * Fintype.card P := by
  simp [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool]
  ring

open Classical in
/-- **`p = N − 2·ind₋(W)`** in the finite model of Theorem S. Combined with T8's `tate_H0_card`, this
gives `|Ĥ⁰| = 2^(N − 2·ind₋ W)`. -/
theorem fixed_eq_count_minus_index (S : ℝ) (c : κ → ℝ) (x : R → ℝ) (y δ : P → ℝ)
    (hind : LinearIndependent ℝ (rowsS S c x y δ)) (hW : (WMat S c x y δ).IsHermitian) :
    Nat.card {z : R ⊕ (P × Bool) // sCj z = z}
      = Fintype.card (R ⊕ (P × Bool)) - 2 * Fintype.card {j // hW.eigenvalues j < 0} := by
  rw [fixed_card_sCj, card_points, (theoremS_translates S c x y δ hind hW).2]
  omega

end Model

/-! ## The true spectrum, by the primes -/

variable {ι : Type*}

/-- An integer within `1/2` of a real number is its rounding. -/
lemma eq_round_of_close (t : ℝ) (n : ℕ) (h : |t - n| < 1 / 2) : (n : ℤ) = round t := by
  rw [round_eq, eq_comm, Int.floor_eq_iff]
  obtain ⟨h1, h2⟩ := abs_lt.mp h
  push_cast
  constructor <;> linarith

open Classical in
/-- **The count is the rounding of the trace,** as soon as the error of Theorem A is below `1/2`. -/
theorem count_eq_round (Z : Spectrum ι) (S a h A B L : ℝ) (hS : 0 < S) (hh : 0 < h) (hA : 0 ≤ A)
    (hL : 0 < L) (C : Finset ℤ) (hC : ∀ n, n ∈ C ↔ A ≤ thmA_cen a h n ∧ thmA_cen a h n ≤ B)
    (hB : (eps S h + tauH S L h) * {i | thmA_Int Z A B L i}.ncard
        + Real.exp (1 / (4 * S ^ 2)) * (1 + eps S h) * {i | thmA_Bord Z A B L i}.ncard
        + ∑' i, (if thmA_Ext Z A B L i then ‖omegaH S a h C (Z.γ i)‖ else 0)
        + |restH Z S a h C| < 1 / 2) :
    ({i | thmA_Int Z A B L i}.ncard : ℤ) = round (traceH Z S a h C) := by
  have h4 := (count_free Z S a h A B L hS hh hA hL C hC).2.2.2
  exact eq_round_of_close _ _ (lt_of_le_of_lt h4 hB)

/-- The smoothed density of a combination of translates, as the primes write it (`smoothedDensity_by_primes_transl`). -/
def primeSmoothedDensity (S : ℝ) (cs : Finset ℝ) (a : ℝ → ℝ) : ℝ :=
  ∑ c ∈ cs, ∑ c' ∈ cs, a c * a c' * Real.exp (-((c - c') ^ 2) / (4 * S ^ 2))
    * (poleTerm S ((c + c') / 2) + archTerm S ((c + c') / 2)
      - S / (2 * Real.sqrt Real.pi) * Real.log Real.pi
      - S / Real.sqrt Real.pi * ∑' n : ℕ, primeTerm S ((c + c') / 2) n)

/-- The even wheel is the combination of the two translates at `±c`. -/
lemma F_eq_transl (S c : ℝ) (hc : c ≠ 0) :
    F S c = transl S ({c, -c} : Finset ℝ) (fun _ => 1) := by
  have hne : c ≠ -c := by
    intro h; apply hc; linarith
  funext z
  unfold F transl
  rw [Finset.sum_pair hne]
  simp [sub_neg_eq_add]

/-- **The trace of Theorem A, computed by the primes** (under `ExplicitFormula`), for centres `≠ 0`. -/
theorem trace_by_primes (Z : Spectrum ι) (hEF : ExplicitFormula Z) (S a h : ℝ) (hS : 0 < S)
    (C : Finset ℤ) (hc : ∀ n ∈ C, thmA_cen a h n ≠ 0) :
    traceH Z S a h C = h / (2 * S * Real.sqrt Real.pi)
      * ∑ n ∈ C, primeSmoothedDensity S ({thmA_cen a h n, -thmA_cen a h n} : Finset ℝ) (fun _ => 1) := by
  unfold traceH
  congr 1
  refine Finset.sum_congr rfl (fun n hn => ?_)
  rw [F_eq_transl S _ (hc n hn), smoothedDensity_by_primes_transl Z hEF S hS]
  rfl

open Classical in
/-- **The count of a window, by the primes.** Under `ExplicitFormula`, centres in `(0, ∞)` and an error
below `1/2`, the number of zeros of the window is the rounding of a sum computed from the primes,
the archimedean place and the poles. -/
theorem count_by_primes (Z : Spectrum ι) (hEF : ExplicitFormula Z) (S a h A B L : ℝ) (hS : 0 < S)
    (hh : 0 < h) (hA : 0 < A) (hL : 0 < L) (C : Finset ℤ)
    (hC : ∀ n, n ∈ C ↔ A ≤ thmA_cen a h n ∧ thmA_cen a h n ≤ B)
    (hB : (eps S h + tauH S L h) * {i | thmA_Int Z A B L i}.ncard
        + Real.exp (1 / (4 * S ^ 2)) * (1 + eps S h) * {i | thmA_Bord Z A B L i}.ncard
        + ∑' i, (if thmA_Ext Z A B L i then ‖omegaH S a h C (Z.γ i)‖ else 0)
        + |restH Z S a h C| < 1 / 2) :
    ({i | thmA_Int Z A B L i}.ncard : ℤ) = round (h / (2 * S * Real.sqrt Real.pi)
      * ∑ n ∈ C, primeSmoothedDensity S ({thmA_cen a h n, -thmA_cen a h n} : Finset ℝ) (fun _ => 1)) := by
  rw [← trace_by_primes Z hEF S a h hS C (fun n hn => by
    have := ((hC n).mp hn).1
    linarith)]
  exact count_eq_round Z S a h A B L hS hh hA.le hL C hC hB

/-- **A negative smoothed density computed by the primes refutes RH** (under `ExplicitFormula`). This is the
only way the primes can see a pair: by the sign, never by the count. -/
theorem not_RH_of_negative_by_primes (Z : Spectrum ι) (hEF : ExplicitFormula Z) (S : ℝ) (hS : 0 < S)
    (cs : Finset ℝ) (a : ℝ → ℝ) (hneg : primeSmoothedDensity S cs a < 0) : ¬ RiemannHypothesis := by
  intro hRH
  have h1 := form_eq_of_pure Z.γ (pure_of_RH Z hRH) S cs a
  have h2 := smoothedDensity_by_primes_transl Z hEF S hS cs a
  have h3 : 0 ≤ ∑' i, ‖transl S cs a (Z.γ i)‖ ^ 2 := tsum_nonneg (fun i => by positivity)
  have h4 : Q Z.γ (transl S cs a) = primeSmoothedDensity S cs a := h2
  linarith

end Topimatic.MirrorPrimes

