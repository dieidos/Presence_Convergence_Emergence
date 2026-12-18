/- Principal attachment: T7; location: Proof.
Used by the 33 anchors: none (outside the closure of the 33 anchors).
Role: support of T7, attached to its link of the schema path; not a proved step of the path. -/
import Proof.«2_Emergence».T16_32_ConeTension

/-! The cross term and XOR on the cone: XOR is the pinch of the cone, and the cross term is its
positive jaw. The cross term is NOT the MAND of the proof roots (`AliciaHeart.mandDiagonal`, the
return of an occurrence under the mirror), which is a different object.

For a symmetric matrix `W` and two vectors `p`, `q` of the cone of nonnegative coefficients:
* the cross term is `pᵀWq` (the two held together);
* XOR is `pᵀWp + qᵀWq − 2·pᵀWq`, weights 1, 1 and −2 of the one-hidden-layer network; it equals
  the form of the difference, `(p − q)ᵀW(p − q)`.

For ζ, at width `Sadm`, with the arithmetic matrix computed from the primes:
* the cross term is nonnegative, with no hypothesis (`crossTerm_zeta`);
* XOR is nonnegative on the whole cone if and only if RH (`xor_zeta_iff_RH`). Neither side of this
  equivalence is proved.

No new result: this file names the two jaws of `Proof/5_The_P_cycle/53_Returning_readings/T07_06_ConePinchZeta.lean`. -/

noncomputable section

open Matrix Topimatic

namespace Topimatic.ConeCross

open ConePinch RigidityFull EmergenceReturn PCEClosureAudit

variable {n : Type*} [Fintype n]

/-- The cross term of two vectors. -/
def crossTerm (W : Matrix n n ℝ) (p q : n → ℝ) : ℝ := bf W p q

/-- XOR: weights 1, 1 and −2 on the cross term. -/
def xor (W : Matrix n n ℝ) (p q : n → ℝ) : ℝ := qf W p + qf W q - 2 * crossTerm W p q



variable [DecidableEq n]

omit [DecidableEq n] in
/-- **The cross term of ζ is nonnegative**, at width `Sadm`, with no hypothesis: two combinations of
the same sign hold together. -/
theorem crossTerm_zeta (c p q : n → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) :
    0 ≤ crossTerm (primeMatrix AdmissibleWidth.Sadm c) p q :=
  bf_nonneg_of_entries _ (fun i j => (emergence_entries_pos c i j).le) p q hp hq

/-- **The XOR of ζ is nonnegative on the whole cone if and only if RH**, at width `Sadm`. -/
theorem xor_zeta_iff_RH :
    RiemannHypothesis ↔ ∀ (cs : Finset ℝ) (p q : cs → ℝ), (∀ i, 0 ≤ p i) → (∀ i, 0 ≤ q i) →
      0 ≤ xor (primeMatrix AdmissibleWidth.Sadm (fun t : cs => (t : ℝ))) p q := by
  rw [ConePinchZeta.rh_iff_cone_pinch]
  constructor
  · intro h cs p q hp hq
    have h1 := h cs p q hp hq
    have e := qf_add (primeMatrix AdmissibleWidth.Sadm (fun t : cs => (t : ℝ)))
      (ConePinchZeta.primeMatrix_symm AdmissibleWidth.Sadm_pos _) p q
    unfold quad at h1
    unfold xor crossTerm qf bf at *
    linarith
  · intro h cs p q hp hq
    have h1 := h cs p q hp hq
    have e := qf_add (primeMatrix AdmissibleWidth.Sadm (fun t : cs => (t : ℝ)))
      (ConePinchZeta.primeMatrix_symm AdmissibleWidth.Sadm_pos _) p q
    unfold quad
    unfold xor crossTerm qf bf at *
    linarith

end Topimatic.ConeCross

