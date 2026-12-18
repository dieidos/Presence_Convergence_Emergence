/- Principal attachment: AF; location: Proof.
Used by the 33 anchors: none (outside the closure of the 33 anchors).
Role: support of AF, attached to its link of the schema path; not a proved step of the path. -/
import Proof.«2_Emergence».T16_33_TwoRays
import Proof.«2_Emergence».T16_32_ConeTension
import Proof.«8_AF».AF_05_CompositionContracts

/-! The step C → E of the return, through AF and the Hand: what step 2 contributes.

In the diagram, AF (T15 → T16) is the contract "the return accepts exactly a strictly positive
residue". The Lean states it as `TopimaticsContracts.replay_success_iff`: the replay of the Hand
succeeds on a request `(c, v)` if and only if the form is strictly positive there. Its proved
domain was the cone of coefficients of the same sign, at width `Sadm`
(`SiteHandReturn.adaptive_emergence_success`).

This file extends that domain, with no hypothesis, to every signed two-term request, at every
width `S ≥ S2adm`:
* `quad_two_pos`: for ζ, the form computed from the primes is strictly positive on every nonzero
  request with two distinct centres;
* `AF_two_terms`: hence the replay of the Hand succeeds on every signed two-term request.

Nothing is said about three or more terms with arbitrary signs; the universal closure of AF is
equivalent to RH (`RHIntegration.zeta_prover_iff_RH`). -/

noncomputable section

open Matrix Topimatic

namespace Topimatic.ReturnAF

open RigidityFull EmergenceReturn SiteHandReturn

variable {ι : Type*}

/-- The norm `N` of two coefficients, not both zero, at two distinct centres, is strictly
positive. -/
lemma N_pos {x y E : ℝ} (hE0 : 0 < E) (hE1 : E < 1) (hxy : x ≠ 0 ∨ y ≠ 0) :
    0 < x ^ 2 + y ^ 2 + 2 * x * y * E := by
  have hsum : 0 < x ^ 2 + y ^ 2 := by
    rcases hxy with h | h
    · have : 0 < x ^ 2 := by positivity
      nlinarith [sq_nonneg y]
    · have : 0 < y ^ 2 := by positivity
      nlinarith [sq_nonneg x]
  nlinarith [mul_pos (sub_pos.mpr hE1) hsum, mul_nonneg hE0.le (sq_nonneg (x + y))]

lemma exp_lt_one_of_ne {S h : ℝ} (hS : 0 < S) (hh : h ≠ 0) :
    Real.exp (-(h ^ 2 / S ^ 2)) < 1 := by
  have h0 : 0 < h ^ 2 / S ^ 2 := by positivity
  have h1 := Real.exp_lt_exp.mpr (show -(h ^ 2 / S ^ 2) < 0 by linarith)
  rwa [Real.exp_zero] at h1

/-- **The two-translate form is strictly positive** at every width `S ≥ S2adm`, for two distinct
centres and two coefficients not both zero. For every spectrum, with no hypothesis. -/
theorem two_translates_pos (Z : Spectrum ι) {S : ℝ} (hS : TwoRays.S2adm ≤ S) (m h x y : ℝ)
    (hh : h ≠ 0) (hxy : x ≠ 0 ∨ y ≠ 0) :
    0 < x ^ 2 * k Z.γ S (m + h) + y ^ 2 * k Z.γ S (m - h)
      + 2 * x * y * Real.exp (-(h ^ 2 / S ^ 2)) * k Z.γ S m := by
  have hS0 : 0 < S := lt_of_lt_of_le TwoRays.S2adm_pos hS
  have hm := TwoRays.two_translates_margin Z hS m h x y
  have hN := N_pos (Real.exp_pos (-(h ^ 2 / S ^ 2))) (exp_lt_one_of_ne hS0 hh) hxy
  have hp : (0 : ℝ) < 1 / Real.sqrt Real.pi := by positivity
  nlinarith [mul_pos hp hN]


/-- The form of the prime matrix on two centres `m ± h`, expanded. -/
theorem quad_two {S : ℝ} (hS : 0 < S) (m h : ℝ) (v : Fin 2 → ℝ) :
    quad (primeMatrix S ![m + h, m - h]) v
      = v 0 ^ 2 * k ZetaSpectrum.spectrum.γ S (m + h)
        + v 1 ^ 2 * k ZetaSpectrum.spectrum.γ S (m - h)
        + 2 * v 0 * v 1 * Real.exp (-(h ^ 2 / S ^ 2)) * k ZetaSpectrum.spectrum.γ S m := by
  obtain ⟨e01, e00, e11⟩ := ConeTension.entries_zeta hS m h
  have hsymm := ConePinchZeta.primeMatrix_symm hS (![m + h, m - h] : Fin 2 → ℝ)
  have e10 : primeMatrix S ![m + h, m - h] 1 0 = primeMatrix S ![m + h, m - h] 0 1 :=
    hsymm.apply 0 1
  have hq : quad (primeMatrix S ![m + h, m - h]) v
      = v 0 * (primeMatrix S ![m + h, m - h] 0 0 * v 0 + primeMatrix S ![m + h, m - h] 0 1 * v 1)
        + v 1 * (primeMatrix S ![m + h, m - h] 1 0 * v 0
          + primeMatrix S ![m + h, m - h] 1 1 * v 1) := by
    simp only [quad, dotProduct, mulVec, Fin.sum_univ_two]
  rw [hq, e10, e01, e00, e11, neg_div]
  ring

/-- **For ζ, the form computed from the primes is strictly positive on every signed two-term
request**, at every width `S ≥ S2adm`. No hypothesis. -/
theorem quad_two_pos {S : ℝ} (hS : TwoRays.S2adm ≤ S) (m h : ℝ) (hh : h ≠ 0)
    (v : Fin 2 → ℝ) (hv : v ≠ 0) :
    0 < quad (primeMatrix S ![m + h, m - h]) v := by
  have hS0 : 0 < S := lt_of_lt_of_le TwoRays.S2adm_pos hS
  have hv' : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra hc
    have h0 : v 0 = 0 := by
      by_contra h
      exact hc (Or.inl h)
    have h1 : v 1 = 0 := by
      by_contra h
      exact hc (Or.inr h)
    apply hv
    funext i
    fin_cases i
    · exact h0
    · exact h1
  rw [quad_two hS0]
  exact two_translates_pos ZetaSpectrum.spectrum hS m h (v 0) (v 1) hh hv'

/-- **AF on two terms.** The replay of the Hand succeeds on every nonzero signed request with two
distinct centres, at every width `S ≥ S2adm`, with no hypothesis. For two terms, the proved
domain of AF thus goes from the cone (coefficients of the same sign) to all signs. -/
theorem AF_two_terms {S : ℝ} (hS : TwoRays.S2adm ≤ S) (m h : ℝ) (hh : h ≠ 0)
    (v : Fin 2 → ℝ) (hv : v ≠ 0) :
    ∃ k, 0 < lower S ![m + h, m - h] v (replay S ![m + h, m - h] v k) :=
  (TopimaticsContracts.replay_success_iff S (lt_of_lt_of_le TwoRays.S2adm_pos hS) _ v).mpr
    (quad_two_pos hS m h hh v hv)

end Topimatic.ReturnAF

