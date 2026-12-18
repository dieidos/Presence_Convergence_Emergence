/- Principal attachment: T16; location: Proof.
Used by the 33 anchors: AF. -/
import Proof.«4_Entry_before_P».«41_Resuming_the_return».A01_01_Return
import Proof.«8_AF».AF_11_AdmissibleWidth
import Proof.«4_Entry_before_P».«42_Density_and_rigidity».T03_01_OneWidthDensity

/-! Audit of the proposed PCE closure. Emergence supplies positive scalar smoothed densities,
and even entrywise positive arithmetic matrices, at an explicit large width.
This proves positivity on same-sign coefficients, not on the whole linear span.
The universal statement is not added as an axiom or a premise of these facts. -/
noncomputable section
open Matrix
namespace Topimatic.PCEClosureAudit
open RigidityFull EmergenceReturn ConvergenceReturn

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- An explicit unconditional instance of Emergence for the actual zeta function. -/
theorem emergence_pointwise (c : ℝ) :
    0 < k ZetaSpectrum.spectrum.γ AdmissibleWidth.Sadm c :=
  AdmissibleWidth.k_pos_of_Sadm_le ZetaSpectrum.spectrum
    EF8.explicitFormula_zeta le_rfl c

omit [Fintype n] [DecidableEq n] in
/-- Presence turns scalar Emergence into positivity of EVERY matrix entry.
Entrywise positivity is not positive semidefiniteness. -/
theorem emergence_entries_pos (c : n → ℝ) (i j : n) :
    0 < primeMatrix AdmissibleWidth.Sadm c i j := by
  rw [primeMatrix_eq_Wm _ AdmissibleWidth.Sadm_pos,
    Wm_apply _ _ AdmissibleWidth.Sadm_pos.ne']
  exact mul_pos (Real.exp_pos _) (emergence_pointwise _)

omit [DecidableEq n] in
/-- What entrywise positivity actually proves: all pairwise coefficient products
are nonnegative. Arbitrary differences are not included. -/
theorem quad_nonneg_of_products (W : Matrix n n ℝ) (v : n → ℝ)
    (hW : ∀ i j, 0 ≤ W i j) (hv : ∀ i j, 0 ≤ v i*v j) : 0 ≤ quad W v := by
  simp only [quad, mulVec, dotProduct, Finset.mul_sum]
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  have h := mul_nonneg (hv i j) (hW i j)
  nlinarith

omit [DecidableEq n] in
/-- A proved positive cone at the emergence width, on the genuine arithmetic matrix. -/
theorem emergence_same_sign (c v : n → ℝ) (hv : ∀ i j, 0 ≤ v i*v j) :
    0 ≤ quad (primeMatrix AdmissibleWidth.Sadm c) v :=
  quad_nonneg_of_products _ v (fun i j => (emergence_entries_pos c i j).le) hv

omit [DecidableEq n] in
/-- Any negative collective direction of an entrywise nonnegative matrix must
use both signs. This is where the Hand's difference reading matters. -/
theorem negative_requires_mixed_signs (W : Matrix n n ℝ) (v : n → ℝ)
    (hW : ∀ i j, 0 ≤ W i j) (hneg : quad W v < 0) :
    (∃ i, v i < 0) ∧ ∃ j, 0 < v j := by
  constructor
  · by_contra hn
    push Not at hn
    have hp := quad_nonneg_of_products W v hW (fun i j => mul_nonneg (hn i) (hn j))
    linarith
  · by_contra hn
    push Not at hn
    have hp := quad_nonneg_of_products W v hW
      (fun i j => mul_nonneg_of_nonpos_of_nonpos (hn i) (hn j))
    linarith

/-- The exact quantifier test on zeta: if RH fails, scalar Emergence and all
positive entries coexist with a negative signed combination at the SAME width.
This is an implication, not an assertion that RH is false. -/
theorem emergence_with_negative_collective_if_not_RH (hnot : ¬ RiemannHypothesis) :
    ∃ (cs : Finset ℝ) (v : cs → ℝ),
      (∀ i j : cs, 0 < primeMatrix AdmissibleWidth.Sadm (fun t : cs => (t : ℝ)) i j) ∧
      quad (primeMatrix AdmissibleWidth.Sadm (fun t : cs => (t : ℝ))) v < 0 ∧
      (∃ i, v i < 0) ∧ ∃ j, 0 < v j := by
  obtain ⟨cs, a, hneg⟩ := negative_test_of_not_RH _ AdmissibleWidth.Sadm_pos hnot
  let v : cs → ℝ := fun j => a j
  have he : Gv AdmissibleWidth.Sadm (fun j : cs => (j : ℝ)) v =
      transl AdmissibleWidth.Sadm cs a := by
    funext z
    exact Finset.sum_coe_sort cs
      (fun t => (a t : ℂ) * g AdmissibleWidth.Sadm (z-t))
  have hq : quad (primeMatrix AdmissibleWidth.Sadm (fun j : cs => (j : ℝ))) v < 0 := by
    rw [primeMatrix_eq_Wm _ AdmissibleWidth.Sadm_pos,
      quad_Wm _ _ AdmissibleWidth.Sadm_pos, he]
    exact hneg
  refine ⟨cs, v, emergence_entries_pos _, hq, ?_⟩
  exact negative_requires_mixed_signs _ v
    (fun i j => (emergence_entries_pos _ i j).le) hq


/-- Exact closure status: universal positivity of the complete returned probes
at the emergence width is RH itself. Neither side is asserted. -/
theorem returned_positive_iff_RH (c : m → ℝ) :
    (∀ (cs : Finset ℝ) (a : ℝ → ℝ),
      0 ≤ Q ZetaSpectrum.spectrum.γ (returned AdmissibleWidth.Sadm c cs a)) ↔
      RiemannHypothesis := by
  simp only [returned_eq]
  constructor
  · exact rh_of_translates_density _ _ AdmissibleWidth.Sadm_pos
  · intro h cs a
    rw [form_eq_of_pure _ (pure_of_RH ZetaSpectrum.spectrum h)]
    exact tsum_nonneg fun i => sq_nonneg _

/-- Quantitative continuity obstruction: a nonnegative form cannot approach a
purely imaginary negative target closer than this explicit squared-distance bound. -/
theorem positive_form_separation {ι : Type*} (f target : ι → ℂ)
    (hreal : ∀ i, (target i).re = 0)
    (ht : Summable (fun i => ‖target i‖^2))
    (he : Summable (fun i => ‖f i-target i‖^2))
    (hf : Summable (fun i => ((f i)^2).re))
    (hq : 0 ≤ ∑' i, ((f i)^2).re) :
    (∑' i, ‖target i‖^2)/2 ≤ ∑' i, ‖f i-target i‖^2 := by
  have hpt : ∀ i, ((f i)^2).re + ‖target i‖^2/2 ≤ ‖f i-target i‖^2 := by
    intro i
    rw [sq, Complex.mul_re, Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, hreal i]
    nlinarith [sq_nonneg (2*(f i).im-(target i).im)]
  have hb := (hf.add (ht.div_const 2)).tsum_le_tsum hpt he
  rw [hf.tsum_add (ht.div_const 2), tsum_div_const] at hb
  linarith

theorem summable_squared_error {ι : Type*} (f target : ι → ℂ)
    (hf : Summable (fun i => ‖f i‖^2)) (ht : Summable (fun i => ‖target i‖^2)) :
    Summable (fun i => ‖f i-target i‖^2) := by
  have hpt : ∀ i, ‖f i-target i‖^2 ≤ 2*‖f i‖^2+2*‖target i‖^2 := by
    intro i
    simpa only [sub_eq_add_neg, norm_neg] using norm_add_sq_le (f i) (-target i)
  exact Summable.of_nonneg_of_le (fun i => sq_nonneg _) hpt
    ((hf.mul_left 2).add (ht.mul_left 2))

omit [DecidableEq n] in
/-- The positive cone actually supplied by Emergence cannot densely approximate
a nonzero imaginary spectral target. Its positivity is DERIVED, not assumed. -/
theorem emergence_cone_separation (c v : n → ℝ) (hv : ∀ i j, 0 ≤ v i*v j)
    (target : ZetaSpectrum.Idx → ℂ) (hreal : ∀ i, (target i).re = 0)
    (ht : Summable (fun i => ‖target i‖^2)) :
    (∑' i, ‖target i‖^2)/2 ≤
      ∑' i, ‖Gv AdmissibleWidth.Sadm c v (ZetaSpectrum.spectrum.γ i)-target i‖^2 := by
  let f : ZetaSpectrum.Idx → ℂ := fun i => Gv AdmissibleWidth.Sadm c v (ZetaSpectrum.spectrum.γ i)
  have hnorm := summable_Gv_norm ZetaSpectrum.spectrum _ AdmissibleWidth.Sadm_pos c v
  have he := summable_squared_error f target hnorm ht
  have hq := emergence_same_sign c v hv
  rw [primeMatrix_eq_Wm _ AdmissibleWidth.Sadm_pos,
    quad_Wm _ _ AdmissibleWidth.Sadm_pos] at hq
  exact positive_form_separation f target hreal ht he
    (summable_Gv_sq _ _ AdmissibleWidth.Sadm_pos c v) hq




end Topimatic.PCEClosureAudit
