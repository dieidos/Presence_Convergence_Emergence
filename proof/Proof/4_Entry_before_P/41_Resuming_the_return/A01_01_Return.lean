/- Principal attachment: A1; location: Proof.
Used by the 33 anchors: A1, A14, AF. -/
import Proof.«6_The_C_cycle».«64_Collective_reception».A12_12_SchurMirrorIdentity
import Proof.«4_Entry_before_P».«42_Density_and_rigidity».T03_01_OneWidthDensity

/-! Convergence supplies dense coverage of admissible spectral directions.
The complete return retains old coordinates AND the Schur residual.
No coverage or positivity of all families is assumed. -/
noncomputable section
open Matrix
namespace Topimatic.ConvergenceReturn
open RigidityFull EmergenceReturn

variable {ι m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- The triangular return retains the old component: residual directions alone
are not asserted to cover the full space. -/
theorem reconstruct (S : ℝ) (c : m ⊕ n → ℝ)
    (A : Matrix m m ℝ) (B : Matrix m n ℝ) (y : n → ℝ) (z : ℂ) :
    Gv S (c ∘ Sum.inl) ((A⁻¹*B) *ᵥ y) z +
      Gv S c (residualLift A B y) z = Gv S (c ∘ Sum.inr) y z := by
  have hsplit : Gv S c (residualLift A B y) z =
      -Gv S (c ∘ Sum.inl) ((A⁻¹*B) *ᵥ y) z + Gv S (c ∘ Sum.inr) y z := by
    simp only [Gv, residualLift, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Pi.neg_apply, Complex.ofReal_neg, neg_mul, Finset.sum_neg_distrib,
      Function.comp_apply]
  rw [hsplit]
  ring

def centres (c : m → ℝ) (cs : Finset ℝ) : m ⊕ cs → ℝ :=
  Sum.elim c (fun j => (j : ℝ))

/-- Full return: the remembered part and the new residual are both retained. -/
def returned (S : ℝ) (c : m → ℝ) (cs : Finset ℝ) (a : ℝ → ℝ) (z : ℂ) : ℂ :=
  let b := cross S (centres c cs)
  let y : cs → ℝ := fun j => a j
  Gv S c (((primeMatrix S c)⁻¹*b) *ᵥ y) z +
    Gv S (centres c cs) (residualLift (primeMatrix S c) b y) z

theorem returned_eq (S : ℝ) (c : m → ℝ) (cs : Finset ℝ) (a : ℝ → ℝ) :
    returned S c cs a = transl S cs a := by
  funext z
  have h := reconstruct S (centres c cs) (primeMatrix S c)
    (cross S (centres c cs)) (fun j : cs => a j) z
  change _ = transl S cs a z
  change Gv S (centres c cs ∘ Sum.inl) _ z + Gv S (centres c cs) _ z = _
  rw [h]
  simp only [Gv, centres, Function.comp_apply, Sum.elim_inr, transl]
  exact Finset.sum_coe_sort cs (fun t => (a t : ℂ) * g S (z-t))

/-- Convergence discharges dense coverage, even with any fixed remembered family.
The target restrictions describe the actual spectral space, not a sign assumption. -/
theorem convergence_covers_return (Z : Spectrum ι) (S : ℝ) (hS : 0 < S)
    (c : m → ℝ) (target : ι → ℂ) (hfix : FixLike Z target)
    (hs : Summable (fun i => ‖target i‖^2)) (ε : ℝ) (hε : 0 < ε) :
    ∃ (cs : Finset ℝ) (a : ℝ → ℝ),
      Summable (fun i => ‖returned S c cs a (Z.γ i)-target i‖^2) ∧
      ∑' i, ‖returned S c cs a (Z.γ i)-target i‖^2 < ε := by
  obtain ⟨G, ⟨cs, a, rfl⟩, hsum, hclose⟩ := density_fixJ Z S hS target hfix hs ε hε
  refine ⟨cs, a, ?_, ?_⟩
  · simpa only [returned_eq] using hsum
  · simpa only [returned_eq] using hclose

omit [DecidableEq n] in
/-- Arithmetic Schur splitting, with the old energy explicitly retained. -/
theorem schur_energy_split (A : Matrix m m ℝ) (B : Matrix m n ℝ) (D : Matrix n n ℝ)
    [Invertible A] (hA : A.IsHermitian) (y : n → ℝ) :
    quad D y = quad A ((A⁻¹*B) *ᵥ y) + quad (D-Bᴴ*A⁻¹*B) y := by
  have h := Matrix.schur_complement_eq₁₁ B D (0 : m → ℝ) y hA
  simpa [quad, star_trivial, Matrix.vecMul_fromBlocks, Matrix.dotProduct_mulVec]
    using h

omit [DecidableEq n] in
/-- A negative new combination cannot be hidden by elimination of a positive old block. -/
theorem negative_survives_return (A : Matrix m m ℝ) (B : Matrix m n ℝ)
    (D : Matrix n n ℝ) [Invertible A] (hA : A.PosDef) (y : n → ℝ)
    (hneg : quad D y < 0) : quad (D-Bᴴ*A⁻¹*B) y < 0 := by
  have he := schur_energy_split A B D hA.isHermitian y
  have hp : 0 ≤ quad A ((A⁻¹*B) *ᵥ y) := by
    simpa only [star_trivial, quad] using
      hA.posSemidef.dotProduct_mulVec_nonneg ((A⁻¹*B) *ᵥ y)
  linarith

/-- No RH premise: the already proved criterion yields a negative finite test
if RH is false. The next theorem transfers that witness to every positive old block. -/
theorem negative_test_of_not_RH (S : ℝ) (hS : 0 < S) (hnot : ¬ RiemannHypothesis) :
    ∃ (cs : Finset ℝ) (a : ℝ → ℝ), Q ZetaSpectrum.spectrum.γ (transl S cs a) < 0 := by
  by_contra hn
  push Not at hn
  exact hnot (rh_of_translates_density ZetaSpectrum.spectrum S hS hn)

theorem negative_return_of_not_RH (S : ℝ) (hS : 0 < S) (c : m → ℝ)
    [Invertible (primeMatrix S c)] (hA : (primeMatrix S c).PosDef)
    (hnot : ¬ RiemannHypothesis) :
    ∃ (cs : Finset ℝ) (y : cs → ℝ),
      quad (added S (centres c cs) - (cross S (centres c cs))ᴴ *
        (primeMatrix S c)⁻¹ * cross S (centres c cs)) y < 0 := by
  obtain ⟨cs, a, hneg⟩ := negative_test_of_not_RH S hS hnot
  refine ⟨cs, fun j => a j, negative_survives_return _ _ _ hA _ ?_⟩
  change quad (primeMatrix S (fun j : cs => (j : ℝ))) (fun j => a j) < 0
  rw [primeMatrix_eq_Wm S hS, quad_Wm _ S hS]
  have he : Gv S (fun j : cs => (j : ℝ)) (fun j => a j) = transl S cs a := by
    funext z
    simp only [Gv, transl]
    exact Finset.sum_coe_sort cs (fun t => (a t : ℂ) * g S (z-t))
  rwa [he]

/-- Alicia's imaginary, antisymmetric direction on an off-line pair is covered
by the same full return. Coverage is derived from the proved class isolation. -/
theorem alicia_minus_covered (Z : Spectrum ι) (S : ℝ) (hS : 0 < S)
    (c : m → ℝ) (i : ι) (hi : (Z.γ i).im ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ (cs : Finset ℝ) (a : ℝ → ℝ),
      Summable (fun j => ‖returned S c cs a (Z.γ j)-tV Z (Z.γ i) Complex.I j‖^2) ∧
      ∑' j, ‖returned S c cs a (Z.γ j)-tV Z (Z.γ i) Complex.I j‖^2 < ε := by
  obtain ⟨c₀, hc₀, hlev⟩ := RigidityFull.exists_generic Z
  have h := (all_classes Z S hS c₀ hc₀ hlev i).2 hi
  obtain ⟨G, ⟨cs, a, rfl⟩, hsum, hclose⟩ := h ε hε
  refine ⟨cs, a, ?_, ?_⟩
  · simpa only [returned_eq] using hsum
  · simpa only [returned_eq] using hclose

end Topimatic.ConvergenceReturn
