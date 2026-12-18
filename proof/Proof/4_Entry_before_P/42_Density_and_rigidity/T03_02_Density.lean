/- Principal attachment: T3; location: Proof.
Used by the 33 anchors: A1, A12, A13, A14, AF, T1, T3. -/
import Proof.«1_Framework».T01_01_Foundation
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_01_TwoReadings
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_02_MirrorReflection
import Proof.«4_Entry_before_P».«42_Density_and_rigidity».T03_01_OneWidthDensity
import Proof.«9_Conclusion».A08_01_TheoremS

/-!
# T3 towards green: rigidity ±1, density, and clause (0) of the Hand

No `sorry`, no `axiom`. Named hypothesis, classical and listed: `ZerosUnbounded`.

Part 1. The bridge and the ratios on a pair.
Part 2. Clause (0) for the infinite sum: `two_levels_series`.
Part 3. Pencils, and the counts a diagonalisation gives.
Part 4. Theorem 4.2.a on the true spectrum, Gamma positive definite under ZerosUnbounded.
Part 5. The value +1, and two controls.
Part 6. The density in Fix J, at one width.
Part 7, in the same section. The exact negative index.
-/

open Complex Topimatic

noncomputable section

namespace Topimatic.RigidityFull

variable {ι : Type*}

/-! ## Part 1. The bridge: on a pair, the reflection of the centres is the mirror -/

section Bridge

open Topimatic.TwoLevels



end Bridge

/-! ## Part 2. Clause (0) of the Hand, for the infinite sum -/

section Series

open Topimatic.TwoLevels

/-- The smoothed density kernel is summable over the zeros. -/
theorem summable_kernel (Z : Spectrum ι) (S : ℝ) (hS : 0 < S) (c : ℝ) :
    Summable (fun i => ‖kk S (Z.γ i - c)‖) := by
  have hu : 0 < 1 / S ^ 2 := by positivity
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => ?_)
    ((summable_gauss Z (1 / S ^ 2) c hu).mul_left (Real.exp (1 / (4 * S ^ 2))))
  have hb := abs_lt.mp (Z.strip i)
  have him : (Z.γ i).im ^ 2 ≤ 1 / 4 := by nlinarith [hb.1, hb.2]
  have e : -((Z.γ i - c) ^ 2) / (S : ℂ) ^ 2 = ((-(1 / S ^ 2) : ℝ) : ℂ) * (Z.γ i - c) ^ 2 := by
    push_cast; ring
  unfold kk
  rw [Complex.norm_exp, e, Complex.re_ofReal_mul, ← Real.exp_add, Real.exp_le_exp]
  have hre : ((Z.γ i - c) ^ 2).re = ((Z.γ i).re - c) ^ 2 - (Z.γ i).im ^ 2 := by
    simp [sq, Complex.mul_re]
  rw [hre]
  have hS2 : 0 < S ^ 2 := by positivity
  have : (Z.γ i).im ^ 2 * (1 / S ^ 2) ≤ 1 / 4 * (1 / S ^ 2) :=
    mul_le_mul_of_nonneg_right him hu.le
  have e2 : 1 / (4 * S ^ 2) = 1 / 4 * (1 / S ^ 2) := by field_simp
  rw [e2]
  nlinarith

theorem summable_kernel_re (Z : Spectrum ι) (S : ℝ) (hS : 0 < S) (c : ℝ) :
    Summable (fun i => (kk S (Z.γ i - c)).re) :=
  Summable.of_norm_bounded (summable_kernel Z S hS c)
    fun i => by rw [Real.norm_eq_abs]; exact Complex.abs_re_le_norm _


/-- **Clause (0), for every world and the infinite sum.** With `G± = g(· − x₁ − t) ± g(· − x₁ + t)`:
the pinch is the trace of the two squares, the free `t` is their cross form, and the Middle finger
is their difference. -/
theorem two_levels_series (Z : Spectrum ι) (S : ℝ) (hS : 0 < S) (x₁ t : ℝ) :
    k Z.γ S (x₁ + t) + k Z.γ S (x₁ - t)
        = (Q Z.γ (fun z => Gp S t (z - x₁)) + Q Z.γ (fun z => Gm S t (z - x₁))) / 2 ∧
    k Z.γ S (x₁ + t) - k Z.γ S (x₁ - t)
        = ∑' i, (Gp S t (Z.γ i - x₁) * Gm S t (Z.γ i - x₁)).re ∧
    Q Z.γ (fun z => Gp S t (z - x₁)) - Q Z.γ (fun z => Gm S t (z - x₁))
        = 4 * Real.exp (-(t ^ 2) / S ^ 2) * k Z.γ S x₁ := by
  have hS0 := hS.ne'
  set a : ι → ℝ := fun i => (kk S (Z.γ i - ((x₁ + t : ℝ) : ℂ))).re with ha
  set b : ι → ℝ := fun i => (kk S (Z.γ i - ((x₁ - t : ℝ) : ℂ))).re with hb
  set c : ι → ℝ := fun i => (kk S (Z.γ i - (x₁ : ℂ))).re with hc
  set E : ℝ := Real.exp (-(t ^ 2) / S ^ 2) with hE
  have sa : Summable a := summable_kernel_re Z S hS (x₁ + t)
  have sb : Summable b := summable_kernel_re Z S hS (x₁ - t)
  have sc : Summable c := summable_kernel_re Z S hS x₁
  have shift1 : ∀ i, Z.γ i - x₁ - (t : ℂ) = Z.γ i - ((x₁ + t : ℝ) : ℂ) := fun i => by push_cast; ring
  have shift2 : ∀ i, Z.γ i - x₁ + (t : ℂ) = Z.γ i - ((x₁ - t : ℝ) : ℂ) := fun i => by push_cast; ring
  have hEc : cexp (-((t : ℂ) ^ 2) / (S : ℂ) ^ 2) = (E : ℂ) := by
    rw [hE]; push_cast; rfl
  -- the three pointwise identities, real parts
  have ptrace : ∀ i, (Gp S t (Z.γ i - x₁) ^ 2).re + (Gm S t (Z.γ i - x₁) ^ 2).re = 2 * (a i + b i) := by
    intro i
    have h := sum_eq_trace S t hS0 (Z.γ i - x₁)
    rw [shift1, shift2] at h
    have h' := congrArg Complex.re h
    simp only [Complex.add_re, Complex.div_ofNat_re] at h'
    simp only [ha, hb]
    linarith
  have pcross : ∀ i, a i - b i = (Gp S t (Z.γ i - x₁) * Gm S t (Z.γ i - x₁)).re := by
    intro i
    have h := diff_eq_cross S t hS0 (Z.γ i - x₁)
    rw [shift1, shift2] at h
    have h' := congrArg Complex.re h
    simpa only [Complex.sub_re] using h'
  have pdiff : ∀ i, (Gp S t (Z.γ i - x₁) ^ 2).re - (Gm S t (Z.γ i - x₁) ^ 2).re = 4 * E * c i := by
    intro i
    have h := squares_diff S t hS0 (Z.γ i - x₁)
    rw [hEc] at h
    have h' := congrArg Complex.re h
    have e4 : (4 : ℂ) * (E : ℂ) = ((4 * E : ℝ) : ℂ) := by push_cast; ring
    rw [e4, Complex.re_ofReal_mul] at h'
    simpa only [Complex.sub_re] using h'
  -- each square is a combination of the three kernels
  have pp : ∀ i, (Gp S t (Z.γ i - x₁) ^ 2).re = (a i + b i) + 2 * E * c i := fun i => by
    have := ptrace i; have := pdiff i; linarith
  have pm : ∀ i, (Gm S t (Z.γ i - x₁) ^ 2).re = (a i + b i) - 2 * E * c i := fun i => by
    have := ptrace i; have := pdiff i; linarith
  have sab := sa.add sb
  have s2c := sc.mul_left (2 * E)
  have tp : Q Z.γ (fun z => Gp S t (z - x₁)) = (∑' i, a i) + (∑' i, b i) + 2 * E * ∑' i, c i := by
    unfold Q
    simp_rw [pp]
    rw [(sab).tsum_add s2c, sa.tsum_add sb, tsum_mul_left]
  have tm : Q Z.γ (fun z => Gm S t (z - x₁)) = (∑' i, a i) + (∑' i, b i) - 2 * E * ∑' i, c i := by
    unfold Q
    simp_rw [pm]
    rw [(sab).tsum_sub s2c, sa.tsum_add sb, tsum_mul_left]
  have ka : k Z.γ S (x₁ + t) = ∑' i, a i := rfl
  have kb : k Z.γ S (x₁ - t) = ∑' i, b i := rfl
  have kc : k Z.γ S x₁ = ∑' i, c i := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [tp, tm, ka, kb]; ring
  · rw [ka, kb, ← sa.tsum_sub sb]
    exact tsum_congr pcross
  · rw [tp, tm, kc]; ring


end Series

/-! ## Part 3. Pencils: a simultaneous diagonalisation, and the counts it gives -/

section Pencil

open Matrix


variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The quadratic form of a matrix. -/
def quad (A : Matrix n n ℝ) (v : n → ℝ) : ℝ := v ⬝ᵥ A *ᵥ v

/-- `lam` is the spectrum of the pencil `(W, Γ)`, with a `Γ`-orthonormal basis of eigenvectors, the
columns of `P`. -/
def IsPencilDiag (W Γ P : Matrix n n ℝ) (lam : n → ℝ) : Prop :=
  Pᵀ * Γ * P = 1 ∧ W * P = Γ * P * diagonal lam

omit [DecidableEq n] in
lemma quad_mulVec (A P : Matrix n n ℝ) (x : n → ℝ) : quad A (P *ᵥ x) = quad (Pᵀ * A * P) x := by
  unfold quad
  have h : (Pᵀ * A * P) *ᵥ x = Pᵀ *ᵥ (A *ᵥ (P *ᵥ x)) := by
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [h, Matrix.dotProduct_mulVec x Pᵀ, Matrix.vecMul_transpose]

lemma IsPencilDiag.diag {W Γ P : Matrix n n ℝ} {lam : n → ℝ} (h : IsPencilDiag W Γ P lam) :
    Pᵀ * W * P = diagonal lam := by
  rw [Matrix.mul_assoc, h.2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h.1, Matrix.one_mul]

lemma IsPencilDiag.isUnit {W Γ P : Matrix n n ℝ} {lam : n → ℝ} (h : IsPencilDiag W Γ P lam) :
    IsUnit P :=
  IsUnit.of_mul_eq_one_right (Pᵀ * Γ) h.1

lemma quad_one (x : n → ℝ) : quad (1 : Matrix n n ℝ) x = ∑ k, x k ^ 2 := by
  simp [quad, dotProduct, sq]

lemma quad_diagonal (lam x : n → ℝ) : quad (diagonal lam) x = ∑ k, lam k * x k ^ 2 := by
  simp only [quad, dotProduct, mulVec_diagonal]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- Extension by zero from a subset of the coordinates. -/
def extZero (s : Finset n) : (s → ℝ) →ₗ[ℝ] (n → ℝ) where
  toFun y k := if h : k ∈ s then y ⟨k, h⟩ else 0
  map_add' y z := by funext k; by_cases h : k ∈ s <;> simp [h]
  map_smul' a y := by funext k; by_cases h : k ∈ s <;> simp [h]

omit [Fintype n] in
lemma extZero_injective (s : Finset n) : Function.Injective (extZero s) := by
  intro y z h
  funext k
  have := congrFun h k.1
  simpa [extZero, k.2] using this

/-- The span of the eigenvectors indexed by `s`. -/
def eigenSpan (P : Matrix n n ℝ) (s : Finset n) : Submodule ℝ (n → ℝ) :=
  LinearMap.range (P.mulVecLin ∘ₗ extZero s)

lemma finrank_eigenSpan {P : Matrix n n ℝ} (hP : IsUnit P) (s : Finset n) :
    Module.finrank ℝ (eigenSpan P s) = s.card := by
  have hinj : Function.Injective (P.mulVecLin ∘ₗ extZero s) := by
    rw [LinearMap.coe_comp]
    exact (Matrix.mulVec_injective_iff_isUnit.2 hP).comp (extZero_injective s)
  rw [eigenSpan, LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card,
    Fintype.card_coe]

/-- The values of the two forms on an eigenvector combination. -/
lemma quads_of_mem {W Γ P : Matrix n n ℝ} {lam : n → ℝ} (h : IsPencilDiag W Γ P lam) (x : n → ℝ) :
    quad W (P *ᵥ x) = ∑ k, lam k * x k ^ 2 ∧ quad Γ (P *ᵥ x) = ∑ k, x k ^ 2 := by
  rw [quad_mulVec, quad_mulVec, h.diag, h.1, quad_diagonal, quad_one]
  exact ⟨rfl, rfl⟩

/-- Every value of the pencil lies in `[−1, 1]` when the form is bounded by `Γ`. -/
theorem pencil_bound {W Γ P : Matrix n n ℝ} {lam : n → ℝ} (h : IsPencilDiag W Γ P lam)
    (hb : ∀ v, |quad W v| ≤ quad Γ v) (k : n) : lam k ∈ Set.Icc (-1 : ℝ) 1 := by
  obtain ⟨h1, h2⟩ := quads_of_mem h (Pi.single k 1)
  have e1 : ∑ j, lam j * (Pi.single k (1 : ℝ) : n → ℝ) j ^ 2 = lam k := by
    rw [Finset.sum_eq_single k] <;> simp +contextual
  have e2 : ∑ j, (Pi.single k (1 : ℝ) : n → ℝ) j ^ 2 = 1 := by
    rw [Finset.sum_eq_single k] <;> simp +contextual
  have := abs_le.mp (hb (P *ᵥ Pi.single k 1))
  rw [h1, h2, e1, e2] at this
  exact ⟨this.1, this.2⟩

/-- The number of negative values is at most any bound on the negative definite subspaces. -/
theorem pencil_neg_count {W Γ P : Matrix n n ℝ} {lam : n → ℝ} (h : IsPencilDiag W Γ P lam) (r : ℕ)
    (hV : ∀ V : Submodule ℝ (n → ℝ), (∀ v ∈ V, v ≠ 0 → quad W v < 0) → Module.finrank ℝ V ≤ r) :
    (Finset.univ.filter fun k => lam k < 0).card ≤ r := by
  classical
  set s := Finset.univ.filter fun k => lam k < 0 with hs
  rw [← finrank_eigenSpan h.isUnit s]
  refine hV _ ?_
  rintro v ⟨y, rfl⟩ hv
  simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply] at hv ⊢
  rw [(quads_of_mem h (extZero s y)).1]
  have hne : extZero s y ≠ 0 := fun e => hv (by rw [e, Matrix.mulVec_zero])
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hne
  have hks : k ∈ s := by
    by_contra hn
    exact hk (by simp [extZero, hn])
  have hl : lam k < 0 := (Finset.mem_filter.mp hks).2
  refine Finset.sum_neg' (fun j _ => ?_) ⟨k, Finset.mem_univ k, ?_⟩
  · by_cases hj : j ∈ s
    · exact mul_nonpos_of_nonpos_of_nonneg (Finset.mem_filter.mp hj).2.le (sq_nonneg _)
    · simp [extZero, hj]
  · exact mul_neg_of_neg_of_pos hl (by have : extZero s y k ≠ 0 := hk; positivity)

/-- Courant–Fischer, the direction needed: a subspace on which the quotient is `≤ μ` has dimension at
most the number of values `≤ μ`. -/
theorem pencil_low_count {W Γ P : Matrix n n ℝ} {lam : n → ℝ} (h : IsPencilDiag W Γ P lam)
    (V : Submodule ℝ (n → ℝ)) (μ : ℝ) (hV : ∀ v ∈ V, quad W v ≤ μ * quad Γ v) :
    Module.finrank ℝ V ≤ (Finset.univ.filter fun k => lam k ≤ μ).card := by
  classical
  set s := Finset.univ.filter fun k => ¬ lam k ≤ μ with hs
  have hdis : Disjoint V (eigenSpan P s) := by
    rw [Submodule.disjoint_def]
    rintro v hvV ⟨y, rfl⟩
    simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply] at hvV ⊢
    by_contra hv
    have hne : extZero s y ≠ 0 := fun e => hv (by rw [e, Matrix.mulVec_zero])
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hne
    have hks : k ∈ s := by
      by_contra hn
      exact hk (by simp [extZero, hn])
    have hle := hV _ hvV
    rw [(quads_of_mem h _).1, (quads_of_mem h _).2, Finset.mul_sum, ← sub_nonpos,
      ← Finset.sum_sub_distrib] at hle
    have hpos : 0 < ∑ j, (lam j * extZero s y j ^ 2 - μ * extZero s y j ^ 2) := by
      refine Finset.sum_pos' (fun j _ => ?_) ⟨k, Finset.mem_univ k, ?_⟩
      · by_cases hj : j ∈ s
        · have : μ < lam j := not_le.mp (Finset.mem_filter.mp hj).2
          nlinarith [sq_nonneg (extZero s y j)]
        · simp [extZero, hj]
      · have h1 : μ < lam k := not_le.mp (Finset.mem_filter.mp hks).2
        have h2 : 0 < extZero s y k ^ 2 := by have : extZero s y k ≠ 0 := hk; positivity
        nlinarith
    linarith
  have hdim := Submodule.finrank_add_finrank_le_of_disjoint hdis
  rw [finrank_eigenSpan h.isUnit, Module.finrank_fintype_fun_eq_card] at hdim
  have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset n)) (fun k => lam k ≤ μ)
  rw [Finset.card_univ] at hc
  have hs' : (Finset.univ.filter fun a => ¬ lam a ≤ μ).card = s.card := rfl
  omega

lemma IsPencilDiag.neg {W Γ P : Matrix n n ℝ} {lam : n → ℝ} (h : IsPencilDiag W Γ P lam) :
    IsPencilDiag (-W) Γ P (-lam) := by
  refine ⟨h.1, ?_⟩
  rw [Matrix.neg_mul, h.2]
  show -(Γ * P * diagonal lam) = Γ * P * diagonal (fun i => -lam i)
  rw [← Matrix.diagonal_neg, Matrix.mul_neg]

omit [DecidableEq n] in
lemma quad_neg (A : Matrix n n ℝ) (v : n → ℝ) : quad (-A) v = -quad A v := by
  simp [quad, Matrix.neg_mulVec]

/-- The same, for the values `≥ μ`. -/
theorem pencil_high_count {W Γ P : Matrix n n ℝ} {lam : n → ℝ} (h : IsPencilDiag W Γ P lam)
    (V : Submodule ℝ (n → ℝ)) (μ : ℝ) (hV : ∀ v ∈ V, μ * quad Γ v ≤ quad W v) :
    Module.finrank ℝ V ≤ (Finset.univ.filter fun k => μ ≤ lam k).card := by
  have := pencil_low_count h.neg V (-μ) (fun v hv => by
    rw [quad_neg]; have := hV v hv; linarith)
  simpa only [Pi.neg_apply, neg_le_neg_iff] using this

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator in
/-- Mathlib's `Matrix.posDef_iff_eq_conjTranspose_mul_self` (deprecated since 2025-09-28), restated
through its non-deprecated replacement; no new content. -/
private theorem posDef_eq_conjTranspose_mul_self {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℝ} (hA : A.PosDef) : ∃ B : Matrix m m ℝ, IsUnit B ∧ A = Bᴴ * B :=
  (Matrix.isStrictlyPositive_iff_posDef.symm.trans CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self).mp hA

/-- **The spectrum of a pencil exists.** -/
theorem exists_pencilDiag {W Γ : Matrix n n ℝ} (hW : Wᵀ = W) (hΓ : Γ.PosDef) :
    ∃ P lam, IsPencilDiag W Γ P lam := by
  obtain ⟨B, hB, rfl⟩ := posDef_eq_conjTranspose_mul_self hΓ
  rw [Matrix.conjTranspose_eq_transpose_of_trivial]
  obtain ⟨B', hB1, hB2⟩ : ∃ B' : Matrix n n ℝ, B' * B = 1 ∧ B * B' = 1 := by
    obtain ⟨u, rfl⟩ := hB
    exact ⟨(u⁻¹ : (Matrix n n ℝ)ˣ), u.inv_mul, u.mul_inv⟩
  set H := B'ᵀ * W * B' with hH
  have hHh : H.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hH]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hW, Matrix.mul_assoc]
  set U : Matrix n n ℝ := (hHh.eigenvectorUnitary : Matrix n n ℝ) with hU
  have hUU : Uᵀ * U = 1 := by
    have := Unitary.coe_star_mul_self hHh.eigenvectorUnitary
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have hspec : H = U * diagonal hHh.eigenvalues * Uᵀ := by
    have := hHh.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] at this
    simpa [Function.comp_def] using this
  have hBt : Bᵀ * B'ᵀ = 1 := by rw [← Matrix.transpose_mul, hB1, Matrix.transpose_one]
  have hBt' : B'ᵀ * Bᵀ = 1 := by rw [← Matrix.transpose_mul, hB2, Matrix.transpose_one]
  have hWH : W = Bᵀ * H * B := by
    rw [hH]
    calc W = (Bᵀ * B'ᵀ) * W * (B' * B) := by rw [hBt, hB1, Matrix.one_mul, Matrix.mul_one]
      _ = Bᵀ * (B'ᵀ * W * B') * B := by simp only [Matrix.mul_assoc]
  refine ⟨B' * U, hHh.eigenvalues, ?_, ?_⟩
  · calc (B' * U)ᵀ * (Bᵀ * B) * (B' * U)
        = Uᵀ * (B'ᵀ * Bᵀ) * (B * B') * U := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hBt', hB2, Matrix.mul_one, Matrix.mul_one, hUU]
  · have e1 : Bᵀ * B * (B' * U) = Bᵀ * U := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc B, hB2, Matrix.one_mul]
    rw [e1]
    calc W * (B' * U) = Bᵀ * H * (B * B') * U := by rw [hWH]; simp only [Matrix.mul_assoc]
      _ = Bᵀ * (U * diagonal hHh.eigenvalues * Uᵀ) * U := by rw [hB2, Matrix.mul_one, ← hspec]
      _ = Bᵀ * U * diagonal hHh.eigenvalues * (Uᵀ * U) := by simp only [Matrix.mul_assoc]
      _ = Bᵀ * U * diagonal hHh.eigenvalues := by rw [hUU, Matrix.mul_one]

end Pencil

/-! ## Part 4. Theorem 4.2.a on the true spectrum

The pencil of the zeros themselves, with their multiplicities and infinitely many of them. -/

/-- **Named hypothesis, classical (Hadamard 1893; von Mangoldt 1895): `ζ` has zeros of arbitrarily high
ordinate.** Not in Mathlib, not in the contract `Spectrum`. It is the only input of `Γ ≻ 0` that is
not proved here. -/
def ZerosUnbounded (Z : Spectrum ι) : Prop := ∀ R : ℝ, ∃ i, R < (Z.γ i).re

section World

open Matrix


variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The real combination of translates of centres `c`, with coefficients `v`. -/
def Gv (S : ℝ) (c : n → ℝ) (v : n → ℝ) (z : ℂ) : ℂ := ∑ k, (v k : ℂ) * g S (z - c k)

lemma g_conj (S : ℝ) (w : ℂ) : g S ((starRingEnd ℂ) w) = (starRingEnd ℂ) (g S w) := by
  unfold g
  rw [← Complex.exp_conj]
  congr 1
  simp [map_div₀, map_pow, map_ofNat (starRingEnd ℂ) 2]

omit [DecidableEq n] in
lemma Gv_conj (S : ℝ) (c v : n → ℝ) (z : ℂ) :
    Gv S c v ((starRingEnd ℂ) z) = (starRingEnd ℂ) (Gv S c v z) := by
  unfold Gv
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, Complex.conj_ofReal, ← g_conj]
  simp

omit [DecidableEq n] in
lemma Gv_add (S : ℝ) (c v w : n → ℝ) (z : ℂ) : Gv S c (v + w) z = Gv S c v z + Gv S c w z := by
  unfold Gv
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [add_mul]

omit [DecidableEq n] in
lemma Gv_smul (S : ℝ) (c v : n → ℝ) (a : ℝ) (z : ℂ) : Gv S c (a • v) z = (a : ℂ) * Gv S c v z := by
  unfold Gv
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [mul_assoc]

lemma summable_gg (Z : Spectrum ι) (S : ℝ) (hS : 0 < S) (p q : ℝ) :
    Summable (fun i => ‖g S (Z.γ i - p)‖ * ‖g S (Z.γ i - q)‖) := by
  set E := Real.exp (1 / (8 * S ^ 2))
  have hu : 0 < 1 / (2 * S ^ 2) := by positivity
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun i => ?_)
    (((summable_gauss Z (1 / (2 * S ^ 2)) p hu).mul_left E).mul_right E)
  have h1 := norm_g_sub_le S p hS.ne' (Z.γ i) (Z.strip i)
  have h2 := norm_g_sub_le S q hS.ne' (Z.γ i) (Z.strip i)
  have h3 : ‖g S (Z.γ i - q)‖ ≤ E := h2.trans (mul_le_of_le_one_right (Real.exp_pos _).le
    (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ((Z.γ i).re - q), hu])))
  exact mul_le_mul h1 h3 (norm_nonneg _) (by positivity)

/-- `W`, on the true spectrum. -/
def Wm (Z : Spectrum ι) (S : ℝ) (c : n → ℝ) : Matrix n n ℝ :=
  Matrix.of fun k l => ∑' i, (g S (Z.γ i - c k) * g S (Z.γ i - c l)).re

/-- `Γ`, on the true spectrum. -/
def Gam (Z : Spectrum ι) (S : ℝ) (c : n → ℝ) : Matrix n n ℝ :=
  Matrix.of fun k l => ∑' i, ((starRingEnd ℂ) (g S (Z.γ i - c k)) * g S (Z.γ i - c l)).re

lemma summable_W_term (Z : Spectrum ι) (S : ℝ) (hS : 0 < S) (p q : ℝ) :
    Summable (fun i => (g S (Z.γ i - p) * g S (Z.γ i - q)).re) :=
  Summable.of_norm_bounded (summable_gg Z S hS p q) fun i => by
    rw [Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans (by rw [norm_mul])

lemma summable_Gam_term (Z : Spectrum ι) (S : ℝ) (hS : 0 < S) (p q : ℝ) :
    Summable (fun i => ((starRingEnd ℂ) (g S (Z.γ i - p)) * g S (Z.γ i - q)).re) :=
  Summable.of_norm_bounded (summable_gg Z S hS p q) fun i => by
    rw [Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans (by rw [norm_mul, Complex.norm_conj])

omit [DecidableEq n] in
lemma Gv_sq_re (S : ℝ) (c v : n → ℝ) (z : ℂ) :
    ((Gv S c v z) ^ 2).re = ∑ k, ∑ l, v k * v l * (g S (z - c k) * g S (z - c l)).re := by
  unfold Gv
  rw [sq, Finset.sum_mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have e : ((v k : ℂ) * g S (z - c k)) * ((v l : ℂ) * g S (z - c l))
      = ((v k * v l : ℝ) : ℂ) * (g S (z - c k) * g S (z - c l)) := by push_cast; ring
  rw [e, Complex.re_ofReal_mul]

omit [DecidableEq n] in
lemma Gv_norm_sq (S : ℝ) (c v : n → ℝ) (z : ℂ) :
    ‖Gv S c v z‖ ^ 2
      = ∑ k, ∑ l, v k * v l * ((starRingEnd ℂ) (g S (z - c k)) * g S (z - c l)).re := by
  have h0 : ‖Gv S c v z‖ ^ 2 = ((starRingEnd ℂ) (Gv S c v z) * Gv S c v z).re := by
    rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [h0]
  unfold Gv
  rw [map_sum, Finset.sum_mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_mul, Complex.conj_ofReal]
  have e : ((v k : ℂ) * (starRingEnd ℂ) (g S (z - c k))) * ((v l : ℂ) * g S (z - c l))
      = ((v k * v l : ℝ) : ℂ) * ((starRingEnd ℂ) (g S (z - c k)) * g S (z - c l)) := by
    push_cast; ring
  rw [e, Complex.re_ofReal_mul]

omit [DecidableEq n] in
lemma summable_Gv_norm (Z : Spectrum ι) (S : ℝ) (hS : 0 < S) (c v : n → ℝ) :
    Summable (fun i => ‖Gv S c v (Z.γ i)‖ ^ 2) := by
  simp_rw [Gv_norm_sq]
  exact summable_sum fun k _ => summable_sum fun l _ =>
    (summable_Gam_term Z S hS (c k) (c l)).mul_left _

omit [DecidableEq n] in
lemma summable_Gv_sq (Z : Spectrum ι) (S : ℝ) (hS : 0 < S) (c v : n → ℝ) :
    Summable (fun i => ((Gv S c v (Z.γ i)) ^ 2).re) := by
  simp_rw [Gv_sq_re]
  exact summable_sum fun k _ => summable_sum fun l _ =>
    (summable_W_term Z S hS (c k) (c l)).mul_left _

omit [DecidableEq n] in
/-- `vᵀWv` is the smoothed density of the combination. -/
theorem quad_Wm (Z : Spectrum ι) (S : ℝ) (hS : 0 < S) (c v : n → ℝ) :
    quad (Wm Z S c) v = Q Z.γ (Gv S c v) := by
  unfold Q
  simp_rw [Gv_sq_re]
  rw [Summable.tsum_finsetSum fun k _ => summable_sum fun l _ =>
    (summable_W_term Z S hS (c k) (c l)).mul_left _]
  simp only [quad, dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Summable.tsum_finsetSum fun l _ => (summable_W_term Z S hS (c k) (c l)).mul_left _]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [tsum_mul_left]
  simp [Wm]
  ring

omit [DecidableEq n] in
/-- `vᵀΓv` is the squared norm of the combination. -/
theorem quad_Gam (Z : Spectrum ι) (S : ℝ) (hS : 0 < S) (c v : n → ℝ) :
    quad (Gam Z S c) v = ∑' i, ‖Gv S c v (Z.γ i)‖ ^ 2 := by
  simp_rw [Gv_norm_sq]
  rw [Summable.tsum_finsetSum fun k _ => summable_sum fun l _ =>
    (summable_Gam_term Z S hS (c k) (c l)).mul_left _]
  simp only [quad, dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Summable.tsum_finsetSum fun l _ => (summable_Gam_term Z S hS (c k) (c l)).mul_left _]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [tsum_mul_left]
  simp [Gam]
  ring

omit [Fintype n] [DecidableEq n] in
/-- `W` is symmetric. -/
theorem Wm_symm (Z : Spectrum ι) (S : ℝ) (c : n → ℝ) : (Wm Z S c)ᵀ = Wm Z S c := by
  ext k l
  simp only [Matrix.transpose_apply, Wm, Matrix.of_apply]
  exact tsum_congr fun i => by rw [mul_comm]

omit [Fintype n] [DecidableEq n] in
/-- **`W_kl` is the smoothed density at the midpoint**, damped by the heat factor. -/
theorem Wm_apply (Z : Spectrum ι) (S : ℝ) (hS : S ≠ 0) (c : n → ℝ) (k' l : n) :
    Wm Z S c k' l = Real.exp (-((c k' - c l) / 2) ^ 2 / S ^ 2) * k Z.γ S ((c k' + c l) / 2) := by
  simp only [Wm, Matrix.of_apply, k]
  rw [← tsum_mul_left]
  refine tsum_congr fun i => ?_
  have hm := TwoLevels.g_mul S ((c k' - c l) / 2) hS (Z.γ i - ((c k' + c l) / 2 : ℝ))
  have e1 : Z.γ i - ((c k' + c l) / 2 : ℝ) - (((c k' - c l) / 2 : ℝ) : ℂ) = Z.γ i - c k' := by
    push_cast; ring
  have e2 : Z.γ i - ((c k' + c l) / 2 : ℝ) + (((c k' - c l) / 2 : ℝ) : ℂ) = Z.γ i - c l := by
    push_cast; ring
  rw [e1, e2] at hm
  have hc : g S (Z.γ i - c k') * g S (Z.γ i - c l)
      = ((Real.exp (-((c k' - c l) / 2) ^ 2 / S ^ 2) : ℝ) : ℂ)
        * Complex.exp (-((Z.γ i - ((c k' + c l) / 2 : ℝ)) ^ 2) / (S : ℂ) ^ 2) := by
    have := hm
    unfold TwoLevels.g TwoLevels.kk at this
    unfold g
    rw [this]
    push_cast
    congr 2
  rw [hc, Complex.re_ofReal_mul]

/-- `‖g_S(z − p)‖` in closed form. -/
lemma norm_g_eq (S p : ℝ) (z : ℂ) :
    ‖g S (z - p)‖ = Real.exp ((z.im ^ 2 - (z.re - p) ^ 2) / (2 * S ^ 2)) := by
  have e : -((z - p) ^ 2) / (2 * (S : ℂ) ^ 2) = ((-(1 / (2 * S ^ 2)) : ℝ) : ℂ) * (z - p) ^ 2 := by
    push_cast; ring
  rw [g, Complex.norm_exp, e, Complex.re_ofReal_mul]
  congr 1
  have hre : ((z - p) ^ 2).re = (z.re - p) ^ 2 - z.im ^ 2 := by
    simp [sq, Complex.mul_re]
  rw [hre]
  ring

/-- **A nonzero combination does not vanish on all the zeros.** The largest centre dominates far to the
right, whatever the deviation, and there are zeros arbitrarily far to the right. -/
theorem exists_Gv_ne (Z : Spectrum ι) (hZ : ZerosUnbounded Z) (S : ℝ) (hS : 0 < S) (c : n → ℝ)
    (hc : Function.Injective c) (v : n → ℝ) (hv : v ≠ 0) : ∃ i, Gv S c v (Z.γ i) ≠ 0 := by
  classical
  have hS2 : 0 < S ^ 2 := by positivity
  set s := Finset.univ.filter fun k => v k ≠ 0 with hs
  have hne : s.Nonempty := by
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hv
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image s c hne
  have hvm : v m ≠ 0 := (Finset.mem_filter.mp hm).2
  set φ : n → ℝ → ℝ := fun k x =>
    |v k| * Real.exp ((c k - c m) * (2 * x - c m - c k) / (2 * S ^ 2)) with hφ
  have hlim : ∀ k ∈ Finset.univ.erase m, Filter.Tendsto (φ k) Filter.atTop (nhds 0) := by
    intro k hk
    by_cases hk0 : v k = 0
    · simp [hφ, hk0]
    have hkm : k ≠ m := (Finset.mem_erase.mp hk).1
    have hlt : c k < c m := lt_of_le_of_ne
      (hmax k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk0⟩)) (fun e => hkm (hc e))
    have ha : (c k - c m) / S ^ 2 < 0 := div_neg_of_neg_of_pos (by linarith) hS2
    have h1 : Filter.Tendsto (fun x : ℝ => (c k - c m) / S ^ 2 * x) Filter.atTop Filter.atBot :=
      Filter.tendsto_id.const_mul_atTop_of_neg ha
    have h2 := Filter.tendsto_atBot_add_const_right Filter.atTop
      (-(c k - c m) * (c m + c k) / (2 * S ^ 2)) h1
    have h3 := (Real.tendsto_exp_atBot.comp h2).const_mul |v k|
    rw [mul_zero] at h3
    refine h3.congr fun x => ?_
    simp only [hφ, Function.comp_apply]
    congr 2
    field_simp
    ring
  have hsum : Filter.Tendsto (fun x => ∑ k ∈ Finset.univ.erase m, φ k x) Filter.atTop (nhds 0) := by
    have := tendsto_finset_sum _ hlim
    simpa using this
  have hev := hsum.eventually (gt_mem_nhds (abs_pos.mpr hvm))
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp hev
  obtain ⟨i, hi⟩ := hZ R
  refine ⟨i, fun h0 => ?_⟩
  have hx := hR _ hi.le
  set z := Z.γ i with hz
  have hgm : 0 < ‖g S (z - c m)‖ := by
    rw [norm_pos_iff]; exact Complex.exp_ne_zero _
  have hterm : ∀ k, ‖(v k : ℂ) * g S (z - c k)‖ = φ k z.re * ‖g S (z - c m)‖ := by
    intro k
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_g_eq, norm_g_eq]
    simp only [hφ]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    field_simp
    ring
  have hsplit : (v m : ℂ) * g S (z - c m) + ∑ k ∈ Finset.univ.erase m, (v k : ℂ) * g S (z - c k)
      = ∑ k, (v k : ℂ) * g S (z - c k) :=
    Finset.add_sum_erase Finset.univ (fun k => (v k : ℂ) * g S (z - c k)) (Finset.mem_univ m)
  unfold Gv at h0
  rw [h0] at hsplit
  have heq : ‖(v m : ℂ) * g S (z - c m)‖
      = ‖∑ k ∈ Finset.univ.erase m, (v k : ℂ) * g S (z - c k)‖ := by
    rw [eq_neg_of_add_eq_zero_left hsplit, norm_neg]
  have hle : ‖∑ k ∈ Finset.univ.erase m, (v k : ℂ) * g S (z - c k)‖
      ≤ (∑ k ∈ Finset.univ.erase m, φ k z.re) * ‖g S (z - c m)‖ := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun k _ => (hterm k).le
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at heq
  have := mul_lt_mul_of_pos_right hx hgm
  linarith

/-- **4.2.a, `Γ ≻ 0`.** -/
theorem Gam_posDef (Z : Spectrum ι) (hZ : ZerosUnbounded Z) (S : ℝ) (hS : 0 < S) (c : n → ℝ)
    (hc : Function.Injective c) : (Gam Z S c).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv => ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext k l
    simp only [Matrix.transpose_apply, Gam, Matrix.of_apply]
    refine tsum_congr fun i => ?_
    rw [← Complex.conj_re, map_mul, Complex.conj_conj, mul_comm]
  · have hq : star v ⬝ᵥ Gam Z S c *ᵥ v = quad (Gam Z S c) v := by
      simp [quad, star_trivial]
    rw [hq, quad_Gam Z S hS]
    obtain ⟨i, hi⟩ := exists_Gv_ne Z hZ S hS c hc v hv
    exact (summable_Gv_norm Z S hS c v).tsum_pos (fun _ => by positivity) i (by positivity)

omit [DecidableEq n] in
/-- `|vᵀWv| ≤ vᵀΓv`: the mirror is unitary. -/
theorem quad_abs_le (Z : Spectrum ι) (S : ℝ) (hS : 0 < S) (c v : n → ℝ) :
    |quad (Wm Z S c) v| ≤ quad (Gam Z S c) v := by
  rw [quad_Wm Z S hS, quad_Gam Z S hS]
  exact form_abs_le Z.γ _ (summable_Gv_norm Z S hS c v)

/-- The distinct ordinates of the upper half of the zeros off the line: one for each pair `{γ, γ̄}`. -/
def offUpper (γ : ι → ℂ) : Set ℂ := {z | 0 < z.im ∧ ∃ i, γ i = z}

omit [DecidableEq n] in
/-- **At most `r` negative directions, on the true spectrum, with `r` counting distinct pairs.** A
combination whose values are all real has a nonnegative smoothed density. -/
theorem neg_index_le (Z : Spectrum ι) (S : ℝ) (_hS : 0 < S) (c : n → ℝ)
    (hfin : (offUpper Z.γ).Finite) (V : Submodule ℝ (n → ℝ))
    (hneg : ∀ v ∈ V, v ≠ 0 → Q Z.γ (Gv S c v) < 0) :
    Module.finrank ℝ V ≤ hfin.toFinset.card := by
  classical
  let L : (n → ℝ) →ₗ[ℝ] (hfin.toFinset → ℝ) :=
    { toFun := fun v z => (Gv S c v z.1).im
      map_add' := fun v w => by funext z; simp [Gv_add]
      map_smul' := fun a v => by funext z; simp [Gv_smul] }
  have hinj : Function.Injective (L ∘ₗ V.subtype) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨v, hv⟩ h
    by_contra hne
    have hv0 : v ≠ 0 := fun e => hne (Subtype.ext e)
    have hup : ∀ i, 0 < (Z.γ i).im → (Gv S c v (Z.γ i)).im = 0 := fun i hi => by
      have hm : Z.γ i ∈ hfin.toFinset := by
        rw [Set.Finite.mem_toFinset]; exact ⟨hi, i, rfl⟩
      exact congrFun h ⟨Z.γ i, hm⟩
    have hall : ∀ i, (Gv S c v (Z.γ i)).im = 0 := by
      intro i
      rcases lt_trichotomy (Z.γ i).im 0 with hl | he | hg'
      · obtain ⟨j, hj⟩ := Z.conj i
        have h1 := hup j (by rw [hj, Complex.conj_im]; linarith)
        rw [hj, Gv_conj, Complex.conj_im] at h1
        linarith
      · have hz : (starRingEnd ℂ) (Z.γ i) = Z.γ i := Complex.conj_eq_iff_im.mpr he
        have h1 := Gv_conj S c v (Z.γ i)
        rw [hz] at h1
        exact Complex.conj_eq_iff_im.mp h1.symm
      · exact hup i hg'
    have hQ : 0 ≤ Q Z.γ (Gv S c v) := by
      refine tsum_nonneg fun i => ?_
      have : ((Gv S c v (Z.γ i)) ^ 2).re = (Gv S c v (Z.γ i)).re ^ 2 := by
        rw [sq, Complex.mul_re, hall i]; ring
      rw [this]
      positivity
    exact absurd (hneg v hv hv0) (not_lt.mpr hQ)
  have := LinearMap.finrank_le_finrank_of_injective hinj
  rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at this

variable {R P : Type*} [Fintype R] [Fintype P] [DecidableEq R] [DecidableEq P]

/-- The evaluation at a finite, conjugation-stable set of zeros `ρ`: `P₀A`. -/
def evalA (S : ℝ) (c : n → ℝ) (ρ : R ⊕ (P × Bool) → ℂ) : (n → ℝ) →ₗ[ℝ] (R ⊕ (P × Bool) → ℂ) where
  toFun v j := Gv S c v (ρ j)
  map_add' v w := by funext j; simp [Gv_add]
  map_smul' a v := by
    funext j
    show Gv S c (a • v) (ρ j) = a • Gv S c v (ρ j)
    rw [Gv_smul, Complex.real_smul]

omit [Fintype R] [Fintype P] [DecidableEq R] [DecidableEq P] [DecidableEq n] in
lemma evalA_mem (S : ℝ) (c : n → ℝ) (ρ : R ⊕ (P × Bool) → ℂ)
    (hρ : ∀ j, ρ (sCj j) = (starRingEnd ℂ) (ρ j)) (v : n → ℝ) : evalA S c ρ v ∈ sFix R P := by
  intro j
  show Gv S c v (ρ (sCj j)) = star (Gv S c v (ρ j))
  rw [hρ, Gv_conj]
  rfl

lemma sInP_univ : sInP (Finset.univ : Finset R) (Finset.univ : Finset P) = LinearMap.id := by
  ext x j
  rcases j with a | ⟨q, b⟩; simp [sInP, sInZ]

/-- The part of the norm outside `Z₀`. -/
def tailN (Z : Spectrum ι) (S : ℝ) (c : n → ℝ) (ρ : R ⊕ (P × Bool) → ℂ) (v : n → ℝ) (i : ι) : ℝ :=
  open Classical in if Z.γ i ∈ Set.range ρ then 0 else ‖Gv S c v (Z.γ i)‖ ^ 2

omit [DecidableEq n] [DecidableEq R] [DecidableEq P] in
lemma tailN_nonneg (Z : Spectrum ι) (S : ℝ) (c : n → ℝ) (ρ : R ⊕ (P × Bool) → ℂ) (v : n → ℝ) (i : ι) :
    0 ≤ tailN Z S c ρ v i := by
  unfold tailN; split_ifs <;> positivity

omit [DecidableEq n] [DecidableEq R] [DecidableEq P] in
lemma tailN_le (Z : Spectrum ι) (S : ℝ) (c : n → ℝ) (ρ : R ⊕ (P × Bool) → ℂ) (v : n → ℝ) (i : ι) :
    tailN Z S c ρ v i ≤ ‖Gv S c v (Z.γ i)‖ ^ 2 := by
  unfold tailN; split_ifs <;> first | positivity | exact le_rfl

omit [DecidableEq R] [DecidableEq P] [DecidableEq n] in
lemma summable_tailN (Z : Spectrum ι) (S : ℝ) (hS : 0 < S) (c : n → ℝ) (ρ : R ⊕ (P × Bool) → ℂ)
    (v : n → ℝ) : Summable (tailN Z S c ρ v) :=
  Summable.of_nonneg_of_le (tailN_nonneg Z S c ρ v) (tailN_le Z S c ρ v) (summable_Gv_norm Z S hS c v)

omit [DecidableEq n] in
/-- **4.2.a, the count near `−1`, on the true spectrum.** -/
theorem world_minus (Z : Spectrum ι) (S : ℝ) (hS : 0 < S) (c : n → ℝ) (ρ : R ⊕ (P × Bool) → ℂ)
    (hρ : ∀ j, ρ (sCj j) = (starRingEnd ℂ) (ρ j))
    (hsurj : ∀ y ∈ sFix R P, ∃ v, evalA S c ρ v = y)
    (U' : Submodule ℝ (n → ℝ)) (hU : IsCompl U' (LinearMap.ker (evalA S c ρ)))
    (ε : ℝ) (hε : ∀ v ∈ U', ∑' i, tailN Z S c ρ v i ≤ ε * ∑' i, ‖Gv S c v (Z.γ i)‖ ^ 2) :
    ∃ V : Submodule ℝ (n → ℝ), V ≤ U' ∧ Module.finrank ℝ V = Fintype.card P ∧
      ∀ v ∈ V, Q Z.γ (Gv S c v) ≤ (-1 + 2 * ε) * ∑' i, ‖Gv S c v (Z.γ i)‖ ^ 2 := by
  have hA := evalA_mem S c ρ hρ
  obtain ⟨V, hVU, hdim, hV⟩ := rigidity_minus (R := R) (P := P) (evalA S c ρ) hA Finset.univ Finset.univ
    (fun y hy _ => by
      obtain ⟨v, hv⟩ := hsurj y hy
      exact ⟨v, by rw [sInP_univ]; exact hv⟩)
    U' (by rw [sInP_univ, LinearMap.id_comp]; exact hU) 0
    (fun v _ => by rw [sInP_univ]; simp [sNorm])
  refine ⟨V, hVU, by rw [hdim, Finset.card_univ], fun v hv => ?_⟩
  -- on `V`, the values at `Z₀` are purely imaginary
  have hre : ∀ j, (Gv S c v (ρ j)).re = 0 := by
    have h := hV v hv
    rw [sForm_eq_smoothedDensity (hA v), mul_zero, add_zero] at h
    have hs : ∑ j, ((evalA S c ρ v j ^ 2).re + ‖evalA S c ρ v j‖ ^ 2) ≤ 0 := by
      rw [Complex.re_sum] at h
      unfold sNorm at h
      rw [Finset.sum_add_distrib]
      linarith
    have hnn : ∀ j ∈ Finset.univ, 0 ≤ (evalA S c ρ v j ^ 2).re + ‖evalA S c ρ v j‖ ^ 2 := by
      intro j _
      rw [Complex.sq_norm, Complex.normSq_apply, sq, Complex.mul_re]
      nlinarith [mul_self_nonneg (evalA S c ρ v j).re]
    have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp (le_antisymm hs (Finset.sum_nonneg hnn))
    intro j
    have h1 := hz j (Finset.mem_univ j)
    rw [Complex.sq_norm, Complex.normSq_apply, sq, Complex.mul_re] at h1
    have h2 : (evalA S c ρ v j).re = 0 := by nlinarith [mul_self_nonneg (evalA S c ρ v j).re]
    exact h2
  have hpt : ∀ i, ((Gv S c v (Z.γ i)) ^ 2).re
      ≤ -‖Gv S c v (Z.γ i)‖ ^ 2 + 2 * tailN Z S c ρ v i := by
    intro i
    set w := Gv S c v (Z.γ i) with hw
    have hn : ‖w‖ ^ 2 = w.re * w.re + w.im * w.im := by
      rw [Complex.sq_norm, Complex.normSq_apply]
    have hq : (w ^ 2).re = w.re * w.re - w.im * w.im := by rw [sq, Complex.mul_re]
    unfold tailN
    split_ifs with hin
    · obtain ⟨j, hj⟩ := hin
      have : w.re = 0 := by rw [hw, ← hj]; exact hre j
      rw [hq, hn, this]; simp
    · rw [hq, hn]; nlinarith [mul_self_nonneg w.re, mul_self_nonneg w.im]
  have hQ : Q Z.γ (Gv S c v) ≤ -(∑' i, ‖Gv S c v (Z.γ i)‖ ^ 2) + 2 * ∑' i, tailN Z S c ρ v i := by
    have hsn := summable_Gv_norm Z S hS c v
    have hst := summable_tailN Z S hS c ρ v
    calc Q Z.γ (Gv S c v) ≤ ∑' i, (-‖Gv S c v (Z.γ i)‖ ^ 2 + 2 * tailN Z S c ρ v i) :=
          (summable_Gv_sq Z S hS c v).tsum_le_tsum hpt (hsn.neg.add (hst.mul_left 2))
      _ = _ := by rw [hsn.neg.tsum_add (hst.mul_left 2), tsum_neg, tsum_mul_left]
  have := hε v (hVU hv)
  linarith

omit [DecidableEq n] in
/-- **4.2.a, the count near `+1`, on the true spectrum.** -/
theorem world_plus (Z : Spectrum ι) (S : ℝ) (hS : 0 < S) (c : n → ℝ) (ρ : R ⊕ (P × Bool) → ℂ)
    (hρ : ∀ j, ρ (sCj j) = (starRingEnd ℂ) (ρ j))
    (hsurj : ∀ y ∈ sFix R P, ∃ v, evalA S c ρ v = y)
    (U' : Submodule ℝ (n → ℝ)) (hU : IsCompl U' (LinearMap.ker (evalA S c ρ)))
    (ε : ℝ) (hε : ∀ v ∈ U', ∑' i, tailN Z S c ρ v i ≤ ε * ∑' i, ‖Gv S c v (Z.γ i)‖ ^ 2) :
    ∃ V : Submodule ℝ (n → ℝ), V ≤ U' ∧ Module.finrank ℝ V = Fintype.card R + Fintype.card P ∧
      ∀ v ∈ V, (1 - 2 * ε) * ∑' i, ‖Gv S c v (Z.γ i)‖ ^ 2 ≤ Q Z.γ (Gv S c v) := by
  have hA := evalA_mem S c ρ hρ
  obtain ⟨V, hVU, hdim, hV⟩ := rigidity_plus (R := R) (P := P) (evalA S c ρ) hA Finset.univ Finset.univ
    (fun y hy _ => by
      obtain ⟨v, hv⟩ := hsurj y hy
      exact ⟨v, by rw [sInP_univ]; exact hv⟩)
    U' (by rw [sInP_univ, LinearMap.id_comp]; exact hU) 0
    (fun v _ => by rw [sInP_univ]; simp [sNorm])
  refine ⟨V, hVU, by rw [hdim, Finset.card_univ, Finset.card_univ], fun v hv => ?_⟩
  have him : ∀ j, (Gv S c v (ρ j)).im = 0 := by
    have h := hV v hv
    rw [sForm_eq_smoothedDensity (hA v), mul_zero, sub_zero, one_mul] at h
    have hs : ∑ j, (‖evalA S c ρ v j‖ ^ 2 - (evalA S c ρ v j ^ 2).re) ≤ 0 := by
      rw [Complex.re_sum] at h
      unfold sNorm at h
      rw [Finset.sum_sub_distrib]
      linarith
    have hnn : ∀ j ∈ Finset.univ, 0 ≤ ‖evalA S c ρ v j‖ ^ 2 - (evalA S c ρ v j ^ 2).re := by
      intro j _
      rw [Complex.sq_norm, Complex.normSq_apply, sq, Complex.mul_re]
      nlinarith [mul_self_nonneg (evalA S c ρ v j).im]
    have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp (le_antisymm hs (Finset.sum_nonneg hnn))
    intro j
    have h1 := hz j (Finset.mem_univ j)
    rw [Complex.sq_norm, Complex.normSq_apply, sq, Complex.mul_re] at h1
    have h2 : (evalA S c ρ v j).im = 0 := by nlinarith [mul_self_nonneg (evalA S c ρ v j).im]
    exact h2
  have hpt : ∀ i, ‖Gv S c v (Z.γ i)‖ ^ 2 - 2 * tailN Z S c ρ v i ≤ ((Gv S c v (Z.γ i)) ^ 2).re := by
    intro i
    set w := Gv S c v (Z.γ i) with hw
    have hn : ‖w‖ ^ 2 = w.re * w.re + w.im * w.im := by
      rw [Complex.sq_norm, Complex.normSq_apply]
    have hq : (w ^ 2).re = w.re * w.re - w.im * w.im := by rw [sq, Complex.mul_re]
    unfold tailN
    split_ifs with hin
    · obtain ⟨j, hj⟩ := hin
      have : w.im = 0 := by rw [hw, ← hj]; exact him j
      rw [hq, hn, this]; simp
    · rw [hq, hn]; nlinarith [mul_self_nonneg w.re, mul_self_nonneg w.im]
  have hQ : (∑' i, ‖Gv S c v (Z.γ i)‖ ^ 2) - 2 * ∑' i, tailN Z S c ρ v i ≤ Q Z.γ (Gv S c v) := by
    have hsn := summable_Gv_norm Z S hS c v
    have hst := summable_tailN Z S hS c ρ v
    calc (∑' i, ‖Gv S c v (Z.γ i)‖ ^ 2) - 2 * ∑' i, tailN Z S c ρ v i
        = ∑' i, (‖Gv S c v (Z.γ i)‖ ^ 2 - 2 * tailN Z S c ρ v i) := by
          rw [hsn.tsum_sub (hst.mul_left 2), tsum_mul_left]
      _ ≤ _ := (hsn.sub (hst.mul_left 2)).tsum_le_tsum hpt (summable_Gv_sq Z S hS c v)
  have := hε v (hVU hv)
  linarith

/-- `τ` of the domination bound in the proof of Theorem 4.2.a. -/
def tauW (Z : Spectrum ι) (S : ℝ) (c : n → ℝ) (ρ : R ⊕ (P × Bool) → ℂ) : ℝ :=
  Real.exp (1 / (4 * S ^ 2)) * ∑' i,
    (open Classical in if Z.γ i ∈ Set.range ρ then 0
      else ∑ k, Real.exp (-((Z.γ i).re - c k) ^ 2 / S ^ 2))

omit [DecidableEq R] [DecidableEq P] [DecidableEq n] in
/-- `‖(1 − P₀)Av‖² ≤ τ ‖v‖²`: the domination bound. -/
theorem tail_le_tau (Z : Spectrum ι) (S : ℝ) (hS : 0 < S) (c v : n → ℝ) (ρ : R ⊕ (P × Bool) → ℂ) :
    ∑' i, tailN Z S c ρ v i ≤ tauW Z S c ρ * ∑ k, v k ^ 2 := by
  classical
  have hS2 : 0 < S ^ 2 := by positivity
  set E := Real.exp (1 / (4 * S ^ 2)) with hE
  set b : ι → ℝ := fun i => if Z.γ i ∈ Set.range ρ then 0
    else ∑ k, Real.exp (-((Z.γ i).re - c k) ^ 2 / S ^ 2) with hb
  have hu : 0 < 1 / S ^ 2 := by positivity
  have hsg : Summable (fun i => ∑ k, Real.exp (-((Z.γ i).re - c k) ^ 2 / S ^ 2)) :=
    summable_sum fun k _ => (summable_gauss Z (1 / S ^ 2) (c k) hu).congr fun i => by
      congr 1; ring
  have hsb : Summable b := by
    refine Summable.of_nonneg_of_le (fun i => ?_) (fun i => ?_) hsg
    · simp only [hb]; split_ifs
      · exact le_rfl
      · positivity
    · simp only [hb]; split_ifs
      · positivity
      · exact le_rfl
  have hpt : ∀ i, tailN Z S c ρ v i ≤ E * b i * ∑ k, v k ^ 2 := by
    intro i
    simp only [tailN, hb]
    split_ifs with hin
    · simp
    have hb1 := abs_lt.mp (Z.strip i)
    have him : (Z.γ i).im ^ 2 ≤ 1 / 4 := by nlinarith [hb1.1, hb1.2]
    have hg2 : ∀ k, ‖g S (Z.γ i - c k)‖ ^ 2 ≤ E * Real.exp (-((Z.γ i).re - c k) ^ 2 / S ^ 2) := by
      intro k
      rw [norm_g_eq, ← Real.exp_nat_mul, hE, ← Real.exp_add, Real.exp_le_exp]
      push_cast
      have e : 2 * (((Z.γ i).im ^ 2 - ((Z.γ i).re - c k) ^ 2) / (2 * S ^ 2))
          = (Z.γ i).im ^ 2 / S ^ 2 - ((Z.γ i).re - c k) ^ 2 / S ^ 2 := by field_simp
      have e2 : 1 / (4 * S ^ 2) + -((Z.γ i).re - c k) ^ 2 / S ^ 2
          = (1 / 4) / S ^ 2 - ((Z.γ i).re - c k) ^ 2 / S ^ 2 := by field_simp; ring
      rw [e, e2]
      have := div_le_div_of_nonneg_right him hS2.le
      linarith
    have hnorm : ‖Gv S c v (Z.γ i)‖ ≤ ∑ k, |v k| * ‖g S (Z.γ i - c k)‖ := by
      unfold Gv
      refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => |v k|)
      (fun k => ‖g S (Z.γ i - c k)‖)
    have h1 : ‖Gv S c v (Z.γ i)‖ ^ 2 ≤ (∑ k, |v k| * ‖g S (Z.γ i - c k)‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have h2 : ∑ k, ‖g S (Z.γ i - c k)‖ ^ 2 ≤ E * ∑ k, Real.exp (-((Z.γ i).re - c k) ^ 2 / S ^ 2) := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ => hg2 k
    simp only [sq_abs] at hcs
    have hv0 : 0 ≤ ∑ k, v k ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
    calc ‖Gv S c v (Z.γ i)‖ ^ 2 ≤ (∑ k, v k ^ 2) * ∑ k, ‖g S (Z.γ i - c k)‖ ^ 2 := h1.trans hcs
      _ ≤ (∑ k, v k ^ 2) * (E * ∑ k, Real.exp (-((Z.γ i).re - c k) ^ 2 / S ^ 2)) :=
          mul_le_mul_of_nonneg_left h2 hv0
      _ = _ := by ring
  have hmaj : Summable (fun i => E * b i * ∑ k, v k ^ 2) := (hsb.mul_left E).mul_right _
  calc ∑' i, tailN Z S c ρ v i ≤ ∑' i, E * b i * ∑ k, v k ^ 2 :=
        (summable_tailN Z S hS c ρ v).tsum_le_tsum hpt hmaj
    _ = tauW Z S c ρ * ∑ k, v k ^ 2 := by
        rw [tsum_mul_right, tsum_mul_left]
        rfl

omit [DecidableEq R] [DecidableEq P] [DecidableEq n] in
/-- **4.2.a, `ε ≤ τ/σ²`.** If `‖P₀Av‖² ≥ σ²‖v‖²` on `U′`, the fraction of the norm outside `Z₀` is at most
`τ/σ²` there. -/
theorem eps_le_tau (Z : Spectrum ι) (S : ℝ) (hS : 0 < S) (c : n → ℝ) (ρ : R ⊕ (P × Bool) → ℂ)
    (U' : Submodule ℝ (n → ℝ)) (σ : ℝ) (hσ : 0 < σ)
    (hP₀ : ∀ v ∈ U', σ ^ 2 * ∑ k, v k ^ 2
      ≤ ∑' i, (‖Gv S c v (Z.γ i)‖ ^ 2 - tailN Z S c ρ v i)) :
    ∀ v ∈ U', ∑' i, tailN Z S c ρ v i ≤ tauW Z S c ρ / σ ^ 2 * ∑' i, ‖Gv S c v (Z.γ i)‖ ^ 2 := by
  intro v hv
  have hσ2 : 0 < σ ^ 2 := by positivity
  have hsn := summable_Gv_norm Z S hS c v
  have hst := summable_tailN Z S hS c ρ v
  have hle : ∑' i, (‖Gv S c v (Z.γ i)‖ ^ 2 - tailN Z S c ρ v i) ≤ ∑' i, ‖Gv S c v (Z.γ i)‖ ^ 2 :=
    (hsn.sub hst).tsum_le_tsum (fun i => by linarith [tailN_nonneg Z S c ρ v i]) hsn
  have h1 := tail_le_tau Z S hS c v ρ
  have hτ : 0 ≤ tauW Z S c ρ := by
    unfold tauW
    refine mul_nonneg (Real.exp_pos _).le (tsum_nonneg fun i => ?_)
    split_ifs
    · exact le_rfl
    · positivity
  have h2 : ∑ k, v k ^ 2 ≤ (∑' i, ‖Gv S c v (Z.γ i)‖ ^ 2) / σ ^ 2 := by
    rw [le_div_iff₀ hσ2]
    linarith [hP₀ v hv]
  calc ∑' i, tailN Z S c ρ v i ≤ tauW Z S c ρ * ∑ k, v k ^ 2 := h1
    _ ≤ tauW Z S c ρ * ((∑' i, ‖Gv S c v (Z.γ i)‖ ^ 2) / σ ^ 2) := mul_le_mul_of_nonneg_left h2 hτ
    _ = _ := by ring

/-- **Theorem 4.2.a, on the true spectrum, in eigenvalues.** For any diagonalisation of the pencil,
which exists by `exists_pencilDiag`: the values are in `[−1, 1]`, at most `r` of them are negative,
`r` counting the distinct pairs; the counts near `±1` are `counts_true_spectrum`. -/
theorem rigidity_true_spectrum (Z : Spectrum ι) (hZ : ZerosUnbounded Z) (S : ℝ) (hS : 0 < S)
    (c : n → ℝ) (hc : Function.Injective c) :
    (∃ Pm lam, IsPencilDiag (Wm Z S c) (Gam Z S c) Pm lam) ∧
    ∀ (Pm : Matrix n n ℝ) (lam : n → ℝ), IsPencilDiag (Wm Z S c) (Gam Z S c) Pm lam →
      (∀ k, lam k ∈ Set.Icc (-1 : ℝ) 1) ∧
      (∀ hfin : (offUpper Z.γ).Finite,
        (Finset.univ.filter fun k => lam k < 0).card ≤ hfin.toFinset.card) := by
  refine ⟨exists_pencilDiag (Wm_symm Z S c) (Gam_posDef Z hZ S hS c hc), fun Pm lam h => ⟨?_, ?_⟩⟩
  · exact pencil_bound h (quad_abs_le Z S hS c)
  · intro hfin
    refine pencil_neg_count h _ fun V hV => neg_index_le Z S hS c hfin V fun v hv hv0 => ?_
    rw [← quad_Wm Z S hS]
    exact hV v hv hv0

/-- **The counts of Theorem 4.2.a, in eigenvalues.** -/
theorem counts_true_spectrum (Z : Spectrum ι) (S : ℝ) (hS : 0 < S) (c : n → ℝ)
    (ρ : R ⊕ (P × Bool) → ℂ) (hρ : ∀ j, ρ (sCj j) = (starRingEnd ℂ) (ρ j))
    (hsurj : ∀ y ∈ sFix R P, ∃ v, evalA S c ρ v = y)
    (U' : Submodule ℝ (n → ℝ)) (hU : IsCompl U' (LinearMap.ker (evalA S c ρ)))
    (ε : ℝ) (hε : ∀ v ∈ U', ∑' i, tailN Z S c ρ v i ≤ ε * ∑' i, ‖Gv S c v (Z.γ i)‖ ^ 2)
    (Pm : Matrix n n ℝ) (lam : n → ℝ) (h : IsPencilDiag (Wm Z S c) (Gam Z S c) Pm lam) :
    Fintype.card P ≤ (Finset.univ.filter fun k => lam k ≤ -1 + 2 * ε).card ∧
    Fintype.card R + Fintype.card P ≤ (Finset.univ.filter fun k => 1 - 2 * ε ≤ lam k).card := by
  constructor
  · obtain ⟨V, -, hd, hV⟩ := world_minus Z S hS c ρ hρ hsurj U' hU ε hε
    rw [← hd]
    refine pencil_low_count h V _ fun v hv => ?_
    rw [quad_Wm Z S hS, quad_Gam Z S hS]
    exact hV v hv
  · obtain ⟨V, -, hd, hV⟩ := world_plus Z S hS c ρ hρ hsurj U' hU ε hε
    rw [← hd]
    refine pencil_high_count h V _ fun v hv => ?_
    rw [quad_Wm Z S hS, quad_Gam Z S hS]
    exact hV v hv

end World

/-! ## Part 5. The infimum `+1` -/

section PlusOne

/-- The set of ratios of `ratio_isGLB_neg_one`. -/
def ratioSet (γ : ι → ℂ) (S : ℝ) : Set ℝ :=
  {r : ℝ | ∃ cs : Finset ℝ, ∃ a : ℝ → ℝ,
    Summable (fun i => ‖transl S cs a (γ i)‖ ^ 2) ∧ 0 < ∑' i, ‖transl S cs a (γ i)‖ ^ 2 ∧
    r = Q γ (transl S cs a) / ∑' i, ‖transl S cs a (γ i)‖ ^ 2}

/-- The translates are square summable: the filter of `ratio_isGLB_neg_one` is empty. -/
theorem summable_norm_transl (Z : Spectrum ι) (S : ℝ) (hS : 0 < S) (cs : Finset ℝ) (a : ℝ → ℝ) :
    Summable (fun i => ‖transl S cs a (Z.γ i)‖ ^ 2) := by
  set E := Real.exp (1 / (8 * S ^ 2))
  set u := 1 / (2 * S ^ 2)
  have hu : 0 < u := by positivity
  set A := ∑ c ∈ cs, |a c|
  have hA : 0 ≤ A := Finset.sum_nonneg fun c _ => abs_nonneg _
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hmaj : Summable (fun i => A * E * ∑ c ∈ cs, |a c| * (E *
      Real.exp (-(((Z.γ i).re - c) ^ 2) * u))) :=
    (summable_sum fun c _ => ((summable_gauss Z u c hu).mul_left E).mul_left |a c|).mul_left _
  refine Summable.of_norm_bounded hmaj fun i => ?_
  have h1 := thmQV_norm_transl_le_sum S hS cs a (Z.γ i) (Z.strip i)
  have h2 : ∑ c ∈ cs, |a c| * (E * Real.exp (-(((Z.γ i).re - c) ^ 2) * u)) ≤ A * E := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    exact mul_le_of_le_one_right hE (Real.exp_le_one_iff.mpr
      (by nlinarith [sq_nonneg ((Z.γ i).re - c)]))
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), sq]
  exact mul_le_mul (h1.trans h2) h1 (norm_nonneg _) (by positivity)

/-- On the line, every ratio is `1`. -/
theorem ratio_eq_one_of_pure (γ : ι → ℂ) (h : Pure γ) (S : ℝ) {r : ℝ} (hr : r ∈ ratioSet γ S) : r = 1 := by
  obtain ⟨cs, a, -, hp, rfl⟩ := hr
  rw [form_eq_of_pure γ h S cs a, div_self hp.ne']

/-- **Theorem 4.2.b, the value `+1`.** There must be at least one zero; `ZerosUnbounded` gives it. -/
theorem ratio_isGLB_one [Nonempty ι] (Z : Spectrum ι) (h : Pure Z.γ) (S : ℝ) (hS : 0 < S) :
    IsGLB (ratioSet Z.γ S) 1 := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hval : ∀ z, transl S {0} (fun _ => 1) z = g S (z - ((0 : ℝ) : ℂ)) := by
    intro z; simp [transl]
  have hs := summable_norm_transl Z S hS {0} (fun _ => 1)
  have hp : 0 < ∑' i, ‖transl S {0} (fun _ => 1) (Z.γ i)‖ ^ 2 := by
    refine hs.tsum_pos (fun i => by positivity) i₀ ?_
    rw [hval]
    have : g S (Z.γ i₀ - ((0 : ℝ) : ℂ)) ≠ 0 := Complex.exp_ne_zero _
    positivity
  have hm : (1 : ℝ) ∈ ratioSet Z.γ S :=
    ⟨{0}, fun _ => 1, hs, hp, by rw [form_eq_of_pure Z.γ h S, div_self hp.ne']⟩
  exact ⟨fun r hr => (ratio_eq_one_of_pure Z.γ h S hr).ge, fun b hb => hb hm⟩




end PlusOne

/-! ## Part 6. Density in `Fix J`, at one width

One generic centre `c₀` ranks all
the zeros by `f = δ² − (x − c₀)²`, without ties, and the classes are peeled from the top, since the
vectors already reached can be subtracted. A narrow Gaussian at `c₀` then isolates the next class. -/

section Density

open Classical

/-- `G` is a finite real combination of translates of `g_S`. -/
def IsComb (S : ℝ) (G : ℂ → ℂ) : Prop := ∃ cs : Finset ℝ, ∃ a : ℝ → ℝ, G = transl S cs a

lemma IsComb.congr {S : ℝ} {G H : ℂ → ℂ} (hG : IsComb S G) (e : ∀ z, G z = H z) : IsComb S H := by
  have : G = H := funext e
  rwa [← this]

lemma IsComb.zero (S : ℝ) : IsComb S (fun _ => 0) := ⟨∅, fun _ => 0, by funext z; simp [transl]⟩

lemma IsComb.shift (S p : ℝ) : IsComb S (fun z => g S (z - p)) :=
  ⟨{p}, fun _ => 1, by funext z; simp [transl]⟩

lemma IsComb.add {S : ℝ} {G H : ℂ → ℂ} (hG : IsComb S G) (hH : IsComb S H) :
    IsComb S (fun z => G z + H z) := by
  obtain ⟨cs, a, rfl⟩ := hG
  obtain ⟨cs', a', rfl⟩ := hH
  refine ⟨cs ∪ cs', fun c => (if c ∈ cs then a c else 0) + (if c ∈ cs' then a' c else 0), ?_⟩
  funext z
  have e1 : transl S cs a z = ∑ c ∈ cs ∪ cs', ((if c ∈ cs then a c else 0 : ℝ) : ℂ) * g S (z - c) :=
    Finset.sum_subset_zero_on_sdiff Finset.subset_union_left
      (fun c hc => by simp [(Finset.mem_sdiff.mp hc).2])
      (fun c hc => by simp [hc])
  have e2 : transl S cs' a' z = ∑ c ∈ cs ∪ cs', ((if c ∈ cs' then a' c else 0 : ℝ) : ℂ) * g S (z - c) :=
    Finset.sum_subset_zero_on_sdiff Finset.subset_union_right
      (fun c hc => by simp [(Finset.mem_sdiff.mp hc).2])
      (fun c hc => by simp [hc])
  rw [e1, e2, ← Finset.sum_add_distrib]
  unfold transl
  refine Finset.sum_congr rfl fun c _ => ?_
  push_cast
  ring

lemma IsComb.smul {S : ℝ} {G : ℂ → ℂ} (r : ℝ) (hG : IsComb S G) : IsComb S (fun z => (r : ℂ) * G z) := by
  obtain ⟨cs, a, rfl⟩ := hG
  refine ⟨cs, fun c => r * a c, ?_⟩
  funext z
  unfold transl
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  push_cast
  ring

lemma IsComb.sum {S : ℝ} {κ : Type*} (s : Finset κ) (h : κ → ℂ → ℂ) (hh : ∀ d ∈ s, IsComb S (h d)) :
    IsComb S (fun z => ∑ d ∈ s, h d z) := by
  induction s using Finset.induction_on with
  | empty => simpa using IsComb.zero S
  | insert d s hd ih =>
    refine ((hh d (Finset.mem_insert_self d s)).add
      (ih fun e he => hh e (Finset.mem_insert_of_mem he))).congr fun z => ?_
    rw [Finset.sum_insert hd]

/-- `y` is reached in norm by real combinations of translates of width `S`. -/
def Approx (Z : Spectrum ι) (S : ℝ) (y : ι → ℂ) : Prop :=
  ∀ ε > 0, ∃ G, IsComb S G ∧ Summable (fun i => ‖G (Z.γ i) - y i‖ ^ 2) ∧
    ∑' i, ‖G (Z.γ i) - y i‖ ^ 2 < ε

lemma Approx.congr {Z : Spectrum ι} {S : ℝ} {y y' : ι → ℂ} (h : Approx Z S y) (e : ∀ i, y i = y' i) :
    Approx Z S y' := by
  have : y = y' := funext e
  rwa [← this]

lemma Approx.zero (Z : Spectrum ι) (S : ℝ) : Approx Z S (fun _ => 0) := by
  intro ε hε
  exact ⟨_, IsComb.zero S, by simp, by simpa using hε⟩

lemma norm_add_sq_le (a b : ℂ) : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h := norm_add_le a b
  have h0 := norm_nonneg (a + b)
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), norm_nonneg a, norm_nonneg b]

lemma Approx.add {Z : Spectrum ι} {S : ℝ} {y y' : ι → ℂ} (h : Approx Z S y) (h' : Approx Z S y') :
    Approx Z S (fun i => y i + y' i) := by
  intro ε hε
  obtain ⟨G, hG, hs, hl⟩ := h (ε / 4) (by positivity)
  obtain ⟨G', hG', hs', hl'⟩ := h' (ε / 4) (by positivity)
  have hmaj := (hs.mul_left 2).add (hs'.mul_left 2)
  have hpt : ∀ i, ‖(G (Z.γ i) + G' (Z.γ i)) - (y i + y' i)‖ ^ 2
      ≤ 2 * ‖G (Z.γ i) - y i‖ ^ 2 + 2 * ‖G' (Z.γ i) - y' i‖ ^ 2 := fun i => by
    have e : (G (Z.γ i) + G' (Z.γ i)) - (y i + y' i)
        = (G (Z.γ i) - y i) + (G' (Z.γ i) - y' i) := by ring
    rw [e]; exact norm_add_sq_le _ _
  have hsum : Summable (fun i => ‖(G (Z.γ i) + G' (Z.γ i)) - (y i + y' i)‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) hpt hmaj
  refine ⟨_, hG.add hG', hsum, ?_⟩
  have := hsum.tsum_le_tsum hpt hmaj
  rw [(hs.mul_left 2).tsum_add (hs'.mul_left 2), tsum_mul_left, tsum_mul_left] at this
  linarith

lemma Approx.smul {Z : Spectrum ι} {S : ℝ} {y : ι → ℂ} (r : ℝ) (h : Approx Z S y) :
    Approx Z S (fun i => (r : ℂ) * y i) := by
  intro ε hε
  have hr : 0 < r ^ 2 + 1 := by positivity
  obtain ⟨G, hG, hs, hl⟩ := h (ε / (r ^ 2 + 1)) (by positivity)
  have hpt : ∀ i, ‖(r : ℂ) * G (Z.γ i) - (r : ℂ) * y i‖ ^ 2 = r ^ 2 * ‖G (Z.γ i) - y i‖ ^ 2 := fun i => by
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  refine ⟨_, hG.smul r, ?_, ?_⟩
  · simp_rw [hpt]; exact hs.mul_left _
  · simp_rw [hpt]
    rw [tsum_mul_left]
    rw [lt_div_iff₀ hr] at hl
    have h0 : 0 ≤ ∑' i, ‖G (Z.γ i) - y i‖ ^ 2 := tsum_nonneg fun _ => by positivity
    nlinarith

lemma Approx.limit {Z : Spectrum ι} {S : ℝ} {y : ι → ℂ}
    (h : ∀ η > 0, ∃ y', Approx Z S y' ∧ Summable (fun i => ‖y' i - y i‖ ^ 2) ∧
      ∑' i, ‖y' i - y i‖ ^ 2 < η) : Approx Z S y := by
  intro ε hε
  obtain ⟨y', hy', hs', hl'⟩ := h (ε / 4) (by positivity)
  obtain ⟨G, hG, hs, hl⟩ := hy' (ε / 4) (by positivity)
  have hmaj := (hs.mul_left 2).add (hs'.mul_left 2)
  have hpt : ∀ i, ‖G (Z.γ i) - y i‖ ^ 2 ≤ 2 * ‖G (Z.γ i) - y' i‖ ^ 2 + 2 * ‖y' i - y i‖ ^ 2 := fun i => by
    have e : G (Z.γ i) - y i = (G (Z.γ i) - y' i) + (y' i - y i) := by ring
    rw [e]; exact norm_add_sq_le _ _
  have hsum : Summable (fun i => ‖G (Z.γ i) - y i‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) hpt hmaj
  refine ⟨G, hG, hsum, ?_⟩
  have := hsum.tsum_le_tsum hpt hmaj
  rw [(hs.mul_left 2).tsum_add (hs'.mul_left 2), tsum_mul_left, tsum_mul_left] at this
  linarith

/-- **Step (a):** a Gaussian of any width `s`, at any centre, is reached at the width `S`. -/
theorem approx_gauss (Z : Spectrum ι) (S : ℝ) (hS : 0 < S) (s : ℝ) (hs : 0 < s) (c₀ : ℝ) :
    Approx Z S (fun i => g s (Z.γ i - c₀)) := by
  intro ε hε
  set u : ι → ℝ := fun i => ((1 + ‖Z.γ i‖) ^ 2)⁻¹ with hu
  have hus : Summable (fun i => u i ^ 2) := by
    refine Summable.of_nonneg_of_le (fun i => sq_nonneg _) (fun i => ?_) (zeroCount Z)
    have e : u i ^ 2 = (((1 + ‖Z.γ i‖) ^ 2) ^ 2)⁻¹ := by simp only [hu, inv_pow]
    rw [e]
    apply inv_anti₀ (by positivity)
    have : 1 + ‖Z.γ i‖ ^ 2 ≤ (1 + ‖Z.γ i‖) ^ 2 := by nlinarith [norm_nonneg (Z.γ i)]
    exact pow_le_pow_left₀ (by positivity) this 2
  set W := ∑' i, u i ^ 2 with hW
  have hW0 : 0 ≤ W := tsum_nonneg fun i => sq_nonneg _
  set K := (1 + |c₀|) ^ 2 with hK
  have hK0 : 0 < K := by positivity
  set t := ε / (2 * (W + 1)) with ht
  have ht0 : 0 < t := by positivity
  set η := Real.sqrt t / K with hη
  have hη0 : 0 < η := by positivity
  have hsq : (η * K) ^ 2 = t := by
    rw [hη, div_mul_cancel₀ _ hK0.ne', Real.sq_sqrt ht0.le]
  obtain ⟨f, hfs, hfc, hfe, hfa⟩ := truncation (2 * (s / Real.sqrt (2 * Real.pi))) (s ^ 2 / 2) 0
    (by positivity) (by positivity) (η / 2) (by positivity)
  obtain ⟨cs, a, happ⟩ := approximation S hS f hfs hfc hfe (η / 2) (by positivity)
  have hPW0 : ∀ z, PW (fun ξ => ((2 * (s / Real.sqrt (2 * Real.pi)) * Real.exp (-(s ^ 2 / 2) * ξ ^ 2)
      * Real.cos ((0 : ℝ) * ξ) : ℝ) : ℂ)) z = F s 0 z := fun z => PW_wheelDensity s 0 hs z
  have hF : ∀ z, F s 0 z = 2 * g s z := fun z => by simp [F]; ring
  set G : ℂ → ℂ := fun z => ((1 / 2 : ℝ) : ℂ) * comb S cs a (z - c₀) with hG
  have hclose : ∀ i, ‖G (Z.γ i) - g s (Z.γ i - c₀)‖ ≤ η * K * u i := by
    intro i
    set z := Z.γ i - c₀ with hz
    have hstrip : |z.im| ≤ 1 / 2 := by
      have : z.im = (Z.γ i).im := by simp [hz]
      rw [this]; exact (Z.strip i).le
    have h1 := happ z hstrip
    have h2 := hfa z hstrip
    rw [hPW0, hF] at h2
    have hpow : 0 < (1 + ‖z‖) ^ 2 := by positivity
    have h3 : (1 + ‖z‖) ^ 2 * ‖comb S cs a z - 2 * g s z‖ ≤ η := by
      have := norm_sub_le_norm_sub_add_norm_sub (comb S cs a z) (PW (fun ξ => (f ξ : ℂ)) z) (2 * g s z)
      have h4 := mul_le_mul_of_nonneg_left this hpow.le
      rw [mul_add] at h4
      linarith
    have e : G (Z.γ i) - g s z = ((1 / 2 : ℝ) : ℂ) * (comb S cs a z - 2 * g s z) := by
      simp only [hG]; push_cast; ring
    rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have h5 : ‖comb S cs a z - 2 * g s z‖ ≤ η * ((1 + ‖z‖) ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hpow, mul_comm]; exact h3
    have hzle : 1 + ‖Z.γ i‖ ≤ (1 + ‖z‖) * (1 + |c₀|) := by
      have h6 : ‖Z.γ i‖ ≤ ‖z‖ + |c₀| := by
        have e6 : Z.γ i = z + (c₀ : ℂ) := by simp [hz]
        calc ‖Z.γ i‖ = ‖z + (c₀ : ℂ)‖ := by rw [← e6]
          _ ≤ ‖z‖ + ‖(c₀ : ℂ)‖ := norm_add_le _ _
          _ = ‖z‖ + |c₀| := by rw [Complex.norm_real, Real.norm_eq_abs]
      nlinarith [norm_nonneg z, abs_nonneg c₀, mul_nonneg (norm_nonneg z) (abs_nonneg c₀)]
    have h7 : ((1 + ‖z‖) ^ 2)⁻¹ ≤ K * u i := by
      have h8 : (1 + ‖Z.γ i‖) ^ 2 ≤ (1 + ‖z‖) ^ 2 * K := by
        rw [hK, ← mul_pow]
        exact pow_le_pow_left₀ (by positivity) hzle 2
      simp only [hu]
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ hpow]
      linarith
    have h9 : η * ((1 + ‖z‖) ^ 2)⁻¹ ≤ η * (K * u i) := mul_le_mul_of_nonneg_left h7 hη0.le
    have h10 : 0 ≤ ‖comb S cs a z - 2 * g s z‖ := norm_nonneg _
    nlinarith
  have hpt : ∀ i, ‖G (Z.γ i) - g s (Z.γ i - c₀)‖ ^ 2 ≤ t * u i ^ 2 := fun i => by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (hclose i) 2
    calc _ ≤ (η * K * u i) ^ 2 := h1
      _ = (η * K) ^ 2 * u i ^ 2 := by ring
      _ = _ := by rw [hsq]
  have hmaj := hus.mul_left t
  have hsum : Summable (fun i => ‖G (Z.γ i) - g s (Z.γ i - c₀)‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) hpt hmaj
  refine ⟨G, ?_, hsum, ?_⟩
  · have hc : IsComb S (fun z => ∑ d ∈ cs, ((a d : ℂ) * (g S (z - ((c₀ + d : ℝ) : ℂ))
        + g S (z - ((c₀ - d : ℝ) : ℂ))))) := by
      refine IsComb.sum cs _ fun d _ => ?_
      exact ((IsComb.shift S (c₀ + d)).add (IsComb.shift S (c₀ - d))).smul (a d)
    refine (hc.smul (1 / 2)).congr fun z => ?_
    simp only [hG, comb, F]
    congr 1
    refine Finset.sum_congr rfl fun d _ => ?_
    congr 2
    · congr 1; push_cast; ring
    · congr 1; push_cast; ring
  · calc ∑' i, ‖G (Z.γ i) - g s (Z.γ i - c₀)‖ ^ 2 ≤ ∑' i, t * u i ^ 2 := hsum.tsum_le_tsum hpt hmaj
      _ = t * W := tsum_mul_left
      _ < ε := by
        rw [ht, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith

/-- The level of a zero, seen from the centre `c₀`. -/
def lev (Z : Spectrum ι) (c₀ : ℝ) (i : ι) : ℝ := (Z.γ i).im ^ 2 - ((Z.γ i).re - c₀) ^ 2

lemma lev_of_eq (Z : Spectrum ι) (c₀ : ℝ) {a b : ι} (h : Z.γ b = Z.γ a) : lev Z c₀ b = lev Z c₀ a := by
  simp [lev, h]

lemma lev_of_conj (Z : Spectrum ι) (c₀ : ℝ) {a b : ι} (h : Z.γ b = (starRingEnd ℂ) (Z.γ a)) :
    lev Z c₀ b = lev Z c₀ a := by
  simp [lev, h]

lemma finite_level (Z : Spectrum ι) (c₀ t : ℝ) : {i | t ≤ lev Z c₀ i}.Finite := by
  have hs := summable_gauss Z 1 c₀ one_pos
  have hl := hs.tendsto_cofinite_zero
  have hev := hl.eventually (gt_mem_nhds (Real.exp_pos (t - 1 / 4)))
  rw [Filter.eventually_cofinite] at hev
  refine hev.subset fun i hi => ?_
  have hb := abs_lt.mp (Z.strip i)
  have him : (Z.γ i).im ^ 2 ≤ 1 / 4 := by nlinarith [hb.1, hb.2]
  simp only [Set.mem_setOf_eq, lev] at hi ⊢
  rw [not_lt, Real.exp_le_exp]
  linarith

/-- A centre that sees all the zeros at distinct levels, conjugates aside. -/
theorem exists_generic (Z : Spectrum ι) :
    ∃ c₀ : ℝ, (∀ i, (Z.γ i).re ≠ c₀) ∧
      ∀ i j, lev Z c₀ i = lev Z c₀ j → Z.γ i = Z.γ j ∨ Z.γ i = (starRingEnd ℂ) (Z.γ j) := by
  have hcount : Countable ι := by
    have h := (Z.density 1 one_pos).countable_support
    have hu : Function.support (fun i => Real.exp (-1 * (Z.γ i).re ^ 2)) = Set.univ :=
      Set.eq_univ_of_forall fun i => (Real.exp_pos _).ne'
    rw [hu] at h
    exact Set.countable_univ_iff.mp h
  set tie : ι × ι → ℝ := fun p =>
    (((Z.γ p.1).re ^ 2 - (Z.γ p.1).im ^ 2) - ((Z.γ p.2).re ^ 2 - (Z.γ p.2).im ^ 2))
      / (2 * ((Z.γ p.1).re - (Z.γ p.2).re)) with htie
  have hB : (Set.range (fun i => (Z.γ i).re) ∪ Set.range tie).Countable :=
    (Set.countable_range _).union (Set.countable_range _)
  obtain ⟨c₀, hc₀⟩ := (hB.dense_compl ℝ).nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, not_or] at hc₀
  refine ⟨c₀, fun i e => hc₀.1 ⟨i, e⟩, fun i j h => ?_⟩
  simp only [lev] at h
  have hx : (Z.γ i).re = (Z.γ j).re := by
    by_contra hne
    apply hc₀.2
    refine ⟨(i, j), ?_⟩
    have hd : (Z.γ i).re - (Z.γ j).re ≠ 0 := sub_ne_zero.mpr hne
    simp only [htie]
    rw [div_eq_iff (mul_ne_zero two_ne_zero hd)]
    nlinarith
  rw [hx] at h
  have him : (Z.γ i).im ^ 2 = (Z.γ j).im ^ 2 := by linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp him with e | e
  · exact Or.inl (Complex.ext hx e)
  · exact Or.inr (Complex.ext (by simp [hx]) (by simp [e]))

/-- The vector `ζ` at `w`, `ζ̄` at `w̄`, and `0` elsewhere. -/
def tV (Z : Spectrum ι) (w ζ : ℂ) (i : ι) : ℂ :=
  if Z.γ i = w then ζ else if Z.γ i = (starRingEnd ℂ) w then (starRingEnd ℂ) ζ else 0

/-- `y` is in `Fix J`: a function of the zero, conjugate on conjugate zeros. -/
structure FixLike (Z : Spectrum ι) (y : ι → ℂ) : Prop where
  same : ∀ i j, Z.γ i = Z.γ j → y i = y j
  cj : ∀ i j, Z.γ j = (starRingEnd ℂ) (Z.γ i) → y j = (starRingEnd ℂ) (y i)

/-- `Φ G` is in `Fix J`. -/
theorem fixLike_comb (Z : Spectrum ι) (S : ℝ) (cs : Finset ℝ) (a : ℝ → ℝ) :
    FixLike Z (fun i => transl S cs a (Z.γ i)) := by
  refine ⟨fun i j h => by simp only [h], fun i j h => ?_⟩
  simp only [h, transl, map_sum, map_mul, Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← g_conj]
  simp

/-- What is reached for the class of the zero `i`. -/
def Cl (Z : Spectrum ι) (S : ℝ) (i : ι) : Prop :=
  Approx Z S (tV Z (Z.γ i) 1) ∧ ((Z.γ i).im ≠ 0 → Approx Z S (tV Z (Z.γ i) I))

/-- **Finite support:** from the classes of a finite set to everything supported there. -/
theorem fin_fix (Z : Spectrum ι) (S : ℝ) (p : ι → Prop) (hpf : {j | p j}.Finite)
    (hCl : ∀ j, p j → Cl Z S j) :
    ∀ (m : ℕ) (y : ι → ℂ), FixLike Z y → (∀ j, y j ≠ 0 → p j) →
      {j | y j ≠ 0}.ncard ≤ m → Approx Z S y := by
  intro m
  induction m with
  | zero =>
    intro y hy hsupp hc
    have hfin : {j | y j ≠ 0}.Finite := hpf.subset fun j hj => hsupp j hj
    have he := (Set.ncard_eq_zero hfin).mp (Nat.le_zero.mp hc)
    have hy0 : ∀ j, y j = 0 := fun j => by
      by_contra h
      exact (Set.eq_empty_iff_forall_notMem.mp he j) h
    exact (Approx.zero Z S).congr fun j => (hy0 j).symm
  | succ m ih =>
    intro y hy hsupp hc
    by_cases hall : ∀ j, y j = 0
    · exact (Approx.zero Z S).congr fun j => (hall j).symm
    push Not at hall
    obtain ⟨j, hj⟩ := hall
    have hfin : {k | y k ≠ 0}.Finite := hpf.subset fun k hk => hsupp k hk
    -- remove the class of `j`
    set z : ι → ℂ := fun k =>
      if Z.γ k = Z.γ j ∨ Z.γ k = (starRingEnd ℂ) (Z.γ j) then 0 else y k with hz
    have hzfix : FixLike Z z := by
      refine ⟨fun a b h => ?_, fun a b h => ?_⟩
      · simp only [hz, h]
        split_ifs
        · rfl
        · exact hy.same a b h
      · simp only [hz, h]
        by_cases hc1 : Z.γ a = Z.γ j ∨ Z.γ a = (starRingEnd ℂ) (Z.γ j)
        · have hc2 : (starRingEnd ℂ) (Z.γ a) = Z.γ j
              ∨ (starRingEnd ℂ) (Z.γ a) = (starRingEnd ℂ) (Z.γ j) := by
            rcases hc1 with e | e
            · exact Or.inr (by rw [e])
            · exact Or.inl (by rw [e, Complex.conj_conj])
          simp [hc1, hc2]
        · have hc2 : ¬ ((starRingEnd ℂ) (Z.γ a) = Z.γ j
              ∨ (starRingEnd ℂ) (Z.γ a) = (starRingEnd ℂ) (Z.γ j)) := by
            rintro (e | e)
            · exact hc1 (Or.inr (by rw [← e, Complex.conj_conj]))
            · exact hc1 (Or.inl ((starRingEnd ℂ).injective e))
          simp only [hc1, hc2, if_false]
          exact hy.cj a b h
    have hzs : ∀ k, z k ≠ 0 → y k ≠ 0 := fun k hk => by
      simp only [hz] at hk
      split_ifs at hk
      · exact absurd rfl hk
      · exact hk
    have hzc : {k | z k ≠ 0}.ncard ≤ m := by
      have hsub : {k | z k ≠ 0} ⊂ {k | y k ≠ 0} := by
        refine ⟨fun k hk => hzs k hk, fun h => ?_⟩
        have h1 := h hj
        have h2 : z j = 0 := by simp [hz]
        exact h1 h2
      have := Set.ncard_lt_ncard hsub hfin
      omega
    have hzA := ih z hzfix (fun k hk => hsupp k (hzs k hk)) hzc
    obtain ⟨hC1, hCI⟩ := hCl j (hsupp j hj)
    have hconj : ∀ k, Z.γ k = (starRingEnd ℂ) (Z.γ j) → y k = (starRingEnd ℂ) (y j) :=
      fun k hk => hy.cj j k hk
    by_cases him : (Z.γ j).im = 0
    · -- a real zero: the value is real
      have hww : (starRingEnd ℂ) (Z.γ j) = Z.γ j := Complex.conj_eq_iff_im.mpr him
      have hyr : (starRingEnd ℂ) (y j) = y j := (hy.cj j j hww.symm).symm
      have hre : (y j).im = 0 := Complex.conj_eq_iff_im.mp hyr
      refine (hzA.add (hC1.smul (y j).re)).congr fun k => ?_
      simp only [hz, tV, hww]
      by_cases hk : Z.γ k = Z.γ j
      · have e := hy.same k j hk
        simp only [hk, or_self, if_true, zero_add, mul_one]
        rw [e]
        exact Complex.ext (by simp) (by simp [hre])
      · simp [hk]
    · -- a pair: real part on `tV 1`, imaginary part on `tV I`
      have hne : (starRingEnd ℂ) (Z.γ j) ≠ Z.γ j := fun e => him (Complex.conj_eq_iff_im.mp e)
      refine ((hzA.add (hC1.smul (y j).re)).add ((hCI him).smul (y j).im)).congr fun k => ?_
      simp only [hz, tV]
      by_cases hk : Z.γ k = Z.γ j
      · have e := hy.same k j hk
        simp only [hk, true_or, if_true, zero_add, mul_one]
        rw [e]
        exact Complex.ext (by simp) (by simp)
      · by_cases hk2 : Z.γ k = (starRingEnd ℂ) (Z.γ j)
        · have e := hconj k hk2
          simp only [hk2, or_true, if_true, zero_add, hne, if_false, map_one, mul_one, Complex.conj_I]
          rw [e]
          exact Complex.ext (by simp) (by simp)
        · simp [hk, hk2]

lemma g_phase (s c₀ : ℝ) (hs : s ≠ 0) (w : ℂ) :
    g s (w - c₀) = ((Real.exp ((w.im ^ 2 - (w.re - c₀) ^ 2) / (2 * s ^ 2)) : ℝ) : ℂ)
      * Complex.exp (((-((w.re - c₀) * w.im) / s ^ 2 : ℝ) : ℂ) * I) := by
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs
  have hw : w - c₀ = (((w.re - c₀ : ℝ) : ℂ) + (w.im : ℂ) * I) := by
    conv_lhs => rw [← Complex.re_add_im w]
    push_cast; ring
  unfold g
  rw [Complex.ofReal_exp, ← Complex.exp_add, hw]
  congr 1
  push_cast
  field_simp
  ring_nf
  simp only [I_sq]
  ring

/-- **The limit:** if a narrow Gaussian, normalised at the level of `w`, has the phase `ζ` at `w`, for
arbitrarily narrow widths, then the vector `tV w ζ` is reached. -/
theorem peel_limit (Z : Spectrum ι) (S : ℝ) (c₀ : ℝ)
    (hlev : ∀ i j, lev Z c₀ i = lev Z c₀ j → Z.γ i = Z.γ j ∨ Z.γ i = (starRingEnd ℂ) (Z.γ j))
    (i : ι)
    (hR : ∀ s > 0, Approx Z S (fun j => if lev Z c₀ i < lev Z c₀ j then 0 else g s (Z.γ j - c₀)))
    (ζ : ℂ)
    (hζ : ∀ L₀ : ℝ, ∃ s > 0, L₀ ≤ 1 / s ^ 2 ∧
      ((Real.exp (-(lev Z c₀ i) / (2 * s ^ 2)) : ℝ) : ℂ) * g s (Z.γ i - c₀) = ζ) :
    Approx Z S (tV Z (Z.γ i) ζ) := by
  set f₁ := lev Z c₀ i with hf₁
  obtain ⟨κ, hκ, hgap⟩ : ∃ κ > 0, ∀ j, lev Z c₀ j < f₁ → lev Z c₀ j ≤ f₁ - κ := by
    have hF : {j | f₁ - 1 ≤ lev Z c₀ j}.Finite := finite_level Z c₀ _
    set F := hF.toFinset.filter fun j => lev Z c₀ j < f₁ with hFdef
    by_cases hne : F.Nonempty
    · obtain ⟨j₀, hj₀, hmin⟩ := Finset.exists_max_image F (lev Z c₀) hne
      have h0 : lev Z c₀ j₀ < f₁ := (Finset.mem_filter.mp hj₀).2
      refine ⟨min 1 (f₁ - lev Z c₀ j₀), lt_min one_pos (by linarith), fun j hj => ?_⟩
      by_cases hn : f₁ - 1 ≤ lev Z c₀ j
      · have h1 := hmin j (Finset.mem_filter.mpr ⟨hF.mem_toFinset.mpr hn, hj⟩)
        have h2 := min_le_right 1 (f₁ - lev Z c₀ j₀)
        linarith
      · have h2 := min_le_left 1 (f₁ - lev Z c₀ j₀)
        linarith
    · refine ⟨1, one_pos, fun j hj => ?_⟩
      by_contra hn
      refine hne ⟨j, Finset.mem_filter.mpr ⟨hF.mem_toFinset.mpr ?_, hj⟩⟩
      show f₁ - 1 ≤ lev Z c₀ j
      linarith [not_le.mp hn]
  have hsg := summable_gauss Z 1 c₀ one_pos
  set C := Real.exp (1 / 4 - f₁) * ∑' j, Real.exp (-(((Z.γ j).re - c₀) ^ 2) * 1) with hC
  have hC0 : 0 ≤ C := mul_nonneg (Real.exp_pos _).le (tsum_nonneg fun _ => (Real.exp_pos _).le)
  refine Approx.limit fun η hη => ?_
  obtain ⟨s, hs, hL, hphase⟩ := hζ (max 1 (1 + Real.log ((C + 1) / η) / κ))
  set L := 1 / s ^ 2 with hLdef
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hL2 : 1 + Real.log ((C + 1) / η) / κ ≤ L := (le_max_right _ _).trans hL
  have hs2 : 0 < s ^ 2 := by positivity
  set n := Real.exp (-f₁ / (2 * s ^ 2)) with hn
  set e := Real.exp (-(κ * (L - 1))) with he
  have he0 : 0 < e := Real.exp_pos _
  have hele : e ≤ η / (C + 1) := by
    have hq : 0 < (C + 1) / η := by positivity
    have h1 : Real.log ((C + 1) / η) ≤ κ * (L - 1) := by
      have := (div_le_iff₀ hκ).mp (by linarith : Real.log ((C + 1) / η) / κ ≤ L - 1)
      linarith
    have h2 : e ≤ Real.exp (-Real.log ((C + 1) / η)) := by
      rw [he, Real.exp_le_exp]; linarith
    rw [Real.exp_neg, Real.exp_log hq, inv_div] at h2
    exact h2
  set y' : ι → ℂ := fun j => (n : ℂ) * (if f₁ < lev Z c₀ j then 0 else g s (Z.γ j - c₀)) with hy'
  have hclass : ∀ j, (Z.γ j = Z.γ i ∨ Z.γ j = (starRingEnd ℂ) (Z.γ i)) → lev Z c₀ j = f₁ := by
    rintro j (h | h)
    · exact lev_of_eq Z c₀ h
    · exact lev_of_conj Z c₀ h
  have hconjval : (n : ℂ) * g s ((starRingEnd ℂ) (Z.γ i) - c₀) = (starRingEnd ℂ) ζ := by
    have e1 : (starRingEnd ℂ) (Z.γ i) - c₀ = (starRingEnd ℂ) (Z.γ i - c₀) := by simp
    rw [e1, g_conj, ← hphase, map_mul, Complex.conj_ofReal]
  have hpt : ∀ j, ‖y' j - tV Z (Z.γ i) ζ j‖ ^ 2
      ≤ e * (Real.exp (1 / 4 - f₁) * Real.exp (-(((Z.γ j).re - c₀) ^ 2) * 1)) := by
    intro j
    have hrhs : 0 ≤ e * (Real.exp (1 / 4 - f₁) * Real.exp (-(((Z.γ j).re - c₀) ^ 2) * 1)) := by
      positivity
    rcases lt_trichotomy (lev Z c₀ j) f₁ with hlt | heq | hgt
    · -- below: only the Gaussian tail
      have h0 : tV Z (Z.γ i) ζ j = 0 := by
        have hA : Z.γ j ≠ Z.γ i := fun h => hlt.ne (hclass j (Or.inl h))
        have hB : Z.γ j ≠ (starRingEnd ℂ) (Z.γ i) := fun h => hlt.ne (hclass j (Or.inr h))
        simp [tV, hA, hB]
      have hval : y' j = (n : ℂ) * g s (Z.γ j - c₀) := by
        simp only [hy', not_lt.mpr hlt.le, if_false]
      rw [h0, sub_zero, hval, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        norm_g_eq, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, he, ← Real.exp_add,
        ← Real.exp_add, Real.exp_le_exp]
      push_cast
      have hb := abs_lt.mp (Z.strip j)
      have him : (Z.γ j).im ^ 2 ≤ 1 / 4 := by nlinarith [hb.1, hb.2]
      have hg := hgap j hlt
      have e1 : 2 * (-f₁ / (2 * s ^ 2)) + 2 * (((Z.γ j).im ^ 2 - ((Z.γ j).re - c₀) ^ 2) / (2 * s ^ 2))
          = (lev Z c₀ j - f₁) * L := by
        simp only [hLdef, lev]; field_simp; ring
      rw [e1]
      have h2 : (lev Z c₀ j - f₁) * L ≤ (lev Z c₀ j - f₁) - κ * (L - 1) := by
        nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ f₁ - κ - lev Z c₀ j) (by linarith : (0 : ℝ) ≤ L - 1)]
      have h3 : lev Z c₀ j ≤ 1 / 4 - ((Z.γ j).re - c₀) ^ 2 := by simp only [lev]; linarith
      linarith
    · -- on the class: the phase is exact
      have hor := hlev j i heq
      have hz : y' j - tV Z (Z.γ i) ζ j = 0 := by
        by_cases hA : Z.γ j = Z.γ i
        · have hval : y' j = ζ := by
            simp only [hy', heq, lt_irrefl, if_false, hA]
            exact hphase
          simp [hval, tV, hA]
        · have hB : Z.γ j = (starRingEnd ℂ) (Z.γ i) := hor.resolve_left hA
          have hval : y' j = (starRingEnd ℂ) ζ := by
            simp only [hy', heq, lt_irrefl, if_false, hB]
            exact hconjval
          have hA' : (starRingEnd ℂ) (Z.γ i) ≠ Z.γ i := fun e => hA (hB.trans e)
          simp [hval, tV, hB, hA']
      rw [hz]
      simpa using hrhs
    · -- above: both vanish
      have h0 : tV Z (Z.γ i) ζ j = 0 := by
        have hA : Z.γ j ≠ Z.γ i := fun h => hgt.ne' (hclass j (Or.inl h))
        have hB : Z.γ j ≠ (starRingEnd ℂ) (Z.γ i) := fun h => hgt.ne' (hclass j (Or.inr h))
        simp [tV, hA, hB]
      have hval : y' j = 0 := by simp [hy', hgt]
      rw [h0, hval, sub_zero]
      simpa using hrhs
  have hmaj : Summable (fun j => e * (Real.exp (1 / 4 - f₁) * Real.exp (-(((Z.γ j).re - c₀) ^ 2) * 1))) :=
    (hsg.mul_left _).mul_left _
  have hsum : Summable (fun j => ‖y' j - tV Z (Z.γ i) ζ j‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) hpt hmaj
  refine ⟨y', ((hR s hs).smul n), hsum, ?_⟩
  have h1 := hsum.tsum_le_tsum hpt hmaj
  rw [tsum_mul_left, tsum_mul_left] at h1
  have h2 : e * C ≤ η / (C + 1) * C := mul_le_mul_of_nonneg_right hele hC0
  have h3 : η / (C + 1) * C < η := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

/-- **Peeling:** the classes above give the class below. -/
theorem peel (Z : Spectrum ι) (S : ℝ) (hS : 0 < S) (c₀ : ℝ) (hc₀ : ∀ i, (Z.γ i).re ≠ c₀)
    (hlev : ∀ i j, lev Z c₀ i = lev Z c₀ j → Z.γ i = Z.γ j ∨ Z.γ i = (starRingEnd ℂ) (Z.γ j))
    (i : ι) (IH : ∀ j, lev Z c₀ i < lev Z c₀ j → Cl Z S j) : Cl Z S i := by
  set f₁ := lev Z c₀ i with hf₁
  -- the Gaussian with the classes above removed is reached
  have hR : ∀ s > 0, Approx Z S (fun j => if f₁ < lev Z c₀ j then 0 else g s (Z.γ j - c₀)) := by
    intro s hs
    set y : ι → ℂ := fun j => if f₁ < lev Z c₀ j then g s (Z.γ j - c₀) else 0 with hy
    have hyfix : FixLike Z y := by
      refine ⟨fun a b h => ?_, fun a b h => ?_⟩
      · simp only [hy, lev_of_eq Z c₀ h.symm, h]
      · simp only [hy, lev_of_conj Z c₀ h, h]
        split_ifs
        · have e1 : (starRingEnd ℂ) (Z.γ a) - c₀ = (starRingEnd ℂ) (Z.γ a - c₀) := by simp
          rw [e1, g_conj]
        · simp
    have hysupp : ∀ j, y j ≠ 0 → f₁ < lev Z c₀ j := fun j hj => by
      by_contra hn
      simp [hy, hn] at hj
    have hpf : {j | f₁ < lev Z c₀ j}.Finite :=
      (finite_level Z c₀ f₁).subset fun j hj => le_of_lt (show f₁ < lev Z c₀ j from hj)
    have hyA : Approx Z S y :=
      fin_fix Z S (fun j => f₁ < lev Z c₀ j) hpf IH _ y hyfix hysupp le_rfl
    refine ((approx_gauss Z S hS s hs c₀).add (hyA.smul (-1))).congr fun j => ?_
    simp only [hy]
    split_ifs <;> simp
  have hphase : ∀ s > 0, ((Real.exp (-f₁ / (2 * s ^ 2)) : ℝ) : ℂ) * g s (Z.γ i - c₀)
      = Complex.exp (((-((((Z.γ i).re - c₀) * (Z.γ i).im)) / s ^ 2 : ℝ) : ℂ) * I) := by
    intro s hs
    rw [g_phase s c₀ hs.ne', ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
    have : -f₁ / (2 * s ^ 2) + ((Z.γ i).im ^ 2 - ((Z.γ i).re - c₀) ^ 2) / (2 * s ^ 2) = 0 := by
      simp only [hf₁, lev]; ring
    rw [this]; simp
  have hwidth : ∀ L : ℝ, 0 < L → ∃ s > 0, 1 / s ^ 2 = L := fun L hL =>
    ⟨(Real.sqrt L)⁻¹, by positivity, by
      rw [inv_pow, Real.sq_sqrt hL.le]; simp⟩
  set x := (Z.γ i).re - c₀ with hx
  have hx0 : x ≠ 0 := sub_ne_zero.mpr (hc₀ i)
  by_cases him : (Z.γ i).im = 0
  · -- a real zero
    refine ⟨peel_limit Z S c₀ hlev i hR 1 fun L₀ => ?_, fun h => absurd him h⟩
    obtain ⟨s, hs, hsL⟩ := hwidth (max L₀ 1) (lt_of_lt_of_le one_pos (le_max_right _ _))
    refine ⟨s, hs, hsL ▸ le_max_left _ _, ?_⟩
    rw [hphase s hs, him]
    simp
  · -- a pair: the phase turns, and every target is met
    set D := x * (Z.γ i).im with hD
    have hD0 : D ≠ 0 := mul_ne_zero hx0 him
    have hDa : 0 < |D| := abs_pos.mpr hD0
    have pick : ∀ τ : ℝ, 0 ≤ τ → ∀ L₀ : ℝ, ∃ s > 0, L₀ ≤ 1 / s ^ 2 ∧ ∃ k : ℕ,
        -D / s ^ 2 = -(SignType.sign D : ℝ) * (τ + k * (2 * Real.pi)) := by
      intro τ hτ L₀
      obtain ⟨k, hk⟩ := exists_nat_ge (max (L₀ * |D|) 1)
      have hpi := Real.pi_gt_three
      have hk1 : (1 : ℝ) ≤ k := (le_max_right _ _).trans hk
      have hLpos : 0 < (τ + k * (2 * Real.pi)) / |D| := by positivity
      obtain ⟨s, hs, hsL⟩ := hwidth _ hLpos
      refine ⟨s, hs, ?_, k, ?_⟩
      · rw [hsL, le_div_iff₀ hDa]
        have h1 : L₀ * |D| ≤ k := (le_max_left _ _).trans hk
        nlinarith
      · have e1 : -D / s ^ 2 = -D * (1 / s ^ 2) := by ring
        rw [e1, hsL]
        rcases lt_or_gt_of_ne hD0 with hneg | hpos'
        · have h1 : (SignType.sign D : ℝ) = -1 := by rw [sign_neg hneg]; simp
          rw [h1, abs_of_neg hneg]
          field_simp
          try ring
        · have h1 : (SignType.sign D : ℝ) = 1 := by rw [sign_pos hpos']; simp
          rw [h1, abs_of_pos hpos']
          field_simp
          try ring
    have hexp : ∀ (σ : ℝ) (τ : ℝ) (k : ℕ), (σ = 1 ∨ σ = -1) →
        Complex.exp (((-σ * (τ + k * (2 * Real.pi)) : ℝ) : ℂ) * I)
          = ((Real.cos τ : ℝ) : ℂ) + ((-σ * Real.sin τ : ℝ) : ℂ) * I := by
      intro σ τ k hσ
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      rcases hσ with rfl | rfl
      · have e1 : (-1 : ℝ) * (τ + k * (2 * Real.pi)) = -(τ + k * (2 * Real.pi)) := by ring
        rw [e1, Real.cos_neg, Real.sin_neg, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
        push_cast; ring
      · have e1 : -(-1 : ℝ) * (τ + k * (2 * Real.pi)) = τ + k * (2 * Real.pi) := by ring
        rw [e1, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
        push_cast; ring
    have hsign : (SignType.sign D : ℝ) = 1 ∨ (SignType.sign D : ℝ) = -1 := by
      rcases lt_or_gt_of_ne hD0 with hneg | hpos'
      · right; rw [sign_neg hneg]; simp
      · left; rw [sign_pos hpos']; simp
    have hphaseD : ∀ s > 0, -(x * (Z.γ i).im) / s ^ 2 = -D / s ^ 2 := fun s _ => rfl
    constructor
    · refine peel_limit Z S c₀ hlev i hR 1 fun L₀ => ?_
      obtain ⟨s, hs, hL, k, hk⟩ := pick 0 le_rfl L₀
      refine ⟨s, hs, hL, ?_⟩
      rw [hphase s hs]
      have : -((Z.γ i).re - c₀) * (Z.γ i).im / s ^ 2 = -D / s ^ 2 := by simp only [hD, hx]; ring
      have e0 : (-(((Z.γ i).re - c₀) * (Z.γ i).im) / s ^ 2 : ℝ) = -D / s ^ 2 := by
        simp only [hD, hx]
      rw [e0, hk, hexp _ 0 k hsign]
      simp
    · intro _
      -- the phase reaches `∓ I`
      have hmI : Approx Z S (tV Z (Z.γ i) ((-(SignType.sign D : ℝ) : ℝ) * I)) := by
        refine peel_limit Z S c₀ hlev i hR _ fun L₀ => ?_
        obtain ⟨s, hs, hL, k, hk⟩ := pick (Real.pi / 2) (by positivity) L₀
        refine ⟨s, hs, hL, ?_⟩
        rw [hphase s hs]
        have e0 : (-(((Z.γ i).re - c₀) * (Z.γ i).im) / s ^ 2 : ℝ) = -D / s ^ 2 := by
          simp only [hD, hx]
        rw [e0, hk, hexp _ (Real.pi / 2) k hsign, Real.cos_pi_div_two, Real.sin_pi_div_two]
        push_cast
        ring
      refine (hmI.smul (-(SignType.sign D : ℝ))).congr fun j => ?_
      have hs2 : (SignType.sign D : ℝ) * (SignType.sign D : ℝ) = 1 := by
        rcases hsign with e | e <;> rw [e] <;> norm_num
      have hs2c : ((SignType.sign D : ℝ) : ℂ) * ((SignType.sign D : ℝ) : ℂ) = 1 := by
        exact_mod_cast hs2
      simp only [tV]
      split_ifs
      · push_cast
        linear_combination I * hs2c
      · simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
        push_cast
        linear_combination (-I) * hs2c
      · simp

/-- All the classes are reached, by induction from the top. -/
theorem all_classes (Z : Spectrum ι) (S : ℝ) (hS : 0 < S) (c₀ : ℝ) (hc₀ : ∀ i, (Z.γ i).re ≠ c₀)
    (hlev : ∀ i j, lev Z c₀ i = lev Z c₀ j → Z.γ i = Z.γ j ∨ Z.γ i = (starRingEnd ℂ) (Z.γ j))
    (i : ι) : Cl Z S i := by
  induction h : {j | lev Z c₀ i < lev Z c₀ j}.ncard using Nat.strong_induction_on generalizing i with
  | _ m ih =>
    refine peel Z S hS c₀ hc₀ hlev i fun j hj => ih _ ?_ j rfl
    rw [← h]
    have hfin : {k | lev Z c₀ i < lev Z c₀ k}.Finite :=
      (finite_level Z c₀ (lev Z c₀ i)).subset fun k hk => le_of_lt (show lev Z c₀ i < lev Z c₀ k from hk)
    refine Set.ncard_lt_ncard ⟨fun k hk => lt_trans hj hk, fun hsub => ?_⟩ hfin
    have := hsub (show j ∈ {k | lev Z c₀ i < lev Z c₀ k} from hj)
    exact lt_irrefl (lev Z c₀ j) (show lev Z c₀ j < lev Z c₀ j from this)

/-- **Theorem 4.2.b, the density.** For every `S > 0`, the vectors `Φ G`, `G` a finite real combination of
translates of `g_S`, are dense in `Fix J`: every square-summable `y` of `Fix J` is reached in norm. -/
theorem density_fixJ (Z : Spectrum ι) (S : ℝ) (hS : 0 < S) (y : ι → ℂ) (hfix : FixLike Z y)
    (hs : Summable (fun i => ‖y i‖ ^ 2)) : Approx Z S y := by
  obtain ⟨c₀, hc₀, hlev⟩ := exists_generic Z
  have hCl := all_classes Z S hS c₀ hc₀ hlev
  refine Approx.limit fun η hη => ?_
  have hev := hs.hasSum.eventually (lt_mem_nhds (sub_lt_self (∑' i, ‖y i‖ ^ 2) hη))
  obtain ⟨T₀, hT₀⟩ := hev.exists
  obtain ⟨t, ht⟩ : ∃ t, ∀ j ∈ T₀, t ≤ lev Z c₀ j := by
    obtain ⟨t, ht⟩ := (T₀.finite_toSet.image (lev Z c₀)).bddBelow
    exact ⟨t, fun j hj => ht ⟨j, hj, rfl⟩⟩
  have hpf := finite_level Z c₀ t
  set T := hpf.toFinset with hT
  have hsubT : T₀ ⊆ T := fun j hj => hpf.mem_toFinset.mpr (ht j hj)
  set y' : ι → ℂ := fun j => if t ≤ lev Z c₀ j then y j else 0 with hy'
  have hfix' : FixLike Z y' := by
    refine ⟨fun a b h => ?_, fun a b h => ?_⟩
    · simp only [hy', lev_of_eq Z c₀ h.symm]
      split_ifs
      · exact hfix.same a b h
      · rfl
    · simp only [hy', lev_of_conj Z c₀ h]
      split_ifs
      · exact hfix.cj a b h
      · simp
  have hsupp : ∀ j, y' j ≠ 0 → t ≤ lev Z c₀ j := fun j hj => by
    by_contra hn
    simp [hy', hn] at hj
  have hA : Approx Z S y' :=
    fin_fix Z S (fun j => t ≤ lev Z c₀ j) hpf (fun j _ => hCl j) _ y' hfix' hsupp le_rfl
  have hpt : ∀ j, ‖y' j - y j‖ ^ 2 = ‖y j‖ ^ 2 - (if j ∈ T then ‖y j‖ ^ 2 else 0) := by
    intro j
    by_cases hj : t ≤ lev Z c₀ j
    · have : j ∈ T := hpf.mem_toFinset.mpr hj
      simp [hy', hj, this]
    · have : j ∉ T := fun h => hj (hpf.mem_toFinset.mp h)
      simp [hy', hj, this]
  have hfinT : ∑' j, (if j ∈ T then ‖y j‖ ^ 2 else 0) = ∑ j ∈ T, ‖y j‖ ^ 2 := by
    rw [tsum_eq_sum (s := T) (fun j hj => if_neg hj)]
    exact Finset.sum_congr rfl fun j hj => if_pos hj
  have hsT : Summable (fun j => if j ∈ T then ‖y j‖ ^ 2 else 0) :=
    summable_of_hasFiniteSupport ((T.finite_toSet).subset fun j hj => by
      by_contra hn
      exact hj (if_neg hn))
  refine ⟨y', hA, ?_, ?_⟩
  · simp_rw [hpt]; exact hs.sub hsT
  · simp_rw [hpt]
    rw [hs.tsum_sub hsT, hfinT]
    have hle : ∑ j ∈ T₀, ‖y j‖ ^ 2 ≤ ∑ j ∈ T, ‖y j‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsubT fun _ _ _ => by positivity
    linarith

/-- **The negative index is at least the number of pairs:** for any finite set `A` of distinct pairs,
there is a negative definite subspace of dimension `|A|`, at the width `S`. -/
theorem neg_index_ge (Z : Spectrum ι) (S : ℝ) (hS : 0 < S) (A : Finset ℂ)
    (hA : ∀ w ∈ A, w ∈ offUpper Z.γ) :
    ∃ (cs : Finset ℝ) (V : Submodule ℝ (cs → ℝ)), Module.finrank ℝ V = A.card ∧
      ∀ v ∈ V, v ≠ 0 → Q Z.γ (Gv S (fun c : cs => (c : ℝ)) v) < 0 := by
  obtain ⟨c₀, hc₀, hlev⟩ := exists_generic Z
  have hCl := all_classes Z S hS c₀ hc₀ hlev
  set N := A.card with hN
  set η : ℝ := 1 / (12 * ((N : ℝ) + 1)) with hηdef
  have hη : 0 < η := by positivity
  have hT : ∀ w ∈ A, ∃ (cs : Finset ℝ) (a : ℝ → ℝ),
      Summable (fun i => ‖transl S cs a (Z.γ i) - tV Z w I i‖ ^ 2) ∧
      ∑' i, ‖transl S cs a (Z.γ i) - tV Z w I i‖ ^ 2 < η := by
    intro w hw
    obtain ⟨hup, i, hi⟩ := hA w hw
    have hA' := (hCl i).2 (by rw [hi]; exact hup.ne')
    rw [hi] at hA'
    obtain ⟨G, ⟨cs, a, rfl⟩, h1, h2⟩ := hA' η hη
    exact ⟨cs, a, h1, h2⟩
  choose! cs' a' hs' hl' using hT
  set cs := A.biUnion cs' with hcs
  let vec : A → (cs → ℝ) := fun w c => if (c : ℝ) ∈ cs' w.1 then a' w.1 c else 0
  have hvec : ∀ (w : A) (z : ℂ), Gv S (fun c : cs => (c : ℝ)) (vec w) z = transl S (cs' w.1) (a' w.1) z := by
    intro w z
    unfold Gv transl
    rw [Finset.sum_coe_sort cs (fun c => (((if c ∈ cs' w.1 then a' w.1 c else 0 : ℝ) : ℂ)) * g S (z - c))]
    symm
    exact Finset.sum_subset_zero_on_sdiff (Finset.subset_biUnion_of_mem cs' w.2)
      (fun c hc => by simp [(Finset.mem_sdiff.mp hc).2])
      (fun c hc => by simp [hc])
  let L : (A → ℝ) →ₗ[ℝ] (cs → ℝ) :=
    { toFun := fun x c => ∑ w, x w * vec w c
      map_add' := fun x y => by
        funext c
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r x => by
        funext c
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc] }
  have hGv : ∀ (x : A → ℝ) (z : ℂ), Gv S (fun c : cs => (c : ℝ)) (L x) z
      = ∑ w, (x w : ℂ) * transl S (cs' w.1) (a' w.1) z := by
    intro x z
    simp_rw [← hvec]
    unfold Gv
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    show ((∑ w, x w * vec w c : ℝ) : ℂ) * g S (z - c) = _
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ => ?_
    ring
  have hnegx : ∀ x : A → ℝ, x ≠ 0 → Q Z.γ (Gv S (fun c : cs => (c : ℝ)) (L x)) < 0 := by
    intro x hx
    set X := ∑ w, x w ^ 2 with hX
    have hX0 : 0 < X := by
      obtain ⟨w, hw⟩ := Function.ne_iff.mp hx
      exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨w, Finset.mem_univ w, by
        have : x w ≠ 0 := hw
        positivity⟩
    set e : A → ι → ℂ := fun w i => transl S (cs' w.1) (a' w.1) (Z.γ i) - tV Z w.1 I i with he
    set a : ι → ℂ := fun i => ∑ w, (x w : ℂ) * tV Z w.1 I i with ha
    set b : ι → ℂ := fun i => ∑ w, (x w : ℂ) * e w i with hb
    have hG : ∀ i, Gv S (fun c : cs => (c : ℝ)) (L x) (Z.γ i) = a i + b i := by
      intro i
      rw [hGv]
      simp only [ha, hb, he]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      ring
    have hare : ∀ i, (a i).re = 0 := by
      intro i
      simp only [ha, Complex.re_sum]
      refine Finset.sum_eq_zero fun w _ => ?_
      rw [Complex.re_ofReal_mul]
      simp only [tV]
      split_ifs <;> simp
    have hbn : ∀ i, ‖b i‖ ^ 2 ≤ X * ∑ w, ‖e w i‖ ^ 2 := by
      intro i
      have h1 : ‖b i‖ ≤ ∑ w, |x w| * ‖e w i‖ := by
        refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun w _ => ?_))
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun w => |x w|) (fun w => ‖e w i‖)
      simp only [sq_abs] at h2
      exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
    have hse : ∀ w : A, Summable (fun i => ‖e w i‖ ^ 2) := fun w => hs' w.1 w.2
    have hsmaj : Summable (fun i => X * ∑ w, ‖e w i‖ ^ 2) :=
      (summable_sum fun w _ => hse w).mul_left X
    have hsb : Summable (fun i => ‖b i‖ ^ 2) :=
      Summable.of_nonneg_of_le (fun _ => by positivity) hbn hsmaj
    have hsG := summable_Gv_norm Z S hS (fun c : cs => (c : ℝ)) (L x)
    have hsa : Summable (fun i => ‖a i‖ ^ 2) := by
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun i => ?_)
        ((hsG.mul_left 2).add (hsb.mul_left 2))
      have e1 : a i = Gv S (fun c : cs => (c : ℝ)) (L x) (Z.γ i) + (-b i) := by rw [hG]; ring
      rw [e1]
      simpa using norm_add_sq_le (Gv S (fun c : cs => (c : ℝ)) (L x) (Z.γ i)) (-b i)
    have hpt : ∀ i, ((Gv S (fun c : cs => (c : ℝ)) (L x) (Z.γ i)) ^ 2).re
        ≤ -(1 / 2) * ‖a i‖ ^ 2 + 3 * ‖b i‖ ^ 2 := by
      intro i
      rw [hG, sq, Complex.mul_re, Complex.add_re, Complex.add_im, hare i, Complex.sq_norm,
        Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply, hare i]
      nlinarith [sq_nonneg ((a i).im + 2 * (b i).im), sq_nonneg (b i).im, sq_nonneg (b i).re]
    have hQ : Q Z.γ (Gv S (fun c : cs => (c : ℝ)) (L x))
        ≤ -(1 / 2) * ∑' i, ‖a i‖ ^ 2 + 3 * ∑' i, ‖b i‖ ^ 2 := by
      have hm := (hsa.mul_left (-(1 / 2))).add (hsb.mul_left 3)
      calc Q Z.γ (Gv S (fun c : cs => (c : ℝ)) (L x))
          ≤ ∑' i, (-(1 / 2) * ‖a i‖ ^ 2 + 3 * ‖b i‖ ^ 2) :=
            (summable_Gv_sq Z S hS _ _).tsum_le_tsum hpt hm
        _ = _ := by
            rw [(hsa.mul_left (-(1 / 2))).tsum_add (hsb.mul_left 3), tsum_mul_left, tsum_mul_left]
    -- the lower bound on `a`
    have hidx : ∀ w : A, ∃ i, Z.γ i = w.1 := fun w => (hA w.1 w.2).2
    choose idx hidx using hidx
    have hidxinj : Function.Injective idx := fun w w' h => by
      apply Subtype.ext
      rw [← hidx w, ← hidx w', h]
    have haval : ∀ w : A, ‖a (idx w)‖ ^ 2 = x w ^ 2 := by
      intro w
      have hv : a (idx w) = (x w : ℂ) * I := by
        simp only [ha]
        rw [Finset.sum_eq_single w]
        · simp [tV, hidx w]
        · intro w' _ hne
          have hne1 : Z.γ (idx w) ≠ w'.1 := by
            rw [hidx w]
            exact fun h => hne (Subtype.ext h.symm)
          have hne2 : Z.γ (idx w) ≠ (starRingEnd ℂ) w'.1 := by
            rw [hidx w]
            intro h
            have h1 := (hA w.1 w.2).1
            have h2 := (hA w'.1 w'.2).1
            have h3 := congrArg Complex.im h
            simp only [Complex.conj_im] at h3
            linarith
          simp [tV, hne1, hne2]
        · simp
      rw [hv, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hageq : X ≤ ∑' i, ‖a i‖ ^ 2 := by
      have h1 := hsa.sum_le_tsum (Finset.univ.image idx) (fun _ _ => by positivity)
      rw [Finset.sum_image (fun w _ w' _ h => hidxinj h)] at h1
      simp only [haval] at h1
      exact h1
    have hbeq : ∑' i, ‖b i‖ ^ 2 ≤ X * ((N : ℝ) * η) := by
      calc ∑' i, ‖b i‖ ^ 2 ≤ ∑' i, X * ∑ w, ‖e w i‖ ^ 2 := hsb.tsum_le_tsum hbn hsmaj
        _ = X * ∑ w, ∑' i, ‖e w i‖ ^ 2 := by
            rw [tsum_mul_left, Summable.tsum_finsetSum fun w _ => hse w]
        _ ≤ X * ((N : ℝ) * η) := by
            refine mul_le_mul_of_nonneg_left ?_ hX0.le
            calc ∑ w, ∑' i, ‖e w i‖ ^ 2 ≤ ∑ _w : A, η :=
                  Finset.sum_le_sum fun w _ => (hl' w.1 w.2).le
              _ = (N : ℝ) * η := by
                  simp [hN]
    have hNη : (N : ℝ) * η ≤ 1 / 12 := by
      rw [hηdef, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    nlinarith
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    by_contra hne
    have h := hnegx x hne
    rw [hx] at h
    have h0 : Q Z.γ (Gv S (fun c : cs => (c : ℝ)) (0 : cs → ℝ)) = 0 := by
      unfold Q
      simp [Gv]
    linarith
  refine ⟨cs, LinearMap.range L, ?_, ?_⟩
  · rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  · rintro v ⟨x, rfl⟩ hv
    exact hnegx x fun e => hv (by rw [e, map_zero])

/-- **Theorem 4.2.b, the exact negative index, `r` finite:** the largest dimension of a negative definite
subspace, over all finite families of translates, is the number of distinct pairs. -/
theorem neg_index_exact (Z : Spectrum ι) (S : ℝ) (hS : 0 < S) (hfin : (offUpper Z.γ).Finite) :
    (∃ (cs : Finset ℝ) (V : Submodule ℝ (cs → ℝ)), Module.finrank ℝ V = hfin.toFinset.card ∧
      ∀ v ∈ V, v ≠ 0 → Q Z.γ (Gv S (fun c : cs => (c : ℝ)) v) < 0) ∧
    ∀ (cs : Finset ℝ) (V : Submodule ℝ (cs → ℝ)),
      (∀ v ∈ V, v ≠ 0 → Q Z.γ (Gv S (fun c : cs => (c : ℝ)) v) < 0) →
      Module.finrank ℝ V ≤ hfin.toFinset.card :=
  ⟨neg_index_ge Z S hS hfin.toFinset fun _ hw => hfin.mem_toFinset.mp hw,
    fun _ V hV => neg_index_le Z S hS _ hfin V hV⟩

/-- **Theorem 4.2.b, the negative index, `r` infinite:** every dimension is reached. -/
theorem neg_index_infinite (Z : Spectrum ι) (S : ℝ) (hS : 0 < S) (hinf : (offUpper Z.γ).Infinite)
    (m : ℕ) : ∃ (cs : Finset ℝ) (V : Submodule ℝ (cs → ℝ)), Module.finrank ℝ V = m ∧
      ∀ v ∈ V, v ≠ 0 → Q Z.γ (Gv S (fun c : cs => (c : ℝ)) v) < 0 := by
  obtain ⟨t, ht, hc⟩ := hinf.exists_subset_card_eq m
  rw [← hc]
  exact neg_index_ge Z S hS t fun w hw => ht hw

end Density

end Topimatic.RigidityFull

