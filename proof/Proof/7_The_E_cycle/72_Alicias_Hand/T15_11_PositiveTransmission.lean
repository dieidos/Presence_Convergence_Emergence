/- Principal attachment: T15; location: Proof.
Used by the 33 anchors: AF, T1, T10, T2. -/
import Proof.«1_Framework».T01_15_MirrorRealization
import Proof.«1_Framework».T01_10_Equivalences
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_01_TwoReadings
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_02_MirrorReflection

/-! The Hand as a probe for transmission. No arithmetic success is assumed to
follow from a silent side, an empty H1, or a finite certificate.
The new interface permits a measured identification error. -/
noncomputable section
open Matrix
namespace Topimatic.HandTransmission
open CohomologyTransmission CollectiveTransmission

variable {X : Type*} [Fintype X] [DecidableEq X]

omit [Fintype X] [DecidableEq X] in
/-- Collective rotation volume: phase differences give a Euclidean Gram. -/
theorem rotation_difference_volume (s : Finset X) (u θ : X → ℝ) :
    (∑ i ∈ s, ∑ j ∈ s, u i*u j*Real.cos (θ i-θ j)) =
      (∑ i ∈ s, u i*Real.cos (θ i))^2 + (∑ i ∈ s, u i*Real.sin (θ i))^2 := by
  simp only [pow_two, Finset.sum_mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Real.cos_sub]
  ring

omit [Fintype X] [DecidableEq X] in
/-- Phase sums, occurring at the midpoint in Presence, retain a negative square. -/
theorem rotation_sum_volume (s : Finset X) (u θ : X → ℝ) :
    (∑ i ∈ s, ∑ j ∈ s, u i*u j*Real.cos (θ i+θ j)) =
      (∑ i ∈ s, u i*Real.cos (θ i))^2 - (∑ i ∈ s, u i*Real.sin (θ i))^2 := by
  simp only [pow_two, Finset.sum_mul_sum]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Real.cos_add]
  ring


/-- An exchanged pair has energy -2 and squared norm 2: the finite antisymmetric probe. -/
theorem exchanged_probe (σ : X → X) (hinv : Function.Involutive σ)
    (i : X) (hne : σ i ≠ i) :
    ∃ v : X → ℝ, mirrorEnergy σ v = -2 ∧ v ⬝ᵥ v = 2 := by
  have hne' : i ≠ σ i := Ne.symm hne
  let v : X → ℝ := fun z => if z=i then 1 else if z=σ i then -1 else 0
  have hv : ∀ z, v z*v (σ z) =
      -(if z=i then (1:ℝ) else 0)-(if z=σ i then (1:ℝ) else 0) := by
    intro z
    by_cases hzi : z=i
    · subst z; simp [v, hne, hne']
    · by_cases hzs : z=σ i
      · subst z; simp [v, hne, hinv i]
      · have h1 : σ z ≠ i := by
          intro h
          apply hzs
          have hh := congrArg σ h
          simpa only [hinv z] using hh
        have h2 : σ z ≠ σ i := fun h => hzi (hinv.injective h)
        simp [v, hzi, hzs, h1, h2]
  have hn : ∀ z, v z*v z =
      (if z=i then (1:ℝ) else 0)+(if z=σ i then (1:ℝ) else 0) := by
    intro z
    by_cases hzi : z=i
    · subst z; simp [v, hne']
    · by_cases hzs : z=σ i <;> simp [v, hzi, hzs, hne]
  refine ⟨v, ?_, ?_⟩
  · unfold mirrorEnergy; simp_rw [hv]; norm_num
  · unfold dotProduct; simp_rw [hn]; norm_num [Finset.sum_add_distrib]

/-- A strict lower barrier above -1 excludes every exchanged pair. -/
theorem fixed_of_lower_gap (σ : X → X) (hinv : Function.Involutive σ)
    (b : ℝ) (hb : -1 < b)
    (hlower : ∀ v : X → ℝ, b*(v ⬝ᵥ v) ≤ mirrorEnergy σ v) :
    ∀ i, σ i=i := by
  intro i
  by_contra hne
  obtain ⟨v, hv, hn⟩ := exchanged_probe σ hinv i hne
  have h := hlower v
  rw [hv, hn] at h
  linarith

/-- Exact identification is unnecessary: lower bound minus identification error > -1 suffices.
This proves positivity of the mirror, not positivity of the approximating form T. -/
theorem fixed_of_approximation (σ : X → X) (hinv : Function.Involutive σ)
    (T : (X → ℝ) → ℝ) (b τ : ℝ) (hgap : -1 < b-τ)
    (hlower : ∀ v, b*(v ⬝ᵥ v) ≤ T v)
    (herror : ∀ v, |T v-mirrorEnergy σ v| ≤ τ*(v ⬝ᵥ v)) :
    ∀ i, σ i=i := by
  apply fixed_of_lower_gap σ hinv (b-τ) hgap
  intro v
  have he := (abs_le.mp (herror v)).2
  have hl := hlower v
  nlinarith

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- Schur's measured budget and a measured mirror identification combine additively. -/
theorem fixed_of_approximate_budget (A : Matrix m m ℝ) (B C : Matrix m X ℝ)
    (D : Matrix X X ℝ) (hA : A.IsHermitian) [Invertible A]
    (σ : X → X) (hinv : Function.Involutive σ) (a η κ τ : ℝ) (ha : 0<a)
    (hgap : -1 < κ-η^2/a-τ)
    (hcoercive : ∀ x : m → ℝ, a*(x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x))
    (herror : ∀ y : X → ℝ, (error A B C *ᵥ y) ⬝ᵥ (error A B C *ᵥ y) ≤ η^2*(y ⬝ᵥ y))
    (hrem : ∀ y : X → ℝ, κ*(y ⬝ᵥ y) ≤ y ⬝ᵥ (remainder A B C D *ᵥ y))
    (hidentify : ∀ y, |y ⬝ᵥ ((D-Bᴴ*A⁻¹*B) *ᵥ y)-mirrorEnergy σ y| ≤ τ*(y ⬝ᵥ y)) :
    ∀ i, σ i=i :=
  fixed_of_approximation σ hinv _ (κ-η^2/a) τ hgap
    (residual_lower_bound A B C D hA a η κ ha hcoercive herror hrem) hidentify


/-- The remaining collective contribution, not the silent slope, decides the sign. -/
theorem void_remainder_threshold (S δ t r : ℝ) (hv : HandChain.IsVoid S δ t) :
    0 ≤ TwoLevels.f S δ t+r ↔
      2*Real.exp ((δ^2-t^2)/S^2)*Real.sin (Real.arctan (δ/t)) ≤ r := by
  rw [(TwoLevels.stationary_at_void S δ t hv.1 hv.2).2]
  constructor <;> intro h <;> linarith


/-- The universal arithmetic obligation: approximate certificates on every finite
mirror-stable spectral block suffice. Their existence is explicitly an input. -/
theorem rh_of_finite_approximate_certificates {ι : Type*} (Z : Spectrum ι)
    (hcert : ∀ (F : Finset ι) (hF : ∀ i ∈ F, MirrorTate.mirrorInv Z i ∈ F),
      ∃ (T : (F → ℝ) → ℝ) (b τ : ℝ), -1 < b-τ ∧
        (∀ v, b*(v ⬝ᵥ v) ≤ T v) ∧
        (∀ v, |T v-mirrorEnergy (MirrorTate.mirOn Z F hF) v| ≤ τ*(v ⬝ᵥ v))) :
    RiemannHypothesis := by
  classical
  apply (rh_iff_positive_cohomology Z).mpr
  intro F hF
  obtain ⟨T, b, τ, hgap, hlower, herror⟩ := hcert F hF
  apply (transmitsMirror_iff_fixed _ (MirrorTate.mirOn_inv Z F hF)).mpr
  exact fixed_of_approximation _ (MirrorTate.mirOn_inv Z F hF) T b τ hgap hlower herror

end Topimatic.HandTransmission
