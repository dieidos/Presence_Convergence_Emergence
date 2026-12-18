/- Principal attachment: T9; location: Proof.
Used by the 33 anchors: A11. -/
import Proof.«1_Framework».T01_07_NewPivots
import Proof.«7_The_E_cycle».«71_Presence».T13_01_PlaceValuation
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_01_TwoReadings
import Proof.«1_Framework».T01_06_UniformGap

/-! Positive transmission means an exact extension by a nonnegative energy,
preserving the old coordinate. It does not mean copying data or predicting a sign.
The scalar block is the two-term interface of the Hand. -/
noncomputable section
namespace Topimatic.Transmission

def energy (a b d x y : ℝ) : ℝ := a*x^2 + 2*b*x*y + d*y^2

/-- Old energy `a*x²` is retained at `y=0`; all interactions are realized. -/
def Transmits (a b d : ℝ) : Prop :=
  ∃ h r : ℝ, 0 ≤ r ∧ ∀ x y, energy a b d x y = a*(x+h*y)^2+r*y^2

theorem complete_square (a b d x y : ℝ) (ha : a ≠ 0) :
    energy a b d x y = a*(x+(b/a)*y)^2+(d-b^2/a)*y^2 := by
  unfold energy
  field_simp
  ring

theorem positive_iff_transmits (a b d : ℝ) (ha : 0 < a) :
    (∀ x y, 0 ≤ energy a b d x y) ↔ Transmits a b d := by
  constructor
  · intro hp
    refine ⟨b/a, d-b^2/a, ?_, fun x y => complete_square a b d x y (ne_of_gt ha)⟩
    have h := hp (-(b/a)) 1
    rw [complete_square a b d _ _ (ne_of_gt ha)] at h
    simpa using h
  · rintro ⟨h, r, hr, he⟩ x y
    rw [he]
    positivity

theorem transmits_iff_residual (a b d : ℝ) (ha : 0 < a) :
    Transmits a b d ↔ 0 ≤ d-b^2/a := by
  constructor
  · intro h
    have hp := (positive_iff_transmits a b d ha).mpr h (-(b/a)) 1
    rw [complete_square a b d _ _ (ne_of_gt ha)] at hp
    simpa using hp
  · intro h
    exact ⟨b/a, d-b^2/a, h, fun x y => complete_square a b d x y (ne_of_gt ha)⟩


/-- The Hand's plus/minus coordinates retain the mixed term. -/
theorem hand_coordinates (a b d u v : ℝ) :
    energy a b d (u+v) (u-v) =
      (a+2*b+d)*u^2 + 2*(a-d)*u*v + (a-2*b+d)*v^2 := by
  unfold energy
  ring

/-- The complete Hand reading is equivalent to positivity, hence transmission. -/
theorem transmits_iff_hand (a b d : ℝ) (ha : 0 < a) :
    Transmits a b d ↔ ∀ u v,
      0 ≤ (a+2*b+d)*u^2 + 2*(a-d)*u*v + (a-2*b+d)*v^2 := by
  rw [← positive_iff_transmits a b d ha]
  constructor
  · intro hp u v
    rw [← hand_coordinates]
    exact hp (u+v) (u-v)
  · intro hp x y
    have h := hp ((x+y)/2) ((x-y)/2)
    rw [← hand_coordinates] at h
    convert h using 1; congr 1 <;> ring

/-- Actual Gaussian Hand identity: an off-line pair has a negative minus reading
when its sine is nonzero. This is a contribution, not the full zeta sum. -/
theorem hand_pair_negative (S t δ : ℝ) (hS : S ≠ 0)
    (hsin : Real.sin (t*δ/S^2) ≠ 0) :
    (TwoLevels.Gm S t ((δ : ℂ)*Complex.I)^2).re < 0 := by
  rw [(TwoLevels.squares_on_pair S t δ hS).2]
  simp only [Complex.ofReal_re]
  have he := Real.exp_pos ((δ^2-t^2)/S^2)
  have hs := sq_pos_of_ne_zero hsin
  nlinarith [mul_pos he hs]


/-- Relative error consumes margin. The prover must prove both bounds. -/
theorem transport_margin {X : Type*} (q₀ q₁ r : X → ℝ) (μ ε : ℝ)
    (h₀ : ∀ x, μ*r x ≤ q₀ x) (he : ∀ x, |q₁ x-q₀ x| ≤ ε*r x) :
    ∀ x, (μ-ε)*r x ≤ q₁ x := by
  intro x
  have h := (abs_le.mp (he x)).1
  have hbase := h₀ x
  nlinarith


/-- The common model-error implication, before selecting a reading of RH. -/
theorem rh_of_model_error {ι : Type*} (Z : Spectrum ι)
    (S : ℝ) (hS : 0 < S) (model : Finset ℝ → (ℝ → ℝ) → ℝ)
    (μ ε : ℝ) (hgap : -1 < μ-ε)
    (hmodel : ∀ cs a, μ*(∑' i, ‖transl S cs a (Z.γ i)‖^2) ≤ model cs a)
    (herror : ∀ cs a, |Q Z.γ (transl S cs a) - model cs a| ≤
      ε*(∑' i, ‖transl S cs a (Z.γ i)‖^2)) : RiemannHypothesis := by
  apply AliciaAudit.rh_of_uniform_lower_gap Z S hS (μ-ε) hgap
  intro cs a
  have hm := hmodel cs a
  have he := (abs_le.mp (herror cs a)).1
  nlinarith


example : Transmits 1 (1/2) 1 := by
  rw [transmits_iff_residual 1 (1/2) 1 (by norm_num)]
  norm_num
example : ¬ Transmits 1 2 1 := by
  rw [transmits_iff_residual 1 2 1 (by norm_num)]
  norm_num

section Filling
open Matrix
variable {m : Type*} [Fintype m] [DecidableEq m]


variable {V V' : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup V'] [InnerProductSpace ℝ V']


end Filling

end Topimatic.Transmission
