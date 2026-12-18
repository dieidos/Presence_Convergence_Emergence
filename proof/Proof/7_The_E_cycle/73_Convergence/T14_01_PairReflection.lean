/- Principal attachment: T14; location: Proof.
Used by the 33 anchors: none; support of T14, imported by its link T14_07_Link (not a proved step of the path). -/
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_07_CenterUniqueness

/-!
# The pair has no side of its own: the reflection identity

A pair `x₁ ± iδ` is read from the midpoint `m = x₁ + a` of two centres `m ∓ t`, with weights
`λ` (at `m − t`) and `μ` (at `m + t`). Its points, seen from `m`, are `w = ±iδ − a`.
The reflection `z ↦ 2x₁ − z` fixes the pair and exchanges the two centres, so for the pair's part:

  `Q(λ, μ ; −a) = Q(μ, λ ; a)`,

for the linear reading (the smoothed density `k`, kernel `kk`) and for the form `Q_S` (kernel `g`).
The only input is that the kernel is even: the statements hold for any even `f : ℂ → ℂ`.

* `pair_part_reflect`, `quad_part_reflect`: the identity, linear and quadratic;
* `quad_part_eq_pairPart`: the case `λ = μ = 1` is `CentreSide.pairPart (Gp S t)`.

Odd readings change sign with `a`, but a zero on the line at `x₁` does the same: they place `x₁`;
they do not give the pair a side.

No `sorry`, no `axiom`.
-/

open Complex Topimatic Topimatic.TwoLevels

noncomputable section

namespace Topimatic.PairReflect

/-- The upper point of the pair, seen from the midpoint: `x₁ + iδ − m`. -/
def wUp (δ a : ℝ) : ℂ := (δ : ℂ) * I - (a : ℂ)

/-- The lower point of the pair, seen from the midpoint: `x₁ − iδ − m`. -/
def wDown (δ a : ℝ) : ℂ := -((δ : ℂ) * I) - (a : ℂ)

/-- The pair's part of `λ k(m − t) + μ k(m + t)`, for a kernel `f`. -/
def linPart (f : ℂ → ℂ) (t δ lam mu a : ℝ) : ℝ :=
  lam * ((f (wUp δ a + t)).re + (f (wDown δ a + t)).re)
    + mu * ((f (wUp δ a - t)).re + (f (wDown δ a - t)).re)

/-- The combination `λ f(· − (m − t)) + μ f(· − (m + t))`, at the distance `w` from `m`. -/
def comb (f : ℂ → ℂ) (t lam mu : ℝ) (w : ℂ) : ℂ :=
  (lam : ℂ) * f (w + t) + (mu : ℂ) * f (w - t)

/-- The pair's part of the form `Q_S(G) = Σ Re G(γ)²`. -/
def quadPart (f : ℂ → ℂ) (t δ lam mu a : ℝ) : ℝ :=
  ((comb f t lam mu (wUp δ a)) ^ 2).re + ((comb f t lam mu (wDown δ a)) ^ 2).re

lemma up_plus (δ a t : ℝ) : wUp δ (-a) + t = -(wDown δ a - t) := by
  unfold wUp wDown; push_cast; ring

lemma up_minus (δ a t : ℝ) : wUp δ (-a) - t = -(wDown δ a + t) := by
  unfold wUp wDown; push_cast; ring

lemma down_plus (δ a t : ℝ) : wDown δ (-a) + t = -(wUp δ a - t) := by
  unfold wUp wDown; push_cast; ring

lemma down_minus (δ a t : ℝ) : wDown δ (-a) - t = -(wUp δ a + t) := by
  unfold wUp wDown; push_cast; ring

/-- **The reflection identity, linear.** -/
theorem pair_part_reflect (f : ℂ → ℂ) (hf : ∀ w, f (-w) = f w) (t δ lam mu a : ℝ) :
    linPart f t δ lam mu (-a) = linPart f t δ mu lam a := by
  unfold linPart
  rw [up_plus, up_minus, down_plus, down_minus, hf, hf, hf, hf]
  ring



lemma comb_up (f : ℂ → ℂ) (hf : ∀ w, f (-w) = f w) (t δ lam mu a : ℝ) :
    comb f t lam mu (wUp δ (-a)) = comb f t mu lam (wDown δ a) := by
  unfold comb
  rw [up_plus, up_minus, hf, hf]
  ring

lemma comb_down (f : ℂ → ℂ) (hf : ∀ w, f (-w) = f w) (t δ lam mu a : ℝ) :
    comb f t lam mu (wDown δ (-a)) = comb f t mu lam (wUp δ a) := by
  unfold comb
  rw [down_plus, down_minus, hf, hf]
  ring

/-- **The reflection identity, quadratic.** -/
theorem quad_part_reflect (f : ℂ → ℂ) (hf : ∀ w, f (-w) = f w) (t δ lam mu a : ℝ) :
    quadPart f t δ lam mu (-a) = quadPart f t δ mu lam a := by
  unfold quadPart
  rw [comb_up f hf, comb_down f hf]
  ring


/-! ## The two kernels of the article -/

/-- The case `λ = μ = 1` is the palm of `CentreSide`. -/
theorem quad_part_eq_pairPart (S t δ a : ℝ) :
    quadPart (TwoLevels.g S) t δ 1 1 a = CentreSide.pairPart (Gp S t) δ a := by
  unfold quadPart comb CentreSide.pairPart Gp wUp wDown
  push_cast
  rw [one_mul, one_mul, one_mul, one_mul, add_comm (TwoLevels.g S ((δ : ℂ) * I - a + t)),
    add_comm (TwoLevels.g S (-((δ : ℂ) * I) - a + t))]






end Topimatic.PairReflect

