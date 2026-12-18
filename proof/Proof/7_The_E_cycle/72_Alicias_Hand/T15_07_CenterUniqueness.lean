/- Principal attachment: T15; location: Proof.
Used by the 33 anchors: none; support of T15, imported by its link T15_24_Link (not a proved step of the path). -/
import Proof.«4_Entry_before_P».«42_Density_and_rigidity».T03_02_Density

/-!
# The side is invisible to the form of one combination

The midpoint of the two translates is at `x₁ + a`; on the pair `x₁ ± iδ` the values are read at
`w = ±iδ − a`. Moving the midpoint to the other side, `a ↦ −a`, conjugates the value of `G₊` on the
pair (`Gp_flip`) and turns that of `G₋` into minus its conjugate (`Gm_flip`):

* `side_invisible_Gp`, `side_invisible_Gm`: the pair's part of the form, `Re G(γ)² + Re G(γ̄)²`, is
  the same for `a` and `−a` — the form does not.

This is the case `λ = μ` of the exact invariant (T13): for the pair's part, `Q(λ, μ ; −a) = Q(μ, λ ; a)`,
by the reflection `z ↦ 2x₁ − z`. Odd readings (the difference `k(m − t) − k(m + t)`, slopes) do change
sign with `a`, but a zero *on the line* at `x₁` gives the same sign: they read the place `x₁`, not the
side of the pair nor its deviation. The pair has no side of its own; its deviation is seen only through the
sign of `Q` (`not_RH_of_negative_by_primes`, T13).

`centre_iff`: the centre lemma (i), both directions (`⇒` is `PairBridge.centre_unique`).

No `sorry`, no `axiom`.
-/

open Complex Topimatic Topimatic.TwoLevels

noncomputable section

namespace Topimatic.CentreSide

lemma re_sq_conj (z : ℂ) : (((starRingEnd ℂ) z) ^ 2).re = (z ^ 2).re := by
  rw [← map_pow, Complex.conj_re]


/-- `g(w̄) = conj g(w)`, for the `g` of `TwoLevels`. -/
lemma tg_conj (S : ℝ) (w : ℂ) :
    TwoLevels.g S ((starRingEnd ℂ) w) = (starRingEnd ℂ) (TwoLevels.g S w) := by
  unfold TwoLevels.g
  rw [← Complex.exp_conj]
  congr 1
  simp [map_div₀, map_pow, map_ofNat (starRingEnd ℂ) 2]

lemma conj_m (δ a t : ℝ) : (starRingEnd ℂ) ((δ : ℂ) * I - a - t) = -((δ : ℂ) * I) - a - t := by
  rw [map_sub, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.conj_ofReal,
    Complex.conj_ofReal]
  ring

lemma conj_p (δ a t : ℝ) : (starRingEnd ℂ) ((δ : ℂ) * I - a + t) = -((δ : ℂ) * I) - a + t := by
  rw [map_add, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.conj_ofReal,
    Complex.conj_ofReal]
  ring

/-- Moving the midpoint across `x₁` conjugates `G₊` on the pair. -/
theorem Gp_flip (S t δ a : ℝ) :
    Gp S t ((δ : ℂ) * I + a) = (starRingEnd ℂ) (Gp S t ((δ : ℂ) * I - a)) := by
  unfold Gp
  rw [map_add, ← tg_conj, ← tg_conj, conj_m, conj_p]
  have e1 : -((δ : ℂ) * I) - a - t = -((δ : ℂ) * I + a + t) := by ring
  have e2 : -((δ : ℂ) * I) - a + t = -((δ : ℂ) * I + a - t) := by ring
  rw [e1, e2, PairBridge.g_even, PairBridge.g_even]
  ring

/-- Moving the midpoint across `x₁` turns `G₋` into minus its conjugate on the pair. -/
theorem Gm_flip (S t δ a : ℝ) :
    Gm S t ((δ : ℂ) * I + a) = -(starRingEnd ℂ) (Gm S t ((δ : ℂ) * I - a)) := by
  unfold Gm
  rw [map_sub, ← tg_conj, ← tg_conj, conj_m, conj_p]
  have e1 : -((δ : ℂ) * I) - a - t = -((δ : ℂ) * I + a + t) := by ring
  have e2 : -((δ : ℂ) * I) - a + t = -((δ : ℂ) * I + a - t) := by ring
  rw [e1, e2, PairBridge.g_even, PairBridge.g_even]
  ring

/-- At the conjugate point of the pair, `G₊` takes the conjugate value. -/
theorem Gp_lower (S t δ a : ℝ) :
    Gp S t (-((δ : ℂ) * I) - a) = (starRingEnd ℂ) (Gp S t ((δ : ℂ) * I - a)) := by
  unfold Gp
  rw [map_add, ← tg_conj, ← tg_conj, conj_m, conj_p]

/-- At the conjugate point of the pair, `G₋` takes the conjugate value. -/
theorem Gm_lower (S t δ a : ℝ) :
    Gm S t (-((δ : ℂ) * I) - a) = (starRingEnd ℂ) (Gm S t ((δ : ℂ) * I - a)) := by
  unfold Gm
  rw [map_sub, ← tg_conj, ← tg_conj, conj_m, conj_p]

/-- The pair's part of the form `Q_S(G) = Σ Re G(γ)²`: its two points `x₁ ± iδ`. -/
def pairPart (G : ℂ → ℂ) (δ a : ℝ) : ℝ :=
  (G ((δ : ℂ) * I - a) ^ 2).re + (G (-((δ : ℂ) * I) - a) ^ 2).re

lemma pairPart_Gp (S t δ a : ℝ) :
    pairPart (Gp S t) δ a = 2 * ((Gp S t ((δ : ℂ) * I - a)) ^ 2).re := by
  unfold pairPart
  rw [Gp_lower, re_sq_conj]
  ring

lemma pairPart_Gm (S t δ a : ℝ) :
    pairPart (Gm S t) δ a = 2 * ((Gm S t ((δ : ℂ) * I - a)) ^ 2).re := by
  unfold pairPart
  rw [Gm_lower, re_sq_conj]
  ring

/-- **The form does not see the side (palm).** -/
theorem side_invisible_Gp (S t δ a : ℝ) : pairPart (Gp S t) δ (-a) = pairPart (Gp S t) δ a := by
  rw [pairPart_Gp, pairPart_Gp]
  have e : (δ : ℂ) * I - ((-a : ℝ) : ℂ) = (δ : ℂ) * I + a := by push_cast; ring
  rw [e, Gp_flip, re_sq_conj]

/-- **The form does not see the side (fingers).** -/
theorem side_invisible_Gm (S t δ a : ℝ) : pairPart (Gm S t) δ (-a) = pairPart (Gm S t) δ a := by
  rw [pairPart_Gm, pairPart_Gm]
  have e : (δ : ℂ) * I - ((-a : ℝ) : ℂ) = (δ : ℂ) * I + a := by push_cast; ring
  rw [e, Gm_flip, neg_sq, re_sq_conj]









/-! ## The centre lemma, both directions -/

/-- At the centre, `G₊` is real on the pair. -/
theorem Gp_real_at_centre (S t δ : ℝ) : (Gp S t ((δ : ℂ) * I - ((0 : ℝ) : ℂ))).im = 0 := by
  have h := Gp_flip S t δ 0
  rw [Complex.ofReal_zero, add_zero, sub_zero] at h
  rw [Complex.ofReal_zero, sub_zero]
  exact Complex.conj_eq_iff_im.mp h.symm

/-- At the centre, `G₋` is purely imaginary on the pair. -/
theorem Gm_imag_at_centre (S t δ : ℝ) : (Gm S t ((δ : ℂ) * I - ((0 : ℝ) : ℂ))).re = 0 := by
  have h := Gm_flip S t δ 0
  rw [Complex.ofReal_zero, add_zero, sub_zero] at h
  rw [Complex.ofReal_zero, sub_zero]
  have hre := congrArg Complex.re h
  rw [Complex.neg_re, Complex.conj_re] at hre
  linarith

/-- **The centre lemma (i), both directions:** `G₊` real and `G₋` purely imaginary on the pair exactly
when the midpoint is `x₁`. The direction `⇒` is `PairBridge.centre_unique`. -/
theorem centre_iff (S t δ a : ℝ) (hS : S ≠ 0) (ht : t ≠ 0) :
    ((Gp S t ((δ : ℂ) * I - a)).im = 0 ∧ (Gm S t ((δ : ℂ) * I - a)).re = 0) ↔ a = 0 := by
  constructor
  · rintro ⟨hp, hm⟩
    exact PairBridge.centre_unique S t δ a hS ht hp hm
  · rintro rfl
    exact ⟨Gp_real_at_centre S t δ, Gm_imag_at_centre S t δ⟩

end Topimatic.CentreSide

