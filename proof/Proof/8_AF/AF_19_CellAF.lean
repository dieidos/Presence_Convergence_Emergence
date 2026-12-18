/- Principal attachment: AF; location: Proof.
Used by the 33 anchors: none (outside the closure of the 33 anchors).
Role: support of AF, attached to its link of the schema path; not a proved step of the path. -/
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_20_CentreConvexity
import Proof.«8_AF».AF_15_PairMomentCertificate

/-! The link from the finite contract of AF, on the cell, to the Quadratic.

In the diagram, on a cell of two occurrences: T13 proposes the center through the first moment
`p₁ = u + v`, T14 tests the separation through the discriminant `Δ = 2p₂ − p₁²`, the Hand keeps
both indices, and AF passes the receipt to T16. The finite contract of AF in `AF_16_CellReturn`
(`AliciaHeart.same_height_recenter_alternative`) brackets exactly
`Δ = Re (2(u² + v²) − (u + v)²)`.

On the Quadratic side, the tension gap `F(m+h)·F(m−h) − F(m)²` is a sum of terms, one per pair
of zeros. This file proves that the term of a stable cell has
the sign of its discriminant:
* `cellTerm_real`, `cellTerm_conj`: two occurrences on the line give a nonnegative term, a pair
  exchanged by the mirror gives a nonpositive term;
* `cell_in_tension`: for a stable cell of ζ, the term is real, nonnegative if `Δ ≥ 0`,
  nonpositive if `Δ < 0`.
The discriminant bracketed by AF thus decides in which direction the cell pulls the tension.

Nothing is said here about the sign of `Δ` for the cells of ζ; the statement that `Δ ≥ 0` on
every stable cell is equivalent to RH. -/

noncomputable section

open Topimatic Classical

namespace Topimatic.CellAF

open MirrorTate

/-- The weight of a zero `z` in `F_S`, read at center `m`: `e^{−z²/S² + 2zm/S²}`. -/
def wgt (S m : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-(z ^ 2) / (S : ℂ) ^ 2 + 2 * z * m / (S : ℂ) ^ 2)

/-- The term of a cell `{u, v}` in the tension gap, at center `m` and step `h`. -/
def cellTerm (S m h : ℝ) (u v : ℂ) : ℂ :=
  4 * (wgt S m u * wgt S m v)
    * Complex.sinh ((2 * u / (S : ℂ) ^ 2 - 2 * v / (S : ℂ) ^ 2) * h / 2) ^ 2


/-- **Two occurrences on the line**: the cell term is a nonnegative real. -/
theorem cellTerm_real (S m h x y : ℝ) :
    cellTerm S m h (x : ℂ) (y : ℂ)
      = ((4 * (Real.exp (-(x ^ 2) / S ^ 2 + 2 * x * m / S ^ 2)
          * Real.exp (-(y ^ 2) / S ^ 2 + 2 * y * m / S ^ 2))
          * Real.sinh ((2 * x / S ^ 2 - 2 * y / S ^ 2) * h / 2) ^ 2 : ℝ) : ℂ) := by
  unfold cellTerm wgt
  push_cast
  ring

/-- **A pair exchanged by the mirror**: the cell term is a nonpositive real. -/
theorem cellTerm_conj (S m h : ℝ) (u : ℂ) :
    cellTerm S m h u (starRingEnd ℂ u)
      = ((-(4 * Complex.normSq (wgt S m u) * Real.sin (2 * u.im * h / S ^ 2) ^ 2) : ℝ) : ℂ) := by
  have hw : wgt S m (starRingEnd ℂ u) = starRingEnd ℂ (wgt S m u) := by
    unfold wgt
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_add, map_div₀, map_mul, map_neg, map_pow, Complex.conj_ofReal, map_ofNat]
  have harg : (2 * u / (S : ℂ) ^ 2 - 2 * (starRingEnd ℂ u) / (S : ℂ) ^ 2) * h / 2
      = ((2 * u.im * h / S ^ 2 : ℝ) : ℂ) * Complex.I := by
    have e : (2 * u / (S : ℂ) ^ 2 - 2 * (starRingEnd ℂ u) / (S : ℂ) ^ 2) * h / 2
        = (u - starRingEnd ℂ u) * (h / (S : ℂ) ^ 2) := by ring
    rw [e, Complex.sub_conj]
    push_cast
    ring
  unfold cellTerm
  rw [hw, Complex.mul_conj, harg, Complex.sinh_mul_I, mul_pow, Complex.I_sq]
  push_cast
  ring

/-- A stable cell of two occurrences: either both are on the line, or the mirror exchanges them
(restates `AliciaHeart.stable_pair_readings` of `AF_15_PairMomentCertificate`). -/
theorem stable_pair_readings {i j : ZetaSpectrum.Idx}
    (stable : TopimaticsClosure.Stable (mirrorInv ZetaSpectrum.spectrum) {i, j}) :
    ((ZetaSpectrum.spectrum.γ i).im = 0 ∧ (ZetaSpectrum.spectrum.γ j).im = 0)
      ∨ ZetaSpectrum.spectrum.γ j = (starRingEnd ℂ) (ZetaSpectrum.spectrum.γ i) := by
  by_cases hi : mirrorInv ZetaSpectrum.spectrum i = i
  · by_cases hj : mirrorInv ZetaSpectrum.spectrum j = j
    · exact Or.inl ⟨(mirrorInv_fixed_iff ZetaSpectrum.spectrum i).mp hi,
        (mirrorInv_fixed_iff ZetaSpectrum.spectrum j).mp hj⟩
    · have mem := stable j (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at mem
      have eq := mirrorInv_spec ZetaSpectrum.spectrum j
      rw [mem.resolve_right hj] at eq
      exact Or.inr (by rw [eq, Complex.conj_conj])
  · have mem := stable i (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at mem
    have eq := mirrorInv_spec ZetaSpectrum.spectrum i
    rw [mem.resolve_left hi] at eq
    exact Or.inr eq

/-- **The cell in the tension.** For a stable cell of two occurrences of ζ, the cell term in the
tension gap is real; it is nonnegative if the discriminant `Δ = Re (2(u² + v²) − (u + v)²)` is
nonnegative, and nonpositive if `Δ` is negative. This is the discriminant bracketed by the finite
contract of AF. -/
theorem cell_in_tension {i j : ZetaSpectrum.Idx}
    (stable : TopimaticsClosure.Stable (mirrorInv ZetaSpectrum.spectrum) {i, j})
    (S m h : ℝ) :
    (cellTerm S m h (ZetaSpectrum.spectrum.γ i) (ZetaSpectrum.spectrum.γ j)).im = 0 ∧
    (0 ≤ (2 * ((ZetaSpectrum.spectrum.γ i) ^ 2 + (ZetaSpectrum.spectrum.γ j) ^ 2)
          - (ZetaSpectrum.spectrum.γ i + ZetaSpectrum.spectrum.γ j) ^ 2).re →
      0 ≤ (cellTerm S m h (ZetaSpectrum.spectrum.γ i) (ZetaSpectrum.spectrum.γ j)).re) ∧
    ((2 * ((ZetaSpectrum.spectrum.γ i) ^ 2 + (ZetaSpectrum.spectrum.γ j) ^ 2)
          - (ZetaSpectrum.spectrum.γ i + ZetaSpectrum.spectrum.γ j) ^ 2).re < 0 →
      (cellTerm S m h (ZetaSpectrum.spectrum.γ i) (ZetaSpectrum.spectrum.γ j)).re ≤ 0) := by
  rcases stable_pair_readings stable with ⟨hi, hj⟩ | pair
  · -- both occurrences are on the line
    obtain ⟨x, hx⟩ : ∃ x : ℝ, ZetaSpectrum.spectrum.γ i = (x : ℂ) :=
      ⟨(ZetaSpectrum.spectrum.γ i).re, Complex.ext (by simp) (by simp [hi])⟩
    obtain ⟨y, hy⟩ : ∃ y : ℝ, ZetaSpectrum.spectrum.γ j = (y : ℂ) :=
      ⟨(ZetaSpectrum.spectrum.γ j).re, Complex.ext (by simp) (by simp [hj])⟩
    rw [hx, hy, cellTerm_real]
    have hΔ : (2 * (((x : ℂ)) ^ 2 + ((y : ℂ)) ^ 2) - ((x : ℂ) + (y : ℂ)) ^ 2)
        = (((x - y) ^ 2 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hΔ]
    refine ⟨Complex.ofReal_im _, fun _ => ?_, fun hneg => ?_⟩
    · rw [Complex.ofReal_re]
      positivity
    · rw [Complex.ofReal_re] at hneg
      exact absurd hneg (not_lt.mpr (sq_nonneg _))
  · -- the mirror exchanges the two occurrences
    rw [pair, cellTerm_conj]
    obtain ⟨u, hu⟩ : ∃ u, u = ZetaSpectrum.spectrum.γ i := ⟨_, rfl⟩
    rw [← hu]
    have hΔ : (2 * (u ^ 2 + (starRingEnd ℂ u) ^ 2) - (u + starRingEnd ℂ u) ^ 2).re
        = -(4 * u.im ^ 2) := by
      have e1 : 2 * (u ^ 2 + (starRingEnd ℂ u) ^ 2) - (u + starRingEnd ℂ u) ^ 2
          = (u - starRingEnd ℂ u) ^ 2 := by ring
      have e2 : (((2 * u.im : ℝ) : ℂ) * Complex.I) ^ 2 = ((-(4 * u.im ^ 2) : ℝ) : ℂ) := by
        rw [mul_pow, Complex.I_sq]
        push_cast
        ring
      rw [e1, Complex.sub_conj, e2, Complex.ofReal_re]
    rw [hΔ]
    have hn := Complex.normSq_nonneg (wgt S m u)
    refine ⟨Complex.ofReal_im _, fun h0 => ?_, fun _ => ?_⟩
    · have him : u.im = 0 := by nlinarith [sq_nonneg u.im]
      rw [Complex.ofReal_re, him]
      simp
    · rw [Complex.ofReal_re]
      have := mul_nonneg hn (sq_nonneg (Real.sin (2 * u.im * h / S ^ 2)))
      linarith

end Topimatic.CellAF

