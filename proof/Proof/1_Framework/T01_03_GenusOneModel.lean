/- Principal attachment: T1; location: Proof.
Used by the 33 anchors: none; support of T1, imported by its link T01_16_Link (not a proved step of the path). -/
import Mathlib

/-!
# Genus one: the Hand in dimension two

For an elliptic curve `E` over `𝔽_q` with trace `a = q + 1 − #E(𝔽_q)`, the degree of `m − nφ` is
`Q(m, n) = m² − a m n + q n²`. The roots `α, ᾱ` of `X² − aX + q` are the Frobenius eigenvalues,
and the mirror is `α ↦ q/ᾱ` (Poincaré duality followed by conjugation). This file proves, with no
geometry:

`Q ≥ 0 on ℤ²  ⇔  a² ≤ 4q  ⇔  |α|² = q for every root  ⇔  the mirror fixes every root`.

The last condition is the Hand closed. The geometric bridge, `deg(m − nφ) = Q(m, n) ≥ 0`,
is not in Mathlib (no isogenies, no Frobenius endomorphism, no dual isogeny): it is the named
hypothesis `HasseDegree` (Hasse 1933; Silverman, *The Arithmetic of Elliptic Curves*, III.6 and V.1).

No `sorry`, no `axiom`.
-/

namespace Topimatic.GenusOne

/-- `Q(m, n) = m² − a m n + q n²`, the degree of `m − nφ` on `ℤ + ℤφ`. -/
def Q (a q m n : ℤ) : ℤ := m ^ 2 - a * m * n + q * n ^ 2

/-- The one value that decides: `Q(a, 2) = 4q − a²`. -/
lemma Q_a_two (a q : ℤ) : Q a q a 2 = 4 * q - a ^ 2 := by
  unfold Q
  ring

lemma four_Q (a q m n : ℤ) :
    4 * Q a q m n = (2 * m - a * n) ^ 2 + (4 * q - a ^ 2) * n ^ 2 := by
  unfold Q
  ring

/-- **Positivity of the degree form ⇔ `a² ≤ 4q`.** -/
theorem Q_nonneg_iff (a q : ℤ) : (∀ m n, 0 ≤ Q a q m n) ↔ a ^ 2 ≤ 4 * q := by
  constructor
  · intro h
    have := h a 2
    rw [Q_a_two] at this
    linarith
  · intro h m n
    have h1 := four_Q a q m n
    have h2 := mul_nonneg (sub_nonneg.mpr h) (sq_nonneg n)
    nlinarith [sq_nonneg (2 * m - a * n)]

/-- `α` is a root of `X² − aX + q`: a Frobenius eigenvalue. -/
def IsRoot (a q : ℤ) (α : ℂ) : Prop := α ^ 2 - (a : ℂ) * α + (q : ℂ) = 0

/-- The mirror `α ↦ q/ᾱ`. -/
noncomputable def mirror (q : ℤ) (α : ℂ) : ℂ := (q : ℂ) / (starRingEnd ℂ) α

/-- The mirror fixes `α ≠ 0` exactly when `|α|² = q`. -/
lemma mirror_fix_iff {q : ℤ} {α : ℂ} (hα : α ≠ 0) :
    mirror q α = α ↔ Complex.normSq α = q := by
  unfold mirror
  have hc : (starRingEnd ℂ) α ≠ 0 := (map_ne_zero _).mpr hα
  rw [div_eq_iff hc, Complex.mul_conj]
  constructor
  · intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  · intro h
    apply Complex.ext <;> simp [h]

lemma root_ne_zero {a q : ℤ} (hq : 0 < q) {α : ℂ} (hr : IsRoot a q α) : α ≠ 0 := by
  rintro rfl
  unfold IsRoot at hr
  simp at hr
  omega

/-- `a² ≤ 4q` puts every root on the circle `|α|² = q`. -/
theorem roots_on_circle {a q : ℤ} (h : a ^ 2 ≤ 4 * q) {α : ℂ} (hr : IsRoot a q α) :
    Complex.normSq α = q := by
  have hre := congrArg Complex.re hr
  have him := congrArg Complex.im hr
  unfold IsRoot at hre him
  simp [sq] at hre him
  have hcast : (a : ℝ) ^ 2 ≤ 4 * (q : ℝ) := by exact_mod_cast h
  have h2 : 2 * α.re - a = 0 := by
    by_cases hy : α.im = 0
    · rw [hy] at hre
      have hsq : (2 * α.re - a) ^ 2 = 0 := by
        refine le_antisymm ?_ (sq_nonneg _)
        nlinarith
      exact pow_eq_zero_iff two_ne_zero |>.mp hsq
    · have : α.im * (2 * α.re - a) = 0 := by linear_combination him
      rcases mul_eq_zero.mp this with h0 | h0
      · exact absurd h0 hy
      · exact h0
  rw [Complex.normSq_apply]
  linear_combination (-1 : ℝ) * hre + α.re * h2

/-- `a² > 4q` puts a root off the circle. -/
theorem not_on_circle {a q : ℤ} (hq : 0 < q) (h : 4 * q < a ^ 2) :
    ¬ ∀ α : ℂ, IsRoot a q α → Complex.normSq α = q := by
  intro hall
  have hcast : 4 * (q : ℝ) < (a : ℝ) ^ 2 := by exact_mod_cast h
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  set s := Real.sqrt ((a : ℝ) ^ 2 - 4 * q) with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hss : s ^ 2 = (a : ℝ) ^ 2 - 4 * q := Real.sq_sqrt (by linarith)
  have real_root : ∀ r : ℝ, r ^ 2 - a * r + q = 0 → IsRoot a q (r : ℂ) := by
    intro r hr
    unfold IsRoot
    have : ((r ^ 2 - a * r + q : ℝ) : ℂ) = 0 := by rw [hr]; simp
    push_cast at this
    exact this
  have hα := hall _ (real_root ((a + s) / 2) (by linear_combination (1 / 4 : ℝ) * hss))
  have hβ := hall _ (real_root ((a - s) / 2) (by linear_combination (1 / 4 : ℝ) * hss))
  rw [Complex.normSq_ofReal] at hα hβ
  have hprod : s * a = 0 := by linear_combination hα - hβ
  rcases mul_eq_zero.mp hprod with h0 | h0
  · linarith
  · rw [h0] at hcast
    linarith

/-- **The Hand closed**: the mirror fixes every Frobenius eigenvalue. -/
def HandClosed (a q : ℤ) : Prop := ∀ α : ℂ, IsRoot a q α → mirror q α = α

/-- **Positivity of `Q` ⇔ the Hand closed**, in dimension two. -/
theorem positivity_iff_closed {a q : ℤ} (hq : 0 < q) :
    (∀ m n, 0 ≤ Q a q m n) ↔ HandClosed a q := by
  rw [Q_nonneg_iff]
  constructor
  · intro h α hr
    exact (mirror_fix_iff (root_ne_zero hq hr)).mpr (roots_on_circle h hr)
  · intro hc
    by_contra hlt
    push Not at hlt
    exact not_on_circle hq hlt fun α hr => (mirror_fix_iff (root_ne_zero hq hr)).mp (hc α hr)

/-- **The geometric bridge, a named hypothesis.** For an elliptic curve over `𝔽_q` of trace `a`,
`deg(m − nφ)` is the quadratic form `Q(m, n)` (through the dual isogeny, `φφ̂ = q`, `φ + φ̂ = a`), and a
degree is `≥ 0` (Hasse 1933; Silverman, III.6.2 and V.1.1). Mathlib has neither isogenies nor the
Frobenius endomorphism, so the bridge is not proved here. -/
structure HasseDegree (a q : ℤ) (deg : ℤ → ℤ → ℤ) : Prop where
  quadratic : ∀ m n, deg m n = Q a q m n
  nonneg : ∀ m n, 0 ≤ deg m n


/-! ## Controls -/

/-- The bridge is not vacuous: its two fields can be met, here at `a = 1`, `q = 2`. -/
example : HasseDegree 1 2 (Q 1 2) :=
  ⟨fun _ _ => rfl, (Q_nonneg_iff 1 2).mpr (by norm_num)⟩

/-- Without `a² ≤ 4q` the form fails at `(a, 2)`: `a = 3`, `q = 2`. -/
example : Q 3 2 3 2 < 0 := by
  unfold Q
  norm_num

end Topimatic.GenusOne

