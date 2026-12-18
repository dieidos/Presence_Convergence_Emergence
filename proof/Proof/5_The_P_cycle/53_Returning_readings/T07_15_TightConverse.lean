/- Principal attachment: T7; location: Proof.
Used by the 33 anchors: none (outside the closure of the 33 anchors).
Role: support of T7, attached to its link of the schema path; not a proved step of the path. -/
import Proof.«5_The_P_cycle».«53_Returning_readings».T07_12_TightCoincident

/-! From one centre to all blocks: the Hankel form at all orders.

A translate with centre `c` is the Gaussian centred at `m` times an exponential:
  `g_S(z − c) = e^{−(c−m)²/2S²} · exp((c − m)(z − m)/S²) · g_S(z − m)`.
Truncating the exponential series gives terms coinciding at `m` (`jet`) that tend to any
combination of translates, with a summable domination over the zeros.

The expansion `g_shift` is used by `T13_07_TightLimit.lean`. -/

noncomputable section

open Matrix Topimatic Filter Topology

namespace Topimatic.XorTight

open RigidityFull EmergenceReturn

variable {ι : Type*} {n : Type*} [Fintype n]

/-! ## The truncated exponential series -/




/-! ## A translate, read at the centre `m` -/

/-- The weight of the translate with centre `c k`, read at the centre `m`. -/
def ek (S m : ℝ) (c : n → ℝ) (k : n) : ℝ := Real.exp (-((c k - m) ^ 2) / (2 * S ^ 2))

/-- The exponent of the translate with centre `c k`, read at the centre `m`. -/
def wk (S m : ℝ) (c : n → ℝ) (k : n) (z : ℂ) : ℂ := (((c k - m) / S ^ 2 : ℝ) : ℂ) * (z - m)

/-- The coefficients of the coincident terms approximating the combination `(c, v)`. -/
def coef (S m : ℝ) (c v : n → ℝ) (N : ℕ) : Fin N → ℝ :=
  fun j => ∑ k, v k * ek S m c k * ((c k - m) / S ^ 2) ^ (j : ℕ) / ((j : ℕ).factorial : ℝ)

lemma g_shift {S : ℝ} (hS : S ≠ 0) (m c : ℝ) (z : ℂ) :
    g S (z - c) = ((Real.exp (-((c - m) ^ 2) / (2 * S ^ 2)) : ℝ) : ℂ)
      * Complex.exp ((((c - m) / S ^ 2 : ℝ) : ℂ) * (z - m)) * g S (z - m) := by
  have hSc : (S : ℂ) ≠ 0 := by exact_mod_cast hS
  unfold g
  rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  ring




/-! ## Domination -/









/-! ## The converse -/




end Topimatic.XorTight

