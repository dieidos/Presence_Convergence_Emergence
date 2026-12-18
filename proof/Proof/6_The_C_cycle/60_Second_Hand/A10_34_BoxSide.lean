/- Second Hand (cycle C, reception); edge served: A10 (soundness of a checked reading), with T15 for
the panels of Alicia's Hand.
Principal attachment: A10; location: Proof.
Used by the 33 anchors: none.
Box check, step 5: one side of the contour. The data of each base is computed once per side
(`log n`, the coefficients `(-log n)^j/j!`, `n^(-s₀)` at the start and the step `n^(-h)`), and the
panels follow by progression. -/
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_33_BoxPanel

open Set Filter Topology

namespace Topimatic.BoxCheck

/-- Balls of `(-ℓ)^j/j!` for `j < K`, from a ball `L` of `ℓ`: `t` holds `(-ℓ)^j/j!`. -/
def expB (P : ℕ) (L : Ball) : ℕ → ℕ → Ball → List Ball
  | _, 0, _ => []
  | j, n + 1, t => t :: expB P L (j + 1) n (bdivNat (bmul P t (bneg L)) (j + 1))

theorem expB_sound {P : ℕ} {L : Ball} {ℓ : ℝ} (hL : L.Contains P ℓ) : ∀ (n j : ℕ) (t : Ball),
    t.Contains P ((-ℓ) ^ j / j.factorial) →
    List.Forall₂ (fun b x => b.Contains P x) (expB P L j n t)
      ((List.range n).map fun i => (-ℓ) ^ (j + i) / (j + i).factorial) := by
  intro n
  induction n with
  | zero => intro j t _; simp [expB]
  | succ n ih =>
    intro j t ht
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    refine List.Forall₂.cons (by simpa using ht) ?_
    have ht' : (bdivNat (bmul P t (bneg L)) (j + 1)).Contains P ((-ℓ) ^ (j + 1) / (j + 1).factorial) := by
      have := bdivNat_sound (k := j + 1) (by omega) (bmul_sound ht (bneg_sound hL))
      convert this using 1
      rw [Nat.factorial_succ, pow_succ]
      push_cast
      have : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
      field_simp
    have := ih (j + 1) _ ht'
    convert this using 2
    funext i
    simp only [Function.comp]
    rw [show j + 1 + i = j + (i + 1) by ring]

theorem expB_sound0 {P K : ℕ} {L : Ball} {ℓ : ℝ} (hL : L.Contains P ℓ) :
    List.Forall₂ (fun b x => b.Contains P x) (expB P L 0 K ⟨false, 2 ^ P, 0⟩) (expCoeffs ℓ K) := by
  have h := expB_sound hL K 0 ⟨false, 2 ^ P, 0⟩ (by simp [Ball.Contains, Ball.mid])
  simpa [expCoeffs] using h

/-- Data of one base for a whole side: `log n`, the exponential coefficients, `n^(-s₀)` and the
step `n^(-h)`. -/
structure SideBase where
  n : ℕ
  L : Ball
  E : List Ball
  Z₀ : CBall
  S : CBall

def SideBase.Sound (P : ℕ) (s₀ h : ℂ) (K : ℕ) (b : SideBase) : Prop :=
  1 ≤ b.n ∧ b.L.Contains P (Real.log b.n) ∧
    List.Forall₂ (fun e x => e.Contains P x) b.E (expCoeffs (Real.log b.n) K) ∧
    b.Z₀.Contains P ((b.n : ℂ) ^ (-s₀)) ∧ b.S.Contains P ((b.n : ℂ) ^ (-h))

/-- The data of a base at panel `j`. -/
def SideBase.at (P j : ℕ) (b : SideBase) : HeadB := ⟨b.n, sideZ P b.Z₀ b.S j, b.L, b.E⟩

end Topimatic.BoxCheck
