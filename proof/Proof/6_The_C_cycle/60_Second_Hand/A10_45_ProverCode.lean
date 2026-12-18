/- Second Hand (cycle C, reception) and the return; edge served: A10 (soundness of a checked reading); the codes enumerated by the public prover.
Principal attachment: A10; location: Proof.
Used by the 33 anchors: none. -/
import Mathlib

/-! # The codes of the public prover

A code is everything one attempt of the public prover needs: the verification rectangle, the
number of panels per side, the scale of the boxes, the declared enclosure of `1/(2π)` and the
parameters of the evaluator of the boxes. None of these numbers is trusted: a code is only tried,
and its piece is kept only if the checks pass. The codes are enumerated (`Denumerable`), so the
search reaches every code at the rank of its own number (`Code.reached`).

No `sorry`, no `axiom`. -/

namespace Topimatic.PublicProver

/-- **The code of one attempt.** -/
structure Code where
  /-- half-width of the verification rectangle -/
  w : ℚ
  /-- lower height -/
  a : ℚ
  /-- upper height -/
  top : ℚ
  /-- panels per side -/
  n : ℕ
  /-- the boxes are read over `2^scale` -/
  scale : ℕ
  /-- lower end of the declared enclosure of `1/(2π)` -/
  piLo : ℚ
  /-- upper end of the declared enclosure of `1/(2π)` -/
  piHi : ℚ
  /-- bits of the fixed point -/
  P : ℕ
  /-- terms of the exponential around a centre -/
  K : ℕ
  /-- cut of Euler–Maclaurin -/
  N : ℕ
  /-- half the order of Euler–Maclaurin -/
  kk : ℕ
  /-- terms of the partial sums of `ζ(2j)` -/
  M : ℕ
  /-- terms of the exponential series -/
  d : ℕ
  /-- squarings of the exponential at the start of a side -/
  k₀ : ℕ
  /-- squarings of the exponential for the step of a side -/
  k₁ : ℕ
  /-- numerator over `2^P` of the radius of the disc of the remainder -/
  ρ : ℕ
  /-- terms of the logarithm -/
  nlog : ℕ
  /-- terms of the arctangents of `π`; `0` keeps the twenty decimals of the box check -/
  np : ℕ

/-- A code is a tuple of rationals and natural numbers. -/
def Code.equiv : Code ≃
    ℚ × ℚ × ℚ × ℕ × ℕ × ℚ × ℚ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ where
  toFun c := (c.w, c.a, c.top, c.n, c.scale, c.piLo, c.piHi, c.P, c.K, c.N, c.kk, c.M, c.d, c.k₀, c.k₁, c.ρ, c.nlog, c.np)
  invFun t := ⟨t.1,
    t.2.1,
    t.2.2.1,
    t.2.2.2.1,
    t.2.2.2.2.1,
    t.2.2.2.2.2.1,
    t.2.2.2.2.2.2.1,
    t.2.2.2.2.2.2.2.1,
    t.2.2.2.2.2.2.2.2.1,
    t.2.2.2.2.2.2.2.2.2.1,
    t.2.2.2.2.2.2.2.2.2.2.1,
    t.2.2.2.2.2.2.2.2.2.2.2.1,
    t.2.2.2.2.2.2.2.2.2.2.2.2.1,
    t.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Denumerable Code := Denumerable.ofEquiv _ Code.equiv

/-- **The search reaches every code**, at the rank of its number. -/
theorem Code.reached (c : Code) : Denumerable.ofNat Code (Encodable.encode c) = c :=
  Denumerable.ofNat_encode c


end Topimatic.PublicProver
