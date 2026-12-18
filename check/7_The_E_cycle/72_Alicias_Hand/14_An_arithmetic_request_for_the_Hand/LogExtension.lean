import Proof.«6_The_C_cycle».«64_Collective_reception».A12_06_RectangleResidues

open scoped Interval
open Topimatic

namespace LogExtension

/-- The boundary values are those of ζ itself, with the same prescribed m.
    A nonzero period rules out an extension on the closed subrectangle. -/
theorem refusal_under_contour (m lo hi : ℂ)
    (h : EF.rectInt (fun s => (s-m) * logDeriv riemannZeta s) lo hi ≠ 0) :
    ¬ ∃ G : ℂ → ℂ,
      DifferentiableOn ℂ G ([[lo.re, hi.re]] ×ℂ [[lo.im, hi.im]]) ∧
      ∀ s, EF.OnBoundary lo hi s → (s-m) * logDeriv riemannZeta s = G s := by
  rintro ⟨G, hg, hb⟩
  exact h ((EF.rectInt_congr hb).trans (EF.rectInt_eq_zero hg))

end LogExtension
