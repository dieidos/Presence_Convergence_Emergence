import Proof.«6_The_C_cycle».«61_Alicias_classes».T08_09_HandTransfer

namespace Topimatic.AliciaHeart

/-- A recipient can reuse the same named occurrence at every radius. The
height must be identified with the exact parent midpoint independently. -/
theorem named_hits_at_midpoint (F : Finset ZetaSpectrum.Idx)
    (stable : TopimaticsClosure.Stable (MirrorTate.mirrorInv ZetaSpectrum.spectrum) F)
    (i : ZetaSpectrum.Idx) (hi : i ∈ F) (m : ℂ)
    (axis : m.re = 1/2) (height : i.1.val.im = m.im)
    (named : AliciaHandTransfer.namedClass F stable ⟨i,hi⟩ ≠ 0) :
    ∀ r : ℝ, 0 < r → dist i.1.val m < r := by
  have diag := (mandClass_on_zeta_block F stable ⟨i,hi⟩).mp named
  have re : i.1.val.re = 1/2 := by
    simpa [mandDiagonal_occurrence] using diag
  have same : i.1.val = m := Complex.ext (re.trans axis.symm) height
  intro r hr
  simpa [same] using hr

/-- The singleton's exact physical first moment itself is a radius-independent
witness, including when its decimal expansion is unknown. -/
theorem singleton_hits (i : ZetaSpectrum.Idx) (r : ℝ) (hr : 0 < r) :
    dist i.1.val (1/2 + Complex.I * ZetaSpectrum.gam i) < r := by
  rw [ZetaSpectrum.rho_gam, dist_self]
  exact hr

end Topimatic.AliciaHeart
