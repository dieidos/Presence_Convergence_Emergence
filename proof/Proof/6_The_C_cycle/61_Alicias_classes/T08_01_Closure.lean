/- Principal attachment: T8; location: Proof.
Used by the 33 anchors: none; support of T8, imported by its link T08_12_Link (not a proved step of the path). -/
import Proof.«1_Framework».T01_01_Foundation
import Proof.«8_AF».AF_10_Mirror

/-!
# Implication III and the Tate cohomology of the mirror

`mainOpen_iff_tate_full`: for every spectrum `Z`, Implication III (`k_S(c) ≥ 0` for every width and
every centre) holds exactly when `Ĥ⁰` of the mirror has full rank on every finite mirror-stable set of
zeros (`MirrorTate.rh_iff_tate_full`).

This is an equivalence **through RH**: both sides are equivalent to `RiemannHypothesis`
(`implicationIII_iff_RH`, `MirrorTate.rh_iff_tate_full`). It proves neither of them. Notch by notch
the link does not exist: the Hand is closed at the notch ½ (Theorem W; `HalfNotchBound`), while `Ĥ⁰` of
full rank at every height is RH.

No `sorry`, no `axiom`.
-/

open Topimatic

noncomputable section

namespace Topimatic.MainTate

variable {ι : Type*}

open Classical in
/-- **Implication III ⇔ `Ĥ⁰` of the mirror of full rank**, through RH. -/
theorem mainOpen_iff_tate_full (Z : Spectrum ι) :
    ImplicationIII Z.γ ↔ ∀ (F : Finset ι) (hF : ∀ i ∈ F, MirrorTate.mirrorInv Z i ∈ F),
      Nat.card (MirrorTate.H0 (MirrorTate.mirOn Z F hF)) = 2 ^ Nat.card F :=
  (implicationIII_iff_RH Z).trans (MirrorTate.rh_iff_tate_full Z)

end Topimatic.MainTate

