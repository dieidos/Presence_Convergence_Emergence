/- Principal attachment: T5; location: Proof.
Used by the 33 anchors: none; support of T5, imported by its link T05_08_Link (not a proved step of the path). -/
import Proof.«8_AF».AF_10_Mirror

/-!
# Alicia's cohomology up to a height: the verified range, read by Tate

Idea 7′.a. `PlattTrudgian Z T` (every zero of height `|Re γ| ≤ T` is on the line) holds exactly when every
finite mirror-stable set of zeros of height `≤ T` has `Ĥ⁰` of full rank. It is `rh_iff_tate_full`
localised: the mirror keeps `Re γ`, so `{i, mirrorInv i}` stays in the band.

At `T = H = 3 000 175 332 800` this is the input of Theorem V. It is no new fact: Platt and Trudgian's
verification, read as a cohomology. Above `H` the Hand works by widths, not by `Ĥ⁰`.

No `sorry`, no `axiom`.
-/

open Topimatic Topimatic.MirrorTate

namespace Topimatic.MirrorHeight

variable {ι : Type*}

/-- The mirror keeps the height. -/
lemma mirrorInv_re (Z : Spectrum ι) (i : ι) : (Z.γ (mirrorInv Z i)).re = (Z.γ i).re := by
  rw [mirrorInv_spec, Complex.conj_re]

open Classical in
/-- **The verified range is `Ĥ⁰` of full rank up to `T`.** -/
theorem plattTrudgian_iff_tate_full (Z : Spectrum ι) (T : ℝ) :
    PlattTrudgian Z T ↔ ∀ (F : Finset ι) (hF : ∀ i ∈ F, mirrorInv Z i ∈ F),
      (∀ i ∈ F, |(Z.γ i).re| ≤ T) → Nat.card (H0 (mirOn Z F hF)) = 2 ^ Nat.card F := by
  constructor
  · intro h F hF hT
    rw [tate_H0_full_iff _ (mirOn_inv Z F hF)]
    intro i
    exact Subtype.ext ((mirrorInv_fixed_iff Z i.1).mpr (h.real i.1 (hT i.1 i.2)))
  · intro h
    refine ⟨fun i hi => ?_⟩
    have hF : ∀ j ∈ ({i, mirrorInv Z i} : Finset ι), mirrorInv Z j ∈ ({i, mirrorInv Z i} : Finset ι) := by
      intro j hj
      rw [Finset.mem_insert, Finset.mem_singleton] at hj
      rw [Finset.mem_insert, Finset.mem_singleton]
      rcases hj with hj | hj
      · right; rw [hj]
      · left; rw [hj, mirrorInv_inv]
    have hT : ∀ j ∈ ({i, mirrorInv Z i} : Finset ι), |(Z.γ j).re| ≤ T := by
      intro j hj
      rw [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with hj | hj
      · rw [hj]; exact hi
      · rw [hj, mirrorInv_re]; exact hi
    have hfull := (tate_H0_full_iff _ (mirOn_inv Z _ hF)).mp (h _ hF hT)
    have := congrArg Subtype.val (hfull ⟨i, Finset.mem_insert_self _ _⟩)
    exact (mirrorInv_fixed_iff Z i).mp this


end Topimatic.MirrorHeight

