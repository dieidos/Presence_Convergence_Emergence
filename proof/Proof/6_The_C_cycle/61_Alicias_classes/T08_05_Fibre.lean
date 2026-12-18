/- Principal attachment: T8; location: Proof.
Used by the 33 anchors: none (outside the closure of the 33 anchors).
Role: support of T8, attached to its link of the schema path; not a proved step of the path. -/
import Proof.«8_AF».AF_03_ExternalReturn
import Proof.«8_AF».AF_04_ExternalClosure

/-! Where the hand-to-hand step costs. The fibre of height `t` is the block of occurrences whose
height is exactly `t`. The mirror preserves height: each fibre is stable.

  * `closure_iff_fibres`: ❤ = ♡ ⇔ every fibre is blessed.
  * `blessed_of_card_le_one`: a fibre of at most one occurrence is blessed, with no computation:
    an involution never moves a lone index.
  * `closure_iff_multiple_fibres`: ❤ = ♡ ⇔ every fibre of at least two occurrences is blessed.

Reading: the step only costs where two occurrences share a height. A simple zero, alone at its
height, is blessed by counting.
Not stated here: that a fibre of two occurrences is blessed (that would be a double zero of the
line, not an exchanged pair); nor how to read, from the primes, the number of occurrences in a
fibre. -/

noncomputable section

open Classical

namespace Topimatic.Fibre

open TopimaticsClosure RHIntegration

variable {ι : Type*}

/-- The fibre of height `t`. -/
def fibre (Z : Spectrum ι) (t : ℝ) : Finset ι :=
  (heightBlock Z ⌈|t|⌉₊).filter fun i => (Z.γ i).re = t

theorem mem_fibre (Z : Spectrum ι) (t : ℝ) (i : ι) : i ∈ fibre Z t ↔ (Z.γ i).re = t := by
  unfold fibre
  rw [Finset.mem_filter, mem_heightBlock]
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨by rw [h]; exact Nat.le_ceil _, h⟩

theorem fibre_stable (Z : Spectrum ι) (t : ℝ) : Stable (MirrorTate.mirrorInv Z) (fibre Z t) := by
  intro i hi
  rw [mem_fibre] at hi ⊢
  simpa [MirrorTate.mirrorInv_spec] using hi

/-- **Fibre by fibre.** -/
theorem closure_iff_fibres (Z : Spectrum ι) :
    HeartEqualsHeart (MirrorTate.mirrorInv Z) ↔
      ∀ t : ℝ, Blessed (MirrorTate.mirrorInv Z) (fibre Z t) := by
  have hinv := MirrorTate.mirrorInv_inv Z
  rw [closure_iff_fixed _ hinv]
  constructor
  · intro h t
    exact (blessed_iff_fixed _ hinv _).mpr fun i _ => h i
  · intro h i
    exact (blessed_iff_fixed _ hinv _).mp (h (Z.γ i).re) i ((mem_fibre Z _ i).mpr rfl)

/-- **An occurrence alone at its height is blessed.** -/
theorem blessed_of_card_le_one (Z : Spectrum ι) (t : ℝ) (h : (fibre Z t).card ≤ 1) :
    Blessed (MirrorTate.mirrorInv Z) (fibre Z t) := by
  rw [blessed_iff_fixed _ (MirrorTate.mirrorInv_inv Z)]
  intro i hi
  exact Finset.card_le_one.mp h _ (fibre_stable Z t i hi) _ hi

/-- **The step only costs on multiple fibres.** -/
theorem closure_iff_multiple_fibres (Z : Spectrum ι) :
    HeartEqualsHeart (MirrorTate.mirrorInv Z) ↔
      ∀ t : ℝ, 2 ≤ (fibre Z t).card → Blessed (MirrorTate.mirrorInv Z) (fibre Z t) := by
  rw [closure_iff_fibres Z]
  constructor
  · exact fun h t _ => h t
  · intro h t
    rcases Nat.lt_or_ge (fibre Z t).card 2 with hlt | hge
    · exact blessed_of_card_le_one Z t (by omega)
    · exact h t hge

end Topimatic.Fibre

