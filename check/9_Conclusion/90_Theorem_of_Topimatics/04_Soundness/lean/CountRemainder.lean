import Proof.«6_The_C_cycle».«61_Alicias_classes».T08_07_HeartReturns

namespace Topimatic.OccurrenceCount

open AliciaHeart TopimaticsClosure

variable {ι : Type*} [DecidableEq ι] {σ : ι → ι} {F W : Finset ι}

/-- Independent witnesses may cover any set of distinct labels of the block.
After accounting for multiplicity, at most one other label remains. -/
theorem blessed_of_count_remainder (hinv : Function.Involutive σ) (stable : Stable σ F)
    (included : W ⊆ F) (witnessed : ∀ i ∈ W, σ i = i)
    (count : F.card ≤ W.card + 1) : Blessed σ F := by
  apply blessed_below_two hinv stable
  have moved : movedIndices σ F ⊆ F \ W := by
    intro i hi
    obtain ⟨inside, different⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_sdiff.mpr ⟨inside, fun hW => different (witnessed i hW)⟩
  have bound := Finset.card_le_card moved
  rw [Finset.card_sdiff_of_subset included] at bound
  omega

/-- Every imposed label in the block can now join earlier acquisitions.
The same energy is recovered for every vector supported on the old block. -/
theorem respond_to_count_remainder (hinv : Function.Involutive σ) (stable : Stable σ F)
    (included : W ⊆ F) (witnessed : ∀ i ∈ W, σ i = i) (count : F.card ≤ W.card + 1)
    (H : Finset ι) (acquired : Blessed σ H) (i : ι) (requested : i ∈ F) :
    H ⊆ H ∪ {i} ∧ i ∈ H ∪ {i} ∧ Blessed σ (H ∪ {i}) ∧
      ∀ x : ι → ℝ, (∀ j, j ∉ H → x j = 0) →
        (∑ j ∈ H ∪ {i}, x j * x (σ j)) = ∑ j ∈ H, x j * x (σ j) := by
  have blessed := blessed_of_count_remainder hinv stable included witnessed count
  have fixed := (blessed_iff_fixed σ hinv F).mp blessed i requested
  obtain ⟨retained, covered, response⟩ := respond_union σ hinv H {i} acquired (by simpa using fixed)
  exact ⟨retained, covered (Finset.mem_singleton_self i), response, preserve_old_energy σ H _ retained⟩

/-- Two unwitnessed labels can be exchanged, as in the free orbit of T08_03.
This is a finite involution model, independent of the ordinates of zeta. -/
theorem two_remaining_can_obstruct :
    let F := (Finset.univ : Finset Bool)
    let W := (∅ : Finset Bool)
    Stable Bool.not F ∧ W ⊆ F ∧ (∀ i ∈ W, !i = i) ∧ F.card = W.card + 2 ∧
      ¬ Blessed Bool.not F := by
  dsimp only
  refine ⟨fun _ _ => Finset.mem_univ _, Finset.empty_subset _, by simp,
    by decide, fun hb => ?_⟩
  have inv : Function.Involutive Bool.not := fun b => by cases b <;> rfl
  exact obstruction_blocks_request Bool.not inv false (by decide) ⟨_, Finset.mem_univ _, hb⟩

#print axioms blessed_of_count_remainder

/-- Counting the stable intersection itself suffices. The receiver need
not know which of the two ordinals lies in its singleton witness. -/
theorem blessed_of_singleton_lens (hinv : Function.Involutive σ) (stable : Stable σ F)
    (inside : W ⊆ F) (lensStable : Stable σ W) (one : W.card = 1) (two : F.card = 2) :
    Blessed σ F := by
  apply blessed_of_count_remainder hinv stable inside _ (by omega)
  obtain ⟨k, rfl⟩ := Finset.card_eq_one.mp one
  intro i hi
  have h := lensStable i hi
  simp only [Finset.mem_singleton] at hi h
  exact h.trans hi.symm

#print axioms blessed_of_singleton_lens

/-- Contour membership depends only on the point. If both parts have count
one, every label in the parent is the only label at its point, globally. -/
theorem unique_copy_of_singleton_lens {α : Type*} (point : ι → α)
    (inside : W ⊆ F) (one : W.card = 1) (two : F.card = 2)
    (parentFibre : ∀ i ∈ F, ∀ j, point i = point j → j ∈ F)
    (lensFibre : ∀ i ∈ W, ∀ j, point i = point j → j ∈ W)
    {i : ι} (hi : i ∈ F) {j : ι} (same : point i = point j) : i = j := by
  have hj := parentFibre i hi j same
  have single {S : Finset ι} (card : S.card = 1) (a : i ∈ S) (b : j ∈ S) : i = j := by
    obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp card
    exact (Finset.mem_singleton.mp a).trans (Finset.mem_singleton.mp b).symm
  by_cases h : i ∈ W
  · exact single one h (lensFibre i h j same)
  · have hc : (F \ W).card = 1 := by rw [Finset.card_sdiff_of_subset inside, two, one]
    exact single hc (Finset.mem_sdiff.mpr ⟨hi,h⟩)
      (Finset.mem_sdiff.mpr ⟨hj, fun hw => h (lensFibre j hw i same.symm)⟩)

#print axioms unique_copy_of_singleton_lens
#print axioms respond_to_count_remainder
#print axioms two_remaining_can_obstruct

end Topimatic.OccurrenceCount
