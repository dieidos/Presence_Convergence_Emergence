import CountRemainder

namespace Topimatic.OccurrenceCount

open TopimaticsClosure

/-- Instantiate the count-remainder theorem. The analytical inputs are the complete
label sets in the bands (136,140) and (139,140), with counts two and one, and the
identification of i with the requested ordinal 47 in the first band's complement
of the second. Neither a prime contour nor an ordinal enumeration is computed here. -/
theorem receive_rank47_from_neighbor48 {ι : Type*} [DecidableEq ι]
    {σ : ι → ι} (inv : Function.Involutive σ)
    (F W : Finset ι) (stableF : Stable σ F) (stableW : Stable σ W)
    (included : W ⊆ F) (two : F.card = 2) (one : W.card = 1)
    (i : ι) (rest : i ∈ F \ W) (H : Finset ι) (acquired : Blessed σ H) :
    σ i = i ∧ H ⊆ H ∪ {i} ∧ i ∈ H ∪ {i} ∧ Blessed σ (H ∪ {i}) ∧
      ∀ x : ι → ℝ, (∀ j, j ∉ H → x j = 0) →
        (∑ j ∈ H ∪ {i}, x j * x (σ j)) = ∑ j ∈ H, x j * x (σ j) := by
  have marked : ∀ j ∈ W, σ j = j :=
    fun j hj => Finset.card_le_one_iff.mp one.le (stableW j hj) hj
  have bound : F.card ≤ W.card + 1 := by omega
  have member := (Finset.mem_sdiff.mp rest).1
  have fixed := (blessed_iff_fixed σ inv F).mp
    (blessed_of_count_remainder inv stableF included marked bound) i member
  exact ⟨fixed, respond_to_count_remainder inv stableF included marked bound H acquired i member⟩

#print axioms receive_rank47_from_neighbor48
end Topimatic.OccurrenceCount
