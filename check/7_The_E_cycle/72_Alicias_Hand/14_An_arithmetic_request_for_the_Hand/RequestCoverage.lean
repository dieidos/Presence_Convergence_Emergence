import Proof.«8_AF».AF_04_ExternalClosure

namespace Topimatic.TopimaticsClosure

/-- The bound may depend on the finite request. An act produced earlier
remains available; emission at the common bound itself is not required. -/
theorem pointwise_iff_finite_receipts {ι Act : Type*} [DecidableEq ι]
    (emit : ι → ℕ → Option Act) (read : ι → Act → Option (Finset ι)) :
    (∀ i, ∃ n a G, emit i n = some a ∧ read i a = some G) ↔
    ∀ K : Finset ι, ∃ bound : ℕ, ∀ i ∈ K, ∃ n ≤ bound, ∃ a G,
      emit i n = some a ∧ read i a = some G := by
  constructor
  · intro total K
    induction K using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert j K _ ih =>
      obtain ⟨old, earlier⟩ := ih
      obtain ⟨n, a, G, emitted, checked⟩ := total j
      refine ⟨max n old, ?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | mem
      · exact ⟨n, le_max_left _ _, a, G, emitted, checked⟩
      · obtain ⟨k, hk, b, D, hb⟩ := earlier i mem
        exact ⟨k, hk.trans (le_max_right _ _), b, D, hb⟩
  · intro grouped i
    obtain ⟨_, all⟩ := grouped {i}
    obtain ⟨n, _, a, G, h⟩ := all i (Finset.mem_singleton_self i)
    exact ⟨n, a, G, h⟩

end Topimatic.TopimaticsClosure
