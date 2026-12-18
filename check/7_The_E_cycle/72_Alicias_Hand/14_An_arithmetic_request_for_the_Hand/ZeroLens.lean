import Proof.«6_The_C_cycle».«61_Alicias_classes».T08_11_Blessing

namespace Topimatic.AliciaBlessingAudit

/-- An empty intersection of occurrence sets identifies the entire parent
when the named disk is a singleton and the stable parent has count two. -/
theorem orbit_exhausts_two_of_empty_lens {α : Type*} [DecidableEq α]
    (M : α → α) (P D : Finset α) (i : α) (mem : i ∈ D) (one : D.card = 1)
    (inside : D ⊆ P) (stable : ∀ k ∈ P, M k ∈ P) (two : P.card = 2)
    (empty : D ∩ D.image M = ∅) : P = {i,M i} := by
  have moved : M i ≠ i := by
    intro fixed
    have h := (singleton_mirror_lens M D i one mem).1.mp fixed
    simp [empty] at h
  have hi := inside mem
  symm
  apply Finset.eq_of_subset_of_card_le
  · exact Finset.insert_subset hi (Finset.singleton_subset_iff.mpr (stable i hi))
  · rw [two, Finset.card_pair moved.symm]

/-- Two labelled lens hits with ordered heights exhaust a parent of count two. -/
theorem ordered_lenses_exhaust_parent {α : Type*} [DecidableEq α]
    (M : α → α) (height : α → ℝ) (P A B : Finset α) (i j : α)
    (two : P.card = 2) (subA : A ⊆ P) (subB : B ⊆ P)
    (oneA : A.card = 1) (oneB : B.card = 1)
    (ha : i ∈ A ∩ A.image M) (hb : j ∈ B ∩ B.image M)
    (ordered : height i < height j) : P = {i,j} ∧ M i = i ∧ M j = j := by
  have ai := (Finset.mem_inter.mp ha).1
  have bj := (Finset.mem_inter.mp hb).1
  have ne : i ≠ j := fun eqn => ordered.ne (congrArg height eqn)
  refine ⟨?_, (singleton_mirror_lens M A i oneA ai).1.mpr ha,
    (singleton_mirror_lens M B j oneB bj).1.mpr hb⟩
  symm
  apply Finset.eq_of_subset_of_card_le
  · exact Finset.insert_subset (subA ai) (Finset.singleton_subset_iff.mpr (subB bj))
  · rw [two, Finset.card_pair ne]

end Topimatic.AliciaBlessingAudit
