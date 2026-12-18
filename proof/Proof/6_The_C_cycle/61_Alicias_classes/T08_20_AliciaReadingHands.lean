/- Principal attachment: T8; location: Proof.
Used by the 33 anchors: none. Second instance of `T08_19_HandToHandGeneric`: two readings of the
same named fields (`T08_15_AliciaReadingMirror`), read step by step. The ladder is finite and
becomes stationary. -/
import Proof.«6_The_C_cycle».«61_Alicias_classes».T08_19_HandToHandGeneric
import Proof.«6_The_C_cycle».«61_Alicias_classes».T08_15_AliciaReadingMirror

noncomputable section

open Classical

namespace Topimatic.HandToHandGeneric

open TopimaticsClosure MirrorTate AliciaHeart

/-! ## Alicia's reading mirror

Two readings `a` and `b` of the same named fields (`AliciaReadingMirror`). The fields are taken
step by step: `step k` is the step at which the field `k` is read. The mirror compares the two
readings; a point is fixed exactly when the two readings agree on its field. -/

section Reading

open AliciaReadingMirror

variable {K V : Type*} [Fintype K] [DecidableEq K] [DecidableEq V] (a b : K → V)

/-- The two readings, as an involution of the points of their block. -/
abbrev readingMirror : ↥(block a b) → ↥(block a b) :=
  onBlock (mirror a b) (block a b) (stable a b)

theorem readingMirror_involutive : Function.Involutive (readingMirror a b) :=
  onBlock_involutive _ (involutive a b) _ _

/-- A point of the block is fixed exactly when the two readings agree on its field. -/
theorem readingMirror_fixed_iff (p : ↥(block a b)) :
    readingMirror a b p = p ↔ a p.val.1 = b p.val.1 := by
  obtain ⟨⟨k, v⟩, hp⟩ := p
  have hv := (mem_block a b k v).mp hp
  constructor
  · intro h
    have h' := congrArg Subtype.val h
    simp only [readingMirror, onBlock, mirror] at h'
    rcases hv with rfl | rfl
    · by_contra hne
      have := congrArg Prod.snd h'
      simp [Equiv.swap_apply_left] at this
      exact hne this.symm
    · by_contra hne
      have := congrArg Prod.snd h'
      simp [Equiv.swap_apply_right] at this
      exact hne this
  · intro h
    apply Subtype.ext
    simp only [readingMirror, onBlock, mirror]
    rw [h, Equiv.swap_self, Equiv.refl_apply]

/-- The ladder of the steps: the block `N` holds the points of the fields read by step `N`. -/
def readingLadder (step : K → ℕ) : Ladder (readingMirror a b) where
  block N := Finset.univ.filter (fun p : ↥(block a b) => step p.val.1 ≤ N)
  mono := fun _ _ h _ hp => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact hp.trans h
  stable := fun N p hp => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    simpa [readingMirror, onBlock, mirror] using hp
  exhaust := fun p => ⟨step p.val.1, by simp⟩

/-- **Slice `N` of the reading is blessed** exactly when the two readings agree on every field
read at step `N + 1`. -/
theorem reading_slice_blessed_iff (step : K → ℕ) (N : ℕ) :
    Blessed (readingMirror a b) ((readingLadder a b step).slice N) ↔
      ∀ k, step k = N + 1 → a k = b k := by
  rw [blessed_iff_fixed _ (readingMirror_involutive a b)]
  constructor
  · intro h k hk
    have mem : (k, a k) ∈ block a b := (mem_block a b k (a k)).mpr (Or.inl rfl)
    refine (readingMirror_fixed_iff a b ⟨(k, a k), mem⟩).mp (h _ ?_)
    simp [Ladder.slice, readingLadder, hk]
  · intro h p hp
    simp only [Ladder.slice, readingLadder, Finset.mem_sdiff, Finset.mem_filter,
      Finset.mem_univ, true_and, not_le] at hp
    exact (readingMirror_fixed_iff a b p).mpr (h _ (by omega))

/-- **Hand to hand, on Alicia's reading.** The two readings agree on every field exactly when they
agree on the fields of step `0` and, at each step, on the fields that step brings. -/
theorem reading_closure_iff_slices (step : K → ℕ) :
    HeartEqualsHeart (readingMirror a b) ↔
      Blessed (readingMirror a b) ((readingLadder a b step).block 0) ∧
        ∀ N, ∀ k, step k = N + 1 → a k = b k := by
  rw [closure_iff_slices (readingMirror_involutive a b) (readingLadder a b step)]
  simp only [reading_slice_blessed_iff]

/-- The closure of the reading mirror is the agreement of the two readings on every field. -/
theorem reading_closure_iff_agree :
    HeartEqualsHeart (readingMirror a b) ↔ ∀ k, a k = b k := by
  rw [closure_iff_fixed _ (readingMirror_involutive a b)]
  constructor
  · intro h k
    have mem : (k, a k) ∈ block a b := (mem_block a b k (a k)).mpr (Or.inl rfl)
    exact (readingMirror_fixed_iff a b ⟨(k, a k), mem⟩).mp (h _)
  · intro h p
    exact (readingMirror_fixed_iff a b p).mpr (h _)

end Reading

end Topimatic.HandToHandGeneric
