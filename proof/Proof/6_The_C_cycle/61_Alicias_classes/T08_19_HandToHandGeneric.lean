/- Principal attachment: T8; location: Proof.
Used by the 33 anchors: none. Support of T8 (`HandToHand`), read on the edge AF (T15 -> T16).
"Hand to hand" for any involution: the closure by slices, the step and the transmission, stated
for every involution and every increasing, exhaustive ladder of finite stable blocks.
`HandToHand.closure_iff_slices` (`T08_06_HandToHand`) is its instance for a spectrum (`heightLadder`);
Alicia's reading mirror is the second instance (`T08_20_AliciaReadingHands`). -/
import Proof.«8_AF».AF_04_ExternalClosure
import Proof.«6_The_C_cycle».«61_Alicias_classes».T08_04_Occurrences

/-! "The Hand that blesses passes its blessings on to other hands, which in turn bless." (The author.)

A step of practice has two times. To transmit: the next hand receives every verdict of the
previous one, blessed or not, without condition (`transmission_keeps_verdict`, `step_transmits`).
To bless in turn: the next hand blesses its own slice (`step_iff`). The closure is the statement
that the step can always be taken again (`closure_iff_slices`).

  * `Ladder`: an increasing, exhaustive sequence of finite blocks, each stable under the mirror.
    A ladder may become stationary: for a finite set of points it eventually holds them all.
  * `step_iff`: the block `N + 1` is blessed iff the block `N` is blessed and slice `N` is blessed.
  * `blessed_up_to`: after `N` steps, the block `N` is blessed.
  * `closure_iff_slices`: ❤ = ♡ iff the block `0` is blessed and every slice is blessed.
  * `transmit`, `transmission_keeps_verdict`: a named class passes to a larger stable block with
    the same verdict, for any involution; `step_transmits` along a ladder.
  * `heightLadder`: the height blocks of a spectrum, the ladder of `T08_06_HandToHand`.

Not stated here: that a slice is blessed. Blessing a slice means its points are fixed by the
mirror; no transmission gives that (`TopimaticsClosure.response_exists_iff`). -/

noncomputable section

open Classical

namespace Topimatic.HandToHandGeneric

open TopimaticsClosure MirrorTate AliciaHeart

variable {ι : Type*} [DecidableEq ι] (σ : ι → ι)

/-- A ladder of hands: increasing, exhaustive, finite blocks, each stable under the mirror. -/
structure Ladder where
  block : ℕ → Finset ι
  mono : Monotone block
  stable : ∀ N, Stable σ (block N)
  exhaust : ∀ i, ∃ N, i ∈ block N

variable {σ}

/-- Slice `N`: what the block `N + 1` brings that is new. -/
def Ladder.slice (B : Ladder σ) (N : ℕ) : Finset ι := B.block (N + 1) \ B.block N

/-! ## To bless in turn -/

/-- **The step.** The next block is blessed exactly when the current one is and the new slice is. -/
theorem step_iff (hinv : Function.Involutive σ) (B : Ladder σ) (N : ℕ) :
    Blessed σ (B.block (N + 1)) ↔ Blessed σ (B.block N) ∧ Blessed σ (B.slice N) := by
  constructor
  · intro h
    exact ⟨blessed_restrict σ hinv (B.mono (Nat.le_succ N)) h,
      blessed_restrict σ hinv Finset.sdiff_subset h⟩
  · rintro ⟨hN, hs⟩
    rw [blessed_iff_fixed σ hinv] at hN hs ⊢
    intro i hi
    by_cases hin : i ∈ B.block N
    · exact hN i hin
    · exact hs i (Finset.mem_sdiff.mpr ⟨hi, hin⟩)

/-- **After `N` steps.** The block `0` and the first `N` slices bless the block `N`. -/
theorem blessed_up_to (hinv : Function.Involutive σ) (B : Ladder σ) (h0 : Blessed σ (B.block 0))
    (N : ℕ) (hs : ∀ k < N, Blessed σ (B.slice k)) : Blessed σ (B.block N) := by
  induction N with
  | zero => exact h0
  | succ N ih =>
    exact (step_iff hinv B N).mpr
      ⟨ih (fun k hk => hs k (Nat.lt_succ_of_lt hk)), hs N (Nat.lt_succ_self N)⟩

/-- ❤ = ♡ is the blessing of every block of the ladder. -/
theorem closure_iff_blocks (hinv : Function.Involutive σ) (B : Ladder σ) :
    HeartEqualsHeart σ ↔ ∀ N, Blessed σ (B.block N) := by
  rw [closure_iff_fixed σ hinv]
  constructor
  · intro h N
    exact (blessed_iff_fixed σ hinv _).mpr (fun i _ => h i)
  · intro h i
    obtain ⟨N, hN⟩ := B.exhaust i
    exact (blessed_iff_fixed σ hinv _).mp (h N) i hN

/-- **Hand to hand, for any involution.** ❤ = ♡ iff the block `0` blesses and every slice is blessed. -/
theorem closure_iff_slices (hinv : Function.Involutive σ) (B : Ladder σ) :
    HeartEqualsHeart σ ↔ Blessed σ (B.block 0) ∧ ∀ N, Blessed σ (B.slice N) := by
  rw [closure_iff_blocks hinv B]
  constructor
  · intro h
    exact ⟨h 0, fun N => ((step_iff hinv B N).mp (h (N + 1))).2⟩
  · rintro ⟨h0, hs⟩ N
    exact blessed_up_to hinv B h0 N (fun k _ => hs k)

/-! ## To transmit -/

section Transmit

variable (hinv : Function.Involutive σ)

/-- The class of a named occurrence of a stable block, read by Alicia's cohomology. -/
abbrev namedClass (F : Finset ι) (f : Stable σ F) (i : F) : H0 (onBlock σ F f) :=
  QuotientAddGroup.mk (mandOrbitRepresentative (onBlock σ F f) (onBlock_involutive σ hinv F f) i)

/-- A named class is nonzero exactly when the mirror fixes the occurrence. -/
theorem namedClass_ne_zero_iff (F : Finset ι) (f : Stable σ F) (i : F) :
    namedClass hinv F f i ≠ 0 ↔ σ i.val = i.val := by
  rw [mandOrbitClass_ne_zero_iff, mandDiagonal_eq]
  have same : onBlock σ F f i = i ↔ σ i.val = i.val :=
    ⟨congrArg Subtype.val, fun h => Subtype.ext h⟩
  rw [← same]
  by_cases h : onBlock σ F f i = i <;> simp [h]

variable (F D : Finset ι) (f : Stable σ F) (d : Stable σ D)

/-- Common coordinates: keep each fixed point of the source that the target holds, zero elsewhere. -/
def commonCoordinates : ({j : F // onBlock σ F f j = j} → ZMod 2) →+
    ({j : D // onBlock σ D d j = j} → ZMod 2) where
  toFun u j := if hj : j.val.val ∈ F then
    u ⟨⟨j.val.val, hj⟩, Subtype.ext (congrArg (fun z : D => z.val) j.property)⟩ else 0
  map_zero' := by funext j; dsimp; split <;> rfl
  map_add' u v := by funext j; dsimp; split <;> simp

/-- **Transmission** of Alicia's classes from one stable block to another. -/
def transmit : H0 (onBlock σ F f) →+ H0 (onBlock σ D d) :=
  (tate_H0_equiv (onBlock σ D d) (onBlock_involutive σ hinv D d)).symm.toAddMonoidHom.comp
  ((commonCoordinates F D f d).comp
    (tate_H0_equiv (onBlock σ F f) (onBlock_involutive σ hinv F f)).toAddMonoidHom)

/-- The transmitted class of a named occurrence is its named class in the target. -/
theorem transmit_namedClass (i : ι) (hi : i ∈ F) (hi' : i ∈ D) :
    transmit hinv F D f d (namedClass hinv F f ⟨i, hi⟩) = namedClass hinv D d ⟨i, hi'⟩ := by
  apply (tate_H0_equiv (onBlock σ D d) (onBlock_involutive σ hinv D d)).injective
  simp only [transmit, AddMonoidHom.comp_apply,
    AddEquiv.coe_toAddMonoidHom, AddEquiv.apply_symm_apply]
  funext j
  change (if hj : j.val.val ∈ F then
    red (onBlock σ F f) (mandOrbitRepresentative (onBlock σ F f) (onBlock_involutive σ hinv F f) ⟨i, hi⟩)
      ⟨⟨j.val.val, hj⟩, Subtype.ext (congrArg (fun z : D => z.val) j.property)⟩ else 0) =
    red (onBlock σ D d) (mandOrbitRepresentative (onBlock σ D d) (onBlock_involutive σ hinv D d) ⟨i, hi'⟩) j
  rw [mandOrbit_coordinate]
  split
  · rw [mandOrbit_coordinate]; simp only [Subtype.ext_iff]
  · rename_i miss
    have ne : j.val ≠ ⟨i, hi'⟩ := by
      intro eq; apply miss; rw [eq]; exact hi
    simp [ne]

/-- **To transmit keeps the verdict**, blessed or not, for any involution. -/
theorem transmission_keeps_verdict (i : ι) (hi : i ∈ F) (hi' : i ∈ D) :
    transmit hinv F D f d (namedClass hinv F f ⟨i, hi⟩) ≠ 0 ↔ namedClass hinv F f ⟨i, hi⟩ ≠ 0 := by
  rw [transmit_namedClass hinv F D f d i hi hi', namedClass_ne_zero_iff, namedClass_ne_zero_iff]

end Transmit

/-- **The first time of the step.** Along a ladder, every class of the block `N` passes to the
block `N + 1` with its verdict: the membership condition of the transmission always holds. -/
theorem step_transmits (hinv : Function.Involutive σ) (B : Ladder σ) (N : ℕ) (i : ι)
    (hi : i ∈ B.block N) :
    transmit hinv (B.block N) (B.block (N + 1)) (B.stable N) (B.stable (N + 1))
        (namedClass hinv (B.block N) (B.stable N) ⟨i, hi⟩) ≠ 0 ↔
      namedClass hinv (B.block N) (B.stable N) ⟨i, hi⟩ ≠ 0 :=
  transmission_keeps_verdict hinv _ _ _ _ i hi (B.mono (Nat.le_succ N) hi)

/-! ## The ladder of a spectrum -/

section Zeta

-- The decidable equality is the classical one, as in `T08_06_HandToHand`.
variable {κ : Type*}

/-- The ladder of height blocks of a spectrum. -/
def heightLadder (Z : Spectrum κ) : Ladder (MirrorTate.mirrorInv Z) where
  block := RHIntegration.heightBlock Z
  mono := fun _ _ h => RHIntegration.heightBlock_mono Z h
  stable := RHIntegration.heightBlock_stable Z
  exhaust := fun i => by
    obtain ⟨N, hN⟩ := RHIntegration.finite_request_covered Z {i}
    exact ⟨N, hN (Finset.mem_singleton_self i)⟩

end Zeta

end Topimatic.HandToHandGeneric
