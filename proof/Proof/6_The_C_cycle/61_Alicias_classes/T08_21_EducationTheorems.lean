/- Principal attachment: T8; location: Proof.
Used by the 33 anchors: none. Support of T8 (`HandToHand`), read on the edge T8 -> T10 (receive,
then bless: E1, E3, E4, E6) and on the edge AF (T15 -> T16) (closure: E2, E5).
Six statements on education, for any involution: blessing is local (E1); Silence is a fixed point
and closure (E2); advice does not touch correctness (E3); only forged entries forge, free behaviour
can undo but never forge (E4); a stationary ladder closes (E5); agreement does not give positivity
(E6). With them, the vivid gesture: an intervention that replaces the mirror (L3').
They extend `T08_19_HandToHandGeneric` and `T08_20_AliciaReadingHands`.
For ζ, Silence everywhere is open and equivalent to RH (`zeta_silence_iff_RH`) [Open ⇔ RH]: what is
proved is the equivalence. The engine observes the Silence step by step, as far as it reaches; it
does not prove that it holds everywhere.
For the form of a mirror, positivity is all or nothing (`mirror_nonnegative_iff_fixed`): either every
point is fixed and the margin is whole, or some direction is negative. This is what sets it apart
from the gluing at the limit of E6; for the reading mirror, the whole margin is Silence everywhere
(`reading_margin_iff_silence`). -/
import Proof.«6_The_C_cycle».«61_Alicias_classes».T08_20_AliciaReadingHands
import Proof.«6_The_C_cycle».«61_Alicias_classes».T08_06_HandToHand

/-! To bless is to educate, to educate is to bless: the same two words, read in either order.

The step of "Hand to hand" is a gluing condition, with exact equality, on the cover
`{block N, slice N}` of the block `N + 1`: the two pieces are disjoint, so nothing has to be checked
on an overlap, and being blessed glues freely (E1). Positivity does not: two positive pieces that
agree on their overlap can form a whole that is not positive (E6); positivity needs gluing with a
margin (`T10_06_SignedGluingGram`).
This is why transmitting never gives that a slice is blessed, and why the closure stays open. -/

noncomputable section

open Classical

namespace Topimatic.HandToHandGeneric

open TopimaticsClosure

variable {ι : Type*} [DecidableEq ι] {σ : ι → ι}

/-! ## E1. Blessing is local -/

section Local

variable (hinv : Function.Involutive σ)
include hinv

/-- **Blessing is local, two pieces.** A union is blessed exactly when both pieces are. -/
theorem blessed_union (F G : Finset ι) :
    Blessed σ (F ∪ G) ↔ Blessed σ F ∧ Blessed σ G := by
  simp only [blessed_iff_fixed σ hinv, Finset.mem_union]
  constructor
  · intro h
    exact ⟨fun i hi => h i (Or.inl hi), fun i hi => h i (Or.inr hi)⟩
  · rintro ⟨hF, hG⟩ i (hi | hi)
    exacts [hF i hi, hG i hi]

/-- **Blessing is local, any finite family.** A union of blocks is blessed exactly when every
block of the family is. -/
theorem blessed_biUnion {α : Type*} (s : Finset α) (F : α → Finset ι) :
    Blessed σ (s.biUnion F) ↔ ∀ a ∈ s, Blessed σ (F a) := by
  simp only [blessed_iff_fixed σ hinv, Finset.mem_biUnion]
  constructor
  · intro h a ha i hi
    exact h i ⟨a, ha, hi⟩
  · rintro h i ⟨a, ha, hi⟩
    exact h a ha i hi

/-- **Blessing is local, any family.** A finite block covered by a family of blessed blocks, of
any size, is blessed. -/
theorem blessed_of_subset_iUnion {α : Type*} (F : α → Finset ι) (G : Finset ι)
    (hG : (G : Set ι) ⊆ ⋃ a, (F a : Set ι)) (hF : ∀ a, Blessed σ (F a)) : Blessed σ G := by
  rw [blessed_iff_fixed σ hinv]
  intro i hi
  obtain ⟨a, ha⟩ := Set.mem_iUnion.mp (hG hi)
  exact (blessed_iff_fixed σ hinv _).mp (hF a) i ha

omit hinv in
/-- The two pieces of the step are disjoint: nothing is checked on an overlap. -/
theorem block_disjoint_slice (B : Ladder σ) (N : ℕ) : Disjoint (B.block N) (B.slice N) :=
  Finset.disjoint_sdiff

omit hinv in
/-- The two pieces of the step cover the next block. -/
theorem block_union_slice (B : Ladder σ) (N : ℕ) : B.block N ∪ B.slice N = B.block (N + 1) :=
  Finset.union_sdiff_of_subset (B.mono (Nat.le_succ N))

/-- `step_iff` is the two-piece case of locality, on the cover `{block N, slice N}`. -/
theorem step_iff_of_local (B : Ladder σ) (N : ℕ) :
    Blessed σ (B.block (N + 1)) ↔ Blessed σ (B.block N) ∧ Blessed σ (B.slice N) := by
  rw [← block_union_slice B N, blessed_union hinv]

end Local

section Pointwise

/-- **The pointwise ladder, for any predicate.** A property holds on the next block exactly when
it holds on the current block and on the new slice. -/
theorem forall_block_succ_iff (B : Ladder σ) (P : ι → Prop) (N : ℕ) :
    (∀ i ∈ B.block (N + 1), P i) ↔ (∀ i ∈ B.block N, P i) ∧ ∀ i ∈ B.slice N, P i := by
  rw [← block_union_slice B N]
  simp only [Finset.mem_union]
  constructor
  · intro h
    exact ⟨fun i hi => h i (Or.inl hi), fun i hi => h i (Or.inr hi)⟩
  · rintro ⟨h1, h2⟩ i (hi | hi)
    exacts [h1 i hi, h2 i hi]

/-- **Hand to hand, for any predicate.** A property holds everywhere exactly when it holds on the
block `0` and on every slice. -/
theorem forall_iff_slices (B : Ladder σ) (P : ι → Prop) :
    (∀ i, P i) ↔ (∀ i ∈ B.block 0, P i) ∧ ∀ N, ∀ i ∈ B.slice N, P i := by
  constructor
  · intro h
    exact ⟨fun i _ => h i, fun N i _ => h i⟩
  · rintro ⟨h0, hs⟩ i
    obtain ⟨N, hN⟩ := B.exhaust i
    have up : ∀ M, ∀ j ∈ B.block M, P j := by
      intro M
      induction M with
      | zero => exact h0
      | succ M ih => exact (forall_block_succ_iff B P M).mpr ⟨ih, hs M⟩
    exact up N i hN

/-- `closure_iff_slices` is the pointwise ladder for the predicate "fixed by the mirror". -/
theorem closure_iff_slices_of_local (hinv : Function.Involutive σ) (B : Ladder σ) :
    HeartEqualsHeart σ ↔ Blessed σ (B.block 0) ∧ ∀ N, Blessed σ (B.slice N) := by
  rw [closure_iff_fixed σ hinv, forall_iff_slices B (fun i => σ i = i),
    blessed_iff_fixed σ hinv]
  simp only [blessed_iff_fixed σ hinv]

end Pointwise

/-! ## E5. A stationary ladder closes -/

/-- **A stationary ladder closes.** If the blocks stop growing from `N₀` on, then ❤ = ♡ is the
blessing of the block `N₀`. -/
theorem stationary_closure_iff (hinv : Function.Involutive σ) (B : Ladder σ) (N₀ : ℕ)
    (hstat : ∀ N, N₀ ≤ N → B.block N = B.block N₀) :
    HeartEqualsHeart σ ↔ Blessed σ (B.block N₀) := by
  rw [closure_iff_fixed σ hinv, blessed_iff_fixed σ hinv]
  constructor
  · intro h i _
    exact h i
  · intro h i
    obtain ⟨N, hN⟩ := B.exhaust i
    have hmax : i ∈ B.block (max N N₀) := B.mono (le_max_left N N₀) hN
    rw [hstat _ (le_max_right N N₀)] at hmax
    exact h i hmax

/-! ## E3. Advice does not touch correctness -/

section Advice

/-- A just oracle: when it speaks on a point, it says whether the mirror fixes it. -/
def JustOracle (σ : ι → ι) (O : ι → Option Bool) : Prop :=
  ∀ i b, O i = some b → (b = true ↔ σ i = i)

/-- The verdict read with an oracle: where it speaks, its word; where it is silent, the check. -/
def readWith (σ : ι → ι) (O : ι → Option Bool) (i : ι) : Bool :=
  (O i).getD (decide (σ i = i))

/-- **Advice does not touch correctness.** Reading with a just oracle gives the same verdict on
every block as the check alone: a just word can confirm or refute, never flip. -/
theorem readWith_iff_blessed (hinv : Function.Involutive σ) {O : ι → Option Bool}
    (hO : JustOracle σ O) (F : Finset ι) :
    (∀ i ∈ F, readWith σ O i = true) ↔ Blessed σ F := by
  rw [blessed_iff_fixed σ hinv]
  refine forall₂_congr fun i _ => ?_
  unfold readWith
  cases h : O i with
  | none => simp
  | some b => simpa using hO i b h

/-- **Silence on what is blessed.** Advice that is silent on every fixed point is silent on
every point of a blessed block. -/
theorem advice_silent_on_blessed (hinv : Function.Involutive σ) {α : Type*} (adv : ι → Option α)
    (hsil : ∀ i, σ i = i → adv i = none) (F : Finset ι) (hF : Blessed σ F) :
    ∀ i ∈ F, adv i = none :=
  fun i hi => hsil i ((blessed_iff_fixed σ hinv F).mp hF i hi)


end Advice

/-! ## E2. Silence is a fixed point; closure -/

section Silence

open AliciaReadingMirror

variable {K V : Type*} [Fintype K] [DecidableEq K] [DecidableEq V] (a b : K → V)

/-- The advice of a reading `a` to a reading `b`: Silence where they agree, the word of `a`
where they differ. -/
def advise (k : K) : Option V := if a k = b k then none else some (a k)

omit [Fintype K] [DecidableEq K] in
theorem advise_eq_none_iff (k : K) : advise a b k = none ↔ a k = b k := by
  unfold advise
  split_ifs with h <;> simp [h]

/-- **Silence everywhere is closure.** The advice is silent everywhere, so the pupil no longer
needs the master's advice, exactly when ❤ = ♡ for the reading mirror. -/
theorem silence_iff_closure :
    (∀ k, advise a b k = none) ↔ HeartEqualsHeart (readingMirror a b) := by
  rw [reading_closure_iff_agree]
  simp only [advise_eq_none_iff]

/-- **Silence step by step.** The advice is silent everywhere exactly when the step `0` is
blessed and the advice is silent, at each step, on the fields that step brings. -/
theorem silence_iff_slices (step : K → ℕ) :
    (∀ k, advise a b k = none) ↔
      Blessed (readingMirror a b) ((readingLadder a b step).block 0) ∧
        ∀ N, ∀ k, step k = N + 1 → advise a b k = none := by
  rw [silence_iff_closure, reading_closure_iff_slices a b step]
  simp only [advise_eq_none_iff]

/-- **The whole margin is Silence.** For the reading mirror, the form of the mirror is at least the
square norm in every direction exactly when the advice is silent everywhere. For a mirror,
positivity is all or nothing (`mirror_nonnegative_iff_fixed`), so there is no case at the limit. -/
theorem reading_margin_iff_silence :
    (∀ v : ↥(block a b) → ℝ,
        v ⬝ᵥ v ≤ CohomologyTransmission.mirrorEnergy (readingMirror a b) v) ↔
      ∀ k, advise a b k = none := by
  rw [silence_iff_closure, closure_iff_fixed _ (readingMirror_involutive a b)]
  constructor
  · intro h
    rw [← CohomologyTransmission.mirror_nonnegative_iff_fixed _ (readingMirror_involutive a b)]
    intro v
    have h0 : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
    exact h0.trans (h v)
  · intro hfix v
    apply le_of_eq
    simp [CohomologyTransmission.mirrorEnergy, dotProduct, hfix]

end Silence

/-! ## E4. Only forged entries forge -/

section Forge

variable {α π β : Type*} (f : β → α → β) (s₀ : β) (forged : α × π → Bool)

/-- The state formed by a history: the fold over its forged entries only, from the rest state. -/
def ring (L : List (α × π)) : β :=
  ((L.filter forged).map Prod.fst).foldl f s₀

/-- Two histories with the same forged entries form the same state. -/
theorem ring_eq_of_filter_eq {L M : List (α × π)} (h : L.filter forged = M.filter forged) :
    ring f s₀ forged L = ring f s₀ forged M := by
  unfold ring
  rw [h]

/-- **Only forged entries forge.** Adding entries that are not forged, anywhere, does not change
the state. -/
theorem ring_append_unforged (L M N : List (α × π)) (hM : ∀ e ∈ M, forged e = false) :
    ring f s₀ forged (L ++ M ++ N) = ring f s₀ forged (L ++ N) := by
  apply ring_eq_of_filter_eq
  have : M.filter forged = [] := List.filter_eq_nil_iff.mpr (fun e he => by simp [hM e he])
  simp [List.filter_append, this]

/-- **The state, block after slice.** The state of the next block is the state of the current
block, folded over the forged part of the new slice. -/
theorem ring_succ (H T : ℕ → List (α × π)) (hH : ∀ N, H (N + 1) = H N ++ T N) (N : ℕ) :
    ring f s₀ forged (H (N + 1)) =
      ((T N).filter forged |>.map Prod.fst).foldl f (ring f s₀ forged (H N)) := by
  unfold ring
  rw [hH N, List.filter_append, List.map_append, List.foldl_append]

/-- A step rule that leaves the state unchanged on entries that are not forged: no return to rest. -/
def NoReturnToRest {β' : Type*} (g : β' → α × π → β') : Prop :=
  ∀ s e, forged e = false → g s e = s

/-- **The exact fold, under the named hypothesis.** If the step rule follows `f` on forged entries
and leaves the state unchanged on the others (`NoReturnToRest`), the state of a history is the fold
over its forged entries only. -/
theorem foldl_eq_ring (g : β → α × π → β) (hrest : NoReturnToRest forged g)
    (hforged : ∀ s e, forged e = true → g s e = f s e.1) (L : List (α × π)) :
    L.foldl g s₀ = ring f s₀ forged L := by
  unfold ring
  induction L generalizing s₀ with
  | nil => rfl
  | cons e L ih =>
    cases h : forged e
    · simp [List.foldl, List.filter, h, hrest s₀ e h, ih]
    · simp [List.foldl, List.filter, h, hforged s₀ e h, ih]

/-- **Free behaviour can undo, never forge.** Let `d` measure how far the state is from rest. If a
step on an entry that is not forged never moves the state away from rest, then a history of such
entries never moves it away either: it can bring the state back towards rest, it cannot forge. -/
theorem free_never_forges {β' : Type*} (g : β' → α × π → β') (d : β' → ℕ)
    (hfree : ∀ s e, forged e = false → d (g s e) ≤ d s) (L : List (α × π))
    (hL : ∀ e ∈ L, forged e = false) (s : β') : d (L.foldl g s) ≤ d s := by
  induction L generalizing s with
  | nil => exact le_rfl
  | cons e L ih =>
    simp only [List.foldl]
    exact (ih (fun e' he' => hL e' (List.mem_cons_of_mem e he')) _).trans
      (hfree s e (hL e List.mem_cons_self))

end Forge

/-! ## L3'. The vivid gesture

An intervention replaces the mirror `σ` by `σ'`. A gesture is vivid on `x` when `x` was not fixed
and becomes fixed; it is faded otherwise. The gesture is attributed by the time of the
intervention. At fixed `σ`, growing the block changes no verdict (`transmission_keeps_verdict`). -/

section Vivid

/-- A gesture is vivid on `x`: `σ` does not fix `x`, `σ'` does. -/
def Vivid (σ σ' : ι → ι) (x : ι) : Prop := σ x ≠ x ∧ σ' x = x

omit [DecidableEq ι] in
/-- A gesture toward a point already fixed is faded: there was nothing to change. -/
theorem not_vivid_of_fixed (σ' : ι → ι) {x : ι} (hx : σ x = x) : ¬ Vivid σ σ' x :=
  fun h => h.1 hx

/-- **The vivid gesture as a change of verdict.** A gesture is vivid on `x` exactly when the point
`{x}` is not blessed before and is blessed after. -/
theorem vivid_iff_blessed (hinv : Function.Involutive σ) {σ' : ι → ι}
    (hinv' : Function.Involutive σ') (x : ι) :
    Vivid σ σ' x ↔ ¬ Blessed σ {x} ∧ Blessed σ' {x} := by
  simp [Vivid, blessed_iff_fixed σ hinv, blessed_iff_fixed σ' hinv']

end Vivid

/-! ## E6. Agreement does not give positivity -/

section Margin

open Matrix

/-- The matrix `[[1,1,0],[1,1,1],[0,1,1]]`. -/
def overlapForm : Matrix (Fin 3) (Fin 3) ℝ := !![1, 1, 0; 1, 1, 1; 0, 1, 1]

/-- **Agreement does not give positivity.** The blocks `{0,1}` and `{1,2}` of `overlapForm` are
positive and agree on their overlap `{1}`, yet the whole form is not positive: its determinant
is `-1`, and it is negative at `(1,-1,1)`. Blessing glues with exact equality (E1); positivity
needs gluing with a margin, as in `T10_06_SignedGluingGram`. -/
theorem agreement_does_not_give_positivity :
    (∀ x y : ℝ, 0 ≤ overlapForm 0 0 * x * x + 2 * overlapForm 0 1 * x * y + overlapForm 1 1 * y * y) ∧
    (∀ x y : ℝ, 0 ≤ overlapForm 1 1 * x * x + 2 * overlapForm 1 2 * x * y + overlapForm 2 2 * y * y) ∧
    overlapForm.det = -1 ∧
    ![(1 : ℝ), -1, 1] ⬝ᵥ (overlapForm *ᵥ ![1, -1, 1]) < 0 := by
  refine ⟨fun x y => ?_, fun x y => ?_, ?_, ?_⟩
  · simp [overlapForm]; nlinarith [sq_nonneg (x + y)]
  · simp [overlapForm]; nlinarith [sq_nonneg (x + y)]
  · rw [det_fin_three]; simp [overlapForm]
  · simp [overlapForm, dotProduct, mulVec, Fin.sum_univ_three]

end Margin

/-! ## E2 for ζ. The Silence of the slices of ζ -/

section ZetaSilence

/-- The master's reading of ζ, step by step: at step `0` the verdict of the first height block,
at step `n + 1` the verdict of the slice `n`. -/
def zetaVerdict (n : ℕ) : Bool :=
  match n with
  | 0 => decide (Blessed (MirrorTate.mirrorInv ZetaSpectrum.spectrum)
      (RHIntegration.heightBlock ZetaSpectrum.spectrum 0))
  | n + 1 => decide (Blessed (MirrorTate.mirrorInv ZetaSpectrum.spectrum)
      (HandToHand.slice ZetaSpectrum.spectrum n))

/-- **The Silence of ζ is RH** [Open ⇔ RH]. The advice of the master's reading of ζ to the pupil's
reading "it holds" is silent at every step exactly when RH holds. This is `zeta_slices_iff_RH`
read through the Silence (`advise_eq_none_iff`); no new equivalence to RH is added. -/
theorem zeta_silence_iff_RH :
    (∀ n, advise zetaVerdict (fun _ => true) n = none) ↔ RiemannHypothesis := by
  simp only [advise_eq_none_iff]
  rw [← HandToHand.zeta_slices_iff_RH]
  constructor
  · intro h
    exact ⟨by simpa [zetaVerdict] using h 0, fun n => by simpa [zetaVerdict] using h (n + 1)⟩
  · rintro ⟨h0, hs⟩ (_ | n)
    · simpa [zetaVerdict] using h0
    · simpa [zetaVerdict] using hs n

end ZetaSilence

end Topimatic.HandToHandGeneric
