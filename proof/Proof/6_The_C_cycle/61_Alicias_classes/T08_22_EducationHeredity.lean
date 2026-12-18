/- Principal attachment: T8; location: Proof.
Used by the 33 anchors: none. Support of T8 (`HandToHand`), read on the edge T8 -> T10 (receive,
then bless: `pivot_heredity_step`, `margin_pivot_passes`) and on the edge AF (T15 -> T16) (closure:
`closure_iff_base_heredity`).
Education from hand to hand, slice by slice, for any involution on height blocks
(`HandToHandGeneric`): the closure is the base plus the heredity (`closure_iff_base_heredity`); the
reading up to a block does not bless the next slice (`education_does_not_reach_next_slice`); the
heredity is strictly weaker than the closure (`heredity_without_closure`); a new pivot above a margin
keeps the block positive (`pivot_heredity_step`, `margin_pivot_passes`).
To educate is to fill. `Blessed` is defined as a positive realization of the mirror energy
(`TransmitsMirror`); `blessed_iff_fixed` proves it equivalent to "the mirror fixes every element";
for the zeros, fixed means `Re ρ = 1/2` (`mirrorInv_fixed_iff`, `re_rho`). So a block is blessed iff
each of its zeros fills (`blessed_iff_filled`); a step succeeds iff the slice fills
(`educate_step_iff_fill_slice`); to fill a block is not to fill all (`approach_fills_each_block`,
`approach_not_closure`); the covering is the same whatever the defect (`slice_cover_value`).
For ζ, `zeta_heredity_iff_RH`, `zeta_new_pivots_iff_RH`, `zeta_educate_to_the_end_iff_RH` and
`zeta_approach_iff_RH` are rereadings of known equivalences with RH. -/
import Proof.«6_The_C_cycle».«61_Alicias_classes».T08_06_HandToHand
import Proof.«6_The_C_cycle».«61_Alicias_classes».T08_21_EducationTheorems
import Proof.«1_Framework».T01_07_NewPivots
import Proof.«8_AF».AF_25_MirrorCover

noncomputable section

namespace Topimatic.HandToHandGeneric.EducationHeredity

section EducationHeredity

open Classical

open TopimaticsClosure

variable {ι : Type*} [DecidableEq ι] {σ : ι → ι}

/-! ## (b) The heredity between slices -/

/-- **Heredity between slices**: a blessed slice is followed by a blessed slice. -/
def SliceHeredity (B : Ladder σ) : Prop :=
  ∀ N, Blessed σ (B.slice N) → Blessed σ (B.slice (N + 1))

/-- **The closure is the base plus the heredity.** -/
theorem closure_iff_base_heredity (hinv : Function.Involutive σ) (B : Ladder σ) :
    HeartEqualsHeart σ ↔
      Blessed σ (B.block 0) ∧ Blessed σ (B.slice 0) ∧ SliceHeredity B := by
  rw [closure_iff_slices hinv B]
  constructor
  · rintro ⟨h0, hs⟩
    exact ⟨h0, hs 0, fun N _ => hs (N + 1)⟩
  · rintro ⟨h0, hs0, hh⟩
    refine ⟨h0, fun N => ?_⟩
    induction N with
    | zero => exact hs0
    | succ N ih => exact hh N ih

/-! ## (c) The gesture alone does not reach the next slice -/

/-- A point of the slice `N` lies in no block of rank at most `N`. -/
theorem not_mem_block_of_mem_slice (B : Ladder σ) {N k : ℕ} {x : ι} (hx : x ∈ B.slice N)
    (hk : k ≤ N) : x ∉ B.block k := by
  intro h
  exact (Finset.mem_sdiff.mp hx).2 (B.mono hk h)

/-- A point of the slice `N` lies in every block of rank at least `N + 1`. -/
theorem mem_block_of_mem_slice (B : Ladder σ) {N k : ℕ} {x : ι} (hx : x ∈ B.slice N)
    (hk : N + 1 ≤ k) : x ∈ B.block k :=
  B.mono hk (Finset.mem_sdiff.mp hx).1

/-- The mirror `σ` with two of its fixed points `x`, `y` exchanged. -/
def flip (σ : ι → ι) (x y : ι) (i : ι) : ι :=
  if i = x then y else if i = y then x else σ i

theorem flip_involutive (hinv : Function.Involutive σ) {x y : ι} (hxy : x ≠ y)
    (hfx : σ x = x) (hfy : σ y = y) : Function.Involutive (flip σ x y) := by
  intro i
  have hx' : σ i = x → i = x := fun h => by rw [← hinv i, h, hfx]
  have hy' : σ i = y → i = y := fun h => by rw [← hinv i, h, hfy]
  by_cases hix : i = x
  · subst hix; simp [flip, hxy.symm]
  · by_cases hiy : i = y
    · subst hiy; simp [flip]
    · have h1 : σ i ≠ x := fun h => hix (hx' h)
      have h2 : σ i ≠ y := fun h => hiy (hy' h)
      simp [flip, hix, hiy, h1, h2, hinv i]

/-- The same blocks, read by the flipped mirror. -/
def flipLadder (B : Ladder σ) {N : ℕ} {x y : ι} (hx : x ∈ B.slice N) (hy : y ∈ B.slice N) :
    Ladder (flip σ x y) where
  block := B.block
  mono := B.mono
  stable := by
    intro k i hi
    by_cases hk : k ≤ N
    · have hix : i ≠ x := fun h => not_mem_block_of_mem_slice B hx hk (h ▸ hi)
      have hiy : i ≠ y := fun h => not_mem_block_of_mem_slice B hy hk (h ▸ hi)
      simpa [flip, hix, hiy] using B.stable k i hi
    · have hk' : N + 1 ≤ k := by omega
      unfold flip
      split_ifs
      · exact mem_block_of_mem_slice B hy hk'
      · exact mem_block_of_mem_slice B hx hk'
      · exact B.stable k i hi
  exhaust := B.exhaust

/-- **Education does not reach the next slice.** Let the slice `N + 1` hold two distinct points
fixed by `σ`. Exchanging them gives a mirror `σ'` with the same blocks, equal to `σ` on the whole
block `N + 1`, so that its reading on every block up to `N + 1` is the same object as that of
`σ`: the same classes, the same transmissions, the same verdicts. Yet `σ'` does not bless the
slice `N + 1`. -/
theorem education_does_not_reach_next_slice (hinv : Function.Involutive σ) (B : Ladder σ)
    (N : ℕ) {x y : ι} (hx : x ∈ B.slice (N + 1)) (hy : y ∈ B.slice (N + 1)) (hxy : x ≠ y)
    (hfx : σ x = x) (hfy : σ y = y) :
    ∃ σ' : ι → ι, ∃ B' : Ladder σ', Function.Involutive σ' ∧ (∀ k, B'.block k = B.block k) ∧
      (∀ k ≤ N + 1, ∀ (h : Stable σ (B.block k)) (h' : Stable σ' (B.block k)),
        onBlock σ' (B.block k) h' = onBlock σ (B.block k) h) ∧
      ¬ Blessed σ' (B.slice (N + 1)) := by
  refine ⟨flip σ x y, flipLadder B hx hy, flip_involutive hinv hxy hfx hfy, fun _ => rfl,
    ?_, ?_⟩
  · intro k hk h h'
    funext i
    have hix : i.val ≠ x := fun e => not_mem_block_of_mem_slice B hx hk (e ▸ i.property)
    have hiy : i.val ≠ y := fun e => not_mem_block_of_mem_slice B hy hk (e ▸ i.property)
    apply Subtype.ext
    simp [onBlock, flip, hix, hiy]
  · rw [blessed_iff_fixed _ (flip_involutive hinv hxy hfx hfy)]
    intro h
    have := h x hx
    simp [flip] at this
    exact hxy this.symm

/-- **With the slice before blessed.** If moreover `σ` blesses the block `N + 1`, so does `σ'`:
everything is blessed up to `N + 1` for both, the slice `N + 1` is blessed for `σ` (when it is),
and not for `σ'`. -/
theorem blessed_block_kept (hinv : Function.Involutive σ) (B : Ladder σ) (N : ℕ) {x y : ι}
    (hx : x ∈ B.slice (N + 1)) (hy : y ∈ B.slice (N + 1)) (hxy : x ≠ y)
    (hfx : σ x = x) (hfy : σ y = y) (hB : Blessed σ (B.block (N + 1))) :
    Blessed (flip σ x y) (B.block (N + 1)) := by
  rw [blessed_iff_fixed _ hinv] at hB
  rw [blessed_iff_fixed _ (flip_involutive hinv hxy hfx hfy)]
  intro i hi
  have hix : i ≠ x := fun e => not_mem_block_of_mem_slice B hx le_rfl (e ▸ hi)
  have hiy : i ≠ y := fun e => not_mem_block_of_mem_slice B hy le_rfl (e ▸ hi)
  simp [flip, hix, hiy, hB i hi]

/-! ## A concrete instance: pairs of integers -/

/-- The blocks `{0, …, 2N + 1}`: pairs `{2j, 2j + 1}`. -/
def pairBlock (N : ℕ) : Finset ℕ := Finset.range (2 * (N + 1))

/-- The ladder of pairs, for any mirror that keeps each pair. -/
def pairLadder (τ : ℕ → ℕ) (hτ : ∀ i, τ i / 2 = i / 2) : Ladder τ where
  block := pairBlock
  mono := fun a b h => by
    intro i hi; simp only [pairBlock, Finset.mem_range] at hi ⊢; omega
  stable := fun N i hi => by
    simp only [pairBlock, Finset.mem_range] at hi ⊢; have := hτ i; omega
  exhaust := fun i => ⟨i, by simp only [pairBlock, Finset.mem_range]; omega⟩

/-- **Heredity is strictly weaker than the closure.** On the pairs, the mirror that exchanges `2`
and `3` (the slice `0`) has the heredity between slices, and the block `0` blessed, but not the
closure. -/
theorem heredity_without_closure :
    let τ : ℕ → ℕ := flip id 2 3
    ∃ hτ : ∀ i, τ i / 2 = i / 2,
      SliceHeredity (pairLadder τ hτ) ∧ Blessed τ (pairBlock 0) ∧ ¬ HeartEqualsHeart τ := by
  intro τ
  have hτ : ∀ i, τ i / 2 = i / 2 := by
    intro i; simp only [τ, flip, id]; split_ifs <;> omega
  have hinv : Function.Involutive τ :=
    flip_involutive (fun _ => rfl) (by decide) rfl rfl
  refine ⟨hτ, ?_, ?_, ?_⟩
  · intro N _
    rw [blessed_iff_fixed _ hinv]
    intro i hi
    simp only [Ladder.slice, pairLadder, pairBlock, Finset.mem_sdiff, Finset.mem_range] at hi
    simp only [τ, flip, id]; split_ifs <;> omega
  · rw [blessed_iff_fixed _ hinv]
    intro i hi
    simp only [pairBlock, Finset.mem_range] at hi
    simp only [τ, flip, id]; split_ifs <;> omega
  · rw [closure_iff_fixed _ hinv]
    intro h
    have := h 2
    simp [τ, flip] at this

/-! ## (b) for ζ: heredity is RH -/

/-- **For ζ, heredity is RH.** Under Platt–Trudgian at a height `H ≥ 1`, the heredity between the
slices of height of ζ is equivalent to RH. The hypothesis that would carry the blessing from
slice to slice is thus not weaker than RH. -/
theorem zeta_heredity_iff_RH {H : ℝ} (hPT : PlattTrudgian ZetaSpectrum.spectrum H) (hH : 1 ≤ H) :
    SliceHeredity (heightLadder ZetaSpectrum.spectrum) ↔ RiemannHypothesis := by
  have hinv := MirrorTate.mirrorInv_inv ZetaSpectrum.spectrum
  rw [← heart_eq_heart_iff_RH ZetaSpectrum.spectrum,
    closure_iff_base_heredity hinv (heightLadder ZetaSpectrum.spectrum)]
  have h1 : Blessed (MirrorTate.mirrorInv ZetaSpectrum.spectrum)
      ((heightLadder ZetaSpectrum.spectrum).block 1) :=
    HandToHand.blessed_of_verified ZetaSpectrum.spectrum hPT 1 (by exact_mod_cast hH)
  have h01 := (step_iff hinv (heightLadder ZetaSpectrum.spectrum) 0).mp h1
  exact ⟨fun hh => ⟨h01.1, h01.2, hh⟩, fun h => h.2.2⟩

end EducationHeredity

section PivotHeredity

open Matrix

/-! ## (a) The heredity step, for a slice of any size -/

/-- **The Hand that holds the Hand.** Let the block before be positive definite, and let the new
pivot of the slice, the Schur complement `D - Bᴴ A⁻¹ B`, be at least `μ • 1` for some `μ > 0`.
Then the next block `[A B; Bᴴ D]` is positive definite. -/
theorem pivot_heredity_step {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m m ℝ) [Invertible A] (hA : A.IsHermitian)
    (hApos : ∀ x : m → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (A *ᵥ x))
    (B : Matrix m n ℝ) (D : Matrix n n ℝ) {μ : ℝ} (hμ : 0 < μ)
    (hS : ∀ y : n → ℝ, μ * (y ⬝ᵥ y) ≤ y ⬝ᵥ ((D - Bᴴ * A⁻¹ * B) *ᵥ y)) :
    ∀ v : m ⊕ n → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (fromBlocks A B Bᴴ D *ᵥ v) := by
  intro v hv
  obtain ⟨x, y, rfl⟩ : ∃ x y, v = Sum.elim x y :=
    ⟨v ∘ Sum.inl, v ∘ Sum.inr, (Sum.elim_comp_inl_inr v).symm⟩
  have key : Sum.elim x y ⬝ᵥ (fromBlocks A B Bᴴ D *ᵥ Sum.elim x y) =
      (x + (A⁻¹ * B) *ᵥ y) ⬝ᵥ (A *ᵥ (x + (A⁻¹ * B) *ᵥ y)) +
        y ⬝ᵥ ((D - Bᴴ * A⁻¹ * B) *ᵥ y) := by
    simpa [star_trivial, Matrix.dotProduct_mulVec] using schur_complement_eq₁₁ B D x y hA
  rw [key]
  have hu : 0 ≤ (x + (A⁻¹ * B) *ᵥ y) ⬝ᵥ (A *ᵥ (x + (A⁻¹ * B) *ᵥ y)) := by
    by_cases h : x + (A⁻¹ * B) *ᵥ y = 0
    · rw [h]; simp
    · exact (hApos _ h).le
  by_cases hy : y = 0
  · subst hy
    have hx : x ≠ 0 := by
      rintro rfl; apply hv; funext i; cases i <;> rfl
    simpa using hApos x hx
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    have hyy : 0 < y ⬝ᵥ y :=
      Finset.sum_pos' (fun j _ => mul_self_nonneg (y j))
        ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
    have := hS y
    nlinarith [mul_pos hμ hyy]

/-! ## (b) Holding at zero, holding firmly -/

/-- **A hand that holds at zero breaks at the next step.** When the pivot reached is zero and the
new term is coupled to it (`b ≠ 0`), the form takes a negative value, whatever the new term. -/
theorem zero_pivot_breaks (b c : ℝ) (hb : b ≠ 0) :
    ∃ x y : ℝ, 0 * x ^ 2 + 2 * b * x * y + c * y ^ 2 < 0 := by
  refine ⟨-(c + 1) / (2 * b), 1, ?_⟩
  have e : 2 * b * (-(c + 1) / (2 * b)) = -(c + 1) := by field_simp
  simp only [zero_mul, zero_add, mul_one, one_pow]
  rw [e]; linarith

/-- **A hand that holds firmly passes.** With a pivot at least `μ > 0` and a new pivot
`c - b² / a` at least `μ`, the two-term form is positive definite. The price of the overlap is
`b² / a`: the weaker the hold `a`, the higher the price. -/
theorem margin_pivot_passes {a b c μ : ℝ} (hμ : 0 < μ) (ha : μ ≤ a) (hc : μ ≤ c - b ^ 2 / a)
    (x y : ℝ) (hxy : x ≠ 0 ∨ y ≠ 0) : 0 < a * x ^ 2 + 2 * b * x * y + c * y ^ 2 := by
  have ha0 : 0 < a := lt_of_lt_of_le hμ ha
  have e : a * x ^ 2 + 2 * b * x * y + c * y ^ 2 =
      a * (x + b / a * y) ^ 2 + (c - b ^ 2 / a) * y ^ 2 := by
    field_simp; ring
  rw [e]
  by_cases hy : y = 0
  · subst hy
    have hx : x ≠ 0 := hxy.resolve_right (fun h => h rfl)
    have := mul_self_pos.mpr hx
    simp only [mul_zero, add_zero, zero_pow two_ne_zero]
    nlinarith
  · have hyy := mul_self_pos.mpr hy
    nlinarith [mul_nonneg ha0.le (sq_nonneg (x + b / a * y)),
      mul_le_mul_of_nonneg_right hc (sq_nonneg y)]

/-- **In E6, the hand holds at zero.** On the block `{0, 1}` of `overlapForm`, the first pivot is
`1` and the second is `0`; the third term is coupled to it, so `zero_pivot_breaks` applies, and
indeed the whole is not positive (`agreement_does_not_give_positivity`). -/
theorem overlap_holds_at_zero :
    overlapForm 0 0 = 1 ∧ overlapForm 1 1 - overlapForm 0 1 ^ 2 / overlapForm 0 0 = 0 ∧
      overlapForm 1 2 ≠ 0 := by
  simp [overlapForm]

/-! ## (c) For ζ, with the same force as `rh_iff_new_pivots` -/

/-- **For ζ, at one width.** RH holds iff every new pivot met along the elimination of the terms
`0, …, n − 1` is positive, for every `n` and distinct centres. This is `rh_iff_new_pivots` for the
spectrum of ζ; no new equivalence to RH. -/
theorem zeta_new_pivots_iff_RH (S : ℝ) (hS : 0 < S) :
    RiemannHypothesis ↔
      ∀ (n : ℕ) (c : ℕ → ℝ), Set.InjOn c (Set.Iio n) →
        BandSchur.PivotsPos (NewPivots.Bw ZetaSpectrum.spectrum S c) (List.range n) :=
  NewPivots.rh_iff_new_pivots ZetaSpectrum.spectrum S hS

end PivotHeredity

section EducateIsFill
open Topimatic.MirrorCover

open Complex Topimatic Topimatic.MirrorTate Topimatic.TopimaticsClosure Classical

variable {ι : Type*}

/-- The point `ρ_i = 1/2 + iγ_i`. -/
def rho (Z : Spectrum ι) (i : ι) : ℂ := 1 / 2 + I * Z.γ i

/-- The zero `i` fills the line. -/
def Fills (Z : Spectrum ι) (i : ι) : Prop := lineMirror (rho Z i) = rho Z i

/-- **(1) Blessed = filled**, for every finite set of zeros. -/
theorem blessed_iff_filled (Z : Spectrum ι) (F : Finset ι) :
    Blessed (mirrorInv Z) F ↔ ∀ i ∈ F, Fills Z i := by
  rw [blessed_iff_fixed _ (mirrorInv_inv Z)]
  exact forall₂_congr fun i _ => (zero_fills_iff_fixed Z i).symm

theorem blessed_block_iff_filled (Z : Spectrum ι) (N : ℕ) :
    Blessed (mirrorInv Z) (RHIntegration.heightBlock Z N) ↔
      ∀ i ∈ RHIntegration.heightBlock Z N, Fills Z i :=
  blessed_iff_filled Z _

/-- **(2) The step.** `B_{N+1}` is blessed iff `B_N` is filled and each zero of the slice fills. -/
theorem educate_step_iff_fill_slice (Z : Spectrum ι) (N : ℕ) :
    Blessed (mirrorInv Z) (RHIntegration.heightBlock Z (N + 1)) ↔
      (∀ i ∈ RHIntegration.heightBlock Z N, Fills Z i) ∧ ∀ i ∈ HandToHand.slice Z N, Fills Z i := by
  have h := HandToHandGeneric.step_iff (mirrorInv_inv Z) (HandToHandGeneric.heightLadder Z) N
  simp only [blessed_iff_filled] at h ⊢
  exact h

/-- **(3) To the end.** Every block blessed iff every zero fills. -/
theorem educate_to_the_end_iff_fill_all (Z : Spectrum ι) :
    (∀ N, Blessed (mirrorInv Z) (RHIntegration.heightBlock Z N)) ↔ ∀ i, Fills Z i := by
  simp only [blessed_iff_filled]
  constructor
  · intro h i
    obtain ⟨N, hN⟩ := (HandToHandGeneric.heightLadder Z).exhaust i
    exact h N i hN
  · intro h N i _
    exact h i

/-- For ζ, to educate to the end iff RH (reread). -/
theorem zeta_educate_to_the_end_iff_RH :
    (∀ N, Blessed (mirrorInv ZetaSpectrum.spectrum)
      (RHIntegration.heightBlock ZetaSpectrum.spectrum N)) ↔ RiemannHypothesis := by
  rw [educate_to_the_end_iff_fill_all]
  exact (zeros_fill_iff_RH _).symm

/-- **(4) What the transmission gives the slice is the covering.** The slice is stable under the
mirror, and every zero of it covers the line, with no hypothesis. -/
theorem transmit_covers (Z : Spectrum ι) (N : ℕ) (i : ι) (hi : i ∈ HandToHand.slice Z N) :
    mirrorInv Z i ∈ HandToHand.slice Z N ∧ ((rho Z i + rho Z (mirrorInv Z i)) / 2).re = 1 / 2 := by
  obtain ⟨hi1, hi0⟩ := Finset.mem_sdiff.mp hi
  refine ⟨Finset.mem_sdiff.mpr ⟨RHIntegration.heightBlock_stable Z (N + 1) i hi1, fun h => ?_⟩, ?_⟩
  · have := RHIntegration.heightBlock_stable Z N _ h
    rw [mirrorInv_inv Z i] at this
    exact hi0 this
  · exact (zeros_cover Z i).2.2

/-- **(5) The approach fills what it has gone through.** The block `0` and the slices before `N`
blessed: `B_N` is filled. -/
theorem approach_fills_each_block (Z : Spectrum ι) (N : ℕ)
    (h0 : Blessed (mirrorInv Z) (RHIntegration.heightBlock Z 0))
    (hs : ∀ k < N, Blessed (mirrorInv Z) (HandToHand.slice Z k)) :
    ∀ i ∈ RHIntegration.heightBlock Z N, Fills Z i :=
  (blessed_iff_filled Z _).mp
    (HandToHandGeneric.blessed_up_to (mirrorInv_inv Z) (HandToHandGeneric.heightLadder Z) h0 N hs)

/-- The swap of `1` and `2` in `Fin 3`. -/
def cexMirror : Fin 3 → Fin 3 := ![0, 2, 1]

theorem cexMirror_involutive : Function.Involutive cexMirror := by
  intro x; fin_cases x <;> rfl

/-- The blocks `{0}`, then everything. -/
def cexBlock (n : ℕ) : Finset (Fin 3) := if n = 0 then {0} else Finset.univ

/-- The ladder of the counterexample. -/
def cexLadder : HandToHandGeneric.Ladder cexMirror where
  block := cexBlock
  mono := fun a b hab => by
    unfold cexBlock
    split_ifs with ha hb <;> simp_all
  stable := fun N i hi => by
    unfold cexBlock at hi ⊢
    split_ifs at hi ⊢ with h
    · rw [Finset.mem_singleton] at hi ⊢; subst hi; rfl
    · exact Finset.mem_univ _
  exhaust := fun i => ⟨1, by simp [cexBlock]⟩

/-- **(6) Filling a block does not fill the next.** -/
theorem approach_not_closure :
    Blessed cexMirror (cexLadder.block 0) ∧ ¬ Blessed cexMirror (cexLadder.block 1) := by
  refine ⟨?_, ?_⟩
  · rw [blessed_iff_fixed _ cexMirror_involutive]
    intro i hi
    have h0 : i = 0 := by simpa [cexLadder, cexBlock] using hi
    subst h0; rfl
  · rw [blessed_iff_fixed _ cexMirror_involutive]
    intro h
    have := h 1 (by simp [cexLadder, cexBlock])
    exact absurd this (by decide)

/-- For ζ, the base and the heredity at every `N` iff RH (reread). -/
theorem zeta_approach_iff_RH :
    (Blessed (mirrorInv ZetaSpectrum.spectrum) (RHIntegration.heightBlock ZetaSpectrum.spectrum 0) ∧
      ∀ N, Blessed (mirrorInv ZetaSpectrum.spectrum)
          (RHIntegration.heightBlock ZetaSpectrum.spectrum N) →
        Blessed (mirrorInv ZetaSpectrum.spectrum)
          (RHIntegration.heightBlock ZetaSpectrum.spectrum (N + 1))) ↔ RiemannHypothesis := by
  rw [← zeta_educate_to_the_end_iff_RH]
  constructor
  · rintro ⟨h0, hs⟩ N
    induction N with
    | zero => exact h0
    | succ N ih => exact hs N ih
  · intro h
    exact ⟨h 0, fun N _ => h (N + 1)⟩

/-- **(7) The covering of a zero of the slice does not depend on its real part.** -/
theorem slice_cover_value (Z : Spectrum ι) (i : ι) :
    mid (rho Z i) = 1 / 2 + ((rho Z i).im : ℂ) * I := by
  apply Complex.ext <;> simp [mid, lineMirror]

end EducateIsFill

end Topimatic.HandToHandGeneric.EducationHeredity
