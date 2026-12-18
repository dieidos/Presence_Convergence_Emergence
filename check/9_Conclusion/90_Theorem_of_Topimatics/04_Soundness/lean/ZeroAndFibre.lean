import Proof.«9_Conclusion».«008_Topimatics»

namespace Topimatic.AbsoluteOccurrenceRank

open OccurrenceOrder MirrorTate
local notation "σ" => mirrorInv ZetaSpectrum.spectrum

/-- A certified finite prefix suffices. The count can stay unchanged on empty bands. -/
theorem unique_crossing (N : ℕ → ℕ) (last k : ℕ)
    (mono : ∀ i j, i ≤ j → j ≤ last → N i ≤ N j)
    (before : N 0 < k) (reached : k ≤ N last) :
    ∃! j, j < last ∧ N j < k ∧ k ≤ N (j + 1) := by
  have first (t : ℕ) : k ≤ N t → ∃ j, j < t ∧ N j < k ∧ k ≤ N (j + 1) := by
    induction t with
    | zero => intro h; omega
    | succ t ih =>
      intro h
      by_cases prev : k ≤ N t
      · obtain ⟨j, hlt, hj⟩ := ih prev
        exact ⟨j, by omega, hj⟩
      · exact ⟨t, by omega, by omega, h⟩
  obtain ⟨j, hj⟩ := first last reached
  refine ⟨j, hj, ?_⟩
  intro l hl
  rcases lt_trichotomy l j with h | h | h
  · have bound := mono (l + 1) j (by omega) (by omega)
    exact False.elim (by omega)
  · exact h
  · have bound := mono (j + 1) l (by omega) (by omega)
    exact False.elim (by omega)

/-- A physical point accounts for the entire band either by unique support, or
by containment of its full fibre and a separately established order/count equality. -/
def FullBand (F : Finset ZetaSpectrum.Idx) (z : Point) : Prop :=
  (∀ i : ZetaSpectrum.Idx, i ∈ F ↔ i.1.val = z.val) ∨
  ((∀ i : ZetaSpectrum.Idx, i.1.val = z.val → i ∈ F) ∧
    (analyticOrderAt riemannZeta z.val).toNat = F.card)

/-- Within a complete single-point band copies are numbered by their existing
zero-based Lean slots. Absolute positive ranks are one-based. -/
def ReceiptAt (F : Finset ZetaSpectrum.Idx) (stable : TopimaticsClosure.Stable σ F)
    (z : Point) (before rank copy : ℕ) : Prop :=
  before + copy + 1 = rank ∧
  ∃ (slot : Fin (analyticOrderAt riemannZeta z.val).toNat)
    (mem : (⟨z, slot⟩ : ZetaSpectrum.Idx) ∈ F),
    slot.val = copy ∧ AliciaHandTransfer.namedClass F stable ⟨⟨z, slot⟩, mem⟩ ≠ 0

theorem rank_and_copy (F : Finset ZetaSpectrum.Idx) (stable : TopimaticsClosure.Stable σ F)
    (z : Point) (full : FullBand F z) (before after_ rank copy : ℕ)
    (count : after_ = before + F.card) :
    ReceiptAt F stable z before rank copy ↔
      before < rank ∧ rank ≤ after_ ∧ copy = rank - before - 1 := by
  have h : (∀ i : ZetaSpectrum.Idx, i.1.val = z.val → i ∈ F) ∧
      (analyticOrderAt riemannZeta z.val).toNat = F.card := by
    rcases full with single | order
    · exact ⟨fun i => (single i).mpr, order_of_single_support F z single⟩
    · exact order
  unfold ReceiptAt
  rw [receipt_iff_copy_in_range F stable z h.1 h.2 copy]
  omega

/-- A finite prefix that already reaches the external rank suffices. Only the
band actually crossing that rank must come with a complete one-point certificate.
The result supplies the unique crossing and its unique labelled nonzero receipt. -/
theorem covered_rank (N : ℕ → ℕ) (last k : ℕ)
    (mono : ∀ i j, i ≤ j → j ≤ last → N i ≤ N j)
    (before : N 0 < k) (reached : k ≤ N last) (F : ℕ → Finset ZetaSpectrum.Idx)
    (isolate : ∀ j, j < last → N j < k → k ≤ N (j + 1) →
      ∃ z : Point, FullBand (F j) z ∧ TopimaticsClosure.Stable σ (F j) ∧
        N (j + 1) = N j + (F j).card) :
    ∃! j, j < last ∧ N j < k ∧ k ≤ N (j + 1) ∧
      ∃ (z : Point) (stable : TopimaticsClosure.Stable σ (F j)),
        ∃! copy, ReceiptAt (F j) stable z (N j) k copy := by
  obtain ⟨j, hj, unique⟩ := unique_crossing N last k mono before reached
  obtain ⟨z, full, stable, count⟩ := isolate j hj.1 hj.2.1 hj.2.2
  have copy_iff := rank_and_copy (F j) stable z full (N j) (N (j + 1)) k
  refine ⟨j, ⟨hj.1, hj.2.1, hj.2.2, z, stable, k - N j - 1, ?_, ?_⟩, ?_⟩
  · exact (copy_iff _ count).mpr ⟨hj.2.1, hj.2.2, rfl⟩
  · intro copy recpt
    exact ((copy_iff _ count).mp recpt).2.2
  · intro l hl
    exact unique l ⟨hl.1, hl.2.1, hl.2.2.1⟩

/-- Arithmetic test: a double physical point after a prefix of 46 has two
distinct absolute ranks. Asking for the other slot at rank 48 must fail. -/
example (F : Finset ZetaSpectrum.Idx) (stable : TopimaticsClosure.Stable σ F)
    (z : Point) (full : FullBand F z) (two : F.card = 2) :
    ReceiptAt F stable z 46 47 0 ∧ ReceiptAt F stable z 46 48 1 ∧
      ¬ ReceiptAt F stable z 46 48 0 ∧ ¬ ReceiptAt F stable z 46 49 2 := by
  have count : 48 = 46 + F.card := by omega
  have bound (rank copy : ℕ) := rank_and_copy F stable z full 46 48 rank copy count
  norm_num [bound]

#print axioms unique_crossing
#print axioms rank_and_copy
#print axioms covered_rank

/-- Two already fixed occurrences have real ordinates. Separated open
enclosures then give a strict discriminant bound from their inner endpoints. -/
theorem discriminant_of_separated_fixed_heights (u v a b : ℝ)
    (left : u < a) (gap : a ≤ b) (right : b < v) :
    (b-a)^2 < AliciaBlessingAudit.momentDiscriminant (u : ℂ) (v : ℂ) := by
  have bound : (b-a)^2 < (v-u)^2 := by
    have prod := mul_pos (show 0 < (v-u)-(b-a) by linarith)
      (show 0 < (v-u)+(b-a) by linarith)
    nlinarith
  simpa [AliciaBlessingAudit.momentDiscriminant, pow_two, Complex.mul_re] using
    (show (b-a)^2 < 2*(u*u+v*v)-(u+v)*(u+v) by nlinarith [bound])

#print axioms discriminant_of_separated_fixed_heights

end Topimatic.AbsoluteOccurrenceRank
