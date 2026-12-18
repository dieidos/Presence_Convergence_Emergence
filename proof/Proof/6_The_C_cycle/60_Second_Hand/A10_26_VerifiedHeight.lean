/- Second Hand (cycle C, reception) with Presence (T13, the count); edge served: A10.
Principal attachment: A10; location: Proof.
**Verification up to a height, by receipts.** A wide cell, of half-width at least `1/2`, holds
every occurrence of ζ between two heights. If thin cells cut the same heights into contiguous
slices whose counts add up to the count of the wide cell, they hold all of its occurrences
(`thin_cells_exhaust`); if moreover each thin count is at most one, every occurrence between
the two heights is fixed under the mirror, that is on the critical line (`verified_up_to`).
With checked cuts whose boxes are sound, the counts are those read (`verified_up_to_of_cuts`).
This is a finite statement: it verifies the Riemann hypothesis up to a height, under the
soundness of the boxes; it is not the coverage, which is equivalent to the Riemann hypothesis.
Not imported by the path. -/
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_19_ScaledVerifier

namespace Topimatic.AliciaVerificationRectangle
open AliciaContourPiece MirrorTate TopimaticsClosure ScaledPieces

local notation "σ" => mirrorInv ZetaSpectrum.spectrum

theorem below_disjoint {w a b c d : ℝ} (h : b ≤ c) : Disjoint (below w a b) (below w c d) := by
  rw [Finset.disjoint_left]
  intro i hi hj
  have h1 := (mem_below _ _ _ i).mp hi
  have h2 := (mem_below _ _ _ i).mp hj
  linarith [h1.2.1, h2.1]

theorem below_mono {w W a b A B : ℝ} (hw : w ≤ W) (ha : A ≤ a) (hb : b ≤ B) :
    below w a b ⊆ below W A B := by
  intro i hi
  obtain ⟨x, y, z⟩ := (mem_below _ _ _ i).mp hi
  exact (mem_below _ _ _ i).mpr ⟨by linarith, by linarith, by linarith⟩

/-- A cell of half-width at least `1/2` holds every occurrence between its heights. -/
theorem mem_wide {W a T : ℝ} (hW : 1 / 2 ≤ W) (i : ZetaSpectrum.Idx)
    (h1 : a < (ZetaSpectrum.spectrum.γ i).re) (h2 : (ZetaSpectrum.spectrum.γ i).re < T) :
    i ∈ below W a T := by
  have im : (ZetaSpectrum.spectrum.γ i).im = 1/2 - i.1.val.re := ZetaSpectrum.gam_im i
  have s1 := i.1.property.2.1
  have s2 := i.1.property.2.2
  refine (mem_below _ _ _ i).mpr ⟨h1, h2, ?_⟩
  rw [im, abs_lt]
  constructor <;> linarith

open Classical in
/-- **Thin cells exhaust the wide cell** when their counts add up to its count. -/
theorem thin_cells_exhaust {w W : ℝ} (hwW : w ≤ W) (t : ℕ → ℝ) (ht : Monotone t) (m : ℕ)
    (hsum : ∑ j ∈ Finset.range m, (below w (t j) (t (j+1))).card = (below W (t 0) (t m)).card) :
    below W (t 0) (t m) = (Finset.range m).biUnion (fun j => below w (t j) (t (j+1))) := by
  classical
  set U := (Finset.range m).biUnion (fun j => below w (t j) (t (j+1)))
  have sub : U ⊆ below W (t 0) (t m) := by
    intro i hi
    obtain ⟨j, hj, hij⟩ := Finset.mem_biUnion.mp hi
    have hj' := Finset.mem_range.mp hj
    exact below_mono hwW (ht (Nat.zero_le j)) (ht (show j + 1 ≤ m by omega)) hij
  have disj : (Set.PairwiseDisjoint (↑(Finset.range m) : Set ℕ)
      (fun j => below w (t j) (t (j+1)))) := by
    intro j _ j' _ hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact below_disjoint (ht (show j + 1 ≤ j' by omega))
    · exact (below_disjoint (ht (show j' + 1 ≤ j by omega))).symm
  have card : U.card = ∑ j ∈ Finset.range m, (below w (t j) (t (j+1))).card :=
    Finset.card_biUnion disj
  exact (Finset.eq_of_subset_of_card_le sub (by rw [card, hsum])).symm

open Classical in
/-- **Verification up to a height.** If thin cells of counts at most one cut the heights of a
wide cell of half-width at least `1/2`, and their counts add up to its count, every occurrence
between the two heights is fixed under the mirror. -/
theorem verified_up_to {w W : ℝ} (hwW : w ≤ W) (hW : 1 / 2 ≤ W) (t : ℕ → ℝ) (ht : Monotone t)
    (m : ℕ)
    (hsum : ∑ j ∈ Finset.range m, (below w (t j) (t (j+1))).card = (below W (t 0) (t m)).card)
    (thin : ∀ j < m, (below w (t j) (t (j+1))).card ≤ 1) (i : ZetaSpectrum.Idx)
    (h1 : t 0 < (ZetaSpectrum.spectrum.γ i).re) (h2 : (ZetaSpectrum.spectrum.γ i).re < t m) :
    σ i = i := by
  classical
  have hi := mem_wide hW i h1 h2
  rw [thin_cells_exhaust hwW t ht m hsum] at hi
  obtain ⟨j, hj, hij⟩ := Finset.mem_biUnion.mp hi
  have hj' := Finset.mem_range.mp hj
  have stable := below_stable w (t j) (t (j+1))
  exact Finset.card_le_one.mp (thin j hj') _ (stable i hij) _ hij

/-- **Verification up to a height, from checked cuts.** The heights are rationals `t 0 ≤ … ≤ t m`.
A wide cut of half-width `W ≥ 1/2` from `t 0` to `t m`, and for each slice a thin cut of
half-width `w` from `t j` to `t (j+1)`, all with sound boxes, at any scale and with any
enclosure of `π`. If the thin counts are at most one and add up to the wide count, every
occurrence of ζ whose height lies strictly between `t 0` and `t m` is on the critical line. -/
theorem verified_up_to_of_cuts {w W : ℚ} (hw : 0 < w) (hwW : w ≤ W) (hW : 1 / 2 ≤ W)
    (t : ℕ → ℚ) (ht : Monotone t) (h0 : 0 < t 0) (m : ℕ)
    {kW : ℕ} {πW : Span} (wide : CheckedCutAt kW πW W (t 0)) (wideTop : wide.top = t m)
    (wideSound : wide.Sound) (counts : ℕ → ℕ)
    (thinCuts : ∀ j < m, ∃ (k : ℕ) (π₀ : Span) (c : CheckedCutAt k π₀ w (t j)),
      c.top = t (j+1) ∧ c.Sound ∧ c.count = counts j)
    (hsum : ∑ j ∈ Finset.range m, counts j = wide.count) (thin : ∀ j < m, counts j ≤ 1)
    (i : ZetaSpectrum.Idx)
    (h1 : (t 0 : ℝ) < (ZetaSpectrum.spectrum.γ i).re)
    (h2 : (ZetaSpectrum.spectrum.γ i).re < (t m : ℝ)) :
    σ i = i := by
  have hW0 : 0 < W := lt_of_lt_of_le hw hwW
  have tpos : ∀ j, 0 < t j := fun j => lt_of_lt_of_le h0 (ht (Nat.zero_le j))
  have cellCard : ∀ j < m, (below (w:ℝ) (t j) (t (j+1))).card = counts j := by
    intro j hj
    obtain ⟨k, π₀, c, ctop, csound, ccount⟩ := thinCuts j hj
    have := count_soundAt hw (tpos j) c csound
    rw [ctop] at this
    rw [this, ccount]
  have wideCard : (below (W:ℝ) (t 0) (t m)).card = wide.count := by
    have := count_soundAt hW0 h0 wide wideSound
    rw [wideTop] at this
    exact this
  have htr : Monotone (fun j => (t j : ℝ)) := fun a b hab => by
    show (t a : ℝ) ≤ t b; exact_mod_cast ht hab
  have hWr : (1 / 2 : ℝ) ≤ W := by
    have : ((1 / 2 : ℚ) : ℝ) ≤ W := by exact_mod_cast hW
    simpa using this
  refine verified_up_to (w := (w:ℝ)) (W := (W:ℝ)) (by exact_mod_cast hwW)
    hWr (fun j => (t j : ℝ)) htr m ?_ ?_ i h1 h2
  · rw [wideCard, ← hsum]
    exact Finset.sum_congr rfl fun j hj => cellCard j (Finset.mem_range.mp hj)
  · intro j hj
    rw [cellCard j hj]
    exact thin j hj

end Topimatic.AliciaVerificationRectangle
