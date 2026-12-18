/- Principal attachment: T7; location: Proof.
Used by the 33 anchors: none (outside the closure of the 33 anchors).
Role: support of T7, attached to its link of the schema path; not a proved step of the path. -/
import Proof.«5_The_P_cycle».«53_Returning_readings».T07_21_IntermediateMany

/-! Every block of `N` terms above a height: neither tight nor spread, no condition.

For a fixed width `S` and number of terms `N`, the prime form is nonnegative, for arbitrary
signs, on every block whose centres lie above `Tcone S N`. No hypothesis on the zeros.

Proof: cover the block by at most `k` windows of radius `r` centred at terms. If the windows
are pairwise `GapP` apart, this follows from `IntermediateBlocks.packets_margin`. Otherwise two windows are close: drop
one and widen the radius to `r + GapP`; `k − 1` windows remain. Start with `N` windows of
radius zero.

* `Hk`: the height, defined by recursion on the number of windows;
* `covered`: a block covered by at most `k` windows of radius `r`, above `Hk S N k r`;
* `covered_margin`, `xor_high_margin`: the same with the explicit margin
  `S√π/(72π)·geoNorm ≤ quad`;
* `xor_high`: **`XorBlock S c` for every block above `Tcone S (card n)`**;
* `xor_high_exists`: the form "there is a height", for `Fin N`.

Attachment: T7 and T10 on the domain "above `Tcone S N`", proven domain of AF. No equivalence:
the height depends on `S` and on `N`. -/

noncomputable section

open Matrix Topimatic

namespace Topimatic.IntermediateBlocks

open XorTight EmergenceReturn RigidityFull ApproxPinchZeta

/-- The height for a block of `N` terms covered by at most `k` windows of radius `r`. -/
def Hk (S : ℝ) (N : ℕ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | k + 1, r =>
    max (HeightP S r N ((k + 1 : ℕ) : ℝ)) (Hk S N k (r + GapP S r N ((k + 1 : ℕ) : ℝ)))

/-- **The height** above which every block of `N` terms is nonnegative at width `S`. -/
def Tcone (S : ℝ) (N : ℕ) : ℝ := Hk S N N 0

variable {n : Type*} [Fintype n]

/-- **A block covered by at most `k` windows of radius `r`**, centred above `Hk S N k r`: the
prime form dominates `S√π/(72π)` times the geometric norm, all signs. -/
theorem covered_margin {S : ℝ} (hS : 0 < S) (c : n → ℝ) :
    ∀ (k : ℕ) (r : ℝ), 0 ≤ r → ∀ s : Finset ℝ, s.card ≤ k →
      (∀ i, ∃ t ∈ s, |c i - t| ≤ r) → (∀ t ∈ s, Hk S (Fintype.card n) k r ≤ t) →
      ∀ v : n → ℝ,
        S * Real.sqrt Real.pi / (72 * Real.pi) * geoNorm S c v ≤ quad (primeMatrix S c) v := by
  intro k
  induction k with
  | zero =>
    intro r _ s hs hcov _ v
    have hs0 : s = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hs)
    have : IsEmpty n := ⟨fun i => by
      obtain ⟨t, ht, _⟩ := hcov i
      rw [hs0] at ht
      simp at ht⟩
    have e1 : quad (primeMatrix S c) v = 0 := by simp [quad, dotProduct]
    have e2 : geoNorm S c v = 0 := by simp [geoNorm, ConePinch.qf, dotProduct]
    rw [e1, e2, mul_zero]
  | succ k ih =>
    intro r hr s hs hcov hh
    have hH : Hk S (Fintype.card n) (k + 1) r
        = max (HeightP S r (Fintype.card n) ((k + 1 : ℕ) : ℝ))
          (Hk S (Fintype.card n) k (r + GapP S r (Fintype.card n) ((k + 1 : ℕ) : ℝ))) := rfl
    by_cases hsep : ∀ t ∈ s, ∀ t' ∈ s, t ≠ t' →
        GapP S r (Fintype.card n) ((k + 1 : ℕ) : ℝ) ≤ |t - t'|
    · choose f hf using hcov
      refine packets_margin (ι := {t // t ∈ s}) (Kb := ((k + 1 : ℕ) : ℝ)) hS hr c
        (fun i => ⟨f i, (hf i).1⟩) (fun p => p.1) (fun i => (hf i).2) ?_ ?_ ?_
      · rw [Fintype.card_coe]
        exact_mod_cast hs
      · intro p q hpq
        exact hsep p.1 p.2 q.1 q.2 fun h => hpq (Subtype.ext h)
      · intro p
        have := hh p.1 p.2
        rw [hH] at this
        exact (le_max_left _ _).trans this
    · push Not at hsep
      obtain ⟨t, ht, t', ht', hne, hlt⟩ := hsep
      have hE : 0 ≤ GapP S r (Fintype.card n) ((k + 1 : ℕ) : ℝ) :=
        (abs_nonneg _).trans hlt.le
      refine ih (r + GapP S r (Fintype.card n) ((k + 1 : ℕ) : ℝ)) (by linarith)
        (s.erase t') ?_ ?_ ?_
      · have := Finset.card_erase_of_mem ht'
        omega
      · intro i
        obtain ⟨u, hu, hur⟩ := hcov i
        by_cases h : u = t'
        · refine ⟨t, Finset.mem_erase.mpr ⟨hne, ht⟩, ?_⟩
          subst h
          have h1 := abs_sub_le (c i) u t
          rw [abs_sub_comm u t] at h1
          linarith
        · exact ⟨u, Finset.mem_erase.mpr ⟨h, hu⟩, by linarith⟩
      · intro u hu
        have := hh u (Finset.mem_of_mem_erase hu)
        rw [hH] at this
        exact (le_max_right _ _).trans this

/-- The same, as nonnegativity. -/
theorem covered {S : ℝ} (hS : 0 < S) (c : n → ℝ) (k : ℕ) (r : ℝ) (hr : 0 ≤ r) (s : Finset ℝ)
    (hs : s.card ≤ k) (hcov : ∀ i, ∃ t ∈ s, |c i - t| ≤ r)
    (hh : ∀ t ∈ s, Hk S (Fintype.card n) k r ≤ t) : XorBlock S c := fun v =>
  (mul_nonneg (by positivity) (geoNorm_nonneg hS c v)).trans
    (covered_margin hS c k r hr s hs hcov hh v)

/-- **Every block above the height, with an explicit margin**: at width `S` and for
`N = card n` terms, the prime form dominates `S√π/(72π)` times the geometric norm on every
signed demand, whatever the gaps between terms. No hypothesis on the zeros. -/
theorem xor_high_margin {S : ℝ} (hS : 0 < S) (c : n → ℝ)
    (h : ∀ i, Tcone S (Fintype.card n) ≤ c i) (v : n → ℝ) :
    S * Real.sqrt Real.pi / (72 * Real.pi) * geoNorm S c v ≤ quad (primeMatrix S c) v := by
  classical
  refine covered_margin hS c (Fintype.card n) 0 le_rfl (Finset.univ.image c) ?_ ?_ ?_ v
  · exact Finset.card_image_le.trans (le_of_eq Finset.card_univ)
  · intro i
    exact ⟨c i, Finset.mem_image_of_mem c (Finset.mem_univ i), by simp⟩
  · intro t ht
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
    exact h i

/-- **Every block above the height**: the prime form is nonnegative on every signed demand,
whatever the gaps between terms. No hypothesis on the zeros. -/
theorem xor_high {S : ℝ} (hS : 0 < S) (c : n → ℝ)
    (h : ∀ i, Tcone S (Fintype.card n) ≤ c i) : XorBlock S c := fun v =>
  (mul_nonneg (by positivity) (geoNorm_nonneg hS c v)).trans (xor_high_margin hS c h v)

/-- The form "there is a height", for `N` terms. -/
theorem xor_high_exists {S : ℝ} (hS : 0 < S) (N : ℕ) :
    ∃ T : ℝ, ∀ c : Fin N → ℝ, (∀ i, T ≤ c i) → XorBlock S c :=
  ⟨Tcone S N, fun c h => xor_high hS c fun i => by rw [Fintype.card_fin]; exact h i⟩

end Topimatic.IntermediateBlocks

