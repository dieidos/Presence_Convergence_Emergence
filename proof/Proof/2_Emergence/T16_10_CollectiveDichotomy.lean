/- Principal attachment: T16; location: Proof.
Used by the 33 anchors: none; support of T16, imported by its link T16_47_Link (not a proved step of the path). -/
import Proof.«4_Entry_before_P».«42_Density_and_rigidity».T03_02_Density
import Proof.«4_Entry_before_P».«42_Density_and_rigidity».T03_01_OneWidthDensity

/-!
# Corollary: all or nothing

`Λ_n = sup {S > 0 : a form with `n` translates of width `S` is not positive}`, `sup ∅ = 0`. Here the set
of bad widths is `bad Z n`, and the statements are read on it:

* `Λ₁ ≤ Λ₂ ≤ …`: the bad sets grow with `n`;
* on the line, every `Λ_n` vanishes: every bad set is empty;
* off the line, `sup_n Λ_n = ∞`: every width is bad for some `n`;
* `Λ₁ = Λ_R`: the least upper bound of `{0} ∪ bad Z 1` is `LambdaR`, as soon as some width is admissible.
  The admissible widths form a half-line (Corollary H.1, `propagation`).

No `sorry`, no `axiom`.
-/

open Complex Topimatic

noncomputable section

namespace Topimatic.AllOrNothing

variable {ι : Type*}

/-- The widths at which a form with at most `n` translates is not positive. -/
def bad (Z : Spectrum ι) (n : ℕ) : Set ℝ :=
  {S | 0 < S ∧ ∃ cs : Finset ℝ, cs.card ≤ n ∧ ∃ a : ℝ → ℝ, Q Z.γ (transl S cs a) < 0}

/-- The admissible widths for one translate: `k_S ≥ 0` everywhere. -/
def good (Z : Spectrum ι) : Set ℝ := {S | 0 < S ∧ ∀ c, 0 ≤ k Z.γ S c}

lemma Q_smul (γ : ι → ℂ) (G : ℂ → ℂ) (a : ℝ) :
    Q γ (fun z => (a : ℂ) * G z) = a ^ 2 * Q γ G := by
  unfold Q
  rw [← tsum_mul_left]
  refine tsum_congr fun i => ?_
  rw [mul_pow, ← Complex.ofReal_pow, Complex.re_ofReal_mul]

/-- **One translate:** a width is bad for one translate exactly when some smoothed density is negative. -/
lemma bad_one_iff (Z : Spectrum ι) (S : ℝ) : S ∈ bad Z 1 ↔ 0 < S ∧ ∃ c, k Z.γ S c < 0 := by
  constructor
  · rintro ⟨hS, cs, hcs, a, ha⟩
    refine ⟨hS, ?_⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcs with h0 | h1
    · rw [Finset.card_eq_zero.mp h0] at ha
      simp [transl, Q] at ha
    · obtain ⟨c, rfl⟩ := Finset.card_eq_one.mp h1
      have e : transl S {c} a = fun z => (a c : ℂ) * g S (z - c) := by
        funext z; simp [transl]
      rw [e, Q_smul, ← k_eq_Q] at ha
      refine ⟨c, ?_⟩
      by_contra hk
      have := mul_nonneg (sq_nonneg (a c)) (not_lt.mp hk)
      linarith
  · rintro ⟨hS, c, hc⟩
    refine ⟨hS, {c}, by simp, fun _ => 1, ?_⟩
    have e : transl S {c} (fun _ => 1) = fun z => g S (z - c) := by
      funext z; simp [transl]
    rw [e, ← k_eq_Q]
    exact hc

/-- **`Λ₁ ≤ Λ₂ ≤ …`.** -/
lemma bad_mono (Z : Spectrum ι) {m n : ℕ} (h : m ≤ n) : bad Z m ⊆ bad Z n := by
  rintro S ⟨hS, cs, hcs, a, ha⟩
  exact ⟨hS, cs, hcs.trans h, a, ha⟩

/-- **On the line, every `Λ_n` vanishes.** -/
lemma bad_empty_of_pure (Z : Spectrum ι) (h : Pure Z.γ) (n : ℕ) : bad Z n = ∅ := by
  ext S
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨_, cs, _, a, ha⟩
  rw [form_eq_of_pure Z.γ h S cs a] at ha
  exact absurd ha (not_lt.mpr (tsum_nonneg fun i => by positivity))

/-- **Off the line, every width is bad for some `n`:** `sup_n Λ_n = ∞`. -/
lemma exists_bad_of_not_pure (Z : Spectrum ι) (h : ¬ Pure Z.γ) (S : ℝ) (hS : 0 < S) :
    ∃ n, S ∈ bad Z n := by
  have hRH : ¬ RiemannHypothesis := fun hR => h (pure_of_RH Z hR)
  by_contra hne
  push Not at hne
  apply hRH
  refine rh_of_translates_density Z S hS fun cs a => ?_
  by_contra hneg
  exact hne cs.card ⟨hS, cs, le_rfl, a, not_le.mp hneg⟩

/-- **`Λ₁ = Λ_R`.** As soon as some width is admissible, `LambdaR` is the least upper bound of
`{0} ∪ bad Z 1`. -/
lemma isLUB_bad_one (Z : Spectrum ι) (hG : (good Z).Nonempty) :
    IsLUB (insert 0 (bad Z 1)) (LambdaR Z.γ) := by
  have hbdd : BddBelow (good Z) := ⟨0, fun x hx => hx.1.le⟩
  have hL0 : 0 ≤ LambdaR Z.γ := Real.sInf_nonneg fun x hx => hx.1.le
  have hLR : LambdaR Z.γ = sInf (good Z) := rfl
  constructor
  · rintro x (rfl | hx)
    · exact hL0
    · obtain ⟨hS, c, hc⟩ := (bad_one_iff Z x).mp hx
      by_contra hlt
      push Not at hlt
      rw [hLR] at hlt
      obtain ⟨s, hs, hsx⟩ := exists_lt_of_csInf_lt hG hlt
      have := propagation Z s x hs.1 hsx hs.2 c
      linarith
  · intro b hb
    have hb0 : 0 ≤ b := hb (Set.mem_insert 0 _)
    by_contra hlt
    push Not at hlt
    set S := (b + LambdaR Z.γ) / 2 with hSdef
    have hS0 : 0 < S := by simp only [hSdef]; linarith
    have hSL : S < LambdaR Z.γ := by simp only [hSdef]; linarith
    have hnot : S ∉ good Z := fun hSg => by
      have := csInf_le hbdd hSg
      rw [← hLR] at this
      linarith
    have hbad : S ∈ bad Z 1 := by
      rw [bad_one_iff]
      refine ⟨hS0, ?_⟩
      by_contra hall
      push Not at hall
      exact hnot ⟨hS0, hall⟩
    have := hb (Set.mem_insert_of_mem 0 hbad)
    simp only [hSdef] at this
    linarith

/-- **Corollary (all or nothing).** -/
theorem all_or_nothing (Z : Spectrum ι) :
    (∀ n, bad Z n ⊆ bad Z (n + 1)) ∧
    (Pure Z.γ → ∀ n, bad Z n = ∅) ∧
    (¬ Pure Z.γ → ∀ S > 0, ∃ n, S ∈ bad Z n) ∧
    ((good Z).Nonempty → IsLUB (insert 0 (bad Z 1)) (LambdaR Z.γ)) :=
  ⟨fun _ => bad_mono Z (Nat.le_succ _), bad_empty_of_pure Z, exists_bad_of_not_pure Z,
    isLUB_bad_one Z⟩

end Topimatic.AllOrNothing

