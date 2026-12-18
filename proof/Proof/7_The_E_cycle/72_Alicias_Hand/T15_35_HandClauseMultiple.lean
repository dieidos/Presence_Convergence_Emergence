/- Principal attachment: T15; location: Proof.
Used by the 33 anchors: none (Hand Theorem, clause (a): multiple zeros allowed when cos 2θ ≤ 0). -/
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_05_ExclusionAndVoid

/-! # Hand Theorem, clause (a): multiple zeros allowed when `cos 2θ ≤ 0`

In clause (a), the separation hypothesis only serves to say that the zeros near `x₁` other than the
pair `i₁, i₂` weigh at most `0` at the centres `x₁ ± t`. A further copy of `x₁ ± iδ` weighs
`M_S(t) cos 2θ` there, which is `≤ 0` when `cos 2θ ≤ 0`. So the bound of clause (a) holds when every
zero near `x₁` is a copy of `ρ₁` or of its twin, of any multiplicity, provided `cos 2θ ≤ 0`.
No `sorry`, no `axiom`. -/

open Complex MeasureTheory Set

namespace Topimatic.HandClauses

variable {ι : Type*}

/-- A copy of `x₁ ± iδ` weighs `M_S(t) cos 2θ` at the centres `x₁ ± t`. -/
lemma copy_kterm (Z : Spectrum ι) (x₁ t δ S c : ℝ) (hS : S ≠ 0) (hc : c = x₁ - t ∨ c = x₁ + t)
    (i : ι) (hi : Z.γ i = (x₁ : ℂ) + (δ : ℂ) * I ∨ Z.γ i = (x₁ : ℂ) + ((-δ : ℝ) : ℂ) * I) :
    kterm Z.γ S c i = Real.exp ((δ ^ 2 - t ^ 2) / S ^ 2) * Real.cos (2 * t * δ / S ^ 2) := by
  unfold kterm
  rcases hi with h | h <;> rw [h, zero_term S c x₁ _ hS] <;> rcases hc with rfl | rfl
  · rw [show (δ ^ 2 - (x₁ - (x₁ - t)) ^ 2) = δ ^ 2 - t ^ 2 by ring,
      show -(2 * (x₁ - (x₁ - t)) * δ) / S ^ 2 = -(2 * t * δ / S ^ 2) by ring, Real.cos_neg]
  · rw [show (δ ^ 2 - (x₁ - (x₁ + t)) ^ 2) = δ ^ 2 - t ^ 2 by ring,
      show -(2 * (x₁ - (x₁ + t)) * δ) / S ^ 2 = 2 * t * δ / S ^ 2 by ring]
  · rw [show ((-δ) ^ 2 - (x₁ - (x₁ - t)) ^ 2) = δ ^ 2 - t ^ 2 by ring,
      show -(2 * (x₁ - (x₁ - t)) * -δ) / S ^ 2 = 2 * t * δ / S ^ 2 by ring]
  · rw [show ((-δ) ^ 2 - (x₁ - (x₁ + t)) ^ 2) = δ ^ 2 - t ^ 2 by ring,
      show -(2 * (x₁ - (x₁ + t)) * -δ) / S ^ 2 = -(2 * t * δ / S ^ 2) by ring, Real.cos_neg]

/-- **Clause (a) with multiplicity, for any admissible weight.** -/
theorem clause_a_weight_multiple [DecidableEq ι] (Z : Spectrum ι) (φ Ifn : ℝ → ℝ)
    (hφ : AntitoneOn φ (Ici 0))
    (hφ0 : ∀ x, 0 ≤ x → 0 ≤ φ x) (hI0 : ∀ x, 0 ≤ x → 0 ≤ Ifn x)
    (hI : ∀ a b, 0 ≤ a → a ≤ b → (b - a) * φ b ≤ Ifn a - Ifn b)
    (x₁ t δ S g Y D A : ℝ) (N : ℕ → ℝ) (i₁ i₂ : ι) (hne : i₁ ≠ i₂)
    (h₁ : Z.γ i₁ = (x₁ : ℂ) + (δ : ℂ) * I) (h₂ : Z.γ i₂ = (x₁ : ℂ) + ((-δ : ℝ) : ℂ) * I)
    (hS : 0 < S) (ht : 0 < t) (htg : t < g) (hY : 0 ≤ Y) (hD : 0 ≤ D) (hA : 0 ≤ A)
    (hcos : Real.cos (2 * t * δ / S ^ 2) ≤ 0)
    (hsep : ∀ i, |(Z.γ i).re - x₁| < g →
      Z.γ i = (x₁ : ℂ) + (δ : ℂ) * I ∨ Z.γ i = (x₁ : ℂ) + ((-δ : ℝ) : ℂ) * I)
    (hcm : TrudgianCount Z.γ (x₁ - t - Y) (x₁ - t + Y) D A) (hsm : SlabCount Z.γ (x₁ - t) Y N)
    (hcp : TrudgianCount Z.γ (x₁ + t - Y) (x₁ + t + Y) D A) (hsp : SlabCount Z.γ (x₁ + t) Y N)
    (hN : Summable (fun j : ℕ => N j * φ (Y + j)))
    (hfar : ∀ c i, kterm Z.γ S c i ≤ φ |(Z.γ i).re - c|) :
    max (k Z.γ S (x₁ - t)) (k Z.γ S (x₁ + t))
      ≤ 2 * Real.exp ((δ ^ 2 - t ^ 2) / S ^ 2) * Real.cos (2 * t * δ / S ^ 2)
        + (handPhiG φ Ifn D A (g - t) + handPhiG φ Ifn D A (g + t) + handTail φ Y N) := by
  obtain ⟨pm, pp⟩ := pair_sum Z.γ x₁ t δ S hS.ne' i₁ i₂ hne h₁ h₂
  have hnear : ∀ c, (c = x₁ - t ∨ c = x₁ + t) →
      ∀ i, i ∉ ({i₁, i₂} : Finset ι) → |(Z.γ i).re - x₁| < g → kterm Z.γ S c i ≤ 0 := by
    intro c hc i _ hg
    rw [copy_kterm Z x₁ t δ S c hS.ne' hc i (hsep i hg)]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hcos
  apply max_le
  · have := core Z φ Ifn hφ hφ0 hI0 hI x₁ g (x₁ - t) (g - t) (g + t) S Y D A N {i₁, i₂} hS
      (by linarith) (by linarith) hY hD hA hcm hsm hN (hnear _ (Or.inl rfl))
      (fun i _ => hfar _ i)
      (fun i hi hlt => by
        have h' := not_lt.mp hi
        rcases le_abs'.mp h' with h1 | h1 <;> linarith)
      (fun i hi hle => by
        have h' := not_lt.mp hi
        rcases le_abs'.mp h' with h1 | h1 <;> linarith)
    rw [pm] at this; exact this
  · have := core Z φ Ifn hφ hφ0 hI0 hI x₁ g (x₁ + t) (g + t) (g - t) S Y D A N {i₁, i₂} hS
      (by linarith) (by linarith) hY hD hA hcp hsp hN (hnear _ (Or.inr rfl))
      (fun i _ => hfar _ i)
      (fun i hi hlt => by
        have h' := not_lt.mp hi
        rcases le_abs'.mp h' with h1 | h1 <;> linarith)
      (fun i hi hle => by
        have h' := not_lt.mp hi
        rcases le_abs'.mp h' with h1 | h1 <;> linarith)
    rw [pp] at this; linarith

/-- **Hand Theorem, clause (a), with the paper's `Φ`: multiple zeros allowed when `cos 2θ ≤ 0`.**
Every zero of ordinate within `g` of `x₁` is a copy of `x₁ + iδ` or of `x₁ − iδ`, of any
multiplicity, and `cos 2θ ≤ 0`. -/
theorem clause_a_multiple [DecidableEq ι] (Z : Spectrum ι) (x₁ t δ S g Y D A : ℝ) (N : ℕ → ℝ)
    (i₁ i₂ : ι) (hne : i₁ ≠ i₂) (h₁ : Z.γ i₁ = (x₁ : ℂ) + (δ : ℂ) * I)
    (h₂ : Z.γ i₂ = (x₁ : ℂ) + ((-δ : ℝ) : ℂ) * I)
    (hS : 0 < S) (ht : 0 < t) (htg : t < g) (hY : 0 ≤ Y) (hD : 0 ≤ D) (hA : 0 ≤ A)
    (hcos : Real.cos (2 * t * δ / S ^ 2) ≤ 0)
    (hsep : ∀ i, |(Z.γ i).re - x₁| < g →
      Z.γ i = (x₁ : ℂ) + (δ : ℂ) * I ∨ Z.γ i = (x₁ : ℂ) + ((-δ : ℝ) : ℂ) * I)
    (hcm : TrudgianCount Z.γ (x₁ - t - Y) (x₁ - t + Y) D A) (hsm : SlabCount Z.γ (x₁ - t) Y N)
    (hcp : TrudgianCount Z.γ (x₁ + t - Y) (x₁ + t + Y) D A) (hsp : SlabCount Z.γ (x₁ + t) Y N)
    (hN : Summable (fun j : ℕ => N j * hcPhi S (Y + j))) :
    max (k Z.γ S (x₁ - t)) (k Z.γ S (x₁ + t))
      ≤ 2 * Real.exp ((δ ^ 2 - t ^ 2) / S ^ 2) * Real.cos (2 * t * δ / S ^ 2)
        + (handPhi S D A (g - t) + handPhi S D A (g + t) + handTail (hcPhi S) Y N) :=
  clause_a_weight_multiple Z (hcPhi S) (hcTail S) (hcPhi_anti S) (fun x _ => (hcPhi_pos S x).le)
    (fun x _ => hcTail_nonneg S x hS) (fun a b ha hab => hcTail_sub S a b hS ha hab)
    x₁ t δ S g Y D A N i₁ i₂ hne h₁ h₂ hS ht htg hY hD hA hcos hsep hcm hsm hcp hsp hN
    (fun c i => (le_abs_self _).trans (kterm_le_hcPhi Z S c hS.ne' i))


end Topimatic.HandClauses
