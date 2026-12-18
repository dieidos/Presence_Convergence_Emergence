/- Principal attachment: T16; location: Proof.
Used by the 33 anchors: none (outside the closure of the 33 anchors).
Role: support of T16, attached to its link of the schema path; not a proved step of the path. -/
import Proof.«2_Emergence».T16_04_StrictPropagation
import Proof.«9_Conclusion».A08_02_Signature

/-! Corollary H.n: positivity of the forms on `n` translates propagates to larger widths, for any
`Spectrum` (via Lemma H, `emergence_semigroup`). No hypothesis on the zeros. -/

open Topimatic

noncomputable section

namespace Topimatic.EmergenceCollective

variable {ι : Type*} {κ : Type*} [Fintype κ]

/-- The form on `n` translates of width `S`, with centres `c i` and coefficients `a i`, written
through the pair identity `K_S(a,b) = e^{-(a-b)²/4S²} k_S((a+b)/2)`. -/
def KForm (γ : ι → ℂ) (S : ℝ) (c a : κ → ℝ) : ℝ :=
  ∑ i, ∑ j, a i * a j *
    (Real.exp (-((c i - c j) ^ 2) / (4 * S ^ 2)) * k γ S ((c i + c j) / 2))

/-- The exponent identity, with `p = S₁²`, `q = S₂²`, `r = σ² = q - p`. -/
lemma exponent_identity (p q r ci cj y : ℝ) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hrel : r = q - p) :
    -((ci - cj) ^ 2) / (4 * q) + -((y + p / q * ((ci + cj) / 2) - (ci + cj) / 2) ^ 2) / r
      = -(y ^ 2) / r + (y * ci / q - r * ci ^ 2 / (2 * q ^ 2))
        + (y * cj / q - r * cj ^ 2 / (2 * q ^ 2))
        + -((p / q * ci + y - (p / q * cj + y)) ^ 2) / (4 * p) := by
  have hqp : q - p ≠ 0 := by rw [← hrel]; exact hr.ne'
  subst hrel
  field_simp
  ring

/-- **Corollary H.n.** If every form on `n` translates is nonnegative at width `S₁`, it is
nonnegative at every width `S₂ > S₁`. -/
theorem KForm_upward (Z : Spectrum ι) (S₁ S₂ : ℝ) (h₁ : 0 < S₁) (h₁₂ : S₁ < S₂)
    (hpos : ∀ c a : κ → ℝ, Function.Injective c → 0 ≤ KForm Z.γ S₁ c a) :
    ∀ c a : κ → ℝ, Function.Injective c → 0 ≤ KForm Z.γ S₂ c a := by
  intro c a hc
  have h₂ : 0 < S₂ := h₁.trans h₁₂
  have hσsq : 0 < S₂ ^ 2 - S₁ ^ 2 := by nlinarith
  set σ : ℝ := Real.sqrt (S₂ ^ 2 - S₁ ^ 2) with hσdef
  have hσ : 0 < σ := Real.sqrt_pos.mpr hσsq
  have hσ2 : σ ^ 2 = S₂ ^ 2 - S₁ ^ 2 := Real.sq_sqrt hσsq.le
  have hS₂ : Real.sqrt (S₁ ^ 2 + σ ^ 2) = S₂ := by
    rw [hσ2, add_sub_cancel, Real.sqrt_sq h₂.le]
  set Cst : ℝ := S₂ / (Real.sqrt Real.pi * S₁ * σ) with hCst
  have hC : 0 < Cst := by positivity
  set lam : ℝ := S₁ ^ 2 / S₂ ^ 2 with hlam
  -- Lemma H, then a shift of the integration variable
  have hk : ∀ m : ℝ, k Z.γ S₂ m
      = Cst * ∫ y : ℝ, k Z.γ S₁ (y + lam * m)
          * Real.exp (-((y + lam * m - m) ^ 2) / σ ^ 2) := by
    intro m
    have h := emergence_semigroup Z S₁ σ m h₁ hσ
    rw [hS₂] at h
    rw [h]
    congr 1
    exact (MeasureTheory.integral_add_right_eq_self
      (fun x : ℝ => k Z.γ S₁ x * Real.exp (-((x - m) ^ 2) / σ ^ 2)) (lam * m)).symm
  have hbase : ∀ m : ℝ, MeasureTheory.Integrable (fun y : ℝ => k Z.γ S₁ (y + lam * m)
      * Real.exp (-((y + lam * m - m) ^ 2) / σ ^ 2)) := fun m =>
    (EmergenceStrict.integrable_k_gauss Z S₁ σ m h₁ hσ).comp_add_right (lam * m)
  -- the (i, j) term under the integral
  set T : κ → κ → ℝ → ℝ := fun i j y =>
    a i * a j * Real.exp (-((c i - c j) ^ 2) / (4 * S₂ ^ 2))
      * (k Z.γ S₁ (y + lam * ((c i + c j) / 2))
          * Real.exp (-((y + lam * ((c i + c j) / 2) - (c i + c j) / 2) ^ 2) / σ ^ 2)) with hT
  have hTint : ∀ i j, MeasureTheory.Integrable (T i j) := fun i j =>
    (hbase ((c i + c j) / 2)).const_mul _
  have hterm : ∀ i j, a i * a j *
      (Real.exp (-((c i - c j) ^ 2) / (4 * S₂ ^ 2)) * k Z.γ S₂ ((c i + c j) / 2))
      = Cst * ∫ y : ℝ, T i j y := by
    intro i j
    rw [hk, hT]
    simp only
    rw [MeasureTheory.integral_const_mul]
    ring
  have hswap : ∫ y : ℝ, ∑ i, ∑ j, T i j y = ∑ i, ∑ j, ∫ y : ℝ, T i j y := by
    rw [MeasureTheory.integral_finset_sum _
      (fun i _ => MeasureTheory.integrable_finset_sum _ (fun j _ => hTint i j))]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [MeasureTheory.integral_finset_sum _ (fun j _ => hTint i j)]
  have hform : KForm Z.γ S₂ c a = Cst * ∫ y : ℝ, ∑ i, ∑ j, T i j y := by
    unfold KForm
    rw [hswap, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => hterm i j)
  rw [hform]
  refine mul_nonneg hC.le (MeasureTheory.integral_nonneg (fun y => ?_))
  -- under the integral: a form on n translates of width S₁, up to a positive factor
  have hpt : ∑ i, ∑ j, T i j y
      = Real.exp (-(y ^ 2) / σ ^ 2) * KForm Z.γ S₁ (fun i => lam * c i + y)
          (fun i => a i * Real.exp (y * c i / S₂ ^ 2 - σ ^ 2 * c i ^ 2 / (2 * (S₂ ^ 2) ^ 2))) := by
    unfold KForm
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have harg : (lam * c i + y + (lam * c j + y)) / 2 = y + lam * ((c i + c j) / 2) := by ring
    have hexp : Real.exp (-((c i - c j) ^ 2) / (4 * S₂ ^ 2))
          * Real.exp (-((y + lam * ((c i + c j) / 2) - (c i + c j) / 2) ^ 2) / σ ^ 2)
        = Real.exp (-(y ^ 2) / σ ^ 2)
          * Real.exp (y * c i / S₂ ^ 2 - σ ^ 2 * c i ^ 2 / (2 * (S₂ ^ 2) ^ 2))
          * Real.exp (y * c j / S₂ ^ 2 - σ ^ 2 * c j ^ 2 / (2 * (S₂ ^ 2) ^ 2))
          * Real.exp (-((lam * c i + y - (lam * c j + y)) ^ 2) / (4 * S₁ ^ 2)) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      exact exponent_identity (S₁ ^ 2) (S₂ ^ 2) (σ ^ 2) (c i) (c j) y (by positivity) (by positivity)
        (by positivity) hσ2
    rw [hT]
    simp only
    rw [harg]
    linear_combination (a i * a j * k Z.γ S₁ (y + lam * ((c i + c j) / 2))) * hexp
  rw [hpt]
  have hlam0 : lam ≠ 0 := by positivity
  refine mul_nonneg (Real.exp_pos _).le (hpos _ _ (fun i j h => hc ?_))
  have h' : lam * c i = lam * c j := by simpa using h
  exact mul_left_cancel₀ hlam0 h'




end Topimatic.EmergenceCollective

