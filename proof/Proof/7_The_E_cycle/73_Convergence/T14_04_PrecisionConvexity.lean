/- Principal attachment: T14; location: Proof.
Used by the 33 anchors: none (outside the closure of the 33 anchors).
Role: support of T14, attached to its link of the schema path; not a proved step of the path. -/
import Proof.«1_Framework».T01_01_Foundation

/-! Convexity in the precision, on the whole spectrum. If all zeros lie on the line (`Pure`), the
two-width form is nonnegative: for widths `S₁`, `S₂` and centres `a`, `b`,
  `(e^{−(a−b)²/2(S₁²+S₂²)} · k_{S′}(m*))² ≤ k_{S₁}(a) · k_{S₂}(b)`,
`S′² = 2S₁²S₂²/(S₁² + S₂²)`, `m* = (a S₂² + b S₁²)/(S₁² + S₂²)`.
At the same centre: `k_{S′}(c)² ≤ k_{S₁}(c) k_{S₂}(c)`, i.e. midpoint convexity of
`τ ↦ log k_{1/√τ}(c)`, `τ = 1/S²`: `1/S′²` is the mean of `1/S₁²` and `1/S₂²`.
This is a consequence of purity. The converse is not claimed here. -/

noncomputable section

namespace Topimatic.PrecisionConvexity

variable {ι : Type*}

/-- On a zero on the line, the smoothed density term is a real Gaussian. -/
lemma kterm_of_pure (γ : ι → ℂ) (h : Pure γ) (S c : ℝ) (i : ι) :
    kterm γ S c i = Real.exp (-(((γ i).re - c) ^ 2) / S ^ 2) := by
  have hγ : γ i = ((γ i).re : ℂ) := by
    apply Complex.ext <;> simp [h i]
  have e : -((((γ i).re : ℂ) - c) ^ 2) / (S : ℂ) ^ 2
      = ((-(((γ i).re - c) ^ 2) / S ^ 2 : ℝ) : ℂ) := by
    push_cast; ring
  unfold kterm
  conv_lhs => rw [hγ]
  rw [e, ← Complex.ofReal_exp, Complex.ofReal_re]

/-- The real product at two widths. -/
lemma exp_mul_two_widths {S₁ S₂ S' : ℝ} (h₁ : S₁ ≠ 0) (h₂ : S₂ ≠ 0) (_h' : S' ≠ 0)
    (hS' : S' ^ 2 * (S₁ ^ 2 + S₂ ^ 2) = 2 * S₁ ^ 2 * S₂ ^ 2) (a b x : ℝ) :
    Real.exp (-((x - a) ^ 2) / (2 * S₁ ^ 2)) * Real.exp (-((x - b) ^ 2) / (2 * S₂ ^ 2))
      = Real.exp (-((a - b) ^ 2) / (2 * (S₁ ^ 2 + S₂ ^ 2)))
        * Real.exp (-((x - (a * S₂ ^ 2 + b * S₁ ^ 2) / (S₁ ^ 2 + S₂ ^ 2)) ^ 2) / S' ^ 2) := by
  have hsum : 0 < S₁ ^ 2 + S₂ ^ 2 := by positivity
  have hS'eq : S' ^ 2 = 2 * S₁ ^ 2 * S₂ ^ 2 / (S₁ ^ 2 + S₂ ^ 2) := by
    rw [eq_div_iff hsum.ne']; exact hS'
  rw [← Real.exp_add, ← Real.exp_add, hS'eq]
  congr 1
  field_simp
  ring

/-- **The two-width form is nonnegative under purity.** -/
theorem two_width_gram (Z : Spectrum ι) (h : Pure Z.γ) {S₁ S₂ S' : ℝ} (h₁ : S₁ ≠ 0) (h₂ : S₂ ≠ 0)
    (h' : S' ≠ 0) (hS' : S' ^ 2 * (S₁ ^ 2 + S₂ ^ 2) = 2 * S₁ ^ 2 * S₂ ^ 2) (a b : ℝ) :
    (Real.exp (-((a - b) ^ 2) / (2 * (S₁ ^ 2 + S₂ ^ 2)))
        * k Z.γ S' ((a * S₂ ^ 2 + b * S₁ ^ 2) / (S₁ ^ 2 + S₂ ^ 2))) ^ 2
      ≤ k Z.γ S₁ a * k Z.γ S₂ b := by
  set E : ℝ := Real.exp (-((a - b) ^ 2) / (2 * (S₁ ^ 2 + S₂ ^ 2))) with hE
  set m : ℝ := (a * S₂ ^ 2 + b * S₁ ^ 2) / (S₁ ^ 2 + S₂ ^ 2) with hm
  set α : ι → ℝ := fun i => Real.exp (-(((Z.γ i).re - a) ^ 2) / (2 * S₁ ^ 2)) with hα
  set β : ι → ℝ := fun i => Real.exp (-(((Z.γ i).re - b) ^ 2) / (2 * S₂ ^ 2)) with hβ
  have s1 := summable_kterm Z S₁ a h₁
  have s2 := summable_kterm Z S₂ b h₂
  have s' := summable_kterm Z S' m h'
  have hk1 : ∀ i, kterm Z.γ S₁ a i = α i ^ 2 := by
    intro i
    rw [kterm_of_pure Z.γ h]
    show _ = Real.exp (-(((Z.γ i).re - a) ^ 2) / (2 * S₁ ^ 2)) ^ 2
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  have hk2 : ∀ i, kterm Z.γ S₂ b i = β i ^ 2 := by
    intro i
    rw [kterm_of_pure Z.γ h]
    show _ = Real.exp (-(((Z.γ i).re - b) ^ 2) / (2 * S₂ ^ 2)) ^ 2
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  have hprod : ∀ i, α i * β i = E * kterm Z.γ S' m i := by
    intro i
    rw [kterm_of_pure Z.γ h, hα, hβ, hE, hm]
    exact exp_mul_two_widths h₁ h₂ h' hS' a b (Z.γ i).re
  -- the quadratic in t is nonnegative
  have hquad : ∀ t : ℝ,
      0 ≤ k Z.γ S₁ a * (t * t) + 2 * (E * k Z.γ S' m) * t + k Z.γ S₂ b := by
    intro t
    have hsum : Summable (fun i => t ^ 2 * kterm Z.γ S₁ a i + 2 * t * E * kterm Z.γ S' m i
        + kterm Z.γ S₂ b i) :=
      ((s1.mul_left (t ^ 2)).add (s'.mul_left (2 * t * E))).add s2
    have hval : ∑' i, (t ^ 2 * kterm Z.γ S₁ a i + 2 * t * E * kterm Z.γ S' m i
          + kterm Z.γ S₂ b i)
        = t ^ 2 * k Z.γ S₁ a + 2 * t * E * k Z.γ S' m + k Z.γ S₂ b := by
      rw [Summable.tsum_add ((s1.mul_left (t ^ 2)).add (s'.mul_left (2 * t * E))) s2,
        Summable.tsum_add (s1.mul_left (t ^ 2)) (s'.mul_left (2 * t * E)),
        tsum_mul_left, tsum_mul_left]
      rfl
    have hnn : 0 ≤ ∑' i, (t ^ 2 * kterm Z.γ S₁ a i + 2 * t * E * kterm Z.γ S' m i
        + kterm Z.γ S₂ b i) := by
      apply tsum_nonneg
      intro i
      have e : t ^ 2 * kterm Z.γ S₁ a i + 2 * t * E * kterm Z.γ S' m i + kterm Z.γ S₂ b i
          = (t * α i + β i) ^ 2 := by
        rw [hk1 i, hk2 i]
        have hp := hprod i
        linear_combination (-(2 * t)) * hp
      rw [e]
      exact sq_nonneg _
    rw [hval] at hnn
    linarith
  have hd := discrim_le_zero hquad
  unfold discrim at hd
  nlinarith

/-- **Convexity in the precision, at the same centre.** -/
theorem precision_midconvex (Z : Spectrum ι) (h : Pure Z.γ) {S₁ S₂ S' : ℝ} (h₁ : S₁ ≠ 0)
    (h₂ : S₂ ≠ 0) (h' : S' ≠ 0) (hS' : S' ^ 2 * (S₁ ^ 2 + S₂ ^ 2) = 2 * S₁ ^ 2 * S₂ ^ 2) (c : ℝ) :
    k Z.γ S' c ^ 2 ≤ k Z.γ S₁ c * k Z.γ S₂ c := by
  have hsum : 0 < S₁ ^ 2 + S₂ ^ 2 := by positivity
  have hg := two_width_gram Z h h₁ h₂ h' hS' c c
  have e1 : -((c - c) ^ 2) / (2 * (S₁ ^ 2 + S₂ ^ 2)) = 0 := by simp
  have e2 : (c * S₂ ^ 2 + c * S₁ ^ 2) / (S₁ ^ 2 + S₂ ^ 2) = c := by
    field_simp; ring
  rw [e1, Real.exp_zero, one_mul, e2] at hg
  exact hg

end Topimatic.PrecisionConvexity

