/- Principal attachment: T16; location: Proof.
Used by the 33 anchors: none (outside the closure of the 33 anchors).
Role: support of T16, attached to its link of the schema path; not a proved step of the path. -/
import Proof.«2_Emergence».T16_34_LowRangeAssembly
import Proof.«2_Emergence».T16_03_CertifiedBounds

/-! The two-translate theorem, assembled: one statement, four regimes, numerical hypotheses.

For two centres `m ± h` and two real coefficients, the Weil form equals
  `kform = x² k(m+h) + y² k(m−h) + 2xy e^{−h²/S²} k(m)`.
It is nonnegative in each of the following regimes:
  * `High`     : high range, positive `TwoTranslates` margin;
  * `LowFar`   : low range, two verified zeros each read by its own centre, far zeros controlled;
  * `LowNear`  : low range, close centres (`h ≤ S`);
  * `Straddle` : straddling centres, nearly orthogonal, positive minor.
`Certificate Z S H` says that every pair of centres falls into one of the four.

The certificate is a hypothesis: its four fields are numerical inequalities, computed by the
engine, outside this project, and, for the high range,
certified with ball arithmetic. This file does not prove them. -/

noncomputable section

open Matrix Classical Complex

namespace Topimatic.LambdaTwo

open RigidityFull EmergenceReturn OrderTwo LowRangeAssembly

variable {ι : Type*}

/-- The two-translate form, read through the smoothed density `k`. -/
def kform (Z : Spectrum ι) (S m h x y : ℝ) : ℝ :=
  x ^ 2 * k Z.γ S (m + h) + y ^ 2 * k Z.γ S (m - h)
    + 2 * x * y * Real.exp (-(h ^ 2 / S ^ 2)) * k Z.γ S m

/-- The geometric norm. -/
def Nf (S h x y : ℝ) : ℝ := x ^ 2 + y ^ 2 + 2 * x * y * Real.exp (-(h ^ 2 / S ^ 2))

lemma Nf_nonneg (S h x y : ℝ) (hS : 0 < S) : 0 ≤ Nf S h x y := by
  have hE1 : Real.exp (-(h ^ 2 / S ^ 2)) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    have : 0 ≤ h ^ 2 / S ^ 2 := by positivity
    linarith
  exact SmoothForm.norm_nonneg' x y _ (Real.exp_pos _).le hE1

/-- The two expressions of the form agree. -/
theorem quad_eq_kform (Z : Spectrum ι) {S h : ℝ} (hS : 0 < S) (hh : 0 < h) (m x y : ℝ) :
    quad (Wm Z S ![m + h, m - h]) ![x, y] = kform Z S m h x y := by
  have hne : m + h ≠ m - h := by intro e; linarith
  have hfun : Gv S ![m + h, m - h] ![x, y]
      = transl S {m + h, m - h} (fun c => if c = m + h then x else y) := by
    funext z
    rw [Gv_two]
    unfold transl
    rw [Finset.sum_pair hne]
    simp [hne.symm]
  rw [quad_Wm Z S hS, hfun, Q_pair Z hS hne x y]
  have e1 : -((m + h - (m - h)) ^ 2) / (4 * S ^ 2) = -(h ^ 2 / S ^ 2) := by
    field_simp; ring
  have e2 : (m + h + (m - h)) / 2 = m := by ring
  rw [e1, e2]
  rfl

/-- The weight of the zeros beyond `H`. -/
def farSum (Z : Spectrum ι) (S H m h x y : ℝ) : ℝ :=
  2 * ∑' i, (if |(Z.γ i).re| ≤ H then 0 else (Gv S ![m + h, m - h] ![x, y] (Z.γ i)).im ^ 2)

/-- High range. -/
def High (S m h : ℝ) : Prop :=
  ∃ κ F : ℝ, 0 < κ ∧ 0 < m - h - κ * S ∧ F ≤ archTerm S (m - h) ∧ F ≤ archTerm S m
    ∧ 0 ≤ TwoTranslates.margin S κ (m - h) F

/-- Low range, each zero read by its own centre. -/
def LowFar (Z : Spectrum ι) (S H m h : ℝ) : Prop :=
  ∃ (i₁ i₂ : ι) (γ₁ γ₂ ε : ℝ), i₁ ≠ i₂ ∧ Z.γ i₁ = (γ₁ : ℂ) ∧ Z.γ i₂ = (γ₂ : ℂ)
    ∧ ε ≤ (Real.exp (-((γ₁ - (m - h)) ^ 2) / (2 * S ^ 2))
            * Real.exp (-((γ₂ - (m + h)) ^ 2) / (2 * S ^ 2))
            * (1 - Real.exp (-(2 * h * (γ₂ - γ₁) / S ^ 2)))) ^ 2 / 8
    ∧ ∀ x y : ℝ, farSum Z S H m h x y ≤ ε * Nf S h x y

/-- Low range, close centres. -/
def LowNear (Z : Spectrum ι) (S H m h : ℝ) : Prop :=
  h ≤ S ∧ ∃ (i₁ i₂ : ι) (γ₁ γ₂ ε : ℝ), i₁ ≠ i₂ ∧ Z.γ i₁ = (γ₁ : ℂ) ∧ Z.γ i₂ = (γ₂ : ℂ)
    ∧ ε ≤ Real.exp (-(h ^ 2 / S ^ 2))
            * (Real.exp (-((γ₁ - m) ^ 2) / S ^ 2) * Real.exp (-((γ₂ - m) ^ 2) / S ^ 2))
            * ((γ₂ - γ₁) ^ 2 / S ^ 2) / (2 + ((γ₁ - m) ^ 2 + (γ₂ - m) ^ 2) / S ^ 2)
    ∧ ∀ x y : ℝ, farSum Z S H m h x y ≤ ε * Nf S h x y

/-- Straddling centres. -/
def Straddle (Z : Spectrum ι) (S m h : ℝ) : Prop :=
  0 ≤ k Z.γ S (m + h) ∧ 0 ≤ k Z.γ S (m - h)
    ∧ (Real.exp (-(h ^ 2 / S ^ 2)) * k Z.γ S m) ^ 2 ≤ k Z.γ S (m + h) * k Z.γ S (m - h)

theorem kform_nonneg_high (Z : Spectrum ι) (hEF : ExplicitFormula Z) {S m h : ℝ} (hS : 0 < S)
    (hh : 0 < h) (H : High S m h) (x y : ℝ) : 0 ≤ kform Z S m h x y := by
  obtain ⟨κ, F, hκ, hx, hFb, hFm, hmargin⟩ := H
  have h1 := TwoTranslates.two_translates_margin Z hEF hS hh hκ hx x y F hFb hFm
  exact (mul_nonneg hmargin (Nf_nonneg S h x y hS)).trans h1

theorem kform_nonneg_low_far (Z : Spectrum ι) {S H m h : ℝ} (hPT : PlattTrudgian Z H)
    (hS : 0 < S) (hh : 0 < h) (L : LowFar Z S H m h) (x y : ℝ) : 0 ≤ kform Z S m h x y := by
  obtain ⟨i₁, i₂, γ₁, γ₂, ε, hne, hγ₁, hγ₂, hε, hfar⟩ := L
  have := low_range_two Z hPT hS m h x y i₁ i₂ hne γ₁ γ₂ hγ₁ hγ₂ (hfar x y)
  rw [quad_eq_kform Z hS hh] at this
  exact nonneg_of_margin this hε (Nf_nonneg S h x y hS)

theorem kform_nonneg_low_near (Z : Spectrum ι) {S H m h : ℝ} (hPT : PlattTrudgian Z H)
    (hS : 0 < S) (hh : 0 < h) (L : LowNear Z S H m h) (x y : ℝ) : 0 ≤ kform Z S m h x y := by
  obtain ⟨hhS, i₁, i₂, γ₁, γ₂, ε, hne, hγ₁, hγ₂, hε, hfar⟩ := L
  have := low_range_two_near Z hPT hS hh hhS m x y i₁ i₂ hne γ₁ γ₂ hγ₁ hγ₂ (hfar x y)
  rw [quad_eq_kform Z hS hh] at this
  exact nonneg_of_margin this hε (Nf_nonneg S h x y hS)

theorem kform_nonneg_straddle (Z : Spectrum ι) {S m h : ℝ} (T : Straddle Z S m h) (x y : ℝ) :
    0 ≤ kform Z S m h x y := by
  obtain ⟨ha, hb, hc⟩ := T
  have := pair_form_nonneg ha hb hc x y
  unfold kform
  linarith


/-- **The straddling regime from three bounds.** A lower bound on `k` at each centre, an upper
bound at the midpoint, and a numerical inequality between them. -/
theorem straddle_of_bounds (Z : Spectrum ι) {S m h κa κb K : ℝ} (hκa : 0 ≤ κa) (hκb : 0 ≤ κb)
    (ha : κa ≤ k Z.γ S (m + h)) (hb : κb ≤ k Z.γ S (m - h)) (hK : |k Z.γ S m| ≤ K)
    (hnum : (Real.exp (-(h ^ 2 / S ^ 2)) * K) ^ 2 ≤ κa * κb) : Straddle Z S m h := by
  refine ⟨hκa.trans ha, hκb.trans hb, ?_⟩
  have hE : 0 ≤ Real.exp (-(h ^ 2 / S ^ 2)) := (Real.exp_pos _).le
  have h1 : (Real.exp (-(h ^ 2 / S ^ 2)) * k Z.γ S m) ^ 2
      ≤ (Real.exp (-(h ^ 2 / S ^ 2)) * K) ^ 2 := by
    rw [mul_pow, mul_pow]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rw [← sq_abs (k Z.γ S m)]
    exact pow_le_pow_left₀ (abs_nonneg _) hK 2
  exact h1.trans (hnum.trans (mul_le_mul ha hb hκb (hκa.trans ha)))

/-- **Parity.** Reversing the midpoint swaps the two coefficients. -/
theorem kform_neg (Z : Spectrum ι) (hEF : ExplicitFormula Z) {S : ℝ} (hS : 0 < S) (m h x y : ℝ) :
    kform Z S (-m) h x y = kform Z S m h y x := by
  unfold kform
  have e1 : -m + h = -(m - h) := by ring
  have e2 : -m - h = -(m + h) := by ring
  rw [e1, e2, EmergenceBound.k_even Z hEF hS (m - h), EmergenceBound.k_even Z hEF hS (m + h), EmergenceBound.k_even Z hEF hS m]
  ring

/-- **A certificate on nonnegative midpoints suffices.** -/
theorem two_translates_of_half_certificate (Z : Spectrum ι) (hEF : ExplicitFormula Z) {S H : ℝ}
    (hPT : PlattTrudgian Z H) (hS : 0 < S)
    (C : ∀ m h : ℝ, 0 ≤ m → 0 < h →
      High S m h ∨ LowFar Z S H m h ∨ LowNear Z S H m h ∨ Straddle Z S m h)
    (m h x y : ℝ) (hh : 0 < h) : 0 ≤ kform Z S m h x y := by
  have pos : ∀ m' : ℝ, 0 ≤ m' → ∀ x' y' : ℝ, 0 ≤ kform Z S m' h x' y' := by
    intro m' hm' x' y'
    rcases C m' h hm' hh with c | c | c | c
    · exact kform_nonneg_high Z hEF hS hh c x' y'
    · exact kform_nonneg_low_far Z hPT hS hh c x' y'
    · exact kform_nonneg_low_near Z hPT hS hh c x' y'
    · exact kform_nonneg_straddle Z c x' y'
  rcases le_total 0 m with hm | hm
  · exact pos m hm x y
  · have := pos (-m) (by linarith) y x
    rwa [kform_neg Z hEF hS] at this

end Topimatic.LambdaTwo

