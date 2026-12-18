/- Principal attachment: T16; location: Proof.
Used by the 33 anchors: none (outside the closure of the 33 anchors).
Role: support of T16, attached to its link of the schema path; not a proved step of the path. -/
import Proof.«8_AF».AF_12_Loop4816
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_20_CentreConvexity
import Proof.«2_Emergence».T16_17_CollectiveUpward

/-! The tension threshold `Λ_T` and zero tension.

The hand is tense at width `S` when, at every centre `m` and every step `h`,
  `(e^{−h²/S²} k_S(m))² ≤ k_S(m+h) · k_S(m−h)`.
This is the centre convexity of `Proof/7_The_E_cycle/72_Alicias_Hand/T15_20_CentreConvexity.lean`, read at a single width; it is the
definition of "the tense hand". `Λ_T` is the infimum
of the widths where the hand is tense; it is the threshold `Λ₂` of corollary 8.7.c.

Proved here, for every `Spectrum`:
* the hand tense at a width gives `k_S ≥ 0` at that width (`k_nonneg_of_taut`);
* the hand tense at a width is positivity of the two-translate form (`taut_iff_two`);
* tension goes up: tense at `S₁`, the hand is tense at every larger width (`taut_upward`);
* if a tense width exists: `Λ_R ≤ Λ_T`, the hand is tense at every width above `Λ_T`, and
  `Λ_T = 0 ⇔ RH` (`lambdaR_le_lambdaT`, `taut_of_lambdaT_lt`, `lambdaT_eq_zero_iff_RH`).

Not proved: that a tense width exists for ζ, nor that `Λ_T = 0`. Existence is the named
hypothesis `hne`; the certificate of `T16_35_LambdaTwo` would give it at `217/256`, under its own
hypotheses. -/

noncomputable section

open Topimatic

namespace Topimatic.ZeroTension

variable {ι : Type*}

/-! ## The hand tense at one width -/

/-- The hand is tense at width `S`: the two-term minor is nonnegative at every centre and every
step. -/
def Taut (Z : Spectrum ι) (S : ℝ) : Prop :=
  ∀ m h : ℝ,
    (Real.exp (-(h ^ 2) / S ^ 2) * k Z.γ S m) ^ 2 ≤ k Z.γ S (m + h) * k Z.γ S (m - h)


/-- **At a single width**, the tense hand gives nonnegativity of every translate. -/
theorem k_nonneg_of_taut (Z : Spectrum ι) {S : ℝ} (hS : 0 < S) (ht : Taut Z S) (c : ℝ) :
    0 ≤ k Z.γ S c := by
  obtain ⟨c₀, h₀⟩ := (AlmostAllAlign.k_pos_eventually Z (HandChain.explicitFormula_all Z)
    (κ := 1) le_rfl hS).exists
  have key := ht ((c + c₀) / 2) ((c - c₀) / 2)
  rw [show (c + c₀) / 2 + (c - c₀) / 2 = c by ring,
    show (c + c₀) / 2 - (c - c₀) / 2 = c₀ by ring] at key
  have h0 : 0 ≤ k Z.γ S c * k Z.γ S c₀ := (sq_nonneg _).trans key
  exact nonneg_of_mul_nonneg_left h0 h₀

/-! ## The two-translate form -/

/-- A quadratic form in two variables with nonnegative diagonal and nonnegative minor. -/
lemma quad_nonneg {a b c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hb : b ^ 2 ≤ a * c) (x y : ℝ) :
    0 ≤ a * x ^ 2 + c * y ^ 2 + 2 * b * x * y := by
  rcases eq_or_lt_of_le ha with ha0 | ha'
  · have hb0 : b = 0 := by
      have : b ^ 2 ≤ 0 := by rw [← ha0, zero_mul] at hb; exact hb
      nlinarith [sq_nonneg b]
    rw [← ha0, hb0]
    nlinarith [mul_nonneg hc (sq_nonneg y)]
  · have h : 0 ≤ a * (a * x ^ 2 + c * y ^ 2 + 2 * b * x * y) := by
      nlinarith [sq_nonneg (a * x + b * y), mul_nonneg (sub_nonneg.mpr hb) (sq_nonneg y)]
    exact nonneg_of_mul_nonneg_right h ha'

/-- The form `KForm` at two centres, expanded. -/
lemma KForm_two (γ : ι → ℂ) (S : ℝ) (c a : Fin 2 → ℝ) :
    EmergenceCollective.KForm γ S c a
      = k γ S (c 0) * a 0 ^ 2 + k γ S (c 1) * a 1 ^ 2
        + 2 * (Real.exp (-((c 0 - c 1) ^ 2) / (4 * S ^ 2)) * k γ S ((c 0 + c 1) / 2))
          * a 0 * a 1 := by
  unfold EmergenceCollective.KForm
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  have d0 : Real.exp (-((c 0 - c 0) ^ 2) / (4 * S ^ 2)) = 1 := by simp
  have d1 : Real.exp (-((c 1 - c 1) ^ 2) / (4 * S ^ 2)) = 1 := by simp
  have m0 : (c 0 + c 0) / 2 = c 0 := by ring
  have m1 : (c 1 + c 1) / 2 = c 1 := by ring
  have e1 : (c 1 - c 0) ^ 2 = (c 0 - c 1) ^ 2 := by ring
  have e2 : (c 1 + c 0) / 2 = (c 0 + c 1) / 2 := by ring
  rw [d0, d1, m0, m1, e1, e2]
  ring

/-- The hand tense at width `S` makes every two-translate form nonnegative, whatever the two
centres and the two coefficients. -/
theorem two_of_taut (Z : Spectrum ι) {S : ℝ} (hS : 0 < S) (ht : Taut Z S)
    (c a : Fin 2 → ℝ) : 0 ≤ EmergenceCollective.KForm Z.γ S c a := by
  rw [KForm_two]
  have key := ht ((c 0 + c 1) / 2) ((c 0 - c 1) / 2)
  rw [show (c 0 + c 1) / 2 + (c 0 - c 1) / 2 = c 0 by ring,
    show (c 0 + c 1) / 2 - (c 0 - c 1) / 2 = c 1 by ring] at key
  have hS2 : (0 : ℝ) < S ^ 2 := by positivity
  have e : -(((c 0 - c 1) / 2) ^ 2) / S ^ 2 = -((c 0 - c 1) ^ 2) / (4 * S ^ 2) := by
    rw [div_eq_div_iff hS2.ne' (by positivity)]
    ring
  rw [e] at key
  exact quad_nonneg (k_nonneg_of_taut Z hS ht _) (k_nonneg_of_taut Z hS ht _) key _ _

/-- Conversely, if every two-translate form with distinct centres is nonnegative at width `S`,
the hand is tense there. -/
theorem taut_of_two (Z : Spectrum ι) {S : ℝ} (hS : 0 < S)
    (h2 : ∀ c a : Fin 2 → ℝ, Function.Injective c → 0 ≤ EmergenceCollective.KForm Z.γ S c a) :
    Taut Z S := by
  intro m h
  rcases eq_or_ne h 0 with rfl | hh
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
      Real.exp_zero, one_mul, add_zero, sub_zero]
    exact le_of_eq (sq (k Z.γ S m))
  · have hinj : Function.Injective (![m + h, m - h] : Fin 2 → ℝ) := by
      intro i j hij
      fin_cases i <;> fin_cases j
      · rfl
      · exfalso
        change m + h = m - h at hij
        exact hh (by linarith)
      · exfalso
        change m - h = m + h at hij
        exact hh (by linarith)
      · rfl
    have hS2 : (0 : ℝ) < S ^ 2 := by positivity
    have e : -((m + h - (m - h)) ^ 2) / (4 * S ^ 2) = -(h ^ 2) / S ^ 2 := by
      rw [div_eq_div_iff (by positivity) hS2.ne']
      ring
    have em : (m + h + (m - h)) / 2 = m := by ring
    have hq : ∀ t : ℝ, 0 ≤ k Z.γ S (m + h) * (t * t)
        + (2 * (Real.exp (-(h ^ 2) / S ^ 2) * k Z.γ S m)) * t + k Z.γ S (m - h) := by
      intro t
      have hk := h2 ![m + h, m - h] ![t, 1] hinj
      have hK : EmergenceCollective.KForm Z.γ S ![m + h, m - h] ![t, 1]
          = k Z.γ S (m + h) * t ^ 2 + k Z.γ S (m - h) * (1 : ℝ) ^ 2
            + 2 * (Real.exp (-((m + h - (m - h)) ^ 2) / (4 * S ^ 2))
              * k Z.γ S ((m + h + (m - h)) / 2)) * t * 1 :=
        KForm_two Z.γ S ![m + h, m - h] ![t, 1]
      rw [hK, e, em] at hk
      nlinarith [hk]
    have hd := discrim_le_zero hq
    unfold discrim at hd
    nlinarith [hd]

/-- **The hand tense at a width is positivity of the two-translate form.** -/
theorem taut_iff_two (Z : Spectrum ι) {S : ℝ} (hS : 0 < S) :
    Taut Z S ↔ ∀ c a : Fin 2 → ℝ, 0 ≤ EmergenceCollective.KForm Z.γ S c a :=
  ⟨two_of_taut Z hS, fun h => taut_of_two Z hS fun c a _ => h c a⟩

/-- **Tension goes up.** Tense at width `S₁`, the hand is tense at every width `S₂ > S₁`. -/
theorem taut_upward (Z : Spectrum ι) {S₁ S₂ : ℝ} (h₁ : 0 < S₁) (h₁₂ : S₁ < S₂)
    (ht : Taut Z S₁) : Taut Z S₂ :=
  taut_of_two Z (h₁.trans h₁₂)
    (EmergenceCollective.KForm_upward Z S₁ S₂ h₁ h₁₂ fun c a _ => two_of_taut Z h₁ ht c a)

/-! ## The tension threshold -/

/-- **The tension threshold `Λ_T`**: the infimum of the widths where the hand is tense. In Lean
`sInf ∅ = 0`, so the value is meaningful only if a tense width exists. -/
def LambdaT (Z : Spectrum ι) : ℝ := sInf {S : ℝ | 0 < S ∧ Taut Z S}

theorem lambdaT_nonneg (Z : Spectrum ι) : 0 ≤ LambdaT Z :=
  Real.sInf_nonneg fun _ hx => hx.1.le


/-- **`Λ_R ≤ Λ_T`** as soon as a tense width exists: tension costs at least as much as positivity
of one translate. -/
theorem lambdaR_le_lambdaT (Z : Spectrum ι)
    (hne : ({S : ℝ | 0 < S ∧ Taut Z S}).Nonempty) : LambdaR Z.γ ≤ LambdaT Z :=
  csInf_le_csInf ⟨0, fun _ hx => hx.1.le⟩ hne
    fun _ hx => ⟨hx.1, k_nonneg_of_taut Z hx.1 hx.2⟩

/-- **Above the threshold, the hand is tense.** The tense widths form an upward interval. -/
theorem taut_of_lambdaT_lt (Z : Spectrum ι)
    (hne : ({S : ℝ | 0 < S ∧ Taut Z S}).Nonempty) {S : ℝ} (hS : LambdaT Z < S) :
    Taut Z S := by
  obtain ⟨a, ha, haS⟩ := exists_lt_of_csInf_lt hne hS
  exact taut_upward Z ha.1 haS ha.2

/-- **Zero tension.** As soon as a tense width exists, `Λ_T = 0` is equivalent to RH. Neither side
is proved. -/
theorem lambdaT_eq_zero_iff_RH (Z : Spectrum ι)
    (hne : ({S : ℝ | 0 < S ∧ Taut Z S}).Nonempty) :
    LambdaT Z = 0 ↔ RiemannHypothesis := by
  rw [CentreConvexity.rh_iff_centreConvex Z]
  constructor
  · intro h S hS
    exact taut_of_lambdaT_lt Z hne (by rw [h]; exact hS)
  · intro h
    apply le_antisymm
    · refine le_of_forall_pos_le_add fun ε hε => ?_
      have : LambdaT Z ≤ ε := csInf_le ⟨0, fun _ hx => hx.1.le⟩ ⟨hε, h ε hε⟩
      linarith
    · exact lambdaT_nonneg Z



/-! ## Link with the two-translate form of `T16_35_LambdaTwo`

The hypothesis `H` below is, word for word, `0 ≤ LambdaTwo.kform Z S m h x y` for `h > 0`. This
file does not import `LambdaTwo`: the link is made by supplying `H`. -/

/-- **From the two-translate form to the tense hand.** If the two-translate form with centres
`m ± h` is nonnegative for every `h > 0` and all coefficients, the hand is tense at that width. -/
theorem taut_of_kform (Z : Spectrum ι) {S : ℝ}
    (H : ∀ m h : ℝ, 0 < h → ∀ x y : ℝ,
      0 ≤ x ^ 2 * k Z.γ S (m + h) + y ^ 2 * k Z.γ S (m - h)
        + 2 * x * y * Real.exp (-(h ^ 2 / S ^ 2)) * k Z.γ S m) :
    Taut Z S := by
  have pos : ∀ m h : ℝ, 0 < h →
      (Real.exp (-(h ^ 2) / S ^ 2) * k Z.γ S m) ^ 2 ≤ k Z.γ S (m + h) * k Z.γ S (m - h) := by
    intro m h hh
    rw [neg_div]
    have hq : ∀ t : ℝ, 0 ≤ k Z.γ S (m + h) * (t * t)
        + (2 * (Real.exp (-(h ^ 2 / S ^ 2)) * k Z.γ S m)) * t + k Z.γ S (m - h) := by
      intro t
      have h1 := H m h hh t 1
      nlinarith [h1]
    have hd := discrim_le_zero hq
    unfold discrim at hd
    nlinarith [hd]
  intro m h
  rcases lt_trichotomy h 0 with hneg | rfl | hpos
  · have h1 := pos m (-h) (by linarith)
    rw [neg_sq, show m + -h = m - h by ring, show m - -h = m + h by ring] at h1
    rw [mul_comm (k Z.γ S (m + h))]
    exact h1
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
      Real.exp_zero, one_mul, add_zero, sub_zero]
    exact le_of_eq (sq (k Z.γ S m))
  · exact pos m h hpos

/-- **The threshold below a tense width.** If the two-translate form is nonnegative at width `S`,
then a tense width exists and `Λ_R ≤ Λ_T ≤ S`. -/
theorem lambdaT_le_of_kform (Z : Spectrum ι) {S : ℝ} (hS : 0 < S)
    (H : ∀ m h : ℝ, 0 < h → ∀ x y : ℝ,
      0 ≤ x ^ 2 * k Z.γ S (m + h) + y ^ 2 * k Z.γ S (m - h)
        + 2 * x * y * Real.exp (-(h ^ 2 / S ^ 2)) * k Z.γ S m) :
    ({S : ℝ | 0 < S ∧ Taut Z S}).Nonempty ∧ LambdaR Z.γ ≤ LambdaT Z ∧ LambdaT Z ≤ S := by
  have ht : Taut Z S := taut_of_kform Z H
  have hne : ({S : ℝ | 0 < S ∧ Taut Z S}).Nonempty := ⟨S, hS, ht⟩
  exact ⟨hne, lambdaR_le_lambdaT Z hne, csInf_le ⟨0, fun _ hx => hx.1.le⟩ ⟨hS, ht⟩⟩


end Topimatic.ZeroTension

