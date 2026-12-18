/- Principal attachment: T16; location: Proof.
Used by the 33 anchors: none (outside the closure of the 33 anchors).
Role: support of T16, attached to its link of the schema path; not a proved step of the path. -/
import Proof.«9_Conclusion».A08_02_Signature
import Proof.«5_The_P_cycle».«51_Barrier_for_upper_bounds».T04_01_PropositionN

/-! Second order on the prime side: the log²-weighted sum, and the bound on the two-translate form. -/

open Topimatic

noncomputable section

namespace Topimatic.OrderTwo

variable {ι : Type*}

/-! ## The two-term window constant -/

/-- `E t ≤ 1 - E` for `E = e^{-t}`. -/
lemma exp_neg_mul_le (t : ℝ) : Real.exp (-t) * t ≤ 1 - Real.exp (-t) := by
  have h1 : t + 1 ≤ Real.exp t := Real.add_one_le_exp t
  have h2 : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
  have hE : 0 < Real.exp (-t) := Real.exp_pos _
  nlinarith [mul_le_mul_of_nonneg_left h1 hE.le]

lemma phase_sq_le (x y E c s cv sv : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (hv : cv ^ 2 + sv ^ 2 = 1)
    (hE0 : 0 ≤ E) (hE1 : E ≤ 1) :
    (x ^ 2 * (c * cv - s * sv) + y ^ 2 * (c * cv + s * sv) + 2 * x * y * E * c) ^ 2
      ≤ (x ^ 2 + y ^ 2 + 2 * x * y * E * cv) ^ 2 := by
  set A : ℝ := (x ^ 2 + y ^ 2) * cv + 2 * x * y * E with hA
  set B : ℝ := (x ^ 2 - y ^ 2) * sv with hB
  have e0 : x ^ 2 * (c * cv - s * sv) + y ^ 2 * (c * cv + s * sv) + 2 * x * y * E * c
      = c * A - s * B := by rw [hA, hB]; ring
  have h1 : (c * A - s * B) ^ 2 + (s * A + c * B) ^ 2 = A ^ 2 + B ^ 2 := by
    linear_combination (A ^ 2 + B ^ 2) * hcs
  have h2 : A ^ 2 + B ^ 2
      = (x ^ 2 + y ^ 2 + 2 * x * y * E * cv) ^ 2 - 4 * x ^ 2 * y ^ 2 * sv ^ 2 * (1 - E ^ 2) := by
    rw [hA, hB]
    linear_combination ((x ^ 2 + y ^ 2) ^ 2 - 4 * x ^ 2 * y ^ 2 * E ^ 2) * hv
  have h3 : 0 ≤ 4 * x ^ 2 * y ^ 2 * sv ^ 2 * (1 - E ^ 2) := by
    have : 0 ≤ 1 - E ^ 2 := by nlinarith
    positivity
  rw [e0]
  nlinarith [sq_nonneg (s * A + c * B)]

lemma norm_two_nonneg (x y E cv : ℝ) (hE0 : 0 ≤ E) (hE1 : E ≤ 1) (hcv : cv ^ 2 ≤ 1) :
    0 ≤ x ^ 2 + y ^ 2 + 2 * x * y * E * cv := by
  have hsq : (E * cv) ^ 2 ≤ 1 := by
    have : E ^ 2 ≤ 1 := by nlinarith
    calc (E * cv) ^ 2 = E ^ 2 * cv ^ 2 := by ring
      _ ≤ 1 * 1 := mul_le_mul this hcv (sq_nonneg _) (by norm_num)
      _ = 1 := by ring
  have : x ^ 2 + y ^ 2 + 2 * x * y * E * cv
      = (x + y * (E * cv)) ^ 2 + y ^ 2 * (1 - (E * cv) ^ 2) := by ring
  rw [this]
  have : 0 ≤ y ^ 2 * (1 - (E * cv) ^ 2) := mul_nonneg (sq_nonneg _) (by linarith)
  positivity

/-- **The two-term window constant**, `M₂(u) = 1 + 2u²`. For two translates of width `S`,
centres `m + h` and `m - h`, real coefficients `x`, `y`, and every frequency `l`:
`|x² cos((m+h)l) + y² cos((m-h)l) + 2xy e^{-h²/S²} cos(ml)| ≤ (1 + S²l²/2)(x² + y² + 2xy e^{-h²/S²})`. -/
theorem two_term_window (x y m h l S : ℝ) (hS : 0 < S) :
    |x ^ 2 * Real.cos ((m + h) * l) + y ^ 2 * Real.cos ((m - h) * l)
        + 2 * x * y * Real.exp (-(h ^ 2 / S ^ 2)) * Real.cos (m * l)|
      ≤ (1 + S ^ 2 * l ^ 2 / 2) * (x ^ 2 + y ^ 2 + 2 * x * y * Real.exp (-(h ^ 2 / S ^ 2))) := by
  set E : ℝ := Real.exp (-(h ^ 2 / S ^ 2)) with hEdef
  have hE0 : 0 < E := Real.exp_pos _
  have ht0 : 0 ≤ h ^ 2 / S ^ 2 := by positivity
  have hE1 : E ≤ 1 := by rw [hEdef]; exact Real.exp_le_one_iff.mpr (by linarith)
  set c := Real.cos (m * l) with hc
  set s := Real.sin (m * l) with hs
  set cv := Real.cos (h * l) with hcv
  set sv := Real.sin (h * l) with hsv
  have hcs : c ^ 2 + s ^ 2 = 1 := by rw [hc, hs]; exact Real.cos_sq_add_sin_sq (m * l)
  have hv : cv ^ 2 + sv ^ 2 = 1 := by rw [hcv, hsv]; exact Real.cos_sq_add_sin_sq (h * l)
  have hcv1 : cv ^ 2 ≤ 1 := by nlinarith [sq_nonneg sv]
  have ecos1 : Real.cos ((m + h) * l) = c * cv - s * sv := by
    rw [show (m + h) * l = m * l + h * l by ring, Real.cos_add]
  have ecos2 : Real.cos ((m - h) * l) = c * cv + s * sv := by
    rw [show (m - h) * l = m * l - h * l by ring, Real.cos_sub]
  rw [ecos1, ecos2]
  have hC : 0 ≤ x ^ 2 + y ^ 2 + 2 * x * y * E * cv := norm_two_nonneg x y E cv hE0.le hE1 hcv1
  have hsq := phase_sq_le x y E c s cv sv hcs hv hE0.le hE1
  have step1 : |x ^ 2 * (c * cv - s * sv) + y ^ 2 * (c * cv + s * sv) + 2 * x * y * E * c|
      ≤ x ^ 2 + y ^ 2 + 2 * x * y * E * cv := by
    rw [← abs_of_nonneg hC]
    exact sq_le_sq.mp hsq
  refine step1.trans ?_
  have hN : 0 ≤ x ^ 2 + y ^ 2 + 2 * x * y * E := by
    have := norm_two_nonneg x y E 1 hE0.le hE1 (by norm_num)
    simpa using this
  have hq : 0 ≤ S ^ 2 * l ^ 2 / 2 := by positivity
  have hcos : 1 - (h * l) ^ 2 / 2 ≤ cv := by rw [hcv]; exact Real.one_sub_sq_div_two_le_cos
  have hcvle : cv ≤ 1 := by rw [hcv]; exact Real.cos_le_one _
  have hkey : E * (h ^ 2 / S ^ 2) ≤ 1 - E := exp_neg_mul_le (h ^ 2 / S ^ 2)
  have hkey' : E * h ^ 2 ≤ S ^ 2 * (1 - E) := by
    have hS2 : 0 < S ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_left hkey hS2.le
    have e : S ^ 2 * (E * (h ^ 2 / S ^ 2)) = E * h ^ 2 := by field_simp
    linarith
  have e2 : (1 + S ^ 2 * l ^ 2 / 2) * (x ^ 2 + y ^ 2 + 2 * x * y * E)
      = (x ^ 2 + y ^ 2 + 2 * x * y * E) + S ^ 2 * l ^ 2 / 2 * (x ^ 2 + y ^ 2 + 2 * x * y * E) := by
    ring
  have hqN : 0 ≤ S ^ 2 * l ^ 2 / 2 * (x ^ 2 + y ^ 2 + 2 * x * y * E) := mul_nonneg hq hN
  rw [e2]
  rcases le_or_gt 0 (x * y) with hxy | hxy
  · have hpos : 0 ≤ 2 * (x * y) * E := by positivity
    have h1 : 2 * x * y * E * cv ≤ 2 * x * y * E := by
      calc 2 * x * y * E * cv = 2 * (x * y) * E * cv := by ring
        _ ≤ 2 * (x * y) * E * 1 := mul_le_mul_of_nonneg_left hcvle hpos
        _ = 2 * x * y * E := by ring
    linarith
  · set p : ℝ := -(x * y) with hp
    have hp0 : 0 < p := by rw [hp]; linarith
    have hxyp : x * y = -p := by rw [hp]; ring
    have hA1 : 2 * p * E * (1 - cv) ≤ p * E * (h * l) ^ 2 := by
      have hpE : 0 ≤ 2 * p * E := by positivity
      calc 2 * p * E * (1 - cv) ≤ 2 * p * E * ((h * l) ^ 2 / 2) :=
            mul_le_mul_of_nonneg_left (by linarith) hpE
        _ = p * E * (h * l) ^ 2 := by ring
    have hA2 : p * E * (h * l) ^ 2 ≤ S ^ 2 * l ^ 2 * p * (1 - E) := by
      have hpl : 0 ≤ p * l ^ 2 := by positivity
      calc p * E * (h * l) ^ 2 = p * l ^ 2 * (E * h ^ 2) := by ring
        _ ≤ p * l ^ 2 * (S ^ 2 * (1 - E)) := mul_le_mul_of_nonneg_left hkey' hpl
        _ = S ^ 2 * l ^ 2 * p * (1 - E) := by ring
    have hA3 : S ^ 2 * l ^ 2 * p * (1 - E) ≤ S ^ 2 * l ^ 2 / 2 * (x ^ 2 + y ^ 2 + 2 * x * y * E) := by
      have hsum : 0 ≤ (x + y) ^ 2 := sq_nonneg _
      have hxy2 : 2 * p ≤ x ^ 2 + y ^ 2 := by
        have e3 : (x + y) ^ 2 = x ^ 2 + y ^ 2 + 2 * (x * y) := by ring
        rw [e3, hxyp] at hsum
        linarith
      have e4 : x ^ 2 + y ^ 2 + 2 * x * y * E = x ^ 2 + y ^ 2 - 2 * p * E := by
        rw [show 2 * x * y * E = 2 * (x * y) * E by ring, hxyp]; ring
      have hle : 2 * p * (1 - E) ≤ x ^ 2 + y ^ 2 + 2 * x * y * E := by
        rw [e4]
        have : 2 * p * (1 - E) = 2 * p - 2 * p * E := by ring
        linarith
      calc S ^ 2 * l ^ 2 * p * (1 - E) = S ^ 2 * l ^ 2 / 2 * (2 * p * (1 - E)) := by ring
        _ ≤ S ^ 2 * l ^ 2 / 2 * (x ^ 2 + y ^ 2 + 2 * x * y * E) :=
            mul_le_mul_of_nonneg_left hle hq
    have e : x ^ 2 + y ^ 2 + 2 * x * y * E * cv
        = (x ^ 2 + y ^ 2 + 2 * x * y * E) + 2 * p * E * (1 - cv) := by
      rw [show 2 * x * y * E * cv = 2 * (x * y) * E * cv by ring,
        show 2 * x * y * E = 2 * (x * y) * E by ring, hxyp]
      ring
    rw [e]
    linarith [hA1.trans (hA2.trans hA3)]

/-! ## The log²-weighted sum over primes -/

/-- The term of the integer `n`, weighted by `(log n)²`. -/
def primeTerm2 (S : ℝ) (n : ℕ) : ℝ := primeTerm S 0 n * Real.log n ^ 2

/-- `B₂(S) = Σ_n Λ(n) n^{-1/2} (log n)² e^{-S² (log n)²/4}`. -/
def primeB2 (S : ℝ) : ℝ := ∑' n : ℕ, primeTerm2 S n

lemma primeTerm_eq_cos (S c : ℝ) (n : ℕ) :
    primeTerm S c n = primeTerm S 0 n * Real.cos (c * Real.log n) := by
  unfold primeTerm
  simp

lemma primeTerm2_nonneg (S : ℝ) (n : ℕ) : 0 ≤ primeTerm2 S n :=
  mul_nonneg (primeTerm_zero_nonneg S n) (sq_nonneg _)

/-- The `log²` weight is dominated by the term at width `S/2`. -/
lemma primeTerm2_le {S : ℝ} (hS : 0 < S) (n : ℕ) :
    primeTerm2 S n ≤ 16 / (3 * S ^ 2) * primeTerm (S / 2) 0 n := by
  unfold primeTerm2 primeTerm
  simp only [zero_mul, Real.cos_zero, mul_one]
  set L : ℝ := Real.log n with hL
  set A : ℝ := ArithmeticFunction.vonMangoldt n / Real.sqrt n with hA
  have hA0 : 0 ≤ A := div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _)
  set t : ℝ := 3 * S ^ 2 * L ^ 2 / 16 with ht
  have hsplit : Real.exp (-(S ^ 2 * L ^ 2) / 4)
      = Real.exp (-((S / 2) ^ 2 * L ^ 2) / 4) * Real.exp (-t) := by
    rw [← Real.exp_add]
    congr 1
    rw [ht]
    ring
  have hLt : L ^ 2 = 16 / (3 * S ^ 2) * t := by
    rw [ht]
    field_simp
  have hte : Real.exp (-t) * t ≤ 1 := by
    have := exp_neg_mul_le t
    have hpos : 0 < Real.exp (-t) := Real.exp_pos _
    linarith
  have hc : 0 ≤ 16 / (3 * S ^ 2) := by positivity
  have h1 : Real.exp (-t) * L ^ 2 ≤ 16 / (3 * S ^ 2) := by
    calc Real.exp (-t) * L ^ 2 = 16 / (3 * S ^ 2) * (Real.exp (-t) * t) := by rw [hLt]; ring
      _ ≤ 16 / (3 * S ^ 2) * 1 := mul_le_mul_of_nonneg_left hte hc
      _ = 16 / (3 * S ^ 2) := by ring
  have hAe : 0 ≤ A * Real.exp (-((S / 2) ^ 2 * L ^ 2) / 4) := mul_nonneg hA0 (Real.exp_pos _).le
  calc A * Real.exp (-(S ^ 2 * L ^ 2) / 4) * L ^ 2
      = A * Real.exp (-((S / 2) ^ 2 * L ^ 2) / 4) * (Real.exp (-t) * L ^ 2) := by
        rw [hsplit]; ring
    _ ≤ A * Real.exp (-((S / 2) ^ 2 * L ^ 2) / 4) * (16 / (3 * S ^ 2)) :=
        mul_le_mul_of_nonneg_left h1 hAe
    _ = 16 / (3 * S ^ 2) * (A * Real.exp (-((S / 2) ^ 2 * L ^ 2) / 4)) := by ring

/-- The `log²` sum converges, at every width. -/
theorem summable_primeTerm2 {S : ℝ} (hS : 0 < S) : Summable (primeTerm2 S) :=
  Summable.of_nonneg_of_le (primeTerm2_nonneg S) (primeTerm2_le hS)
    ((summable_primeTerm_zero (by positivity : (0 : ℝ) < S / 2)).mul_left _)

/-! ## The prime bound on a two-translate form -/

/-- **The primes, for two translates.** For centres `m ± h` and coefficients `x`, `y`, the
combination of the three prime sums is bounded above by
`(B(S) + (S²/2) B₂(S)) · (x² + y² + 2xy e^{-h²/S²})`. -/
theorem prime_two_translates {S : ℝ} (hS : 0 < S) (x y m h : ℝ) :
    x ^ 2 * (∑' n : ℕ, primeTerm S (m + h) n) + y ^ 2 * (∑' n : ℕ, primeTerm S (m - h) n)
        + 2 * x * y * Real.exp (-(h ^ 2 / S ^ 2)) * (∑' n : ℕ, primeTerm S m n)
      ≤ (primeB S + S ^ 2 / 2 * primeB2 S)
          * (x ^ 2 + y ^ 2 + 2 * x * y * Real.exp (-(h ^ 2 / S ^ 2))) := by
  set E : ℝ := Real.exp (-(h ^ 2 / S ^ 2)) with hE
  have hsA := summable_primeTerm hS (m + h)
  have hsB := summable_primeTerm hS (m - h)
  have hsM := summable_primeTerm hS m
  have hs0 := summable_primeTerm_zero hS
  have hs2 := summable_primeTerm2 hS
  have hF : Summable (fun n : ℕ => x ^ 2 * primeTerm S (m + h) n + y ^ 2 * primeTerm S (m - h) n
      + 2 * x * y * E * primeTerm S m n) :=
    ((hsA.mul_left (x ^ 2)).add (hsB.mul_left (y ^ 2))).add (hsM.mul_left (2 * x * y * E))
  have hFsum : ∑' n : ℕ, (x ^ 2 * primeTerm S (m + h) n + y ^ 2 * primeTerm S (m - h) n
      + 2 * x * y * E * primeTerm S m n)
      = x ^ 2 * (∑' n : ℕ, primeTerm S (m + h) n) + y ^ 2 * (∑' n : ℕ, primeTerm S (m - h) n)
        + 2 * x * y * E * (∑' n : ℕ, primeTerm S m n) := by
    rw [Summable.tsum_add ((hsA.mul_left (x ^ 2)).add (hsB.mul_left (y ^ 2)))
        (hsM.mul_left (2 * x * y * E)),
      Summable.tsum_add (hsA.mul_left (x ^ 2)) (hsB.mul_left (y ^ 2)),
      tsum_mul_left, tsum_mul_left, tsum_mul_left]
  have hBd : Summable (fun n : ℕ => (primeTerm S 0 n + S ^ 2 / 2 * primeTerm2 S n)
      * (x ^ 2 + y ^ 2 + 2 * x * y * E)) :=
    (hs0.add (hs2.mul_left (S ^ 2 / 2))).mul_right _
  have hBdsum : ∑' n : ℕ, (primeTerm S 0 n + S ^ 2 / 2 * primeTerm2 S n)
      * (x ^ 2 + y ^ 2 + 2 * x * y * E)
      = (primeB S + S ^ 2 / 2 * primeB2 S) * (x ^ 2 + y ^ 2 + 2 * x * y * E) := by
    rw [tsum_mul_right, Summable.tsum_add hs0 (hs2.mul_left (S ^ 2 / 2)), tsum_mul_left]
    rfl
  rw [← hFsum, ← hBdsum]
  refine Summable.tsum_le_tsum (fun n => ?_) hF hBd
  have hw : 0 ≤ primeTerm S 0 n := primeTerm_zero_nonneg S n
  have hwin := two_term_window x y m h (Real.log n) S hS
  rw [primeTerm_eq_cos S (m + h) n, primeTerm_eq_cos S (m - h) n, primeTerm_eq_cos S m n]
  have e : x ^ 2 * (primeTerm S 0 n * Real.cos ((m + h) * Real.log n))
        + y ^ 2 * (primeTerm S 0 n * Real.cos ((m - h) * Real.log n))
        + 2 * x * y * E * (primeTerm S 0 n * Real.cos (m * Real.log n))
      = primeTerm S 0 n * (x ^ 2 * Real.cos ((m + h) * Real.log n)
        + y ^ 2 * Real.cos ((m - h) * Real.log n) + 2 * x * y * E * Real.cos (m * Real.log n)) := by
    ring
  rw [e]
  calc primeTerm S 0 n * (x ^ 2 * Real.cos ((m + h) * Real.log n)
        + y ^ 2 * Real.cos ((m - h) * Real.log n) + 2 * x * y * E * Real.cos (m * Real.log n))
      ≤ primeTerm S 0 n * |x ^ 2 * Real.cos ((m + h) * Real.log n)
        + y ^ 2 * Real.cos ((m - h) * Real.log n) + 2 * x * y * E * Real.cos (m * Real.log n)| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) hw
    _ ≤ primeTerm S 0 n * ((1 + S ^ 2 * Real.log n ^ 2 / 2) * (x ^ 2 + y ^ 2 + 2 * x * y * E)) :=
        mul_le_mul_of_nonneg_left hwin hw
    _ = (primeTerm S 0 n + S ^ 2 / 2 * primeTerm2 S n) * (x ^ 2 + y ^ 2 + 2 * x * y * E) := by
        unfold primeTerm2; ring

/-- The non-prime part of the explicit formula: poles, archimedean place, `log π` term. -/
def smoothPart (S c : ℝ) : ℝ :=
  poleTerm S c + archTerm S c - S / (2 * Real.sqrt Real.pi) * Real.log Real.pi

/-- **Two-translate form, under the explicit formula.** The smoothed density of
`x g_S(· − m − h) + y g_S(· − m + h)` is bounded below by the smooth form (poles and archimedean
place) minus `(S/√π)(B(S) + (S²/2) B₂(S))` times the norm `x² + y² + 2xy e^{-h²/S²}`. -/
theorem two_translates_lower (Z : Spectrum ι) (hEF : ExplicitFormula Z) {S : ℝ} (hS : 0 < S)
    (x y m h : ℝ) :
    x ^ 2 * smoothPart S (m + h) + y ^ 2 * smoothPart S (m - h)
        + 2 * x * y * Real.exp (-(h ^ 2 / S ^ 2)) * smoothPart S m
        - S / Real.sqrt Real.pi * ((primeB S + S ^ 2 / 2 * primeB2 S)
            * (x ^ 2 + y ^ 2 + 2 * x * y * Real.exp (-(h ^ 2 / S ^ 2))))
      ≤ x ^ 2 * k Z.γ S (m + h) + y ^ 2 * k Z.γ S (m - h)
        + 2 * x * y * Real.exp (-(h ^ 2 / S ^ 2)) * k Z.γ S m := by
  have hp := prime_two_translates hS x y m h
  have hσ : 0 ≤ S / Real.sqrt Real.pi := by positivity
  have hmul := mul_le_mul_of_nonneg_left hp hσ
  rw [smoothedDensity_by_primes Z hEF S hS (m + h), smoothedDensity_by_primes Z hEF S hS (m - h),
    smoothedDensity_by_primes Z hEF S hS m]
  unfold smoothPart
  linarith [hmul]

/-- On two distinct centres, the Weil form of the translates is the pair kernel. -/
theorem Q_pair (Z : Spectrum ι) {S : ℝ} (hS : 0 < S) {a b : ℝ} (hab : a ≠ b) (x y : ℝ) :
    Q Z.γ (transl S {a, b} (fun c => if c = a then x else y))
      = x ^ 2 * k Z.γ S a + y ^ 2 * k Z.γ S b
        + 2 * x * y * Real.exp (-((a - b) ^ 2) / (4 * S ^ 2)) * k Z.γ S ((a + b) / 2) := by
  rw [PresenceAlign.Q_transl_expand Z S hS, Finset.sum_pair hab]
  simp only [Finset.sum_pair hab, if_true, hab.symm, if_false]
  rw [show (a + a) / 2 = a by ring, show (b + b) / 2 = b by ring,
    show (b + a) / 2 = (a + b) / 2 by ring,
    show -((b - a) ^ 2) / (4 * S ^ 2) = -((a - b) ^ 2) / (4 * S ^ 2) by ring,
    show -((a - a) ^ 2) / (4 * S ^ 2) = 0 by ring,
    show -((b - b) ^ 2) / (4 * S ^ 2) = 0 by ring, Real.exp_zero]
  ring

end Topimatic.OrderTwo

