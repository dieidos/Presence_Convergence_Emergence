/- Principal attachment: T16; location: Proof.
Used by the 33 anchors: T4. -/
import Proof.«1_Framework».T01_01_Foundation
import Proof.«2_Emergence».T16_01_FineBracket
import Proof.«5_The_P_cycle».«51_Barrier_for_upper_bounds».T04_01_PropositionN

/-!
# Theorem E: what the paper states and the project lacks

No `sorry`, no `axiom`. 
-/

open Topimatic Topimatic.Fine

namespace Topimatic.EmergenceBound

variable {ι : Type*}

/-! ## Parity of `k`, from the explicit formula -/

lemma poleTerm_neg (S c : ℝ) : poleTerm S (-c) = poleTerm S c := by
  unfold poleTerm
  congr 1
  have e : -(((Complex.I / 2 : ℂ) - ((-c : ℝ) : ℂ)) / (S : ℂ)) ^ 2
      = (starRingEnd ℂ) (-(((Complex.I / 2 : ℂ) - (c : ℂ)) / (S : ℂ)) ^ 2) := by
    simp only [map_neg, map_pow, map_div₀, map_sub, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
    push_cast
    ring
  rw [e, Complex.exp_conj, Complex.conj_re]

lemma archTerm_neg (S c : ℝ) : archTerm S (-c) = archTerm S c := by
  unfold archTerm
  congr 1
  rw [← MeasureTheory.integral_neg_eq_self]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
  have h := binet_re_neg (r / 2)
  have e1 : ((-r - -c) / S) ^ 2 = ((r - c) / S) ^ 2 := by ring
  have e2 : (1 / 4 + Complex.I * (((-r : ℝ) : ℂ) / 2)) = (1 / 4 + Complex.I * ((-(r / 2) : ℝ) : ℂ)) := by
    push_cast; ring
  have e3 : (1 / 4 + Complex.I * ((r : ℂ) / 2)) = (1 / 4 + Complex.I * ((r / 2 : ℝ) : ℂ)) := by
    push_cast; ring
  simp only
  rw [e1, e2, e3, h]

lemma tsum_primeTerm_neg (S c : ℝ) :
    ∑' n : ℕ, primeTerm S (-c) n = ∑' n : ℕ, primeTerm S c n := by
  refine tsum_congr fun n => ?_
  unfold primeTerm
  rw [neg_mul, Real.cos_neg]

/-- `k_S` is even in `c`, under the explicit formula. -/
theorem k_even (Z : Spectrum ι) (hEF : ExplicitFormula Z) {S : ℝ} (hS : 0 < S) (c : ℝ) :
    k Z.γ S (-c) = k Z.γ S c := by
  rw [smoothedDensity_by_primes Z hEF S hS (-c), smoothedDensity_by_primes Z hEF S hS c,
    poleTerm_neg, archTerm_neg, tsum_primeTerm_neg]

/-! ## Signed Theorem W -/

/-- **Signed Theorem W**, with the fine bracket. -/
theorem theorem_W_signed (Z : Spectrum ι) (hEF : ExplicitFormula Z) (hB : BinetBound)
    {S c κ : ℝ} (hS : 0 < S) (hκ : 0 < κ) (hc : 2 ≤ c - κ * S) (P : Finset ℕ) :
    S / (2 * Real.sqrt Real.pi) * (fine aPsi (erfcB κ) (c - κ * S) - 2 * primeB S
        + 2 * ∑ n ∈ P, primeTerm S 0 n * (1 - Real.cos (c * Real.log n)))
      - 2 * Real.exp ((1 / 4 - c ^ 2) / S ^ 2) ≤ k Z.γ S c := by
  classical
  set E : ℝ := ∑ n ∈ P, primeTerm S 0 n * (1 - Real.cos (c * Real.log n)) with hE
  let g : ℕ → ℝ := fun n => if n ∈ P then primeTerm S 0 n * (1 - Real.cos (c * Real.log n)) else 0
  have hg : HasSum g (∑ n ∈ P, g n) := hasSum_sum_of_ne_finset_zero (fun n hn => by simp [g, hn])
  have hgE : ∑ n ∈ P, g n = E := Finset.sum_congr rfl fun n hn => by simp [g, hn]
  have hsum : HasSum g E := hgE ▸ hg
  have h0 : HasSum (primeTerm S 0) (primeB S) := (summable_primeTerm_zero hS).hasSum
  have hc' : HasSum (primeTerm S c) (∑' n : ℕ, primeTerm S c n) := (summable_primeTerm hS c).hasSum
  have hle : (∑' n : ℕ, primeTerm S c n) ≤ primeB S - E := by
    refine hasSum_le (fun n => ?_) hc' (h0.sub hsum)
    have hn := primeTerm_zero_nonneg S n
    rw [primeTerm_eq_mul_cos]
    by_cases hm : n ∈ P
    · simp only [g, hm, if_true]; nlinarith
    · simp only [g, hm, if_false, sub_zero]
      exact mul_le_of_le_one_right hn (Real.cos_le_one _)
  have h1 := smoothedDensity_by_primes Z hEF S hS c
  have h2 := binet_arch_ge hB hS hκ hc
  have h3 := binet_pole_ge S c
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hlog : Real.log ((c - κ * S) / (2 * Real.pi))
      = Real.log ((c - κ * S) / 2) - Real.log Real.pi := by
    rw [← div_div, Real.log_div (by linarith) Real.pi_pos.ne']
  have hS2 : S / Real.sqrt Real.pi = 2 * (S / (2 * Real.sqrt Real.pi)) := by field_simp
  have hq : 0 ≤ S / (2 * Real.sqrt Real.pi) := by positivity
  have hm := mul_le_mul_of_nonneg_left hle hq
  rw [h1, hS2]
  unfold fine
  rw [hlog]
  set q := S / (2 * Real.sqrt Real.pi)
  nlinarith

/-! ## The bracket, poles included -/

/-- The bracket of Theorem W with its poles. -/
noncomputable def bracket (S κ c : ℝ) : ℝ :=
  fine aPsi (erfcB κ) (c - κ * S) - 4 * Real.sqrt Real.pi / S * Real.exp ((1 / 4 - c ^ 2) / S ^ 2)

/-- The bracket grows with `c`, poles included. -/
theorem bracket_mono {S κ c₀ c : ℝ} (hS : 0 < S) (hκ : 1 ≤ κ) (hc₀ : 2 ≤ c₀ - κ * S)
    (hcc : c₀ ≤ c) : bracket S κ c₀ ≤ bracket S κ c := by
  have hκS : 0 < κ * S := by positivity
  have he : erfcB κ < 1 := by linarith [asymB_erfcB_lt_half hκ]
  have hmono : fine aPsi (erfcB κ) (c₀ - κ * S) ≤ fine aPsi (erfcB κ) (c - κ * S) := by
    rcases eq_or_lt_of_le hcc with h | h
    · rw [h]
    · exact (fine_strict_mono aPsi he (by linarith) (by linarith)).le
  have hc₀pos : 0 < c₀ := by linarith
  have hsq : c₀ ^ 2 ≤ c ^ 2 := by nlinarith
  have hexp : Real.exp ((1 / 4 - c ^ 2) / S ^ 2) ≤ Real.exp ((1 / 4 - c₀ ^ 2) / S ^ 2) := by
    apply Real.exp_le_exp.mpr
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hcoef : 0 ≤ 4 * Real.sqrt Real.pi / S := by positivity
  unfold bracket
  have := mul_le_mul_of_nonneg_left hexp hcoef
  linarith

lemma half_factor {S : ℝ} (hS : 0 < S) :
    S / (2 * Real.sqrt Real.pi) * (4 * Real.sqrt Real.pi / S) = 2 := by
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  field_simp
  norm_num

/-- A signed bracket that stays positive gives a positive translate. -/
theorem k_pos_of_signed (Z : Spectrum ι) (hEF : ExplicitFormula Z) (hB : BinetBound)
    {S c κ : ℝ} (hS : 0 < S) (hκ : 0 < κ) (hc : 2 ≤ c - κ * S) (P : Finset ℕ)
    (hbr : 0 < bracket S κ c - 2 * primeB S
      + 2 * ∑ n ∈ P, primeTerm S 0 n * (1 - Real.cos (c * Real.log n))) : 0 < k Z.γ S c := by
  have hW := theorem_W_signed Z hEF hB hS hκ hc P
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hq : 0 < S / (2 * Real.sqrt Real.pi) := by positivity
  have hm := mul_pos hq hbr
  unfold bracket at hm
  have hf := half_factor hS
  have e : S / (2 * Real.sqrt Real.pi) * (fine aPsi (erfcB κ) (c - κ * S)
        - 4 * Real.sqrt Real.pi / S * Real.exp ((1 / 4 - c ^ 2) / S ^ 2) - 2 * primeB S
        + 2 * ∑ n ∈ P, primeTerm S 0 n * (1 - Real.cos (c * Real.log n)))
      = S / (2 * Real.sqrt Real.pi) * (fine aPsi (erfcB κ) (c - κ * S) - 2 * primeB S
        + 2 * ∑ n ∈ P, primeTerm S 0 n * (1 - Real.cos (c * Real.log n)))
        - (S / (2 * Real.sqrt Real.pi) * (4 * Real.sqrt Real.pi / S))
          * Real.exp ((1 / 4 - c ^ 2) / S ^ 2) := by ring
  rw [e, hf] at hm
  linarith

/-- Positive bracket at `c₀`: positive translates on `c ≥ c₀`. -/
theorem k_pos_of_bracket (Z : Spectrum ι) (hEF : ExplicitFormula Z) (hB : BinetBound)
    {S κ c₀ c : ℝ} (hS : 0 < S) (hκ : 1 ≤ κ) (hc₀ : 2 ≤ c₀ - κ * S) (hcc : c₀ ≤ c)
    (hbr : 0 < bracket S κ c₀ - 2 * primeB S) : 0 < k Z.γ S c := by
  have hκS : 0 < κ * S := by positivity
  have hmono := bracket_mono hS hκ hc₀ hcc
  refine k_pos_of_signed (κ := κ) Z hEF hB hS (by linarith) (by linarith) ∅ ?_
  simp only [Finset.sum_empty, mul_zero, add_zero]
  linarith

/-! ## Corollary Λ -/

/-- `Λ_R ≤ S` as soon as `S` is admissible. -/
theorem lambdaR_le {γ : ι → ℂ} {S : ℝ} (hS : 0 < S) (h : ∀ c, 0 ≤ k γ S c) : LambdaR γ ≤ S :=
  csInf_le ⟨0, fun _ hx => hx.1.le⟩ ⟨hS, h⟩

/-- RH is `Λ_R = 0`, **as soon as an admissible width exists**: in Lean, `sInf ∅ = 0`. -/
theorem lambdaR_eq_zero_iff_RH (Z : Spectrum ι)
    (hne : ({S : ℝ | 0 < S ∧ ∀ c, 0 ≤ k Z.γ S c}).Nonempty) :
    LambdaR Z.γ = 0 ↔ RiemannHypothesis := by
  rw [← implicationIII_iff_RH Z]
  constructor
  · intro h S hS c
    have hlt : sInf {S : ℝ | 0 < S ∧ ∀ c, 0 ≤ k Z.γ S c} < S := by
      have : LambdaR Z.γ = sInf {S : ℝ | 0 < S ∧ ∀ c, 0 ≤ k Z.γ S c} := rfl
      rw [← this, h]; exact hS
    obtain ⟨a, ha, haS⟩ := exists_lt_of_csInf_lt hne hlt
    exact propagation Z a S ha.1 haS ha.2 c
  · intro h
    apply le_antisymm
    · refine le_of_forall_pos_le_add fun ε hε => ?_
      have := lambdaR_le (γ := Z.γ) (S := ε) hε (h ε hε)
      linarith
    · exact Real.sInf_nonneg fun _ hx => hx.1.le

/-- The admissible widths are an up-set. -/
theorem admissible_upset (Z : Spectrum ι) {S₁ S₂ : ℝ} (h₁ : 0 < S₁) (h : S₁ ≤ S₂)
    (hpos : ∀ c, 0 ≤ k Z.γ S₁ c) : ∀ c, 0 ≤ k Z.γ S₂ c := by
  rcases eq_or_lt_of_le h with e | l
  · exact e ▸ hpos
  · exact propagation Z S₁ S₂ h₁ l hpos

/-! ## `S_W` and `S_N`, as implications from a certificate -/

/-- **Certificate for `S_W`.** Its numbers are computed in balls, outside Lean. `hV` is the
output of `thmQV_theoremV_paper` at `σ = S`. -/
structure WidthCertificate (Z : Spectrum ι) (S κ c₀ : ℝ) : Prop where
  width : 0 < S
  kappa : 1 ≤ κ
  domain : 2 ≤ c₀ - κ * S
  verified : ∀ c, |c| ≤ c₀ → 0 < k Z.γ S c
  bracket : 0 < bracket S κ c₀ - 2 * primeB S

/-- **Certificate ⇒ `Λ_R ≤ S_W`.** -/
theorem lambdaR_le_of_certificate (Z : Spectrum ι) (hEF : ExplicitFormula Z) (hB : BinetBound)
    {S κ c₀ : ℝ} (C : WidthCertificate Z S κ c₀) : LambdaR Z.γ ≤ S := by
  refine lambdaR_le C.width fun c => ?_
  by_cases h : |c| ≤ c₀
  · exact (C.verified c h).le
  · push Not at h
    rcases le_total 0 c with h0 | h0
    · rw [abs_of_nonneg h0] at h
      exact (k_pos_of_bracket Z hEF hB C.width C.kappa C.domain h.le C.bracket).le
    · rw [abs_of_nonpos h0] at h
      rw [← neg_neg c, k_even Z hEF C.width]
      exact (k_pos_of_bracket Z hEF hB C.width C.kappa C.domain h.le C.bracket).le

/-- **Certificate for `S_N`.** `slices` is what the enumeration and the balls establish: every
centre of `[c₀, C]` lies in a slice starting at `lo ≤ c`, where a finite set of primes saves more
than the deficit at `lo`. The completeness of the enumeration is inside this hypothesis. -/
structure SlicedCertificate (Z : Spectrum ι) (S κ c₀ C : ℝ) : Prop where
  width : 0 < S
  kappa : 1 ≤ κ
  domain : 2 ≤ c₀ - κ * S
  verified : ∀ c, |c| ≤ c₀ → 0 < k Z.γ S c
  top : 0 < bracket S κ C - 2 * primeB S
  order : c₀ ≤ C
  slices : ∀ c, c₀ ≤ c → c ≤ C → ∃ lo : ℝ, c₀ ≤ lo ∧ lo ≤ c ∧ ∃ P : Finset ℕ,
    0 < bracket S κ lo - 2 * primeB S
      + 2 * ∑ n ∈ P, primeTerm S 0 n * (1 - Real.cos (c * Real.log n))

/-- **Certificate ⇒ `Λ_R ≤ S_N`.** -/
theorem lambdaR_le_of_slices (Z : Spectrum ι) (hEF : ExplicitFormula Z) (hB : BinetBound)
    {S κ c₀ C : ℝ} (D : SlicedCertificate Z S κ c₀ C) : LambdaR Z.γ ≤ S := by
  have hκ0 : 0 < κ := by linarith [D.kappa]
  have hκS : 0 < κ * S := mul_pos hκ0 D.width
  have up : ∀ c, c₀ ≤ c → 0 < k Z.γ S c := by
    intro c hc
    by_cases hC : c ≤ C
    · obtain ⟨lo, h1, h2, P, hP⟩ := D.slices c hc hC
      have hlo : 2 ≤ lo - κ * S := by linarith [D.domain]
      have hm := bracket_mono D.width D.kappa hlo h2
      exact k_pos_of_signed Z hEF hB D.width hκ0 (by linarith [D.domain]) P (by linarith)
    · push Not at hC
      exact k_pos_of_bracket Z hEF hB D.width D.kappa (by linarith [D.domain, D.order]) hC.le D.top
  refine lambdaR_le D.width fun c => ?_
  by_cases h : |c| ≤ c₀
  · exact (D.verified c h).le
  · push Not at h
    rcases le_total 0 c with h0 | h0
    · rw [abs_of_nonneg h0] at h
      exact (up c h.le).le
    · rw [abs_of_nonpos h0] at h
      rw [← neg_neg c, k_even Z hEF D.width]
      exact (up _ h.le).le


/-! ## `ψ(¼)` in closed form: duplication and reflection -/

section Quarter

open Complex

lemma re_ne {s : ℂ} (hs : 0 < s.re) : ∀ m : ℕ, s ≠ -m := fun m h => by
  rw [h] at hs
  simp at hs
  linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

lemma hasDeriv_Gamma {s : ℂ} (hs : 0 < s.re) : HasDerivAt Gamma (deriv Gamma s) s :=
  (differentiableAt_Gamma s (re_ne hs)).hasDerivAt

/-- Reflection at `¼`: `ψ(¼) − ψ(¾) = −π`. -/
lemma psi_reflection :
    digammaC (1 / 4) - digammaC (3 / 4) = -(Real.pi : ℂ) := by
  set a : ℂ := 1 / 4 with ha
  set b : ℂ := 3 / 4 with hb
  have ra : 0 < a.re := by simp [ha]
  have rb : 0 < b.re := by simp [hb]
  have hab : (1 : ℂ) - a = b := by rw [ha, hb]; norm_num
  have hA := hasDeriv_Gamma ra
  have hB := hasDeriv_Gamma rb
  have h1 : HasDerivAt (fun z : ℂ => (1 : ℂ) - z) (-1) a := by
    simpa using (hasDerivAt_id a).const_sub 1
  have h2 : HasDerivAt (fun z : ℂ => Gamma (1 - z)) (deriv Gamma b * (-1)) a := by
    have hB' : HasDerivAt Gamma (deriv Gamma b) ((fun z : ℂ => (1 : ℂ) - z) a) := by
      simpa only [hab] using hB
    exact hB'.comp a h1
  have hL := hA.fun_mul h2
  have hsin : HasDerivAt (fun z : ℂ => Complex.sin ((Real.pi : ℂ) * z))
      (Complex.cos ((Real.pi : ℂ) * a) * (Real.pi : ℂ)) a := by
    have := (Complex.hasDerivAt_sin ((Real.pi : ℂ) * a)).comp a ((hasDerivAt_id a).const_mul (Real.pi : ℂ))
    simpa using this
  have hval : (Real.pi : ℂ) * a = ((Real.pi / 4 : ℝ) : ℂ) := by rw [ha]; push_cast; ring
  have hs : Complex.sin ((Real.pi : ℂ) * a) = ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
    rw [hval, ← Complex.ofReal_sin, Real.sin_pi_div_four]
  have hc : Complex.cos ((Real.pi : ℂ) * a) = ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
    rw [hval, ← Complex.ofReal_cos, Real.cos_pi_div_four]
  have hq : ((Real.sqrt 2 / 2 : ℝ) : ℂ) ≠ 0 := by
    have : 0 < Real.sqrt 2 / 2 := by positivity
    exact_mod_cast this.ne'
  have hsne : Complex.sin ((Real.pi : ℂ) * a) ≠ 0 := by rw [hs]; exact hq
  have hR := (hasDerivAt_const a (Real.pi : ℂ)).fun_div hsin hsne
  have hfun : (fun z : ℂ => Gamma z * Gamma (1 - z))
      = fun z : ℂ => (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * z) :=
    funext Gamma_mul_Gamma_one_sub
  rw [hfun] at hL
  have hu := hL.unique hR
  rw [hab] at hu
  have hV : Gamma a * Gamma b = (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * a) := by
    rw [← hab]; exact Gamma_mul_Gamma_one_sub a
  have gA : Gamma a ≠ 0 := Gamma_ne_zero_of_re_pos ra
  have gB : Gamma b ≠ 0 := Gamma_ne_zero_of_re_pos rb
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [hs, hc] at hu
  rw [hs] at hV
  unfold digammaC
  set q : ℂ := ((Real.sqrt 2 / 2 : ℝ) : ℂ)
  have key : deriv Gamma a * Gamma b - Gamma a * deriv Gamma b = -((Real.pi : ℂ) * (Real.pi : ℂ)) / q := by
    have : deriv Gamma a * Gamma b + Gamma a * (deriv Gamma b * (-1))
        = (0 * q - (Real.pi : ℂ) * (q * (Real.pi : ℂ))) / q ^ 2 := hu
    field_simp at this ⊢
    linear_combination this
  have e : deriv Gamma a / Gamma a - deriv Gamma b / Gamma b
      = (deriv Gamma a * Gamma b - Gamma a * deriv Gamma b) / (Gamma a * Gamma b) := by
    field_simp
  rw [e, key, hV]
  field_simp

/-- Duplication at `¼`: `ψ(¼) + ψ(¾) = 2ψ(½) − 2 log 2`. -/
lemma psi_duplication :
    digammaC (1 / 4) + digammaC (3 / 4) = 2 * digammaC (1 / 2) - 2 * Complex.log 2 := by
  set a : ℂ := 1 / 4 with ha
  set b : ℂ := 3 / 4 with hb
  set h : ℂ := 1 / 2 with hh
  have ra : 0 < a.re := by simp [ha]
  have rb : 0 < b.re := by simp [hb]
  have rh : 0 < h.re := by simp [hh]
  have hA := hasDeriv_Gamma ra
  have hB := hasDeriv_Gamma rb
  have hH := hasDeriv_Gamma rh
  have e1 : a + 1 / 2 = b := by rw [ha, hb]; norm_num
  have e2 : 2 * a = h := by rw [ha, hh]; norm_num
  have e3 : 1 - 2 * a = h := by rw [ha, hh]; norm_num
  have e3' : 1 - h = h := by rw [hh]; norm_num
  have h1 : HasDerivAt (fun z : ℂ => Gamma (z + 1 / 2)) (deriv Gamma b * 1) a := by
    have hB' : HasDerivAt Gamma (deriv Gamma b) ((fun z : ℂ => z + 1 / 2) a) := by
      simpa only [e1] using hB
    exact hB'.comp a ((hasDerivAt_id a).add_const (1 / 2))
  have hL := hA.fun_mul h1
  have h2 : HasDerivAt (fun z : ℂ => Gamma (2 * z)) (deriv Gamma h * 2) a := by
    have hH' : HasDerivAt Gamma (deriv Gamma h) ((fun z : ℂ => 2 * z) a) := by
      simpa only [e2] using hH
    have hd : HasDerivAt (fun z : ℂ => 2 * z) 2 a := by
      simpa using (hasDerivAt_id a).const_mul (2 : ℂ)
    exact hH'.comp a hd
  have h3 : HasDerivAt (fun z : ℂ => (2 : ℂ) ^ (1 - 2 * z))
      ((2 : ℂ) ^ h * Complex.log 2 * (-2)) a := by
    have hd : HasDerivAt (fun z : ℂ => 1 - 2 * z) (-2) a := by
      simpa using ((hasDerivAt_id a).const_mul (2 : ℂ)).const_sub 1
    have := hd.const_cpow (c := (2 : ℂ)) (Or.inl two_ne_zero)
    simpa only [e3] using this
  have hR := (h2.fun_mul h3).fun_mul (hasDerivAt_const a ((Real.sqrt Real.pi : ℝ) : ℂ))
  have hfun : (fun z : ℂ => Gamma z * Gamma (z + 1 / 2))
      = fun z : ℂ => Gamma (2 * z) * (2 : ℂ) ^ (1 - 2 * z) * ((Real.sqrt Real.pi : ℝ) : ℂ) :=
    funext Gamma_mul_Gamma_add_half
  rw [hfun] at hL
  have hu := hL.unique hR
  have hV : Gamma a * Gamma b = Gamma h * (2 : ℂ) ^ h * ((Real.sqrt Real.pi : ℝ) : ℂ) := by
    have := Gamma_mul_Gamma_add_half a
    rw [e1, e2, e3'] at this
    exact this
  rw [e1, e2, e3'] at hu
  have gA : Gamma a ≠ 0 := Gamma_ne_zero_of_re_pos ra
  have gB : Gamma b ≠ 0 := Gamma_ne_zero_of_re_pos rb
  have gH : Gamma h ≠ 0 := Gamma_ne_zero_of_re_pos rh
  have w : (2 : ℂ) ^ h ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; simp
  have r : ((Real.sqrt Real.pi : ℝ) : ℂ) ≠ 0 := by
    have : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    exact_mod_cast this.ne'
  unfold digammaC
  set W : ℂ := (2 : ℂ) ^ h
  set R : ℂ := ((Real.sqrt Real.pi : ℝ) : ℂ)
  have key : deriv Gamma a * Gamma b + Gamma a * deriv Gamma b
      = (Gamma a * Gamma b) * (2 * (deriv Gamma h / Gamma h) - 2 * Complex.log 2) := by
    rw [hV]
    have : deriv Gamma a * Gamma b + Gamma a * (deriv Gamma b * 1)
        = (deriv Gamma h * 2 * W + Gamma h * (W * Complex.log 2 * (-2))) * R + Gamma h * W * 0 := hu
    have e4 : Gamma h * W * R * (2 * (deriv Gamma h / Gamma h) - 2 * Complex.log 2)
        = deriv Gamma h * 2 * W * R - 2 * Gamma h * W * R * Complex.log 2 := by
      field_simp
    rw [e4]
    linear_combination this
  have e : deriv Gamma a / Gamma a + deriv Gamma b / Gamma b
      = (deriv Gamma a * Gamma b + Gamma a * deriv Gamma b) / (Gamma a * Gamma b) := by
    field_simp
  rw [e, key]
  field_simp

/-- **`ψ(¼) = −γ − π/2 − 3 log 2`.** -/
theorem digamma_quarter :
    digammaC (1 / 4) = -((Real.eulerMascheroniConstant + Real.pi / 2 + 3 * Real.log 2 : ℝ) : ℂ) := by
  have hr := psi_reflection
  have hd := psi_duplication
  have hh : digammaC (1 / 2) = -2 * Complex.log 2 - (Real.eulerMascheroniConstant : ℂ) := by
    have := Complex.digamma_one_half
    rw [Complex.digamma_def, logDeriv_apply] at this
    exact this
  have hlog : Complex.log 2 = ((Real.log 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_log (by norm_num)]; norm_num
  rw [hh, hlog] at hd
  push_cast
  linear_combination (1 / 2 : ℂ) * hr + (1 / 2 : ℂ) * hd

end Quarter

/-- The closed form of `a_ψ`. -/
noncomputable def closeA : ℝ := Real.eulerMascheroniConstant + Real.pi / 2 + 3 * Real.log 2

lemma binetG_zero : binetG 0 = -closeA := by
  unfold binetG closeA
  have e : ((1 : ℂ) / 4 + Complex.I * ((0 : ℝ) : ℂ)) = 1 / 4 := by simp
  rw [e, digamma_quarter, Complex.neg_re, Complex.ofReal_re]

lemma closeA_pos : 3 < closeA := by
  unfold closeA
  have h1 := Real.one_half_lt_eulerMascheroniConstant
  have h2 := Real.pi_gt_three
  have h3 := Real.log_two_gt_d9
  linarith

/-- `a_ψ ≥ |ψ(¼)|`, unconditionally. -/
theorem closeA_le_aPsi : closeA ≤ aPsi := by
  have h := binet_aPsi_le (y := 0) (by simp)
  have e : (digammaC (1 / 4 + Complex.I * ((0 : ℝ) : ℂ))).re = binetG 0 := rfl
  rw [e, binetG_zero, abs_neg, abs_of_pos (by linarith [closeA_pos])] at h
  exact h

/-- **`a_ψ` in closed form, from the growth of `Re ψ(¼ + iy)` on `[0, 1]`.** -/
theorem aPsi_eq_closeA (hB : BinetBound) (hM : MonotoneOn binetG (Set.Icc 0 1)) :
    aPsi = closeA := by
  refine le_antisymm ?_ closeA_le_aPsi
  have hup : binetG 1 ≤ closeA := by
    have := hB.upper 1 le_rfl
    have hlog2 := Real.log_two_lt_d9
    have e : Real.log (1 + 1) = Real.log 2 := by norm_num
    rw [e] at this
    have : binetG 1 ≤ Real.log 2 + 1 := this
    linarith [closeA_pos]
  have hlow : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by simp
  have hone : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by simp
  refine csSup_le ⟨_, ⟨0, hlow, rfl⟩⟩ ?_
  rintro _ ⟨y, hy, rfl⟩
  have h0 := hM hlow hy hy.1
  have h1 := hM hy hone hy.2
  rw [binetG_zero] at h0
  exact abs_le.mpr ⟨by exact h0, h1.trans hup⟩

/-! ## Assembling Corollary Λ -/

/-- Every width above `Λ_R` is admissible, as soon as one width is. -/
theorem admissible_of_gt (Z : Spectrum ι)
    (hne : ({S : ℝ | 0 < S ∧ ∀ c, 0 ≤ k Z.γ S c}).Nonempty) {S : ℝ} (hS : LambdaR Z.γ < S) :
    ∀ c, 0 ≤ k Z.γ S c := by
  obtain ⟨a, ha, haS⟩ := exists_lt_of_csInf_lt hne hS
  exact propagation Z a S ha.1 haS ha.2

/-- The certificate gives an admissible width. -/
theorem admissible_of_certificate (Z : Spectrum ι) (hEF : ExplicitFormula Z) (hB : BinetBound)
    {S κ c₀ : ℝ} (C : WidthCertificate Z S κ c₀) :
    ({S : ℝ | 0 < S ∧ ∀ c, 0 ≤ k Z.γ S c}).Nonempty := by
  refine ⟨S, C.width, fun c => ?_⟩
  by_cases h : |c| ≤ c₀
  · exact (C.verified c h).le
  · push Not at h
    rcases le_total 0 c with h0 | h0
    · rw [abs_of_nonneg h0] at h
      exact (k_pos_of_bracket Z hEF hB C.width C.kappa C.domain h.le C.bracket).le
    · rw [abs_of_nonpos h0] at h
      rw [← neg_neg c, k_even Z hEF C.width]
      exact (k_pos_of_bracket Z hEF hB C.width C.kappa C.domain h.le C.bracket).le

/-- **RH ⇔ `Λ_R = 0`**, under the certificate of `S_W`. -/
theorem lambdaR_eq_zero_iff_RH_of_certificate (Z : Spectrum ι) (hEF : ExplicitFormula Z)
    (hB : BinetBound) {S κ c₀ : ℝ} (C : WidthCertificate Z S κ c₀) :
    LambdaR Z.γ = 0 ↔ RiemannHypothesis :=
  lambdaR_eq_zero_iff_RH Z (admissible_of_certificate Z hEF hB C)

/-- The verified range of a width certificate, from Theorem V at `σ = S`. -/
theorem verified_of_theoremV (Z : Spectrum ι) {ϑ E G : ℝ → ℝ} {H S γ₁ d₁ G₁ μs tG : ℝ}
    (hH : 2 * Real.pi ≤ H)
    (hPT : PlattTrudgian Z H) (hC : TrudgianWindowCount Z nuTrudgian H)
    (hTS : TrudgianS Z ϑ E tG) (hθ : ThetaIncrement ϑ E G tG H)
    (hGpos : ∀ T, tG ≤ T → 0 ≤ G T) (hanti : AntitoneOn G (Set.Ici tG)) (htG : 0 ≤ tG)
    (hGt : G tG / 2 ≤ γ₁) (hlow : LowZeros Z H γ₁ (tG + G tG / 2))
    (hstart : tG ≤ H - d₁ - G₁ - 1) (hG₁ : G (H - d₁ - G₁ - 1) ≤ G₁)
    (hS : 0 < S) (hγ₁ : 0 ≤ γ₁) (hd₁0 : 0 ≤ d₁) (hμs0 : 0 ≤ μs)
    (hd₁ : thmQV_R nuTrudgian H d₁ γ₁ S < 1)
    (hμs : thmQV_R nuTrudgian H μs (thmQV_Dmu G₁ μs) S < 1) :
    ∀ c, |c| ≤ H - μs → 0 < k Z.γ S c := fun c hc =>
  thmQV_theoremV_paper Z hH hPT hC hTS hθ hGpos hanti htG hGt hlow hstart hG₁ hS hγ₁ hd₁0 hμs0 hd₁ hμs
    c hc S hS le_rfl

/-! ## `G` decreases: the concrete Trudgian form -/

/-- `E(T) = a log T + b log log T + e`, with Trudgian's letters. -/
noncomputable def trudE (T : ℝ) : ℝ := 0.112 * Real.log T + 0.278 * Real.log (Real.log T) + 2.51

/-- `G(T) = 4π E(T) / log(T/2π)`. -/
noncomputable def trudG (T : ℝ) : ℝ := 4 * Real.pi * trudE T / Real.log (T / (2 * Real.pi))

lemma two_pi_gt_e : Real.exp 1 < 2 * Real.pi := by
  have h1 := Real.exp_one_lt_d9
  have h2 := Real.pi_gt_three
  linarith

/-- `G > 0` above `2π`. -/
theorem trudG_pos {T : ℝ} (hT : 2 * Real.pi < T) : 0 < trudG T := by
  have hpi := Real.pi_pos
  have hT0 : 0 < T := by linarith
  have hl : 1 < Real.log T := by
    rw [Real.lt_log_iff_exp_lt hT0]
    linarith [two_pi_gt_e]
  have hll : 0 < Real.log (Real.log T) := Real.log_pos hl
  have hL : 0 < Real.log (T / (2 * Real.pi)) :=
    Real.log_pos ((one_lt_div (by positivity)).mpr hT)
  unfold trudG trudE
  positivity

/-- **`G` decreases above `2π`.** -/
theorem trudG_antitone {t : ℝ} (ht : 2 * Real.pi < t) : AntitoneOn trudG (Set.Ici t) := by
  have hpi := Real.pi_pos
  have hk0 : 0 < Real.log (2 * Real.pi) := Real.log_pos (by linarith [Real.pi_gt_three])
  have key : ∀ T : ℝ, 2 * Real.pi < T →
      HasDerivAt trudG (4 * Real.pi *
        (((0.112 * (1 / T) + 0.278 * (1 / T / Real.log T)) * Real.log (T / (2 * Real.pi))
          - trudE T * (1 / T)) / Real.log (T / (2 * Real.pi)) ^ 2)) T := by
    intro T hT
    have hT0 : 0 < T := by linarith
    have hl : 1 < Real.log T := by
      rw [Real.lt_log_iff_exp_lt hT0]
      linarith [two_pi_gt_e]
    have hL : 0 < Real.log (T / (2 * Real.pi)) :=
      Real.log_pos ((one_lt_div (by positivity)).mpr hT)
    have h1 : HasDerivAt Real.log (1 / T) T := by simpa using Real.hasDerivAt_log hT0.ne'
    have h2 : HasDerivAt (fun x => Real.log (Real.log x)) (1 / T / Real.log T) T :=
      h1.log (by linarith)
    have hE : HasDerivAt trudE (0.112 * (1 / T) + 0.278 * (1 / T / Real.log T)) T := by
      unfold trudE
      exact ((h1.const_mul 0.112).fun_add (h2.const_mul 0.278)).add_const 2.51
    have hLd : HasDerivAt (fun x => Real.log (x / (2 * Real.pi))) (1 / T) T := by
      have e : (fun x => Real.log (x / (2 * Real.pi))) =ᶠ[nhds T]
          fun x => Real.log x - Real.log (2 * Real.pi) := by
        filter_upwards [lt_mem_nhds hT0] with x hx
        rw [Real.log_div hx.ne' (by positivity)]
      exact (h1.sub_const _).congr_of_eventuallyEq e
    have := (hE.fun_div hLd hL.ne').const_mul (4 * Real.pi)
    unfold trudG
    simpa [mul_div_assoc] using this
  refine antitoneOn_of_deriv_nonpos (convex_Ici t) ?_ ?_ ?_
  · intro T hT
    exact (key T (lt_of_lt_of_le ht hT)).continuousAt.continuousWithinAt
  · intro T hT
    rw [interior_Ici] at hT
    exact (key T (ht.trans hT)).differentiableAt.differentiableWithinAt
  · intro T hT
    rw [interior_Ici] at hT
    have hT2 : 2 * Real.pi < T := ht.trans hT
    rw [(key T hT2).deriv]
    have hT0 : 0 < T := by linarith
    have hl : 1 < Real.log T := by
      rw [Real.lt_log_iff_exp_lt hT0]
      linarith [two_pi_gt_e]
    have hl0 : 0 < Real.log T := by linarith
    have hll : 0 < Real.log (Real.log T) := Real.log_pos hl
    have hL : 0 < Real.log (T / (2 * Real.pi)) :=
      Real.log_pos ((one_lt_div (by positivity)).mpr hT2)
    have hLe : Real.log (T / (2 * Real.pi)) = Real.log T - Real.log (2 * Real.pi) :=
      Real.log_div hT0.ne' (by positivity)
    have hnum : (0.112 * (1 / T) + 0.278 * (1 / T / Real.log T)) * Real.log (T / (2 * Real.pi))
        - trudE T * (1 / T) ≤ 0 := by
      have hratio : Real.log (T / (2 * Real.pi)) / Real.log T ≤ 1 := by
        rw [div_le_one hl0, hLe]; linarith
      have e : (0.112 * (1 / T) + 0.278 * (1 / T / Real.log T)) * Real.log (T / (2 * Real.pi))
          - trudE T * (1 / T)
          = (1 / T) * (0.112 * Real.log (T / (2 * Real.pi))
              + 0.278 * (Real.log (T / (2 * Real.pi)) / Real.log T) - trudE T) := by
        field_simp
      rw [e]
      apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
      unfold trudE
      rw [hLe] at hratio ⊢
      nlinarith
    have : 4 * Real.pi * (((0.112 * (1 / T) + 0.278 * (1 / T / Real.log T)) * Real.log (T / (2 * Real.pi))
        - trudE T * (1 / T)) / Real.log (T / (2 * Real.pi)) ^ 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (div_nonpos_of_nonpos_of_nonneg hnum (by positivity))
    exact this

/-! ## Lemma W′: growth in `S` -/

/-- The term `n = 2` of `B(S)`, without its cosine. -/
lemma primeTerm_two (S : ℝ) :
    primeTerm S 0 2 = Real.log 2 / Real.sqrt 2 * Real.exp (-(S ^ 2 * Real.log 2 ^ 2) / 4) := by
  rw [primeTerm_zero_eq]
  have : ArithmeticFunction.vonMangoldt 2 = Real.log 2 := by
    rw [ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
    norm_num
  push_cast
  rw [this]

/-- `B(S₁) − B(S₂)` is at least the same difference on `n = 2`. -/
lemma primeB_diff_ge {S₁ S₂ : ℝ} (h1 : 0 < S₁) (h12 : S₁ ≤ S₂) :
    primeTerm S₁ 0 2 - primeTerm S₂ 0 2 ≤ primeB S₁ - primeB S₂ := by
  classical
  have h2 : 0 < S₂ := lt_of_lt_of_le h1 h12
  have hs1 := (summable_primeTerm_zero h1).hasSum
  have hs2 := (summable_primeTerm_zero h2).hasSum
  have hd := hs1.sub hs2
  have hsingle : HasSum (fun n : ℕ => if n = 2 then primeTerm S₁ 0 2 - primeTerm S₂ 0 2 else 0)
      (primeTerm S₁ 0 2 - primeTerm S₂ 0 2) := hasSum_ite_eq 2 _
  refine hasSum_le (fun n => ?_) hsingle hd
  by_cases hn : n = 2
  · subst hn; simp
  · simp only [hn, if_false]
    have ha : ∀ {A B : ℝ}, 0 < A → A ≤ B → primeTerm B 0 n ≤ primeTerm A 0 n := by
      intro A B hA hAB
      rw [primeTerm_zero_eq, primeTerm_zero_eq]
      apply mul_le_mul_of_nonneg_left _
        (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _))
      apply Real.exp_le_exp.mpr
      have : A ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ hA.le hAB 2
      have := mul_le_mul_of_nonneg_right this (sq_nonneg (Real.log n))
      linarith
    linarith [ha h1 h12]

/-- **Lemma W′.** On an interval of widths where the gain of `n = 2` beats the loss of the bracket,
`Φ(S, c) = A_κ(S, c) − 2B(S)` grows strictly in `S`. The numerical comparison is `hgain`. -/
theorem lemma_W_prime {a e κ c S₁ S₂ : ℝ} (_he : e < 1) (hS₁ : 0 < S₁) (h12 : S₁ < S₂)
    (hx : ∀ S ∈ Set.Icc S₁ S₂, 0 < c - κ * S)
    (hgain : ∀ S ∈ Set.Icc S₁ S₂,
      (1 - e) * κ * (1 / (c - κ * S) + 1 / (c - κ * S) ^ 2)
        < S * (Real.log 2 ^ 3 / Real.sqrt 2) * Real.exp (-(S ^ 2 * Real.log 2 ^ 2) / 4)) :
    fine a e (c - κ * S₁) - 2 * primeB S₁ < fine a e (c - κ * S₂) - 2 * primeB S₂ := by
  let h : ℝ → ℝ := fun S => fine a e (c - κ * S) - 2 * primeTerm S 0 2
  have hder : ∀ S ∈ Set.Icc S₁ S₂, HasDerivAt h
      (-((1 - e) * κ * (1 / (c - κ * S) + 1 / (c - κ * S) ^ 2))
        + S * (Real.log 2 ^ 3 / Real.sqrt 2) * Real.exp (-(S ^ 2 * Real.log 2 ^ 2) / 4)) S := by
    intro S hS
    have hxp := hx S hS
    have hxd : HasDerivAt (fun s : ℝ => c - κ * s) (-κ) S := by
      simpa using ((hasDerivAt_id S).const_mul κ).const_sub c
    have hlog : HasDerivAt (fun s : ℝ => Real.log (c - κ * s)) (-κ / (c - κ * S)) S :=
      hxd.log hxp.ne'
    have hinv : HasDerivAt (fun s : ℝ => 1 / (c - κ * s)) (κ / (c - κ * S) ^ 2) S := by
      have := (hasDerivAt_const S (1 : ℝ)).fun_div hxd hxp.ne'
      convert this using 1
      ring
    have hexpd : HasDerivAt (fun s : ℝ => Real.exp (-(s ^ 2 * Real.log 2 ^ 2) / 4))
        (Real.exp (-(S ^ 2 * Real.log 2 ^ 2) / 4) * (-(2 * S * Real.log 2 ^ 2) / 4)) S := by
      have hq : HasDerivAt (fun s : ℝ => -(s ^ 2 * Real.log 2 ^ 2) / 4)
          (-(2 * S * Real.log 2 ^ 2) / 4) S := by
        have := ((hasDerivAt_pow 2 S).mul_const (Real.log 2 ^ 2)).neg.div_const 4
        convert this using 1
        simp
      exact hq.exp
    have hpi := Real.pi_pos
    have hl1 : HasDerivAt (fun s : ℝ => Real.log ((c - κ * s) / (2 * Real.pi)))
        ((-κ / (2 * Real.pi)) / ((c - κ * S) / (2 * Real.pi))) S :=
      (hxd.div_const _).log (by positivity)
    have hl2 : HasDerivAt (fun s : ℝ => Real.log ((c - κ * s) / 2))
        ((-κ / 2) / ((c - κ * S) / 2)) S :=
      (hxd.div_const _).log (by positivity)
    have hfun : h = fun s => Real.log ((c - κ * s) / (2 * Real.pi)) - 1 / (c - κ * s)
        - (Real.log ((c - κ * s) / 2) - 1 / (c - κ * s) + a + 1) * e
        - 2 * (Real.log 2 / Real.sqrt 2 * Real.exp (-(s ^ 2 * Real.log 2 ^ 2) / 4)) := by
      funext s
      simp only [h, fine, primeTerm_two]
    have hall := ((hl1.fun_sub hinv).fun_sub (((hl2.fun_sub hinv).add_const a).add_const 1
      |>.mul_const e)).fun_sub ((hexpd.const_mul (Real.log 2 / Real.sqrt 2)).const_mul 2)
    rw [hfun]
    convert hall using 1
    have hs2 : Real.sqrt 2 ≠ 0 := by positivity
    have hxne := hxp.ne'
    field_simp
    ring
  have hmono : StrictMonoOn h (Set.Icc S₁ S₂) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc S₁ S₂) ?_ ?_
    · intro S hS
      exact (hder S hS).continuousAt.continuousWithinAt
    · intro S hS
      have hS' := interior_subset hS
      rw [(hder S hS').deriv]
      linarith [hgain S hS']
  have hlt := hmono (Set.left_mem_Icc.mpr h12.le) (Set.right_mem_Icc.mpr h12.le) h12
  have hb := primeB_diff_ge hS₁ h12.le
  simp only [h] at hlt
  linarith


/-! ## The two implications, with nothing of the conclusion among their hypotheses -/

/-- **`S_W`, as an implication.** Theorem V at `σ = S` with the concrete `G`, and the bracket at
`H − μ*`: the classical inputs are `ExplicitFormula`, `BinetBound` (a theorem in `ClauseC`), `PlattTrudgian`,
`TrudgianWindowCount`, `TrudgianS`; the certified ones are `ThetaIncrement`, `LowZeros`, `hGt`,
`hG₁`, `hd₁`, `hμs`, `hbr`. -/
theorem lambdaR_le_S_W (Z : Spectrum ι) (hEF : ExplicitFormula Z) (hB : BinetBound)
    {ϑ : ℝ → ℝ} {H S κ γ₁ d₁ G₁ μs tG : ℝ} (hH : 2 * Real.pi ≤ H)
    (hPT : PlattTrudgian Z H) (hC : TrudgianWindowCount Z nuTrudgian H)
    (hTS : TrudgianS Z ϑ trudE tG) (hθ : ThetaIncrement ϑ trudE trudG tG H)
    (htG : 2 * Real.pi < tG)
    (hGt : trudG tG / 2 ≤ γ₁) (hlow : LowZeros Z H γ₁ (tG + trudG tG / 2))
    (hstart : tG ≤ H - d₁ - G₁ - 1) (hG₁ : trudG (H - d₁ - G₁ - 1) ≤ G₁)
    (hS : 0 < S) (hγ₁ : 0 ≤ γ₁) (hd₁0 : 0 ≤ d₁) (hμs0 : 0 ≤ μs)
    (hd₁ : thmQV_R nuTrudgian H d₁ γ₁ S < 1)
    (hμs : thmQV_R nuTrudgian H μs (thmQV_Dmu G₁ μs) S < 1)
    (hκ : 1 ≤ κ) (hdom : 2 ≤ (H - μs) - κ * S)
    (hbr : 0 < bracket S κ (H - μs) - 2 * primeB S) : LambdaR Z.γ ≤ S := by
  have hpi := Real.pi_pos
  have hV := verified_of_theoremV Z hH hPT hC hTS hθ
    (fun T hT => (trudG_pos (lt_of_lt_of_le htG hT)).le) (trudG_antitone htG)
    (by linarith) hGt hlow hstart hG₁ hS hγ₁ hd₁0 hμs0 hd₁ hμs
  exact lambdaR_le_of_certificate Z hEF hB
    { width := hS, kappa := hκ, domain := hdom, verified := hV, bracket := hbr }

/-- **`S_N`, as an implication.** The same, with the signed bracket on the slices of `[H − μ*, C]`.
`hslices` is the output of the enumeration and of the balls. -/
theorem lambdaR_le_S_N (Z : Spectrum ι) (hEF : ExplicitFormula Z) (hB : BinetBound)
    {ϑ : ℝ → ℝ} {H S κ γ₁ d₁ G₁ μs tG C : ℝ} (hH : 2 * Real.pi ≤ H)
    (hPT : PlattTrudgian Z H) (hC : TrudgianWindowCount Z nuTrudgian H)
    (hTS : TrudgianS Z ϑ trudE tG) (hθ : ThetaIncrement ϑ trudE trudG tG H)
    (htG : 2 * Real.pi < tG)
    (hGt : trudG tG / 2 ≤ γ₁) (hlow : LowZeros Z H γ₁ (tG + trudG tG / 2))
    (hstart : tG ≤ H - d₁ - G₁ - 1) (hG₁ : trudG (H - d₁ - G₁ - 1) ≤ G₁)
    (hS : 0 < S) (hγ₁ : 0 ≤ γ₁) (hd₁0 : 0 ≤ d₁) (hμs0 : 0 ≤ μs)
    (hd₁ : thmQV_R nuTrudgian H d₁ γ₁ S < 1)
    (hμs : thmQV_R nuTrudgian H μs (thmQV_Dmu G₁ μs) S < 1)
    (hκ : 1 ≤ κ) (hdom : 2 ≤ (H - μs) - κ * S) (horder : H - μs ≤ C)
    (htop : 0 < bracket S κ C - 2 * primeB S)
    (hslices : ∀ c, H - μs ≤ c → c ≤ C → ∃ lo : ℝ, H - μs ≤ lo ∧ lo ≤ c ∧ ∃ P : Finset ℕ,
      0 < bracket S κ lo - 2 * primeB S
        + 2 * ∑ n ∈ P, primeTerm S 0 n * (1 - Real.cos (c * Real.log n))) :
    LambdaR Z.γ ≤ S := by
  have hpi := Real.pi_pos
  have hV := verified_of_theoremV Z hH hPT hC hTS hθ
    (fun T hT => (trudG_pos (lt_of_lt_of_le htG hT)).le) (trudG_antitone htG)
    (by linarith) hGt hlow hstart hG₁ hS hγ₁ hd₁0 hμs0 hd₁ hμs
  exact lambdaR_le_of_slices Z hEF hB
    { width := hS, kappa := hκ, domain := hdom, verified := hV, top := htop, order := horder,
      slices := hslices }


/-! ## The defect does not grow -/

/-- **The defect of Corollary H.1.** If `k_{S₁} ≥ −D·S₁` everywhere, then `k_{S₂} ≥ −D·S₂` everywhere
for `S₂ > S₁`: `D(S) = sup_c max(0, −k_S(c)/S)` does not grow. When the integral of Lemma H does not
converge, Lean's convention gives `k_{S₂}(c) = 0`, which also satisfies the bound. -/
theorem defect_mono (Z : Spectrum ι) {S₁ S₂ D : ℝ} (h₁ : 0 < S₁) (h₁₂ : S₁ < S₂) (hD : 0 ≤ D)
    (hb : ∀ c, -D * S₁ ≤ k Z.γ S₁ c) : ∀ c, -D * S₂ ≤ k Z.γ S₂ c := by
  intro c
  have hS₂0 : 0 < S₂ := h₁.trans h₁₂
  have hσsq : 0 < S₂ ^ 2 - S₁ ^ 2 := by nlinarith
  have hσ : 0 < Real.sqrt (S₂ ^ 2 - S₁ ^ 2) := Real.sqrt_pos.mpr hσsq
  have hS₂ : Real.sqrt (S₁ ^ 2 + (Real.sqrt (S₂ ^ 2 - S₁ ^ 2)) ^ 2) = S₂ := by
    rw [Real.sq_sqrt hσsq.le, add_sub_cancel, Real.sqrt_sq hS₂0.le]
  have hs := emergence_semigroup Z S₁ (Real.sqrt (S₂ ^ 2 - S₁ ^ 2)) c h₁ hσ
  rw [hS₂] at hs
  rw [hs]
  set σ := Real.sqrt (S₂ ^ 2 - S₁ ^ 2) with hσdef
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hcoef : 0 < S₂ / (Real.sqrt Real.pi * S₁ * σ) := by positivity
  have hb0 : 0 < (σ ^ 2)⁻¹ := by positivity
  have hw : (fun c' : ℝ => Real.exp (-((c' - c) ^ 2) / σ ^ 2))
      = fun c' : ℝ => (fun y : ℝ => Real.exp (-(σ ^ 2)⁻¹ * y ^ 2)) (c' - c) := by
    funext c'
    congr 1
    field_simp
  have hwint : MeasureTheory.Integrable (fun c' : ℝ => Real.exp (-((c' - c) ^ 2) / σ ^ 2)) := by
    rw [hw]
    exact (integrable_exp_neg_mul_sq hb0).comp_sub_right c
  have hval : ∫ c' : ℝ, Real.exp (-((c' - c) ^ 2) / σ ^ 2) = Real.sqrt Real.pi * σ := by
    rw [hw, MeasureTheory.integral_sub_right_eq_self (fun y : ℝ => Real.exp (-(σ ^ 2)⁻¹ * y ^ 2)) c,
      integral_gaussian, div_inv_eq_mul, Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq hσ.le]
  by_cases hI : MeasureTheory.Integrable (fun c' : ℝ => k Z.γ S₁ c' * Real.exp (-((c' - c) ^ 2) / σ ^ 2))
  · have hlow : -D * S₁ * (Real.sqrt Real.pi * σ)
        ≤ ∫ c' : ℝ, k Z.γ S₁ c' * Real.exp (-((c' - c) ^ 2) / σ ^ 2) := by
      rw [← hval, ← MeasureTheory.integral_const_mul]
      exact MeasureTheory.integral_mono (hwint.const_mul _) hI
        fun x => mul_le_mul_of_nonneg_right (hb x) (Real.exp_pos _).le
    have hm := mul_le_mul_of_nonneg_left hlow hcoef.le
    have e : S₂ / (Real.sqrt Real.pi * S₁ * σ) * (-D * S₁ * (Real.sqrt Real.pi * σ)) = -D * S₂ := by
      field_simp
    rw [e] at hm
    exact hm
  · rw [MeasureTheory.integral_undef hI, mul_zero]
    nlinarith

end Topimatic.EmergenceBound

