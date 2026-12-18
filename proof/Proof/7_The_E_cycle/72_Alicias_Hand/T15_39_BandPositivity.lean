/- Principal attachment: T15; location: Proof.
Used by the 33 anchors: none. Support of T15, read on the edge AF (T15 -> T16), moment 2: from the
primes to the Hand.
To close the Hand in the band `[2√R_ζ(c), S₀(c)]`, the phase of one pair does not suffice: the whole
smoothed density `k_S(c)` must be `≥ 0` in the band. That is the named hypothesis `BandPositivity`.
* `band_floor_below_notch`: with the prime number theorem, the floor of the band falls under every
  fixed notch, eventually in height.
* `hand_closed_of_band`: under `BandPositivity`, the Hand is closed at every notch `δ > 0`, above a
  height that depends on `δ`.
* `band_of_implIII`: Implication III gives `BandPositivity`.
* `sqrtR_lt_golden_mul_S0W`, `golden_notch_of_certs`: with two certified numbers (`S2BGoldenCert`,
  `S0At5e8Cert`, named hypotheses, never axioms), `√R_ζ(c) < ((3 − √5)/2) · S₀(c)` for `c ≥ 5·10⁸`,
  and under `BandPositivity` the Hand is closed at the notch `(3 − √5)/2` above `5·10⁸`. The notch
  `(3 − √5)/2` is used here as a width bound under certified numbers; that this value is the unique
  crossing of the passage from the point to the circle is proved in AF_25 (`passage_crossing`); its
  use as a bound for the band is the author's reading. On widths only: no zero is excluded.
So `RH ⇒ BandPositivity ⇒ the Hand closed at every notch above heights`; the hypothesis is not
weaker than what it closes; no new equivalence to RH is stated. -/
import Proof.«5_The_P_cycle».«51_Barrier_for_upper_bounds».T04_09_ExactNotch
import Proof.«5_The_P_cycle».«51_Barrier_for_upper_bounds».T04_14_IndexDecreasing

noncomputable section

namespace Topimatic.BandFromPrimes

section BandPositivity

open Topimatic Topimatic.SignW Topimatic.NPrimeExact

variable {ι : Type*}

/-- The radius of the wheel at height `c`: `R_ζ(c) = 1/log(c/2π)`. -/
def wheelRadius (c : ℝ) : ℝ := 1 / Real.log (c / (2 * Real.pi))

/-- **The floor of the band falls under every notch** (prime number theorem). For every `δ > 0`,
eventually in `c`, `2√R_ζ(c) ≤ 2δ S₀(c)`. From `S0W_lower` at `ε = 1/2`, `log log c ≤ 2√(log c)`
and `log(c/2π) ≥ (log c)/2`. -/
theorem band_floor_below_notch (hP : PrimeNumberTheorem) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c₀ : ℝ, ∀ c, c₀ ≤ c → 2 * Real.sqrt (wheelRadius c) ≤ 2 * δ * S0W c := by
  obtain ⟨c₁, hc₁⟩ := S0W_lower hP (1 / 2) (by norm_num)
  set M : ℝ := max ((64 / δ ^ 2) ^ 2) 12 with hM
  refine ⟨max (max c₁ 1000) (Real.exp M), fun c hc => ?_⟩
  have hc1 : 1000 ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have hcpos : 0 < c := by linarith
  have hS := hc₁ c (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc)
  have hs0 : 0 < S0W c := S0W_pos hc1
  set L := Real.log c with hLdef
  have hLM : M ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le hcpos]; exact le_trans (le_max_right _ _) hc
  have hL12 : 12 ≤ L := le_trans (le_max_right _ _) hLM
  have hLsq : (64 / δ ^ 2) ^ 2 ≤ L := le_trans (le_max_left _ _) hLM
  have hsL : 64 / δ ^ 2 ≤ Real.sqrt L := by
    have := Real.sqrt_le_sqrt hLsq
    rwa [Real.sqrt_sq (by positivity)] at this
  set ℓ := Real.log L with hℓdef
  have hℓ0 : 0 < ℓ := Real.log_pos (by linarith)
  have hℓ : ℓ ≤ 2 * Real.sqrt L := by
    have h1 : Real.log (Real.sqrt L) ≤ Real.sqrt L - 1 :=
      Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith))
    rw [Real.log_sqrt (by linarith)] at h1
    linarith
  have hpi := Real.pi_pos
  have hlog2pi : Real.log (2 * Real.pi) ≤ 6 := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)
    linarith [Real.pi_lt_d2]
  have hlogc : L / 2 ≤ Real.log (c / (2 * Real.pi)) := by
    rw [Real.log_div hcpos.ne' (by positivity)]; linarith
  have hlogc0 : 0 < Real.log (c / (2 * Real.pi)) := by linarith
  have hR0 : 0 < wheelRadius c := by unfold wheelRadius; positivity
  have hR : 4 * wheelRadius c ≤ 8 / L := by
    unfold wheelRadius
    rw [mul_one_div, div_le_div_iff₀ hlogc0 (by linarith)]
    linarith
  -- `δ² L ≥ 64 √L ≥ 32 ℓ`
  have hδ2 : 0 < δ ^ 2 := by positivity
  have h64 : 64 ≤ δ ^ 2 * Real.sqrt L := by
    rw [div_le_iff₀ hδ2] at hsL; linarith
  have hLL : L = Real.sqrt L * Real.sqrt L := (Real.mul_self_sqrt (by linarith)).symm
  have hsq0 := Real.sqrt_nonneg L
  have h32 : 32 * ℓ ≤ δ ^ 2 * L := by
    have := mul_le_mul_of_nonneg_right h64 hsq0
    rw [hLL]; nlinarith
  have e1 : 8 / L ≤ δ ^ 2 / (4 * ℓ) := by
    rw [div_le_div_iff₀ (by linarith) (by positivity)]; linarith
  -- `S₀(c)² ≥ 1/(16 ℓ)`
  have hq : ((1 - 1 / 2) / (2 * Real.sqrt ℓ)) ^ 2 = 1 / (16 * ℓ) := by
    rw [div_pow, mul_pow, Real.sq_sqrt hℓ0.le]; ring
  have hs2 : 1 / (16 * ℓ) ≤ S0W c ^ 2 := by
    rw [← hq]
    exact pow_le_pow_left₀ (by positivity) hS 2
  have e2 : δ ^ 2 / (4 * ℓ) ≤ (2 * δ * S0W c) ^ 2 := by
    have e3 : δ ^ 2 / (4 * ℓ) = 4 * δ ^ 2 * (1 / (16 * ℓ)) := by field_simp; ring
    rw [e3, show (2 * δ * S0W c) ^ 2 = 4 * δ ^ 2 * S0W c ^ 2 by ring]
    exact mul_le_mul_of_nonneg_left hs2 (by positivity)
  have h4R : 4 * wheelRadius c ≤ (2 * δ * S0W c) ^ 2 := by linarith
  by_contra hcon
  push Not at hcon
  have h0 : 0 ≤ 2 * δ * S0W c := by positivity
  have h5 := mul_self_lt_mul_self h0 hcon
  have h6 := Real.sq_sqrt hR0.le
  nlinarith

/-- **Named hypothesis `BandPositivity`**: the smoothed density is `≥ 0` at every centre above `H`,
at every width from the floor of the band `2√R_ζ(|c|)` up. Above `S₀(|c|)` it is Theorem W; the
new part is the band `[2√R_ζ, S₀)`. Not an axiom; not proved. -/
def BandPositivity (γ : ι → ℂ) (H : ℝ) : Prop :=
  ∀ c : ℝ, H ≤ |c| → ∀ S : ℝ, 2 * Real.sqrt (wheelRadius |c|) ≤ S → 0 ≤ k γ S c

/-- **From T1 to T15, under `BandPositivity`.** With the prime number theorem, `BandPositivity`
closes the Hand at every notch `δ > 0`, above a height that depends on `δ`, with the index of
Theorem W. -/
theorem hand_closed_of_band (hP : PrimeNumberTheorem) {γ : ι → ℂ} {H : ℝ}
    (hBP : BandPositivity γ H) {δ : ℝ} (hδ : 0 < δ) :
    ∃ H' : ℝ, HandClosedAt γ S0W H' δ := by
  obtain ⟨c₀, hc₀⟩ := band_floor_below_notch hP hδ
  refine ⟨max H c₀, ?_⟩
  unfold HandClosedAt PincerAt
  intro c hc S hS
  exact hBP c (le_trans (le_max_left _ _) hc) S
    (le_trans (hc₀ |c| (le_trans (le_max_right _ _) hc)) hS)

/-- **`BandPositivity` is not stronger than RH.** Implication III (`k_S(c) ≥ 0` for every `S > 0`,
equivalent to RH) gives it, above `10³`. -/
theorem band_of_implIII {γ : ι → ℂ} {H : ℝ} (hH : 1000 ≤ H) (h : ImplicationIII γ) :
    BandPositivity γ H := by
  intro c hc S hS
  have hc1 : 1000 ≤ |c| := le_trans hH hc
  have hpi := Real.pi_pos
  have hlog : 0 < Real.log (|c| / (2 * Real.pi)) := by
    apply Real.log_pos
    rw [lt_div_iff₀ (by positivity)]
    nlinarith [Real.pi_lt_d2]
  have hR0 : 0 < wheelRadius |c| := by unfold wheelRadius; positivity
  have hpos : 0 < S := lt_of_lt_of_le (by positivity) hS
  exact h S hpos c

end BandPositivity

section GoldenFromPrimes

open Topimatic Topimatic.Fine Topimatic.EmergenceBound Topimatic.EmergenceWPrime
  Topimatic.EmergenceWDomain Topimatic.EmergenceWSmall Topimatic.SignW

variable {ι : Type*}

/-- The notch `1/φ² = (3 − √5)/2`. -/
def golden : ℝ := (3 - Real.sqrt 5) / 2

/-- `φ⁴/2 = (7 + 3√5)/4 = 3.4270509…`. -/
def phi4Half : ℝ := (7 + 3 * Real.sqrt 5) / 4

/-- **Named hypothesis `S2BGoldenCert`**: `S² B(S) > φ⁴/2` for every `S ∈ (0, 0.61499]`.
Certified outside Lean in Arb balls at 128 bits (public check in
`check/7_The_E_cycle/72_Alicias_Hand/39_Band_positivity`), `N = 10⁷` prime powers. On `(0, 0.43]`, Nair's bound gives
`S²B(S) ≥ G(0.43) = 3.48694`; on `[0.43, 0.61499]`, partial sums and bisection, smallest margin
`0.00311`. No hypothesis on the zeros. Not an axiom. -/
def S2BGoldenCert : Prop := ∀ S ∈ Set.Ioc (0 : ℝ) (61499 / 100000), phi4Half < S ^ 2 * primeB S

/-- **Named hypothesis `S0At5e8Cert`**: `S₀(5·10⁸) ≤ 0.61499`.
Arb balls at 128 bits: `Φ(0.61499, 5·10⁸) ≥ 0.001258 > η`; same public check as `S2BGoldenCert`. Not an axiom. -/
def S0At5e8Cert : Prop := S0W (5 * 10 ^ 8) ≤ 61499 / 100000

lemma log_c_pos {c : ℝ} (hc : 1000 ≤ c) : 0 < Real.log (c / (2 * Real.pi)) := by
  apply Real.log_pos
  rw [lt_div_iff₀ (by positivity)]
  nlinarith [Real.pi_lt_d2]

lemma S0W_pos' {c : ℝ} (hc : 1000 ≤ c) : 0 < S0W c :=
  lt_of_lt_of_le (inv_log_pos hc) (S0W_spec hc).1.1

/-- **The exact inequality at the index**: for
`c ≥ 10³`, `log(c/2π) > 2B(S₀(c))`. From `S0W_spec`; no hypothesis. -/
theorem log_gt_two_primeB {c : ℝ} (hc : 1000 ≤ c) :
    2 * primeB (S0W c) < Real.log (c / (2 * Real.pi)) := by
  obtain ⟨hS, hΦ⟩ := S0W_spec hc
  have hS0 := S0W_pos' hc
  have heta := etaW_pos hc
  have hpi := Real.pi_pos
  set S := S0W c with hSdef
  set x := c - 6 * S with hxdef
  have hx : 964 ≤ x := by rw [hxdef]; linarith [hS.2]
  have hx0 : 0 < x := by linarith
  have hxc : x ≤ c := by rw [hxdef]; linarith
  unfold Phi at hΦ
  rw [← hxdef] at hΦ
  unfold fine at hΦ
  have hl2 : 0 ≤ Real.log (x / 2) := Real.log_nonneg (by rw [le_div_iff₀ (by norm_num)]; linarith)
  have hinv : 1 / x ≤ 1 := by rw [div_le_one hx0]; linarith
  have hinv0 : 0 < 1 / x := by positivity
  have hbr : 0 ≤ (Real.log (x / 2) - 1 / x + aPsi + 1) * erfcB 6 :=
    mul_nonneg (by linarith [binet_aPsi_nonneg]) (erfcB_nonneg 6)
  have hlog : Real.log (x / (2 * Real.pi)) ≤ Real.log (c / (2 * Real.pi)) :=
    Real.log_le_log (div_pos hx0 (by positivity))
      (div_le_div_of_nonneg_right hxc (by positivity))
  linarith

/-- `golden² · (2 · φ⁴/2) = 1`. -/
lemma golden_sq_mul : golden ^ 2 * (2 * phi4Half) = 1 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  unfold golden phi4Half
  nlinarith

lemma golden_pos : 0 < golden := by
  have h : Real.sqrt 5 < 3 := by
    rw [show (3 : ℝ) = Real.sqrt 9 by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  unfold golden; linarith

/-- Under `S0At5e8Cert`, `S₀(c) ≤ 0.61499` for every `c ≥ 5·10⁸` (`S0W_strictAntiOn`). -/
theorem S0W_le_of_cert (h : S0At5e8Cert) {c : ℝ} (hc : 5 * 10 ^ 8 ≤ c) :
    S0W c ≤ 61499 / 100000 := by
  rcases hc.lt_or_eq with h' | h'
  · exact (S0W_strictAntiOn (by norm_num) h').le.trans h
  · rw [← h']; exact h

/-- **`√R_ζ(c) < ((3 − √5)/2) · S₀(c)` for every `c ≥ 5·10⁸`**, under the two certified numbers.
Equivalently `δ_n(c) > φ⁴/8`. -/
theorem sqrtR_lt_golden_mul_S0W (hB : S2BGoldenCert) (hS : S0At5e8Cert) {c : ℝ}
    (hc : 5 * 10 ^ 8 ≤ c) : Real.sqrt (wheelRadius c) < golden * S0W c := by
  have hc1 : (1000 : ℝ) ≤ c := le_trans (by norm_num) hc
  have hS0 := S0W_pos' hc1
  have hle := S0W_le_of_cert hS hc
  have h2 := hB (S0W c) ⟨hS0, hle⟩
  have hkey := log_gt_two_primeB hc1
  have hL := log_c_pos hc1
  set L := Real.log (c / (2 * Real.pi)) with hLdef
  set S := S0W c with hSdef
  have hS2 : 0 < S ^ 2 := by positivity
  -- `S² L > 2 φ⁴/2`
  have h3 : 2 * phi4Half < S ^ 2 * L := by
    have := mul_lt_mul_of_pos_left hkey hS2
    nlinarith
  have hg := golden_pos
  have hg2 : 0 < golden ^ 2 := by positivity
  have h4 : 1 < golden ^ 2 * S ^ 2 * L := by
    have := mul_lt_mul_of_pos_left h3 hg2
    rw [golden_sq_mul] at this; nlinarith
  have hR : wheelRadius c < (golden * S) ^ 2 := by
    unfold wheelRadius
    rw [← hLdef, div_lt_iff₀ hL]
    nlinarith
  have hgs : 0 ≤ golden * S := by positivity
  calc Real.sqrt (wheelRadius c) < Real.sqrt ((golden * S) ^ 2) :=
        Real.sqrt_lt_sqrt (by unfold wheelRadius; rw [← hLdef]; positivity) hR
    _ = golden * S := Real.sqrt_sq hgs

/-- **The Hand closed at the notch `1/φ²` above `5·10⁸`**, under `BandPositivity` and the two
certified numbers. On widths only: no zero is excluded. -/
theorem golden_notch_of_certs {γ : ι → ℂ} (hBP : BandPositivity γ (5 * 10 ^ 8))
    (hB : S2BGoldenCert) (hS : S0At5e8Cert) :
    HandClosedAt γ S0W (5 * 10 ^ 8) golden := by
  unfold HandClosedAt PincerAt
  intro c hc S hSw
  have h := sqrtR_lt_golden_mul_S0W hB hS hc
  exact hBP c hc S (by nlinarith)

end GoldenFromPrimes

end Topimatic.BandFromPrimes
