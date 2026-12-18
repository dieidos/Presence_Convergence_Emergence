/- Principal attachment: T16; location: Proof.
Used by the 33 anchors: none (outside the closure of the 33 anchors).
Role: support of T16, attached to its link of the schema path; not a proved step of the path. -/
import Proof.«2_Emergence».T16_39_LowCentres
import Proof.«2_Emergence».T16_27_ArchUpper
import Proof.«5_The_P_cycle».«51_Barrier_for_upper_bounds».T04_01_PropositionN

/-! The straddling regime of `Λ₂`, and the assembly of the three ranges.

A pair straddles when its lower centre is below the high range and its upper centre above the low
range. The two centres are then very far apart, and the cross term carries the factor
`E = e^{−h²/S²}`. Three numbers suffice (`LambdaTwo.straddle_of_bounds`): a lower bound on `k` at
each centre, and an upper bound on `|k|` at the midpoint.

  * `abs_k_le`: under the explicit formula, at every centre,
      `|k_S(c)| ≤ 2 e^{(1/4 − c²)/S²} + |arch_S(c)| + (S/2√π)|log π| + (S/√π) B(S)`.
    This is the midpoint upper bound; only the archimedean place remains to be bounded.
  * `straddle_of_formula`: the straddling regime from these three numbers.
  * `straddle_explicit`: the same, with the archimedean place bounded by
    `ArchUpper.abs_archTerm_le`; only two lower bounds and one numerical inequality remain.
  * `k_low_lower`, `straddle_numeric`: both lower bounds proved (verified zeros at the bottom,
    theorem W at the top); the straddling regime then depends only on numerical inequalities.
  * `two_translates_assembled`: the two-translate form is nonnegative at all centres as soon as
    the low range (`LowCentres.low_certificate`), the high range and the straddling regime are
    given on midpoints `m ≥ 0`.

The lower bound at the upper centre is theorem W (`Fine.theorem_W_fine`).
Still hypotheses, to be supplied by certificates: the numerical inequalities of each range. -/

noncomputable section

open Matrix Classical Complex

namespace Topimatic.Straddle

open RigidityFull LowRangeAssembly LambdaTwo

variable {ι : Type*}

/-- **An upper bound on `|k|` at every centre.** -/
theorem abs_k_le (Z : Spectrum ι) (hEF : ExplicitFormula Z) {S : ℝ} (hS : 0 < S) (c : ℝ) :
    |k Z.γ S c| ≤ 2 * Real.exp ((1 / 4 - c ^ 2) / S ^ 2) + |archTerm S c|
      + S / (2 * Real.sqrt Real.pi) * |Real.log Real.pi| + S / Real.sqrt Real.pi * primeB S := by
  have hsp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  rw [smoothedDensity_by_primes Z hEF S hS c]
  have hpole := ClauseC.abs_poleTerm_le S c
  have hprime : |∑' n : ℕ, primeTerm S c n| ≤ primeB S := by
    have hs := summable_primeTerm hS c
    have h1 : |∑' n : ℕ, primeTerm S c n| ≤ ∑' n : ℕ, |primeTerm S c n| := by
      have := norm_tsum_le_tsum_norm (f := primeTerm S c) (by simpa [Real.norm_eq_abs] using hs.abs)
      simpa [Real.norm_eq_abs] using this
    exact h1.trans (Summable.tsum_le_tsum (abs_primeTerm_le S c) hs.abs (summable_primeTerm_zero hS))
  have hq1 : 0 ≤ S / (2 * Real.sqrt Real.pi) := by positivity
  have hq2 : 0 ≤ S / Real.sqrt Real.pi := by positivity
  have t1 : |S / (2 * Real.sqrt Real.pi) * Real.log Real.pi|
      = S / (2 * Real.sqrt Real.pi) * |Real.log Real.pi| := by
    rw [abs_mul, abs_of_nonneg hq1]
  have t2 : |S / Real.sqrt Real.pi * ∑' n : ℕ, primeTerm S c n|
      ≤ S / Real.sqrt Real.pi * primeB S := by
    rw [abs_mul, abs_of_nonneg hq2]
    exact mul_le_mul_of_nonneg_left hprime hq2
  calc |poleTerm S c + archTerm S c - S / (2 * Real.sqrt Real.pi) * Real.log Real.pi
        - S / Real.sqrt Real.pi * ∑' n : ℕ, primeTerm S c n|
      ≤ |poleTerm S c| + |archTerm S c| + |S / (2 * Real.sqrt Real.pi) * Real.log Real.pi|
        + |S / Real.sqrt Real.pi * ∑' n : ℕ, primeTerm S c n| := by
        have a1 := abs_sub (poleTerm S c + archTerm S c - S / (2 * Real.sqrt Real.pi) * Real.log Real.pi)
          (S / Real.sqrt Real.pi * ∑' n : ℕ, primeTerm S c n)
        have a2 := abs_sub (poleTerm S c + archTerm S c)
          (S / (2 * Real.sqrt Real.pi) * Real.log Real.pi)
        have a3 := abs_add_le (poleTerm S c) (archTerm S c)
        linarith
    _ ≤ _ := by rw [t1]; linarith


/-- **The straddling regime, via the explicit formula.** -/
theorem straddle_of_formula (Z : Spectrum ι) (hEF : ExplicitFormula Z) {S m h κa κb A : ℝ}
    (hS : 0 < S) (hκa : 0 ≤ κa) (hκb : 0 ≤ κb)
    (ha : κa ≤ k Z.γ S (m + h)) (hb : κb ≤ k Z.γ S (m - h)) (hA : |archTerm S m| ≤ A)
    (hnum : (Real.exp (-(h ^ 2 / S ^ 2))
        * (2 * Real.exp ((1 / 4 - m ^ 2) / S ^ 2) + A
          + S / (2 * Real.sqrt Real.pi) * |Real.log Real.pi| + S / Real.sqrt Real.pi * primeB S)) ^ 2
        ≤ κa * κb) : Straddle Z S m h :=
  straddle_of_bounds Z hκa hκb ha hb ((abs_k_le Z hEF hS m).trans (by linarith)) hnum

/-- **The straddling regime, with no hypothesis on the archimedean place.** The midpoint upper
bound is explicit: poles, archimedean place (`ArchUpper.abs_archTerm_le`), `log π`, primes. -/
theorem straddle_explicit (Z : Spectrum ι) (hEF : ExplicitFormula Z) {S m h κa κb : ℝ}
    (hS : 0 < S) (hκa : 0 ≤ κa) (hκb : 0 ≤ κb)
    (ha : κa ≤ k Z.γ S (m + h)) (hb : κb ≤ k Z.γ S (m - h))
    (hnum : (Real.exp (-(h ^ 2 / S ^ 2))
        * (2 * Real.exp ((1 / 4 - m ^ 2) / S ^ 2)
          + 1 / (2 * Real.pi) * (((2 + EF7.K0) + EF7.K0 * |m|) * Real.sqrt (Real.pi / (1 / S ^ 2))
            + EF7.K0 * S * Real.sqrt (Real.pi / (1 / (2 * S ^ 2))))
          + S / (2 * Real.sqrt Real.pi) * |Real.log Real.pi| + S / Real.sqrt Real.pi * primeB S)) ^ 2
        ≤ κa * κb) : Straddle Z S m h :=
  straddle_of_formula Z hEF hS hκa hκb ha hb (ArchUpper.abs_archTerm_le hS m) hnum

/-- **The numerical lower bound at the lower centre.** For every centre `b` with
`|b| + 2S ≤ H − d`: `μ_R − ε(S) ≤ k_S(b)`, where `μ_R` is the two-verified-zero margin and `ε(S)`
the far weight. -/
theorem k_low_lower (Z : Spectrum ι) (hEF : ExplicitFormula Z) {G ν : ℝ → ℝ} {tG H G₀ S d : ℝ}
    (hZG : ZeroGap Z G tG H) (hPT : PlattTrudgian Z H) (hC : TrudgianWindowCount Z ν H)
    (htG : 1 ≤ tG) (hG : ∀ t, tG ≤ t → G t ≤ G₀) (hG₀ : 0 ≤ G₀)
    (hS : 0 < S) (hd : S ≤ d) (hdG : tG + 2 * G₀ + 1 ≤ d)
    (hsum : Summable (fun n : ℕ => ν (H + n) * ((1 + 2 * (d + n) ^ 2 / S ^ 2) * Real.exp (-((d + n) ^ 2) / S ^ 2))))
    (b : ℝ) (hb : |b| + 2 * S ≤ H - d) :
    Real.exp (-((2 * tG + G₀) ^ 2 + (tG + 2 * G₀ + 1) ^ 2) / S ^ 2)
          * (1 - Real.exp (-(2 / S))) ^ 2 / 8
        - 4 * (8 * Real.exp (1 / (4 * S ^ 2)) * (1 + (2 * S ^ 2 + 1 / 4) / S ^ 2)
            * ∑' n : ℕ, ν (H + n) * ((1 + 2 * (d + n) ^ 2 / S ^ 2) * Real.exp (-((d + n) ^ 2) / S ^ 2)))
      ≤ k Z.γ S b := by
  have key := LowCentres.low_far_margin Z hZG hPT hC htG hG hG₀ hS hd hdG hsum
    (|b| + S) S (by positivity) le_rfl (by linarith) 0 1
  have hN : Nf S S 0 1 = 1 := by unfold Nf; ring
  have hk : kform Z S (|b| + S) S 0 1 = k Z.γ S |b| := by
    unfold kform
    have e : |b| + S - S = |b| := by ring
    rw [e]; ring
  rw [hN, hk, mul_one] at key
  have heven : k Z.γ S |b| = k Z.γ S b := by
    rcases abs_cases b with ⟨e, -⟩ | ⟨e, -⟩
    · rw [e]
    · rw [e, EmergenceBound.k_even Z hEF hS]
  rw [← heven]
  exact key

/-- **The straddling regime, in numbers.** The lower bound at the upper centre comes from the
W theorem, the one at the lower centre from verified zeros, the midpoint upper bound from the
explicit formula. Only one inequality between these three numbers, and their nonnegativity, remain. -/
theorem straddle_numeric (Z : Spectrum ι) (hEF : ExplicitFormula Z) {G ν : ℝ → ℝ}
    {tG H G₀ S d κ : ℝ}
    (hZG : ZeroGap Z G tG H) (hPT : PlattTrudgian Z H) (hC : TrudgianWindowCount Z ν H)
    (htG : 1 ≤ tG) (hG : ∀ t, tG ≤ t → G t ≤ G₀) (hG₀ : 0 ≤ G₀)
    (hS : 0 < S) (hd : S ≤ d) (hdG : tG + 2 * G₀ + 1 ≤ d)
    (hsum : Summable (fun n : ℕ => ν (H + n) * ((1 + 2 * (d + n) ^ 2 / S ^ 2) * Real.exp (-((d + n) ^ 2) / S ^ 2))))
    (hκ : 0 < κ) (m h : ℝ)
    (hhaut : 2 ≤ m + h - κ * S) (hbas : |m - h| + 2 * S ≤ H - d)
    (hκa : 0 ≤ S / (2 * Real.sqrt Real.pi)
        * (Fine.fine aPsi (erfcB κ) (m + h - κ * S) - 2 * primeB S)
        - 2 * Real.exp ((1 / 4 - (m + h) ^ 2) / S ^ 2))
    (hκb : 0 ≤ Real.exp (-((2 * tG + G₀) ^ 2 + (tG + 2 * G₀ + 1) ^ 2) / S ^ 2)
          * (1 - Real.exp (-(2 / S))) ^ 2 / 8
        - 4 * (8 * Real.exp (1 / (4 * S ^ 2)) * (1 + (2 * S ^ 2 + 1 / 4) / S ^ 2)
            * ∑' n : ℕ, ν (H + n) * ((1 + 2 * (d + n) ^ 2 / S ^ 2) * Real.exp (-((d + n) ^ 2) / S ^ 2))))
    (hnum : (Real.exp (-(h ^ 2 / S ^ 2))
        * (2 * Real.exp ((1 / 4 - m ^ 2) / S ^ 2)
          + 1 / (2 * Real.pi) * (((2 + EF7.K0) + EF7.K0 * |m|) * Real.sqrt (Real.pi / (1 / S ^ 2))
            + EF7.K0 * S * Real.sqrt (Real.pi / (1 / (2 * S ^ 2))))
          + S / (2 * Real.sqrt Real.pi) * |Real.log Real.pi| + S / Real.sqrt Real.pi * primeB S)) ^ 2
        ≤ (S / (2 * Real.sqrt Real.pi)
              * (Fine.fine aPsi (erfcB κ) (m + h - κ * S) - 2 * primeB S)
              - 2 * Real.exp ((1 / 4 - (m + h) ^ 2) / S ^ 2))
          * (Real.exp (-((2 * tG + G₀) ^ 2 + (tG + 2 * G₀ + 1) ^ 2) / S ^ 2)
                * (1 - Real.exp (-(2 / S))) ^ 2 / 8
              - 4 * (8 * Real.exp (1 / (4 * S ^ 2)) * (1 + (2 * S ^ 2 + 1 / 4) / S ^ 2)
                  * ∑' n : ℕ, ν (H + n) * ((1 + 2 * (d + n) ^ 2 / S ^ 2) * Real.exp (-((d + n) ^ 2) / S ^ 2))))) :
    Straddle Z S m h :=
  straddle_explicit Z hEF hS hκa hκb
    (Fine.theorem_W_fine Z hEF ClauseC.binetBound hS hκ hhaut)
    (k_low_lower Z hEF hZG hPT hC htG hG hG₀ hS hd hdG hsum (m - h) hbas) hnum

/-- **The three ranges assembled.** `c₀` is the bottom of the high range, `H − d` the top of the
low range. -/
theorem two_translates_assembled (Z : Spectrum ι) (hEF : ExplicitFormula Z) {S H d c₀ : ℝ}
    (hPT : PlattTrudgian Z H) (hS : 0 < S)
    (hlow : ∀ m h : ℝ, 0 ≤ m → 0 < h → m + h ≤ H - d → LowFar Z S H m h ∨ LowNear Z S H m h)
    (hhigh : ∀ m h : ℝ, 0 ≤ m → 0 < h → c₀ ≤ m - h → High S m h)
    (hstr : ∀ m h : ℝ, 0 ≤ m → 0 < h → m - h < c₀ → H - d < m + h → Straddle Z S m h)
    (m h x y : ℝ) (hh : 0 < h) : 0 ≤ kform Z S m h x y := by
  refine two_translates_of_half_certificate Z hEF hPT hS (fun m h hm hh => ?_) m h x y hh
  rcases le_or_gt c₀ (m - h) with h1 | h1
  · exact Or.inl (hhigh m h hm hh h1)
  · rcases le_or_gt (m + h) (H - d) with h2 | h2
    · rcases hlow m h hm hh h2 with l | l
      · exact Or.inr (Or.inl l)
      · exact Or.inr (Or.inr (Or.inl l))
    · exact Or.inr (Or.inr (Or.inr (hstr m h hm hh h1 h2)))

end Topimatic.Straddle

