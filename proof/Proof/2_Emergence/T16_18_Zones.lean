/- Principal attachment: T16; location: Proof.
Used by the 33 anchors: none (outside the closure of the 33 anchors).
Role: support of T16, attached to its link of the schema path; not a proved step of the path. -/
import Proof.«5_The_P_cycle».«54_Almost_all_centres».T06_01_ExceptionalMeasure
import Proof.«8_AF».AF_11_AdmissibleWidth
import Proof.«5_The_P_cycle».«51_Barrier_for_upper_bounds».T04_01_PropositionN

/-! No hypothesis on the zeros.
T16, `Λ_R = 0`, reduced to one compact zone per width.

`Λ_R` is the smallest width from which every translate has nonnegative smoothed density. Theorem W gives,
at fixed width, `k_S(c) > 0` once `c` is large enough (`AlmostAllAlign.k_pos_eventually`);
`k_S` is even. Hence:

  * `zone_compact`: for every width `S > 0` there is a height `C` such that
      `(∀ c, |c| ≤ C → 0 ≤ k_S(c))  ⟹  Λ_R ≤ S`.
    A counterexample at width `S` can only live in `[−C, C]`: this is the zone.
  * `rh_iff_zones`: there is a function `C` such that
      `RH  ⇔  ∀ S > 0, ∀ c, |c| ≤ C(S) → 0 ≤ k_S(c)`.
    The hypothesis becomes a sequence of statements on compact sets, one per width.

Not stated here: that the zones are clean. At each width this is a statement that a finite
computation can establish if it is true; "for every width" remains the hypothesis. -/

noncomputable section

open Filter

namespace Topimatic.ZoneT16

variable {ι : Type*}

/-- **The zone is compact.** -/
theorem zone_compact (Z : Spectrum ι) {S : ℝ} (hS : 0 < S) :
    ∃ C : ℝ, 0 ≤ C ∧ ((∀ c, |c| ≤ C → 0 ≤ k Z.γ S c) → LambdaR Z.γ ≤ S) := by
  have hEF := HandChain.explicitFormula_all Z
  obtain ⟨C, hC⟩ := eventually_atTop.mp
    (AlmostAllAlign.k_pos_eventually Z hEF (κ := 1) le_rfl hS)
  refine ⟨max C 0, le_max_right _ _, fun h => EmergenceBound.lambdaR_le hS fun c => ?_⟩
  by_cases hc : |c| ≤ max C 0
  · exact h c hc
  · have hlt : max C 0 < |c| := not_le.mp hc
    have hpos : 0 < k Z.γ S |c| := hC |c| ((le_max_left _ _).trans hlt.le)
    rcases abs_cases c with ⟨e, -⟩ | ⟨e, -⟩
    · rw [e] at hpos; exact hpos.le
    · rw [e, EmergenceBound.k_even Z hEF hS] at hpos; exact hpos.le

/-- **RH, zone by zone.** -/
theorem rh_iff_zones (Z : Spectrum ι) :
    ∃ C : ℝ → ℝ, RiemannHypothesis ↔ ∀ S, 0 < S → ∀ c, |c| ≤ C S → 0 ≤ k Z.γ S c := by
  classical
  refine ⟨fun S => if h : 0 < S then Classical.choose (zone_compact Z h) else 0, ?_⟩
  constructor
  · intro hRH S hS c _
    exact (implicationIII_iff_RH Z).mpr hRH S hS c
  · intro h
    apply (AdmissibleWidth.lambdaR_eq_zero_iff_RH Z).mp
    have hle : ∀ S, 0 < S → LambdaR Z.γ ≤ S := by
      intro S hS
      have hspec := (Classical.choose_spec (zone_compact Z hS)).2
      apply hspec
      intro c hc
      have h' : |c| ≤ (if h : 0 < S then Classical.choose (zone_compact Z h) else 0) := by
        rw [dif_pos hS]; exact hc
      exact h S hS c h'
    have h0 : 0 ≤ LambdaR Z.γ := Real.sInf_nonneg fun S hS => hS.1.le
    by_contra hne
    have hpos : 0 < LambdaR Z.γ := lt_of_le_of_ne h0 (Ne.symm hne)
    have := hle (LambdaR Z.γ / 2) (by positivity)
    linarith

/-- **T16, in its exact form.** Theorem W bounds `k` below by bounding the primes in absolute
value by `B(S)`. With the signed sum `primeSum S c` the bound becomes an equality
(`smoothedDensity_by_primes`), and RH is its positivity: at every width and every centre, the signed
prime sum stays below the archimedean place and the poles. -/
theorem rh_iff_signed_W (Z : Spectrum ι) :
    RiemannHypothesis ↔ ∀ S, 0 < S → ∀ c : ℝ,
      S / Real.sqrt Real.pi * primeSum S c
        ≤ poleTerm S c + archTerm S c - S / (2 * Real.sqrt Real.pi) * Real.log Real.pi := by
  have hEF := HandChain.explicitFormula_all Z
  rw [← implicationIII_iff_RH Z]
  constructor
  · intro h S hS c
    have := h S hS c
    rw [smoothedDensity_by_primes Z hEF S hS c] at this
    unfold primeSum
    linarith
  · intro h S hS c
    rw [smoothedDensity_by_primes Z hEF S hS c]
    have := h S hS c
    unfold primeSum at this
    linarith

end Topimatic.ZoneT16

