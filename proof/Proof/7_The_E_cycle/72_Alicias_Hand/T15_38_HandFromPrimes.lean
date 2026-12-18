/- Principal attachment: T15; location: Proof.
Used by the 33 anchors: none. Support of T15, read on the edge AF (T15 -> T16) in both directions
(`AF_both_ways`, `T16_to_T15`, `T15_to_T16`). T1 is not an edge (`T1_is_isolated`): `T16_to_T1_zeta`
goes through the hinge `zeros_to_primes`.
From the primes to the Hand, by Theorem W.
* `phase_in_band`, `hollow_in_band`, `before_index_in_band`, `void_beyond_one_wheel`: generic, inside
  T15 (clauses (a) and (b) of the Hand, at one wheel).
* `log_gt_two_primeB`, `delta_n_gt_half`, `band_nonempty`: T16 (Theorem W, its index `S0W`) with one
  number read on the primes (`S2BCert`), towards T15.
* `zeta_band_hollow`: the composite T1 -> T16 -> T15, for ζ, at one wheel, on one clause only.
* `defect_seen_in_band`, `aliasing_below_band`, `phase_blind_to_defect`: T15 read against the
  class of Alicia (fixed points of the mirror, `mirrorInv_fixed_iff`), for one isolated pair.
* AF itself, `(15, 16)`, read at two moments: from T16, `T16_to_T15` and `T16_to_T15_zeta_half`;
  from T1, `zeta_band_hollow` then `T15_to_T16`; `AF_both_ways`: the two right-hand sides of
  `EighteenForms.T15` and `EighteenForms.T16` are equivalent, without `RiemannHypothesis`; the
  statement proves neither of them.
Two certified numbers enter as named hypotheses (`S2BCert`, `S0At1000Cert`), never as axioms.
Nothing on the positivity of a pivot, no heredity; no new equivalence to RH. -/
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_01_TwoReadings
import Proof.«5_The_P_cycle».«51_Barrier_for_upper_bounds».T04_14_IndexDecreasing
import Proof.«8_AF».AF_12_Loop4816
import Proof.«8_AF».AF_17_Topimatics
import Proof.«2_Emergence».T16_14_AllLargeWidths

noncomputable section

namespace Topimatic.HandFromPrimes

section HandFromPrimes

open Topimatic Topimatic.Fine Topimatic.EmergenceBound Topimatic.EmergenceWPrime
  Topimatic.EmergenceWDomain Topimatic.EmergenceWSmall Topimatic.SignW

/-! ## (1) Inside T15: a pair at one wheel, in the band `4R ≤ S²` -/

/-- **The phase at one wheel, in the band.** For `R > 0`, `4R ≤ S²` and `0 ≤ δ ≤ 1/2`, the phase
`2θ = 2tδ/S²` at `t = 2πR` lies in `[0, π/2]`. -/
theorem phase_in_band {R S δ : ℝ} (hR : 0 < R) (hS : 4 * R ≤ S ^ 2) (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ 1 / 2) :
    0 ≤ 2 * (2 * Real.pi * R) * δ / S ^ 2 ∧ 2 * (2 * Real.pi * R) * δ / S ^ 2 ≤ Real.pi / 2 := by
  have hpi := Real.pi_pos
  have hS2 : 0 < S ^ 2 := lt_of_lt_of_le (by linarith) hS
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ hS2]
  have hπR : 0 ≤ Real.pi * R := mul_nonneg hpi.le hR.le
  have h1 : 2 * (2 * Real.pi * R) * δ ≤ 2 * Real.pi * R := by
    nlinarith [mul_nonneg hπR (by linarith : (0:ℝ) ≤ 1 - 2 * δ)]
  nlinarith [mul_nonneg hpi.le (by linarith : (0:ℝ) ≤ S ^ 2 - 4 * R)]

/-- **Clause (a): the pair term is not negative.** In the band, the weight of the pair at
one wheel, `f = 2M_S(t) cos 2θ` (`TwoLevels.f`, the pair term of `HandClauses.clause_a`), is
`≥ 0`: the pair lies in the hollow. -/
theorem hollow_in_band {R S δ : ℝ} (hR : 0 < R) (hS : 4 * R ≤ S ^ 2) (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ 1 / 2) : 0 ≤ TwoLevels.f S δ (2 * Real.pi * R) := by
  obtain ⟨h0, h1⟩ := phase_in_band hR hS hδ0 hδ
  unfold TwoLevels.f
  have hc : 0 ≤ Real.cos (2 * (2 * Real.pi * R) * δ / S ^ 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], h1⟩
  positivity

/-- **Clause (b): one wheel is before the Index.** For `δ > 0`, in the band,
`2πR ≤ t_i = πS²/(4δ)`: no pressure at one wheel. -/
theorem before_index_in_band {R S δ : ℝ} (hR : 0 < R) (hS : 4 * R ≤ S ^ 2) (hδ0 : 0 < δ)
    (hδ : δ ≤ 1 / 2) : 2 * Real.pi * R ≤ Real.pi * S ^ 2 / (4 * δ) := by
  have hpi := Real.pi_pos
  rw [le_div_iff₀ (by positivity)]
  have hπR : 0 ≤ Real.pi * R := mul_nonneg hpi.le hR.le
  nlinarith [mul_nonneg hπR (by linarith : (0:ℝ) ≤ 1 - 2 * δ),
    mul_nonneg hpi.le (by linarith : (0:ℝ) ≤ S ^ 2 - 4 * R)]

/-- **Clause (b): the void lies beyond one wheel.** If `t_m` is the void (the hypothesis of
`void_global_max`: `2t_mδ/S² = π/2 + arctan(δ/t_m)`), then `2πR < t_m`. -/
theorem void_beyond_one_wheel {R S δ tm : ℝ} (hR : 0 < R) (hS : 4 * R ≤ S ^ 2) (hδ0 : 0 < δ)
    (hδ : δ ≤ 1 / 2) (htm : 0 < tm)
    (hv : 2 * tm * δ / S ^ 2 = Real.pi / 2 + Real.arctan (δ / tm)) : 2 * Real.pi * R < tm := by
  have hS2 : 0 < S ^ 2 := lt_of_lt_of_le (by linarith) hS
  have hχ : 0 < Real.arctan (δ / tm) := Real.arctan_pos.mpr (by positivity)
  obtain ⟨-, h1⟩ := phase_in_band hR hS hδ0.le hδ
  have h2 : 2 * (2 * Real.pi * R) * δ / S ^ 2 < 2 * tm * δ / S ^ 2 := by linarith
  have h3 := (div_lt_div_iff_of_pos_right hS2).mp h2
  by_contra hcon
  push Not at hcon
  have h4 : 2 * tm * δ ≤ 2 * (2 * Real.pi * R) * δ :=
    mul_le_mul_of_nonneg_right (by linarith) hδ0.le
  linarith

/-! ## (1) For ζ: from the primes, by Theorem W -/

/-- The radius of the wheel at height `c`: `R_ζ(c) = 1/log(c/2π)`. -/
def wheelRadius (c : ℝ) : ℝ := 1 / Real.log (c / (2 * Real.pi))

/-- The neutral defect at the index: `δ_n(c) = S₀(c)²/(8 R_ζ(c))`. -/
def deltaN (c : ℝ) : ℝ := S0W c ^ 2 / (8 * wheelRadius c)

/-- **Named hypothesis `S2BCert`**: `S² B(S) > 2` on `(0, 2.9]`. Certified outside Lean
in Arb balls at 128 bits, Nair's bound on `(0, 0.5]`; public check in
`check/7_The_E_cycle/72_Alicias_Hand/38_Hand_from_primes`. No hypothesis on the zeros. Not an axiom. -/
def S2BCert : Prop := ∀ S ∈ Set.Ioc (0 : ℝ) (29 / 10), 2 < S ^ 2 * primeB S

/-- **Named hypothesis `S0At1000Cert`**: `S₀(10³) ≤ 1.05`. Arb balls at 128 bits: `Φ(21/20, 10³) ≥ 0.00745 > η`,
with `aPsi ≤ 9/2` and `Λ(n) ≤ log n`; same public check as `S2BCert`. Not in Lean; not an axiom. -/
def S0At1000Cert : Prop := S0W 1000 ≤ 21 / 20

lemma log_c_pos {c : ℝ} (hc : 1000 ≤ c) : 0 < Real.log (c / (2 * Real.pi)) := by
  apply Real.log_pos
  rw [lt_div_iff₀ (by positivity)]
  nlinarith [Real.pi_lt_d2]

lemma wheelRadius_pos {c : ℝ} (hc : 1000 ≤ c) : 0 < wheelRadius c := by
  have := log_c_pos hc
  unfold wheelRadius; positivity

lemma S0W_pos' {c : ℝ} (hc : 1000 ≤ c) : 0 < S0W c :=
  lt_of_lt_of_le (inv_log_pos hc) (S0W_spec hc).1.1

/-- `log(c/2π) > 2B(S₀(c))`, from `S0W_spec`, with no hypothesis. -/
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

lemma deltaN_eq {c : ℝ} (hc : 1000 ≤ c) :
    deltaN c = S0W c ^ 2 * Real.log (c / (2 * Real.pi)) / 8 := by
  have hL := log_c_pos hc
  unfold deltaN wheelRadius
  field_simp

theorem S0W_le_of_cert (h : S0At1000Cert) {c : ℝ} (hc : 1000 ≤ c) : S0W c ≤ 21 / 20 := by
  rcases hc.lt_or_eq with h' | h'
  · exact (S0W_strictAntiOn le_rfl h').le.trans h
  · rw [← h']; exact h

/-- `δ_n(c) > 1/2` for every `c ≥ 10³`, under `S2BCert` and `S0At1000Cert`. -/
theorem delta_n_gt_half (hB : S2BCert) (hS : S0At1000Cert) {c : ℝ} (hc : 1000 ≤ c) :
    1 / 2 < deltaN c := by
  have hS0 := S0W_pos' hc
  have hle := S0W_le_of_cert hS hc
  have h2 := hB (S0W c) ⟨hS0, by linarith⟩
  have hkey := log_gt_two_primeB hc
  have hS2 : 0 < S0W c ^ 2 := by positivity
  have h3 := mul_lt_mul_of_pos_left hkey hS2
  rw [deltaN_eq hc]
  nlinarith

/-- The band is not empty: `2√R_ζ(c) < S₀(c)`, under the same two numbers. -/
theorem band_nonempty (hB : S2BCert) (hS : S0At1000Cert) {c : ℝ} (hc : 1000 ≤ c) :
    2 * Real.sqrt (wheelRadius c) < S0W c := by
  have hd := delta_n_gt_half hB hS hc
  have hR := wheelRadius_pos hc
  have hS0 := S0W_pos' hc
  have h4 : 4 * wheelRadius c < S0W c ^ 2 := by
    unfold deltaN at hd
    rw [lt_div_iff₀ (by positivity)] at hd
    linarith
  by_contra hcon
  push Not at hcon
  have h5 := mul_self_le_mul_self hS0.le hcon
  have h6 := Real.sq_sqrt hR.le
  nlinarith

lemma four_R_le_sq {R S : ℝ} (hR : 0 ≤ R) (h : 2 * Real.sqrt R ≤ S) : 4 * R ≤ S ^ 2 := by
  have h0 : 0 ≤ 2 * Real.sqrt R := by positivity
  have h5 := mul_self_le_mul_self h0 h
  have h6 := Real.sq_sqrt hR
  nlinarith

/-- **For ζ, from the primes to the Hand (T1 → T16 → T15, one clause).** Under `S2BCert` and
`S0At1000Cert`, for every `c ≥ 10³`, the band `[2√R_ζ(c), S₀(c)]` is not empty, and at every width
`S ≥ 2√R_ζ(c)`, a pair of defect `δ ∈ [0, 1/2]` placed at one wheel is in the hollow: its weight
`f` is `≥ 0`, and, for `δ > 0`, one wheel is before the Index. A statement on the phase of one pair;
not on `k_S(c)`, not on a pivot. -/
theorem zeta_band_hollow (hB : S2BCert) (hS : S0At1000Cert) {c : ℝ} (hc : 1000 ≤ c) :
    2 * Real.sqrt (wheelRadius c) < S0W c ∧
      ∀ S, 2 * Real.sqrt (wheelRadius c) ≤ S → ∀ δ ∈ Set.Icc (0 : ℝ) (1 / 2),
        0 ≤ TwoLevels.f S δ (2 * Real.pi * wheelRadius c) ∧
        (0 < δ → 2 * Real.pi * wheelRadius c ≤ Real.pi * S ^ 2 / (4 * δ)) := by
  have hR := wheelRadius_pos hc
  refine ⟨band_nonempty hB hS hc, fun S hS2 δ hδ => ?_⟩
  have h4 := four_R_le_sq hR.le hS2
  exact ⟨hollow_in_band hR h4 hδ.1 hδ.2, fun hδ0 => before_index_in_band hR h4 hδ0 hδ.2⟩

/-! ## (2) The class of Alicia, for one isolated pair -/

/-- **In the band, `G₋` sees the defect, and only it.** At one wheel, with `4R ≤ S²` and
`0 ≤ δ ≤ 1/2`: the square of `G₋` on the zero `iδ` of the pair is
`−4M_S(t) sin²(tδ/S²)` (`TwoLevels.squares_on_pair`), and it is `< 0` iff `δ ≠ 0`, that is iff the
zero is not fixed by the mirror (`mirrorInv_fixed_iff`: fixed iff the imaginary part is `0`).
The half phase `tδ/S²` stays in `[0, π/4]`: no aliasing. -/
theorem defect_seen_in_band {R S δ : ℝ} (hR : 0 < R) (hS : 4 * R ≤ S ^ 2) (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ 1 / 2) :
    TwoLevels.Gm S (2 * Real.pi * R) ((δ : ℂ) * Complex.I) ^ 2
        = ((-(4 * Real.exp ((δ ^ 2 - (2 * Real.pi * R) ^ 2) / S ^ 2)
            * Real.sin ((2 * Real.pi * R) * δ / S ^ 2) ^ 2) : ℝ) : ℂ) ∧
      (-(4 * Real.exp ((δ ^ 2 - (2 * Real.pi * R) ^ 2) / S ^ 2)
            * Real.sin ((2 * Real.pi * R) * δ / S ^ 2) ^ 2) < 0 ↔ δ ≠ 0) := by
  have hpi := Real.pi_pos
  have hS2 : 0 < S ^ 2 := lt_of_lt_of_le (by linarith) hS
  have hSne : S ≠ 0 := by
    rintro rfl; norm_num at hS2
  refine ⟨(TwoLevels.squares_on_pair S (2 * Real.pi * R) δ hSne).2, ?_⟩
  constructor
  · intro h hδ0'
    rw [hδ0'] at h
    simp at h
  · intro hne
    have hδp : 0 < δ := lt_of_le_of_ne hδ0 (Ne.symm hne)
    have hθ0 : 0 < (2 * Real.pi * R) * δ / S ^ 2 := by positivity
    have hθ1 : (2 * Real.pi * R) * δ / S ^ 2 < Real.pi := by
      rw [div_lt_iff₀ hS2]
      have hπR : 0 < Real.pi * R := mul_pos hpi hR
      nlinarith [mul_nonneg hπR.le (by linarith : (0:ℝ) ≤ 1 - 2 * δ),
        mul_nonneg hpi.le (by linarith : (0:ℝ) ≤ S ^ 2 - 4 * R)]
    have hsin := Real.sin_pos_of_pos_of_lt_pi hθ0 hθ1
    have : 0 < 4 * Real.exp ((δ ^ 2 - (2 * Real.pi * R) ^ 2) / S ^ 2)
        * Real.sin ((2 * Real.pi * R) * δ / S ^ 2) ^ 2 := by positivity
    linarith

/-- **Below the band, aliasing.** At the width `S = √R < 2√R`, a pair of defect `1/2` placed at one
wheel has half phase `π`: `sin = 0`, and `G₋` does not see it. -/
theorem aliasing_below_band {R : ℝ} (hR : 0 < R) :
    Real.sqrt R < 2 * Real.sqrt R ∧
      Real.sin ((2 * Real.pi * R) * (1 / 2) / Real.sqrt R ^ 2) = 0 := by
  have hs : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR
  refine ⟨by linarith, ?_⟩
  rw [Real.sq_sqrt hR.le]
  have : (2 * Real.pi * R) * (1 / 2) / R = Real.pi := by field_simp
  rw [this, Real.sin_pi]

/-- **The phase sign is blind to the class.** In the band, at one wheel, the zero on the line
(`δ = 0`, fixed by the mirror) and the pair of defect `1/2` (not fixed) both have weight `≥ 0`:
the sign of `f` does not separate them; the sign of `G₋²` does (`defect_seen_in_band`). -/
theorem phase_blind_to_defect {R S : ℝ} (hR : 0 < R) (hS : 4 * R ≤ S ^ 2) :
    0 ≤ TwoLevels.f S 0 (2 * Real.pi * R) ∧ 0 ≤ TwoLevels.f S (1 / 2) (2 * Real.pi * R) :=
  ⟨hollow_in_band hR hS le_rfl (by norm_num), hollow_in_band hR hS (by norm_num) le_rfl⟩

/-! ## (3) AF, read at two moments -/

section AF

variable {ι : Type*}

/-- The right-hand side of `EighteenForms.T15`: the Hand closed at every notch. -/
def M15 (γ : ι → ℂ) (S₀ : ℝ → ℝ) : Prop := ∀ δ : ℝ, 0 < δ → HandClosedAt γ S₀ 0 δ

/-- **Moment 1, from T16: Emergence closes the Hand at every notch**, under `Λ_R = 0`
(`Loop4816.M16`, the right-hand side of `EighteenForms.T16`). Through Implication III:
`Loop4816.implIII_of_M16` (propagation, Lemma H). No hypothesis on the position of the zeros
beyond `M16`. -/
theorem T16_to_T15 (Z : Spectrum ι) {S₀ : ℝ → ℝ} (hS₀ : ∀ c, 0 < S₀ c)
    (h : Loop4816.M16 Z.γ) : M15 Z.γ S₀ := by
  intro δ hδ
  unfold HandClosedAt PincerAt
  intro c _ S hS
  have hpos : 0 < S := lt_of_lt_of_le (mul_pos (mul_pos two_pos hδ) (hS₀ |c|)) hS
  exact Loop4816.implIII_of_M16 Z h S hpos c

/-- **Moment 1, unconditional at notch ½, for ζ.** Theorem W (the anchor of T16) closes the Hand
at notch ½ with its own index, above `10³`: this is `WRange.hand_W_zeta_1000`. -/
theorem T16_to_T15_zeta_half : HandClosedAt ZetaSpectrum.spectrum.γ S0W 1000 (1 / 2) :=
  WRange.hand_W_zeta_1000

/-- **The hinge T16 → T1, for ζ.** The spectral reading of a Gaussian combination equals its
reading by the primes: `TopimaticsDiagram.zeros_to_primes`, the explicit formula proved for ζ. A
reading of the same identity, not an inversion of the bare count. -/
theorem T16_to_T1_zeta (S : ℝ) (hS : 0 < S) (cs : Finset ℝ) (a : ℝ → ℝ) :
    TopimaticsDiagram.spectralReading S cs a = TopimaticsDiagram.arithmeticReading S cs a :=
  TopimaticsDiagram.zeros_to_primes S hS cs a

/-- **Moment 2, AF in its own direction: T15 → T16.** The Hand closed at every notch gives
`Λ_R = 0`: `Loop4816.implIII_of_M4`, then `Loop4816.M16_of_implIII`. -/
theorem T15_to_T16 (Z : Spectrum ι) {S₀ : ℝ → ℝ} (hS₀ : ∀ c, 0 < S₀ c)
    (h : M15 Z.γ S₀) : Loop4816.M16 Z.γ :=
  Loop4816.M16_of_implIII (Loop4816.implIII_of_M4 hS₀ (fun δ hδ _ => h δ hδ))

/-- **AF both ways, at the level of the forms.** The right-hand sides of `EighteenForms.T15` and
`EighteenForms.T16` are equivalent, without `RiemannHypothesis`; assembled from the two
directions above. Like `Loop4816.triangle`, it proves neither side: it transmits the false as
well as the true. Not a new equivalence to RH. -/
theorem AF_both_ways (Z : Spectrum ι) {S₀ : ℝ → ℝ} (hS₀ : ∀ c, 0 < S₀ c) :
    M15 Z.γ S₀ ↔ Loop4816.M16 Z.γ :=
  ⟨T15_to_T16 Z hS₀, T16_to_T15 Z hS₀⟩

end AF

end HandFromPrimes

end Topimatic.HandFromPrimes
