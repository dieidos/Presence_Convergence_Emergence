/- Principal attachment: T15; location: Proof.
Used by the 33 anchors: none. Support of T15, read on the edge T13 -> T15 (the Hand holds the
presence: reach, zones, cycloid) and on the edge T15 -> T14 (the blessed part is not lowered, Schur).
The weight of a pair of defect `δ` at distance `t` from the centre, at width `S`, is
`TwoLevels.f S δ t = 2 e^{(δ² − t²)/S²} cos(2tδ/S²)`.
* Reach: a margin hides a pair whose weight stays under it (`margin_hides_pair`); exclusion forces
  `t² < δ² + S² log(2/κ)` (`exclusion_reach`); a test that does not exclude the double zero on the
  line does not exclude small defects (`small_defect_not_excluded`).
* Zones: in the band a near pair weighs `≥ 0` (`near_pair_nonneg`); a nonnegative new diagonal never
  lowers the blessed part `D − BᵀA⁻¹B` (`blessed_part_not_lowered`); at the Thumb the weight is
  `≤ −2` (`gap_thumb`); far pairs are damped (`far_damped`).
* Cycloid: with `R_p = S²/(2δ)`, `cos 2θ = 1 − y/R_p` (`pairWeight_cycloid`); the cost on the thumb
  side is bounded in `δ` and the height; the pivot survives the Thumb under the named hypothesis
  `ThumbCostBelowMargin` (`pivot_survives_thumb`).
No statement on ζ; no new equivalence to RH. -/
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_01_TwoReadings

noncomputable section

namespace Topimatic.PairWeight

section PorrectionReach

open Real Filter Topology

/-- The Gaussian envelope of the weight. -/
theorem abs_pairWeight_le (S δ t : ℝ) : |TwoLevels.f S δ t| ≤ 2 * exp ((δ ^ 2 - t ^ 2) / S ^ 2) := by
  have hp : (0 : ℝ) < 2 * exp ((δ ^ 2 - t ^ 2) / S ^ 2) := by positivity
  unfold TwoLevels.f
  calc |2 * exp ((δ ^ 2 - t ^ 2) / S ^ 2) * cos (2 * t * δ / S ^ 2)|
      = 2 * exp ((δ ^ 2 - t ^ 2) / S ^ 2) * |cos (2 * t * δ / S ^ 2)| := by
        rw [abs_mul, abs_of_pos hp]
    _ ≤ 2 * exp ((δ ^ 2 - t ^ 2) / S ^ 2) * 1 :=
        mul_le_mul_of_nonneg_left (abs_cos_le_one _) hp.le
    _ = 2 * exp ((δ ^ 2 - t ^ 2) / S ^ 2) := mul_one _

/-! ## (a) A margin hides; exclusion needs an upper bound -/

/-- **A margin hides.** If the value without the pair is at least `μ` and the weight of the pair is
under `μ` in absolute value, the value with the pair stays positive: positivity does not see it. -/
theorem margin_hides_pair {Q₀ w μ : ℝ} (hQ : μ ≤ Q₀) (hw : |w| < μ) : 0 < Q₀ + w := by
  have := neg_abs_le w
  linarith

/-- **Exclusion at one translate.** Let the value of the translate be certified at most `q`, and the
rest of the zero side be at least `ρ`. A pair whose weight exceeds `q − ρ` is excluded: no rest
compatible with both bounds accommodates it. -/
theorem pair_excluded {q ρ w : ℝ} (hw : q - ρ < w) : ¬ ∃ R : ℝ, ρ ≤ R ∧ R + w ≤ q := by
  rintro ⟨R, hR, hsum⟩
  linarith

/-! ## (b) The reach -/

/-- **Finite reach.** If the weight exceeds `κ > 0`, then `t² < δ² + S² log (2/κ)`. -/
theorem exclusion_reach {S δ t κ : ℝ} (hS : 0 < S) (hκ : 0 < κ) (h : κ < TwoLevels.f S δ t) :
    t ^ 2 < δ ^ 2 + S ^ 2 * log (2 / κ) := by
  have h1 : κ < 2 * exp ((δ ^ 2 - t ^ 2) / S ^ 2) :=
    lt_of_lt_of_le h ((le_abs_self _).trans (abs_pairWeight_le S δ t))
  have h2 : κ / 2 < exp ((δ ^ 2 - t ^ 2) / S ^ 2) := by linarith
  have h3 : log (κ / 2) < (δ ^ 2 - t ^ 2) / S ^ 2 :=
    (Real.log_lt_iff_lt_exp (by positivity)).mpr h2
  have h4 : log (2 / κ) = - log (κ / 2) := by
    rw [← Real.log_inv, inv_div]
  have hS2 : (0 : ℝ) < S ^ 2 := by positivity
  have h5 : log (κ / 2) * S ^ 2 < δ ^ 2 - t ^ 2 := (lt_div_iff₀ hS2).mp h3
  rw [h4]
  nlinarith

/-- **The band beyond `N`.** No translate centred at `c ≤ N` excludes (at level `κ`) a pair at
height `N + t` once `t` reaches the radius `√(δ² + S² log (2/κ))`. The radius does not depend on
`N`: the band moves with the height and keeps its width. -/
theorem no_exclusion_beyond {S δ κ N c t : ℝ} (hS : 0 < S) (hκ : 0 < κ) (hc : c ≤ N)
    (ht : √(δ ^ 2 + S ^ 2 * log (2 / κ)) ≤ t) : TwoLevels.f S δ (N + t - c) ≤ κ := by
  by_contra h
  push Not at h
  have h1 := exclusion_reach hS hκ h
  have h2 : √((N + t - c) ^ 2) < √(δ ^ 2 + S ^ 2 * log (2 / κ)) :=
    Real.sqrt_lt_sqrt (sq_nonneg _) h1
  rw [Real.sqrt_sq_eq_abs] at h2
  have h3 : 0 ≤ √(δ ^ 2 + S ^ 2 * log (2 / κ)) := Real.sqrt_nonneg _
  have h4 : N + t - c ≤ |N + t - c| := le_abs_self _
  linarith

/-- **As the width decreases, the radius tends to `|δ|`.** -/
theorem reach_tendsto (δ κ : ℝ) :
    Tendsto (fun S : ℝ => √(δ ^ 2 + S ^ 2 * log (2 / κ))) (𝓝 0) (𝓝 |δ|) := by
  have hc : Continuous (fun S : ℝ => √(δ ^ 2 + S ^ 2 * log (2 / κ))) := by fun_prop
  simpa [Real.sqrt_sq_eq_abs] using hc.tendsto 0

/-- At `δ = 0`, the weight is that of a double zero on the line. -/
theorem pairWeight_zero (S t : ℝ) : TwoLevels.f S 0 t = 2 * exp (-(t ^ 2 / S ^ 2)) := by
  simp [TwoLevels.f, neg_div]

/-- **As the defect vanishes, the weight tends to that of a double zero on the line.** -/
theorem pairWeight_tendsto_double (S t : ℝ) :
    Tendsto (fun δ : ℝ => TwoLevels.f S δ t) (𝓝 0) (𝓝 (TwoLevels.f S 0 t)) := by
  have hc : Continuous (fun δ : ℝ => TwoLevels.f S δ t) := by
    unfold TwoLevels.f; fun_prop
  exact hc.tendsto 0

/-- **Small defects are not excluded.** If the test at level `κ` does not exclude the double zero on
the line at distance `t`, it does not exclude a pair with a defect small enough either. -/
theorem small_defect_not_excluded {S t κ : ℝ} (h : TwoLevels.f S 0 t < κ) :
    ∀ᶠ δ in 𝓝 (0 : ℝ), TwoLevels.f S δ t < κ :=
  (pairWeight_tendsto_double S t).eventually (Iio_mem_nhds h)

end PorrectionReach

section BlessedPartBand

open Real Matrix

/-! ## (i) The protected zone: one wheel -/

/-- **(i) Near pairs do not weigh negatively.** For `R > 0`, `4R ≤ S²`, `0 ≤ δ ≤ 1/2` and
`0 ≤ t ≤ 2πR`: the phase `2tδ/S²` lies in `[0, π/2]` and the weight is `≥ 0`. -/
theorem near_pair_nonneg {R S δ t : ℝ} (hR : 0 < R) (hS : 4 * R ≤ S ^ 2) (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ 1 / 2) (ht0 : 0 ≤ t) (ht : t ≤ 2 * π * R) : 0 ≤ TwoLevels.f S δ t := by
  have hpi := pi_pos
  have hS2 : 0 < S ^ 2 := lt_of_lt_of_le (by linarith) hS
  have h1 : 2 * t * δ ≤ 2 * π * R := by
    have := mul_le_mul_of_nonneg_left hδ ht0
    nlinarith
  have hph : 2 * t * δ / S ^ 2 ≤ π / 2 := by
    rw [div_le_iff₀ hS2]
    nlinarith [mul_nonneg hpi.le (by linarith : (0 : ℝ) ≤ S ^ 2 - 4 * R)]
  have hph0 : 0 ≤ 2 * t * δ / S ^ 2 := by positivity
  have hc : 0 ≤ cos (2 * t * δ / S ^ 2) := cos_nonneg_of_mem_Icc ⟨by linarith, hph⟩
  unfold TwoLevels.f
  positivity

/-- **(i), to the Index.** For `δ > 0`, `S ≠ 0` and `0 ≤ t ≤ t_i = πS²/(4δ)`, the weight is `≥ 0`:
the protected zone runs up to the contact of the Index, not only to one wheel. -/
theorem index_zone_nonneg {S δ t : ℝ} (hS : S ≠ 0) (hδ : 0 < δ) (ht0 : 0 ≤ t)
    (ht : t ≤ π * S ^ 2 / (4 * δ)) : 0 ≤ TwoLevels.f S δ t := by
  have hpi := pi_pos
  have hS2 : 0 < S ^ 2 := by positivity
  have hph : 2 * t * δ / S ^ 2 ≤ π / 2 := by
    rw [le_div_iff₀ (by positivity)] at ht
    rw [div_le_iff₀ hS2]; nlinarith
  have hph0 : 0 ≤ 2 * t * δ / S ^ 2 := by positivity
  have hc : 0 ≤ cos (2 * t * δ / S ^ 2) := cos_nonneg_of_mem_Icc ⟨by linarith, hph⟩
  unfold TwoLevels.f
  positivity

/-- **When the protected zone reaches `δ`.** For `δ > 0`: `δ ≤ t_i ↔ 4δ² ≤ πS²`, that is
`S ≥ 2δ/√π`. Beyond `t = δ` the factor `e^{(δ² − t²)/S²}` is at most `1`. -/
theorem index_reaches_delta_iff {S δ : ℝ} (hδ : 0 < δ) :
    δ ≤ π * S ^ 2 / (4 * δ) ↔ 4 * δ ^ 2 ≤ π * S ^ 2 := by
  rw [le_div_iff₀ (by positivity)]
  constructor <;> intro h <;> nlinarith

/-- **Beyond `δ`, the weight is not amplified.** For `S ≠ 0` and `δ ≤ |t|`, `|weight| ≤ 2`. -/
theorem beyond_delta_le_two {S δ t : ℝ} (hS : S ≠ 0) (hδt : δ ^ 2 ≤ t ^ 2) :
    |TwoLevels.f S δ t| ≤ 2 := by
  have hS2 : 0 < S ^ 2 := by positivity
  have hE : exp ((δ ^ 2 - t ^ 2) / S ^ 2) ≤ 1 :=
    exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) hS2.le)
  unfold TwoLevels.f
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * exp ((δ ^ 2 - t ^ 2) / S ^ 2))]
  have hc := abs_cos_le_one (2 * t * δ / S ^ 2)
  have hp : 0 ≤ 2 * exp ((δ ^ 2 - t ^ 2) / S ^ 2) := by positivity
  nlinarith

/-- **Small defects: no gap.** In the band (`4R ≤ S²`), for `0 < δ` with `δ² ≤ πR`, the Index
`t_i = πS²/(4δ)` lies beyond `δ`, and every pair weight, at every distance `t ≥ 0`, is at least
`−2e^{(δ² − t_i²)/S²}`: nonnegative up to `t_i`, damped beyond. -/
theorem small_defect_floor {R S δ : ℝ} (hR : 0 < R) (hS : 4 * R ≤ S ^ 2) (hδ : 0 < δ)
    (hδR : δ ^ 2 ≤ π * R) {t : ℝ} (ht0 : 0 ≤ t) :
    δ ≤ π * S ^ 2 / (4 * δ) ∧
      -(2 * exp ((δ ^ 2 - (π * S ^ 2 / (4 * δ)) ^ 2) / S ^ 2)) ≤ TwoLevels.f S δ t := by
  have hpi := pi_pos
  have hS2 : 0 < S ^ 2 := lt_of_lt_of_le (by linarith) hS
  have hSne : S ≠ 0 := by rintro rfl; norm_num at hS2
  have hreach : δ ≤ π * S ^ 2 / (4 * δ) :=
    (index_reaches_delta_iff hδ).mpr (by nlinarith)
  refine ⟨hreach, ?_⟩
  set ti := π * S ^ 2 / (4 * δ) with hti
  have hti0 : 0 ≤ ti := by positivity
  have hE : 0 < 2 * exp ((δ ^ 2 - ti ^ 2) / S ^ 2) := by positivity
  rcases le_or_gt t ti with h | h
  · have := index_zone_nonneg hSne hδ ht0 h
    linarith
  · have habs : |TwoLevels.f S δ t| ≤ 2 * exp ((δ ^ 2 - t ^ 2) / S ^ 2) := by
      unfold TwoLevels.f
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * exp ((δ ^ 2 - t ^ 2) / S ^ 2))]
      have hc := abs_cos_le_one (2 * t * δ / S ^ 2)
      have hp : 0 ≤ 2 * exp ((δ ^ 2 - t ^ 2) / S ^ 2) := by positivity
      nlinarith
    have hmono : exp ((δ ^ 2 - t ^ 2) / S ^ 2) ≤ exp ((δ ^ 2 - ti ^ 2) / S ^ 2) := by
      apply exp_le_exp.mpr
      apply div_le_div_of_nonneg_right _ hS2.le
      nlinarith
    have := neg_abs_le (TwoLevels.f S δ t)
    linarith

/-- **The case `δ ≤ R/8`** (with `R ≤ 1`): then `t_i ≥ 8π`, and every pair weight is at least
`−2e^{(1/64 − 64π²)/S²}`. -/
theorem defect_R_over_eight {R S δ : ℝ} (hR : 0 < R) (hR1 : R ≤ 1) (hS : 4 * R ≤ S ^ 2)
    (hδ : 0 < δ) (hδR : δ ≤ R / 8) {t : ℝ} (ht0 : 0 ≤ t) :
    8 * π ≤ π * S ^ 2 / (4 * δ) ∧
      -(2 * exp ((1 / 64 - 64 * π ^ 2) / S ^ 2)) ≤ TwoLevels.f S δ t := by
  have hpi := pi_pos
  have hS2 : 0 < S ^ 2 := lt_of_lt_of_le (by linarith) hS
  have hti : 8 * π ≤ π * S ^ 2 / (4 * δ) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg hpi.le (by linarith : (0 : ℝ) ≤ S ^ 2 - 4 * R),
      mul_nonneg hpi.le (by linarith : (0 : ℝ) ≤ R - 8 * δ)]
  have hδ2 : δ ^ 2 ≤ π * R := by
    have : δ ≤ 1 / 8 := by linarith
    nlinarith [Real.pi_gt_three]
  obtain ⟨-, hfl⟩ := small_defect_floor hR hS hδ hδ2 ht0
  refine ⟨hti, le_trans ?_ hfl⟩
  have hδ64 : δ ^ 2 ≤ 1 / 64 := by
    have : δ ≤ 1 / 8 := by linarith
    nlinarith
  have hti2 : 64 * π ^ 2 ≤ (π * S ^ 2 / (4 * δ)) ^ 2 := by
    have h8 : 0 ≤ 8 * π := by positivity
    nlinarith [mul_self_le_mul_self h8 hti]
  have : exp ((δ ^ 2 - (π * S ^ 2 / (4 * δ)) ^ 2) / S ^ 2) ≤ exp ((1 / 64 - 64 * π ^ 2) / S ^ 2) := by
    apply exp_le_exp.mpr
    apply div_le_div_of_nonneg_right _ hS2.le
    linarith
  linarith

/-! ## (ii) The blessed part -/

/-- **(ii) A nonnegative new diagonal never lowers the blessed part.** For every `y`,
`y·((D + diag w) − BᵀA⁻¹B) y ≥ y·(D − BᵀA⁻¹B) y` when every `w i ≥ 0`. -/
theorem blessed_part_not_lowered {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m m ℝ) (B : Matrix m n ℝ) (D : Matrix n n ℝ) (w : n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (y : n → ℝ) :
    y ⬝ᵥ ((D - Bᵀ * A⁻¹ * B) *ᵥ y) ≤ y ⬝ᵥ (((D + diagonal w) - Bᵀ * A⁻¹ * B) *ᵥ y) := by
  have e : (D + diagonal w) - Bᵀ * A⁻¹ * B = (D - Bᵀ * A⁻¹ * B) + diagonal w := by abel
  rw [e, add_mulVec, dotProduct_add]
  have h : 0 ≤ y ⬝ᵥ (diagonal w *ᵥ y) := by
    simp only [dotProduct, mulVec_diagonal]
    exact Finset.sum_nonneg fun i _ => by nlinarith [hw i, mul_self_nonneg (y i)]
  linarith

/-- **(ii), the limit: cross terms.** When the pair also enters the coupling, `B` becomes `B + F`,
and the blessed part pays exactly `FᵀA⁻¹B + BᵀA⁻¹F + FᵀA⁻¹F`. Nothing in (i) bounds this price. -/
theorem blessed_part_with_cross {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    (A : Matrix m m ℝ) (B F : Matrix m n ℝ) (D E : Matrix n n ℝ) :
    (D + E) - (B + F)ᵀ * A⁻¹ * (B + F) =
      ((D - Bᵀ * A⁻¹ * B) + E) - (Fᵀ * A⁻¹ * B + Bᵀ * A⁻¹ * F + Fᵀ * A⁻¹ * F) := by
  rw [transpose_add]
  simp only [Matrix.add_mul, Matrix.mul_add]
  abel

/-! ## (iii) The three zones -/

/-- **The gap: the Thumb, beyond one wheel and not damped.** For `R > 0`, `4R ≤ S²`,
`0 < δ ≤ 1/2` and `πS² ≤ 2δ²`, the Thumb `t_p = πS²/(2δ)` satisfies `2πR ≤ t_p ≤ δ`, and there the
weight is `−2e^{(δ² − t_p²)/S²} ≤ −2`. -/
theorem gap_thumb {R S δ : ℝ} (hR : 0 < R) (hS : 4 * R ≤ S ^ 2) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2)
    (hgap : π * S ^ 2 ≤ 2 * δ ^ 2) :
    2 * π * R ≤ π * S ^ 2 / (2 * δ) ∧ π * S ^ 2 / (2 * δ) ≤ δ ∧
      TwoLevels.f S δ (π * S ^ 2 / (2 * δ)) ≤ -2 := by
  have hpi := pi_pos
  have hS2 : 0 < S ^ 2 := lt_of_lt_of_le (by linarith) hS
  have h2δ : 0 < 2 * δ := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [le_div_iff₀ h2δ]
    nlinarith [mul_nonneg hpi.le (by linarith : (0 : ℝ) ≤ S ^ 2 - 4 * R),
      mul_nonneg (mul_nonneg hpi.le hR.le) (by linarith : (0 : ℝ) ≤ 1 - 2 * δ)]
  · rw [div_le_iff₀ h2δ]; linarith
  · set tp := π * S ^ 2 / (2 * δ) with htp
    have htp0 : 0 ≤ tp := by positivity
    have htpδ : tp ≤ δ := by rw [htp, div_le_iff₀ h2δ]; linarith
    have hSne : S ≠ 0 := by rintro rfl; norm_num at hS2
    have hph : 2 * tp * δ / S ^ 2 = π := by rw [htp]; field_simp
    have hE : 1 ≤ exp ((δ ^ 2 - tp ^ 2) / S ^ 2) := by
      apply one_le_exp
      apply div_nonneg _ hS2.le
      nlinarith
    unfold TwoLevels.f
    rw [hph, cos_pi]
    linarith

/-- **The damped zone.** Once `t² ≥ δ² + S² log(2/ε)`, `|weight| ≤ ε`. -/
theorem far_damped {S δ t ε : ℝ} (hS : 0 < S) (hε : 0 < ε)
    (ht : δ ^ 2 + S ^ 2 * log (2 / ε) ≤ t ^ 2) : |TwoLevels.f S δ t| ≤ ε := by
  have hS2 : 0 < S ^ 2 := by positivity
  have hx : (δ ^ 2 - t ^ 2) / S ^ 2 ≤ log (ε / 2) := by
    rw [div_le_iff₀ hS2]
    have h4 : log (2 / ε) = - log (ε / 2) := by rw [← log_inv, inv_div]
    rw [h4] at ht
    nlinarith
  have hE : exp ((δ ^ 2 - t ^ 2) / S ^ 2) ≤ ε / 2 := by
    calc exp ((δ ^ 2 - t ^ 2) / S ^ 2) ≤ exp (log (ε / 2)) := exp_le_exp.mpr hx
      _ = ε / 2 := exp_log (by positivity)
  unfold TwoLevels.f
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * exp ((δ ^ 2 - t ^ 2) / S ^ 2))]
  have hc := abs_cos_le_one (2 * t * δ / S ^ 2)
  have hp : 0 ≤ 2 * exp ((δ ^ 2 - t ^ 2) / S ^ 2) := by positivity
  calc 2 * exp ((δ ^ 2 - t ^ 2) / S ^ 2) * |cos (2 * t * δ / S ^ 2)|
      ≤ 2 * exp ((δ ^ 2 - t ^ 2) / S ^ 2) * 1 := mul_le_mul_of_nonneg_left hc hp
    _ ≤ ε := by linarith

end BlessedPartBand

section CycloidPivot

open Real

/-- The radius of the rolling circle, `R_p = S² / (2δ)`. -/
def cycloidRadius (S δ : ℝ) : ℝ := S ^ 2 / (2 * δ)

/-- The ordinate of the cycloid of radius `R` after rolling a length `t`. -/
def cycloidHeight (R t : ℝ) : ℝ := R * (1 - cos (t / R))

/-- **The weight on the cycloid.** `cos 2θ = 1 − y / R_p`. -/
theorem pairWeight_cycloid {S δ : ℝ} (hS : S ≠ 0) (hδ : δ ≠ 0) (t : ℝ) :
    TwoLevels.f S δ t = 2 * exp ((δ ^ 2 - t ^ 2) / S ^ 2) *
      (1 - cycloidHeight (cycloidRadius S δ) t / cycloidRadius S δ) := by
  have hR : cycloidRadius S δ ≠ 0 := by unfold cycloidRadius; positivity
  have harg : t / cycloidRadius S δ = 2 * t * δ / S ^ 2 := by
    unfold cycloidRadius; field_simp
  unfold TwoLevels.f cycloidHeight
  rw [harg, mul_div_cancel_left₀ _ hR]
  ring

/-- On the first arch, `cos φ ≤ 0` iff `π/2 ≤ φ ≤ 3π/2`. -/
theorem cos_nonpos_iff_first_arch {φ : ℝ} (h0 : 0 ≤ φ) (h2 : φ ≤ 2 * π) :
    cos φ ≤ 0 ↔ π / 2 ≤ φ ∧ φ ≤ 3 * π / 2 := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · by_contra hlt
      push Not at hlt
      have := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hlt⟩
      linarith
    · by_contra hgt
      push Not at hgt
      have := cos_pos_of_mem_Ioo (x := φ - 2 * π) ⟨by linarith, by linarith [pi_pos]⟩
      rw [cos_sub_two_pi] at this
      linarith
  · rintro ⟨h1, h3⟩
    exact cos_nonpos_of_pi_div_two_le_of_le h1 (by linarith)

/-! ## (1) The thumb side at one spacing -/

/-- **The thumb side at one spacing.** At the contact `t = 2πR`, on the first arch
(`2Rδ ≤ S²`), the pair weighs `≤ 0` iff `S² ≤ 8Rδ ≤ 3S²`, that is `δ_φ ≤ δ ≤ 3δ_φ` with
`δ_φ = S² / (8R)`. -/
theorem thumb_side_one_spacing_iff {S δ R : ℝ} (hS : 0 < S) (hδ : 0 < δ) (hR : 0 < R)
    (harch : 2 * R * δ ≤ S ^ 2) :
    TwoLevels.f S δ (2 * π * R) ≤ 0 ↔ S ^ 2 ≤ 8 * R * δ ∧ 8 * R * δ ≤ 3 * S ^ 2 := by
  have hS2 : 0 < S ^ 2 := by positivity
  set q := 8 * R * δ / S ^ 2 with hqdef
  have hq : q * S ^ 2 = 8 * R * δ := by rw [hqdef]; field_simp
  have hφ : 2 * (2 * π * R) * δ / S ^ 2 = π / 2 * q := by rw [hqdef]; ring
  have hq0 : 0 ≤ q := by rw [hqdef]; positivity
  have hq4 : q ≤ 4 := by nlinarith
  have hpos : 0 < 2 * exp ((δ ^ 2 - (2 * π * R) ^ 2) / S ^ 2) := by positivity
  have hsign : TwoLevels.f S δ (2 * π * R) ≤ 0 ↔ cos (π / 2 * q) ≤ 0 := by
    unfold TwoLevels.f
    rw [hφ]
    constructor
    · intro h
      by_contra hc
      push Not at hc
      have := mul_pos hpos hc
      linarith
    · intro h
      exact mul_nonpos_of_nonneg_of_nonpos hpos.le h
  rw [hsign, cos_nonpos_iff_first_arch (by positivity) (by nlinarith [pi_pos])]
  constructor
  · rintro ⟨h1, h3⟩
    have hq1 : 1 ≤ q := by nlinarith [pi_pos]
    have hq3 : q ≤ 3 := by nlinarith [pi_pos]
    constructor <;> nlinarith
  · rintro ⟨h1, h3⟩
    have hq1 : 1 ≤ q := by nlinarith
    have hq3 : q ≤ 3 := by nlinarith
    constructor <;> nlinarith [pi_pos]

/-- **Neutral contact**, `R_p = 4R`: at `S² = 8Rδ`, the pair weighs `0` at one spacing. -/
theorem neutral_one_spacing {S δ R : ℝ} (hS : 0 < S) (hlaw : S ^ 2 = 8 * R * δ) :
    TwoLevels.f S δ (2 * π * R) = 0 := by
  have hS2 : S ^ 2 ≠ 0 := by positivity
  have : 2 * (2 * π * R) * δ / S ^ 2 = π / 2 := by
    rw [div_eq_iff hS2, hlaw]; ring
  unfold TwoLevels.f
  rw [this, cos_pi_div_two, mul_zero]

/-- **Thumb**, `R_p = 2R`: at `S² = 4Rδ`, the pair weighs `−2 e^{(δ² − 4π²R²)/S²}`. -/
theorem thumb_one_spacing {S δ R : ℝ} (hS : 0 < S) (hlaw : S ^ 2 = 4 * R * δ) :
    TwoLevels.f S δ (2 * π * R) = -2 * exp ((δ ^ 2 - (2 * π * R) ^ 2) / S ^ 2) := by
  have hS2 : S ^ 2 ≠ 0 := by positivity
  have : 2 * (2 * π * R) * δ / S ^ 2 = π := by
    rw [div_eq_iff hS2, hlaw]; ring
  unfold TwoLevels.f
  rw [this, cos_pi]
  ring

/-! ## (2) The cost on the thumb side -/

/-- **The cost of the thumb side, bounded by the height alone.** At one spacing, if `δ_φ ≤ δ`
(`S² ≤ 8Rδ`) and `δ ≤ 2πR`, the pair weighs at least `−2 e^{(δ² − 4π²R²)/(8Rδ)}`, whatever `S`. -/
theorem thumb_cost_le {S δ R : ℝ} (hS : 0 < S) (hδ : 0 < δ) (_hR : 0 < R)
    (hφ : S ^ 2 ≤ 8 * R * δ) (hsmall : δ ≤ 2 * π * R) :
    -2 * exp ((δ ^ 2 - (2 * π * R) ^ 2) / (8 * R * δ)) ≤ TwoLevels.f S δ (2 * π * R) := by
  have hS2 : 0 < S ^ 2 := by positivity
  have hN : δ ^ 2 - (2 * π * R) ^ 2 ≤ 0 := by nlinarith
  have hinv : 1 / (8 * R * δ) ≤ 1 / S ^ 2 := one_div_le_one_div_of_le hS2 hφ
  have hE : (δ ^ 2 - (2 * π * R) ^ 2) / S ^ 2 ≤ (δ ^ 2 - (2 * π * R) ^ 2) / (8 * R * δ) := by
    rw [div_eq_mul_one_div, div_eq_mul_one_div (δ ^ 2 - (2 * π * R) ^ 2) (8 * R * δ)]
    exact mul_le_mul_of_nonpos_left hinv hN
  have hexp := exp_le_exp.mpr hE
  have hcos := neg_one_le_cos (2 * (2 * π * R) * δ / S ^ 2)
  have he := exp_pos ((δ ^ 2 - (2 * π * R) ^ 2) / S ^ 2)
  unfold TwoLevels.f
  nlinarith

/-- **At its own thumb, the cost grows as the width decreases.** At the contact `t = πS²/(2δ)`
(rolling angle `π`, `R_p = t/π`), for `S ≤ δ`, the pair weighs at most `−2 e^{δ²/S² − π²/4}`: no
bound of the cost uniform in `S` holds at every contact. -/
theorem thumb_contact_cost_grows {S δ : ℝ} (hS : 0 < S) (hδ : 0 < δ) (hSδ : S ≤ δ) :
    TwoLevels.f S δ (π * S ^ 2 / (2 * δ)) ≤ -2 * exp (δ ^ 2 / S ^ 2 - π ^ 2 / 4) := by
  have h1 : 2 * (π * S ^ 2 / (2 * δ)) * δ / S ^ 2 = π := by field_simp
  have hid : (δ ^ 2 - (π * S ^ 2 / (2 * δ)) ^ 2) / S ^ 2 =
      δ ^ 2 / S ^ 2 - π ^ 2 / 4 * (S ^ 2 / δ ^ 2) := by field_simp; ring
  have hq : S ^ 2 / δ ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
  have hE : δ ^ 2 / S ^ 2 - π ^ 2 / 4 ≤ (δ ^ 2 - (π * S ^ 2 / (2 * δ)) ^ 2) / S ^ 2 := by
    rw [hid]; nlinarith [sq_nonneg π]
  have hexp := exp_le_exp.mpr hE
  unfold TwoLevels.f
  rw [h1, cos_pi]
  linarith

/-! ## (3) What the sign does to the new pivot -/

/-- **The new pivot moves by the new diagonal.** Adding `E` to the new diagonal block moves the
Schur complement `D − Bᴴ A⁻¹ B` by exactly `E`. -/
theorem schur_add_diagonal {m n : Type*} [Fintype m] [DecidableEq m] (A : Matrix m m ℝ)
    (B : Matrix m n ℝ) (D E : Matrix n n ℝ) :
    (D + E) - B.conjTranspose * A⁻¹ * B = (D - B.conjTranspose * A⁻¹ * B) + E := by
  abel

/-- **The missing inequality, named.** The margin `μ` of the new pivot without the pair exceeds the
cost of the pair on the thumb side at one spacing. -/
def ThumbCostBelowMargin (μ δ R : ℝ) : Prop :=
  2 * exp ((δ ^ 2 - (2 * π * R) ^ 2) / (8 * R * δ)) < μ

/-- **The pivot survives the thumb when the margin pays for it.** For a one-term slice, let the
new pivot without the pair be `d − b²/a ≥ μ`, and let the pair enter the new diagonal only, with
its weight at one spacing, on the thumb side (`δ_φ ≤ δ ≤ 2πR`). Under `ThumbCostBelowMargin`, the
new pivot stays positive. -/
theorem pivot_survives_thumb {a b d μ S δ R : ℝ} (hS : 0 < S) (hδ : 0 < δ) (hR : 0 < R)
    (hφ : S ^ 2 ≤ 8 * R * δ) (hsmall : δ ≤ 2 * π * R)
    (hμ : μ ≤ d - b ^ 2 / a) (hcost : ThumbCostBelowMargin μ δ R) :
    0 < (d + TwoLevels.f S δ (2 * π * R)) - b ^ 2 / a := by
  have := thumb_cost_le hS hδ hR hφ hsmall
  unfold ThumbCostBelowMargin at hcost
  linarith

end CycloidPivot

end Topimatic.PairWeight
