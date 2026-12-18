/- Principal attachment: AF; location: Proof.
Used by the 33 anchors: none. Support of AF, read on the edge AF (T15 -> T16): the mirror, the
coupling `⟨x, Mx⟩`, to cover against to fill, the wheel that joins them, the time of the cycloid.
* The coupling: for an isometry `M` and a unit `x`, `1 − ⟨x, Mx⟩² = ¼‖x + Mx‖²‖x − Mx‖²`
  (`mirror_pivot_split`); on the pair of the Hand, `x = g_S(iδ − t)` and `M = conj`, the weight is
  `2⟨x, Mx⟩` and the coupling is `cos(2tδ/S²)` (`pair_weight_polarized`, `pair_coupling_cos`).
* To cover, to fill: the middle of a point and its mirror `1 − conj s` is on the critical line,
  with no hypothesis (`cover_half`, `zeros_cover`); every zero is its own mirror iff RH
  (`zeros_fill_iff_RH`, `fill_is_pointwise`, rereadings of `pure_of_RH` and `RH_of_pure`); the
  middle does not depend on the defect (`cover_blind_to_defect`) and no predicate of it decides the
  filling (`cover_cannot_decide_fill`).
* The wheel: the covering and the lag share the whole (`lag_eq`); no lag iff the point fills
  (`lag_zero_iff_fill`); on the pair, twice the lag is `1 − cos(2tδ/S²)` (`pair_lag_cycloid`); the
  wheel stands still iff `δ = 0` (`wheel_still_iff_filled`); for `δ ≠ 0` the lag vanishes only at
  isolated contacts (`lag_contact_isolated`); the locus of the phase is a point or the whole circle
  (`wheel_locus_dichotomy`, `point_iff_filled`).
* The time of the cycloid: the arch is longer than its base by `4/π`, a ratio that depends on no
  choice (`cycloid_arch_length`); the speed vanishes exactly at the contacts (`contact_speed_zero`);
  the height is half the square of the speed (`speed_sq_eq_two_height`), the law that makes the
  cycloid the curve of least time (the minimality is not proved here).
* The junctions: `Ĥ⁰` of a mirror-stable set of zeros is full iff the circle of each pair is a point
  (`cohomology_full_iff_circles_points`, `pair_cohomology_full_iff`, rereadings of `tate_H0_full_iff`
  and `point_iff_filled`); on the passage from the point (`c = 1`) to the circle (the Index, `c = 0`),
  the pivot `1 − c²` and the coupling `c` cross once only, at `c = (√5 − 1)/2`, where twice the lag
  is `(3 − √5)/2` (`passage_crossing`, `golden_lag`, `golden_height`). The crossing is forced by the
  passage from the point to the circle; reading it as the notch of the Hand is the author's reading.
* The MAND and the XOR: on the pair (occurrence, reflection) of Kronecker vectors, the XOR of the
  cone at the identity weight is `2 − 2·MAND` (`mand_eq_one_sub_xor`): the MAND counts what is
  filled, the XOR of the pair measures the lag that the covering does not see.
* The covering, the MAND and the lag: no predicate of the middle decides the MAND
  (`cover_cannot_decide_mand`); on a zero, the MAND is `1` iff the zero fills the line
  (`mand_zero_eq_one_iff_fills`); for `δ ≠ 0` the point `1/2 + δ + it` has the middle of the filled
  point `1/2 + it`, yet the lag of its pair is positive at some `t` (`cover_blind_to_lag`).
* In coordinates (`Coord`): for a mirror that keeps `Σ xᵢ²`, `‖x‖² = ‖m(x)‖² + XOR/4` and the XOR
  of the pair is `0` iff `Mx = x` (`norm_split_cover_xor`, `xor_cover_fill`); twice the lag is
  `XOR/(2‖x‖²)` (`two_lag_eq_xor`). Rereadings; no new equivalence to RH. -/
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_01_TwoReadings
import Proof.«8_AF».AF_10_Mirror
import Proof.«5_The_P_cycle».«53_Returning_readings».T07_16_ConeCross
import Proof.«6_The_C_cycle».«61_Alicias_classes».T08_04_Occurrences

noncomputable section

namespace Topimatic.MirrorCover

section MirrorCoupling

open scoped RealInnerProductSpace

section Abstract

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Polarization. -/
theorem polarization (x y : E) : (1 / 4) * ‖x + y‖ ^ 2 - (1 / 4) * ‖x - y‖ ^ 2 = ⟪x, y⟫ := by
  rw [norm_add_sq_real, norm_sub_sq_real]; ring

/-- The pivot identity for two vectors of the same norm. -/
theorem pivot_identity (x y : E) (h : ‖y‖ = ‖x‖) :
    ‖x‖ ^ 4 - ⟪x, y⟫ ^ 2 = (1 / 4) * ‖x + y‖ ^ 2 * ‖x - y‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real, h]; ring

/-- **(1) The Gram of `{x, Mx}`.** Unit diagonal, coupling `c = ⟪x, Mx⟫`, the polarized form. -/
theorem mirror_gram_coupling (M : E →ₗᵢ[ℝ] E) {x : E} (hx : ‖x‖ = 1) :
    ‖M x‖ = 1 ∧ ⟪M x, x⟫ = ⟪x, M x⟫ ∧
      (1 / 4) * ‖x + M x‖ ^ 2 - (1 / 4) * ‖x - M x‖ ^ 2 = ⟪x, M x⟫ :=
  ⟨by rw [M.norm_map, hx], real_inner_comm x (M x), polarization _ _⟩

/-- **(2) The pivot splits.** `1 − c² = ¼‖x + Mx‖² · ‖x − Mx‖²`. -/
theorem mirror_pivot_split (M : E →ₗᵢ[ℝ] E) {x : E} (hx : ‖x‖ = 1) :
    1 - ⟪x, M x⟫ ^ 2 = (1 / 4) * ‖x + M x‖ ^ 2 * ‖x - M x‖ ^ 2 := by
  have h := pivot_identity x (M x) (M.norm_map x)
  rw [hx, one_pow] at h
  exact h

/-- **(3) The pivot is positive iff `x` is neither fixed nor anti-fixed.** -/
theorem mirror_pivot_pos_iff (M : E →ₗᵢ[ℝ] E) {x : E} (hx : ‖x‖ = 1) :
    0 < 1 - ⟪x, M x⟫ ^ 2 ↔ M x ≠ -x ∧ M x ≠ x := by
  rw [mirror_pivot_split M hx]
  constructor
  · intro h
    refine ⟨fun h1 => ?_, fun h2 => ?_⟩
    · have : x + M x = 0 := by rw [h1, add_neg_cancel]
      rw [this, norm_zero] at h; norm_num at h
    · have : x - M x = 0 := by rw [h2, sub_self]
      rw [this, norm_zero] at h; norm_num at h
  · rintro ⟨h1, h2⟩
    have hA : 0 < ‖x + M x‖ := norm_pos_iff.mpr fun h =>
      h1 (eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact h))
    have hB : 0 < ‖x - M x‖ := norm_pos_iff.mpr fun h => h2 (sub_eq_zero.mp h).symm
    positivity

/-- **(4) The golden coupling.** Pivot = coupling iff `c = (√5 − 1)/2 = 1/φ`. -/
theorem mirror_golden (M : E →ₗᵢ[ℝ] E) {x : E} (hx : ‖x‖ = 1) :
    1 - ⟪x, M x⟫ ^ 2 = ⟪x, M x⟫ ↔ ⟪x, M x⟫ = (Real.sqrt 5 - 1) / 2 := by
  have hn := norm_add_sq_real x (M x)
  rw [M.norm_map, hx] at hn
  have hc : -1 ≤ ⟪x, M x⟫ := by linarith [sq_nonneg ‖x + M x‖]
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h50 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  constructor
  · intro h
    have hq : (⟪x, M x⟫ - (Real.sqrt 5 - 1) / 2) * (⟪x, M x⟫ + (Real.sqrt 5 + 1) / 2) = 0 := by
      linear_combination (-1 : ℝ) * h - (1 / 4 : ℝ) * h5
    have h1 : 1 < Real.sqrt 5 := by nlinarith
    rcases mul_eq_zero.mp hq with h' | h'
    · linarith
    · exfalso; linarith
  · intro h; rw [h]; linear_combination (-1 / 4 : ℝ) * h5

/-- **(5) Two terms only.** The chain of designations returns at the second step. -/
theorem mirror_chain_two (M : E →ₗᵢ[ℝ] E) (hM : ∀ y, M (M y) = y) (x : E) :
    ∀ n : ℕ, (⇑M)^[2 * n] x = x ∧ (⇑M)^[2 * n + 1] x = M x := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have e : 2 * (n + 1) = 2 * n + 1 + 1 := by ring
    have h0 : (⇑M)^[2 * (n + 1)] x = x := by
      rw [e, Function.iterate_succ_apply', ih.2, hM]
    exact ⟨h0, by rw [Function.iterate_succ_apply', h0]⟩

/-- **Every anti-fixed vector is designated** (over `ℝ`, `2` is invertible): `My = −y ⇒ y = z − Mz`. -/
theorem designated_kernel (M : E →ₗᵢ[ℝ] E) {y : E} (hy : M y = -y) : ∃ z, y = z - M z :=
  ⟨(1 / 2 : ℝ) • y, by rw [map_smul, hy]; module⟩

end Abstract

section Hand

open Complex Topimatic.TwoLevels

/-- **The designation of `x` is the other translate.** `conj g_S(iδ − t) = g_S(iδ + t)`. -/
theorem pair_mirror (S t δ : ℝ) (hS : S ≠ 0) :
    TwoLevels.g S ((δ : ℂ) * I + t) = (starRingEnd ℂ) (TwoLevels.g S ((δ : ℂ) * I - t)) := by
  obtain ⟨h1, h2⟩ := g_on_pair S t δ hS
  rw [h1, h2, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    Complex.conj_I]
  congr 2
  push_cast
  ring

/-- **The two fingers are `(1 ± M)x`.** -/
theorem pair_fingers (S t δ : ℝ) (hS : S ≠ 0) :
    Gp S t ((δ : ℂ) * I) = TwoLevels.g S ((δ : ℂ) * I - t) + (starRingEnd ℂ) (TwoLevels.g S ((δ : ℂ) * I - t)) ∧
    Gm S t ((δ : ℂ) * I) = TwoLevels.g S ((δ : ℂ) * I - t) - (starRingEnd ℂ) (TwoLevels.g S ((δ : ℂ) * I - t)) := by
  refine ⟨?_, ?_⟩
  · unfold Gp; rw [pair_mirror S t δ hS]
  · unfold Gm; rw [pair_mirror S t δ hS]

/-- **The weight of the pair is the polarized form.** `f S δ t = 2⟪x, Mx⟫` with
`x = g_S(iδ − t)` and `M = conj`. -/
theorem pair_weight_polarized (S δ t : ℝ) (hS : S ≠ 0) :
    f S δ t = 2 * ⟪TwoLevels.g S ((δ : ℂ) * I - t), (starRingEnd ℂ) (TwoLevels.g S ((δ : ℂ) * I - t))⟫ := by
  have hx2 : TwoLevels.g S ((δ : ℂ) * I - t) * TwoLevels.g S ((δ : ℂ) * I - t)
      = cexp (-(((t : ℂ) + ((-δ : ℝ) : ℂ) * I) ^ 2) / (S : ℂ) ^ 2) := by
    rw [← sq, TwoLevels.g_sq S hS]
    unfold kk
    congr 1
    push_cast
    ring
  rw [Complex.inner, ← map_mul, Complex.conj_re, hx2, re_kernel S (-δ) t hS]
  unfold f
  rw [show 2 * t * (-δ) / S ^ 2 = -(2 * t * δ / S ^ 2) by ring, Real.cos_neg, neg_sq]
  ring

/-- `‖x‖² = e^{(δ² − t²)/S²}`. -/
theorem pair_norm_sq (S δ t : ℝ) (hS : S ≠ 0) :
    ‖TwoLevels.g S ((δ : ℂ) * I - t)‖ ^ 2 = Real.exp ((δ ^ 2 - t ^ 2) / S ^ 2) := by
  have hn : ‖TwoLevels.g S ((δ : ℂ) * I - t)‖ = Real.exp ((δ ^ 2 - t ^ 2) / (2 * S ^ 2)) := by
    rw [(g_on_pair S t δ hS).1, norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le,
      Complex.norm_exp]
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, Real.exp_zero, mul_one]
  rw [hn, ← Real.exp_nat_mul]
  congr 1
  push_cast
  field_simp

/-- **The normalized coupling is the phase of the pair.** `⟪x, Mx⟫/‖x‖² = cos(2tδ/S²)`. -/
theorem pair_coupling_cos (S δ t : ℝ) (hS : S ≠ 0) :
    ⟪TwoLevels.g S ((δ : ℂ) * I - t), (starRingEnd ℂ) (TwoLevels.g S ((δ : ℂ) * I - t))⟫
        / ‖TwoLevels.g S ((δ : ℂ) * I - t)‖ ^ 2 = Real.cos (2 * t * δ / S ^ 2) := by
  have h1 := pair_weight_polarized S δ t hS
  rw [pair_norm_sq S δ t hS]
  unfold f at h1
  have hp := Real.exp_pos ((δ ^ 2 - t ^ 2) / S ^ 2)
  rw [div_eq_iff hp.ne']
  linarith

/-- **The pivot of the Hand splits on the two fingers.** `‖x‖⁴ − ⟪x, Mx⟫² = ¼‖G₊‖²‖G₋‖²`. -/
theorem hand_pivot (S t δ : ℝ) (hS : S ≠ 0) :
    ‖TwoLevels.g S ((δ : ℂ) * I - t)‖ ^ 4
        - ⟪TwoLevels.g S ((δ : ℂ) * I - t), (starRingEnd ℂ) (TwoLevels.g S ((δ : ℂ) * I - t))⟫ ^ 2
      = (1 / 4) * ‖Gp S t ((δ : ℂ) * I)‖ ^ 2 * ‖Gm S t ((δ : ℂ) * I)‖ ^ 2 := by
  obtain ⟨hp, hm⟩ := pair_fingers S t δ hS
  rw [hp, hm]
  exact pivot_identity _ _ (by simp)

/-- **(6) The wheel at the floor of the band.** If `S² = 4R`, the phase `2θ = 2tδ/S²` is `t/ρ`
with `ρ = 2R/δ = R · (δ/2)⁻¹`. -/
theorem floor_wheel_radius {R δ S t : ℝ} (hR : 0 < R) (hδ : 0 < δ) (hS : S ^ 2 = 4 * R) :
    2 * t * δ / S ^ 2 = t / (2 * R / δ) := by
  rw [hS]; field_simp; ring

/-- **(7) The notches read on that wheel** (`S² = 4R`): the Index `2θ = π/2` at `t = πR/δ`, one
full turn `2θ = 2π` at `t = 4πR/δ`, and the window `2θ ∈ [π/3, 2π/3]` iff
`t ∈ [2πR/(3δ), 4πR/(3δ)]`. -/
theorem floor_wheel_notches {R δ S : ℝ} (hR : 0 < R) (hδ : 0 < δ) (hS : S ^ 2 = 4 * R) :
    2 * (Real.pi * R / δ) * δ / S ^ 2 = Real.pi / 2 ∧
      2 * (4 * Real.pi * R / δ) * δ / S ^ 2 = 2 * Real.pi ∧
      ∀ t : ℝ, (Real.pi / 3 ≤ 2 * t * δ / S ^ 2 ∧ 2 * t * δ / S ^ 2 ≤ 2 * Real.pi / 3) ↔
        (2 * Real.pi * R / (3 * δ) ≤ t ∧ t ≤ 4 * Real.pi * R / (3 * δ)) := by
  refine ⟨by rw [hS]; field_simp; ring, by rw [hS]; field_simp, fun t => ?_⟩
  have e : 2 * t * δ / S ^ 2 = t * δ / (2 * R) := by rw [hS]; field_simp; ring
  rw [e]
  have h2R : 0 < 2 * R := by positivity
  have h3δ : 0 < 3 * δ := by positivity
  constructor
  · rintro ⟨h1, h2⟩
    rw [le_div_iff₀ h2R] at h1
    rw [div_le_iff₀ h2R] at h2
    constructor
    · rw [div_le_iff₀ h3δ]; nlinarith
    · rw [le_div_iff₀ h3δ]; nlinarith
  · rintro ⟨h1, h2⟩
    rw [div_le_iff₀ h3δ] at h1
    rw [le_div_iff₀ h3δ] at h2
    constructor
    · rw [le_div_iff₀ h2R]; nlinarith
    · rw [div_le_iff₀ h2R]; nlinarith

end Hand

end MirrorCoupling

section CoverNotFill

open Complex Topimatic Topimatic.MirrorTate

/-- The mirror of the critical line. -/
def lineMirror (s : ℂ) : ℂ := 1 - (starRingEnd ℂ) s

/-- **(1) To cover.** The middle of a point and its mirror is on the line. -/
theorem cover_half (s : ℂ) : ((s + lineMirror s) / 2).re = 1 / 2 := by
  have e : s + lineMirror s = ((1 + 2 * s.im * I : ℂ)) := by
    (apply Complex.ext <;> simp [lineMirror]); ring
  rw [e]
  simp

/-- **(2) To fill.** `(s + M s)/2 = s ⇔ M s = s ⇔ Re s = 1/2`. -/
theorem fill_iff_fixed (s : ℂ) :
    ((s + lineMirror s) / 2 = s ↔ lineMirror s = s) ∧ (lineMirror s = s ↔ s.re = 1 / 2) := by
  refine ⟨⟨fun h => by linear_combination 2 * h, fun h => by rw [h]; ring⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · have := congrArg Complex.re h
    simp [lineMirror] at this
    linarith
  · (apply Complex.ext <;> simp [lineMirror]); linarith

/-- On a fixed point, `s + M s = 2s`. -/
theorem cover_of_fixed {s : ℂ} (h : lineMirror s = s) : s + lineMirror s = 2 * s := by
  rw [h]; ring

/-- **(3) Every point of the line is covered**, by itself and by every symmetric pair. -/
theorem cover_surjective (t δ : ℝ) :
    lineMirror (1 / 2 + t * I) = 1 / 2 + t * I ∧
      ((1 / 2 + t * I) + lineMirror (1 / 2 + t * I)) / 2 = 1 / 2 + t * I ∧
      lineMirror (1 / 2 + δ + t * I) = 1 / 2 - δ + t * I ∧
      ((1 / 2 + δ + t * I) + (1 / 2 - δ + t * I)) / 2 = 1 / 2 + t * I := by
  have hfix : lineMirror (1 / 2 + t * I) = 1 / 2 + t * I := by
    (apply Complex.ext <;> simp [lineMirror]); ring
  refine ⟨hfix, by rw [hfix]; ring, ?_, by ring⟩
  (apply Complex.ext <;> simp [lineMirror]); ring

variable {ι : Type*}

/-- **(4a) Every zero covers the line** (no hypothesis on the zeros). The mirror of a zero is a
zero of the spectrum (`mirrorInv`), and the middle of the two is on the line. -/
theorem zeros_cover (Z : Spectrum ι) (i : ι) :
    1 / 2 + I * Z.γ (mirrorInv Z i) = lineMirror (1 / 2 + I * Z.γ i) ∧
      riemannZeta (1 / 2 + I * Z.γ (mirrorInv Z i)) = 0 ∧
      (((1 / 2 + I * Z.γ i) + (1 / 2 + I * Z.γ (mirrorInv Z i))) / 2).re = 1 / 2 := by
  have hj : 1 / 2 + I * Z.γ (mirrorInv Z i) = lineMirror (1 / 2 + I * Z.γ i) := by
    rw [mirrorInv_spec]
    (apply Complex.ext <;> simp [lineMirror]); ring
  refine ⟨hj, Z.zero _, ?_⟩
  rw [hj]
  exact cover_half _

/-- A zero fills (is its own mirror) iff `mirrorInv` fixes it. -/
theorem zero_fills_iff_fixed (Z : Spectrum ι) (i : ι) :
    lineMirror (1 / 2 + I * Z.γ i) = 1 / 2 + I * Z.γ i ↔ mirrorInv Z i = i := by
  rw [(fill_iff_fixed _).2, re_rho, mirrorInv_fixed_iff]
  constructor <;> intro h <;> linarith

/-- **(4b) Every zero fills the line iff RH.** -/
theorem zeros_fill_iff_RH (Z : Spectrum ι) :
    RiemannHypothesis ↔ ∀ i, lineMirror (1 / 2 + I * Z.γ i) = 1 / 2 + I * Z.γ i := by
  constructor
  · intro h i
    rw [(fill_iff_fixed _).2, re_rho, pure_of_RH Z h i]
    ring
  · intro h
    apply RH_of_pure Z
    intro i
    have := ((fill_iff_fixed _).2).mp (h i)
    rw [re_rho] at this
    linarith

/-- The middle of a point and its mirror. -/
def mid (s : ℂ) : ℂ := (s + lineMirror s) / 2

/-- **(5) The covering is blind to the defect.** `m(1/2 + δ + it) = 1/2 + it` for every `δ`. -/
theorem cover_blind_to_defect (δ t : ℝ) : mid (1 / 2 + δ + t * I) = 1 / 2 + t * I := by
  unfold mid
  rw [(cover_surjective t δ).2.2.1]
  ring

/-- **(6) The covering cannot decide the filling.** No predicate of the middle is equivalent to
`M s = s`. A rereading by `HeartEqualsHeart σ ↔ ∀ i, σ i = i` (`closure_iff_fixed`, AF_01): no
reading of the covering decides, at a point, whether the two hearts coincide there; that they
coincide everywhere is RH (`heart_eq_heart_iff_RH`), open. -/
theorem cover_cannot_decide_fill : ¬ ∃ P : ℂ → Prop, ∀ s, (P (mid s) ↔ lineMirror s = s) := by
  rintro ⟨P, hP⟩
  have h0 := hP (1 / 2 + ((0 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I)
  have h1 := hP (1 / 2 + ((1 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I)
  rw [cover_blind_to_defect] at h0 h1
  have f0 : lineMirror (1 / 2 + ((0 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I)
      = 1 / 2 + ((0 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I := (fill_iff_fixed _).2.mpr (by simp)
  have f1 : ¬ lineMirror (1 / 2 + ((1 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I)
      = 1 / 2 + ((1 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I := fun h => by
    have := (fill_iff_fixed _).2.mp h
    norm_num at this
  exact f1 (h1.mp (h0.mpr f0))

/-- **(7) To fill is pointwise.** RH iff `mirrorInv` fixes every zero. -/
theorem fill_is_pointwise (Z : Spectrum ι) : RiemannHypothesis ↔ ∀ i, mirrorInv Z i = i := by
  rw [zeros_fill_iff_RH Z]
  exact forall_congr' fun i => zero_fills_iff_fixed Z i

end CoverNotFill

section WheelLag

open scoped RealInnerProductSpace

section Abstract

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The covering `m(x) = (x + Mx)/2`. -/
def cover (M : E →ₗᵢ[ℝ] E) (x : E) : E := (1 / 2 : ℝ) • (x + M x)

/-- The coupling `c = ⟪x, Mx⟫/‖x‖²`. -/
def coupling (M : E →ₗᵢ[ℝ] E) (x : E) : ℝ := ⟪x, M x⟫ / ‖x‖ ^ 2

/-- The lag `‖x − m(x)‖²/‖x‖²`. -/
def lag (M : E →ₗᵢ[ℝ] E) (x : E) : ℝ := ‖x - cover M x‖ ^ 2 / ‖x‖ ^ 2

theorem sub_cover (M : E →ₗᵢ[ℝ] E) (x : E) : x - cover M x = (1 / 2 : ℝ) • (x - M x) := by
  unfold cover
  module

theorem half_norm_sq (v : E) : ‖(1 / 2 : ℝ) • v‖ ^ 2 = ‖v‖ ^ 2 / 4 := by
  rw [norm_smul, mul_pow, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  ring

/-- **(1) The covering and the lag share the whole.** -/
theorem lag_eq (M : E →ₗᵢ[ℝ] E) {x : E} (hx : x ≠ 0) :
    lag M x = (1 - coupling M x) / 2 ∧ ‖cover M x‖ ^ 2 / ‖x‖ ^ 2 = (1 + coupling M x) / 2 := by
  have hx2 : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  have h1 : ‖x - cover M x‖ ^ 2 = (‖x‖ ^ 2 - ⟪x, M x⟫) / 2 := by
    rw [sub_cover, half_norm_sq, norm_sub_sq_real, M.norm_map]; ring
  have h2 : ‖cover M x‖ ^ 2 = (‖x‖ ^ 2 + ⟪x, M x⟫) / 2 := by
    unfold cover
    rw [half_norm_sq, norm_add_sq_real, M.norm_map]; ring
  unfold lag coupling
  rw [h1, h2]
  constructor <;> field_simp

/-- **(2) No lag iff the point fills.** `lag = 0 ⇔ Mx = x ⇔ c = 1`. -/
theorem lag_zero_iff_fill (M : E →ₗᵢ[ℝ] E) {x : E} (hx : x ≠ 0) :
    (lag M x = 0 ↔ M x = x) ∧ (coupling M x = 1 ↔ M x = x) := by
  have hx2 : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  have first : lag M x = 0 ↔ M x = x := by
    unfold lag
    rw [div_eq_zero_iff, or_iff_left hx2, pow_eq_zero_iff two_ne_zero, norm_eq_zero, sub_cover,
      smul_eq_zero, sub_eq_zero]
    constructor
    · rintro (h | h)
      · norm_num at h
      · exact h.symm
    · intro h; exact Or.inr h.symm
  refine ⟨first, ?_⟩
  rw [← first, (lag_eq M hx).1]
  constructor <;> intro h <;> linarith

/-- **(3) The pivot is the covering times the lag.** -/
theorem pivot_eq_cover_times_lag (M : E →ₗᵢ[ℝ] E) {x : E} (hx : x ≠ 0) :
    1 - coupling M x ^ 2 = 4 * (‖cover M x‖ ^ 2 / ‖x‖ ^ 2) * lag M x := by
  rw [(lag_eq M hx).1, (lag_eq M hx).2]; ring

/-- The positive root of `1 − c² = c` is `(√5 − 1)/2 = 1/φ`. -/
theorem golden_root {c : ℝ} (hc : 0 < c) (h : 1 - c ^ 2 = c) : c = (Real.sqrt 5 - 1) / 2 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have hprod : (c - (Real.sqrt 5 - 1) / 2) * (c + (Real.sqrt 5 + 1) / 2) = 0 := by
    linear_combination (-1) * h - (1 / 4) * h5
  rcases mul_eq_zero.mp hprod with h1 | h1
  · linarith
  · exfalso; linarith

/-- **(4) The golden case.** If the pivot equals the coupling, `c = 1/φ` and twice the lag is
`(3 − √5)/2`. The crossing is forced by the passage from the point to the circle
(`passage_crossing`); reading it as the notch of the Hand is the author's reading. -/
theorem golden_lag (M : E →ₗᵢ[ℝ] E) {x : E} (hx : x ≠ 0) (hc : 0 < coupling M x)
    (hp : 1 - coupling M x ^ 2 = coupling M x) :
    coupling M x = (Real.sqrt 5 - 1) / 2 ∧ 2 * lag M x = (3 - Real.sqrt 5) / 2 := by
  have hc' := golden_root hc hp
  refine ⟨hc', ?_⟩
  rw [(lag_eq M hx).1, hc']; ring

end Abstract

section Hand

open Complex Topimatic.TwoLevels

/-- The mirror of the pair, `conj`, as a real linear isometry of `ℂ`. -/
def conjM : ℂ →ₗᵢ[ℝ] ℂ := Complex.conjLIE.toLinearIsometry

theorem conjM_apply (z : ℂ) : conjM z = (starRingEnd ℂ) z := by
  rfl

/-- The point of the pair, `x = g_S(iδ − t)`. -/
def pairX (S δ t : ℝ) : ℂ := TwoLevels.g S ((δ : ℂ) * I - t)

theorem pairX_ne (S δ t : ℝ) (hS : S ≠ 0) : pairX S δ t ≠ 0 := by
  have hpos : 0 < ‖pairX S δ t‖ ^ 2 := by
    unfold pairX; rw [pair_norm_sq S δ t hS]; exact Real.exp_pos _
  intro h
  rw [h, norm_zero] at hpos
  norm_num at hpos

theorem pair_coupling (S δ t : ℝ) (hS : S ≠ 0) :
    coupling conjM (pairX S δ t) = Real.cos (2 * t * δ / S ^ 2) := by
  unfold coupling pairX
  rw [conjM_apply]
  exact pair_coupling_cos S δ t hS

/-- **(5) The lag of the pair.** `2 · lag = 1 − cos(2tδ/S²)`, the ordinate of the cycloid of radius
`1` parametrized by `φ = 2tδ/S²` (abscissa `φ − sin φ`). -/
theorem pair_lag_cycloid (S δ t : ℝ) (hS : S ≠ 0) :
    2 * lag conjM (pairX S δ t) = 1 - Real.cos (2 * t * δ / S ^ 2) := by
  rw [(lag_eq conjM (pairX_ne S δ t hS)).1, pair_coupling S δ t hS]; ring

theorem pair_fixed_iff (S δ t : ℝ) (hS : S ≠ 0) :
    (starRingEnd ℂ) (pairX S δ t) = pairX S δ t ↔ Real.cos (2 * t * δ / S ^ 2) = 1 := by
  rw [← conjM_apply, ← (lag_zero_iff_fill conjM (pairX_ne S δ t hS)).2, pair_coupling S δ t hS]

theorem cos_still_iff (S δ : ℝ) (hS : S ≠ 0) :
    (∀ t : ℝ, Real.cos (2 * t * δ / S ^ 2) = 1) ↔ δ = 0 := by
  constructor
  · intro h
    by_contra hδ
    have h1 := h (Real.pi * S ^ 2 / (2 * δ))
    have e : 2 * (Real.pi * S ^ 2 / (2 * δ)) * δ / S ^ 2 = Real.pi := by
      field_simp
    rw [e, Real.cos_pi] at h1
    norm_num at h1
  · rintro rfl t
    simp

/-- **(6) The wheel stands still iff the zero fills.** -/
theorem wheel_still_iff_filled (S δ : ℝ) (hS : S ≠ 0) :
    ((∀ t : ℝ, coupling conjM (pairX S δ t) = 1) ↔ δ = 0) ∧
      ((∀ t : ℝ, (starRingEnd ℂ) (pairX S δ t) = pairX S δ t) ↔ δ = 0) := by
  constructor
  · simp_rw [pair_coupling _ _ _ hS]; exact cos_still_iff S δ hS
  · simp_rw [pair_fixed_iff _ _ _ hS]; exact cos_still_iff S δ hS

/-- **(7) For `δ ≠ 0`, the lag vanishes only at isolated contacts**, spaced by `πS²/δ` in `t`;
elsewhere it is positive. -/
theorem lag_contact_isolated (S δ t : ℝ) (hS : S ≠ 0) (hδ : δ ≠ 0) :
    (lag conjM (pairX S δ t) = 0 ↔ ∃ k : ℤ, t = k * Real.pi * S ^ 2 / δ) ∧
      0 ≤ lag conjM (pairX S δ t) ∧
      ((¬ ∃ k : ℤ, t = k * Real.pi * S ^ 2 / δ) → 0 < lag conjM (pairX S δ t)) := by
  have h2 := pair_lag_cycloid S δ t hS
  have hc := Real.cos_le_one (2 * t * δ / S ^ 2)
  have key : lag conjM (pairX S δ t) = 0 ↔ ∃ k : ℤ, t = k * Real.pi * S ^ 2 / δ := by
    have e1 : lag conjM (pairX S δ t) = 0 ↔ Real.cos (2 * t * δ / S ^ 2) = 1 := by
      constructor <;> intro h <;> linarith
    rw [e1, Real.cos_eq_one_iff]
    refine exists_congr fun n => ?_
    rw [show 2 * t * δ / S ^ 2 = 2 * (t * δ / S ^ 2) by ring]
    have e2 : t * δ / S ^ 2 = n * Real.pi ↔ t = n * Real.pi * S ^ 2 / δ := by
      rw [div_eq_iff (pow_ne_zero 2 hS), eq_div_iff hδ]
    rw [← e2]
    constructor <;> intro h <;> linarith
  have hnn : 0 ≤ lag conjM (pairX S δ t) := by linarith
  refine ⟨key, hnn, fun hk => ?_⟩
  rcases hnn.lt_or_eq with h | h
  · exact h
  · exact absurd (key.mp h.symm) hk

/-- **(8) At the floor of the band** (`S² = 4R`), the spacing of the contacts is `4πR/δ`. -/
theorem floor_contact_spacing {R δ S : ℝ} (hS : S ^ 2 = 4 * R) :
    Real.pi * S ^ 2 / δ = 4 * Real.pi * R / δ := by
  rw [hS]; ring

/-- The position of the wheel, `exp(i · 2tδ/S²)`; its real part is the coupling. -/
def wheel (S δ t : ℝ) : ℂ := cexp (((2 * t * δ / S ^ 2 : ℝ) : ℂ) * I)

theorem wheel_re (S δ t : ℝ) : (wheel S δ t).re = Real.cos (2 * t * δ / S ^ 2) := by
  unfold wheel
  rw [Complex.exp_ofReal_mul_I_re]

/-- **(9) The locus of the phase is a point or a circle, nothing between.** This is the image of
`t ↦ exp(i · 2tδ/S²)`, not the rolling wheel. -/
theorem wheel_locus_dichotomy (S δ : ℝ) (hS : S ≠ 0) :
    (δ = 0 → Set.range (wheel S δ) = {1}) ∧
      (δ ≠ 0 → Set.range (wheel S δ) = Metric.sphere (0 : ℂ) 1) := by
  constructor
  · rintro rfl
    have e : wheel S 0 = fun _ => 1 := by
      funext t; unfold wheel; simp
    rw [e, Set.range_const]
  · intro hδ
    ext z
    constructor
    · rintro ⟨t, rfl⟩
      rw [mem_sphere_zero_iff_norm]
      unfold wheel
      exact Complex.norm_exp_ofReal_mul_I _
    · intro hz
      rw [mem_sphere_zero_iff_norm] at hz
      refine ⟨Complex.arg z * S ^ 2 / (2 * δ), ?_⟩
      have e : 2 * (Complex.arg z * S ^ 2 / (2 * δ)) * δ / S ^ 2 = Complex.arg z := by
        field_simp
      unfold wheel
      rw [e]
      have h := Complex.norm_mul_exp_arg_mul_I z
      rw [hz] at h
      simpa using h

/-- **(10) The locus of the phase is a point iff the zero fills; it is the circle iff it does not.** -/
theorem point_iff_filled (S δ : ℝ) (hS : S ≠ 0) :
    ((∃ z, Set.range (wheel S δ) = {z}) ↔ δ = 0) ∧
      (Set.range (wheel S δ) = Metric.sphere (0 : ℂ) 1 ↔ δ ≠ 0) := by
  have hd := wheel_locus_dichotomy S δ hS
  have h1 : (1 : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := by simp
  have hm1 : (-1 : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := by simp
  constructor
  · constructor
    · rintro ⟨z, hz⟩
      by_contra hδ
      rw [hd.2 hδ] at hz
      rw [hz, Set.mem_singleton_iff] at h1 hm1
      have := h1.trans hm1.symm
      norm_num at this
    · intro h; exact ⟨1, hd.1 h⟩
  · constructor
    · intro h hδ
      rw [hd.1 hδ] at h
      rw [← h, Set.mem_singleton_iff] at hm1
      norm_num at hm1
    · exact hd.2

/-- **(11) The covering does not tell the point from the circle.** The middle of `1/2 + δ + it`
and its mirror is `1/2 + it` for every `δ`. -/
theorem cover_blind_point_circle (δ t : ℝ) :
    mid (1 / 2 + δ + t * I) = 1 / 2 + t * I ∧ mid (1 / 2 + δ + t * I) = mid (1 / 2 + t * I) := by
  have h : ∀ d : ℝ, mid (1 / 2 + d + t * I) = 1 / 2 + t * I := by
    intro d
    unfold mid lineMirror
    apply Complex.ext <;> simp
  refine ⟨h δ, ?_⟩
  have h0 := h 0
  simp only [Complex.ofReal_zero, add_zero] at h0
  rw [h δ, h0]

/-- **(12) The circle of the pair.** `ρ` and `Mρ` lie on the circle of centre `m(ρ)` and radius
`|δ|`; that circle is a point iff `δ = 0`. -/
theorem pair_circle_radius (δ t : ℝ) :
    ‖(1 / 2 + δ + t * I) - mid (1 / 2 + δ + t * I)‖ = |δ| ∧
      ‖lineMirror (1 / 2 + δ + t * I) - mid (1 / 2 + δ + t * I)‖ = |δ| ∧ (|δ| = 0 ↔ δ = 0) := by
  rw [(cover_blind_point_circle δ t).1]
  have hl : lineMirror (1 / 2 + δ + t * I) = 1 / 2 - δ + t * I := by
    unfold lineMirror
    (apply Complex.ext <;> simp); ring
  refine ⟨?_, ?_, abs_eq_zero⟩
  · rw [show (1 / 2 + (δ : ℂ) + t * I) - (1 / 2 + t * I) = (δ : ℂ) by ring]
    simp
  · rw [hl, show (1 / 2 - (δ : ℂ) + t * I) - (1 / 2 + t * I) = -(δ : ℂ) by ring, norm_neg]
    simp

/-- **(13) The rolling wheel becomes a line.** Its radius `S²/(2δ)` tends to `+∞` as `δ → 0⁺`. -/
theorem rolling_radius_tendsto (S : ℝ) (hS : S ≠ 0) :
    Filter.Tendsto (fun δ : ℝ => S ^ 2 / (2 * δ)) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  have hinv : Filter.Tendsto (fun δ : ℝ => δ⁻¹) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
    exact tendsto_inv_nhdsGT_zero
  have hc : 0 < S ^ 2 / 2 := by
    have : 0 < S ^ 2 := lt_of_le_of_ne (sq_nonneg S) (Ne.symm (pow_ne_zero 2 hS))
    linarith
  refine (Filter.Tendsto.const_mul_atTop hc hinv).congr fun δ => ?_
  ring

/-- **(14) The product of the two radii** is `S²/2`, independent of the defect; `2R` at the floor. -/
theorem radius_product {δ S R : ℝ} (hδ : δ ≠ 0) :
    |δ| * (S ^ 2 / (2 * |δ|)) = S ^ 2 / 2 ∧ (S ^ 2 = 4 * R → |δ| * (S ^ 2 / (2 * |δ|)) = 2 * R) := by
  have ha : |δ| ≠ 0 := abs_ne_zero.mpr hδ
  have h : |δ| * (S ^ 2 / (2 * |δ|)) = S ^ 2 / 2 := by field_simp
  refine ⟨h, fun hS => ?_⟩
  rw [h, hS]; ring

end Hand

end WheelLag

section CycloidTime

open Real Filter Topology

/-- **(1) The height is the time of the wheel.** With `ρ = S²/(2δ)`, `2tδ/S² = t/ρ` and
`ρ · (t/ρ) = t`. -/
theorem height_is_wheel_time {S δ : ℝ} (hS : S ≠ 0) (hδ : δ ≠ 0) (t : ℝ) :
    2 * t * δ / S ^ 2 = t / (S ^ 2 / (2 * δ)) ∧ (S ^ 2 / (2 * δ)) * (t / (S ^ 2 / (2 * δ))) = t := by
  have hS2 : S ^ 2 ≠ 0 := pow_ne_zero 2 hS
  constructor
  · field_simp
  · field_simp

theorem cos_eq_half (φ : ℝ) : cos φ = 1 - 2 * sin (φ / 2) ^ 2 ∧ sin φ = 2 * sin (φ / 2) * cos (φ / 2) := by
  have h1 := cos_two_mul (φ / 2)
  have h2 := sin_two_mul (φ / 2)
  have h3 := sin_sq_add_cos_sq (φ / 2)
  rw [show 2 * (φ / 2) = φ by ring] at h1 h2
  exact ⟨by linear_combination h1 + 2 * h3, h2⟩

/-- **(2) The speed of the cycloid point.** -/
theorem cycloid_speed (ρ φ : ℝ) :
    HasDerivAt (fun x => ρ * (x - sin x)) (ρ * (1 - cos φ)) φ ∧
      HasDerivAt (fun x => ρ * (1 - cos x)) (ρ * sin φ) φ ∧
      Real.sqrt ((ρ * (1 - cos φ)) ^ 2 + (ρ * sin φ) ^ 2) = 2 * |ρ| * |sin (φ / 2)| := by
  refine ⟨?_, ?_, ?_⟩
  · exact ((hasDerivAt_id φ).sub (hasDerivAt_sin φ)).const_mul ρ
  · have := ((hasDerivAt_const φ (1 : ℝ)).sub (hasDerivAt_cos φ)).const_mul ρ
    convert this using 1
    ring
  · obtain ⟨hc, hs⟩ := cos_eq_half φ
    have e : (ρ * (1 - cos φ)) ^ 2 + (ρ * sin φ) ^ 2 = (2 * |ρ| * |sin (φ / 2)|) ^ 2 := by
      have hr : (2 * |ρ| * |sin (φ / 2)|) ^ 2 = 4 * ρ ^ 2 * sin (φ / 2) ^ 2 := by
        rw [mul_pow, mul_pow, sq_abs, sq_abs]; ring
      rw [hr, hc, hs]
      have h3 := sin_sq_add_cos_sq (φ / 2)
      linear_combination (4 * ρ ^ 2 * sin (φ / 2) ^ 2) * h3
    rw [e, Real.sqrt_sq (by positivity)]

/-- `∫₀^{2π} sin(φ/2) dφ = 4`. -/
theorem integral_sin_half : ∫ φ in (0 : ℝ)..2 * π, sin (φ / 2) = 4 := by
  rw [intervalIntegral.integral_comp_div sin two_ne_zero]
  rw [show (0 : ℝ) / 2 = 0 by norm_num, show 2 * π / 2 = π by ring, integral_sin, cos_zero,
    cos_pi, smul_eq_mul]
  norm_num

/-- **(3) The arch is longer than its base, by the same factor `4/π`**, which depends on no choice. -/
theorem cycloid_arch_length (ρ : ℝ) (hρ : 0 < ρ) :
    (∫ φ in (0 : ℝ)..2 * π, 2 * ρ * sin (φ / 2)) = 8 * ρ ∧
      8 * ρ / (2 * π * ρ) = 4 / π ∧ 1 < 4 / π ∧
      (∀ φ ∈ Set.Icc (0 : ℝ) (2 * π), 0 ≤ sin (φ / 2)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [intervalIntegral.integral_const_mul, integral_sin_half]; ring
  · have : π ≠ 0 := pi_ne_zero
    field_simp
    ring
  · rw [lt_div_iff₀ pi_pos]; linarith [pi_lt_four]
  · intro φ hφ
    apply sin_nonneg_of_nonneg_of_le_pi
    · linarith [hφ.1]
    · linarith [hφ.2]

/-- **(4) The next contact recedes as the zero nears the line.** `2π · S²/(2δ) = πS²/δ → +∞`. -/
theorem contact_spacing_tendsto (S : ℝ) (hS : S ≠ 0) :
    (∀ δ : ℝ, 2 * π * (S ^ 2 / (2 * δ)) = π * S ^ 2 / δ) ∧
      Tendsto (fun δ : ℝ => π * S ^ 2 / δ) (𝓝[>] 0) atTop := by
  refine ⟨fun δ => by
    rcases eq_or_ne δ 0 with h | h
    · subst h; simp
    · field_simp, ?_⟩
  have hc : 0 < π * S ^ 2 := by
    have : 0 < S ^ 2 := lt_of_le_of_ne (sq_nonneg S) (Ne.symm (pow_ne_zero 2 hS))
    positivity
  refine (Tendsto.const_mul_atTop hc tendsto_inv_nhdsGT_zero).congr fun δ => ?_
  ring

/-- **(5) The arch of the wheel of radius `δ`** has length `8δ`: `R = 8δ` iff `R` is that length. -/
theorem arch_of_pair_circle (δ R : ℝ) (hδ : 0 < δ) :
    (R = ∫ φ in (0 : ℝ)..2 * π, 2 * δ * sin (φ / 2)) ↔ R = 8 * δ := by
  rw [(cycloid_arch_length δ hδ).1]

/-- **(6) Zero speed exactly at the contacts**, with vertical tangent there. -/
theorem contact_speed_zero (ρ φ : ℝ) (hρ : ρ ≠ 0) :
    (2 * |ρ| * |sin (φ / 2)| = 0 ↔ ∃ k : ℤ, φ = k * (2 * π)) ∧
      ρ * (1 - cos φ) = 2 * ρ * sin (φ / 2) ^ 2 ∧
      ρ * sin φ = 2 * ρ * sin (φ / 2) * cos (φ / 2) := by
  obtain ⟨hc, hs⟩ := cos_eq_half φ
  refine ⟨?_, by rw [hc]; ring, by rw [hs]; ring⟩
  have ha : 2 * |ρ| ≠ 0 := by positivity
  rw [mul_eq_zero, or_iff_right ha, abs_eq_zero, sin_eq_zero_iff]
  refine exists_congr fun k => ?_
  constructor <;> intro h <;> linarith

/-- **(7) The height is half the square of the speed** (radius `ρ`: `speed² = 2ρ · y`). This is the
law that makes the cycloid the curve of least time; the minimality is not proved here. -/
theorem speed_sq_eq_two_height (ρ φ : ℝ) :
    (2 * |ρ| * |sin (φ / 2)|) ^ 2 = 2 * ρ * (ρ * (1 - cos φ)) := by
  rw [mul_pow, mul_pow, sq_abs, sq_abs, (cos_eq_half φ).1]
  ring

/-- **(8) The golden case on the cycloid** (`golden_lag`, reread). The crossing `cos θ = 1/φ` is
forced by the passage from the point to the circle (`passage_crossing`); reading it as the notch of
the Hand is the author's reading. -/
theorem golden_height {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ π) (hc : cos θ = (Real.sqrt 5 - 1) / 2) :
    1 - cos θ = (3 - Real.sqrt 5) / 2 ∧
      (2 * |(1 : ℝ)| * |sin (θ / 2)|) ^ 2 = 3 - Real.sqrt 5 ∧
      sin θ ^ 2 = (1 - cos θ) * (1 + cos θ) ∧
      sin θ ^ 2 = (Real.sqrt 5 - 1) / 2 ∧ sin θ ^ 2 = cos θ ∧ 0 < θ ∧ θ < π / 2 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have hgt : 1 < Real.sqrt 5 := by nlinarith
  have hlt : Real.sqrt 5 < 3 := by nlinarith
  have hsc : sin θ ^ 2 = (1 - cos θ) * (1 + cos θ) := by
    linear_combination sin_sq_add_cos_sq θ
  have hsq : sin θ ^ 2 = (Real.sqrt 5 - 1) / 2 := by
    rw [hsc, hc]; linear_combination (-1 / 4) * h5
  refine ⟨by rw [hc]; ring, ?_, hsc, hsq, by rw [hsq, hc], ?_, ?_⟩
  · rw [speed_sq_eq_two_height, hc]; ring
  · rcases h0.eq_or_lt with h | h
    · subst h
      rw [cos_zero] at hc
      linarith
    · exact h
  · by_contra h
    push Not at h
    have := cos_nonpos_of_pi_div_two_le_of_le h (by linarith [pi_pos])
    linarith

end CycloidTime

section Junction

open Complex Topimatic.MirrorTate Classical

variable {ι : Type*}

/-- The radius of the circle of a pair: `‖s − m(s)‖ = |Re s − 1/2|`. -/
theorem circle_radius_eq (s : ℂ) : ‖s - mid s‖ = |s.re - 1 / 2| := by
  have e : s - mid s = ((s.re - 1 / 2 : ℝ) : ℂ) := by
    unfold mid lineMirror
    apply Complex.ext <;> simp
  rw [e, Complex.norm_real, Real.norm_eq_abs]

/-- The circle of a pair is a point iff the point is its own mirror. -/
theorem circle_point_iff_fixed (s : ℂ) : ‖s - mid s‖ = 0 ↔ lineMirror s = s := by
  rw [norm_eq_zero, sub_eq_zero, eq_comm]
  unfold mid
  exact (fill_iff_fixed s).1

/-- **(J1) Full cohomology iff every circle is a point.** For a mirror-stable finite set `F` of
zeros, `card Ĥ⁰ = 2^card F` iff, for each `i ∈ F`, the circle of the pair of `ρ_i = 1/2 + iγ_i` has
radius `0`. A rereading of `tate_H0_full_iff` and `zero_fills_iff_fixed`. -/
theorem cohomology_full_iff_circles_points (Z : Spectrum ι) (F : Finset ι)
    (hF : ∀ i ∈ F, mirrorInv Z i ∈ F) :
    Nat.card (H0 (mirOn Z F hF)) = 2 ^ Nat.card F ↔
      ∀ i ∈ F, ‖(1 / 2 + I * Z.γ i) - mid (1 / 2 + I * Z.γ i)‖ = 0 := by
  rw [tate_H0_full_iff _ (mirOn_inv Z F hF)]
  constructor
  · intro h i hi
    rw [circle_point_iff_fixed, zero_fills_iff_fixed]
    exact congrArg Subtype.val (h ⟨i, hi⟩)
  · intro h x
    apply Subtype.ext
    have := h x.1 x.2
    rw [circle_point_iff_fixed, zero_fills_iff_fixed] at this
    exact this

/-- The pair `{i, mirrorInv i}` is stable under the mirror. -/
theorem pair_stable (Z : Spectrum ι) (i : ι) :
    ∀ j ∈ ({i, mirrorInv Z i} : Finset ι), mirrorInv Z j ∈ ({i, mirrorInv Z i} : Finset ι) := by
  intro j hj
  rw [Finset.mem_insert, Finset.mem_singleton] at hj
  rw [Finset.mem_insert, Finset.mem_singleton]
  rcases hj with hj | hj
  · right; rw [hj]
  · left; rw [hj, mirrorInv_inv]

/-- **(J1) On one pair.** `Ĥ⁰` of the pair `{ρ, Mρ}` is full iff `Re ρ = 1/2`, iff, for any width
`S ≠ 0`, the locus of the phase at the defect `Re ρ − 1/2` is a point (`point_iff_filled`). -/
theorem pair_cohomology_full_iff (Z : Spectrum ι) (i : ι) {S : ℝ} (hS : S ≠ 0) :
    (Nat.card (H0 (mirOn Z {i, mirrorInv Z i} (pair_stable Z i))) =
        2 ^ Nat.card ({i, mirrorInv Z i} : Finset ι) ↔ (1 / 2 + I * Z.γ i).re = 1 / 2) ∧
      ((1 / 2 + I * Z.γ i).re = 1 / 2 ↔
        ∃ z, Set.range (wheel S ((1 / 2 + I * Z.γ i).re - 1 / 2)) = {z}) := by
  refine ⟨?_, ?_⟩
  · rw [cohomology_full_iff_circles_points]
    constructor
    · intro h
      have := h i (Finset.mem_insert_self _ _)
      rw [circle_radius_eq, abs_eq_zero, sub_eq_zero] at this
      exact this
    · intro h j hj
      rw [circle_radius_eq, abs_eq_zero, sub_eq_zero]
      rw [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with hj | hj
      · rw [hj]; exact h
      · have hfix : mirrorInv Z i = i := by
          rw [← zero_fills_iff_fixed, (fill_iff_fixed _).2]; exact h
        rw [hj, hfix]; exact h
  · rw [(point_iff_filled S _ hS).1, sub_eq_zero]

/-- **(J2) The crossing on the passage.** For `c ≥ 0`: the pivot `1 − c²` is below the coupling `c`
iff `c > (√5 − 1)/2`, equal to it iff `c = (√5 − 1)/2`; at the point (`c = 1`) the pivot is `0 < 1`,
at the Index (`c = 0`) it is `1 > 0`; at the crossing, `1 − c = (3 − √5)/2`, twice the lag
(`lag_eq`). The crossing is forced by the passage from the point (`c = 1`) to the circle (the Index,
`c = 0`), once only; reading it as the notch of the Hand is the author's reading. -/
theorem passage_crossing {c : ℝ} (hc : 0 ≤ c) :
    (1 - c ^ 2 < c ↔ (Real.sqrt 5 - 1) / 2 < c) ∧
      (1 - c ^ 2 = c ↔ c = (Real.sqrt 5 - 1) / 2) ∧
      ((1 : ℝ) - 1 ^ 2 < 1 ∧ (0 : ℝ) < 1 - 0 ^ 2) ∧
      (c = (Real.sqrt 5 - 1) / 2 → 1 - c = (3 - Real.sqrt 5) / 2) := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have hp : 0 < c + (Real.sqrt 5 + 1) / 2 := by linarith
  have key : 1 - c ^ 2 - c = -((c - (Real.sqrt 5 - 1) / 2) * (c + (Real.sqrt 5 + 1) / 2)) := by
    linear_combination (-1 / 4) * h5
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩, by norm_num, fun h => ?_⟩
  · nlinarith
  · nlinarith
  · have h0 : (c - (Real.sqrt 5 - 1) / 2) * (c + (Real.sqrt 5 + 1) / 2) = 0 := by linarith
    rcases mul_eq_zero.mp h0 with h1 | h1
    · linarith
    · exfalso; linarith
  · rw [h]; linear_combination (-1 / 4) * h5
  · rw [h]; ring

/-! ### The MAND and the XOR of the pair -/

open Matrix in
/-- The XOR of the cone at the identity weight: `xor 1 p q = p·p + q·q − 2 p·q`. -/
theorem xor_one_eq {n : Type*} [Fintype n] [DecidableEq n] (p q : n → ℝ) :
    ConeCross.xor 1 p q = p ⬝ᵥ p + q ⬝ᵥ q - 2 * (p ⬝ᵥ q) := by
  simp [ConeCross.xor, ConeCross.crossTerm, ConePinch.qf, ConePinch.bf, Matrix.one_mulVec]

/-- **The MAND is the complement of the XOR of the pair.** For a map `σ` of a finite set of
occurrences and the Kronecker vectors `eᵢ`, the XOR at the identity weight of the pair
(occurrence `eᵢ`, reflection `e_{σ i}`) is `2 − 2·MAND`; hence `MAND = 1 − XOR/2`, and the MAND is
`1` iff the XOR of the pair is `0`. The MAND (`AliciaHeart.mandDiagonal`, the MAND of Proof) counts
what is filled; the XOR of the pair measures the lag that the covering does not see. The XOR of ζ at
`Sadm` (`xor_zeta_iff_RH`) is weighted by the matrix of the primes; this statement is at the identity
weight. A rereading of `mandDiagonal_eq`; no new equivalence to RH. -/
theorem mand_eq_one_sub_xor {n : Type*} [Fintype n] [DecidableEq n] (σ : n → n) (i : n) :
    ConeCross.xor 1 (Pi.single i 1) (Pi.single (σ i) 1) = 2 - 2 * AliciaHeart.mandDiagonal σ i ∧
      AliciaHeart.mandDiagonal σ i = 1 - ConeCross.xor 1 (Pi.single i 1) (Pi.single (σ i) 1) / 2 ∧
      (AliciaHeart.mandDiagonal σ i = 1 ↔
        ConeCross.xor 1 (Pi.single i 1) (Pi.single (σ i) 1) = 0) := by
  have hx : ConeCross.xor 1 (Pi.single i 1) (Pi.single (σ i) 1) =
      2 - 2 * AliciaHeart.mandDiagonal σ i := by
    rw [xor_one_eq, AliciaHeart.mandDiagonal_eq]
    by_cases h : σ i = i
    · simp [h]; norm_num
    · simp [h]
      norm_num
  refine ⟨hx, by rw [hx]; ring, ?_⟩
  rw [hx]
  constructor <;> intro h <;> linarith

/-! ### The covering, the MAND and the lag -/

/-- On the plane, the MAND of a point under the mirror of the line is `1` iff the point is its own
mirror (`mandDiagonal_eq`). -/
theorem mand_eq_one_iff_fixed (s : ℂ) :
    AliciaHeart.mandDiagonal lineMirror s = 1 ↔ lineMirror s = s := by
  rw [AliciaHeart.mandDiagonal_eq]
  split_ifs with h <;> simp [h]

/-- On a zero `ρ_i = 1/2 + iγ_i`, the MAND of the occurrence is `1` iff the zero fills the line.
A rereading of `mandDiagonal_eq` and `zero_fills_iff_fixed`. -/
theorem mand_zero_eq_one_iff_fills {ι : Type*} (Z : Spectrum ι) (i : ι) :
    AliciaHeart.mandDiagonal (mirrorInv Z) i = 1 ↔
      lineMirror (1 / 2 + I * Z.γ i) = 1 / 2 + I * Z.γ i := by
  rw [AliciaHeart.mandDiagonal_eq, zero_fills_iff_fixed]
  split_ifs with h <;> simp [h]

/-- **The covering cannot decide the MAND.** No predicate of the middle `m(s)` is equivalent to
`MAND(s) = 1`. A rereading of `cover_cannot_decide_fill` through `mand_eq_one_iff_fixed`; no new
equivalence to RH. -/
theorem cover_cannot_decide_mand :
    ¬ ∃ P : ℂ → Prop, ∀ s, (P (mid s) ↔ AliciaHeart.mandDiagonal lineMirror s = 1) := by
  rintro ⟨P, hP⟩
  apply cover_cannot_decide_fill
  exact ⟨P, fun s => (hP s).trans (mand_eq_one_iff_fixed s)⟩

/-- **The covering is blind to the lag.** For `S ≠ 0` and `δ ≠ 0`: at every `t`, the point
`1/2 + δ + it` has the middle of the filled point `1/2 + it`; the lag of its pair is positive at
some `t`; for `δ = 0`, the lag of the pair is `0` at every `t`. A rereading of
`cover_blind_to_defect`, `pair_lag_cycloid` and `cos_still_iff`; no new equivalence to RH. -/
theorem cover_blind_to_lag (S δ : ℝ) (hS : S ≠ 0) (hδ : δ ≠ 0) :
    (∀ t : ℝ, mid (1 / 2 + δ + t * I) = mid (1 / 2 + ((0 : ℝ) : ℂ) + t * I)) ∧
      (∃ t : ℝ, 0 < lag conjM (pairX S δ t)) ∧
      (∀ t : ℝ, lag conjM (pairX S 0 t) = 0) := by
  refine ⟨fun t => by rw [cover_blind_to_defect, cover_blind_to_defect], ?_, fun t => ?_⟩
  · obtain ⟨t, ht⟩ := not_forall.mp (mt (cos_still_iff S δ hS).1 hδ)
    refine ⟨t, ?_⟩
    have h2 := pair_lag_cycloid S δ t hS
    have hlt : Real.cos (2 * t * δ / S ^ 2) < 1 := lt_of_le_of_ne (Real.cos_le_one _) ht
    linarith
  · have h2 := pair_lag_cycloid S 0 t hS
    rw [mul_zero, zero_div, Real.cos_zero, sub_self] at h2
    linarith

/-! ### The XOR of the pair in coordinates -/

namespace Coord

variable {n : ℕ}

/-- The squared norm `Σ xᵢ²`. -/
def sqNorm (x : Fin n → ℝ) : ℝ := ∑ i, x i ^ 2

/-- The pairing `Σ xᵢ yᵢ`. -/
def pairing (x y : Fin n → ℝ) : ℝ := ∑ i, x i * y i

/-- The coupling `c = ⟨x, Mx⟩/‖x‖²`. -/
def coupling (M : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) : ℝ :=
  pairing x (M x) / sqNorm x

/-- The lag `(1 − c)/2`. -/
def lag (M : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) : ℝ := (1 - coupling M x) / 2

/-- The covering `m = (x + y)/2`, coordinate by coordinate. -/
def coverC (x y : Fin n → ℝ) : Fin n → ℝ := fun i => (x i + y i) / 2

/-- The XOR of the pair `Σ (xᵢ − yᵢ)²`. -/
def xorPair (x y : Fin n → ℝ) : ℝ := ∑ i, (x i - y i) ^ 2

/-- The XOR of the pair is the XOR of the cone at the identity weight. -/
theorem xorPair_eq_xor (x y : Fin n → ℝ) : xorPair x y = ConeCross.xor 1 x y := by
  unfold xorPair
  simp only [ConeCross.xor, ConeCross.crossTerm, ConePinch.qf, ConePinch.bf, Matrix.one_mulVec,
    dotProduct]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

/-- The square of the difference, expanded. -/
theorem xorPair_expand (x y : Fin n → ℝ) :
    xorPair x y = sqNorm x + sqNorm y - 2 * pairing x y := by
  unfold xorPair sqNorm pairing
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

/-- The squared norm vanishes only at `0`. -/
theorem sqNorm_ne_zero {x : Fin n → ℝ} (hx : x ≠ 0) : sqNorm x ≠ 0 := by
  intro h
  apply hx
  funext i
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (x j))).1 h i
    (Finset.mem_univ i)
  simpa using this

/-- **Twice the lag is the XOR of the pair over twice the squared norm.** For a mirror `M` that
keeps `Σ xᵢ²` and `x ≠ 0`: `2·lag = XOR(x, Mx)/(2‖x‖²)`. At the identity weight; the XOR of ζ at
`Sadm` (`xor_zeta_iff_RH`) is weighted by the matrix of the primes. A rereading; no new equivalence
to RH. -/
theorem two_lag_eq_xor (M : (Fin n → ℝ) → (Fin n → ℝ)) {x : Fin n → ℝ}
    (hM : sqNorm (M x) = sqNorm x) (hx : x ≠ 0) :
    2 * lag M x = xorPair x (M x) / (2 * sqNorm x) := by
  have h0 := sqNorm_ne_zero hx
  unfold lag coupling
  rw [xorPair_expand, hM]
  first
    | (field_simp; done)
    | (field_simp; ring)

/-- **The squared norm splits into the covering and the XOR of the pair.** If `Σ yᵢ² = Σ xᵢ²`,
`‖x‖² = ‖(x + y)/2‖² + XOR(x, y)/4`. A rereading; no new equivalence to RH. -/
theorem norm_split_cover_xor (x y : Fin n → ℝ) (hM : sqNorm y = sqNorm x) :
    sqNorm x = sqNorm (coverC x y) + xorPair x y / 4 := by
  unfold sqNorm coverC xorPair at *
  have e1 : ∑ i, (((x i + y i) / 2) ^ 2 + (x i - y i) ^ 2 / 4) = ∑ i, (x i ^ 2 + y i ^ 2) / 2 :=
    Finset.sum_congr rfl (fun i _ => by ring)
  rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, Finset.sum_add_distrib] at e1
  linarith

/-- The XOR of the pair is `0` iff the two points coincide. -/
theorem xorPair_eq_zero_iff (x y : Fin n → ℝ) : xorPair x y = 0 ↔ x = y := by
  unfold xorPair
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (x i - y i))]
  constructor
  · intro h
    funext i
    have := h i (Finset.mem_univ i)
    rw [pow_eq_zero_iff two_ne_zero, sub_eq_zero] at this
    exact this
  · intro h i _
    rw [h, sub_self]
    ring

/-- **The XOR of the pair against the covering and the filling.** For a mirror `M` that keeps
`Σ xᵢ²`: `‖x‖² = ‖m(x)‖² + XOR(x, Mx)/4`, and `XOR(x, Mx) = 0` iff `Mx = x`. A rereading; no new
equivalence to RH. -/
theorem xor_cover_fill (M : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ)
    (hM : sqNorm (M x) = sqNorm x) :
    sqNorm x = sqNorm (coverC x (M x)) + xorPair x (M x) / 4 ∧
      (xorPair x (M x) = 0 ↔ M x = x) :=
  ⟨norm_split_cover_xor x (M x) hM, (xorPair_eq_zero_iff x (M x)).trans eq_comm⟩

end Coord

end Junction

end Topimatic.MirrorCover
