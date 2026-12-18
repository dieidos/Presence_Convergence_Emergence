/- Principal attachment: T12; location: Proof.
Used by the 33 anchors: none (outside the closure of the 33 anchors).
Role: support of T12, attached to its link of the schema path; not a proved step of the path. -/
import Proof.«7_The_E_cycle».«74_Band_squares».T12_10_SeparatedBlocks
import Proof.«5_The_P_cycle».«54_Almost_all_centres».T06_03_LipschitzK
import Proof.«5_The_P_cycle».«51_Barrier_for_upper_bounds».T04_01_PropositionN

/-! Separated blocks, completed: the archimedean term in `log C`, and the height where the bracket
wins. This closes the two points left open by `T12_10_SeparatedBlocks.lean`.
1. The bound `Uupper` on the smoothed density grows linearly in the height `C`. Here, by the Binet bound
   (`BinetBound`, proved: `ClauseC.binetBound`), `|Re ψ(¼ + iy)| ≤ aPsi + 1 + log(1 + |y|)`
   (`psi_log`), hence `|arch_S(c)| ≤ (1/2π)·((aPsi + 1 + log(1 + |c|))·S√π + S·S√(2π))`
   (`abs_archTerm_le_log`) and the bound `Ulog S C`, in `log C`.
2. At small width, a height where the bracket exceeds `2·primeB S` is needed. Here
   `height S` is explicit, and `1/4 ≤ bracket S 1 c − 2·primeB S` at `c = height S`
   (`bracket_wins`).

Hence, with no hypothesis on the zeros and no condition left open:
* `separated_block_all_widths`: for every width `S > 0` and every block of centers in
  `[height S, C]`, pairwise separated by at least `d`, all signs:
  `(S/(8√π) − (card − 1)·exp(−(d/2)²/S²)·Ulog S C)·Σ v² ≤ quad (primeMatrix S c) v`. -/

noncomputable section

open Matrix Topimatic Topimatic.Fine MeasureTheory Complex

namespace Topimatic.SeparatedBlocksFinal

open RigidityFull EmergenceReturn TauMuBounds EmergenceBound SeparatedBlocks

variable {ι n : Type*} [Fintype n] [DecidableEq n]

/-! ### The archimedean term in `log` -/

/-- **`ψ` on the line `Re z = ¼` grows at most like a logarithm** (by the Binet bound). -/
lemma psi_log (y : ℝ) :
    |(digammaC (1 / 4 + I * (y : ℂ))).re| ≤ aPsi + 1 + Real.log (1 + |y|) := by
  have ha := binet_aPsi_nonneg
  have hpos : ∀ t : ℝ, 1 ≤ t →
      |(digammaC (1 / 4 + I * (t : ℂ))).re| ≤ aPsi + 1 + Real.log (1 + t) := by
    intro t ht
    have hup := ClauseC.binetBound.upper t ht
    have hlo := ClauseC.binetBound.lower t ht
    have hlog0 : 0 ≤ Real.log t := Real.log_nonneg ht
    have hlog1 : 0 ≤ Real.log (1 + t) := Real.log_nonneg (by linarith)
    have hinv : 1 / (2 * t) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    rw [abs_le]
    constructor <;> linarith
  rcases le_or_gt |y| 1 with h | h
  · have h1 := binet_aPsi_le h
    have hlog : 0 ≤ Real.log (1 + |y|) := Real.log_nonneg (by linarith [abs_nonneg y])
    linarith
  · rcases le_total 0 y with h0 | h0
    · rw [abs_of_nonneg h0] at h ⊢
      exact hpos y h.le
    · rw [abs_of_nonpos h0] at h ⊢
      have := hpos (-y) h.le
      rwa [binet_re_neg] at this

/-- The pointwise bound on the integrand, in `log`. -/
lemma integrand_le_log {S : ℝ} (hS : 0 < S) (c r : ℝ) :
    ‖Real.exp (-((r - c) / S) ^ 2) * (digammaC (1 / 4 + I * ((r : ℂ) / 2))).re‖
      ≤ (aPsi + 1 + Real.log (1 + |c|)) * Real.exp (-(1 / S ^ 2) * (r - c) ^ 2)
        + S * Real.exp (-(1 / (2 * S ^ 2)) * (r - c) ^ 2) := by
  set u : ℝ := r - c with hu
  have e1 : -((r - c) / S) ^ 2 = -(1 / S ^ 2) * u ^ 2 := by rw [hu]; field_simp
  have harg : (1 / 4 + I * ((r : ℂ) / 2)) = (1 / 4 + I * (((r / 2 : ℝ)) : ℂ)) := by push_cast; ring
  have hc0 : (0 : ℝ) < 1 + |c| := by linarith [abs_nonneg c]
  have hu0 : (0 : ℝ) < 1 + |u| := by linarith [abs_nonneg u]
  -- log(1 + |r/2|) ≤ log(1 + |c|) + |u|
  have hlog : Real.log (1 + |r / 2|) ≤ Real.log (1 + |c|) + |u| := by
    have hr : |r / 2| ≤ |c| + |u| := by
      have h1 : |r / 2| ≤ |r| := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith [abs_nonneg r]
      have h2 : |r| ≤ |c| + |u| := by
        have : r = c + u := by rw [hu]; ring
        rw [this]; exact abs_add_le c u
      linarith
    have hprod : 1 + |r / 2| ≤ (1 + |c|) * (1 + |u|) := by
      nlinarith [mul_nonneg (abs_nonneg c) (abs_nonneg u)]
    calc Real.log (1 + |r / 2|) ≤ Real.log ((1 + |c|) * (1 + |u|)) :=
          Real.log_le_log (by linarith [abs_nonneg (r / 2)]) hprod
      _ = Real.log (1 + |c|) + Real.log (1 + |u|) := Real.log_mul hc0.ne' hu0.ne'
      _ ≤ Real.log (1 + |c|) + |u| := by
          have := Real.log_le_sub_one_of_pos hu0
          linarith
  have hψ : |(digammaC (1 / 4 + I * ((r : ℂ) / 2))).re|
      ≤ (aPsi + 1 + Real.log (1 + |c|)) + |u| := by
    rw [harg]
    exact (psi_log (r / 2)).trans (by linarith)
  have hE0 : 0 < Real.exp (-(1 / S ^ 2) * u ^ 2) := Real.exp_pos _
  have hmom : |u| * Real.exp (-(1 / S ^ 2) * u ^ 2) ≤ S * Real.exp (-(1 / (2 * S ^ 2)) * u ^ 2) := by
    have h1 := LipschitzK.abs_le_exp_half_sq (u / S)
    have e2 : (u / S) ^ 2 / 2 = u ^ 2 / (2 * S ^ 2) := by field_simp
    rw [e2, abs_div, abs_of_pos hS, div_le_iff₀ hS] at h1
    have e3 : Real.exp (u ^ 2 / (2 * S ^ 2)) * Real.exp (-(1 / S ^ 2) * u ^ 2)
        = Real.exp (-(1 / (2 * S ^ 2)) * u ^ 2) := by
      rw [← Real.exp_add]; congr 1; field_simp; ring
    calc |u| * Real.exp (-(1 / S ^ 2) * u ^ 2)
        ≤ (Real.exp (u ^ 2 / (2 * S ^ 2)) * S) * Real.exp (-(1 / S ^ 2) * u ^ 2) :=
          mul_le_mul_of_nonneg_right h1 hE0.le
      _ = S * (Real.exp (u ^ 2 / (2 * S ^ 2)) * Real.exp (-(1 / S ^ 2) * u ^ 2)) := by ring
      _ = S * Real.exp (-(1 / (2 * S ^ 2)) * u ^ 2) := by rw [e3]
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), e1]
  calc Real.exp (-(1 / S ^ 2) * u ^ 2) * |(digammaC (1 / 4 + I * ((r : ℂ) / 2))).re|
      ≤ Real.exp (-(1 / S ^ 2) * u ^ 2) * ((aPsi + 1 + Real.log (1 + |c|)) + |u|) :=
        mul_le_mul_of_nonneg_left hψ hE0.le
    _ = (aPsi + 1 + Real.log (1 + |c|)) * Real.exp (-(1 / S ^ 2) * u ^ 2)
          + |u| * Real.exp (-(1 / S ^ 2) * u ^ 2) := by ring
    _ ≤ _ := by linarith

/-- **The archimedean term grows at most like `log(1 + |c|)`.** -/
theorem abs_archTerm_le_log {S : ℝ} (hS : 0 < S) (c : ℝ) :
    |archTerm S c| ≤ 1 / (2 * Real.pi)
      * ((aPsi + 1 + Real.log (1 + |c|)) * Real.sqrt (Real.pi / (1 / S ^ 2))
        + S * Real.sqrt (Real.pi / (1 / (2 * S ^ 2)))) := by
  have hb1 : (0 : ℝ) < 1 / S ^ 2 := by positivity
  have hb2 : (0 : ℝ) < 1 / (2 * S ^ 2) := by positivity
  have hg : Integrable (fun r : ℝ =>
      (aPsi + 1 + Real.log (1 + |c|)) * Real.exp (-(1 / S ^ 2) * (r - c) ^ 2)
        + S * Real.exp (-(1 / (2 * S ^ 2)) * (r - c) ^ 2)) :=
    ((ArchUpper.gauss_integrable hb1 c).const_mul _).add
      ((ArchUpper.gauss_integrable hb2 c).const_mul _)
  have hle := norm_integral_le_of_norm_le hg
    (Filter.Eventually.of_forall fun r => integrand_le_log hS c r)
  rw [integral_add ((ArchUpper.gauss_integrable hb1 c).const_mul _)
      ((ArchUpper.gauss_integrable hb2 c).const_mul _),
    integral_const_mul, integral_const_mul, ArchUpper.gauss_integral,
    ArchUpper.gauss_integral] at hle
  have hpi : 0 < 1 / (2 * Real.pi) := by positivity
  unfold archTerm
  rw [abs_mul, abs_of_pos hpi]
  exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hle) hpi.le

/-- The upper bound on `|k_S|` over `|c| ≤ C`, in `log C`. -/
def Ulog (S C : ℝ) : ℝ :=
  2 * Real.exp (1 / (4 * S ^ 2))
    + 1 / (2 * Real.pi) * ((aPsi + 1 + Real.log (1 + C)) * Real.sqrt (Real.pi / (1 / S ^ 2))
        + S * Real.sqrt (Real.pi / (1 / (2 * S ^ 2))))
    + S / (2 * Real.sqrt Real.pi) * |Real.log Real.pi| + S / Real.sqrt Real.pi * primeB S

lemma Ulog_nonneg {S C : ℝ} (hS : 0 < S) (hC : 0 ≤ C) : 0 ≤ Ulog S C := by
  unfold Ulog
  have ha := binet_aPsi_nonneg
  have hB := Topimatic.primeB_nonneg S
  have hpi := Real.pi_pos
  have hlog : 0 ≤ Real.log (1 + C) := Real.log_nonneg (by linarith)
  positivity

/-- **The smoothed density is bounded by a `log C` term on `[−C, C]`.** -/
lemma abs_k_le_Ulog (Z : Spectrum ι) {S c C : ℝ} (hS : 0 < S) (hc : |c| ≤ C) :
    |k Z.γ S c| ≤ Ulog S C := by
  have h1 := Straddle.abs_k_le Z (HandChain.explicitFormula_all Z) hS c
  have h2 := abs_archTerm_le_log hS c
  have ha := binet_aPsi_nonneg
  have hS2 : (0 : ℝ) < S ^ 2 := by positivity
  have hexp : Real.exp ((1 / 4 - c ^ 2) / S ^ 2) ≤ Real.exp (1 / (4 * S ^ 2)) := by
    refine Real.exp_le_exp.mpr ?_
    rw [div_le_div_iff₀ hS2 (by positivity)]
    nlinarith [sq_nonneg c]
  have hlog : Real.log (1 + |c|) ≤ Real.log (1 + C) :=
    Real.log_le_log (by linarith [abs_nonneg c]) (by linarith)
  have harch : 1 / (2 * Real.pi)
        * ((aPsi + 1 + Real.log (1 + |c|)) * Real.sqrt (Real.pi / (1 / S ^ 2))
          + S * Real.sqrt (Real.pi / (1 / (2 * S ^ 2))))
      ≤ 1 / (2 * Real.pi) * ((aPsi + 1 + Real.log (1 + C)) * Real.sqrt (Real.pi / (1 / S ^ 2))
          + S * Real.sqrt (Real.pi / (1 / (2 * S ^ 2)))) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hsq : 0 ≤ Real.sqrt (Real.pi / (1 / S ^ 2)) := Real.sqrt_nonneg _
    nlinarith
  unfold Ulog
  linarith

/-! ### The height where the bracket wins -/

/-- The bracket threshold at width `S`. -/
def threshold (S : ℝ) : ℝ :=
  Real.log Real.pi + (aPsi + 1) / 2
    + 4 * Real.sqrt Real.pi / S * Real.exp (1 / (4 * S ^ 2)) + 2 * primeB S

/-- The explicit height from which the bracket exceeds `2·primeB S`. -/
def height (S : ℝ) : ℝ := S + 2 * Real.exp (2 * threshold S + 1)

lemma threshold_nonneg {S : ℝ} (hS : 0 < S) : 0 ≤ threshold S := by
  unfold threshold
  have ha := binet_aPsi_nonneg
  have hB := Topimatic.primeB_nonneg S
  have hlog : 0 ≤ Real.log Real.pi := Real.log_nonneg (by linarith [Real.pi_gt_three])
  have hpi := Real.pi_pos
  positivity

lemma height_spec {S : ℝ} (hS : 0 < S) : 2 ≤ height S - 1 * S := by
  unfold height
  have h := threshold_nonneg hS
  have : 1 ≤ Real.exp (2 * threshold S + 1) := Real.one_le_exp (by linarith)
  linarith

/-- **The bracket wins at height `height S`**: `1/4 ≤ bracket S 1 c₀ − 2·primeB S`. -/
theorem bracket_wins {S : ℝ} (hS : 0 < S) :
    1 / 4 ≤ bracket S 1 (height S) - 2 * primeB S := by
  have hT := threshold_nonneg hS
  have ha := binet_aPsi_nonneg
  set x : ℝ := height S - 1 * S with hx
  have hxe : x = 2 * Real.exp (2 * threshold S + 1) := by rw [hx]; unfold height; ring
  have hE1 : 1 ≤ Real.exp (2 * threshold S + 1) := Real.one_le_exp (by linarith)
  have hx2 : 2 ≤ x := by rw [hxe]; linarith
  have hx0 : 0 < x := by linarith
  have hlogx : Real.log (x / 2) = 2 * threshold S + 1 := by
    rw [hxe, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.log_exp]
  have hinv : 1 / x ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hx0 (by norm_num)]; linarith
  have he0 := erfcB_nonneg 1
  have he1 := asymB_erfcB_lt_half (le_refl (1 : ℝ))
  have hA0 : 0 ≤ Real.log (x / 2) - 1 / x := by rw [hlogx]; linarith
  have hprod : 1 / 2 * (Real.log (x / 2) - 1 / x) ≤ (1 - erfcB 1) * (Real.log (x / 2) - 1 / x) :=
    mul_le_mul_of_nonneg_right (by linarith) hA0
  have hae : (aPsi + 1) * erfcB 1 ≤ (aPsi + 1) / 2 := by nlinarith
  have hfine : threshold S + 1 / 4 - Real.log Real.pi - (aPsi + 1) / 2
      ≤ fine aPsi (erfcB 1) x := by
    rw [fine_eq aPsi (erfcB 1) hx0, hlogx]
    rw [hlogx] at hprod
    linarith
  have hS2 : (0 : ℝ) < S ^ 2 := by positivity
  have hexp : Real.exp ((1 / 4 - height S ^ 2) / S ^ 2) ≤ Real.exp (1 / (4 * S ^ 2)) := by
    refine Real.exp_le_exp.mpr ?_
    rw [div_le_div_iff₀ hS2 (by positivity)]
    nlinarith [sq_nonneg (height S)]
  have hcoef : 0 ≤ 4 * Real.sqrt Real.pi / S := by positivity
  have hpole := mul_le_mul_of_nonneg_left hexp hcoef
  unfold bracket
  rw [← hx]
  unfold threshold at hfine
  linarith

/-! ### Separated blocks, with no open condition -/

/-- **The separated block at every width, with no hypothesis on the zeros and no open condition.** -/
theorem separated_block_all_widths {S C d : ℝ} (hS : 0 < S) (hC : 0 ≤ C) (hd : 0 ≤ d) (c : n → ℝ)
    (hlo : ∀ i, height S ≤ c i) (hhi : ∀ i, c i ≤ C)
    (hsep : ∀ i j, i ≠ j → d ≤ |c i - c j|) (v : n → ℝ) :
    (S / (8 * Real.sqrt Real.pi)
        - ((Fintype.card n : ℝ) - 1) * (Real.exp (-(d / 2) ^ 2 / S ^ 2) * Ulog S C))
        * ∑ i, v i ^ 2
      ≤ quad (primeMatrix S c) v := by
  rw [primeMatrix_eq_Wm S hS]
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hq : 0 ≤ S / (2 * Real.sqrt Real.pi) := by positivity
  have hh := height_spec hS
  have hhpos : 0 < height S := by nlinarith
  have hgagne := bracket_wins hS
  refine separated_block_abstract ZetaSpectrum.spectrum hS c (Ulog_nonneg hS hC) hd (fun i => ?_)
    (fun i j _ => ?_) hsep v
  · have hmono := bracket_mono hS (le_refl (1 : ℝ)) hh (hlo i)
    have hk := k_ge_bracket ZetaSpectrum.spectrum (c := c i) (κ := 1) hS one_pos
      (by linarith [hlo i])
    have h1 : S / (2 * Real.sqrt Real.pi) * (1 / 4)
        ≤ S / (2 * Real.sqrt Real.pi) * (bracket S 1 (c i) - 2 * primeB S) :=
      mul_le_mul_of_nonneg_left (by linarith) hq
    have e : S / (8 * Real.sqrt Real.pi) = S / (2 * Real.sqrt Real.pi) * (1 / 4) := by
      field_simp; ring
    rw [e]
    linarith
  · refine abs_k_le_Ulog ZetaSpectrum.spectrum hS ?_
    rw [abs_le]
    constructor <;> linarith [hlo i, hlo j, hhi i, hhi j]


end Topimatic.SeparatedBlocksFinal

