/- Principal attachment: A12; location: Proof.
Used by the 33 anchors: A12, A13, AF, T1. -/
import Proof.«1_Framework».T01_01_Foundation
import Proof.«4_Entry_before_P».«42_Density_and_rigidity».T03_01_OneWidthDensity

/-!
# Towards `ExplicitFormula`, step E3c: heights where `xi'/xi` is polynomially bounded

For each `k ≥ 1`, a height `T ∈ [k, k + 1]` such that `ξ` has no zero on `σ + iT`, `−1 ≤ σ ≤ 2`,
and `‖ξ'/ξ(σ + iT)‖ ≤ bnd k`, a polynomial of degree 4 in `k` (`heights`).

Proof: the zeros near height `k + 1/2` are finitely many (Jensen, `xi_count`); pigeonhole gives `T`
at distance `δ ≥ 1/(2(N + 1))` from their ordinates. Around `2 + iT`, `ξ = G · Π (s − ρ)` (E5a);
`‖G‖ ≤ e^U` by the maximum principle, `‖G(2 + iT)‖ ≥ e^{−V}` by E3a; Landau's lemma (E3b) bounds
`G'/G`, and each `1/(s − ρ)` is at most `1/δ`.

This file also contains the auxiliary steps E3a, E3b, E5a and three lemmas of step E4b, which are
not separate modules of this project. No `sorry`, no `axiom`.
-/

/-! ## Step E3a: a lower bound for `‖ξ‖` on the line `Re s = 2` -/

/-!
# Towards `ExplicitFormula`, step E3a: `xi` is not too small at `2 + iT`

`‖ξ(2 + iT)‖ ≥ e^{−T}/16` for `T ≥ 1`. Three inputs:
* `|Γ(1 + iy)|² sinh(πy) = πy`, by the reflection formula;
* `|ζ(2 + iT) − 1| ≤ π²/6 − 1`, hence `|ζ(2 + iT)| ≥ 2 − π²/6 ≥ 1/4`;
* `ξ = s(s − 1) Γℝ ζ` for `Re s > 1` (as in `A12_04_XiLogDerivative.lean`).
No `sorry`, no `axiom`.
-/

open Topimatic Complex ComplexConjugate

namespace Topimatic.EF3

/-- `|Γ(1 + iy)|² · sinh(πy) = πy`. -/
lemma norm_Gamma_sq (y : ℝ) (hy : 0 < y) :
    ‖Complex.Gamma (1 + (y : ℂ) * I)‖ ^ 2 * Real.sinh (Real.pi * y) = Real.pi * y := by
  have hz : (y : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hy.ne') I_ne_zero
  have h1 : Complex.Gamma (1 + (y : ℂ) * I) = (y : ℂ) * I * Complex.Gamma ((y : ℂ) * I) := by
    rw [add_comm]; exact Complex.Gamma_add_one _ hz
  have h2 : Complex.Gamma (1 - (y : ℂ) * I) = conj (Complex.Gamma (1 + (y : ℂ) * I)) := by
    rw [← Complex.Gamma_conj]
    congr 1
    simp [map_add, map_mul, conj_ofReal, conj_I]
    ring
  have h3 := Complex.Gamma_mul_Gamma_one_sub ((y : ℂ) * I)
  have h4 : Complex.sin ((Real.pi : ℂ) * ((y : ℂ) * I)) = (Real.sinh (Real.pi * y) : ℂ) * I := by
    rw [← mul_assoc, show (Real.pi : ℂ) * (y : ℂ) = ((Real.pi * y : ℝ) : ℂ) by push_cast; ring,
      Complex.sin_mul_I, Complex.ofReal_sinh]
  have hs : Real.sinh (Real.pi * y) ≠ 0 := (Real.sinh_pos_iff.mpr (by positivity)).ne'
  have hs' : (Real.sinh (Real.pi * y) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hs
  set G := Complex.Gamma (1 + (y : ℂ) * I) with hG
  have key : ((‖G‖ ^ 2 : ℝ) : ℂ)
      = (y : ℂ) * I * (Complex.Gamma ((y : ℂ) * I) * Complex.Gamma (1 - (y : ℂ) * I)) := by
    rw [← mul_assoc, ← h1, h2, Complex.mul_conj']
    push_cast; rfl
  rw [h3, h4] at key
  have e : ((‖G‖ ^ 2 * Real.sinh (Real.pi * y) : ℝ) : ℂ) = ((Real.pi * y : ℝ) : ℂ) := by
    push_cast
    rw [show ((‖G‖ : ℂ)) ^ 2 = ((‖G‖ ^ 2 : ℝ) : ℂ) by push_cast; rfl, key]
    field_simp
    rw [Complex.ofReal_sinh]
    push_cast
    ring_nf
  exact_mod_cast e

/-- `|Γ(1 + iy)| ≥ e^{−πy/2}` for `y ≥ 1/2`. -/
lemma norm_Gamma_ge (y : ℝ) (hy : 1 / 2 ≤ y) :
    Real.exp (-(Real.pi * y) / 2) ≤ ‖Complex.Gamma (1 + (y : ℂ) * I)‖ := by
  have hy0 : 0 < y := by linarith
  have h := norm_Gamma_sq y hy0
  set x := Real.pi * y with hx
  have hx1 : 1 ≤ x := by
    have := Real.pi_gt_three
    simp only [hx]; nlinarith
  have hsh : Real.sinh x ≤ Real.exp x := by
    rw [Real.sinh_eq]; linarith [Real.exp_pos (-x), Real.exp_pos x]
  have hspos : 0 < Real.sinh x := Real.sinh_pos_iff.mpr (by linarith)
  -- `‖G‖² ≥ x / sinh x ≥ e^{−x}`
  have hG2 : Real.exp (-x) ≤ ‖Complex.Gamma (1 + (y : ℂ) * I)‖ ^ 2 := by
    have h1 : Real.exp (-x) * Real.sinh x ≤ x := by
      calc Real.exp (-x) * Real.sinh x ≤ Real.exp (-x) * Real.exp x :=
            mul_le_mul_of_nonneg_left hsh (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add]; simp
        _ ≤ x := hx1
    by_contra hlt
    push Not at hlt
    have := mul_lt_mul_of_pos_right hlt hspos
    linarith
  have e : Real.exp (-x / 2) ^ 2 = Real.exp (-x) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [← e] at hG2
  exact (pow_le_pow_iff_left₀ (Real.exp_pos _).le (norm_nonneg _) two_ne_zero).mp hG2

/-- `|ζ(s)| ≥ 1/4` on `Re s = 2`. -/
lemma norm_zeta_ge {s : ℂ} (hs : s.re = 2) : 1 / 4 ≤ ‖riemannZeta s‖ := by
  have h1 : 1 < s.re := by rw [hs]; norm_num
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow h1]
  set a : ℕ → ℂ := fun n => 1 / ((n : ℂ) + 1) ^ s with ha
  have hna : ∀ n : ℕ, ‖a n‖ = 1 / ((n : ℝ) + 1) ^ 2 := by
    intro n
    simp only [ha, norm_div, norm_one]
    congr 1
    rw [show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
      norm_cpow_eq_rpow_re_of_pos (by positivity), hs]
    norm_cast
  have hb : HasSum (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 6) := by
    have := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
    simpa using this
  have hsn : Summable (fun n => ‖a n‖) := by
    simp_rw [hna]; exact hb.summable
  have hsa : Summable a := hsn.of_norm
  rw [hsa.tsum_eq_zero_add]
  have ha0 : a 0 = 1 := by simp [ha]
  have hb1 : HasSum (fun n : ℕ => 1 / ((n : ℝ) + 1 + 1) ^ 2) (Real.pi ^ 2 / 6 - 1) := by
    have := (hasSum_nat_add_iff' 1).mpr hb
    simpa using this
  have htail : ‖∑' n, a (n + 1)‖ ≤ Real.pi ^ 2 / 6 - 1 := by
    have hsn1 : Summable (fun n => ‖a (n + 1)‖) := (summable_nat_add_iff 1).mpr hsn
    calc ‖∑' n, a (n + 1)‖ ≤ ∑' n, ‖a (n + 1)‖ := norm_tsum_le_tsum_norm hsn1
      _ = Real.pi ^ 2 / 6 - 1 := by
          rw [← hb1.tsum_eq]
          congr 1
          funext n
          rw [hna]
          push_cast
          ring
  have hpi : Real.pi ^ 2 < 10 := by nlinarith [Real.pi_pos, Real.pi_lt_d2]
  have := norm_sub_norm_le (1 : ℂ) (-∑' n, a (n + 1))
  rw [ha0]
  have e : (1 : ℂ) - -∑' n, a (n + 1) = 1 + ∑' n, a (n + 1) := by ring
  rw [e, norm_neg, norm_one] at this
  linarith

lemma re_ne_of_one_lt {s : ℂ} (hs : 1 < s.re) : s ≠ 0 ∧ s ≠ 1 ∧ s - 1 ≠ 0 := by
  have h0 : s ≠ 0 := fun h => by rw [h] at hs; simp at hs; linarith
  have h1 : s ≠ 1 := fun h => by rw [h] at hs; simp at hs
  exact ⟨h0, h1, sub_ne_zero.mpr h1⟩

/-- For `Re s > 1`, `xi` is the product of its four factors (as in `A12_04_XiLogDerivative.lean`). -/
lemma xi_eq_product {s : ℂ} (hs : 1 < s.re) :
    xi s = (s * (s - 1)) * (Gammaℝ s * riemannZeta s) := by
  obtain ⟨h0, h1, h1'⟩ := re_ne_of_one_lt hs
  have hG : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by linarith)
  have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  rw [riemannZeta_def_of_ne_zero h0, mul_div_cancel₀ _ hG, completedRiemannZeta_eq]
  unfold xi
  field_simp
  ring

/-- **E3a.** `‖ξ(2 + iT)‖ ≥ e^{−T}/16` for `T ≥ 1`. -/
theorem norm_xi_ge (T : ℝ) (hT : 1 ≤ T) :
    Real.exp (-T) / 16 ≤ ‖xi (2 + (T : ℂ) * I)‖ := by
  set s : ℂ := 2 + (T : ℂ) * I with hsdef
  have hre : s.re = 2 := by simp [hsdef]
  rw [xi_eq_product (by rw [hre]; norm_num), norm_mul, norm_mul, norm_mul]
  -- the polynomial factor
  have hs1 : 1 ≤ ‖s‖ := by
    have := Complex.abs_re_le_norm s; rw [hre] at this; norm_num at this; linarith
  have hs2 : 1 ≤ ‖s - 1‖ := by
    have := Complex.abs_re_le_norm (s - 1)
    rw [sub_re, hre] at this; norm_num at this; linarith
  have hP : 1 ≤ ‖s‖ * ‖s - 1‖ := by nlinarith
  -- the Gamma factor
  have hGR : ‖Gammaℝ s‖ = Real.pi⁻¹ * ‖Complex.Gamma (1 + ((T / 2 : ℝ) : ℂ) * I)‖ := by
    rw [Gammaℝ_def, norm_mul, norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
    have e1 : (-s / 2).re = -1 := by simp [hsdef]
    have e2 : s / 2 = 1 + ((T / 2 : ℝ) : ℂ) * I := by rw [hsdef]; push_cast; ring
    rw [e1, e2, Real.rpow_neg_one]
  have hGam := norm_Gamma_ge (T / 2) (by linarith)
  have hE : Real.exp (-T) ≤ Real.exp (-(Real.pi * (T / 2)) / 2) := by
    apply Real.exp_le_exp.mpr
    nlinarith [Real.pi_lt_four, Real.pi_pos]
  have hZ := norm_zeta_ge hre
  have hpi : Real.pi⁻¹ ≥ 1 / 4 := by
    rw [ge_iff_le, one_div]; exact inv_anti₀ Real.pi_pos Real.pi_lt_four.le
  rw [hGR]
  have hEpos := Real.exp_pos (-T)
  have hA : Real.exp (-T) / 4 ≤ Real.pi⁻¹ * ‖Complex.Gamma (1 + ((T / 2 : ℝ) : ℂ) * I)‖ := by
    have := mul_le_mul hpi (hE.trans hGam) hEpos.le (by positivity)
    linarith
  have hB : Real.exp (-T) / 16
      ≤ Real.pi⁻¹ * ‖Complex.Gamma (1 + ((T / 2 : ℝ) : ℂ) * I)‖ * ‖riemannZeta s‖ := by
    have := mul_le_mul hA hZ (by norm_num) (by positivity)
    linarith
  have hC0 : 0 ≤ Real.pi⁻¹ * ‖Complex.Gamma (1 + ((T / 2 : ℝ) : ℂ) * I)‖ * ‖riemannZeta s‖ := by
    positivity
  calc Real.exp (-T) / 16
      ≤ Real.pi⁻¹ * ‖Complex.Gamma (1 + ((T / 2 : ℝ) : ℂ) * I)‖ * ‖riemannZeta s‖ := hB
    _ ≤ (‖s‖ * ‖s - 1‖) * (Real.pi⁻¹ * ‖Complex.Gamma (1 + ((T / 2 : ℝ) : ℂ) * I)‖
          * ‖riemannZeta s‖) := le_mul_of_one_le_left hC0 hP
    _ = ‖s‖ * ‖s - 1‖ * (Real.pi⁻¹ * ‖Complex.Gamma (1 + ((T / 2 : ℝ) : ℂ) * I)‖
          * ‖riemannZeta s‖) := rfl

end Topimatic.EF3


/-! ## Step E3b: Landau's lemma -/

/-!
# Towards `ExplicitFormula`, step E3b: a logarithmic derivative without zeros

Landau's lemma, in the crude form E3 needs. Let `G` be entire, without zero on `ball c 4`, with
`‖G‖ ≤ e^U` there and `‖G c‖ ≥ e^{−V}`. Then `‖G'/G‖ ≤ 28 (U + V)` on `closedBall c 3`.

A primitive `H` of `G'/G` on the disc (Morera, `isExactOn_ball`) gives `G = G(c) e^H`, hence
`Re H ≤ U + V`; Borel–Carathéodory bounds `H` on radius `7/2`, and Cauchy bounds `H' = G'/G`.
Only Mathlib is imported. No `sorry`, no `axiom`.
-/

open Complex Metric

namespace Topimatic.EF3

theorem landau (G : ℂ → ℂ) (hG : Differentiable ℂ G) (c : ℂ) (h0 : ∀ z ∈ ball c 4, G z ≠ 0)
    (U V : ℝ) (hM : 0 < U + V) (hU : ∀ z ∈ ball c 4, ‖G z‖ ≤ Real.exp U)
    (hV : Real.exp (-V) ≤ ‖G c‖) :
    ∀ s ∈ closedBall c 3, ‖deriv G s / G s‖ ≤ 28 * (U + V) := by
  have hB : IsOpen (ball c 4) := isOpen_ball
  have hc : c ∈ ball c 4 := mem_ball_self (by norm_num)
  have hdG : Differentiable ℂ (deriv G) :=
    differentiableOn_univ.mp (hG.differentiableOn.deriv isOpen_univ)
  have hφ : DifferentiableOn ℂ (fun z => deriv G z / G z) (ball c 4) :=
    hdG.differentiableOn.div hG.differentiableOn h0
  obtain ⟨H₀, hH₀⟩ := hφ.isExactOn_ball
  set H : ℂ → ℂ := fun z => H₀ z - H₀ c with hHdef
  have hHd : ∀ z ∈ ball c 4, HasDerivAt H (deriv G z / G z) z := fun z hz =>
    (hH₀ z hz).sub_const _
  have hHc : H c = 0 := sub_self _
  -- `G e^{−H}` is constant on the disc
  have hk : ∀ z ∈ ball c 4, HasDerivAt (fun w => G w * cexp (-H w)) 0 z := by
    intro z hz
    have h1 := (hG z).hasDerivAt.mul ((hHd z hz).neg.cexp)
    convert h1 using 1
    field_simp [h0 z hz]
    ring
  have hconst : ∀ z ∈ ball c 4, G z * cexp (-H z) = G c := by
    intro z hz
    have := hB.is_const_of_deriv_eq_zero (convex_ball c 4).isPreconnected
      (f := fun w => G w * cexp (-H w))
      (fun w hw => (hk w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (hk w hw).deriv) hz hc
    simp only at this
    rw [this, hHc, neg_zero, Complex.exp_zero, mul_one]
  -- `Re H ≤ U + V`
  have hre : ∀ z ∈ ball c 4, (H z).re ≤ U + V := by
    intro z hz
    have hGz : G z = G c * cexp (H z) := by
      rw [← hconst z hz, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    have e : ‖G z‖ = ‖G c‖ * Real.exp (H z).re := by
      rw [hGz, norm_mul, Complex.norm_exp]
    have h1 : ‖G c‖ * Real.exp (H z).re ≤ Real.exp U := e ▸ hU z hz
    have h2 : Real.exp (-V) * Real.exp (H z).re ≤ Real.exp U :=
      le_trans (mul_le_mul_of_nonneg_right hV (Real.exp_pos _).le) h1
    rw [← Real.exp_add, Real.exp_le_exp] at h2
    linarith
  -- Borel–Carathéodory on radius `7/2`
  have hmem : ∀ w : ℂ, w ∈ ball (0 : ℂ) 4 → c + w ∈ ball c 4 := by
    intro w hw
    rw [mem_ball_zero_iff] at hw
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact hw
  have hf : DifferentiableOn ℂ (fun w => H (c + w)) (ball 0 4) := by
    intro w hw
    have h1 : HasDerivAt (fun w => H (c + w)) (deriv G (c + w) / G (c + w)) w := by
      have := (hHd (c + w) (hmem w hw)).comp w ((hasDerivAt_id w).const_add c)
      simpa using this
    exact h1.differentiableAt.differentiableWithinAt
  have hf1 : Set.MapsTo (fun w => H (c + w)) (ball 0 4) {z | z.re ≤ U + V} :=
    fun w hw => hre _ (hmem w hw)
  have hBC : ∀ z ∈ closedBall c (7 / 2), ‖H z‖ ≤ 14 * (U + V) := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    have hw : z - c ∈ ball (0 : ℂ) 4 := by rw [mem_ball_zero_iff]; linarith
    have h1 := Complex.borelCaratheodory_zero hM hf hf1 (by norm_num) hw (by simp [hHc])
    rw [show c + (z - c) = z by ring] at h1
    have hn0 := norm_nonneg (z - c)
    have hD : 0 < 4 - ‖z - c‖ := by linarith
    have h2 : 2 * (U + V) * ‖z - c‖ / (4 - ‖z - c‖) ≤ 14 * (U + V) := by
      rw [div_le_iff₀ hD]
      nlinarith
    linarith
  -- Cauchy on radius `1/2`
  intro s hs
  rw [mem_closedBall] at hs
  have hsB : s ∈ ball c 4 := by rw [mem_ball]; linarith
  have hball : closedBall s (1 / 2) ⊆ ball c 4 := by
    intro z hz
    rw [mem_closedBall] at hz
    rw [mem_ball]
    linarith [dist_triangle z s c]
  have hHon : DifferentiableOn ℂ H (ball c 4) := fun z hz =>
    (hHd z hz).differentiableAt.differentiableWithinAt
  have hcont := hHon.diffContOnCl_ball hball
  have hsph : ∀ z ∈ sphere s (1 / 2), ‖H z‖ ≤ 14 * (U + V) := by
    intro z hz
    apply hBC
    rw [mem_sphere] at hz
    rw [mem_closedBall]
    linarith [dist_triangle z s c]
  have h1 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num) hcont hsph
  rw [(hHd s hsB).deriv] at h1
  have e : 14 * (U + V) / (1 / 2) = 28 * (U + V) := by ring
  linarith

end Topimatic.EF3


/-! ## Step E5a: factorisation by the zeros -/

/-!
# Towards `ExplicitFormula`, step E5a: factoring the zeros out of a rectangle

Let `F` be entire, `R` a set, and `Zs` a finite set containing every zero of `F` in `R`, each of finite
order. Then `F = G · Π_{ρ ∈ L} (s - ρ)`, with `G` entire and without zero on `R`, and the list `L` made
of the points of `Zs`, each repeated as many times as its order. This is the form step E4b needs.
Only Mathlib is imported. No `sorry`, no `axiom`.
-/

open Complex

namespace Topimatic.EF5a

/-- `Π_{ρ ∈ L} (s - ρ)`, as in step E4b. -/
noncomputable def polyL (L : List ℂ) (s : ℂ) : ℂ := (L.map (fun ρ => s - ρ)).prod

lemma polyL_cons (ρ : ℂ) (L : List ℂ) (s : ℂ) : polyL (ρ :: L) s = (s - ρ) * polyL L s := by
  simp [polyL]

lemma polyL_nil (s : ℂ) : polyL [] s = 1 := by simp [polyL]

/-- The order of `s ↦ s - ρ₀` at `ρ`. -/
lemma order_lin (ρ₀ ρ : ℂ) :
    analyticOrderAt (fun s : ℂ => s - ρ₀) ρ = if ρ = ρ₀ then 1 else 0 := by
  split_ifs with h
  · subst h
    have := analyticOrderAt_centeredMonomial (𝕜 := ℂ) (z₀ := ρ) (n := 1)
    simpa using this
  · rw [AnalyticAt.analyticOrderAt_eq_zero (by fun_prop)]
    exact sub_ne_zero.mpr h

lemma differentiable_dslope {F : ℂ → ℂ} (hF : Differentiable ℂ F) (ρ : ℂ) :
    Differentiable ℂ (dslope F ρ) := by
  intro s
  have := (differentiableOn_dslope (f := F) (c := ρ) (s := Set.univ) Filter.univ_mem).mpr
    hF.differentiableOn
  exact (this s (Set.mem_univ s)).differentiableAt Filter.univ_mem

/-- **Factorisation.** -/
theorem factor (R : Set ℂ) (Zs : Finset ℂ) :
    ∀ (n : ℕ) (F : ℂ → ℂ), Differentiable ℂ F → (∀ s ∈ R, F s = 0 → s ∈ Zs) →
      (∀ ρ ∈ Zs, analyticOrderAt F ρ ≠ ⊤) →
      ∑ ρ ∈ Zs, (analyticOrderAt F ρ).toNat = n →
      ∃ (G : ℂ → ℂ) (L : List ℂ), Differentiable ℂ G ∧ (∀ s ∈ R, G s ≠ 0) ∧ (∀ ρ ∈ L, ρ ∈ Zs) ∧
        (∀ s, F s = G s * polyL L s) ∧ (∀ ρ ∈ Zs, L.count ρ = (analyticOrderAt F ρ).toNat) := by
  intro n
  induction n with
  | zero =>
    intro F hF hZ hfin hsum
    -- every order vanishes, hence no zero in `Zs`, hence none in `R`
    have h0 : ∀ ρ ∈ Zs, (analyticOrderAt F ρ).toNat = 0 := fun ρ hρ =>
      (Finset.sum_eq_zero_iff.mp hsum) ρ hρ
    have hne : ∀ ρ ∈ Zs, F ρ ≠ 0 := by
      intro ρ hρ
      have hz : analyticOrderAt F ρ = 0 := by
        have := h0 ρ hρ
        rcases ENat.toNat_eq_zero.mp this with h | h
        · exact h
        · exact absurd h (hfin ρ hρ)
      exact ((hF.analyticAt ρ).analyticOrderAt_eq_zero).mp hz
    refine ⟨F, [], hF, fun s hs h => hne s (hZ s hs h) h, by simp, fun s => by simp [polyL_nil],
      fun ρ hρ => by simp [h0 ρ hρ]⟩
  | succ m ih =>
    intro F hF hZ hfin hsum
    by_cases hz : ∃ ρ ∈ Zs, F ρ = 0
    · obtain ⟨ρ₀, hρ₀, hF0⟩ := hz
      set F₁ := dslope F ρ₀ with hF₁
      have hF₁d : Differentiable ℂ F₁ := differentiable_dslope hF ρ₀
      have hdec : ∀ s, F s = (s - ρ₀) * F₁ s := by
        intro s
        have := sub_smul_dslope F ρ₀ s
        rw [smul_eq_mul, hF0, sub_zero] at this
        exact this.symm
      have hfun : F = (fun s : ℂ => s - ρ₀) * F₁ := funext fun s => by rw [hdec s]; rfl
      have hord : ∀ ρ, analyticOrderAt F ρ
          = (if ρ = ρ₀ then 1 else 0) + analyticOrderAt F₁ ρ := by
        intro ρ
        rw [hfun, analyticOrderAt_mul (by fun_prop) (hF₁d.analyticAt ρ), order_lin]
      have hfin₁ : ∀ ρ ∈ Zs, analyticOrderAt F₁ ρ ≠ ⊤ := by
        intro ρ hρ htop
        apply hfin ρ hρ
        rw [hord ρ, htop]
        simp
      have hnat : ∀ ρ ∈ Zs, (analyticOrderAt F ρ).toNat
          = (if ρ = ρ₀ then 1 else 0) + (analyticOrderAt F₁ ρ).toNat := by
        intro ρ hρ
        rw [hord ρ, ENat.toNat_add (by split_ifs <;> simp) (hfin₁ ρ hρ)]
        split_ifs <;> simp
      have hZ₁ : ∀ s ∈ R, F₁ s = 0 → s ∈ Zs := by
        intro s hs h
        exact hZ s hs (by rw [hdec s, h, mul_zero])
      have hsum₁ : ∑ ρ ∈ Zs, (analyticOrderAt F₁ ρ).toNat = m := by
        have e : ∑ ρ ∈ Zs, (analyticOrderAt F ρ).toNat
            = ∑ ρ ∈ Zs, (if ρ = ρ₀ then 1 else 0) + ∑ ρ ∈ Zs, (analyticOrderAt F₁ ρ).toNat := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl hnat
        rw [Finset.sum_ite_eq' Zs ρ₀ (fun _ => 1), if_pos hρ₀] at e
        omega
      obtain ⟨G, L, hGd, hG0, hLZ, hFG, hcount⟩ := ih F₁ hF₁d hZ₁ hfin₁ hsum₁
      refine ⟨G, ρ₀ :: L, hGd, hG0, ?_, ?_, ?_⟩
      · intro ρ hρ
        rcases List.mem_cons.mp hρ with h | h
        · rw [h]; exact hρ₀
        · exact hLZ ρ h
      · intro s
        rw [hdec s, hFG s, polyL_cons]
        ring
      · intro ρ hρ
        rw [List.count_cons, hcount ρ hρ, hnat ρ hρ]
        by_cases h : ρ = ρ₀
        · subst h; simp; omega
        · have h' : (ρ₀ == ρ) = false := by simpa [beq_iff_eq] using Ne.symm h
          simp [h, h']
    · push Not at hz
      -- no zero in `Zs`: all orders vanish, contradicting the sum `m + 1`
      exfalso
      have : ∑ ρ ∈ Zs, (analyticOrderAt F ρ).toNat = 0 := by
        apply Finset.sum_eq_zero
        intro ρ hρ
        rw [((hF.analyticAt ρ).analyticOrderAt_eq_zero).mpr (hz ρ hρ)]
        rfl
      omega

end Topimatic.EF5a


open Metric

/-! ## Step E4b: the logarithmic derivative of `G · Π (s − ρ)` -/

namespace Topimatic.EF5a

lemma differentiable_polyL (L : List ℂ) : Differentiable ℂ (polyL L) := by
  induction L with
  | nil =>
    have e : polyL [] = fun _ => (1 : ℂ) := funext fun s => by simp [polyL]
    rw [e]; exact differentiable_const 1
  | cons ρ L ih =>
    have e : polyL (ρ :: L) = fun s => (s - ρ) * polyL L s := funext (polyL_cons ρ L)
    rw [e]
    exact (differentiable_id.sub_const ρ).mul ih

lemma polyL_ne_zero {L : List ℂ} {s : ℂ} (h : ∀ ρ ∈ L, s ≠ ρ) : polyL L s ≠ 0 := by
  induction L with
  | nil => simp [polyL]
  | cons ρ L ih =>
    rw [polyL_cons]
    exact mul_ne_zero (sub_ne_zero.mpr (h ρ (by simp)))
      (ih fun r hr => h r (List.mem_cons_of_mem ρ hr))

lemma logDeriv_prod_list {G : ℂ → ℂ} (hG : Differentiable ℂ G) (L : List ℂ) {s : ℂ}
    (hGs : G s ≠ 0) (hs : ∀ ρ ∈ L, s ≠ ρ) :
    logDeriv (fun u => G u * polyL L u) s
      = logDeriv G s + (L.map (fun ρ => (s - ρ)⁻¹)).sum := by
  induction L with
  | nil =>
    simp [polyL]
  | cons ρ L ih =>
    have hs' : ∀ r ∈ L, s ≠ r := fun r hr => hs r (List.mem_cons_of_mem ρ hr)
    have hsρ : s - ρ ≠ 0 := sub_ne_zero.mpr (hs ρ (by simp))
    have e : (fun u => G u * polyL (ρ :: L) u) = fun u => (u - ρ) * (G u * polyL L u) := by
      funext u; rw [polyL_cons]; ring
    rw [e, logDeriv_mul (f := fun u : ℂ => u - ρ) (g := fun u => G u * polyL L u) s hsρ
      (mul_ne_zero hGs (polyL_ne_zero hs'))
      ((differentiable_id.sub_const ρ) s) ((hG.mul (differentiable_polyL L)) s), ih hs']
    have h1 : logDeriv (fun u : ℂ => u - ρ) s = (s - ρ)⁻¹ := by
      rw [logDeriv_apply]
      have hd : HasDerivAt (fun u : ℂ => u - ρ) 1 s := (hasDerivAt_id s).sub_const ρ
      rw [hd.deriv, one_div]
    rw [h1]
    simp only [List.map_cons, List.sum_cons]
    ring

lemma norm_polyL_ge_one {L : List ℂ} {z : ℂ} (h : ∀ ρ ∈ L, 1 ≤ ‖z - ρ‖) : 1 ≤ ‖polyL L z‖ := by
  induction L with
  | nil => simp [polyL]
  | cons ρ L ih =>
    rw [polyL_cons, norm_mul]
    have h1 := h ρ (by simp)
    have h2 := ih fun r hr => h r (List.mem_cons_of_mem ρ hr)
    exact one_le_mul_of_one_le_of_one_le h1 h2

lemma norm_polyL_le {L : List ℂ} {z : ℂ} (h : ∀ ρ ∈ L, ‖z - ρ‖ ≤ 4) :
    ‖polyL L z‖ ≤ 4 ^ L.length := by
  induction L with
  | nil => simp [polyL]
  | cons ρ L ih =>
    rw [polyL_cons, norm_mul, List.length_cons, pow_succ]
    have h1 := h ρ (by simp)
    have h2 := ih fun r hr => h r (List.mem_cons_of_mem ρ hr)
    have := mul_le_mul h1 h2 (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 4)
    linarith

lemma norm_sum_inv_le (L : List ℂ) (s : ℂ) (C : ℝ) (h : ∀ ρ ∈ L, ‖(s - ρ)⁻¹‖ ≤ C) :
    ‖(L.map (fun ρ => (s - ρ)⁻¹)).sum‖ ≤ L.length * C := by
  induction L with
  | nil => simp
  | cons ρ L ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := h ρ (by simp)
    have h2 := ih fun r hr => h r (List.mem_cons_of_mem ρ hr)
    calc ‖(s - ρ)⁻¹ + (L.map (fun ρ => (s - ρ)⁻¹)).sum‖
        ≤ ‖(s - ρ)⁻¹‖ + ‖(L.map (fun ρ => (s - ρ)⁻¹)).sum‖ := norm_add_le _ _
      _ ≤ C + L.length * C := add_le_add h1 h2
      _ = ((L.length + 1 : ℕ) : ℝ) * C := by push_cast; ring

end Topimatic.EF5a

/-! ## E3c: the heights -/

namespace Topimatic.EF3

open Topimatic.EF5a

lemma xi_analytic (z : ℂ) : AnalyticAt ℂ xi z := differentiable_xi.analyticAt z

lemma xi_order_ne_top (z : ℂ) : analyticOrderAt xi z ≠ ⊤ := by
  have h20 : analyticOrderAt xi 2 = 0 :=
    (xi_analytic 2).analyticOrderAt_eq_zero.mpr xi_two_ne_zero
  exact AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected (U := Set.univ)
    (fun z _ => xi_analytic z) isPreconnected_univ (Set.mem_univ 2) (Set.mem_univ z)
    (by rw [h20]; simp)

lemma xi_order_pos {z : ℂ} (h : xi z = 0) : 1 ≤ (analyticOrderAt xi z).toNat := by
  have h1 : analyticOrderAt xi z ≠ 0 := fun h0 =>
    ((xi_analytic z).analyticOrderAt_eq_zero.mp h0) h
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (xi_order_ne_top z)
  rw [← hn] at h1 ⊢
  simp only [ENat.toNat_coe]
  have : n ≠ 0 := fun e => h1 (by simp [e])
  omega

/-- The count bound, from Jensen (`xi_count`). -/
noncomputable def Bk (R : ℝ) : ℝ := (3 * (2 * R + 3) ^ 2 + |Real.log ‖xi 2‖|) / Real.log 2

lemma Bk_nonneg (R : ℝ) : 0 ≤ Bk R := by
  unfold Bk
  have := Real.log_pos one_lt_two
  positivity

lemma sum_orders_le (R : ℝ) (hR : 0 < R) (u : Finset ℂ) (hu : ∀ z ∈ u, ‖z - 2‖ ≤ R) :
    (∑ z ∈ u, ((analyticOrderAt xi z).toNat : ℝ)) ≤ Bk R := by
  have hJ := xi_count R hR u hu
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  unfold Bk
  rw [le_div_iff₀ hl]
  linarith [neg_abs_le (Real.log ‖xi 2‖)]

lemma card_zeros_le (R : ℝ) (hR : 0 < R) (u : Finset ℂ) (hu : ∀ z ∈ u, ‖z - 2‖ ≤ R)
    (h0 : ∀ z ∈ u, xi z = 0) : (u.card : ℝ) ≤ Bk R := by
  refine le_trans ?_ (sum_orders_le R hR u hu)
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  apply Finset.sum_le_sum
  intro z hz
  exact_mod_cast xi_order_pos (h0 z hz)

/-- The zeros of `xi` in a closed disc form a finite set. -/
lemma zeros_finite (c : ℂ) (r : ℝ) : {z | z ∈ closedBall c r ∧ xi z = 0}.Finite := by
  by_contra hinf
  set R := |r| + ‖c - 2‖ + 1 with hR
  have hR0 : 0 < R := by positivity
  obtain ⟨t, ht, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (⌈Bk R⌉₊ + 1)
  have hb := card_zeros_le R hR0 t
    (fun z hz => by
      have h1 := (ht hz).1
      rw [mem_closedBall, dist_eq_norm] at h1
      have := norm_sub_le_norm_sub_add_norm_sub z c 2
      have := le_abs_self r
      linarith)
    (fun z hz => (ht hz).2)
  rw [hcard] at hb
  push_cast at hb
  linarith [Nat.le_ceil (Bk R)]

/-- **Pigeonhole.** Among `N + 1` equally spaced points of `[k, k + 1]`, one is at distance at least
`1/(2(N + 1))` from each of `N` given reals. -/
lemma pigeon (Y : Finset ℝ) (N : ℕ) (hN : Y.card ≤ N) (k : ℝ) :
    ∃ T : ℝ, k ≤ T ∧ T ≤ k + 1 ∧ ∀ y ∈ Y, 1 / (2 * ((N : ℝ) + 1)) ≤ |T - y| := by
  classical
  set δ : ℝ := 1 / (2 * ((N : ℝ) + 1)) with hδ
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  set p : ℕ → ℝ := fun j => k + j / ((N : ℝ) + 1) with hp
  set bad := (Finset.range (N + 1)).filter (fun j => ∃ y ∈ Y, |p j - y| < δ) with hbad
  have hsub : bad ⊆ Y.biUnion
      (fun y => (Finset.range (N + 1)).filter (fun j => |p j - y| < δ)) := by
    intro j hj
    rw [hbad, Finset.mem_filter] at hj
    obtain ⟨y, hy, hjy⟩ := hj.2
    exact Finset.mem_biUnion.mpr ⟨y, hy, Finset.mem_filter.mpr ⟨hj.1, hjy⟩⟩
  have hone : ∀ y ∈ Y,
      ((Finset.range (N + 1)).filter (fun j => |p j - y| < δ)).card ≤ 1 := by
    intro y _
    rw [Finset.card_le_one]
    intro a ha b hb
    rw [Finset.mem_filter] at ha hb
    have h1 : |p a - p b| < 2 * δ := by
      calc |p a - p b| ≤ |p a - y| + |y - p b| := abs_sub_le _ _ _
        _ = |p a - y| + |p b - y| := by rw [abs_sub_comm y]
        _ < δ + δ := add_lt_add ha.2 hb.2
        _ = 2 * δ := by ring
    have h2 : p a - p b = ((a : ℝ) - b) / ((N : ℝ) + 1) := by simp only [hp]; ring
    have h3 : 2 * δ = 1 / ((N : ℝ) + 1) := by rw [hδ]; field_simp
    rw [h2, h3, abs_div, abs_of_pos hN1, div_lt_div_iff_of_pos_right hN1] at h1
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have : (a : ℝ) + 1 ≤ b := by exact_mod_cast h
      rw [abs_lt] at h1; linarith
    · have : (b : ℝ) + 1 ≤ a := by exact_mod_cast h
      rw [abs_lt] at h1; linarith
  have hcard : bad.card < (Finset.range (N + 1)).card := by
    calc bad.card ≤ (Y.biUnion
          (fun y => (Finset.range (N + 1)).filter (fun j => |p j - y| < δ))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ y ∈ Y, ((Finset.range (N + 1)).filter (fun j => |p j - y| < δ)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ y ∈ Y, 1 := Finset.sum_le_sum hone
      _ = Y.card := by simp
      _ < (Finset.range (N + 1)).card := by rw [Finset.card_range]; omega
  obtain ⟨j, hj, hjb⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  have hjN : (j : ℝ) ≤ N := by
    have := Finset.mem_range.mp hj
    exact_mod_cast Nat.lt_succ_iff.mp this
  refine ⟨p j, ?_, ?_, ?_⟩
  · simp only [hp]
    have : 0 ≤ (j : ℝ) / ((N : ℝ) + 1) := by positivity
    linarith
  · simp only [hp]
    have : (j : ℝ) / ((N : ℝ) + 1) ≤ 1 := by rw [div_le_one hN1]; linarith
    linarith
  · intro y hy
    by_contra hlt
    push Not at hlt
    exact hjb (Finset.mem_filter.mpr ⟨hj, y, hy, hlt⟩)

lemma four_le_exp_two : (4 : ℝ) ≤ Real.exp 2 := by
  have h := Real.exp_one_gt_d9
  have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [e]; nlinarith

lemma sixteen_le_exp_three : (16 : ℝ) ≤ Real.exp 3 := by
  have h := Real.exp_one_gt_d9
  have e : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add, ← Real.exp_add]; norm_num
  rw [e]; nlinarith

/-- The bound of E3, a polynomial of degree 4 in `k`. -/
noncomputable def bnd (k : ℕ) : ℝ :=
  28 * (3 * ((k : ℝ) + 9) ^ 2 + ((k : ℝ) + 4 + 2 * Bk ((k : ℝ) + 5)))
    + 2 * Bk ((k : ℝ) + 5) * (Bk ((k : ℝ) + 5) + 1)

set_option maxHeartbeats 1000000 in
/-- **E3.** In each `[k, k + 1]`, `k ≥ 1`, a height `T` such that `ξ` has no zero on the segment
`σ + iT`, `−1 ≤ σ ≤ 2`, and `‖ξ'/ξ‖ ≤ bnd k` there. -/
theorem heights (k : ℕ) (hk : 1 ≤ k) :
    ∃ T : ℝ, (k : ℝ) ≤ T ∧ T ≤ k + 1 ∧ ∀ σ : ℝ, -1 ≤ σ → σ ≤ 2 →
      xi ((σ : ℂ) + (T : ℂ) * I) ≠ 0 ∧
      ‖deriv xi ((σ : ℂ) + (T : ℂ) * I) / xi ((σ : ℂ) + (T : ℂ) * I)‖ ≤ bnd k := by
  classical
  obtain ⟨B, hB⟩ : ∃ B, B = Bk ((k : ℝ) + 5) := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := hB ▸ Bk_nonneg _
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  -- the zeros near height `k + 1/2`
  set ck : ℂ := 2 + (((k : ℝ) + 1 / 2 : ℝ) : ℂ) * I with hck
  have hck2 : ‖ck - 2‖ = (k : ℝ) + 1 / 2 := by
    rw [hck, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity)]
  set Zk := (zeros_finite ck 4).toFinset with hZk
  have hZk_mem : ∀ z, z ∈ Zk ↔ z ∈ closedBall ck 4 ∧ xi z = 0 := fun z => by
    rw [hZk, Set.Finite.mem_toFinset]; rfl
  have hZk2 : ∀ z ∈ Zk, ‖z - 2‖ ≤ (k : ℝ) + 5 := by
    intro z hz
    have h1 := ((hZk_mem z).mp hz).1
    rw [mem_closedBall, dist_eq_norm] at h1
    have := norm_sub_le_norm_sub_add_norm_sub z ck 2
    linarith
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = Zk.card := ⟨_, rfl⟩
  have hNB : (N : ℝ) ≤ B := by
    rw [hB, hN]
    exact card_zeros_le _ (by positivity) Zk hZk2 (fun z hz => ((hZk_mem z).mp hz).2)
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hN2 : (0 : ℝ) < 2 * ((N : ℝ) + 1) := by linarith
  obtain ⟨T, hT1, hT2, hTY⟩ := pigeon (Zk.image Complex.im) N
    (by rw [hN]; exact Finset.card_image_le) (k : ℝ)
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 1 / (2 * ((N : ℝ) + 1)) := ⟨_, rfl⟩
  rw [← hδ] at hTY
  have hδ0 : 0 < δ := by rw [hδ]; exact one_div_pos.mpr hN2
  have hδ1 : δ ≤ 1 / 2 := by
    rw [hδ]
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    linarith
  -- every zero is at distance `≥ δ` from the segment
  have hsep : ∀ ρ, xi ρ = 0 → ∀ σ : ℝ, -1 ≤ σ → σ ≤ 2 →
      δ ≤ ‖((σ : ℂ) + (T : ℂ) * I) - ρ‖ := by
    intro ρ hρ σ hσ1 hσ2
    by_cases hin : ‖ρ - ck‖ ≤ 4
    · have hmem : ρ ∈ Zk :=
        (hZk_mem ρ).mpr ⟨by rw [mem_closedBall, dist_eq_norm]; exact hin, hρ⟩
      have h1 := hTY ρ.im (Finset.mem_image_of_mem _ hmem)
      have h2 := Complex.abs_im_le_norm (((σ : ℂ) + (T : ℂ) * I) - ρ)
      have e : (((σ : ℂ) + (T : ℂ) * I) - ρ).im = T - ρ.im := by simp
      rw [e] at h2
      linarith
    · push Not at hin
      have h1 : ‖((σ : ℂ) + (T : ℂ) * I) - ck‖ ≤ 7 / 2 := by
        have e : ((σ : ℂ) + (T : ℂ) * I) - ck
            = ((σ - 2 : ℝ) : ℂ) + ((T - ((k : ℝ) + 1 / 2) : ℝ) : ℂ) * I := by
          rw [hck]; push_cast; ring
        rw [e]
        calc ‖((σ - 2 : ℝ) : ℂ) + ((T - ((k : ℝ) + 1 / 2) : ℝ) : ℂ) * I‖
            ≤ ‖((σ - 2 : ℝ) : ℂ)‖ + ‖((T - ((k : ℝ) + 1 / 2) : ℝ) : ℂ) * I‖ := norm_add_le _ _
          _ = |σ - 2| + |T - ((k : ℝ) + 1 / 2)| := by
            rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs]
          _ ≤ 3 + 1 / 2 := by
            apply add_le_add
            · rw [abs_le]; constructor <;> linarith
            · rw [abs_le]; constructor <;> linarith
          _ = 7 / 2 := by norm_num
      have h2 := norm_sub_le_norm_sub_add_norm_sub ρ ((σ : ℂ) + (T : ℂ) * I) ck
      have h3 : ‖ρ - ((σ : ℂ) + (T : ℂ) * I)‖ = ‖((σ : ℂ) + (T : ℂ) * I) - ρ‖ := norm_sub_rev _ _
      linarith
  -- the factorisation around `2 + iT`
  set s0 : ℂ := 2 + (T : ℂ) * I with hs0
  set Zs := (zeros_finite s0 4).toFinset with hZs
  have hZs_mem : ∀ z, z ∈ Zs ↔ z ∈ closedBall s0 4 ∧ xi z = 0 := fun z => by
    rw [hZs, Set.Finite.mem_toFinset]; rfl
  have hs02 : ‖s0 - 2‖ = T := by
    rw [hs0, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hZs2 : ∀ z ∈ Zs, ‖z - 2‖ ≤ (k : ℝ) + 5 := by
    intro z hz
    have h1 := ((hZs_mem z).mp hz).1
    rw [mem_closedBall, dist_eq_norm] at h1
    have := norm_sub_le_norm_sub_add_norm_sub z s0 2
    linarith
  obtain ⟨G, L, hGd, hG0, hLZ, hFG, hcount⟩ := factor (closedBall s0 4) Zs _ xi differentiable_xi
    (fun s hs h => (hZs_mem s).mpr ⟨hs, h⟩) (fun ρ _ => xi_order_ne_top ρ) rfl
  have hlen : (L.length : ℝ) ≤ B := by
    have e : ∑ ρ ∈ Zs, L.count ρ = L.length := by
      have := Multiset.sum_count_eq_card (s := Zs) (m := (L : Multiset ℂ))
        (fun a ha => hLZ a (Multiset.mem_coe.mp ha))
      simpa using this
    have e2 : ∑ ρ ∈ Zs, L.count ρ = ∑ ρ ∈ Zs, (analyticOrderAt xi ρ).toNat :=
      Finset.sum_congr rfl hcount
    have := sum_orders_le _ (by positivity) Zs hZs2
    rw [← e, e2, hB]
    push_cast
    exact this
  -- `‖G‖ ≤ e^U` on the disc of radius 4
  obtain ⟨U, hU⟩ : ∃ U : ℝ, U = 3 * ((k : ℝ) + 9) ^ 2 := ⟨_, rfl⟩
  have hpoly1 : ∀ z ∈ sphere s0 5, 1 ≤ ‖polyL L z‖ := by
    intro z hz
    apply norm_polyL_ge_one
    intro ρ hρ
    have h1 := ((hZs_mem ρ).mp (hLZ ρ hρ)).1
    rw [mem_closedBall, dist_eq_norm] at h1
    rw [mem_sphere, dist_eq_norm] at hz
    have := norm_sub_le_norm_sub_add_norm_sub z ρ s0
    linarith
  have hxiU : ∀ z ∈ sphere s0 5, ‖xi z‖ ≤ Real.exp U := by
    intro z hz
    rw [mem_sphere, dist_eq_norm] at hz
    have hz2 : ‖z - 2‖ ≤ (k : ℝ) + 6 := by
      have := norm_sub_le_norm_sub_add_norm_sub z s0 2
      linarith
    have hl := log_norm_xi_le ‖z - 2‖ (norm_nonneg _) z rfl
    rcases (norm_nonneg (xi z)).eq_or_lt with h0 | h0
    · rw [← h0]; exact (Real.exp_pos _).le
    · rw [← Real.exp_log h0]
      apply Real.exp_le_exp.mpr
      have : (‖z - 2‖ + 3) ^ 2 ≤ ((k : ℝ) + 9) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      rw [hU]
      linarith
  have hGU : ∀ z ∈ ball s0 4, ‖G z‖ ≤ Real.exp U := by
    intro z hz
    have hC : ∀ w ∈ frontier (ball s0 5), ‖G w‖ ≤ Real.exp U := by
      intro w hw
      rw [frontier_ball s0 (by norm_num : (5 : ℝ) ≠ 0)] at hw
      have h1 := hpoly1 w hw
      have h2 := hxiU w hw
      rw [hFG w, norm_mul] at h2
      have := norm_nonneg (G w)
      nlinarith
    apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hGd.diffContOnCl hC
    rw [closure_ball s0 (by norm_num : (5 : ℝ) ≠ 0)]
    exact closedBall_subset_closedBall (by norm_num) (ball_subset_closedBall hz)
  -- `‖G(2 + iT)‖ ≥ e^{−V}`
  obtain ⟨V, hV⟩ : ∃ V : ℝ, V = (k : ℝ) + 4 + 2 * B := ⟨_, rfl⟩
  have hGV : Real.exp (-V) ≤ ‖G s0‖ := by
    have h1 := norm_xi_ge T (by linarith)
    have h2 : ‖polyL L s0‖ ≤ 4 ^ L.length := by
      apply norm_polyL_le
      intro ρ hρ
      have h := ((hZs_mem ρ).mp (hLZ ρ hρ)).1
      rw [mem_closedBall, dist_eq_norm] at h
      rw [norm_sub_rev]; exact h
    have h3 : (4 : ℝ) ^ L.length ≤ Real.exp (2 * B) := by
      calc (4 : ℝ) ^ L.length ≤ Real.exp 2 ^ L.length :=
            pow_le_pow_left₀ (by norm_num) four_le_exp_two _
        _ = Real.exp (L.length * 2) := (Real.exp_nat_mul 2 L.length).symm
        _ ≤ Real.exp (2 * B) := Real.exp_le_exp.mpr (by linarith)
    have h4 : ‖xi s0‖ ≤ ‖G s0‖ * Real.exp (2 * B) := by
      rw [hFG s0, norm_mul]
      exact mul_le_mul_of_nonneg_left (h2.trans h3) (norm_nonneg _)
    have h5 : Real.exp (-V) * Real.exp (2 * B) ≤ Real.exp (-T) / 16 := by
      rw [← Real.exp_add]
      have h6 : Real.exp (-V + 2 * B) ≤ Real.exp (-T - 3) :=
        Real.exp_le_exp.mpr (by rw [hV]; linarith)
      have e : Real.exp (-T - 3) = Real.exp (-T) / Real.exp 3 := by rw [Real.exp_sub]
      have h16 := sixteen_le_exp_three
      have h7 : Real.exp (-T) / Real.exp 3 ≤ Real.exp (-T) / 16 :=
        div_le_div_of_nonneg_left (Real.exp_pos _).le (by norm_num) h16
      linarith
    have hE := Real.exp_pos (2 * B)
    by_contra hlt
    push Not at hlt
    have := mul_lt_mul_of_pos_right hlt hE
    linarith
  have hUV : 0 < U + V := by
    rw [hU, hV]
    nlinarith [sq_nonneg ((k : ℝ) + 9)]
  have hland := landau G hGd s0 (fun z hz => hG0 z (ball_subset_closedBall hz)) U V hUV hGU hGV
  -- conclusion on the segment
  refine ⟨T, hT1, hT2, fun σ hσ1 hσ2 => ?_⟩
  set s : ℂ := (σ : ℂ) + (T : ℂ) * I with hsdef
  have hne : xi s ≠ 0 := by
    intro h
    have := hsep s h σ hσ1 hσ2
    rw [← hsdef, sub_self, norm_zero] at this
    linarith
  refine ⟨hne, ?_⟩
  have hss0 : s ∈ closedBall s0 3 := by
    rw [mem_closedBall, dist_eq_norm]
    have e : s - s0 = ((σ - 2 : ℝ) : ℂ) := by rw [hsdef, hs0]; push_cast; ring
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hGs : G s ≠ 0 := hG0 s (closedBall_subset_closedBall (by norm_num) hss0)
  have hsL : ∀ ρ ∈ L, s ≠ ρ := by
    intro ρ hρ e
    have h := hsep ρ ((hZs_mem ρ).mp (hLZ ρ hρ)).2 σ hσ1 hσ2
    rw [← hsdef, e, sub_self, norm_zero] at h
    linarith
  have hxi : xi = fun u => G u * polyL L u := funext hFG
  have hld : deriv xi s / xi s = deriv G s / G s + (L.map (fun ρ => (s - ρ)⁻¹)).sum := by
    have := logDeriv_prod_list hGd L hGs hsL
    rw [logDeriv_apply, logDeriv_apply, ← hxi, ← hFG s] at this
    exact this
  rw [hld]
  have h1 := hland s hss0
  have h2 : ‖(L.map (fun ρ => (s - ρ)⁻¹)).sum‖ ≤ L.length * (2 * ((N : ℝ) + 1)) := by
    apply norm_sum_inv_le
    intro ρ hρ
    have h := hsep ρ ((hZs_mem ρ).mp (hLZ ρ hρ)).2 σ hσ1 hσ2
    rw [← hsdef] at h
    rw [norm_inv]
    have hpos : 0 < ‖s - ρ‖ := lt_of_lt_of_le hδ0 h
    rw [inv_le_comm₀ hpos hN2]
    rw [hδ, one_div] at h
    exact h
  have h3 : (L.length : ℝ) * (2 * ((N : ℝ) + 1)) ≤ 2 * B * (B + 1) := by
    have := Nat.cast_nonneg (α := ℝ) L.length
    nlinarith
  have h4 : 28 * (U + V) + 2 * B * (B + 1) = bnd k := by
    rw [bnd, ← hB, hU, hV]
  calc ‖deriv G s / G s + (L.map (fun ρ => (s - ρ)⁻¹)).sum‖
      ≤ ‖deriv G s / G s‖ + ‖(L.map (fun ρ => (s - ρ)⁻¹)).sum‖ := norm_add_le _ _
    _ ≤ 28 * (U + V) + 2 * B * (B + 1) := by linarith
    _ = bnd k := h4

end Topimatic.EF3

