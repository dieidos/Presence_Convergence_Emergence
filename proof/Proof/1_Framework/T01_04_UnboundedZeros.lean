/- Principal attachment: T1; location: Proof.
Used by the 33 anchors: T1. -/
import Proof.«4_Entry_before_P».«42_Density_and_rigidity».T03_02_Density
import Proof.«4_Entry_before_P».«42_Density_and_rigidity».T03_01_OneWidthDensity

/-!
# `ζ` has zeros of arbitrarily high ordinate

The last named hypothesis of the rigidity, `ZerosUnbounded`, as a theorem. No Hadamard factorisation
is needed: if the ordinates were bounded, `ξ` would have finitely many zeros, so `ξ = P · e^h` with `h`
entire, of real part `O(|z|²)` by the bound already proved for Jensen's formula. Borel–Carathéodory
and Cauchy make `h` a polynomial of degree at most 2. But on the even integers `log ‖ξ‖` grows like
`n log n`, which no such polynomial can follow: `φ(3x) − 3φ(x)` separates them.

No `sorry`, no `axiom`.
-/

open Complex Topimatic Topimatic.RigidityFull Metric Filter Topology

noncomputable section

namespace Topimatic.ZeroHeights

variable {ι : Type*}

/-! ## Taking out finitely many zeros -/

/-- An entire function with finitely many zeros, divided by them, keeps its growth up to a power. -/
theorem peel_zeros (T : Finset ℂ) :
    ∀ f : ℂ → ℂ, Differentiable ℂ f → (∃ z, f z ≠ 0) → (∀ z, f z = 0 → z ∈ T) →
      ∃ (u : ℂ → ℂ) (K : ℝ) (d : ℕ), Differentiable ℂ u ∧ (∀ z, u z ≠ 0) ∧ 0 ≤ K ∧
        (∀ z, ‖f z‖ ≤ ‖u z‖ * (‖z‖ + K) ^ d) ∧ (∀ z, K + 1 ≤ ‖z‖ → ‖u z‖ ≤ ‖f z‖) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    intro f hf _ hz
    refine ⟨f, 0, 0, hf, fun z h => ?_, le_rfl, fun z => by simp, fun z _ => le_rfl⟩
    simpa using hz z h
  | insert a T ha ih =>
    intro f hf hne hz
    by_cases hfa : f a = 0
    swap
    · refine ih f hf hne fun z h => ?_
      rcases Finset.mem_insert.mp (hz z h) with e | e
      · exact absurd (e ▸ h) hfa
      · exact e
    obtain ⟨z₁, hz₁⟩ := hne
    have han : AnalyticAt ℂ f a := hf.analyticAt a
    have htop : analyticOrderAt f a ≠ ⊤ := by
      intro h
      have hev : f =ᶠ[𝓝 a] 0 := analyticOrderAt_eq_top.mp h
      have := (hf.differentiableOn.analyticOnNhd isOpen_univ).eqOn_zero_of_preconnected_of_eventuallyEq_zero
        isPreconnected_univ (Set.mem_univ a) hev
      exact hz₁ (this (Set.mem_univ z₁))
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp htop
    obtain ⟨G₀, hG₀a, hG₀0, hG₀ev⟩ := han.analyticOrderAt_eq_natCast.mp hn.symm
    simp only [smul_eq_mul] at hG₀ev
    have hn0 : n ≠ 0 := by
      rintro rfl
      have := hG₀ev.self_of_nhds
      simp only [pow_zero, one_mul] at this
      exact hG₀0 (this ▸ hfa)
    set G : ℂ → ℂ := fun z => if z = a then G₀ a else f z / (z - a) ^ n with hG
    have hGf : ∀ z, f z = (z - a) ^ n * G z := by
      intro z
      by_cases h : z = a
      · subst h
        simp [hfa, zero_pow hn0]
      · have : (z - a) ^ n ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr h)
        simp only [hG, h, if_false]
        field_simp
    have hGev : G =ᶠ[𝓝 a] G₀ := by
      filter_upwards [hG₀ev] with z hz'
      by_cases h : z = a
      · subst h; simp [hG]
      · have : (z - a) ^ n ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr h)
        simp only [hG, h, if_false, hz']
        field_simp
    have hGd : Differentiable ℂ G := by
      intro z
      by_cases h : z = a
      · subst h
        exact hG₀a.differentiableAt.congr_of_eventuallyEq hGev
      · have hev : G =ᶠ[𝓝 z] fun w => f w / (w - a) ^ n := by
          filter_upwards [eventually_ne_nhds h] with w hw
          simp [hG, hw]
        refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
        exact (hf z).div (by fun_prop) (pow_ne_zero _ (sub_ne_zero.mpr h))
    have hGa : G a ≠ 0 := by simpa [hG] using hG₀0
    obtain ⟨u, K, d, hud, hune, hK, h1, h2⟩ := ih G hGd ⟨a, hGa⟩ (fun z hz0 => by
      have hza : z ≠ a := fun e => hGa (e ▸ hz0)
      have : f z = 0 := by rw [hGf, hz0, mul_zero]
      exact (Finset.mem_insert.mp (hz z this)).resolve_left hza)
    set K' := max K ‖a‖ with hK'
    have hKK : K ≤ K' := le_max_left _ _
    have haK : ‖a‖ ≤ K' := le_max_right _ _
    refine ⟨u, K', d + n, hud, hune, hK.trans hKK, fun z => ?_, fun z hzK => ?_⟩
    · have hb1 : ‖z - a‖ ≤ ‖z‖ + K' := (norm_sub_le _ _).trans (by linarith)
      have hb2 : ‖z‖ + K ≤ ‖z‖ + K' := by linarith
      have h0 : 0 ≤ ‖z‖ + K := by positivity
      have hp1 := pow_le_pow_left₀ (norm_nonneg _) hb1 n
      have hp2 := pow_le_pow_left₀ h0 hb2 d
      rw [hGf, norm_mul, norm_pow, pow_add]
      calc ‖z - a‖ ^ n * ‖G z‖ ≤ (‖z‖ + K') ^ n * (‖u z‖ * (‖z‖ + K') ^ d) := by
            refine mul_le_mul hp1 ((h1 z).trans ?_) (norm_nonneg _) (by positivity)
            exact mul_le_mul_of_nonneg_left hp2 (norm_nonneg _)
        _ = _ := by ring
    · have hz1 : K + 1 ≤ ‖z‖ := by linarith
      have ha1 : 1 ≤ ‖z - a‖ := by
        have := norm_sub_norm_le z a
        linarith
      rw [hGf, norm_mul, norm_pow]
      calc ‖u z‖ ≤ ‖G z‖ := h2 z hz1
        _ ≤ ‖z - a‖ ^ n * ‖G z‖ :=
            le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ ha1)

/-! ## An entire logarithm -/

theorem exists_exp (u : ℂ → ℂ) (hu : Differentiable ℂ u) (h0 : ∀ z, u z ≠ 0) :
    ∃ h : ℂ → ℂ, Differentiable ℂ h ∧ ∀ z, u z = cexp (h z) := by
  have hd : Differentiable ℂ (deriv u) :=
    differentiableOn_univ.mp (hu.differentiableOn.deriv isOpen_univ)
  have hφ : Differentiable ℂ (fun z => deriv u z / u z) := hd.div hu h0
  obtain ⟨H₀, hH₀⟩ := hφ.isExactOn_univ
  set H : ℂ → ℂ := fun z => H₀ z - H₀ 0 + Complex.log (u 0) with hH
  have hHd : ∀ z, HasDerivAt H (deriv u z / u z) z := fun z =>
    ((hH₀ z (Set.mem_univ z)).sub_const _).add_const _
  have hk : ∀ z, HasDerivAt (fun w => u w * cexp (-H w)) 0 z := by
    intro z
    have h1 := (hu z).hasDerivAt.mul ((hHd z).neg.cexp)
    convert h1 using 1
    field_simp [h0 z]
    ring
  have hkd : Differentiable ℂ (fun w => u w * cexp (-H w)) := fun z => (hk z).differentiableAt
  have hconst := fun z => is_const_of_deriv_eq_zero hkd (fun w => (hk w).deriv) z 0
  have hval0 : u 0 * cexp (-H 0) = 1 := by
    have : H 0 = Complex.log (u 0) := by simp [hH]
    rw [this, Complex.exp_neg, Complex.exp_log (h0 0), mul_inv_cancel₀ (h0 0)]
  refine ⟨H, fun z => (hHd z).differentiableAt, fun z => ?_⟩
  have h1 := hconst z
  simp only at h1
  rw [hval0, Complex.exp_neg] at h1
  have hne := Complex.exp_ne_zero (H z)
  field_simp at h1
  exact h1

/-! ## Real part `O(|z|²)` makes a polynomial of degree at most 2 -/

theorem third_deriv_zero (h : ℂ → ℂ) (hd : Differentiable ℂ h) (M₀ : ℝ) (hM₀ : 0 < M₀)
    (hre : ∀ z, (h z).re ≤ 3 * (‖z‖ + 5) ^ 2 + M₀) (c₀ : ℂ) : iteratedDeriv 3 h c₀ = 0 := by
  set E := 2 * M₀ + 3 * ‖h 0‖ with hE
  have hE0 : 0 ≤ E := by positivity
  set K := 6 * (486 + E) with hK
  have hK0 : 0 < K := by positivity
  have hbound : ∀ ρ : ℝ, 1 + ‖c₀‖ ≤ ρ → ‖iteratedDeriv 3 h c₀‖ ≤ K / ρ := by
    intro ρ hρ
    have hc0 := norm_nonneg c₀
    have hρ1 : 1 ≤ ρ := by linarith
    have hρ0 : 0 < ρ := by linarith
    set C := (486 + E) * ρ ^ 2 with hC
    have hsph : ∀ z ∈ sphere c₀ ρ, ‖h z‖ ≤ C := by
      intro z hz
      have hzn : ‖z‖ ≤ 2 * ρ := by
        have h1 : ‖z - c₀‖ = ρ := by simpa [dist_eq_norm] using hz
        have h2 := norm_le_norm_sub_add z c₀
        linarith
      set R := 4 * ρ with hR
      have hR0 : 0 < R := by positivity
      set M := 3 * (R + 5) ^ 2 + M₀ with hM
      have hMpos : 0 < M := by positivity
      have hmaps : Set.MapsTo h (ball 0 R) {w | w.re ≤ M} := by
        intro y hy
        have hy1 : ‖y‖ < R := mem_ball_zero_iff.mp hy
        have hy0 := norm_nonneg y
        have h4 := hre y
        show (h y).re ≤ M
        have h5 : (‖y‖ + 5) ^ 2 ≤ (R + 5) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
        simp only [hM]
        linarith
      have hzb : z ∈ ball (0 : ℂ) R := mem_ball_zero_iff.mpr (by simp only [hR]; linarith)
      have hBC := Complex.borelCaratheodory hMpos hd.differentiableOn hmaps hR0 hzb
      set y := ‖z‖ with hy
      have hy0 : 0 ≤ y := norm_nonneg z
      have hD : 0 < R - y := by simp only [hR]; linarith
      have h1 : 2 * M * y / (R - y) ≤ 2 * M := by
        rw [div_le_iff₀ hD]
        have : y ≤ R - y := by simp only [hR]; linarith
        nlinarith
      have h2 : ‖h 0‖ * (R + y) / (R - y) ≤ 3 * ‖h 0‖ := by
        rw [div_le_iff₀ hD]
        have : R + y ≤ 3 * (R - y) := by simp only [hR]; linarith
        nlinarith [norm_nonneg (h 0)]
      have h3 : (R + 5) ^ 2 ≤ 81 * ρ ^ 2 := by
        have : R + 5 ≤ 9 * ρ := by simp only [hR]; linarith
        have h6 := pow_le_pow_left₀ (by positivity : 0 ≤ R + 5) this 2
        nlinarith
      have hρ2 : 1 ≤ ρ ^ 2 := one_le_pow₀ hρ1
      simp only [hC]
      have h7 : E ≤ E * ρ ^ 2 := le_mul_of_one_le_right hE0 hρ2
      simp only [hM] at h1
      simp only [hE] at h7 ⊢
      nlinarith
    have hC' := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 3 hρ0 hd.diffContOnCl hsph
    have e : ((Nat.factorial 3 : ℕ) : ℝ) * C / ρ ^ 3 = K / ρ := by
      have h6 : Nat.factorial 3 = 6 := rfl
      rw [h6]
      simp only [hC, hK]
      push_cast
      field_simp
    rwa [e] at hC'
  by_contra hne
  have hx : 0 < ‖iteratedDeriv 3 h c₀‖ := norm_pos_iff.mpr hne
  set x := ‖iteratedDeriv 3 h c₀‖ with hxdef
  have hKx : 0 < K / x := by positivity
  have hρ : 1 + ‖c₀‖ ≤ 1 + ‖c₀‖ + K / x := by linarith
  have h1 := hbound _ hρ
  have hρ0 : 0 < 1 + ‖c₀‖ + K / x := by positivity
  rw [le_div_iff₀ hρ0] at h1
  have h2 : x * (K / x) = K := by field_simp
  have h3 := norm_nonneg c₀
  nlinarith [mul_pos hx (by positivity : (0 : ℝ) < 1 + ‖c₀‖)]

theorem quadratic_of_re_le (h : ℂ → ℂ) (hd : Differentiable ℂ h) (M₀ : ℝ) (hM₀ : 0 < M₀)
    (hre : ∀ z, (h z).re ≤ 3 * (‖z‖ + 5) ^ 2 + M₀) :
    ∃ a b c : ℂ, ∀ z, h z = a + b * z + c * z ^ 2 := by
  have hcd : ∀ m : ℕ, Differentiable ℂ (iteratedDeriv m h) := fun m =>
    (hd.contDiff).differentiable_iteratedDeriv' m
  have h3 := third_deriv_zero h hd M₀ hM₀ hre
  have e3 : deriv (iteratedDeriv 2 h) = iteratedDeriv 3 h := (iteratedDeriv_succ (n := 2)).symm
  have e2 : deriv (iteratedDeriv 1 h) = iteratedDeriv 2 h := (iteratedDeriv_succ (n := 1)).symm
  have e1 : iteratedDeriv 1 h = deriv h := iteratedDeriv_one
  set c₂ := iteratedDeriv 2 h 0 with hc₂
  have h2c : ∀ z, iteratedDeriv 2 h z = c₂ := fun z =>
    is_const_of_deriv_eq_zero (hcd 2) (fun w => by rw [e3]; exact h3 w) z 0
  -- first derivative
  set b := iteratedDeriv 1 h 0 with hb
  have hk1 : ∀ z, HasDerivAt (fun w => iteratedDeriv 1 h w - c₂ * w) 0 z := by
    intro z
    have h1 := (hcd 1 z).hasDerivAt
    rw [e2, h2c] at h1
    have h4 := h1.sub ((hasDerivAt_id z).const_mul c₂)
    simpa using h4
  have h1c : ∀ z, iteratedDeriv 1 h z = b + c₂ * z := by
    intro z
    have := is_const_of_deriv_eq_zero (fun w => (hk1 w).differentiableAt) (fun w => (hk1 w).deriv) z 0
    simp only at this
    rw [mul_zero, sub_zero] at this
    rw [hb]
    linear_combination this
  -- the function
  have hk0 : ∀ z, HasDerivAt (fun w => h w - b * w - c₂ / 2 * w ^ 2) 0 z := by
    intro z
    have h1 := (hd z).hasDerivAt
    rw [← e1, h1c] at h1
    have h4 := (h1.sub ((hasDerivAt_id z).const_mul b)).sub
      (((hasDerivAt_id z).pow 2).const_mul (c₂ / 2))
    convert h4 using 1
    simp
    ring
  refine ⟨h 0, b, c₂ / 2, fun z => ?_⟩
  have := is_const_of_deriv_eq_zero (fun w => (hk0 w).differentiableAt) (fun w => (hk0 w).deriv) z 0
  simp only at this
  have h5 : h z - b * z - c₂ / 2 * z ^ 2 = h 0 := by simpa using this
  rw [← h5]
  ring

/-! ## `ξ` on the even integers -/

lemma zeta_bounds (n : ℕ) :
    1 ≤ ‖riemannZeta ((2 * n + 2 : ℕ) : ℂ)‖ ∧ ‖riemannZeta ((2 * n + 2 : ℕ) : ℂ)‖ ≤ 2 := by
  set k := 2 * n + 2 with hk
  have hk1 : 1 < k := by omega
  have hk2 : 2 ≤ k := by omega
  have hs := Real.summable_one_div_nat_pow.mpr hk1
  have e : ∑' m : ℕ, 1 / (m : ℂ) ^ k = ((∑' m : ℕ, 1 / (m : ℝ) ^ k : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun m => ?_
    push_cast
    rfl
  rw [zeta_nat_eq_tsum_of_gt_one hk1, e, Complex.norm_real, Real.norm_eq_abs]
  have hlow : 1 ≤ ∑' m : ℕ, 1 / (m : ℝ) ^ k := by
    have := hs.le_tsum 1 (fun j _ => by positivity)
    simpa using this
  have hup : ∑' m : ℕ, 1 / (m : ℝ) ^ k ≤ 2 := by
    have hz := hasSum_zeta_two
    have hle : ∀ m : ℕ, 1 / (m : ℝ) ^ k ≤ 1 / (m : ℝ) ^ 2 := by
      intro m
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · have : k ≠ 0 := by omega
        simp [this]
      · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
        exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hm1 hk2)
    have h1 := hs.tsum_le_tsum hle hz.summable
    rw [hz.tsum_eq] at h1
    have hpi := Real.pi_lt_d2
    have hpi0 := Real.pi_pos
    nlinarith
  rw [abs_of_nonneg (by linarith)]
  exact ⟨hlow, hup⟩

/-- The explicit factor of `ξ` at `2n + 2`. -/
def En (n : ℕ) : ℝ :=
  (Real.pi ^ (n + 1))⁻¹ * (n.factorial : ℝ) * ((2 * n + 2) * (2 * n + 1))

lemma En_pos (n : ℕ) : 0 < En n := by
  unfold En
  have := Real.pi_pos
  have h := Nat.factorial_pos n
  positivity

lemma norm_xi_eq (n : ℕ) :
    ‖xi ((2 * n + 2 : ℕ) : ℂ)‖ = ‖riemannZeta ((2 * n + 2 : ℕ) : ℂ)‖ * En n := by
  set s : ℂ := ((2 * n + 2 : ℕ) : ℂ) with hs
  have hs_real : s = ((2 * (n : ℝ) + 2 : ℝ) : ℂ) := by simp [hs]
  have hre : 0 < s.re := by
    rw [hs_real, Complex.ofReal_re]; positivity
  have hs0 : s ≠ 0 := fun e => by rw [e] at hre; simp at hre
  have hs1 : s ≠ 1 := by
    intro e
    have h1 := congrArg Complex.re e
    rw [hs_real, Complex.ofReal_re, Complex.one_re] at h1
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hG := Complex.Gammaℝ_ne_zero_of_re_pos hre
  have hss : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hxi : xi s = riemannZeta s * (Complex.Gammaℝ s * (s * (s - 1))) := by
    rw [zeta_eq_xi_mul s hs0 hs1]
    field_simp
  have hGn : ‖Complex.Gammaℝ s‖ = (Real.pi ^ (n + 1))⁻¹ * (n.factorial : ℝ) := by
    have e1 : s / 2 = (n : ℂ) + 1 := by rw [hs]; push_cast; ring
    have e2 : -s / 2 = ((-((n : ℝ) + 1) : ℝ) : ℂ) := by
      rw [neg_div, e1]; push_cast; ring
    rw [Complex.Gammaℝ_def, e1, e2, Complex.Gamma_nat_eq_factorial, norm_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos, Complex.ofReal_re, Complex.norm_natCast,
      Real.rpow_neg Real.pi_pos.le]
    congr 2
    exact_mod_cast Real.rpow_natCast Real.pi (n + 1)
  have hsn : ‖s * (s - 1)‖ = (2 * n + 2) * (2 * n + 1) := by
    have e1 : s - 1 = ((2 * (n : ℝ) + 1 : ℝ) : ℂ) := by rw [hs_real]; push_cast; ring
    rw [norm_mul, e1, hs_real, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  rw [hxi, norm_mul, norm_mul, hGn, hsn]
  unfold En
  ring

lemma log_En (n : ℕ) :
    Real.log (En n) = -((n : ℝ) + 1) * Real.log Real.pi + Real.log (n.factorial : ℝ)
      + Real.log ((2 * n + 2) * (2 * n + 1)) := by
  have hpi := Real.pi_pos
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hq : (0 : ℝ) < (2 * n + 2) * (2 * n + 1) := by positivity
  unfold En
  rw [Real.log_mul (by positivity) hq.ne', Real.log_mul (by positivity) hf.ne', Real.log_inv,
    Real.log_pow]
  push_cast
  ring

lemma fact_lower (m : ℕ) (hm : 1 ≤ m) :
    (m : ℝ) * Real.log m - m ≤ Real.log (m.factorial : ℝ) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hf : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  have h := Real.pow_div_factorial_le_exp (x := (m : ℝ)) hm0.le m
  have h2 := Real.log_le_log (by positivity) h
  rw [Real.log_exp, Real.log_div (by positivity) hf.ne', Real.log_pow] at h2
  linarith

lemma fact_upper (m : ℕ) (hm : 1 ≤ m) :
    Real.log (m.factorial : ℝ) ≤ (m : ℝ) * Real.log m := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hf : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  have h : (m.factorial : ℝ) ≤ (m : ℝ) ^ m := by exact_mod_cast Nat.factorial_le_pow m
  have h2 := Real.log_le_log hf h
  rwa [Real.log_pow] at h2

lemma log_le_eps (ε y : ℝ) (hε : 0 < ε) (hy : 0 < y) :
    Real.log y ≤ ε * y - Real.log ε - 1 := by
  have h := Real.log_le_sub_one_of_pos (mul_pos hε hy)
  rw [Real.log_mul hε.ne' hy.ne'] at h
  linarith

set_option maxHeartbeats 4000000 in
/-- No polynomial of degree at most 2 follows `log ‖ξ‖` along the even integers. -/
theorem no_quadratic (A B C K : ℝ) (d : ℕ) (hK : 0 ≤ K)
    (hU : ∀ n : ℕ, K + 1 ≤ 2 * (n : ℝ) + 2 →
      A + B * (2 * (n : ℝ) + 2) + C * (2 * (n : ℝ) + 2) ^ 2 ≤ Real.log 2 + Real.log (En n))
    (hL : ∀ n : ℕ, Real.log (En n) - d * Real.log (2 * (n : ℝ) + 2 + K)
      ≤ A + B * (2 * (n : ℝ) + 2) + C * (2 * (n : ℝ) + 2) ^ 2) : False := by
  have hpi : 0 < Real.log Real.pi := Real.log_pos (by linarith [Real.pi_gt_three])
  have hl3 : 1 < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  set κ := Real.log 3 - 1 with hκ
  have hκ0 : 0 < κ := by linarith
  have key : ∀ n : ℕ, 1 ≤ n → K + 1 ≤ 2 * (n : ℝ) + 2 →
      3 * (n : ℝ) * κ - 3 * Real.log 2 - 6 * Real.log (2 * (n : ℝ) + 2)
        - d * Real.log (3 * (2 * (n : ℝ) + 2) + K)
        ≤ -2 * A + 6 * C * (2 * (n : ℝ) + 2) ^ 2 := by
    intro n hn hx
    have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hu := hU n hx
    have hN := hL (3 * n + 2)
    have e1 : 2 * (((3 * n + 2 : ℕ) : ℝ)) + 2 = 3 * (2 * (n : ℝ) + 2) := by push_cast; ring
    rw [e1] at hN
    rw [log_En (3 * n + 2)] at hN
    rw [log_En n] at hu
    -- factorials
    have hmono : Real.log ((3 * n).factorial : ℝ) ≤ Real.log ((3 * n + 2).factorial : ℝ) := by
      refine Real.log_le_log (by exact_mod_cast Nat.factorial_pos _) ?_
      exact_mod_cast Nat.factorial_le (by omega)
    have hlow := fact_lower (3 * n) (by omega)
    have hup := fact_upper n hn
    have e3 : (((3 * n : ℕ) : ℝ)) = 3 * (n : ℝ) := by push_cast; ring
    rw [e3, Real.log_mul (by norm_num) (by positivity)] at hlow
    -- the rational factors
    have hg2 : 0 ≤ Real.log ((2 * ((3 * n + 2 : ℕ) : ℝ) + 2) * (2 * ((3 * n + 2 : ℕ) : ℝ) + 1)) := by
      apply Real.log_nonneg
      push_cast
      nlinarith
    have hg1 : Real.log ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1)) ≤ 2 * Real.log (2 * (n : ℝ) + 2) := by
      have h1 : (2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1) ≤ (2 * (n : ℝ) + 2) ^ 2 := by nlinarith
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_pow] at h2
      push_cast at h2
      linarith
    have ecast : (((3 * n + 2 : ℕ) : ℝ)) + 1 = 3 * ((n : ℝ) + 1) := by push_cast; ring
    rw [ecast] at hN
    simp only [hκ]
    nlinarith
  -- `C > 0`
  have hC : 0 < C := by
    by_contra hC0
    have hC0' : C ≤ 0 := not_lt.mp hC0
    set ε := κ / (8 + 4 * (d : ℝ)) with hε
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have hε0 : 0 < ε := by positivity
    have hslope : (12 + 6 * (d : ℝ)) * ε = 3 / 2 * κ := by
      simp only [hε]; field_simp; ring
    set c := -Real.log ε - 1 with hc
    set W := 3 * Real.log 2 + 6 * (2 * ε + c) + d * (ε * (6 + K) + c) - 2 * A with hW
    obtain ⟨n, hn⟩ := exists_nat_ge (max (max 1 (K + 1)) (W / (3 / 2 * κ)) + 1)
    have hn1 : (1 : ℝ) + 1 ≤ n := by
      have := le_max_left (max 1 (K + 1)) (W / (3 / 2 * κ))
      have := le_max_left 1 (K + 1)
      linarith
    have hnK : K + 1 ≤ (n : ℝ) := by
      have := le_max_left (max 1 (K + 1)) (W / (3 / 2 * κ))
      have := le_max_right 1 (K + 1)
      linarith
    have hnW : W / (3 / 2 * κ) + 1 ≤ (n : ℝ) := by
      have := le_max_right (max 1 (K + 1)) (W / (3 / 2 * κ))
      linarith
    have hnat : 1 ≤ n := by
      have : (1 : ℝ) ≤ n := by linarith
      exact_mod_cast this
    have hk := key n hnat (by nlinarith)
    have hx0 : (0 : ℝ) < 2 * (n : ℝ) + 2 := by positivity
    have hlog1 := log_le_eps ε (2 * (n : ℝ) + 2) hε0 hx0
    have hlog2 := log_le_eps ε (3 * (2 * (n : ℝ) + 2) + K) hε0 (by positivity)
    have hdlog := mul_le_mul_of_nonneg_left hlog2 hd0
    have hCx : 6 * C * (2 * (n : ℝ) + 2) ^ 2 ≤ 0 := by nlinarith [sq_nonneg (2 * (n : ℝ) + 2)]
    have hWbound : W < 3 / 2 * κ * n := by
      have hp : 0 < 3 / 2 * κ := by positivity
      have h1 : W / (3 / 2 * κ) < n := by linarith
      rw [div_lt_iff₀ hp] at h1
      linarith
    have eexp : 6 * (ε * (2 * (n : ℝ) + 2) + c) + d * (ε * (3 * (2 * (n : ℝ) + 2) + K) + c)
        = (12 + 6 * (d : ℝ)) * ε * n + (6 * (2 * ε + c) + d * (ε * (6 + K) + c)) := by ring
    rw [hslope] at eexp
    have hlog1' : Real.log (2 * (n : ℝ) + 2) ≤ ε * (2 * (n : ℝ) + 2) + c := by simp only [hc]; linarith
    have hdlog' : (d : ℝ) * Real.log (3 * (2 * (n : ℝ) + 2) + K)
        ≤ d * (ε * (3 * (2 * (n : ℝ) + 2) + K) + c) := by
      refine mul_le_mul_of_nonneg_left ?_ hd0
      simp only [hc]; linarith
    have hfin : 3 * (n : ℝ) * κ - W ≤ 3 / 2 * κ * n := by
      simp only [hW]
      linarith
    nlinarith
  -- `C > 0` is too large
  set c' := -Real.log C - 1 with hc'
  set b := c' + 4 - 2 * B with hb
  set e := Real.log 2 + 4 - A - 2 * B with he
  -- a large `n`
  obtain ⟨n, hn⟩ := exists_nat_ge ((|b| + |e| + 1) / (3 * C) + K + 2)
  have h3C : 0 < 3 * C := by positivity
  have hq : (|b| + |e| + 1) / (3 * C) ≥ 0 := by positivity
  have hn1 : (2 : ℝ) ≤ n := by linarith
  have hnK : K + 1 ≤ 2 * (n : ℝ) + 2 := by linarith
  have hnq : |b| + |e| + 1 ≤ 3 * C * n := by
    have h1 : (|b| + |e| + 1) / (3 * C) ≤ n := by linarith
    rw [div_le_iff₀ h3C] at h1
    linarith
  have hnat : 1 ≤ n := by
    have : (1 : ℝ) ≤ n := by linarith
    exact_mod_cast this
  have hu := hU n hnK
  rw [log_En n] at hu
  have hup := fact_upper n hnat
  have hn0 : (0 : ℝ) < n := by linarith
  have hlogn := log_le_eps C (n : ℝ) hC hn0
  have hlogn' : (n : ℝ) * Real.log n ≤ C * (n : ℝ) ^ 2 + c' * n := by
    have h1 := mul_le_mul_of_nonneg_left hlogn hn0.le
    have e : (n : ℝ) * (C * n - Real.log C - 1) = C * (n : ℝ) ^ 2 + c' * n := by
      simp only [hc']; ring
    linarith
  have hg1 : Real.log ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1)) ≤ 2 * (2 * (n : ℝ) + 2) := by
    have h1 : (2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1) ≤ (2 * (n : ℝ) + 2) ^ 2 := by nlinarith
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h2
    have h3 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 * (n : ℝ) + 2)
    push_cast at h2
    linarith
  have hpin : 0 ≤ ((n : ℝ) + 1) * Real.log Real.pi := by positivity
  have hmain : 3 * C * (n : ℝ) ^ 2 ≤ b * n + e := by
    simp only [hb, he]
    nlinarith
  have hb' : b * n ≤ |b| * n := mul_le_mul_of_nonneg_right (le_abs_self b) hn0.le
  have he' : e ≤ |e| * n := by
    have h1 := le_abs_self e
    have h2 : |e| ≤ |e| * n := le_mul_of_one_le_right (abs_nonneg e) (by linarith)
    linarith
  have hlast : (|b| + |e| + 1) * (n : ℝ) ≤ 3 * C * (n : ℝ) ^ 2 := by
    have := mul_le_mul_of_nonneg_right hnq hn0.le
    nlinarith
  nlinarith

/-! ## The theorem -/

/-- **`ζ` has zeros of arbitrarily high ordinate.** -/
theorem zerosUnbounded (Z : Spectrum ι) : ZerosUnbounded Z := by
  classical
  intro R
  by_contra hne
  push Not at hne
  -- the zeros of `ξ` are finite in number
  have hfinI : {i | |(Z.γ i).re| ≤ R}.Finite := by
    have hl := (Z.density 1 one_pos).tendsto_cofinite_zero
    have hev := hl.eventually (gt_mem_nhds (Real.exp_pos (-(R ^ 2))))
    rw [Filter.eventually_cofinite] at hev
    refine hev.subset fun i hi => ?_
    simp only [Set.mem_setOf_eq] at hi ⊢
    rw [not_lt, Real.exp_le_exp]
    have h1 : (Z.γ i).re ^ 2 ≤ R ^ 2 := by
      rw [← sq_abs (Z.γ i).re]
      exact pow_le_pow_left₀ (abs_nonneg _) hi 2
    linarith
  set T : Finset ℂ := hfinI.toFinset.image (fun i => 1 / 2 + I * Z.γ i) with hT
  have hxi_sym : ∀ s, xi (1 - s) = xi s := by
    intro s
    unfold xi
    rw [completedRiemannZeta₀_one_sub]
    ring
  have hzeros : ∀ z, xi z = 0 → z ∈ T := by
    intro z hz
    have hz0 : z ≠ 0 := by
      rintro rfl
      simp [xi] at hz
    have hz1 : z ≠ 1 := by
      rintro rfl
      simp [xi] at hz
    have hζ : riemannZeta z = 0 := by rw [zeta_eq_xi_mul z hz0 hz1, hz, zero_mul]
    have hlt : z.re < 1 := by
      by_contra h
      exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp h) hζ
    have hgt : 0 < z.re := by
      by_contra h
      have h1 : 1 ≤ (1 - z).re := by
        simp only [Complex.sub_re, Complex.one_re]
        linarith [not_lt.mp h]
      have hz' : xi (1 - z) = 0 := by rw [hxi_sym, hz]
      have hζ' : riemannZeta (1 - z) = 0 := by
        rw [zeta_eq_xi_mul (1 - z) (sub_ne_zero.mpr (Ne.symm hz1))
          (fun e => hz0 (by linear_combination -e)), hz', zero_mul]
      exact riemannZeta_ne_zero_of_one_le_re h1 hζ'
    obtain ⟨i, hi⟩ := Z.complete z hζ hgt hlt
    have hibd : |(Z.γ i).re| ≤ R := by
      rw [abs_le]
      obtain ⟨j, hj⟩ := Z.neg i
      have h1 := hne j
      rw [hj, Complex.neg_re] at h1
      exact ⟨by linarith, hne i⟩
    exact Finset.mem_image.mpr ⟨i, hfinI.mem_toFinset.mpr hibd, hi.symm⟩
  obtain ⟨u, K, d, hud, hune, hK, h1, h2⟩ :=
    peel_zeros T xi differentiable_xi ⟨2, xi_two_ne_zero⟩ hzeros
  obtain ⟨h, hd, hexp⟩ := exists_exp u hud hune
  have hnorm : ∀ z, ‖u z‖ = Real.exp (h z).re := fun z => by rw [hexp, Complex.norm_exp]
  -- the real part of the logarithm
  obtain ⟨C₀, hC₀⟩ := (isCompact_closedBall (0 : ℂ) (K + 1)).exists_bound_of_continuousOn
    (f := fun z => (h z).re)
    (Complex.continuous_re.comp hd.continuous).continuousOn
  set M₀ := |C₀| + 1 with hM₀
  have hM₀0 : 0 < M₀ := by positivity
  have hre : ∀ z, (h z).re ≤ 3 * (‖z‖ + 5) ^ 2 + M₀ := by
    intro z
    have hsq : 0 ≤ 3 * (‖z‖ + 5) ^ 2 := by positivity
    by_cases hz : ‖z‖ ≤ K + 1
    · have h3 := hC₀ z (mem_closedBall_zero_iff.mpr hz)
      have h4 := (le_abs_self _).trans h3
      have h5 := le_abs_self C₀
      simp only  at h4
      simp only [hM₀]
      linarith
    · have hzK : K + 1 ≤ ‖z‖ := (not_le.mp hz).le
      have h3 := h2 z hzK
      have hupos : 0 < ‖u z‖ := norm_pos_iff.mpr (hune z)
      have hxipos : 0 < ‖xi z‖ := lt_of_lt_of_le hupos h3
      have h4 := Real.log_le_log hupos h3
      rw [hnorm, Real.log_exp] at h4
      have h5 := log_norm_xi_le ‖z - 2‖ (norm_nonneg _) z rfl
      have h6 : ‖z - 2‖ ≤ ‖z‖ + 2 := by
        have := norm_sub_le z 2
        simpa using this
      have h7 : (‖z - 2‖ + 3) ^ 2 ≤ (‖z‖ + 5) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      simp only [hM₀]
      nlinarith [abs_nonneg C₀]
  obtain ⟨a, b, c, hq⟩ := quadratic_of_re_le h hd M₀ hM₀0 hre
  -- on the reals
  have hreal : ∀ x : ℝ, (h (x : ℂ)).re = a.re + b.re * x + c.re * x ^ 2 := by
    intro x
    rw [hq]
    have e : (x : ℂ) ^ 2 = ((x ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [e, Complex.add_re, Complex.add_re, Complex.re_mul_ofReal, Complex.re_mul_ofReal]
  have hs : ∀ n : ℕ, (((2 * n + 2 : ℕ) : ℂ)) = ((2 * (n : ℝ) + 2 : ℝ) : ℂ) := fun n => by
    push_cast; ring
  refine no_quadratic a.re b.re c.re K d hK ?_ ?_
  · intro n hn
    have hnz : ‖(((2 * n + 2 : ℕ) : ℂ))‖ = 2 * (n : ℝ) + 2 := by
      rw [hs, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h3 := h2 ((2 * n + 2 : ℕ) : ℂ) (by rw [hnz]; exact hn)
    have hupos : 0 < ‖u ((2 * n + 2 : ℕ) : ℂ)‖ := norm_pos_iff.mpr (hune _)
    have h4 := Real.log_le_log hupos h3
    rw [hnorm, Real.log_exp, hs, hreal, ← hs, norm_xi_eq n] at h4
    have hE := En_pos n
    have hz := zeta_bounds n
    have hz0 : 0 < ‖riemannZeta ((2 * n + 2 : ℕ) : ℂ)‖ := by linarith [hz.1]
    rw [Real.log_mul hz0.ne' hE.ne'] at h4
    have h5 := Real.log_le_log hz0 hz.2
    linarith
  · intro n
    have h3 := h1 ((2 * n + 2 : ℕ) : ℂ)
    have hnz : ‖(((2 * n + 2 : ℕ) : ℂ))‖ = 2 * (n : ℝ) + 2 := by
      rw [hs, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [hnz, norm_xi_eq n, hnorm, hs, hreal, ← hs] at h3
    have hE := En_pos n
    have hz := zeta_bounds n
    have hbase : 0 < 2 * (n : ℝ) + 2 + K := by positivity
    have h5 : En n ≤ Real.exp (a.re + b.re * (2 * (n : ℝ) + 2) + c.re * (2 * (n : ℝ) + 2) ^ 2)
        * (2 * (n : ℝ) + 2 + K) ^ d := by
      refine le_trans ?_ h3
      exact le_mul_of_one_le_left hE.le hz.1
    have h6 := Real.log_le_log hE h5
    rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp, Real.log_pow] at h6
    linarith

end Topimatic.ZeroHeights


namespace Topimatic.ZeroHeights

open Topimatic.RigidityFull

variable {ι : Type*} {n : Type*} [Fintype n] [DecidableEq n]

/-- Γ ≻ 0, with no named hypothesis. -/
theorem Gam_posDef_free (Z : Spectrum ι) (S : ℝ) (hS : 0 < S) (c : n → ℝ) (hc : Function.Injective c) :
    (Gam Z S c).PosDef :=
  Gam_posDef Z (zerosUnbounded Z) S hS c hc



end Topimatic.ZeroHeights

