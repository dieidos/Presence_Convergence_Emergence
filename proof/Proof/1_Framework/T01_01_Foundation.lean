/- Principal attachment: T1; location: Proof.
Used by the 33 anchors: A1, A12, A13, A14, A15, A16, A3, A4, A7, A8, AF, T1, T12, T13, T14, T16, T3, T4, T5, T6, T7. -/
import Mathlib

/-!
# The topimatic wheel site — formalisation (aligned with the paper)

Formalisation of the paper "Presence, Convergence, Emergence: the Riemann hypothesis
practised through Risen Learning" (written in French), Alexis Jacquemin.

**The file compiles with Lean 4.29.1 and Mathlib v4.29.1 (`lake exe cache get && lake build`).**
Every proof below is checked by Lean. The file contains no proof placeholder or axiom declaration.
The public audit lists the selected declarations in `check/_tools/lean/CheckAllAxioms.names.txt`
and records their axiom dependencies in `check/_tools/results/CheckAllAxioms_1_Framework.log`.

RH remains open; it appears in hypotheses, in conclusions such as `RH_of_pure`, and in equivalences with open propositions.

## Paper statement ↔ Lean declaration ↔ status

Status: **proved** = checked by Lean, no `sorry` in its dependencies; **conditional** and
**classical** (a declaration left `sorry`) no longer occur: the last `sorry`, Weil's criterion, was
removed; **hypothesis** = classical result or certified computation taken as an explicit
hypothesis of the statement; **open** = open statement (equivalent to RH), stated as a `Prop`,
never as a theorem.

| Paper | Lean | Status |
| --- | --- | --- |
| Def. translate, wheel | `g`, `F` | definition |
| Def. terms, combination | `comb`, `transl` | definition |
| Def. form, smoothed density | `Q`, `k`, `kterm` | definition |
| Def. deviation, fingers, notch, Hand | `PincerAt` (= `HandClosedAt`), `IsIndex`, `IsMiddle` | definition |
| Def. implications I, II, III | `g_pow`, `ImplicationIII` | proved / open |
| Def. Zariski site of Spec ℤ ∪ {∞} | `wheelZariskiSite`, `offWheel` | definition |
| RH ⇔ pure spectrum | `pure_of_RH`, `RH_of_pure` | proved (functional equation of Mathlib) |
| ζ ≠ 0 on (0,1) | `evenKernel_zero_sub_one_le`, `completedRiemannZeta₀_re_le`, `zeta_ne_zero_real` | proved (Mellin representation of Λ₀ and theta bounds) |
| summability of the smoothed density | `summable_Q` | proved |
| Generative Sieve Theorem | `born`, `born_iff_prime` | proved |
| Lemma A.1 (local estimate; Theorem A) | `latticeTrace`, `presence` | proved (Jacobi's theta transformation of Mathlib) |
| Theorem M (mirror form) | `mirror_form`, `mirror_nonneg` | proved |
| Proposition (polarisation) | `polarisation` | proved |
| Theorem B (barrier) | `fourier_decay_C2`, `barrier`, `barrier_blind` | proved (Poisson summation and Fourier inversion of Mathlib) |
| Theorem T (two-wheel witness) | `detection_kernel`, `convergence` | proved, under the hypothesis `hattained` (the maximal deviation is attained, not known for ζ); without it, `ConvergenceFull.exists_k_neg_frequently` |
| Lemma (products) | `g_sq`, `g_pow`, `product_lemma` | proved |
| Theorem R (one translate suffices) | `k_eq_Q`, `zero_term`, `k_nonneg_of_pure`, `exists_k_neg`, `pure_of_k_nonneg` | proved |
| Corollary R.1 (quarter-turn witness) | `half_turn`, `quarter_turn_pair` | proved |
| Theorem (positivity under RH; converse) | `emergence`, `emergence_RH` | proved |
| one even wheel suffices (no attainment needed) | `exists_wheel_neg` | proved |
| Lemmas T.2, T.4, Corollary D′ | `PW_eq_translates`, `HT_decay`, `HT_lip`, `phi_lip`, `approximation`, `rh_of_translates_density` | proved (T.2 by Riemann sums of translates) / proved / proved without Weil's criterion (`rh_of_translates_density`) |
| Density at one width: Corollary D′ without Weil's criterion | `ZeroCount`, `zeroCount`, `Q_le_of_close`, `comb_eq_transl`, `wheel_decay`, `PW_decay2`, `PW_wheelDensity`, `truncation`, `rh_of_translates_of_count`, `rh_of_translates_density` | proved, unconditional (step (a), `ZeroCount`, by Jensen's formula for `ξ`: `N(R) = O(R²)`) |
| Rigidity ±1: the bound, the value +1 under RH, the value −1 off the line | `form_abs_le`, `form_eq_of_pure`, `form_neg_one_of_not_pure`, `ratio_isGLB_neg_one` | proved (the value −1 with `ZeroCount`, supplied by `zeroCount`); the exact negative index in `RigidityFull.neg_index_exact` (when the off-line pairs are finite) |
| Emergence Conjecture | `EmergenceConjecture`, `rh_of_emergenceConjecture` | open / proved (through `rh_of_translates_density`) |
| Gluing, Toeplitz–Szegő, localisation, Scale theorem | `gluing_core`, `gluing`, `localisation_identity`, `localisation_lower`, `scale_positivity` | proved |
| Lemma H, Corollary H.1 | `gauss_conv`, `emergence_semigroup`, `propagation` | proved |
| Corollary Λ (the constant Λ_R) | `LambdaR` | definition |
| Weil's explicit formula (translates) | `ExplicitFormula` | hypothesis (classical, not in Mathlib; checked numerically) |
| Theorem P (i), translates: the smoothed density by the primes | `smoothedDensity_by_primes` | proved under `ExplicitFormula` |
| Theorem W, structural core and criterion | `primeB`, `k_ge_explicit` | proved under `ExplicitFormula`; Theorem W as stated (`binet_theorem_W_sharp`) under `ExplicitFormula` and `BinetBound` (sections Final0–Final5), `BinetBound` being proved (`ClauseC.binetBound`); the certified value S_W is not formalised |
| product–heat identity | `productHeat_width` | proved |
| the two fingers in 8R (index, exact identity) | `index_8R` | proved |
| middle finger | `middle_pair`, `IsMiddle` | proved (the pair at phase 0) / definition (K₀ certified at the width S; `IsMiddleAll`, every width, is not fillable) |
| last Schur complement | `lastSchurComplement_iff_last_pivot` | proved |
| recomposed Hand, clauses (0), (b), (d), prime side of (c) | `T15_01_TwoReadings.lean`, `hand_two_levels` in `T15_22_TwoLevelsTheorem.lean` | proved, no hypothesis |
| the pinch at the Index | `T15_03_NeutralPhase.lean` | proved, the count of zeros being a hypothesis |
| best squares of three (instance of Proposition 7.4.a) | `qform` | proved |
| best squares on a band of any width (Proposition 7.4.a) | `squares_of_band`, `best_squares_of_band`, `best_tau_of_band` in `T12_01_SquareDecomposition.lean` | proved |
| registry of the results, their anchors and the resources they use | `T01_08_Registry.lean` | anchors checked by `#check`; values live in the ball certificates |
| Hand Corollary (RH ⇔ Hand closed at every notch) | `hand_corollary`, `nonneg_above_of_hand`, `pure_of_k_nonneg_above` | proved (`hbelow`, Platt–Trudgian, is a hypothesis) |
| Implication III (open) | `ImplicationIII`, `implicationIII_iff_RH` | open / proved |
| Conclusion (call to action) | `nonneg_of_pincer` | proved (its hypothesis `hP` is equivalent to RH and open) |

Formalised further down, in the sections Final0–Final5, under named hypotheses: Theorem A
(`thmA_count`, under `thmA_SpectrumSymmetric`), Theorem S (`theoremS_neg`, `theoremS_pos`), Theorems
Q and V (`thmQV_theoremQ_paper`, `thmQV_theoremV_paper`), Theorem W as stated (under
`BinetBound`), Proposition N and the asymptotic of B(S) (`propN`, `asymB_tendsto`, under
`PrimeNumberTheorem`), almost all centres and the density zero of the bad centres
(`almost_all_centres_W`, `bad_centres_density_zero`), the rigidity ±1 (`rigidity_minus`,
`rigidity_plus`, with Γ ≻ 0 and surjectivity assumed). The density theorem at one width is proved
without hypothesis (`rh_of_translates_density`). Several named hypotheses are now theorems in the
companion files: `BinetBound` (`ClauseC.binetBound`), `KroneckerTheorem`
(`ClassicalCounts.kronecker_theorem`), `thmA_SpectrumSymmetric` (`PresenceCount.spectrum_symmetric`),
`ThetaIncrement` for `t_G = 28` (`ThetaGap.thetaIncrement_rs`). The exact negative index is
`RigidityFull.neg_index_exact`. The window theorem (5.2.c) is the implication
`HandClauses.window_of_certificate`: certificate ⇒ `k_S(c) > 0` at the certified widths `[S*, S_top]`
(bounded above; the unbounded form was empty, `WindowAlign.window_at_H_unbounded_empty`).

Not formalised: the certified value S_W and the law of S*. The certified computations (385-wheel
certificate, window, K of the middle finger) enter only as explicit hypotheses.

The nontrivial zeros of `riemannZeta` are described by `Spectrum` (with multiplicities), with
`ρ = 1/2 + I·γ`; a zero lies on the critical line iff `(γ i).im = 0`. A zero of deviation `δ`
(`Re ρ = 1/2 + δ`) has `Im γ = -δ`; its partner `1 - ρ̄` has `Im γ = δ`.
-/

open Complex TopologicalSpace

noncomputable section

namespace Topimatic

variable {ι : Type*}

/-! # Framework -/

/-! ## The spectrum of ζ -/

/-- The nontrivial zeros of `riemannZeta`, counted with multiplicity. -/
structure Spectrum (ι : Type*) where
  γ : ι → ℂ
  zero : ∀ i, riemannZeta (1 / 2 + I * γ i) = 0
  strip : ∀ i, |(γ i).im| < 1 / 2
  complete : ∀ s : ℂ, riemannZeta s = 0 → 0 < s.re → s.re < 1 → ∃ i, s = 1 / 2 + I * γ i
  neg : ∀ i, ∃ j, γ j = -γ i
  conj : ∀ i, ∃ j, γ j = (starRingEnd ℂ) (γ i)
  density : ∀ ε > 0, Summable (fun i => Real.exp (-ε * (γ i).re ^ 2))
  /-- Multiplicities: each nontrivial zero `s` is represented by exactly as many
  indices as its order of vanishing. -/
  mult : ∀ s : ℂ, riemannZeta s = 0 → 0 < s.re → s.re < 1 →
    (Nat.card {i // 1 / 2 + I * γ i = s} : ℕ∞) = analyticOrderAt riemannZeta s

/-- Purity: all zeros on the critical line. -/
def Pure (γ : ι → ℂ) : Prop := ∀ i, (γ i).im = 0

lemma re_rho (z : ℂ) : (1 / 2 + I * z).re = 1 / 2 - z.im := by
  (simp [Complex.add_re, Complex.mul_re]; ring)

/-- The Riemann hypothesis (Mathlib's `RiemannHypothesis`) implies purity of the spectrum. -/
lemma pure_of_RH (Z : Spectrum ι) (h : RiemannHypothesis) : Pure Z.γ := by
  intro i
  have hb := abs_lt.mp (Z.strip i)
  have key := h (1 / 2 + I * Z.γ i) (Z.zero i) ?_ ?_
  · rw [re_rho] at key; linarith
  · rintro ⟨n, hn⟩
    have hr := congrArg Complex.re hn
    rw [re_rho] at hr
    simp at hr
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith [hb.1, hb.2]
  · intro h1
    have hr := congrArg Complex.re h1
    rw [re_rho] at hr
    simp at hr
    linarith [hb.1, hb.2]

/-- Converse: purity of the spectrum implies the Riemann hypothesis. Zeros with `Re s ≥ 1` are
excluded by `riemannZeta_ne_zero_of_one_le_re`; zeros with `Re s ≤ 0` other than the trivial ones
by the functional equation `riemannZeta_one_sub`; the others lie in the strip (`Z.complete`). -/
lemma RH_of_pure (Z : Spectrum ι) (h : Pure Z.γ) : RiemannHypothesis := by
  intro s hs htriv hs1
  rcases lt_or_ge 0 s.re with h0 | h0
  · rcases lt_or_ge s.re 1 with h1 | h1
    · obtain ⟨i, rfl⟩ := Z.complete s hs h0 h1
      rw [re_rho, h i]; norm_num
    · exact absurd hs (riemannZeta_ne_zero_of_one_le_re h1)
  · have hs0 : s ≠ 0 := by rintro rfl; rw [riemannZeta_zero] at hs; norm_num at hs
    set w : ℂ := 1 - s with hw
    have hwre : 1 ≤ w.re := by simp [hw]; linarith
    have hwn : ∀ n : ℕ, w ≠ -n := by
      intro n hn
      have := congrArg Complex.re hn
      simp at this; have : (0:ℝ) ≤ n := Nat.cast_nonneg n; linarith
    have hw1 : w ≠ 1 := by intro h1; apply hs0; linear_combination -h1 + hw
    have hfe := riemannZeta_one_sub hwn hw1
    have hsw : 1 - w = s := by rw [hw]; ring
    rw [hsw, hs] at hfe
    have h2 : (2 * (2 * (Real.pi : ℂ)) ^ (-w)) ≠ 0 := by
      refine mul_ne_zero two_ne_zero ?_
      rw [Ne, Complex.cpow_eq_zero_iff]; push Not
      intro h; exfalso; have := Real.pi_pos
      have : (2 * (Real.pi : ℂ)).re = 2 * Real.pi := by simp
      rw [h] at this; simp at this
    have hG : Complex.Gamma w ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
    have hZ : riemannZeta w ≠ 0 := riemannZeta_ne_zero_of_one_le_re hwre
    have hcos : Complex.cos (Real.pi * w / 2) = 0 := by
      by_contra hc
      exact (mul_ne_zero (mul_ne_zero (mul_ne_zero h2 hG) hc) hZ) hfe.symm
    obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp hcos
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hwk : w = 2 * k + 1 := by
      have := hk; field_simp at this; linear_combination this
    have hsk : s = -2 * (k : ℂ) := by linear_combination hw - hwk
    have hkre : (k : ℝ) ≥ 0 := by
      have := congrArg Complex.re hsk; simp at this; linarith
    have hk0 : k ≠ 0 := by rintro rfl; apply hs0; simpa using hsk
    exfalso; apply htriv
    have hk1 : (1 : ℤ) ≤ k := by
      have : (0:ℤ) ≤ k := by exact_mod_cast hkre
      omega
    refine ⟨(k - 1).toNat, ?_⟩
    have : (((k - 1).toNat : ℕ) : ℂ) = (k : ℂ) - 1 := by
      have e : (((k - 1).toNat : ℕ) : ℤ) = k - 1 := Int.toNat_of_nonneg (by omega)
      have := congrArg (fun z : ℤ => (z : ℂ)) e
      push_cast at this; exact this
    rw [this, hsk]; ring

open HurwitzZeta in
/-- The theta kernel is at least its constant term: `θ(x) = Σ_n e^{−πn²x} ≥ 1`. -/
lemma evenKernel_zero_ge_one {x : ℝ} (hx : 0 < x) : 1 ≤ evenKernel 0 x := by
  have h := hasSum_int_evenKernel 0 hx
  have := le_hasSum h 0 (fun n _ => (Real.exp_pos _).le)
  simpa using this

open HurwitzZeta in
/-- `θ(x) − 1 ≤ 3 e^{−πx}` for `x ≥ 1`. -/
lemma evenKernel_zero_sub_one_le {x : ℝ} (hx : 1 ≤ x) :
    evenKernel 0 x - 1 ≤ 3 * Real.exp (-Real.pi * x) := by
  have hx0 : 0 < x := by linarith
  set q := Real.exp (-Real.pi * x) with hqdef
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq8 : q ≤ 1 / 8 := by
    have h1 : q ≤ Real.exp (-3) := Real.exp_le_exp.mpr (by nlinarith [Real.pi_gt_three])
    have h2 : (8 : ℝ) ≤ Real.exp 3 := by
      have := Real.add_one_le_exp 1
      have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      have h5 : (2 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
      rw [h3]; norm_num at h5 ⊢; linarith
    have h4 : Real.exp (-3) ≤ 1 / 8 := by
      rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
      linarith
    linarith
  have hq1 : q < 1 := by linarith
  have hg : HasSum (fun n : ℤ => q ^ n.natAbs) ((1 - q)⁻¹ + q * (1 - q)⁻¹) := by
    have h1 : HasSum (fun n : ℕ => q ^ n) (1 - q)⁻¹ := hasSum_geometric_of_lt_one hq0 hq1
    have h2 : HasSum (fun n : ℕ => q ^ (n + 1)) (q * (1 - q)⁻¹) := by
      have := h1.mul_left q
      simpa [pow_succ, mul_comm] using this
    apply HasSum.of_nat_of_neg_add_one
    · simpa using h1
    · convert h2 using 2 with n
  have hle : ∀ n : ℤ, Real.exp (-Real.pi * ((n : ℝ) + 0) ^ 2 * x) ≤ q ^ n.natAbs := by
    intro n
    rw [hqdef, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hab : ((n.natAbs : ℕ) : ℝ) = |(n : ℝ)| := by simp [Nat.cast_natAbs, Int.cast_abs]
    have hsq : |(n : ℝ)| ≤ (n : ℝ) ^ 2 := by
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · have : (1 : ℝ) ≤ |(n : ℝ)| := by
          rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn
        nlinarith [sq_abs (n : ℝ)]
    rw [hab, add_zero]
    nlinarith [mul_le_mul_of_nonneg_left hsq (le_of_lt (mul_pos Real.pi_pos hx0))]
  have hK := hasSum_le hle (by simpa using hasSum_int_evenKernel 0 hx0) hg
  have h1q : 0 < 1 - q := by linarith
  have : (1 - q)⁻¹ + q * (1 - q)⁻¹ - 1 ≤ 3 * q := by
    have e : (1 - q)⁻¹ + q * (1 - q)⁻¹ = (1 + q) / (1 - q) := by field_simp
    rw [e, div_sub_one h1q.ne', div_le_iff₀ h1q]
    nlinarith
  linarith

open HurwitzZeta MeasureTheory in
/-- The entire part of the completed zeta function is small on `(0, 1)`:
`Re Λ₀(σ) ≤ 3`. Proof: its Mellin integrand is at most `6 e^{−t}` (theta bounds and the
functional equation of the kernel). -/
lemma completedRiemannZeta₀_re_le (σ : ℝ) (h0 : 0 < σ) (h1 : σ < 1) :
    (completedRiemannZeta₀ σ).re ≤ 3 := by
  set P := hurwitzEvenFEPair 0 with hP
  have hdef : completedRiemannZeta₀ σ = P.Λ₀ ((σ : ℂ) / 2) / 2 := rfl
  have hM : HasMellin P.f_modif ((σ : ℂ) / 2) (P.Λ₀ ((σ : ℂ) / 2)) :=
    P.toStrongFEPair.hasMellin _
  -- the integrand, real part
  have hpt : ∀ t ∈ Set.Ioi (0 : ℝ),
      RCLike.re ((t : ℂ) ^ ((σ : ℂ) / 2 - 1) • P.f_modif t) ≤ 6 * Real.exp (-t) := by
    intro t ht
    rw [Set.mem_Ioi] at ht
    have hcpow : (t : ℂ) ^ ((σ : ℂ) / 2 - 1) = ((t ^ (σ / 2 - 1) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow ht.le]; push_cast; ring_nf
    rw [hcpow, RCLike.re_to_complex, smul_eq_mul, Complex.re_ofReal_mul]
    have hexp_le : ∀ u : ℝ, 0 ≤ u → u ^ 2 * Real.exp (-(Real.pi * u)) ≤ 1 / 4 := by
      intro u hu
      have hq := Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ Real.pi * u)
      have hpi := Real.pi_gt_three
      have hπ2 : (9 : ℝ) ≤ Real.pi ^ 2 := by nlinarith
      have h9 : 9 * u ^ 2 ≤ Real.pi ^ 2 * u ^ 2 :=
        mul_le_mul_of_nonneg_right hπ2 (sq_nonneg u)
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      nlinarith [sq_nonneg u, Real.pi_pos]
    rcases lt_trichotomy t 1 with ht1 | rfl | ht1
    · -- `t ∈ (0, 1)`: functional equation of the kernel
      have hfm : (P.f_modif t).re = evenKernel 0 t - t ^ (-(1 / 2 : ℝ)) := by
        simp [hP, WeakFEPair.f_modif, hurwitzEvenFEPair, Set.indicator, ht, ht1,
          not_lt.mpr ht1.le]
      rw [hfm]
      have hfe : evenKernel 0 t = t ^ (-(1 / 2 : ℝ)) * evenKernel 0 (1 / t) := by
        rw [evenKernel_functional_equation, ← evenKernel_eq_cosKernel_of_zero,
          Real.rpow_neg ht.le, inv_eq_one_div]
      set u := 1 / t with hu
      have hu1 : 1 < u := by rw [hu, lt_div_iff₀ ht]; linarith
      have hK := evenKernel_zero_sub_one_le hu1.le
      have hK1 := evenKernel_zero_ge_one (by linarith : (0 : ℝ) < u)
      rw [hfe, ← mul_sub_one, ← mul_assoc, ← Real.rpow_add ht]
      -- `t^{σ/2 − 3/2} ≤ t^{−2} = u²`
      have hpow : t ^ (σ / 2 - 1 + -(1 / 2)) ≤ u ^ 2 := by
        have : t ^ (σ / 2 - 1 + -(1 / 2)) ≤ t ^ (-(2 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_ge ht ht1.le (by linarith)
        rw [Real.rpow_neg ht.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
          ← inv_pow, inv_eq_one_div] at this
        exact this
      have hpos : 0 ≤ t ^ (σ / 2 - 1 + -(1 / 2)) := by positivity
      have hstep : t ^ (σ / 2 - 1 + -(1 / 2)) * (evenKernel 0 u - 1)
          ≤ u ^ 2 * (3 * Real.exp (-Real.pi * u)) :=
        mul_le_mul hpow hK (by linarith) (by positivity)
      have hu2 := hexp_le u (by linarith)
      have hneg : Real.exp (-Real.pi * u) = Real.exp (-(Real.pi * u)) := by ring_nf
      have he : Real.exp (-1) ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by linarith)
      have he2 : (1 : ℝ) / 3 ≤ Real.exp (-1) := by
        rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (by norm_num) (Real.exp_pos _)]
        have := Real.exp_one_lt_d9; linarith
      rw [hneg] at hstep
      nlinarith
    · -- `t = 1`
      have hfm : (P.f_modif 1).re = 0 := by
        simp [hP, WeakFEPair.f_modif, hurwitzEvenFEPair, Set.indicator]
      rw [hfm, mul_zero]; positivity
    · -- `t > 1`
      have hfm : (P.f_modif t).re = evenKernel 0 t - 1 := by
        simp [hP, WeakFEPair.f_modif, hurwitzEvenFEPair, Set.indicator, ht1,
          not_lt.mpr ht1.le]
      rw [hfm]
      have hK := evenKernel_zero_sub_one_le ht1.le
      have hK1 := evenKernel_zero_ge_one ht
      have hpow : t ^ (σ / 2 - 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht1.le (by linarith)
      have h3 : Real.exp (-Real.pi * t) ≤ Real.exp (-t) :=
        Real.exp_le_exp.mpr (by nlinarith [Real.pi_gt_three])
      have hpos : 0 ≤ t ^ (σ / 2 - 1) := by positivity
      nlinarith
  -- integrate
  have hre : (P.Λ₀ ((σ : ℂ) / 2)).re
      = ∫ t in Set.Ioi (0 : ℝ), RCLike.re ((t : ℂ) ^ ((σ : ℂ) / 2 - 1) • P.f_modif t) := by
    rw [← hM.2, integral_re hM.1]
    rfl
  have hint : ∫ t in Set.Ioi (0 : ℝ), RCLike.re ((t : ℂ) ^ ((σ : ℂ) / 2 - 1) • P.f_modif t)
      ≤ ∫ t in Set.Ioi (0 : ℝ), 6 * Real.exp (-t) :=
    setIntegral_mono_on hM.1.re ((integrableOn_exp_neg_Ioi 0).const_mul 6) measurableSet_Ioi hpt
  rw [integral_const_mul, integral_exp_neg_Ioi, neg_zero, Real.exp_zero, mul_one] at hint
  rw [hdef, Complex.div_re]
  simp only [Complex.normSq_ofNat, Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_div,
    add_zero] at *
  rw [hre]
  have : (P.Λ₀ ((σ : ℂ) / 2)).re * 2 / 4 = (P.Λ₀ ((σ : ℂ) / 2)).re / 2 := by ring
  linarith

/-- ζ does not vanish on the real interval `(0, 1)`: there `Λ(σ) = Λ₀(σ) − 1/σ − 1/(1 − σ)` with
`Re Λ₀(σ) ≤ 3 < 4 ≤ 1/σ + 1/(1 − σ)`, so `Λ(σ) < 0`, and `ζ = Λ/Γ_ℝ` with `Γ_ℝ(σ) ≠ 0`. -/
lemma zeta_ne_zero_real (σ : ℝ) (h0 : 0 < σ) (h1 : σ < 1) : riemannZeta (σ : ℂ) ≠ 0 := by
  have hs : (σ : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  rw [riemannZeta_def_of_ne_zero hs]
  refine div_ne_zero ?_ (Gammaℝ_ne_zero_of_re_pos (by simpa using h0))
  rw [completedRiemannZeta_eq]
  intro h
  have hre := congrArg Complex.re h
  have hb := completedRiemannZeta₀_re_le σ h0 h1
  have e1 : ((1 : ℂ) / σ).re = 1 / σ := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
  have e2 : ((1 : ℂ) / (1 - σ)).re = 1 / (1 - σ) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_div, Complex.ofReal_re]
  rw [Complex.sub_re, Complex.sub_re, e1, e2, Complex.zero_re] at hre
  have h4 : 4 ≤ 1 / σ + 1 / (1 - σ) := by
    rw [div_add_div _ _ h0.ne' (by linarith), le_div_iff₀ (by nlinarith)]
    nlinarith [sq_nonneg (2 * σ - 1)]
  linarith

/-! ## Translates, wheels, combinations, form, smoothed density -/

/-- The translate's profile: Gaussian of width `S` (paper: `g_S(z) = e^{-z²/2S²}`). -/
def g (S : ℝ) (z : ℂ) : ℂ := Complex.exp (-(z ^ 2) / (2 * (S : ℂ) ^ 2))

/-- The even wheel `F_{S,c} = g_S(· - c) + g_S(· + c)` (Gaussian wheel; not the prime wheel). -/
def F (S c : ℝ) (z : ℂ) : ℂ := g S (z - c) + g S (z + c)

/-- Finite real combination of even wheels. -/
def comb (S : ℝ) (cs : Finset ℝ) (a : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∑ c ∈ cs, (a c : ℂ) * F S c z

/-- A finite real combination of translates `g S (z - c)` of one Gaussian: the terms. -/
def transl (S : ℝ) (cs : Finset ℝ) (a : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∑ c ∈ cs, (a c : ℂ) * g S (z - c)

/-- Two-Gaussian detection family (Theorem T). -/
def D (S γ₀ η : ℝ) (z : ℂ) : ℂ := F S (γ₀ + η) z - F S (γ₀ - η) z

/-- The form `Q_S(G) = Σ_ρ G(γ_ρ)²` (Weil's quadratic functional restricted to the family). -/
def Q (γ : ι → ℂ) (G : ℂ → ℂ) : ℝ := ∑' i, (G (γ i) ^ 2).re

/-- The contribution of the zero `i` to the smoothed density of one translate. -/
def kterm (γ : ι → ℂ) (S c : ℝ) (i : ι) : ℝ :=
  (Complex.exp (-((γ i - c) ^ 2) / (S : ℂ) ^ 2)).re

/-- The smoothed density of one translate, `k_S(c) = Σ_ρ Re exp(−(γ_ρ − c)²/S²)`. -/
def k (γ : ι → ℂ) (S c : ℝ) : ℝ := ∑' i, (Complex.exp (-((γ i - c) ^ 2) / (S : ℂ) ^ 2)).re

lemma k_eq_tsum_kterm (γ : ι → ℂ) (S c : ℝ) : k γ S c = ∑' i, kterm γ S c i := rfl

/-- Splitting the smoothed density into a finite set of zeros and the rest. -/
lemma k_split (γ : ι → ℂ) (S c : ℝ) (s : Finset ι) (hs : Summable (kterm γ S c)) :
    k γ S c = ∑ i ∈ s, kterm γ S c i + ∑' i : ↑((s : Set ι)ᶜ), kterm γ S c i := by
  rw [k_eq_tsum_kterm]
  exact (hs.sum_add_tsum_compl).symm

/-- Gaussian decay of the zeros: `Σ_ρ exp(−(x_ρ − c)² u)` converges for every `u > 0`
(from the field `density`). -/
lemma summable_gauss (Z : Spectrum ι) (u c : ℝ) (hu : 0 < u) :
    Summable (fun i => Real.exp (-(((Z.γ i).re - c) ^ 2) * u)) := by
  have hs := (Z.density (u / 2) (by positivity)).mul_left (Real.exp (c ^ 2 * u))
  refine hs.of_nonneg_of_le (fun i => (Real.exp_pos _).le) fun i => ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  nlinarith [mul_nonneg hu.le (sq_nonneg ((Z.γ i).re - 2 * c))]

/-- On the strip, a translate is bounded by a real Gaussian in the height. -/
lemma norm_g_sub_le (S p : ℝ) (hS : S ≠ 0) (z : ℂ) (hz : |z.im| < 1 / 2) :
    ‖g S (z - p)‖ ≤ Real.exp (1 / (8 * S ^ 2)) * Real.exp (-((z.re - p) ^ 2) * (1 / (2 * S ^ 2))) := by
  have hS2 : 0 < S ^ 2 := by positivity
  have e : -((z - p) ^ 2) / (2 * (S : ℂ) ^ 2) = ((-(1 / (2 * S ^ 2)) : ℝ) : ℂ) * (z - p) ^ 2 := by
    push_cast; ring
  rw [g, Complex.norm_exp, e, Complex.re_ofReal_mul, ← Real.exp_add, Real.exp_le_exp]
  have hre : ((z - p) ^ 2).re = (z.re - p) ^ 2 - z.im ^ 2 := by
    simp [sq, Complex.mul_re]
  rw [hre]
  have h1 := abs_lt.mp hz
  have him : 4 * z.im ^ 2 ≤ 1 := by nlinarith
  have e2 : -(1 / (2 * S ^ 2)) * ((z.re - p) ^ 2 - z.im ^ 2)
      = -((z.re - p) ^ 2) * (1 / (2 * S ^ 2)) + (4 * z.im ^ 2) * (1 / (8 * S ^ 2)) := by
    field_simp; ring
  rw [e2]
  have : (4 * z.im ^ 2) * (1 / (8 * S ^ 2)) ≤ 1 / (8 * S ^ 2) :=
    mul_le_of_le_one_left (by positivity) him
  linarith

/-- The smoothed density is a genuine sum (not the value 0 that Lean assigns to divergent series). -/
lemma summable_Q (Z : Spectrum ι) (S : ℝ) (hS : 0 < S) (cs : Finset ℝ) (a : ℝ → ℝ) :
    Summable (fun i => ((comb S cs a (Z.γ i)) ^ 2).re) := by
  set E := Real.exp (1 / (8 * S ^ 2)) with hE
  set u := 1 / (2 * S ^ 2) with hu_def
  have hu : 0 < u := by positivity
  have hg : ∀ (p : ℝ) i, ‖g S (Z.γ i - p)‖ ≤ E * Real.exp (-(((Z.γ i).re - p) ^ 2) * u) :=
    fun p i => norm_g_sub_le S p hS.ne' (Z.γ i) (Z.strip i)
  have hg1 : ∀ (p : ℝ) i, ‖g S (Z.γ i - p)‖ ≤ E := fun p i =>
    (hg p i).trans (mul_le_of_le_one_right (Real.exp_pos _).le
      (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ((Z.γ i).re - p)])))
  have hF : ∀ c i, F S c (Z.γ i) = g S (Z.γ i - c) + g S (Z.γ i - ((-c : ℝ) : ℂ)) :=
    fun c i => by unfold F; push_cast; ring_nf
  have hsq : ∀ i, (comb S cs a (Z.γ i)) ^ 2
      = ∑ c ∈ cs, ∑ d ∈ cs, ((a c : ℂ) * F S c (Z.γ i)) * ((a d : ℂ) * F S d (Z.γ i)) :=
    fun i => by rw [comb, sq, Finset.sum_mul_sum]
  simp_rw [hsq, Complex.re_sum]
  refine summable_sum fun c _ => summable_sum fun d _ => ?_
  refine Summable.of_norm_bounded
    ((((summable_gauss Z u c hu).mul_left E).add
      ((summable_gauss Z u (-c) hu).mul_left E)).mul_left (|a c| * |a d| * (2 * E))) ?_
  intro i
  have hc' : ‖F S c (Z.γ i)‖ ≤ E * Real.exp (-(((Z.γ i).re - c) ^ 2) * u)
      + E * Real.exp (-(((Z.γ i).re - -c) ^ 2) * u) := by
    rw [hF]; exact (norm_add_le _ _).trans (add_le_add (hg c i) (hg (-c) i))
  have hd' : ‖F S d (Z.γ i)‖ ≤ 2 * E := by
    rw [hF]; exact (norm_add_le _ _).trans (by linarith [hg1 d i, hg1 (-d) i])
  have key := mul_le_mul hc' hd' (norm_nonneg _) (by positivity)
  rw [Real.norm_eq_abs]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs]
  calc |a c| * ‖F S c (Z.γ i)‖ * (|a d| * ‖F S d (Z.γ i)‖)
      = |a c| * |a d| * (‖F S c (Z.γ i)‖ * ‖F S d (Z.γ i)‖) := by ring
    _ ≤ |a c| * |a d| * ((E * Real.exp (-(((Z.γ i).re - c) ^ 2) * u)
          + E * Real.exp (-(((Z.γ i).re - -c) ^ 2) * u)) * (2 * E)) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = _ := by ring

/-! ## Reality lemmas -/

lemma g_ofReal (S x : ℝ) :
    g S (x : ℂ) = ((Real.exp (-(x ^ 2) / (2 * S ^ 2)) : ℝ) : ℂ) := by
  rw [Complex.ofReal_exp]
  simp [g]

lemma F_ofReal (S c x : ℝ) :
    F S c (x : ℂ) = ((Real.exp (-((x - c) ^ 2) / (2 * S ^ 2))
        + Real.exp (-((x + c) ^ 2) / (2 * S ^ 2)) : ℝ) : ℂ) := by
  have h1 := g_ofReal S (x - c)
  have h2 := g_ofReal S (x + c)
  push_cast at h1 h2 ⊢
  simp only [F, h1, h2]

lemma comb_ofReal (S : ℝ) (cs : Finset ℝ) (a : ℝ → ℝ) (x : ℝ) :
    comb S cs a (x : ℂ) = ((∑ c ∈ cs, a c * (Real.exp (-((x - c) ^ 2) / (2 * S ^ 2))
        + Real.exp (-((x + c) ^ 2) / (2 * S ^ 2))) : ℝ) : ℂ) := by
  simp only [comb, F_ofReal, Complex.ofReal_sum, Complex.ofReal_mul]

/-! # Presence -/

/-! ## Generative Sieve Theorem

Run through the integers from `2`. A point that no cusp of the prime wheels already born
reaches gives birth to the prime wheel of circumference `n` (a cycloid of radius `n/2π`, arch
`8R = 4n/π`), whose cusps fall on the multiples of `n`. Classical: the incremental sieve of
Eratosthenes. No list of primes and no zero is given as input. -/

/-- `born n`: the integer `n ≥ 2` is reached by no cusp of a wheel born before it. -/
def born (n : ℕ) : Prop :=
  2 ≤ n ∧ ∀ m (_ : m < n), 2 ≤ m → born m → ¬ m ∣ n
termination_by n
decreasing_by omega

/-- **Generative Sieve Theorem.** The birth points are exactly the primes. -/
theorem born_iff_prime (n : ℕ) : born n ↔ n.Prime := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [born]
    constructor
    · rintro ⟨h2, hno⟩
      by_contra hnp
      have hlt : n.minFac < n := (Nat.not_prime_iff_minFac_lt h2).mp hnp
      have hmp : n.minFac.Prime := Nat.minFac_prime (by omega)
      exact hno n.minFac hlt hmp.two_le ((ih _ hlt).mpr hmp) (Nat.minFac_dvd n)
    · intro hp
      refine ⟨hp.two_le, fun m hm h2 hb hdvd => ?_⟩
      have hmp : m.Prime := (ih m hm).mp hb
      have := (Nat.prime_dvd_prime_iff_eq hmp hp).mp hdvd
      omega

/-! ## Lemma A.1 (local estimate behind Theorem A) -/

/-- Lattice trace: contribution of a point `z` for the centres `a + h ℤ`. -/
def latticeTrace (S a h : ℝ) (z : ℂ) : ℂ :=
  ∑' n : ℤ, Complex.exp (-((z - (a + n * h)) ^ 2) / (S : ℂ) ^ 2)

/-- The dual terms of the lattice trace, after Poisson (Jacobi): for `|k| ≥ 1`,
`|e^{−4π²k² − 4πikw/S}| ≤ e^{−4π² + 2π/S} e^{−2(|k| − 1)}` on the strip, for `S ≥ 1/2`. -/
lemma presence_dual_le (S : ℝ) (hS : 1 / 2 ≤ S) (w : ℂ) (hw : |w.im| < 1 / 2) (k : ℤ)
    (hk : k ≠ 0) :
    ‖Complex.exp (-(4 * (Real.pi : ℂ) ^ 2) * (k : ℂ) ^ 2
        - 4 * (Real.pi : ℂ) * I * k * w / (S : ℂ))‖
      ≤ Real.exp (-4 * Real.pi ^ 2 + 2 * Real.pi / S) * Real.exp (-2) ^ (k.natAbs - 1) := by
  have hSpos : 0 < S := by linarith
  rw [Complex.norm_exp, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
  have hre : (-(4 * (Real.pi : ℂ) ^ 2) * (k : ℂ) ^ 2
      - 4 * (Real.pi : ℂ) * I * k * w / (S : ℂ)).re
      = -4 * Real.pi ^ 2 * k ^ 2 + 4 * Real.pi * k * w.im / S := by
    have e : -(4 * (Real.pi : ℂ) ^ 2) * (k : ℂ) ^ 2 - 4 * (Real.pi : ℂ) * I * k * w / (S : ℂ)
        = ((-4 * Real.pi ^ 2 * k ^ 2 : ℝ) : ℂ) + ((-(4 * Real.pi * k / S)) : ℝ) * (I * w) := by
      push_cast; ring
    rw [e, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul]
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub]
    ring
  rw [hre]
  set m : ℝ := (k.natAbs : ℝ) with hm
  have habs : m = |(k : ℝ)| := by
    simp only [hm, Nat.cast_natAbs, Int.cast_abs]
  have hm1 : 1 ≤ m := by
    simp only [hm]; exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hk)
  have hk2 : (k : ℝ) ^ 2 = m ^ 2 := by
    rw [habs, sq_abs]
  have hkw : 4 * Real.pi * k * w.im / S ≤ 2 * Real.pi * m / S := by
    rw [div_le_div_iff_of_pos_right hSpos]
    have h1 : k * w.im ≤ m * (1 / 2) := by
      have : |(k : ℝ) * w.im| ≤ m * (1 / 2) := by
        rw [abs_mul]
        rw [← habs]
        exact mul_le_mul_of_nonneg_left hw.le (by linarith)
      exact (le_abs_self _).trans this
    nlinarith [Real.pi_pos]
  have hcast : (((k.natAbs - 1 : ℕ) : ℝ)) = m - 1 := by
    simp only [hm]; rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hcast, hk2]
  have hpi3 := Real.pi_gt_three
  have hpi4 := Real.pi_lt_d2
  have hinvS : 1 / S ≤ 2 := by rw [div_le_iff₀ hSpos]; linarith
  have h2piS : 2 * Real.pi * m / S - 2 * Real.pi / S = 2 * Real.pi * (m - 1) * (1 / S) := by
    field_simp
  -- `(m − 1)(4π²(m + 1) − 2π/S − 2) ≥ 0`
  have key : 0 ≤ (m - 1) * (4 * Real.pi ^ 2 * (m + 1) - 2 * Real.pi * (1 / S) - 2) := by
    apply mul_nonneg (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hinvS (by positivity : (0:ℝ) ≤ 2 * Real.pi)]
  nlinarith [key, h2piS, hkw]

/-- **Presence (Lemma A.1, local estimate).** For the lattice of step `S/2`, every point of the
strip counts `2√π`, up to `6√π·exp(-4π² + 2π/S)`. The global counting of Theorem A follows
from it and is not formalised. Proof: Jacobi's transformation `Complex.tsum_exp_neg_quadratic`
(Poisson summation for the Gaussian), then a geometric bound on the dual terms `k ≠ 0`. -/
theorem presence (S a : ℝ) (hS : 1 / 2 ≤ S) (z : ℂ) (hz : |z.im| < 1 / 2) :
    ‖latticeTrace S a (S / 2) z - (S * Real.sqrt Real.pi / (S / 2) : ℝ)‖
      ≤ (S * Real.sqrt Real.pi / (S / 2)) * 3 * Real.exp (-4 * Real.pi ^ 2 + 2 * Real.pi / S) := by
  have hSpos : 0 < S := by linarith
  have hS' : (S : ℂ) ≠ 0 := by exact_mod_cast hSpos.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hsq : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hconst : S * Real.sqrt Real.pi / (S / 2) = 2 * Real.sqrt Real.pi := by
    field_simp
  rw [hconst]
  set w : ℂ := z - a with hw
  have hwim : |w.im| < 1 / 2 := by simpa [hw] using hz
  set A : ℂ := ((1 / (4 * Real.pi) : ℝ) : ℂ) with hA
  set B : ℂ := w / (2 * (Real.pi : ℂ) * S) with hB
  have hApos : 0 < A.re := by rw [hA, Complex.ofReal_re]; positivity
  -- the lattice trace as a theta series
  have hterm : ∀ n : ℤ, Complex.exp (-((z - (a + n * (S / 2 : ℝ))) ^ 2) / (S : ℂ) ^ 2)
      = Complex.exp (-(w ^ 2) / (S : ℂ) ^ 2)
        * Complex.exp (-(Real.pi : ℂ) * A * (n : ℂ) ^ 2 + 2 * (Real.pi : ℂ) * B * n) := by
    intro n
    rw [← Complex.exp_add]
    congr 1
    rw [hA, hB, hw]
    push_cast
    field_simp
    ring
  have hlat : latticeTrace S a (S / 2) z
      = Complex.exp (-(w ^ 2) / (S : ℂ) ^ 2)
        * (1 / A ^ (1 / 2 : ℂ) * ∑' k : ℤ, Complex.exp (-(Real.pi : ℂ) / A * (k + I * B) ^ 2)) := by
    unfold latticeTrace
    simp_rw [hterm]
    rw [tsum_mul_left, Complex.tsum_exp_neg_quadratic hApos B]
  -- the constant `1/A^{1/2} = 2√π`
  have hAhalf : 1 / A ^ (1 / 2 : ℂ) = ((2 * Real.sqrt Real.pi : ℝ) : ℂ) := by
    have h1 : A ^ (1 / 2 : ℂ) = ((1 / (2 * Real.sqrt Real.pi) : ℝ) : ℂ) := by
      rw [hA, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow]
      congr 1
      rw [show 1 / (4 * Real.pi) = (1 / (2 * Real.sqrt Real.pi)) ^ 2 by
        rw [div_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le]; ring]
      exact Real.sqrt_sq (by positivity)
    rw [h1]; push_cast; field_simp
  -- the dual terms
  set E : ℤ → ℂ := fun k => Complex.exp (-(4 * (Real.pi : ℂ) ^ 2) * (k : ℂ) ^ 2
      - 4 * (Real.pi : ℂ) * I * k * w / (S : ℂ)) with hE
  have hdual : ∀ k : ℤ, Complex.exp (-(w ^ 2) / (S : ℂ) ^ 2)
      * Complex.exp (-(Real.pi : ℂ) / A * (k + I * B) ^ 2) = E k := by
    intro k
    simp only [hE]
    rw [← Complex.exp_add]
    congr 1
    have hIB : ((k : ℂ) + I * B) ^ 2 = (k : ℂ) ^ 2 + 2 * I * k * B - B ^ 2 := by
      linear_combination B ^ 2 * Complex.I_sq
    rw [hIB, hA, hB]
    push_cast
    field_simp
    ring
  have hlat' : latticeTrace S a (S / 2) z
      = ((2 * Real.sqrt Real.pi : ℝ) : ℂ) * ∑' k : ℤ, E k := by
    rw [hlat, hAhalf, mul_left_comm, ← tsum_mul_left]
    congr 1
    simp_rw [hdual]
  -- split off `k = 0`
  set r : ℝ := Real.exp (-2) with hr
  set e₁ : ℝ := Real.exp (-4 * Real.pi ^ 2 + 2 * Real.pi / S) with he₁
  set b : ℤ → ℝ := fun k => if k = 0 then 0 else e₁ * r ^ (k.natAbs - 1) with hb
  set Fk : ℤ → ℂ := fun k => if k = 0 then 0 else E k with hFk
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := by rw [hr]; exact Real.exp_lt_one_iff.mpr (by norm_num)
  have hgeo : HasSum (fun n : ℕ => e₁ * r ^ n) (e₁ * (1 - r)⁻¹) :=
    (hasSum_geometric_of_lt_one hr0 hr1).mul_left e₁
  have hbsum : HasSum b (e₁ * (1 - r)⁻¹ + e₁ * (1 - r)⁻¹) := by
    apply HasSum.of_nat_of_neg_add_one
    · have := (hasSum_nat_add_iff (f := fun n : ℕ => b n) 1).mp (by
        convert hgeo using 1)
      simpa [hb] using this
    · convert hgeo using 1
  have hFb : ∀ k, ‖Fk k‖ ≤ b k := by
    intro k
    simp only [hFk, hb]
    split_ifs with hk
    · simp
    · exact presence_dual_le S hS w hwim k hk
  have hFsum : Summable Fk := Summable.of_norm_bounded hbsum.summable hFb
  have hE0 : E 0 = 1 := by simp [hE]
  have hEF : ∀ k, E k = Fk k + (if k = 0 then 1 else 0) := by
    intro k
    simp only [hFk]
    split_ifs with hk
    · rw [hk, hE0]; ring
    · ring
  have htsumE : ∑' k : ℤ, E k = ∑' k : ℤ, Fk k + 1 := by
    simp_rw [hEF]
    rw [Summable.tsum_add hFsum (summable_of_ne_finset_zero (s := {0}) (fun k hk => by
      simp only [Finset.mem_singleton] at hk; simp [hk])), tsum_ite_eq]
  rw [hlat', htsumE, mul_add, mul_one, add_sub_cancel_right, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hnorm := tsum_of_norm_bounded hbsum hFb
  have hr3 : r ≤ 1 / 3 := by
    rw [hr, Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
    have := Real.add_one_le_exp 2
    linarith
  have hsum3 : e₁ * (1 - r)⁻¹ + e₁ * (1 - r)⁻¹ ≤ 3 * e₁ := by
    have he : 0 < e₁ := Real.exp_pos _
    have h1r : 0 < 1 - r := by linarith
    rw [← two_mul, ← mul_assoc, mul_comm 2 e₁, mul_assoc, ← div_eq_mul_inv]
    rw [mul_comm 3 e₁]
    apply mul_le_mul_of_nonneg_left _ he.le
    rw [div_le_iff₀ h1r]
    linarith
  calc 2 * Real.sqrt Real.pi * ‖∑' k : ℤ, Fk k‖
      ≤ 2 * Real.sqrt Real.pi * (e₁ * (1 - r)⁻¹ + e₁ * (1 - r)⁻¹) :=
        mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ ≤ 2 * Real.sqrt Real.pi * (3 * e₁) := mul_le_mul_of_nonneg_left hsum3 (by positivity)
    _ = 2 * Real.sqrt Real.pi * 3 * e₁ := by ring

/-! ## Theorem M (mirror form) -/

/-- **Theorem M (mirror form).** Index the zeros by a finite set `κ`, let `m` send a zero to
its conjugate, and let `v i = G(γ i)` with `G` real on `ℝ`, so that `v (m i) = conj (v i)`.
Then the smoothed density `Σ v i ²` is the pairing of `v` with its mirror image `M v`. -/
theorem mirror_form {κ : Type*} [Fintype κ] (m : κ → κ) (v : κ → ℂ)
    (hv : ∀ i, v (m i) = star (v i)) :
    ∑ i, v i * v i = ∑ i, v i * star (v (m i)) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hv, star_star]

/-- **Theorem M, pure case.** When every value is real, the smoothed density is a sum of squares. -/
theorem mirror_nonneg {κ : Type*} [Fintype κ] (v : κ → ℂ)
    (hv : ∀ i, v i = star (v i)) :
    0 ≤ (∑ i, v i * v i).re := by
  rw [Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  have him : (v i).im = 0 := by
    have h := congrArg Complex.im (hv i)
    simp only [Complex.star_def, Complex.conj_im] at h
    linarith
  rw [Complex.mul_re, him]
  nlinarith [mul_self_nonneg (v i).re]

/-! ## Polarisation -/

/-- **Polarisation.** The smoothed density `⟨x, Mx⟩` is the joint part minus the exclusive part:
`⟨x, y⟩ = ¼‖x + y‖² − ¼‖x − y‖²`. -/
theorem polarisation {κ : Type*} [Fintype κ] (x y : κ → ℝ) :
    ∑ i, x i * y i = (∑ i, (x i + y i) ^ 2) / 4 - (∑ i, (x i - y i) ^ 2) / 4 := by
  rw [div_sub_div_same, ← Finset.sum_sub_distrib, Finset.sum_div]
  congr 1; ext i; ring

/-! ## Theorem B (barrier): covering is not filling -/

/-- Band-limited test function (Paley–Wiener). -/
def PW (φ : ℝ → ℂ) (z : ℂ) : ℂ := ∫ ξ, φ ξ * Complex.exp (I * z * ξ)

/-- Covering: periodisation of a test function over a lattice of step `a`. -/
def covering (h : ℂ → ℂ) (a : ℝ) (z : ℂ) : ℂ := ∑' n : ℤ, h (z - n * a)

open MeasureTheory in
open scoped FourierTransform in
/-- `|𝓕 g (w)| ≤ ∫ |g|`. -/
lemma norm_fourier_le_L1 (g : ℝ → ℂ) (w : ℝ) : ‖𝓕 g w‖ ≤ ∫ v, ‖g v‖ := by
  rw [Real.fourier_real_eq]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  congr 1; funext v; exact Circle.norm_smul _ _

open MeasureTheory in
open scoped FourierTransform in
/-- Decay of the Fourier transform of a `C²` function with compact support:
`(1 + w²) |𝓕 ψ (w)| ≤ K`. -/
lemma fourier_decay_C2 (ψ : ℝ → ℂ) (hψ : ContDiff ℝ 2 ψ) (hs : HasCompactSupport ψ) :
    ∃ K, ∀ w : ℝ, (1 + w ^ 2) * ‖𝓕 ψ w‖ ≤ K := by
  have hcs : ∀ n : ℕ, HasCompactSupport (iteratedDeriv n ψ) := by
    intro n
    refine (hs.iteratedFDeriv (𝕜 := ℝ) n).mono' fun v hv => ?_
    apply subset_tsupport
    intro h
    apply hv
    rw [iteratedDeriv_eq_iteratedFDeriv, h]
    rfl
  have hint : ∀ n : ℕ, n ≤ (2 : ℕ∞) → Integrable (iteratedDeriv n ψ) := by
    intro n hn
    exact (hψ.continuous_iteratedDeriv n (by exact_mod_cast hn)).integrable_of_hasCompactSupport
      (hcs n)
  have hF2 := Real.fourier_iteratedDeriv (N := 2) (n := 2) hψ hint le_rfl
  set K₁ := ∫ v, ‖ψ v‖
  set K₂ := ∫ v, ‖iteratedDeriv 2 ψ v‖
  refine ⟨K₁ + K₂ / (4 * Real.pi ^ 2), fun w => ?_⟩
  have h1 := norm_fourier_le_L1 ψ w
  have h2 := norm_fourier_le_L1 (iteratedDeriv 2 ψ) w
  rw [hF2] at h2
  simp only at h2
  rw [norm_smul, norm_pow, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos, mul_one] at h2
  have hpi : 0 < 4 * Real.pi ^ 2 := by positivity
  have e : (2 * Real.pi * |w|) ^ 2 = 4 * Real.pi ^ 2 * w ^ 2 := by rw [mul_pow, sq_abs]; ring
  rw [e] at h2
  have h3 : w ^ 2 * ‖𝓕 ψ w‖ ≤ K₂ / (4 * Real.pi ^ 2) := by
    rw [le_div_iff₀ hpi]; nlinarith
  nlinarith

open MeasureTheory Filter in
open scoped FourierTransform in
/-- **Theorem B (barrier).** If the spectrum of the test function lies in `[-Ω, Ω]` and
`a·Ω < 2π`, the covering is constant on all of `ℂ`, equal to `(2π/a)·φ(0)`. Proof: Poisson
summation for `t ↦ PW φ (z − t a)`, whose Fourier transform is `(2π/a)·ψ(−2πk/a)·e^{…}` with
`ψ(ξ) = φ(ξ) e^{−ξ Im z}` (Fourier inversion); only the mode `k = 0` survives. -/
theorem barrier (φ : ℝ → ℂ) (Ω a : ℝ) (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ)
    (hΩ : tsupport φ ⊆ Set.Icc (-Ω) Ω) (ha : 0 < a) (hNy : a * Ω < 2 * Real.pi) (z : ℂ) :
    covering (PW φ) a z = ((2 * Real.pi / a : ℝ) : ℂ) * φ 0 := by
  set x := z.re
  set y := z.im
  set ψ : ℝ → ℂ := fun ξ => φ ξ * Complex.exp (-(y : ℂ) * ξ) with hψdef
  have hψc : ContDiff ℝ 2 ψ := hφ.mul (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp
  have hψs : HasCompactSupport ψ := hc.mul_right
  have hψ0 : ∀ ξ, ξ ∉ Set.Icc (-Ω) Ω → ψ ξ = 0 := fun ξ h => by
    simp only [hψdef, image_eq_zero_of_notMem_tsupport (fun h' => h (hΩ h')), zero_mul]
  have hψcont : Continuous ψ := hψc.continuous
  have hψint : Integrable ψ := hψcont.integrable_of_hasCompactSupport hψs
  obtain ⟨K, hK⟩ := fourier_decay_C2 ψ hψc hψs
  have hK0 : 0 ≤ K := le_trans (by positivity) (hK 0)
  have hFcont : Continuous (𝓕 ψ) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hψint
  have hFint : Integrable (𝓕 ψ) := by
    have hi := (integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) (r := 2) (by simp)).const_mul K
    refine hi.mono' hFcont.aestronglyMeasurable (Eventually.of_forall fun w => ?_)
    have hw : (0 : ℝ) < 1 + w ^ 2 := by positivity
    rw [Real.norm_eq_abs, show ((1 + |w| ^ 2) ^ (-(2 : ℝ) / 2)) = (1 + w ^ 2)⁻¹ by
      rw [sq_abs, show -(2 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one]]
    rw [← div_eq_mul_inv, le_div_iff₀ hw, mul_comm]
    exact hK w
  -- Fourier inversion: `𝓕 (𝓕 ψ) v = ψ (−v)`
  have hinv : ∀ v, 𝓕 (𝓕 ψ) v = ψ (-v) := by
    intro v
    have := congrFun (hψcont.fourierInv_fourier_eq hψint hFint) (-v)
    rw [Real.fourierInv_eq_fourier_neg, neg_neg] at this
    exact this
  -- the covering as a lattice sum of `f`
  set α := a / (2 * Real.pi) with hα
  set β := -x / (2 * Real.pi) with hβ
  have hαpos : 0 < α := div_pos ha (by positivity)
  set f : ℝ → ℂ := fun t => 𝓕 ψ (α * t + β) with hfdef
  have hPW : ∀ n : ℤ, PW φ (z - n * a) = f n := by
    intro n
    simp only [PW, hfdef]
    rw [Real.fourier_real_eq_integral_exp_smul]
    congr 1; funext ξ
    simp only [hψdef, smul_eq_mul]
    have hz : z = (x : ℂ) + (y : ℂ) * I := (Complex.re_add_im z).symm
    have hr : (-2 * Real.pi * ξ * (α * n + β)) = ξ * (x - a * n) := by
      rw [hα, hβ]; field_simp; ring
    have e : Complex.exp (I * (z - n * a) * ξ)
        = Complex.exp (((-2 * Real.pi * ξ * (α * n + β) : ℝ) : ℂ) * I)
          * Complex.exp (-(y : ℂ) * ξ) := by
      rw [← Complex.exp_add, hr]
      congr 1
      rw [hz]
      push_cast
      linear_combination ((y : ℂ) * ξ) * Complex.I_sq
    rw [e]
    ring
  -- decay of `f`
  set R := max (2 * |β| / α) 1 with hRdef
  have hR : ∀ t : ℝ, R ≤ |t| → ‖f t‖ ≤ 4 * K / α ^ 2 * ‖|t| ^ (-(2 : ℝ))‖ := by
    intro t ht
    have ht1 : 1 ≤ |t| := le_trans (le_max_right _ _) ht
    have htβ : 2 * |β| / α ≤ |t| := le_trans (le_max_left _ _) ht
    have hb : α * |t| / 2 ≤ |α * t + β| := by
      have h1 : 2 * |β| ≤ α * |t| := by
        have := mul_le_mul_of_nonneg_left htβ hαpos.le
        rwa [mul_div_cancel₀ _ hαpos.ne'] at this
      have h2 : |α * t| - |β| ≤ |α * t + β| := by
        have := abs_sub_abs_le_abs_sub (α * t) (-β)
        rwa [abs_neg, sub_neg_eq_add] at this
      rw [abs_mul, abs_of_pos hαpos] at h2
      linarith
    have hsq : α ^ 2 * t ^ 2 / 4 ≤ (α * t + β) ^ 2 := by
      have h3 := pow_le_pow_left₀ (by positivity) hb 2
      rw [sq_abs, div_pow, mul_pow, sq_abs] at h3
      linarith
    have h0 : 0 < t ^ 2 := by
      have : 1 ≤ t ^ 2 := by nlinarith [sq_abs t]
      linarith
    have hr : ‖|t| ^ (-(2 : ℝ))‖ = (t ^ 2)⁻¹ := by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.rpow_neg (abs_nonneg t),
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
    have h6 : (1 + (α * t + β) ^ 2) * ‖𝓕 ψ (α * t + β)‖ ≤ K := hK _
    have h7 : α ^ 2 * t ^ 2 / 4 * ‖𝓕 ψ (α * t + β)‖ ≤ K := by
      nlinarith [norm_nonneg (𝓕 ψ (α * t + β))]
    have : ‖f t‖ = ‖𝓕 ψ (α * t + β)‖ := rfl
    have hα2 : 0 < α ^ 2 := by positivity
    have ht0 : t ≠ 0 := by rintro rfl; simp at h0
    rw [this, hr]
    calc ‖𝓕 ψ (α * t + β)‖ = (α ^ 2 * t ^ 2 * ‖𝓕 ψ (α * t + β)‖) / (α ^ 2 * t ^ 2) := by
          field_simp
      _ ≤ (4 * K) / (α ^ 2 * t ^ 2) :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ = 4 * K / α ^ 2 * (t ^ 2)⁻¹ := by field_simp
  have hfO : f =O[cocompact ℝ] (|·| ^ (-(2 : ℝ))) := by
    refine Asymptotics.IsBigO.of_bound (4 * K / α ^ 2) ?_
    rw [cocompact_eq_atBot_atTop, Filter.eventually_sup]
    constructor
    · filter_upwards [Filter.eventually_le_atBot (-R)] with t ht
      exact hR t (by rw [abs_of_neg (by linarith [le_max_right (2 * |β| / α) 1])]; linarith)
    · filter_upwards [Filter.eventually_ge_atTop R] with t ht
      exact hR t (by rw [abs_of_pos (by linarith [le_max_right (2 * |β| / α) 1])]; exact ht)
  have hfc : Continuous f := hFcont.comp (by fun_prop)
  -- the Fourier transform of `f`
  have hFf : ∀ w : ℝ, 𝓕 f w = ((|α⁻¹| : ℝ) : ℂ)
      * Complex.exp (((2 * Real.pi * (β / α) * w : ℝ) : ℂ) * I) * ψ (-(w / α)) := by
    intro w
    set G : ℝ → ℂ := fun u => Complex.exp (((-2 * Real.pi * ((u - β) / α) * w : ℝ) : ℂ) * I)
      * 𝓕 ψ u with hG
    have h1 : 𝓕 f w = ∫ v : ℝ, G (α * v + β) := by
      rw [Real.fourier_real_eq_integral_exp_smul]
      congr 1; funext v
      simp only [hG, hfdef, smul_eq_mul]
      congr 4
      field_simp
      ring
    have h2 : ∫ v : ℝ, G (α * v + β) = ((|α⁻¹| : ℝ) : ℂ) * ∫ u : ℝ, G u := by
      have := Measure.integral_comp_mul_left (fun u => G (u + β)) α
      simp only at this
      rw [this, integral_add_right_eq_self (fun u => G u) β]
      exact RCLike.real_smul_eq_coe_mul _ _
    have h3 : ∫ u : ℝ, G u = Complex.exp (((2 * Real.pi * (β / α) * w : ℝ) : ℂ) * I)
        * 𝓕 (𝓕 ψ) (w / α) := by
      rw [Real.fourier_real_eq_integral_exp_smul, ← smul_eq_mul (a := Complex.exp _),
        ← MeasureTheory.integral_smul]
      congr 1; funext u
      simp only [hG, smul_eq_mul]
      rw [← mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      field_simp
      ring
    rw [h1, h2, h3, hinv]
    ring
  have hFf0 : ∀ k : ℤ, k ≠ 0 → 𝓕 f k = 0 := by
    intro k hk
    rw [hFf, hψ0 _ (fun h => ?_), mul_zero]
    obtain ⟨h1, h2⟩ := h
    have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk
    have habs : |-((k : ℝ) / α)| = 2 * Real.pi * |(k : ℝ)| / a := by
      rw [abs_neg, abs_div, abs_of_pos hαpos, hα]; field_simp
    have hle : |-((k : ℝ) / α)| ≤ Ω := abs_le.mpr ⟨h1, h2⟩
    rw [habs] at hle
    have : 2 * Real.pi ≤ a * Ω := by
      rw [div_le_iff₀ ha] at hle; nlinarith [Real.pi_pos]
    linarith
  have hsum : Summable fun n : ℤ => 𝓕 f n :=
    summable_of_ne_finset_zero (s := {0}) fun k hk => hFf0 k (by simpa using hk)
  have hP := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable hfc (by norm_num : (1 : ℝ) < 2)
    hfO hsum 0
  have hcov : covering (PW φ) a z = ∑' n : ℤ, f n := by
    unfold covering
    congr 1; funext n; exact hPW n
  rw [hcov]
  simp only [zero_add] at hP
  rw [hP, tsum_eq_single 0 (fun k hk => by rw [hFf0 k hk, zero_mul])]
  rw [hFf, show ((((0 : ℤ) : ℝ)) / α) = 0 by simp]
  simp only [Int.cast_zero, mul_zero, zero_mul, Complex.ofReal_zero, Complex.exp_zero, neg_zero,
    mul_one, fourier_zero]
  simp only [hψdef, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, hα]
  congr 1
  rw [inv_div, abs_of_pos (by positivity)]

/-- **Blindness.** Two configurations with the same cardinality have the same covering. -/
theorem barrier_blind (φ : ℝ → ℂ) (Ω a : ℝ) (hφ : ContDiff ℝ 2 φ)
    (hc : HasCompactSupport φ) (hΩ : tsupport φ ⊆ Set.Icc (-Ω) Ω) (ha : 0 < a)
    (hNy : a * Ω < 2 * Real.pi) (A B : Finset ℂ) (hAB : A.card = B.card) :
    ∑ z ∈ A, covering (PW φ) a z = ∑ z ∈ B, covering (PW φ) a z := by
  simp only [barrier φ Ω a hφ hc hΩ ha hNy, Finset.sum_const, hAB]

/-! # Convergence -/

lemma exponent_sub (S η y : ℝ) (hS : S ≠ 0) :
    -(((y : ℂ) * I - η) ^ 2) / (2 * (S : ℂ) ^ 2)
      = (((y ^ 2 - η ^ 2) / (2 * S ^ 2) : ℝ) : ℂ) + ((η * y / S ^ 2 : ℝ) : ℂ) * I := by
  have hS' : (S : ℂ) ≠ 0 := by exact_mod_cast hS
  have hsq : ((y : ℂ) * I - η) ^ 2 = -(y : ℂ) ^ 2 - 2 * y * η * I + (η : ℂ) ^ 2 := by
    linear_combination (y : ℂ) ^ 2 * Complex.I_sq
  rw [hsq]
  push_cast
  field_simp
  ring

lemma exponent_add (S η y : ℝ) (hS : S ≠ 0) :
    -(((y : ℂ) * I + η) ^ 2) / (2 * (S : ℂ) ^ 2)
      = (((y ^ 2 - η ^ 2) / (2 * S ^ 2) : ℝ) : ℂ) - ((η * y / S ^ 2 : ℝ) : ℂ) * I := by
  have hS' : (S : ℂ) ≠ 0 := by exact_mod_cast hS
  have hsq : ((y : ℂ) * I + η) ^ 2 = -(y : ℂ) ^ 2 + 2 * y * η * I + (η : ℂ) ^ 2 := by
    linear_combination (y : ℂ) ^ 2 * Complex.I_sq
  rw [hsq]
  push_cast
  field_simp
  ring

/-- Detection kernel: the difference of two symmetric Gaussians is purely imaginary on the
vertical line. -/
lemma detection_kernel (S η y : ℝ) (hS : S ≠ 0) :
    g S ((y : ℂ) * I - η) - g S ((y : ℂ) * I + η)
      = 2 * I * ((Real.exp ((y ^ 2 - η ^ 2) / (2 * S ^ 2)) : ℝ) : ℂ)
          * Complex.sin ((η * y / S ^ 2 : ℝ) : ℂ) := by
  unfold g
  rw [exponent_sub S η y hS, exponent_add S η y hS]
  set A : ℂ := (((y ^ 2 - η ^ 2) / (2 * S ^ 2) : ℝ) : ℂ) with hA
  set B : ℂ := ((η * y / S ^ 2 : ℝ) : ℂ) with hB
  have h1 : Complex.exp (A + B * I) = Complex.exp A * (Complex.cos B + Complex.sin B * I) := by
    rw [Complex.exp_add, Complex.exp_mul_I]
  have h2 : Complex.exp (A - B * I) = Complex.exp A * (Complex.cos B - Complex.sin B * I) := by
    rw [sub_eq_add_neg, Complex.exp_add, ← neg_mul, Complex.exp_mul_I,
      Complex.cos_neg, Complex.sin_neg]
    ring
  rw [h1, h2, Complex.ofReal_exp, ← hA]
  ring

/- `convergence` (Theorem T (ii)) is proved below, after the asymptotics of the smoothed density
(section "Theorem T (ii): the two-wheel witness"). -/

/-! ## Lemma (products): the descent `S ↦ S/√n` -/

/-- Square of a translate: `g_S(z − c)² = exp(−(z − c)²/S²)`. -/
lemma g_sq (S c : ℝ) (z : ℂ) :
    g S (z - c) ^ 2 = Complex.exp (-((z - c) ^ 2) / (S : ℂ) ^ 2) := by
  rw [g, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- **Lemma (products); Implication I, algebraic part.** The `n`-th power of a translate of
width `S` is the translate of width `S/√n` at the same centre. -/
theorem g_pow (S c : ℝ) (n : ℕ) (hn : 0 < n) (hS : S ≠ 0) (z : ℂ) :
    g S (z - c) ^ n = g (S / Real.sqrt n) (z - c) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsq : ((Real.sqrt n : ℝ) : ℂ) ^ 2 = (n : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hn'.le, Complex.ofReal_natCast]
  have hS' : (S : ℂ) ≠ 0 := by exact_mod_cast hS
  have hn'' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold g
  rw [← Complex.exp_nat_mul]
  congr 1
  rw [Complex.ofReal_div, div_pow, hsq]
  field_simp

/-- **Product lemma.** `g_S(z − a)·g_S(z − b) = e^{−(a−b)²/4S²}·exp(−(z − (a+b)/2)²/S²)`. -/
theorem product_lemma (S a b : ℝ) (hS : S ≠ 0) (z : ℂ) :
    g S (z - a) * g S (z - b)
      = Complex.exp (-(((a : ℂ) - b) ^ 2) / (4 * (S : ℂ) ^ 2))
        * Complex.exp (-((z - ((a + b) / 2 : ℝ)) ^ 2) / (S : ℂ) ^ 2) := by
  have hS' : (S : ℂ) ≠ 0 := by exact_mod_cast hS
  simp only [g, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  ring

/-! ## Theorem R (one translate suffices) and the quarter-turn witness -/

/-- The smoothed density of one translate is the form of that translate. -/
lemma k_eq_Q (γ : ι → ℂ) (S c : ℝ) : k γ S c = Q γ (fun z => g S (z - c)) := by
  simp only [k, Q, g_sq]

/-- **Contribution of one zero.** For `γ = x + iδ`,
`Re exp(−(γ − c)²/S²) = exp((δ² − (x−c)²)/S²) · cos(2(x−c)δ/S²)`. -/
theorem zero_term (S c x δ : ℝ) (hS : S ≠ 0) :
    (Complex.exp (-(((x : ℂ) + δ * I - c) ^ 2) / (S : ℂ) ^ 2)).re
      = Real.exp ((δ ^ 2 - (x - c) ^ 2) / S ^ 2) * Real.cos (-(2 * (x - c) * δ) / S ^ 2) := by
  rw [Complex.exp_re]
  have hw : -(((x : ℂ) + δ * I - c) ^ 2) / (S : ℂ) ^ 2
      = (((δ ^ 2 - (x - c) ^ 2) / S ^ 2 : ℝ) : ℂ) + ((-(2 * (x - c) * δ) / S ^ 2 : ℝ) : ℂ) * I := by
    have hS' : (S : ℂ) ≠ 0 := by exact_mod_cast hS
    push_cast
    field_simp
    ring_nf
    simp [Complex.I_sq]
  rw [hw]
  have hre : ((((δ ^ 2 - (x - c) ^ 2) / S ^ 2 : ℝ) : ℂ)
        + ((-(2 * (x - c) * δ) / S ^ 2 : ℝ) : ℂ) * I).re
      = (δ ^ 2 - (x - c) ^ 2) / S ^ 2 := by
    rw [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  have him : ((((δ ^ 2 - (x - c) ^ 2) / S ^ 2 : ℝ) : ℂ)
        + ((-(2 * (x - c) * δ) / S ^ 2 : ℝ) : ℂ) * I).im
      = -(2 * (x - c) * δ) / S ^ 2 := by
    rw [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  rw [hre, him]

/-- **Corollary R.1 (quarter-turn witness).** At the centre `c = x + t` and the width
`s² = 2tδ/π`, the zero `x + iδ` contributes exactly `−exp((δ² − t²)/s²)`: the phase
`θ = tδ/s²` is a quarter turn, `cos 2θ = −1`. (Lean name: `half_turn`.) -/
theorem half_turn (x t δ s : ℝ) (hs : s ≠ 0) (hst : s ^ 2 = 2 * t * δ / Real.pi) (ht : 0 < t)
    (hδ : 0 < δ) :
    (Complex.exp (-(((x : ℂ) + δ * I - (x + t : ℝ)) ^ 2) / (s : ℂ) ^ 2)).re
      = -Real.exp ((δ ^ 2 - t ^ 2) / s ^ 2) := by
  rw [zero_term s (x + t) x δ hs]
  have harg : -(2 * (x - (x + t)) * δ) / s ^ 2 = Real.pi := by
    rw [hst]
    have : (2 * t * δ) ≠ 0 := by positivity
    field_simp
    ring
  have hsq : (x - (x + t)) ^ 2 = t ^ 2 := by ring
  rw [harg, hsq, Real.cos_pi]
  ring

/-- **The quarter-turn witness on a pair (Theorem T, Hand Theorem).** For the pair `x ± iδ`
(a zero of deviation `δ` and its partner `1 − ρ̄`), at the centre `c = x − t` and the width
`S² = 2tδ/π`, the pair contributes exactly `−2·exp((δ² − t²)/S²)`. -/
theorem quarter_turn_pair (x t δ S : ℝ) (hS : S ≠ 0) (hst : S ^ 2 = 2 * t * δ / Real.pi)
    (ht : 0 < t) (hδ : 0 < δ) :
    (Complex.exp (-(((x : ℂ) + (δ : ℂ) * I - ((x - t : ℝ) : ℂ)) ^ 2) / (S : ℂ) ^ 2)).re
      + (Complex.exp (-(((x : ℂ) + ((-δ : ℝ) : ℂ) * I - ((x - t : ℝ) : ℂ)) ^ 2) / (S : ℂ) ^ 2)).re
      = -2 * Real.exp ((δ ^ 2 - t ^ 2) / S ^ 2) := by
  rw [zero_term S (x - t) x δ hS, zero_term S (x - t) x (-δ) hS]
  have h0 : 2 * t * δ ≠ 0 := by positivity
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h1 : -(2 * (x - (x - t)) * δ) / S ^ 2 = -Real.pi := by
    rw [hst]; field_simp; ring
  have h2 : -(2 * (x - (x - t)) * (-δ)) / S ^ 2 = Real.pi := by
    rw [hst]; field_simp; ring
  have h3 : (δ ^ 2 - (x - (x - t)) ^ 2) / S ^ 2 = (δ ^ 2 - t ^ 2) / S ^ 2 := by ring
  have h4 : ((-δ) ^ 2 - (x - (x - t)) ^ 2) / S ^ 2 = (δ ^ 2 - t ^ 2) / S ^ 2 := by ring
  rw [h1, h2, h3, h4, Real.cos_neg, Real.cos_pi]
  ring

/-- **The pair at phase 0 (middle finger).** At the centre `c = x` of the pair `x ± iδ`, the
pair contributes exactly `2·exp(δ²/S²)`. -/
theorem middle_pair (x δ S : ℝ) (hS : S ≠ 0) :
    (Complex.exp (-(((x : ℂ) + (δ : ℂ) * I - (x : ℂ)) ^ 2) / (S : ℂ) ^ 2)).re
      + (Complex.exp (-(((x : ℂ) + ((-δ : ℝ) : ℂ) * I - (x : ℂ)) ^ 2) / (S : ℂ) ^ 2)).re
      = 2 * Real.exp (δ ^ 2 / S ^ 2) := by
  rw [zero_term S x x δ hS, zero_term S x x (-δ) hS]
  have e1 : (δ ^ 2 - (x - x) ^ 2) / S ^ 2 = δ ^ 2 / S ^ 2 := by ring
  have e2 : -(2 * (x - x) * δ) / S ^ 2 = 0 := by ring
  have e3 : ((-δ) ^ 2 - (x - x) ^ 2) / S ^ 2 = δ ^ 2 / S ^ 2 := by ring
  have e4 : -(2 * (x - x) * (-δ)) / S ^ 2 = 0 := by ring
  rw [e1, e2, e3, e4, Real.cos_zero]
  ring

/-- Under purity, every single-translate smoothed density is nonnegative (forward direction of
Theorem R). -/
theorem k_nonneg_of_pure (γ : ι → ℂ) (h : Pure γ) (S c : ℝ) : 0 ≤ k γ S c := by
  apply tsum_nonneg
  intro i
  have hγ : γ i = ((γ i).re : ℂ) := by
    apply Complex.ext <;> simp [h i]
  rw [hγ]
  have : -((((γ i).re : ℂ) - c) ^ 2) / (S : ℂ) ^ 2 = ((-(((γ i).re - c) ^ 2) / S ^ 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [this, ← Complex.ofReal_exp, Complex.ofReal_re]
  exact (Real.exp_pos _).le

/-! ## Asymptotics of the smoothed density -/

/-- Exponent of the zero `i` at the centre `c`: `δ² − (x − c)²`. -/
def ex (γ : ι → ℂ) (c : ℝ) (i : ι) : ℝ := (γ i).im ^ 2 - ((γ i).re - c) ^ 2

lemma kterm_eq (γ : ι → ℂ) (S c : ℝ) (hS : S ≠ 0) (i : ι) :
    kterm γ S c i
      = Real.exp (ex γ c i / S ^ 2) * Real.cos (2 * ((γ i).re - c) * (γ i).im / S ^ 2) := by
  have h := zero_term S c (γ i).re (γ i).im hS
  rw [Complex.re_add_im (γ i)] at h
  unfold kterm ex
  rw [h, neg_div, Real.cos_neg]

lemma finite_re_le (Z : Spectrum ι) (R : ℝ) : {i | |(Z.γ i).re| ≤ R}.Finite := by
  have ht := (Z.density 1 one_pos).tendsto_cofinite_zero
  have hev : ∀ᶠ i in Filter.cofinite,
      Real.exp (-1 * (Z.γ i).re ^ 2) < Real.exp (-1 * R ^ 2) :=
    ht.eventually (gt_mem_nhds (Real.exp_pos _))
  rw [Filter.eventually_cofinite] at hev
  refine hev.subset fun i hi => ?_
  simp only [Set.mem_setOf_eq, not_lt, Real.exp_le_exp] at hi ⊢
  have h2 := pow_le_pow_left₀ (abs_nonneg _) hi 2
  rw [sq_abs] at h2
  linarith

lemma countable_index (Z : Spectrum ι) : Countable ι := by
  have : (Set.univ : Set ι) = ⋃ n : ℕ, {i | |(Z.γ i).re| ≤ n} := by
    ext i
    simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_setOf_eq, true_iff]
    exact exists_nat_ge _
  rw [← Set.countable_univ_iff, this]
  exact Set.countable_iUnion fun n => (finite_re_le Z n).countable

/-- Only finitely many zeros have a positive exponent at a given centre. -/
lemma finite_ex_pos (Z : Spectrum ι) (c : ℝ) : {i | 0 < ex Z.γ c i}.Finite := by
  refine (finite_re_le Z (|c| + 1)).subset fun i hi => ?_
  simp only [Set.mem_setOf_eq, ex] at hi ⊢
  have h1 := abs_lt.mp (Z.strip i)
  have h3 : ((Z.γ i).re - c) ^ 2 < 1 := by nlinarith
  have h2 : |(Z.γ i).re - c| < 1 := (sq_lt_one_iff_abs_lt_one _).mp h3
  have := abs_sub_abs_le_abs_sub (Z.γ i).re c
  linarith

/-- A generic centre: no zero above it, and two zeros at different heights never have the same
exponent. The exceptional centres are countable. -/
lemma exists_generic (Z : Spectrum ι) (a b : ℝ) (hab : a < b) :
    ∃ c ∈ Set.Ioo a b, c ≠ 0 ∧ (∀ i, (Z.γ i).re ≠ c) ∧
      ∀ i j, (Z.γ i).re ≠ (Z.γ j).re → ex Z.γ c i ≠ ex Z.γ c j := by
  haveI := countable_index Z
  set tie : ι × ι → ℝ := fun p =>
    ((Z.γ p.2).im ^ 2 - (Z.γ p.2).re ^ 2 - (Z.γ p.1).im ^ 2 + (Z.γ p.1).re ^ 2)
      / (2 * ((Z.γ p.1).re - (Z.γ p.2).re)) with htie
  set B : Set ℝ := ({0} ∪ Set.range (fun i => (Z.γ i).re)) ∪ Set.range tie with hBdef
  have hB : B.Countable :=
    ((Set.countable_singleton 0).union (Set.countable_range _)).union (Set.countable_range _)
  have hne : (Set.Ioo a b \ B).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty, Set.diff_eq_empty] at h
    have h1 := MeasureTheory.measure_mono (μ := MeasureTheory.volume) h
    rw [hB.measure_zero, Real.volume_Ioo] at h1
    simp at h1
    linarith
  obtain ⟨c, hc, hcB⟩ := hne
  refine ⟨c, hc, ?_, ?_, ?_⟩
  · intro h
    exact hcB (Or.inl (Or.inl (Set.mem_singleton_iff.mpr h)))
  · intro i h
    exact hcB (Or.inl (Or.inr ⟨i, h⟩))
  · intro i j hij h
    apply hcB
    refine Or.inr ⟨(i, j), ?_⟩
    have hd : (Z.γ i).re - (Z.γ j).re ≠ 0 := sub_ne_zero.mpr hij
    simp only [htie]
    unfold ex at h
    rw [div_eq_iff (mul_ne_zero two_ne_zero hd)]
    ring_nf at h ⊢
    linarith

/-- At a centre where some zero has a positive exponent, the largest exponent is attained. -/
lemma exists_max (Z : Spectrum ι) (c : ℝ) (i₀ : ι) (h₀ : 0 < ex Z.γ c i₀) :
    ∃ m, 0 < ex Z.γ c m ∧ ∀ i, ex Z.γ c i ≤ ex Z.γ c m := by
  obtain ⟨m, hm, hmax⟩ :=
    (finite_ex_pos Z c).toFinset.exists_max_image (ex Z.γ c) ⟨i₀, by simpa using h₀⟩
  refine ⟨m, by simpa using hm, fun i => ?_⟩
  by_cases hi : 0 < ex Z.γ c i
  · exact hmax i (by simpa using hi)
  · push Not at hi
    have : 0 < ex Z.γ c m := by simpa using hm
    linarith

lemma cos_odd_pi (n : ℕ) : Real.cos ((2 * n + 1) * Real.pi) = -1 := by
  have h := Real.cos_nat_mul_pi (2 * n + 1)
  push_cast at h
  rw [h]
  exact Odd.neg_one_pow ⟨n, rfl⟩

/-- **Dominant term (core of Theorem R).** If on an interval of centres some zero `i₀` keeps a
positive exponent `δ₀² − (x₀ − c)² > 0`, there is a centre `c` of that interval and a width `S`
with `k_S(c) < 0`. Proof: take `c` generic, let `M > 0` be the largest exponent, attained by `m`,
`φ = 2(x_m − c)δ_m ≠ 0` and `u_n = (2n+1)π/|φ|`; then `e^{−M u_n} k_{1/√u_n}(c)` tends (Tannery)
to `−#{i : ex i = M} < 0`. -/
theorem exists_k_neg (Z : Spectrum ι) (a b : ℝ) (hab : a < b) (i₀ : ι)
    (h₀ : ∀ c ∈ Set.Ioo a b, ((Z.γ i₀).re - c) ^ 2 < (Z.γ i₀).im ^ 2) :
    ∃ c ∈ Set.Ioo a b, ∃ S > 0, k Z.γ S c < 0 := by
  classical
  obtain ⟨c, hc, -, hxc, hgen⟩ := exists_generic Z a b hab
  have hpos : 0 < ex Z.γ c i₀ := by unfold ex; linarith [h₀ c hc]
  obtain ⟨m, hm, hmax⟩ := exists_max Z c i₀ hpos
  set M := ex Z.γ c m with hM
  set φ := 2 * ((Z.γ m).re - c) * (Z.γ m).im with hφdef
  have hy : (Z.γ m).im ≠ 0 := by
    intro h
    simp only [hM, ex, h] at hm
    nlinarith [sq_nonneg ((Z.γ m).re - c)]
  have hφ : φ ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero (sub_ne_zero.mpr (hxc m))) hy
  have hφa : 0 < |φ| := abs_pos.mpr hφ
  set u₀ := Real.pi / |φ| with hu₀
  have hu₀pos : 0 < u₀ := div_pos Real.pi_pos hφa
  set u : ℕ → ℝ := fun n => (2 * n + 1) * u₀ with hudef
  have hu_ge : ∀ n, u₀ ≤ u n := fun n => by
    simp only [hudef]
    nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hupos : ∀ n, 0 < u n := fun n => lt_of_lt_of_le hu₀pos (hu_ge n)
  have hutop : Filter.Tendsto u Filter.atTop Filter.atTop := by
    have h1 : Filter.Tendsto (fun n : ℕ => 2 * (n : ℝ) + 1) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right _ _
        (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)
    exact h1.atTop_mul_const hu₀pos
  have hcos : ∀ n, Real.cos (φ * u n) = -1 := by
    intro n
    rcases abs_cases φ with ⟨h, -⟩ | ⟨h, -⟩
    · have e : φ * u n = (2 * n + 1) * Real.pi := by
        simp only [hudef, hu₀]; rw [h]; field_simp
      rw [e, cos_odd_pi]
    · have e : φ * u n = -((2 * n + 1) * Real.pi) := by
        simp only [hudef, hu₀]; rw [h]; field_simp
      rw [e, Real.cos_neg, cos_odd_pi]
  -- zeros with the largest exponent share the phase
  have hJ : ∀ i, ex Z.γ c i = M → ∀ n,
      Real.cos (2 * ((Z.γ i).re - c) * (Z.γ i).im * u n) = -1 := by
    intro i hi n
    have hx : (Z.γ i).re = (Z.γ m).re := by
      by_contra hne; exact hgen i m hne hi
    have hy2 : (Z.γ i).im ^ 2 = (Z.γ m).im ^ 2 := by
      have := hi; simp only [hM, ex, hx] at this; linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy2 with h | h
    · rw [hx, h, ← hcos n]
    · have e : 2 * ((Z.γ m).re - c) * -(Z.γ m).im * u n = -(φ * u n) := by
        rw [hφdef]; ring
      rw [hx, h, e, Real.cos_neg, hcos n]
  -- the normalised terms
  set S : ℕ → ℝ := fun n => (Real.sqrt (u n))⁻¹ with hSdef
  have hSpos : ∀ n, 0 < S n := fun n => inv_pos.mpr (Real.sqrt_pos.mpr (hupos n))
  have hdiv : ∀ n (X : ℝ), X / S n ^ 2 = X * u n := by
    intro n X
    simp only [hSdef]
    rw [inv_pow, Real.sq_sqrt (hupos n).le, div_inv_eq_mul]
  set f : ℕ → ι → ℝ := fun n i => Real.exp (-M * u n) * kterm Z.γ (S n) c i with hfdef
  have hf : ∀ n i, f n i = Real.exp ((ex Z.γ c i - M) * u n)
      * Real.cos (2 * ((Z.γ i).re - c) * (Z.γ i).im * u n) := by
    intro n i
    simp only [hfdef]
    rw [kterm_eq _ _ _ (hSpos n).ne', hdiv, hdiv, ← mul_assoc, ← Real.exp_add]
    congr 2; ring
  set g : ι → ℝ := fun i => if ex Z.γ c i = M then -1 else 0 with hgdef
  have hlim : ∀ i, Filter.Tendsto (fun n => f n i) Filter.atTop (nhds (g i)) := by
    intro i
    by_cases hi : ex Z.γ c i = M
    · have : (fun n => f n i) = fun _ => (-1 : ℝ) := by
        funext n; rw [hf, hJ i hi n, hi, sub_self, zero_mul, Real.exp_zero]; ring
      rw [this]; simp only [hgdef, if_pos hi]; exact tendsto_const_nhds
    · simp only [hgdef, if_neg hi]
      have hlt : ex Z.γ c i - M < 0 := sub_neg.mpr (lt_of_le_of_ne (hmax i) hi)
      apply squeeze_zero_norm (a := fun n => Real.exp ((ex Z.γ c i - M) * u n))
      · intro n
        rw [hf, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
      · exact Real.tendsto_exp_atBot.comp (hutop.const_mul_atTop_of_neg hlt)
  have hbound : ∀ n i,
      ‖f n i‖ ≤ Real.exp (u₀ / 4) * Real.exp (-(((Z.γ i).re - c) ^ 2) * u₀) := by
    intro n i
    rw [hf, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
    have hc1 := Real.abs_cos_le_one (2 * ((Z.γ i).re - c) * (Z.γ i).im * u n)
    have he : Real.exp ((ex Z.γ c i - M) * u n)
        ≤ Real.exp (u₀ / 4 + -(((Z.γ i).re - c) ^ 2) * u₀) := by
      rw [Real.exp_le_exp]
      have h1 := abs_lt.mp (Z.strip i)
      have hle : ex Z.γ c i - M ≤ 0 := sub_nonpos.mpr (hmax i)
      have h2 : (ex Z.γ c i - M) * u n ≤ (ex Z.γ c i - M) * u₀ :=
        mul_le_mul_of_nonpos_left (hu_ge n) hle
      have h3 : ex Z.γ c i - M ≤ 1 / 4 - ((Z.γ i).re - c) ^ 2 := by
        unfold ex; nlinarith
      nlinarith
    calc Real.exp ((ex Z.γ c i - M) * u n) * |Real.cos _|
        ≤ Real.exp ((ex Z.γ c i - M) * u n) := mul_le_of_le_one_right (Real.exp_pos _).le hc1
      _ ≤ _ := he
  have hT := tendsto_tsum_of_dominated_convergence
    ((summable_gauss Z u₀ c hu₀pos).mul_left (Real.exp (u₀ / 4)))
    hlim (Filter.Eventually.of_forall (hbound ·))
  -- the limit is `−#J < 0`
  have hTfin := finite_ex_pos Z c
  have hmem : m ∈ hTfin.toFinset := by simpa using hm
  have hgsum : ∑' i, g i < 0 := by
    rw [tsum_eq_sum (s := hTfin.toFinset) (fun i hi => by
      simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq] at hi
      simp only [hgdef]
      rw [if_neg]; intro h; rw [h] at hi; exact hi hm)]
    have hle : ∀ i, g i ≤ 0 := fun i => by
      simp only [hgdef]; split_ifs <;> norm_num
    have hgm : g m = -1 := by simp only [hgdef]; exact if_pos hM.symm
    calc ∑ i ∈ hTfin.toFinset, g i = g m + ∑ i ∈ hTfin.toFinset.erase m, g i :=
          (Finset.add_sum_erase _ _ hmem).symm
      _ ≤ g m + 0 := by
          linarith [Finset.sum_nonpos (s := hTfin.toFinset.erase m) fun i _ => hle i]
      _ < 0 := by rw [hgm]; norm_num
  obtain ⟨n, hn⟩ := (hT.eventually (gt_mem_nhds hgsum)).exists
  refine ⟨c, hc, S n, hSpos n, ?_⟩
  have e : ∑' i, f n i = Real.exp (-M * u n) * k Z.γ (S n) c := by
    simp only [hfdef]; rw [tsum_mul_left, k_eq_tsum_kterm]
  have hn' : Real.exp (-M * u n) * k Z.γ (S n) c < 0 := by rw [← e]; exact hn
  by_contra h
  push Not at h
  nlinarith [mul_nonneg (Real.exp_pos (-M * u n)).le h]

/-- **Theorem R (one translate suffices).** -/
theorem pure_of_k_nonneg (Z : Spectrum ι)
    (hpos : ∀ S : ℝ, 0 < S → ∀ c : ℝ, 0 ≤ k Z.γ S c) : Pure Z.γ := by
  intro i₀
  by_contra hy
  have hya : 0 < |(Z.γ i₀).im| := abs_pos.mpr hy
  obtain ⟨c, -, S, hS, hk⟩ := exists_k_neg Z (Z.γ i₀).re ((Z.γ i₀).re + |(Z.γ i₀).im|)
    (by linarith) i₀ (fun c hc => by
      obtain ⟨h1, h2⟩ := hc
      have : ((Z.γ i₀).re - c) ^ 2 < |(Z.γ i₀).im| ^ 2 := by nlinarith
      rwa [sq_abs] at this)
  exact absurd (hpos S hS c) (not_le.mpr hk)

/-! ## The same asymptotics for one even wheel -/

lemma exp_cos_le {E M u u₀ θ : ℝ} (hEM : E ≤ M) (hu : u₀ ≤ u) :
    |Real.exp ((E - M) * u) * Real.cos θ| ≤ Real.exp ((E - M) * u₀) := by
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  calc Real.exp ((E - M) * u) * |Real.cos θ| ≤ Real.exp ((E - M) * u) :=
        mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one θ)
    _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hu (sub_nonpos.mpr hEM))

lemma exp_le_gauss {E M d u₀ : ℝ} (hu₀ : 0 < u₀) (h : E - M ≤ 1 / 4 - d ^ 2) :
    Real.exp ((E - M) * u₀) ≤ Real.exp (u₀ / 4) * Real.exp (-(d ^ 2) * u₀) := by
  rw [← Real.exp_add, Real.exp_le_exp]
  nlinarith

lemma tendsto_dom {E M : ℝ} (hEM : E ≤ M) {u : ℕ → ℝ}
    (hu : Filter.Tendsto u Filter.atTop Filter.atTop) {θ : ℕ → ℝ}
    (hθ : E = M → ∀ n, Real.cos (θ n) = -1) :
    Filter.Tendsto (fun n => Real.exp ((E - M) * u n) * Real.cos (θ n)) Filter.atTop
      (nhds (if E = M then -1 else 0)) := by
  by_cases h : E = M
  · rw [if_pos h]
    have : (fun n => Real.exp ((E - M) * u n) * Real.cos (θ n)) = fun _ => (-1 : ℝ) := by
      funext n; rw [hθ h n, h, sub_self, zero_mul, Real.exp_zero]; ring
    rw [this]; exact tendsto_const_nhds
  · rw [if_neg h]
    apply squeeze_zero_norm (a := fun n => Real.exp ((E - M) * u n))
    · intro n
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
    · exact Real.tendsto_exp_atBot.comp (hu.const_mul_atTop_of_neg (sub_neg.mpr (lt_of_le_of_ne hEM h)))

lemma abs_add3_le (x y w : ℝ) : |x + y + 2 * w| ≤ |x| + |y| + 2 * |w| := by
  have h1 := abs_add_le (x + y) (2 * w)
  have h2 := abs_add_le x y
  rw [abs_mul, abs_two] at h1
  linarith

/-- The square of an even wheel: two translates of width `S/√2`-type plus a cross term at the
centre `0` (product lemma). -/
lemma F_sq (S c : ℝ) (hS : S ≠ 0) (z : ℂ) :
    F S c z ^ 2 = Complex.exp (-((z - c) ^ 2) / (S : ℂ) ^ 2)
      + Complex.exp (-((z - ((-c : ℝ) : ℂ)) ^ 2) / (S : ℂ) ^ 2)
      + 2 * ((Real.exp (-(c ^ 2) / S ^ 2) : ℝ) : ℂ)
        * Complex.exp (-((z - ((0 : ℝ) : ℂ)) ^ 2) / (S : ℂ) ^ 2) := by
  have hS' : (S : ℂ) ≠ 0 := by exact_mod_cast hS
  have hF : F S c z = g S (z - c) + g S (z - ((-c : ℝ) : ℂ)) := by
    unfold F; push_cast; ring_nf
  have hX : Complex.exp (-(((c : ℂ) - ((-c : ℝ) : ℂ)) ^ 2) / (4 * (S : ℂ) ^ 2))
      = ((Real.exp (-(c ^ 2) / S ^ 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1; push_cast; field_simp; ring
  have h0 : ((c + -c) / 2 : ℝ) = 0 := by ring
  have hp := product_lemma S c (-c) hS z
  rw [hX, h0] at hp
  rw [hF, add_sq, g_sq, g_sq]
  linear_combination 2 * hp

lemma F_sq_re (γ : ι → ℂ) (S c : ℝ) (hS : S ≠ 0) (i : ι) :
    ((F S c (γ i)) ^ 2).re = kterm γ S c i + kterm γ S (-c) i
      + 2 * Real.exp (-(c ^ 2) / S ^ 2) * kterm γ S 0 i := by
  have e : ∀ (r : ℝ) (w : ℂ), 2 * (r : ℂ) * w = ((2 * r : ℝ) : ℂ) * w :=
    fun r w => by push_cast; ring
  rw [F_sq S c hS, e, Complex.add_re, Complex.add_re, Complex.re_ofReal_mul]
  unfold kterm
  ring

/-- **Dominant term for one even wheel.** If no zero lies at height `0` (this is `ζ ≠ 0` on
`(0, 1)`), the even wheel `F_{S,c}` has a negative smoothed density at a generic centre of every interval
of centres on which a zero keeps a positive exponent. The cross term `2 g(z − c) g(z + c)` is of
lower order because `x c ≠ 0`. -/
theorem exists_wheel_neg (Z : Spectrum ι) (hx0 : ∀ i, (Z.γ i).re ≠ 0) (a b : ℝ) (hab : a < b)
    (i₀ : ι) (h₀ : ∀ c ∈ Set.Ioo a b, ((Z.γ i₀).re - c) ^ 2 < (Z.γ i₀).im ^ 2) :
    ∃ c ∈ Set.Ioo a b, ∃ S > 0, Q Z.γ (F S c) < 0 := by
  classical
  obtain ⟨c, hc, hc0, hxc, hgen⟩ := exists_generic Z a b hab
  have hpos : 0 < ex Z.γ c i₀ := by unfold ex; linarith [h₀ c hc]
  obtain ⟨m, hm, hmax⟩ := exists_max Z c i₀ hpos
  set M := ex Z.γ c m with hM
  set φ := 2 * ((Z.γ m).re - c) * (Z.γ m).im with hφdef
  have hy : (Z.γ m).im ≠ 0 := by
    intro h
    simp only [hM, ex, h] at hm
    nlinarith [sq_nonneg ((Z.γ m).re - c)]
  have hφ : φ ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero (sub_ne_zero.mpr (hxc m))) hy
  have hφa : 0 < |φ| := abs_pos.mpr hφ
  set u₀ := Real.pi / |φ| with hu₀
  have hu₀pos : 0 < u₀ := div_pos Real.pi_pos hφa
  set u : ℕ → ℝ := fun n => (2 * n + 1) * u₀ with hudef
  have hu_ge : ∀ n, u₀ ≤ u n := fun n => by
    simp only [hudef]
    nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hupos : ∀ n, 0 < u n := fun n => lt_of_lt_of_le hu₀pos (hu_ge n)
  have hutop : Filter.Tendsto u Filter.atTop Filter.atTop := by
    have h1 : Filter.Tendsto (fun n : ℕ => 2 * (n : ℝ) + 1) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right _ _
        (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)
    exact h1.atTop_mul_const hu₀pos
  have hcos : ∀ n, Real.cos (φ * u n) = -1 := by
    intro n
    rcases abs_cases φ with ⟨h, -⟩ | ⟨h, -⟩
    · have e : φ * u n = (2 * n + 1) * Real.pi := by
        simp only [hudef, hu₀]; rw [h]; field_simp
      rw [e, cos_odd_pi]
    · have e : φ * u n = -((2 * n + 1) * Real.pi) := by
        simp only [hudef, hu₀]; rw [h]; field_simp
      rw [e, Real.cos_neg, cos_odd_pi]
  have hJ : ∀ i, ex Z.γ c i = M → ∀ n,
      Real.cos (2 * ((Z.γ i).re - c) * (Z.γ i).im * u n) = -1 := by
    intro i hi n
    have hx : (Z.γ i).re = (Z.γ m).re := by
      by_contra hne; exact hgen i m hne hi
    have hy2 : (Z.γ i).im ^ 2 = (Z.γ m).im ^ 2 := by
      have := hi; simp only [hM, ex, hx] at this; linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy2 with h | h
    · rw [hx, h, ← hcos n]
    · have e : 2 * ((Z.γ m).re - c) * -(Z.γ m).im * u n = -(φ * u n) := by
        rw [hφdef]; ring
      rw [hx, h, e, Real.cos_neg, hcos n]
  -- the mirror centre `−c`, through the symmetry `γ ↦ −γ` of the spectrum
  have hneg : ∀ i, ex Z.γ (-c) i ≤ M ∧ (ex Z.γ (-c) i = M →
      ∀ n, Real.cos (2 * ((Z.γ i).re - -c) * (Z.γ i).im * u n) = -1) := by
    intro i
    obtain ⟨j, hj⟩ := Z.neg i
    have hre : (Z.γ j).re = -(Z.γ i).re := by rw [hj]; simp
    have him : (Z.γ j).im = -(Z.γ i).im := by rw [hj]; simp
    have hej : ex Z.γ c j = ex Z.γ (-c) i := by unfold ex; rw [hre, him]; ring
    refine ⟨hej ▸ hmax j, fun hi n => ?_⟩
    have h := hJ j (hej.trans hi) n
    rw [hre, him] at h
    rw [← h]; congr 1; ring
  -- the cross term is of lower order
  have hcross : ∀ i, ex Z.γ 0 i - c ^ 2 < M := by
    intro i
    have h1 := hmax i
    have h2 := (hneg i).1
    have e1 : ex Z.γ c i = (ex Z.γ 0 i - c ^ 2) + 2 * ((Z.γ i).re * c) := by unfold ex; ring
    have e2 : ex Z.γ (-c) i = (ex Z.γ 0 i - c ^ 2) - 2 * ((Z.γ i).re * c) := by unfold ex; ring
    have hxc0 : (Z.γ i).re * c ≠ 0 := mul_ne_zero (hx0 i) hc0
    by_contra h
    push Not at h
    exact hxc0 (by linarith)
  set S : ℕ → ℝ := fun n => (Real.sqrt (u n))⁻¹ with hSdef
  have hSpos : ∀ n, 0 < S n := fun n => inv_pos.mpr (Real.sqrt_pos.mpr (hupos n))
  have hdiv : ∀ n (X : ℝ), X / S n ^ 2 = X * u n := by
    intro n X
    simp only [hSdef]
    rw [inv_pow, Real.sq_sqrt (hupos n).le, div_inv_eq_mul]
  set f : ℕ → ι → ℝ := fun n i => Real.exp (-M * u n) * ((F (S n) c (Z.γ i)) ^ 2).re
    with hfdef
  have hf : ∀ n i, f n i
      = Real.exp ((ex Z.γ c i - M) * u n) * Real.cos (2 * ((Z.γ i).re - c) * (Z.γ i).im * u n)
        + Real.exp ((ex Z.γ (-c) i - M) * u n)
          * Real.cos (2 * ((Z.γ i).re - -c) * (Z.γ i).im * u n)
        + 2 * (Real.exp ((ex Z.γ 0 i - c ^ 2 - M) * u n)
          * Real.cos (2 * ((Z.γ i).re - 0) * (Z.γ i).im * u n)) := by
    intro n i
    simp only [hfdef]
    rw [F_sq_re _ _ _ (hSpos n).ne', kterm_eq _ _ _ (hSpos n).ne', kterm_eq _ _ _ (hSpos n).ne',
      kterm_eq _ _ _ (hSpos n).ne']
    simp only [hdiv]
    have s1 : ∀ E, Real.exp ((E - M) * u n) = Real.exp (-M * u n) * Real.exp (E * u n) :=
      fun E => by rw [← Real.exp_add]; congr 1; ring
    have s2 : Real.exp ((ex Z.γ 0 i - c ^ 2 - M) * u n)
        = Real.exp (-M * u n) * (Real.exp (-(c ^ 2) * u n) * Real.exp (ex Z.γ 0 i * u n)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [s1, s1, s2]
    ring
  set A : ι → ℝ := fun i => if ex Z.γ c i = M then -1 else 0 with hAdef
  set B : ι → ℝ := fun i => if ex Z.γ (-c) i = M then -1 else 0 with hBdef
  have hlim : ∀ i, Filter.Tendsto (fun n => f n i) Filter.atTop (nhds (A i + B i)) := by
    intro i
    have : (fun n => f n i) = fun n =>
        Real.exp ((ex Z.γ c i - M) * u n) * Real.cos (2 * ((Z.γ i).re - c) * (Z.γ i).im * u n)
        + Real.exp ((ex Z.γ (-c) i - M) * u n)
          * Real.cos (2 * ((Z.γ i).re - -c) * (Z.γ i).im * u n)
        + 2 * (Real.exp ((ex Z.γ 0 i - c ^ 2 - M) * u n)
          * Real.cos (2 * ((Z.γ i).re - 0) * (Z.γ i).im * u n)) := funext (hf · i)
    rw [this]
    have t1 := tendsto_dom (hmax i) hutop (θ := fun n => 2 * ((Z.γ i).re - c) * (Z.γ i).im * u n)
      (fun h n => hJ i h n)
    have t2 := tendsto_dom (hneg i).1 hutop
      (θ := fun n => 2 * ((Z.γ i).re - -c) * (Z.γ i).im * u n) (fun h n => (hneg i).2 h n)
    have t3 := tendsto_dom (hcross i).le hutop
      (θ := fun n => 2 * ((Z.γ i).re - 0) * (Z.γ i).im * u n)
      (fun h => absurd h (hcross i).ne)
    rw [if_neg (hcross i).ne] at t3
    have h := (t1.add t2).add (t3.const_mul 2)
    rw [mul_zero, add_zero] at h
    exact h
  have hbound : ∀ n i, ‖f n i‖ ≤ Real.exp (u₀ / 4) *
      (Real.exp (-(((Z.γ i).re - c) ^ 2) * u₀) + Real.exp (-(((Z.γ i).re - -c) ^ 2) * u₀)
        + 2 * Real.exp (-(((Z.γ i).re - 0) ^ 2) * u₀)) := by
    intro n i
    have hs := abs_lt.mp (Z.strip i)
    have b1 := (exp_cos_le (hmax i) (hu_ge n)
      (θ := 2 * ((Z.γ i).re - c) * (Z.γ i).im * u n)).trans
      (exp_le_gauss hu₀pos (d := (Z.γ i).re - c) (by unfold ex; nlinarith))
    have b2 := (exp_cos_le (hneg i).1 (hu_ge n)
      (θ := 2 * ((Z.γ i).re - -c) * (Z.γ i).im * u n)).trans
      (exp_le_gauss hu₀pos (d := (Z.γ i).re - -c) (by have := (hneg i).1; unfold ex at this ⊢; nlinarith))
    have b3 := (exp_cos_le (hcross i).le (hu_ge n)
      (θ := 2 * ((Z.γ i).re - 0) * (Z.γ i).im * u n)).trans
      (exp_le_gauss hu₀pos (d := (Z.γ i).re - 0) (by unfold ex; nlinarith [sq_nonneg c]))
    rw [hf, Real.norm_eq_abs]
    refine (abs_add3_le _ _ _).trans ?_
    nlinarith [b1, b2, b3]
  have hsumb : Summable fun i => Real.exp (u₀ / 4) *
      (Real.exp (-(((Z.γ i).re - c) ^ 2) * u₀) + Real.exp (-(((Z.γ i).re - -c) ^ 2) * u₀)
        + 2 * Real.exp (-(((Z.γ i).re - 0) ^ 2) * u₀)) :=
    (((summable_gauss Z u₀ c hu₀pos).add (summable_gauss Z u₀ (-c) hu₀pos)).add
      ((summable_gauss Z u₀ 0 hu₀pos).mul_left 2)).mul_left _
  have hT := tendsto_tsum_of_dominated_convergence hsumb hlim
    (Filter.Eventually.of_forall (hbound ·))
  -- the limit is `−#J − #J′ < 0`
  set s := (finite_ex_pos Z c).toFinset ∪ (finite_ex_pos Z (-c)).toFinset with hsdef
  have hmem : m ∈ s := Finset.mem_union_left _ (by simpa using hm)
  have hA0 : ∀ i, A i ≤ 0 := fun i => by simp only [hAdef]; split_ifs <;> norm_num
  have hB0 : ∀ i, B i ≤ 0 := fun i => by simp only [hBdef]; split_ifs <;> norm_num
  have hgsum : ∑' i, (A i + B i) < 0 := by
    rw [tsum_eq_sum (s := s) (fun i hi => by
      simp only [hsdef, Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_setOf_eq,
        not_or] at hi
      simp only [hAdef, hBdef]
      rw [if_neg, if_neg, add_zero]
      · intro h; rw [h] at hi; exact hi.2 hm
      · intro h; rw [h] at hi; exact hi.1 hm)]
    have hAm : A m = -1 := by simp only [hAdef]; exact if_pos hM.symm
    calc ∑ i ∈ s, (A i + B i) = (A m + B m) + ∑ i ∈ s.erase m, (A i + B i) :=
          (Finset.add_sum_erase _ _ hmem).symm
      _ ≤ (A m + B m) + 0 := by
          linarith [Finset.sum_nonpos (s := s.erase m) fun i _ => add_nonpos (hA0 i) (hB0 i)]
      _ < 0 := by rw [hAm]; linarith [hB0 m]
  obtain ⟨n, hn⟩ := (hT.eventually (gt_mem_nhds hgsum)).exists
  refine ⟨c, hc, S n, hSpos n, ?_⟩
  have e : ∑' i, f n i = Real.exp (-M * u n) * Q Z.γ (F (S n) c) := by
    simp only [hfdef]; rw [tsum_mul_left]; rfl
  have hn' : Real.exp (-M * u n) * Q Z.γ (F (S n) c) < 0 := by rw [← e]; exact hn
  by_contra h
  push Not at h
  nlinarith [mul_nonneg (Real.exp_pos (-M * u n)).le h]

/-- No zero at height `0`: a zero `1/2 + iγ` with `Re γ = 0` would be a real zero in `(0, 1)`. -/
lemma re_ne_zero (Z : Spectrum ι) (i : ι) : (Z.γ i).re ≠ 0 := by
  intro h
  have hb := abs_lt.mp (Z.strip i)
  apply zeta_ne_zero_real (1 / 2 - (Z.γ i).im) (by linarith) (by linarith)
  have e : ((1 / 2 - (Z.γ i).im : ℝ) : ℂ) = 1 / 2 + I * Z.γ i := by
    apply Complex.ext <;> simp [h]; ring
  rw [e]
  exact Z.zero i

/-! ## Theorem T (ii): the two-wheel witness -/

/-- Real part of the normalised exponent `−(u/2)((w − P)² + δ²)`. -/
lemma re_arg (w : ℂ) (P δ u : ℝ) :
    (((-(u / 2)) : ℝ) * ((w - (P : ℂ)) ^ 2 + (δ : ℂ) ^ 2)).re
      = -(u / 2) * ((w.re - P) ^ 2 - w.im ^ 2 + δ ^ 2) := by
  rw [Complex.re_ofReal_mul]
  congr 1
  simp [sq, Complex.mul_re]

/-- Imaginary part of the normalised exponent. -/
lemma im_arg (w : ℂ) (P δ u : ℝ) :
    (((-(u / 2)) : ℝ) * ((w - (P : ℂ)) ^ 2 + (δ : ℂ) ^ 2)).im
      = -(u / 2) * (2 * (w.re - P) * w.im) := by
  rw [Complex.im_ofReal_mul]
  congr 1
  simp [sq, Complex.mul_im]
  ring

/-- One normalised Gaussian of the detection family, as `S → 0` (`u = 1/S² → ∞`) along the
quarter-turn widths `η = π/(2δu)`: it tends to `e^{i s y π/(2δ)}` when the zero `w = x + iy` lies
at the height `p₀` with the extremal deviation `|y| = δ`, and to `0` otherwise. -/
lemma tendsto_T (δ : ℝ) (hδ : 0 < δ) (u : ℕ → ℝ)
    (hu : Filter.Tendsto u Filter.atTop Filter.atTop) (hupos : ∀ n, 0 < u n)
    (w : ℂ) (hw : w.im ^ 2 ≤ δ ^ 2) (p₀ s : ℝ) (hs : s ^ 2 = 1) :
    Filter.Tendsto (fun n => Complex.exp (((-(u n / 2)) : ℝ)
        * ((w - ((p₀ + s * (Real.pi / (2 * δ * u n)) : ℝ) : ℂ)) ^ 2 + (δ : ℂ) ^ 2)))
      Filter.atTop
      (nhds (if w.re = p₀ ∧ w.im ^ 2 = δ ^ 2
        then Complex.exp (((s * w.im * Real.pi / (2 * δ)) : ℝ) * I) else 0)) := by
  have hinv : Filter.Tendsto (fun n => (u n)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hu
  split_ifs with hc
  · obtain ⟨hx, hy⟩ := hc
    have harg : ∀ n, (((-(u n / 2)) : ℝ)
        * ((w - ((p₀ + s * (Real.pi / (2 * δ * u n)) : ℝ) : ℂ)) ^ 2 + (δ : ℂ) ^ 2))
        = ((-(Real.pi ^ 2 / (8 * δ ^ 2)) * (u n)⁻¹ : ℝ) : ℂ)
          + (((s * w.im * Real.pi / (2 * δ)) : ℝ) : ℂ) * I := by
      intro n
      have hun := (hupos n).ne'
      have hδ' := hδ.ne'
      apply Complex.ext
      · rw [re_arg]
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
          Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, zero_mul, add_zero]
        rw [hx, hy]
        have e : (p₀ - (p₀ + s * (Real.pi / (2 * δ * u n)))) ^ 2
            = (Real.pi / (2 * δ * u n)) ^ 2 := by
          rw [show p₀ - (p₀ + s * (Real.pi / (2 * δ * u n)))
            = -(s * (Real.pi / (2 * δ * u n))) by ring, neg_sq, mul_pow, hs, one_mul]
        rw [e]
        field_simp
        ring
      · rw [im_arg]
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
          Complex.I_im, Complex.ofReal_re, mul_zero, mul_one, zero_add]
        rw [hx]
        field_simp
        ring
    simp_rw [harg]
    have hlim : Filter.Tendsto (fun n => ((-(Real.pi ^ 2 / (8 * δ ^ 2)) * (u n)⁻¹ : ℝ) : ℂ)
        + (((s * w.im * Real.pi / (2 * δ)) : ℝ) : ℂ) * I) Filter.atTop
        (nhds (((s * w.im * Real.pi / (2 * δ)) : ℝ) * I)) := by
      have h0 : Filter.Tendsto (fun n => ((-(Real.pi ^ 2 / (8 * δ ^ 2)) * (u n)⁻¹ : ℝ) : ℂ))
          Filter.atTop (nhds 0) := by
        have := (hinv.const_mul (-(Real.pi ^ 2 / (8 * δ ^ 2))))
        rw [mul_zero] at this
        have h2 := (Complex.continuous_ofReal.tendsto 0).comp this
        rw [Complex.ofReal_zero] at h2
        exact h2
      have h3 := h0.add_const ((((s * w.im * Real.pi / (2 * δ)) : ℝ) : ℂ) * I)
      rw [zero_add] at h3
      exact h3
    exact (Complex.continuous_exp.tendsto _).comp hlim
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [Complex.norm_exp, re_arg]
    -- the real part tends to `−∞`
    apply Real.tendsto_exp_atBot.comp
    by_cases hx : w.re = p₀
    · have hy : w.im ^ 2 < δ ^ 2 := lt_of_le_of_ne hw fun h => hc ⟨hx, h⟩
      have hlow : ∀ n, -(u n / 2) * ((w.re - (p₀ + s * (Real.pi / (2 * δ * u n)))) ^ 2
          - w.im ^ 2 + δ ^ 2) ≤ -((δ ^ 2 - w.im ^ 2) / 2) * u n := by
        intro n
        have := hupos n
        nlinarith [sq_nonneg (w.re - (p₀ + s * (Real.pi / (2 * δ * u n))))]
      refine Filter.tendsto_atBot_mono hlow ?_
      exact hu.const_mul_atTop_of_neg (by nlinarith)
    · have hd : 0 < (w.re - p₀) ^ 2 := by
        have : w.re - p₀ ≠ 0 := sub_ne_zero.mpr hx
        positivity
      -- eventually `|s η| ≤ |w.re − p₀|/2`
      have hη : Filter.Tendsto (fun n => s * (Real.pi / (2 * δ * u n))) Filter.atTop (nhds 0) := by
        have : (fun n => s * (Real.pi / (2 * δ * u n))) = fun n => (s * (Real.pi / (2 * δ))) * (u n)⁻¹ := by
          funext n; field_simp
        rw [this]
        simpa using hinv.const_mul (s * (Real.pi / (2 * δ)))
      have hev : ∀ᶠ n in Filter.atTop, |s * (Real.pi / (2 * δ * u n))| ≤ |w.re - p₀| / 2 := by
        have := (hη.abs).eventually (ge_mem_nhds (show |(0:ℝ)| < |w.re - p₀| / 2 by
          rw [abs_zero]; have := abs_pos.mpr (sub_ne_zero.mpr hx); linarith))
        filter_upwards [this] with n hn using hn
      have hlow : ∀ᶠ n in Filter.atTop, -(u n / 2) * ((w.re - (p₀ + s * (Real.pi / (2 * δ * u n)))) ^ 2
          - w.im ^ 2 + δ ^ 2) ≤ -((w.re - p₀) ^ 2 / 8) * u n := by
        filter_upwards [hev] with n hn
        have hun := hupos n
        set e := s * (Real.pi / (2 * δ * u n))
        have h1 : (w.re - p₀) ^ 2 / 4 ≤ (w.re - (p₀ + e)) ^ 2 := by
          have h2 : |w.re - p₀| / 2 ≤ |w.re - (p₀ + e)| := by
            have := abs_sub_abs_le_abs_sub (w.re - p₀) e
            rw [show w.re - p₀ - e = w.re - (p₀ + e) by ring] at this
            linarith
          have h3 := pow_le_pow_left₀ (by positivity) h2 2
          rw [div_pow, sq_abs, sq_abs] at h3
          linarith
        nlinarith
      refine Filter.tendsto_atBot_mono' Filter.atTop hlow ?_
      exact hu.const_mul_atTop_of_neg (by nlinarith)

/-- `e^{iθ} − e^{−iθ}` squared: `2 cos 2θ − 2`. -/
lemma sq_exp_sub_exp (θ : ℝ) :
    (Complex.exp ((θ : ℂ) * I) - Complex.exp (((-θ : ℝ) : ℂ) * I)) ^ 2
      = ((2 * Real.cos (2 * θ) - 2 : ℝ) : ℂ) := by
  have h1 : Complex.exp ((θ : ℂ) * I) * Complex.exp (((-θ : ℝ) : ℂ) * I) = 1 := by
    rw [← Complex.exp_add]; push_cast; simp
  have h2 : ((2 * Real.cos (2 * θ) - 2 : ℝ) : ℂ)
      = Complex.exp ((θ : ℂ) * I) ^ 2 + Complex.exp (((-θ : ℝ) : ℂ) * I) ^ 2 - 2 := by
    push_cast
    rw [Complex.cos, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    push_cast
    ring_nf
  rw [h2]
  linear_combination (-2) * h1

/-- **Theorem T (ii).** If the largest deviation `δ > 0` is attained at height `γ₀ ≠ 0`, the
smoothed density of the detection family is strictly negative for some width `S > 0`.
Proof: normalise by `e^{−δ²/S²}`; along `S_n = (n+1)^{−1/2}` each of the four Gaussians tends to
`e^{±iπ/2}` at the quadruplet `±γ₀ ± iδ` and to `0` elsewhere (`tendsto_T`), so the normalised
smoothed density tends (Tannery) to `−4 × #{zeros at ±γ₀ with defect δ} < 0`. -/
theorem convergence (Z : Spectrum ι) (δ γ₀ : ℝ) (hδ : 0 < δ) (hγ₀ : γ₀ ≠ 0)
    (hmax : ∀ i, |(Z.γ i).im| ≤ δ)
    (hattained : ∃ i, Z.γ i = (γ₀ : ℂ) - (δ : ℂ) * I) :
    ∃ S > 0, Q Z.γ (D S γ₀ (Real.pi * S ^ 2 / (2 * δ))) < 0 := by
  classical
  obtain ⟨i₀, hi₀⟩ := hattained
  have hy2 : ∀ i, (Z.γ i).im ^ 2 ≤ δ ^ 2 := fun i => by
    have := hmax i; nlinarith [abs_nonneg (Z.γ i).im, sq_abs (Z.γ i).im]
  obtain ⟨u, hudef⟩ : ∃ u : ℕ → ℝ, u = fun n : ℕ => (n : ℝ) + 1 := ⟨_, rfl⟩
  have hupos : ∀ n, 0 < u n := fun n => by rw [hudef]; positivity
  have hutop : Filter.Tendsto u Filter.atTop Filter.atTop := by
    rw [hudef]; exact Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hu1 : ∀ n, 1 ≤ u n := fun n => by
    rw [hudef]; have := (Nat.cast_nonneg n : (0:ℝ) ≤ n); simp only; linarith
  set S : ℕ → ℝ := fun n => (Real.sqrt (u n))⁻¹ with hSdef
  have hSpos : ∀ n, 0 < S n := fun n => inv_pos.mpr (Real.sqrt_pos.mpr (hupos n))
  have hS2 : ∀ n, S n ^ 2 = (u n)⁻¹ := fun n => by
    simp only [hSdef]; rw [inv_pow, Real.sq_sqrt (hupos n).le]
  have hηn : ∀ n, Real.pi * S n ^ 2 / (2 * δ) = Real.pi / (2 * δ * u n) := fun n => by
    rw [hS2]; field_simp
  -- the normalised Gaussian `T p₀ s`
  set T : ℕ → ℂ → ℝ → ℝ → ℂ := fun n w p₀ s => Complex.exp (((-(u n / 2)) : ℝ)
      * ((w - ((p₀ + s * (Real.pi / (2 * δ * u n)) : ℝ) : ℂ)) ^ 2 + (δ : ℂ) ^ 2)) with hTdef
  have hgT : ∀ n (w : ℂ) (P : ℝ), ((Real.exp (-(δ ^ 2 * u n / 2)) : ℝ) : ℂ) * g (S n) (w - P)
      = Complex.exp (((-(u n / 2)) : ℝ) * ((w - (P : ℂ)) ^ 2 + (δ : ℂ) ^ 2)) := by
    intro n w P
    have hu' : ((u n : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hupos n).ne'
    have hSC : ((S n : ℝ) : ℂ) ^ 2 = ((u n : ℝ) : ℂ)⁻¹ := by exact_mod_cast hS2 n
    rw [g, Complex.ofReal_exp, ← Complex.exp_add, hSC]
    congr 1
    push_cast
    field_simp
    ring
  -- `H_n(i) = e^{−δ²u/2} D(γ_i)` as four normalised Gaussians
  set H : ℕ → ι → ℂ := fun n i => ((Real.exp (-(δ ^ 2 * u n / 2)) : ℝ) : ℂ)
      * D (S n) γ₀ (Real.pi * S n ^ 2 / (2 * δ)) (Z.γ i) with hHdef
  have hH : ∀ n i, H n i = T n (Z.γ i) γ₀ 1 + T n (Z.γ i) (-γ₀) (-1)
      - T n (Z.γ i) γ₀ (-1) - T n (Z.γ i) (-γ₀) 1 := by
    intro n i
    simp only [hHdef, hTdef, D, F, hηn]
    have e1 : Z.γ i + ((γ₀ + Real.pi / (2 * δ * u n) : ℝ) : ℂ)
        = Z.γ i - ((-γ₀ + -1 * (Real.pi / (2 * δ * u n)) : ℝ) : ℂ) := by push_cast; ring
    have e2 : Z.γ i + ((γ₀ - Real.pi / (2 * δ * u n) : ℝ) : ℂ)
        = Z.γ i - ((-γ₀ + 1 * (Real.pi / (2 * δ * u n)) : ℝ) : ℂ) := by push_cast; ring
    have e3 : Z.γ i - ((γ₀ + Real.pi / (2 * δ * u n) : ℝ) : ℂ)
        = Z.γ i - ((γ₀ + 1 * (Real.pi / (2 * δ * u n)) : ℝ) : ℂ) := by push_cast; ring
    have e4 : Z.γ i - ((γ₀ - Real.pi / (2 * δ * u n) : ℝ) : ℂ)
        = Z.γ i - ((γ₀ + -1 * (Real.pi / (2 * δ * u n)) : ℝ) : ℂ) := by push_cast; ring
    rw [e1, e2, e3, e4, mul_sub, mul_add, mul_add, hgT, hgT, hgT, hgT]
    ring
  -- the normalised smoothed density
  set f : ℕ → ι → ℝ := fun n i => ((H n i) ^ 2).re with hfdef
  have hfQ : ∀ n, ∑' i, f n i = Real.exp (-(δ ^ 2 * u n)) * Q Z.γ (D (S n) γ₀ (Real.pi * S n ^ 2 / (2 * δ))) := by
    intro n
    simp only [hfdef, hHdef, Q]
    rw [← tsum_mul_left]
    congr 1; funext i
    rw [mul_pow, ← Complex.ofReal_pow, Complex.re_ofReal_mul, ← Real.exp_nat_mul]
    congr 2; push_cast; ring
  -- pointwise limits
  set lim1 : ℂ → ℝ → ℝ → ℂ := fun w p₀ s => if w.re = p₀ ∧ w.im ^ 2 = δ ^ 2
      then Complex.exp (((s * w.im * Real.pi / (2 * δ)) : ℝ) * I) else 0 with hlim1
  have hT : ∀ i (p₀ s : ℝ), s ^ 2 = 1 →
      Filter.Tendsto (fun n => T n (Z.γ i) p₀ s) Filter.atTop (nhds (lim1 (Z.γ i) p₀ s)) :=
    fun i p₀ s hs => tendsto_T δ hδ u hutop hupos (Z.γ i) (hy2 i) p₀ s hs
  set Lh : ι → ℂ := fun i => lim1 (Z.γ i) γ₀ 1 + lim1 (Z.γ i) (-γ₀) (-1)
      - lim1 (Z.γ i) γ₀ (-1) - lim1 (Z.γ i) (-γ₀) 1 with hLh
  have hHlim : ∀ i, Filter.Tendsto (fun n => H n i) Filter.atTop (nhds (Lh i)) := by
    intro i
    simp_rw [hH]
    exact (((hT i γ₀ 1 (by norm_num)).add (hT i (-γ₀) (-1) (by norm_num))).sub
      (hT i γ₀ (-1) (by norm_num))).sub (hT i (-γ₀) 1 (by norm_num))
  set G : ι → ℝ := fun i => if ((Z.γ i).re = γ₀ ∨ (Z.γ i).re = -γ₀) ∧ (Z.γ i).im ^ 2 = δ ^ 2
      then -4 else 0 with hGdef
  have hLsq : ∀ i, ((Lh i) ^ 2).re = G i := by
    intro i
    simp only [hLh, hlim1, hGdef]
    have hθ : ∀ θ : ℝ, θ ^ 2 = (Real.pi / 2) ^ 2 → Real.cos (2 * θ) = -1 := by
      intro θ h
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h
      · rw [h, show 2 * (Real.pi / 2) = Real.pi by ring, Real.cos_pi]
      · rw [h, show 2 * -(Real.pi / 2) = -Real.pi by ring, Real.cos_neg, Real.cos_pi]
    by_cases h1 : (Z.γ i).re = γ₀ ∧ (Z.γ i).im ^ 2 = δ ^ 2
    · have h2 : ¬ ((Z.γ i).re = -γ₀ ∧ (Z.γ i).im ^ 2 = δ ^ 2) := fun h =>
        hγ₀ (by linarith [h1.1, h.1])
      rw [if_pos h1, if_neg h2, if_pos h1, if_neg h2, if_pos ⟨Or.inl h1.1, h1.2⟩]
      have e : (1 * (Z.γ i).im * Real.pi / (2 * δ)) = (Z.γ i).im * Real.pi / (2 * δ) := by ring
      have e' : (-1 * (Z.γ i).im * Real.pi / (2 * δ)) = -((Z.γ i).im * Real.pi / (2 * δ)) := by ring
      rw [e, e', add_zero, sub_zero, sq_exp_sub_exp, Complex.ofReal_re,
        hθ _ (by rw [div_pow, mul_pow, h1.2]; field_simp)]
      norm_num
    · by_cases h2 : (Z.γ i).re = -γ₀ ∧ (Z.γ i).im ^ 2 = δ ^ 2
      · rw [if_neg h1, if_pos h2, if_neg h1, if_pos h2, if_pos ⟨Or.inr h2.1, h2.2⟩]
        have e : (1 * (Z.γ i).im * Real.pi / (2 * δ)) = (Z.γ i).im * Real.pi / (2 * δ) := by ring
        have e' : (-1 * (Z.γ i).im * Real.pi / (2 * δ)) = -((Z.γ i).im * Real.pi / (2 * δ)) := by
          ring
        have hneg : ((0 : ℂ) + Complex.exp ((((-((Z.γ i).im * Real.pi / (2 * δ)))) : ℝ) * I) - 0
            - Complex.exp ((((Z.γ i).im * Real.pi / (2 * δ) : ℝ) : ℂ) * I)) ^ 2
            = (Complex.exp ((((Z.γ i).im * Real.pi / (2 * δ) : ℝ) : ℂ) * I)
              - Complex.exp ((((-((Z.γ i).im * Real.pi / (2 * δ)))) : ℝ) * I)) ^ 2 := by ring
        rw [e, e', hneg, sq_exp_sub_exp, Complex.ofReal_re,
          hθ _ (by rw [div_pow, mul_pow, h2.2]; field_simp)]
        norm_num
      · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2, if_neg (by tauto)]
        simp
  have hlim : ∀ i, Filter.Tendsto (fun n => f n i) Filter.atTop (nhds (G i)) := by
    intro i
    rw [← hLsq]
    exact ((Complex.continuous_re.comp (continuous_pow 2)).tendsto _).comp (hHlim i)
  -- domination
  set η₀ := Real.pi / (2 * δ) with hη₀
  have hη_le : ∀ n, Real.pi / (2 * δ * u n) ≤ η₀ := fun n => by
    simp only [hη₀]
    apply div_le_div_of_nonneg_left Real.pi_pos.le (by positivity)
    have := hu1 n
    nlinarith
  have hTnorm : ∀ n i (p₀ s : ℝ), s ^ 2 = 1 →
      ‖T n (Z.γ i) p₀ s‖ ≤ Real.exp (η₀ ^ 2 / 2) * Real.exp (-(((Z.γ i).re - p₀) ^ 2) * (1 / 4)) := by
    intro n i p₀ s hs
    simp only [hTdef]
    rw [Complex.norm_exp, re_arg, ← Real.exp_add, Real.exp_le_exp]
    have hun := hu1 n
    set e := s * (Real.pi / (2 * δ * u n))
    have he : e ^ 2 ≤ η₀ ^ 2 := by
      have h0 : 0 ≤ Real.pi / (2 * δ * u n) := by positivity
      have : e ^ 2 = (Real.pi / (2 * δ * u n)) ^ 2 := by simp only [e]; rw [mul_pow, hs, one_mul]
      rw [this]; exact pow_le_pow_left₀ h0 (hη_le n) 2
    have hsq : ((Z.γ i).re - p₀) ^ 2 / 2 - e ^ 2 ≤ ((Z.γ i).re - (p₀ + e)) ^ 2 := by
      nlinarith [sq_nonneg ((Z.γ i).re - p₀ - 2 * e)]
    have hyy := hy2 i
    -- `−(u/2)(d² − y² + δ²) ≤ −d²/2 · (u/2) ≤ η₀²/2 − (x − p₀)²/4`
    have hd : 0 ≤ ((Z.γ i).re - (p₀ + e)) ^ 2 := sq_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hsq (by positivity : (0:ℝ) ≤ u n / 2)]
  have hbound : ∀ n i, ‖f n i‖ ≤ 4 * (Real.exp (η₀ ^ 2 / 2)) ^ 2 * 4
      * (Real.exp (-(((Z.γ i).re - γ₀) ^ 2) * (1 / 4)) + Real.exp (-(((Z.γ i).re - -γ₀) ^ 2) * (1 / 4))) := by
    intro n i
    simp only [hfdef]
    rw [Real.norm_eq_abs]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_pow, hH]
    have b1 := hTnorm n i γ₀ 1 (by norm_num)
    have b2 := hTnorm n i (-γ₀) (-1) (by norm_num)
    have b3 := hTnorm n i γ₀ (-1) (by norm_num)
    have b4 := hTnorm n i (-γ₀) 1 (by norm_num)
    set A := Real.exp (η₀ ^ 2 / 2)
    set X := Real.exp (-(((Z.γ i).re - γ₀) ^ 2) * (1 / 4))
    set Y := Real.exp (-(((Z.γ i).re - -γ₀) ^ 2) * (1 / 4))
    have hX1 : X ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ((Z.γ i).re - γ₀)])
    have hY1 : Y ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ((Z.γ i).re - -γ₀)])
    have hn : ‖T n (Z.γ i) γ₀ 1 + T n (Z.γ i) (-γ₀) (-1) - T n (Z.γ i) γ₀ (-1)
        - T n (Z.γ i) (-γ₀) 1‖ ≤ 2 * A * (X + Y) := by
      have n1 := norm_sub_le (T n (Z.γ i) γ₀ 1 + T n (Z.γ i) (-γ₀) (-1) - T n (Z.γ i) γ₀ (-1))
        (T n (Z.γ i) (-γ₀) 1)
      have n2 := norm_sub_le (T n (Z.γ i) γ₀ 1 + T n (Z.γ i) (-γ₀) (-1)) (T n (Z.γ i) γ₀ (-1))
      have n3 := norm_add_le (T n (Z.γ i) γ₀ 1) (T n (Z.γ i) (-γ₀) (-1))
      nlinarith
    have hA : 0 ≤ A := (Real.exp_pos _).le
    have hXY : 0 ≤ X + Y := by positivity
    calc ‖T n (Z.γ i) γ₀ 1 + T n (Z.γ i) (-γ₀) (-1) - T n (Z.γ i) γ₀ (-1)
          - T n (Z.γ i) (-γ₀) 1‖ ^ 2 ≤ (2 * A * (X + Y)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hn 2
      _ = 4 * A ^ 2 * (X + Y) * (X + Y) := by ring
      _ ≤ 4 * A ^ 2 * (X + Y) * 4 := by
          apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 4 * A ^ 2 * 4 * (X + Y) := by ring
  have hsumb : Summable fun i => 4 * (Real.exp (η₀ ^ 2 / 2)) ^ 2 * 4
      * (Real.exp (-(((Z.γ i).re - γ₀) ^ 2) * (1 / 4))
        + Real.exp (-(((Z.γ i).re - -γ₀) ^ 2) * (1 / 4))) :=
    ((summable_gauss Z (1 / 4) γ₀ (by norm_num)).add
      (summable_gauss Z (1 / 4) (-γ₀) (by norm_num))).mul_left _
  have hTan := tendsto_tsum_of_dominated_convergence hsumb hlim
    (Filter.Eventually.of_forall (hbound ·))
  -- the limit is `−4·#J < 0`
  have hfin : {i | G i ≠ 0}.Finite := by
    refine (finite_re_le Z |γ₀|).subset fun i hi => ?_
    simp only [Set.mem_setOf_eq, hGdef] at hi ⊢
    split_ifs at hi with h
    · rcases h.1 with h' | h' <;> rw [h']; simp
    · exact absurd rfl hi
  have hGi₀ : G i₀ = -4 := by
    simp only [hGdef]
    rw [if_pos]
    rw [hi₀]; simp
  have hGsum : ∑' i, G i < 0 := by
    have hmem : i₀ ∈ hfin.toFinset := by simp [hGi₀]
    rw [tsum_eq_sum (s := hfin.toFinset) (fun i hi => by simpa using hi)]
    have hle : ∀ i, G i ≤ 0 := fun i => by simp only [hGdef]; split_ifs <;> norm_num
    calc ∑ i ∈ hfin.toFinset, G i = G i₀ + ∑ i ∈ hfin.toFinset.erase i₀, G i :=
          (Finset.add_sum_erase _ _ hmem).symm
      _ ≤ G i₀ + 0 := by
          linarith [Finset.sum_nonpos (s := hfin.toFinset.erase i₀) fun i _ => hle i]
      _ < 0 := by rw [hGi₀]; norm_num
  obtain ⟨n, hn⟩ := (hTan.eventually (gt_mem_nhds hGsum)).exists
  refine ⟨S n, hSpos n, ?_⟩
  have hn' := hn
  rw [hfQ n] at hn'
  by_contra h
  push Not at h
  nlinarith [mul_nonneg (Real.exp_pos (-(δ ^ 2 * u n))).le h]

/-! # Emergence -/

/-- **Positivity under RH.** If all zeros lie on the critical line and the series converges,
the smoothed density is a genuine sum and is nonnegative, for every width and every finite real
combination of wheels. -/
theorem emergence (γ : ι → ℂ) (h : Pure γ) (S : ℝ) (cs : Finset ℝ) (a : ℝ → ℝ)
    (hs : Summable (fun i => ((comb S cs a (γ i)) ^ 2).re)) :
    HasSum (fun i => ((comb S cs a (γ i)) ^ 2).re) (Q γ (comb S cs a)) ∧
      0 ≤ Q γ (comb S cs a) := by
  refine ⟨by simpa [Q] using hs.hasSum, ?_⟩
  apply tsum_nonneg
  intro i
  have hγ : γ i = ((γ i).re : ℂ) := by
    apply Complex.ext <;> simp [h i]
  rw [hγ, comb_ofReal]
  rw [← Complex.ofReal_pow, Complex.ofReal_re]
  exact sq_nonneg _

/-- Positivity for ζ: the Riemann hypothesis implies that the smoothed density is a convergent sum and
is nonnegative. -/
theorem emergence_RH (Z : Spectrum ι) (h : RiemannHypothesis)
    (S : ℝ) (hS : 0 < S) (cs : Finset ℝ) (a : ℝ → ℝ) :
    HasSum (fun i => ((comb S cs a (Z.γ i)) ^ 2).re) (Q Z.γ (comb S cs a)) ∧
      0 ≤ Q Z.γ (comb S cs a) :=
  emergence Z.γ (pure_of_RH Z h) S cs a (summable_Q Z S hS cs a)

/-! ## Gluing, Toeplitz–Szegő, localisation, Scale theorem -/

/-- Core inequality of the gluing lemma: for a symmetric, nonnegative coupling `c`,
`Σ_{v,w} c v w · a v · a w ≤ Σ_w (Σ_v c v w) · a w ²`. -/
theorem gluing_core {κ : Type*} [Fintype κ] (c : κ → κ → ℝ) (a : κ → ℝ)
    (hc : ∀ v w, 0 ≤ c v w) (hsymm : ∀ v w, c v w = c w v) :
    ∑ v, ∑ w, c v w * (a v * a w) ≤ ∑ w, (∑ v, c v w) * a w ^ 2 := by
  have h1 : ∀ v w, c v w * (a v * a w) ≤ c v w * ((a v ^ 2 + a w ^ 2) / 2) :=
    fun v w => mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (a v - a w)]) (hc v w)
  calc ∑ v, ∑ w, c v w * (a v * a w)
      ≤ ∑ v, ∑ w, c v w * ((a v ^ 2 + a w ^ 2) / 2) :=
        Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun w _ => h1 v w
    _ = ∑ w, (∑ v, c v w) * a w ^ 2 := by
        have hS : ∑ v, ∑ w, c v w * ((a v ^ 2 + a w ^ 2) / 2)
            = (∑ v, ∑ w, c v w * a v ^ 2) / 2 + (∑ v, ∑ w, c v w * a w ^ 2) / 2 := by
          rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun w _ => by ring
        have hA : ∑ v, ∑ w, c v w * a v ^ 2 = ∑ v, ∑ w, c w v * a v ^ 2 :=
          Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => by rw [hsymm]
        have hB : ∑ v, ∑ w, c v w * a w ^ 2 = ∑ w, ∑ v, c v w * a w ^ 2 :=
          Finset.sum_comm
        have hR : ∑ w, (∑ v, c v w) * a w ^ 2 = ∑ w, ∑ v, c v w * a w ^ 2 :=
          Finset.sum_congr rfl fun w _ => Finset.sum_mul _ _ _
        rw [hS, hA, hB, hR]
        ring

/-- **Lemma (block gluing).** If every block dominates what the others send it,
`Σ_v c v w < μ w`, the whole form is positive (the rule “fill”, Definition 1.3.3). -/
theorem gluing {κ : Type*} [Fintype κ] (D μ a : κ → ℝ) (B c : κ → κ → ℝ)
    (hD : ∀ w, μ w * a w ^ 2 ≤ D w) (hB : ∀ v w, |B v w| ≤ c v w * (a v * a w))
    (hc : ∀ v w, 0 ≤ c v w) (hsymm : ∀ v w, c v w = c w v)
    (_hBd : ∀ w, B w w = 0) (_hcd : ∀ w, c w w = 0)
    (hdom : ∀ w, ∑ v, c v w < μ w) (hx : ∃ w, a w ≠ 0) :
    0 < ∑ w, D w + ∑ v, ∑ w, B v w := by
  have h1 : -(∑ v, ∑ w, c v w * (a v * a w)) ≤ ∑ v, ∑ w, B v w := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun w _ => by linarith [neg_abs_le (B v w), hB v w]
  have h2 := gluing_core c a hc hsymm
  have h3 : ∑ w, μ w * a w ^ 2 ≤ ∑ w, D w := Finset.sum_le_sum fun w _ => hD w
  have h4 : 0 < ∑ w, (μ w - ∑ v, c v w) * a w ^ 2 := by
    obtain ⟨w₀, hw₀⟩ := hx
    exact Finset.sum_pos'
      (fun w _ => mul_nonneg (by linarith [hdom w]) (sq_nonneg _))
      ⟨w₀, Finset.mem_univ _, mul_pos (by linarith [hdom w₀])
        (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hw₀)))⟩
  have h5 : ∑ w, (μ w - ∑ v, c v w) * a w ^ 2
      = ∑ w, μ w * a w ^ 2 - ∑ w, (∑ v, c v w) * a w ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun w _ => by ring
  linarith

/-- **Lemma (overlapping localisation), identity (IMS).** -/
theorem localisation_identity {κ ι' : Type*} [Fintype κ] [Fintype ι']
    (W : ι' → ι' → ℝ) (χ : κ → ι' → ℝ) (x : ι' → ℝ) (hχ : ∀ i, ∑ w, χ w i ^ 2 = 1) :
    ∑ i, ∑ j, W i j * x i * x j
      = ∑ w, ∑ i, ∑ j, W i j * (χ w i * x i) * (χ w j * x j)
        + ∑ i, ∑ j, (1 / 2 * ∑ w, (χ w i - χ w j) ^ 2) * W i j * x i * x j := by
  have key : ∀ i j, (∑ w, χ w i * χ w j) + 1 / 2 * ∑ w, (χ w i - χ w j) ^ 2 = 1 := by
    intro i j
    have h : ∀ w, χ w i * χ w j + 1 / 2 * (χ w i - χ w j) ^ 2
        = (χ w i ^ 2 + χ w j ^ 2) / 2 := fun w => by ring
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    simp_rw [h]
    rw [← Finset.sum_div, Finset.sum_add_distrib, hχ i, hχ j]
    norm_num
  have e1 : ∑ w, ∑ i, ∑ j, W i j * (χ w i * x i) * (χ w j * x j)
      = ∑ i, ∑ j, (∑ w, χ w i * χ w j) * W i j * x i * x j := by
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun w _ => by ring
  rw [e1, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  calc W i j * x i * x j
      = ((∑ w, χ w i * χ w j) + 1 / 2 * ∑ w, (χ w i - χ w j) ^ 2) * W i j * x i * x j := by
        rw [key i j, one_mul]
    _ = _ := by ring

/-- **Lemma (overlapping localisation).** If every localised form is `≥ lam` and the commutator
term is at most `r`, the whole form is `≥ lam − r`. -/
theorem localisation_lower {κ ι' : Type*} [Fintype κ] [Fintype ι']
    (W : ι' → ι' → ℝ) (χ : κ → ι' → ℝ) (x : ι' → ℝ) (lam r : ℝ)
    (hχ : ∀ i, ∑ w, χ w i ^ 2 = 1)
    (hloc : ∀ w (y : ι' → ℝ), (∀ i, χ w i = 0 → y i = 0) →
      lam * ∑ i, y i ^ 2 ≤ ∑ i, ∑ j, W i j * y i * y j)
    (hR : |∑ i, ∑ j, (1 / 2 * ∑ w, (χ w i - χ w j) ^ 2) * W i j * x i * x j|
      ≤ r * ∑ i, x i ^ 2) :
    (lam - r) * ∑ i, x i ^ 2 ≤ ∑ i, ∑ j, W i j * x i * x j := by
  rw [localisation_identity W χ x hχ]
  have h1 : ∀ w, lam * ∑ i, (χ w i * x i) ^ 2
      ≤ ∑ i, ∑ j, W i j * (χ w i * x i) * (χ w j * x j) :=
    fun w => hloc w (fun i => χ w i * x i) (fun i hi => by simp [hi])
  have h2 : ∑ w, ∑ i, (χ w i * x i) ^ 2 = ∑ i, x i ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e : ∀ w, (χ w i * x i) ^ 2 = χ w i ^ 2 * x i ^ 2 := fun w => by ring
    simp_rw [e]
    rw [← Finset.sum_mul, hχ i, one_mul]
  have h3 : lam * ∑ i, x i ^ 2 ≤ ∑ w, ∑ i, ∑ j, W i j * (χ w i * x i) * (χ w j * x j) := by
    rw [← h2, Finset.mul_sum]
    exact Finset.sum_le_sum fun w _ => h1 w
  have h4 := neg_abs_le (∑ i, ∑ j, (1 / 2 * ∑ w, (χ w i - χ w j) ^ 2) * W i j * x i * x j)
  linarith [h3, h4, hR]

/-- **The Scale theorem (positivity of the adapted family), finite form.** If every window has
smallest eigenvalue at least `κ₀ + r`, the whole form is at least `κ₀`. -/
theorem scale_positivity {κ ι' : Type*} [Fintype κ] [Fintype ι']
    (W : ι' → ι' → ℝ) (χ : κ → ι' → ℝ) (x : ι' → ℝ) (κ₀ r : ℝ)
    (hχ : ∀ i, ∑ w, χ w i ^ 2 = 1)
    (hloc : ∀ w (y : ι' → ℝ), (∀ i, χ w i = 0 → y i = 0) →
      (κ₀ + r) * ∑ i, y i ^ 2 ≤ ∑ i, ∑ j, W i j * y i * y j)
    (hR : |∑ i, ∑ j, (1 / 2 * ∑ w, (χ w i - χ w j) ^ 2) * W i j * x i * x j|
      ≤ r * ∑ i, x i ^ 2) :
    κ₀ * ∑ i, x i ^ 2 ≤ ∑ i, ∑ j, W i j * x i * x j := by
  have h := localisation_lower W χ x (κ₀ + r) r hχ hloc hR
  simpa using h

/-! ## Theorem Q, finite core -/

/-! ## Lemma H (emergence) and the constant Λ_R -/

/-- The convolution integrand is the exponential of a quadratic polynomial. -/
lemma gauss_fun (S₁ σ c : ℝ) (w : ℂ) :
    (fun x : ℝ => Complex.exp (-((w - x) ^ 2) / (S₁ : ℂ) ^ 2)
        * ((Real.exp (-((x - c) ^ 2) / σ ^ 2) : ℝ) : ℂ))
      = fun x : ℝ => Complex.exp (-(1 / (S₁ : ℂ) ^ 2 + 1 / (σ : ℂ) ^ 2) * x ^ 2
          + (2 * w / (S₁ : ℂ) ^ 2 + 2 * c / (σ : ℂ) ^ 2) * x
          + (-(w ^ 2 / (S₁ : ℂ) ^ 2) - (c : ℂ) ^ 2 / (σ : ℂ) ^ 2)) := by
  funext x
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma gauss_re_neg (S₁ σ : ℝ) (h₁ : 0 < S₁) (hσ : 0 < σ) :
    (-(1 / (S₁ : ℂ) ^ 2 + 1 / (σ : ℂ) ^ 2)).re < 0 := by
  have : -(1 / (S₁ : ℂ) ^ 2 + 1 / (σ : ℂ) ^ 2) = ((-(1 / S₁ ^ 2 + 1 / σ ^ 2)) : ℝ) := by
    push_cast; ring
  rw [this, Complex.ofReal_re]
  have : 0 < 1 / S₁ ^ 2 + 1 / σ ^ 2 := by positivity
  linarith

lemma gauss_integrable (S₁ σ c : ℝ) (h₁ : 0 < S₁) (hσ : 0 < σ) (w : ℂ) :
    MeasureTheory.Integrable (fun x : ℝ => Complex.exp (-((w - x) ^ 2) / (S₁ : ℂ) ^ 2)
        * ((Real.exp (-((x - c) ^ 2) / σ ^ 2) : ℝ) : ℂ)) := by
  rw [gauss_fun]
  exact integrable_cexp_quadratic' (gauss_re_neg S₁ σ h₁ hσ) _ _

/-- **Gaussian convolution in closed form** (complex Gaussian integral `integral_cexp_quadratic`):
`∫ e^{−(w−x)²/S₁²} e^{−(x−c)²/σ²} dx = (√π S₁ σ/S₂) e^{−(w−c)²/S₂²}`, `S₂² = S₁² + σ²`. -/
lemma gauss_conv (S₁ σ c : ℝ) (h₁ : 0 < S₁) (hσ : 0 < σ) (w : ℂ) :
    ∫ x : ℝ, Complex.exp (-((w - x) ^ 2) / (S₁ : ℂ) ^ 2)
        * ((Real.exp (-((x - c) ^ 2) / σ ^ 2) : ℝ) : ℂ)
      = ((Real.sqrt Real.pi * S₁ * σ / Real.sqrt (S₁ ^ 2 + σ ^ 2) : ℝ) : ℂ)
        * Complex.exp (-((w - c) ^ 2) / ((Real.sqrt (S₁ ^ 2 + σ ^ 2) : ℝ) : ℂ) ^ 2) := by
  have hS₁ : (S₁ : ℂ) ≠ 0 := by exact_mod_cast h₁.ne'
  have hσ' : (σ : ℂ) ≠ 0 := by exact_mod_cast hσ.ne'
  rw [gauss_fun, integral_cexp_quadratic (gauss_re_neg S₁ σ h₁ hσ)]
  set S₂ := Real.sqrt (S₁ ^ 2 + σ ^ 2) with hS₂
  have hS₂pos : 0 < S₂ := Real.sqrt_pos.mpr (by positivity)
  have hS₂sq : S₂ ^ 2 = S₁ ^ 2 + σ ^ 2 := Real.sq_sqrt (by positivity)
  have hS₂sqC : ((S₂ : ℝ) : ℂ) ^ 2 = (S₁ : ℂ) ^ 2 + (σ : ℂ) ^ 2 := by exact_mod_cast hS₂sq
  have hsum : (S₁ : ℂ) ^ 2 + (σ : ℂ) ^ 2 ≠ 0 := by
    rw [← hS₂sqC]; exact pow_ne_zero 2 (by exact_mod_cast hS₂pos.ne')
  have hsum' : (σ : ℂ) ^ 2 + (S₁ : ℂ) ^ 2 ≠ 0 := by rw [add_comm]; exact hsum
  have hreal : (Real.sqrt Real.pi * S₁ * σ / S₂) ^ 2 = Real.pi / (1 / S₁ ^ 2 + 1 / σ ^ 2) := by
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le, hS₂sq]
    field_simp
    ring
  have hconst : ((Real.pi : ℂ) / -(-(1 / (S₁ : ℂ) ^ 2 + 1 / (σ : ℂ) ^ 2))) ^ (1 / 2 : ℂ)
      = ((Real.sqrt Real.pi * S₁ * σ / S₂ : ℝ) : ℂ) := by
    have hr : (Real.pi : ℂ) / -(-(1 / (S₁ : ℂ) ^ 2 + 1 / (σ : ℂ) ^ 2))
        = (((Real.sqrt Real.pi * S₁ * σ / S₂) ^ 2 : ℝ) : ℂ) := by
      rw [hreal]; push_cast; ring
    rw [hr, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
  have hexp : (-(w ^ 2 / (S₁ : ℂ) ^ 2) - (c : ℂ) ^ 2 / (σ : ℂ) ^ 2)
      - (2 * w / (S₁ : ℂ) ^ 2 + 2 * c / (σ : ℂ) ^ 2) ^ 2
        / (4 * -(1 / (S₁ : ℂ) ^ 2 + 1 / (σ : ℂ) ^ 2))
      = -((w - c) ^ 2) / ((S₂ : ℝ) : ℂ) ^ 2 := by
    rw [hS₂sqC]
    field_simp
    ring
  rw [hconst, hexp]

/-- **Lemma H (emergence semigroup).** For `S₂² = S₁² + σ²`,
`k_{S₂}(c) = S₂/(√π S₁ σ) · ∫ k_{S₁}(c') e^{−(c'−c)²/σ²} dc'`.
Proof: `gauss_conv` term by term, and Fubini–Tonelli (`integral_tsum_of_summable_integral_norm`),
the integrals of the absolute values being summable by the field `density`. -/
theorem emergence_semigroup (Z : Spectrum ι) (S₁ σ c : ℝ) (h₁ : 0 < S₁) (hσ : 0 < σ) :
    k Z.γ (Real.sqrt (S₁ ^ 2 + σ ^ 2)) c
      = Real.sqrt (S₁ ^ 2 + σ ^ 2) / (Real.sqrt Real.pi * S₁ * σ)
        * ∫ c' : ℝ, k Z.γ S₁ c' * Real.exp (-((c' - c) ^ 2) / σ ^ 2) := by
  haveI := countable_index Z
  have hS₂pos : 0 < Real.sqrt (S₁ ^ 2 + σ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hCpos : 0 < Real.sqrt Real.pi * S₁ * σ / Real.sqrt (S₁ ^ 2 + σ ^ 2) := by positivity
  -- the terms, as real parts of the complex integrands
  have hFrG : ∀ i (x : ℝ), kterm Z.γ S₁ x i * Real.exp (-((x - c) ^ 2) / σ ^ 2)
      = (Complex.exp (-((Z.γ i - x) ^ 2) / (S₁ : ℂ) ^ 2)
          * ((Real.exp (-((x - c) ^ 2) / σ ^ 2) : ℝ) : ℂ)).re := by
    intro i x; rw [Complex.re_mul_ofReal]; rfl
  have hFint : ∀ i, MeasureTheory.Integrable
      (fun x : ℝ => kterm Z.γ S₁ x i * Real.exp (-((x - c) ^ 2) / σ ^ 2)) := fun i =>
    (gauss_integrable S₁ σ c h₁ hσ (Z.γ i)).re.congr
      (Filter.Eventually.of_forall fun x => by simp only [RCLike.re_to_complex]; exact (hFrG i x).symm)
  have hFi : ∀ i, ∫ x : ℝ, kterm Z.γ S₁ x i * Real.exp (-((x - c) ^ 2) / σ ^ 2)
      = (Real.sqrt Real.pi * S₁ * σ / Real.sqrt (S₁ ^ 2 + σ ^ 2))
        * kterm Z.γ (Real.sqrt (S₁ ^ 2 + σ ^ 2)) c i := by
    intro i
    have hre := integral_re (gauss_integrable S₁ σ c h₁ hσ (Z.γ i))
    simp only [RCLike.re_to_complex] at hre
    have hval := hre.trans (congrArg Complex.re (gauss_conv S₁ σ c h₁ hσ (Z.γ i)))
    rw [Complex.re_ofReal_mul] at hval
    refine Eq.trans ?_ hval
    congr 1; funext x; exact hFrG i x
  -- absolute convergence
  have hnorm : ∀ i (x : ℝ), ‖kterm Z.γ S₁ x i * Real.exp (-((x - c) ^ 2) / σ ^ 2)‖
      ≤ Real.exp (1 / (4 * S₁ ^ 2)) * ((Complex.exp (-((((Z.γ i).re : ℝ) : ℂ) - x) ^ 2
          / (S₁ : ℂ) ^ 2) * ((Real.exp (-((x - c) ^ 2) / σ ^ 2) : ℝ) : ℂ)).re) := by
    intro i x
    have hw := Real.exp_pos (-((x - c) ^ 2) / σ ^ 2)
    have hr : (Complex.exp (-((((Z.γ i).re : ℝ) : ℂ) - x) ^ 2 / (S₁ : ℂ) ^ 2)
        * ((Real.exp (-((x - c) ^ 2) / σ ^ 2) : ℝ) : ℂ)).re
        = Real.exp (-((Z.γ i).re - x) ^ 2 / S₁ ^ 2) * Real.exp (-((x - c) ^ 2) / σ ^ 2) := by
      rw [Complex.re_mul_ofReal]
      congr 1
      rw [show -((((Z.γ i).re : ℝ) : ℂ) - x) ^ 2 / (S₁ : ℂ) ^ 2
          = ((-((Z.γ i).re - x) ^ 2 / S₁ ^ 2 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_exp, Complex.ofReal_re]
    rw [hr, Real.norm_eq_abs, abs_mul, abs_of_pos hw, kterm_eq _ _ _ h₁.ne', abs_mul,
      abs_of_pos (Real.exp_pos _)]
    have hc := Real.abs_cos_le_one (2 * ((Z.γ i).re - x) * (Z.γ i).im / S₁ ^ 2)
    have he : Real.exp (ex Z.γ x i / S₁ ^ 2)
        ≤ Real.exp (1 / (4 * S₁ ^ 2)) * Real.exp (-((Z.γ i).re - x) ^ 2 / S₁ ^ 2) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      have hb := abs_lt.mp (Z.strip i)
      have hS : 0 < S₁ ^ 2 := by positivity
      have hex : ex Z.γ x i ≤ 1 / 4 - ((Z.γ i).re - x) ^ 2 := by unfold ex; nlinarith
      calc ex Z.γ x i / S₁ ^ 2 ≤ (1 / 4 - ((Z.γ i).re - x) ^ 2) / S₁ ^ 2 :=
            div_le_div_of_nonneg_right hex hS.le
        _ = 1 / (4 * S₁ ^ 2) + -((Z.γ i).re - x) ^ 2 / S₁ ^ 2 := by field_simp; ring
    calc Real.exp (ex Z.γ x i / S₁ ^ 2) * |Real.cos _| * Real.exp (-((x - c) ^ 2) / σ ^ 2)
        ≤ Real.exp (ex Z.γ x i / S₁ ^ 2) * Real.exp (-((x - c) ^ 2) / σ ^ 2) := by
          gcongr; exact mul_le_of_le_one_right (Real.exp_pos _).le hc
      _ ≤ _ := by rw [← mul_assoc]; gcongr
  have hsum : Summable fun i => ∫ x : ℝ,
      ‖kterm Z.γ S₁ x i * Real.exp (-((x - c) ^ 2) / σ ^ 2)‖ := by
    refine Summable.of_nonneg_of_le (fun i => MeasureTheory.integral_nonneg fun x => norm_nonneg _)
      (fun i => ?_) ((summable_gauss Z ((Real.sqrt (S₁ ^ 2 + σ ^ 2)) ^ 2)⁻¹ c
        (by positivity)).mul_left (Real.exp (1 / (4 * S₁ ^ 2))
          * (Real.sqrt Real.pi * S₁ * σ / Real.sqrt (S₁ ^ 2 + σ ^ 2))))
    have hint := gauss_integrable S₁ σ c h₁ hσ (((Z.γ i).re : ℝ) : ℂ)
    refine (MeasureTheory.integral_mono (hFint i).norm
      ((hint.re.congr (Filter.Eventually.of_forall fun x => by
        simp only [RCLike.re_to_complex])).const_mul _) (hnorm i)).trans (le_of_eq ?_)
    rw [MeasureTheory.integral_const_mul]
    have h2 : ∫ x : ℝ, (Complex.exp (-((((Z.γ i).re : ℝ) : ℂ) - x) ^ 2 / (S₁ : ℂ) ^ 2)
          * ((Real.exp (-((x - c) ^ 2) / σ ^ 2) : ℝ) : ℂ)).re
        = (Real.sqrt Real.pi * S₁ * σ / Real.sqrt (S₁ ^ 2 + σ ^ 2))
          * Real.exp (-(((Z.γ i).re - c) ^ 2) * ((Real.sqrt (S₁ ^ 2 + σ ^ 2)) ^ 2)⁻¹) := by
      have hre := integral_re hint
      simp only [RCLike.re_to_complex] at hre
      have hval := hre.trans (congrArg Complex.re (gauss_conv S₁ σ c h₁ hσ _))
      rw [Complex.re_ofReal_mul] at hval
      rw [hval]
      congr 1
      rw [show -((((Z.γ i).re : ℝ) : ℂ) - (c : ℂ)) ^ 2
          / ((Real.sqrt (S₁ ^ 2 + σ ^ 2) : ℝ) : ℂ) ^ 2
          = ((-(((Z.γ i).re - c) ^ 2) * ((Real.sqrt (S₁ ^ 2 + σ ^ 2)) ^ 2)⁻¹ : ℝ) : ℂ) by
            push_cast; ring,
        ← Complex.ofReal_exp, Complex.ofReal_re]
    rw [h2]; ring
  -- Fubini–Tonelli and the closed form
  have hint_eq : ∫ c' : ℝ, k Z.γ S₁ c' * Real.exp (-((c' - c) ^ 2) / σ ^ 2)
      = ∑' i, ∫ x : ℝ, kterm Z.γ S₁ x i * Real.exp (-((x - c) ^ 2) / σ ^ 2) := by
    rw [MeasureTheory.integral_tsum_of_summable_integral_norm hFint hsum]
    congr 1; funext x
    rw [k_eq_tsum_kterm, tsum_mul_right]
  rw [hint_eq]
  simp_rw [hFi]
  rw [tsum_mul_left, ← k_eq_tsum_kterm]
  field_simp

/-- **Corollary H.1.** Positivity propagates to larger widths. -/
theorem propagation (Z : Spectrum ι) (S₁ S₂ : ℝ) (h₁ : 0 < S₁) (h₁₂ : S₁ < S₂)
    (hpos : ∀ c, 0 ≤ k Z.γ S₁ c) : ∀ c, 0 ≤ k Z.γ S₂ c := by
  intro c
  have hσ : 0 < Real.sqrt (S₂ ^ 2 - S₁ ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  have hS₂ : Real.sqrt (S₁ ^ 2 + (Real.sqrt (S₂ ^ 2 - S₁ ^ 2)) ^ 2) = S₂ := by
    rw [Real.sq_sqrt (by nlinarith), add_sub_cancel, Real.sqrt_sq (by linarith)]
  rw [← hS₂, emergence_semigroup Z S₁ _ c h₁ hσ]
  apply mul_nonneg
  · positivity
  · exact MeasureTheory.integral_nonneg (fun c' => mul_nonneg (hpos c') (Real.exp_pos _).le)

/-! ## The explicit formula as a named hypothesis

Weil's explicit formula is not in Mathlib. It enters here as the hypothesis `ExplicitFormula`,
for the translates only: for `h(r) = e^{−(r−c)²/S²}`,
`Σ_ρ h(γ_ρ) = h(i/2) + h(−i/2) + (1/2π) ∫ h(r) Re ψ(¼ + ir/2) dr − (S/2√π) log π
  − (S/√π) Σ_n Λ(n) n^{−1/2} e^{−S² log² n/4} cos(c log n)`.
It was checked against the true zeros (mpmath, 29 zeros, primes up to 3·10⁵) to `10⁻¹⁵` for
`(S, c) = (1, 20), (1, 14.13), (1.5, 30), (2, 0.7)`. Every statement below that uses it says
so in its hypotheses. -/

/-- The digamma function `ψ = Γ'/Γ`. -/
def digammaC (z : ℂ) : ℂ := deriv Complex.Gamma z / Complex.Gamma z

/-- The weight of `n` in the prime side for the translate of width `S` at `c`:
`Λ(n) n^{−1/2} e^{−S² log² n/4} cos(c log n)`. -/
def primeTerm (S c : ℝ) (n : ℕ) : ℝ :=
  ArithmeticFunction.vonMangoldt n / Real.sqrt n * Real.exp (-(S ^ 2 * Real.log n ^ 2) / 4)
    * Real.cos (c * Real.log n)

/-- The archimedean term `(1/2π) ∫ e^{−(r−c)²/S²} Re ψ(¼ + ir/2) dr`. -/
def archTerm (S c : ℝ) : ℝ :=
  1 / (2 * Real.pi) * ∫ r : ℝ, Real.exp (-((r - c) / S) ^ 2) * (digammaC (1 / 4 + I * (r / 2))).re

/-- The poles: `h(i/2) + h(−i/2) = 2 Re e^{−(i/2 − c)²/S²}`. -/
def poleTerm (S c : ℝ) : ℝ := 2 * (Complex.exp (-(((I / 2 : ℂ) - c) / S) ^ 2)).re

/-- The prime constant `B(S) = Σ_n Λ(n) n^{−1/2} e^{−S² log² n/4}` (the prime weights at `c = 0`). -/
def primeB (S : ℝ) : ℝ := ∑' n : ℕ, primeTerm S 0 n

/-- **The explicit formula for the translates** (Weil), as a named hypothesis: the prime series
converges and the smoothed density of every translate is computed from the poles, the archimedean place
and the primes. Classical; not in Mathlib. -/
structure ExplicitFormula (Z : Spectrum ι) : Prop where
  formula : ∀ S : ℝ, 0 < S → ∀ c : ℝ, ∃ P : ℝ, HasSum (primeTerm S c) P ∧
    k Z.γ S c = poleTerm S c + archTerm S c
      - S / (2 * Real.sqrt Real.pi) * Real.log Real.pi - S / Real.sqrt Real.pi * P

lemma primeTerm_le (S c : ℝ) (n : ℕ) : primeTerm S c n ≤ primeTerm S 0 n := by
  unfold primeTerm
  rw [zero_mul, Real.cos_zero, mul_one]
  have h0 : 0 ≤ ArithmeticFunction.vonMangoldt n / Real.sqrt n
      * Real.exp (-(S ^ 2 * Real.log n ^ 2) / 4) :=
    mul_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _))
      (Real.exp_pos _).le
  exact mul_le_of_le_one_right h0 (Real.cos_le_one _)

/-- **Theorem P (i), translates** (under the explicit formula): the smoothed density is computed by the
primes, the archimedean place and the poles. -/
theorem smoothedDensity_by_primes (Z : Spectrum ι) (hEF : ExplicitFormula Z) (S : ℝ) (hS : 0 < S)
    (c : ℝ) :
    k Z.γ S c = poleTerm S c + archTerm S c - S / (2 * Real.sqrt Real.pi) * Real.log Real.pi
      - S / Real.sqrt Real.pi * ∑' n : ℕ, primeTerm S c n := by
  obtain ⟨P, hP, hk⟩ := hEF.formula S hS c
  rw [hk, hP.tsum_eq]

/-- **Theorem W, structural core** (under the explicit formula): the primes, bounded in
absolute value, cost at most `(S/√π) B(S)`:
`k_S(c) ≥ poles + archimedean − (S/2√π) log π − (S/√π) B(S)`. The quantitative part of
Theorem W (the lower bound of the archimedean term by Binet's formula, and the value
`S_W = 0.5384…`) is not formalised. -/
theorem k_ge_explicit (Z : Spectrum ι) (hEF : ExplicitFormula Z) (S : ℝ) (hS : 0 < S)
    (c : ℝ) :
    poleTerm S c + archTerm S c - S / (2 * Real.sqrt Real.pi) * Real.log Real.pi
      - S / Real.sqrt Real.pi * primeB S ≤ k Z.γ S c := by
  obtain ⟨P, hP, hk⟩ := hEF.formula S hS c
  obtain ⟨P₀, hP₀, -⟩ := hEF.formula S hS 0
  have hle : P ≤ P₀ := hasSum_le (primeTerm_le S c) hP hP₀
  have hB : primeB S = P₀ := hP₀.tsum_eq
  rw [hk, hB]
  have : 0 ≤ S / Real.sqrt Real.pi := by positivity
  nlinarith

/-! ## Theorem W, quantitative part (under `ExplicitFormula` and `BinetBound`) -/

lemma binet_digamma_conj (z : ℂ) : digammaC (starRingEnd ℂ z) = starRingEnd ℂ (digammaC z) := by
  unfold digammaC
  have hG : (starRingEnd ℂ) ∘ Complex.Gamma ∘ (starRingEnd ℂ) = Complex.Gamma := by
    funext s; simp [Function.comp, Complex.Gamma_conj]
  have hd : deriv Complex.Gamma (starRingEnd ℂ z) = starRingEnd ℂ (deriv Complex.Gamma z) := by
    conv_lhs => rw [← hG]
    rw [deriv_conj_conj]
    simp
  rw [hd, Complex.Gamma_conj, map_div₀]

lemma binet_re_neg (y : ℝ) :
    (digammaC (1 / 4 + I * ((-y : ℝ) : ℂ))).re = (digammaC (1 / 4 + I * (y : ℂ))).re := by
  have : (1 / 4 + I * ((-y : ℝ) : ℂ)) = starRingEnd ℂ (1 / 4 + I * (y : ℂ)) := by
    apply Complex.ext <;> simp
  rw [this, binet_digamma_conj, Complex.conj_re]

lemma binet_digamma_contOn : ContinuousOn digammaC {z : ℂ | 0 < z.re} := by
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hdiff : DifferentiableOn ℂ Complex.Gamma {z : ℂ | 0 < z.re} := by
    intro z hz
    refine (Complex.differentiableAt_Gamma z ?_).differentiableWithinAt
    intro m hm
    have : (0 : ℝ) < z.re := hz
    rw [hm] at this
    simp at this
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have ha := hdiff.analyticOnNhd hopen
  unfold digammaC
  exact ha.deriv.continuousOn.div ha.continuousOn
    (fun z hz => Complex.Gamma_ne_zero_of_re_pos hz)

lemma binet_cont : Continuous fun y : ℝ => (digammaC (1 / 4 + I * (y : ℂ))).re := by
  have h := binet_digamma_contOn.comp_continuous
    (f := fun y : ℝ => (1 / 4 + I * (y : ℂ))) (by fun_prop) (fun y => by
      show (0 : ℝ) < (1 / 4 + I * (y : ℂ)).re
      simp)
  exact Complex.continuous_re.comp h

/-- `a_ψ = max_{0 ≤ y ≤ 1} |Re ψ(¼ + iy)|`. -/
def aPsi : ℝ := sSup ((fun y : ℝ => |(digammaC (1 / 4 + I * (y : ℂ))).re|) '' Set.Icc 0 1)

lemma binet_aPsi_le {y : ℝ} (hy : |y| ≤ 1) : |(digammaC (1 / 4 + I * (y : ℂ))).re| ≤ aPsi := by
  have hbdd : BddAbove ((fun y : ℝ => |(digammaC (1 / 4 + I * (y : ℂ))).re|) '' Set.Icc 0 1) :=
    (isCompact_Icc.image (continuous_abs.comp binet_cont)).bddAbove
  rcases le_total 0 y with h | h
  · exact le_csSup hbdd ⟨y, ⟨h, (abs_le.mp hy).2⟩, rfl⟩
  · rw [← binet_re_neg]
    exact le_csSup hbdd ⟨-y, ⟨by linarith, by linarith [(abs_le.mp hy).1]⟩, rfl⟩

lemma binet_aPsi_nonneg : 0 ≤ aPsi :=
  (abs_nonneg _).trans (binet_aPsi_le (y := 0) (by simp))

/-- The poles contribute at least `−2 e^{(1/4 − c²)/S²}`. -/
lemma binet_pole_ge (S c : ℝ) : -2 * Real.exp ((1 / 4 - c ^ 2) / S ^ 2) ≤ poleTerm S c := by
  unfold poleTerm
  rw [Complex.exp_re]
  have hre : (-(((I / 2 : ℂ) - c) / S) ^ 2).re = (1 / 4 - c ^ 2) / S ^ 2 := by
    rw [div_pow, ← neg_div, ← Complex.ofReal_pow, Complex.div_ofReal_re]
    congr 1
    simp [sq]
    ring
  rw [hre]
  have := Real.neg_one_le_cos ((-(((I / 2 : ℂ) - c) / S) ^ 2).im)
  have hp := Real.exp_pos ((1 / 4 - c ^ 2) / S ^ 2)
  nlinarith

/-- `y ↦ Re ψ(¼ + iy)`. -/
def binetG (y : ℝ) : ℝ := (digammaC (1 / 4 + I * (y : ℂ))).re

/-- **Binet's bound** (classical; not in Mathlib): for `y ≥ 1`,
`log y − 1/(2y) ≤ Re ψ(¼ + iy) ≤ log(1 + y) + 1`. Stated here as a structure, and **proved** in the companion
file `A04_01_AnalyticBounds.lean` (`ClauseC.binetBound`): the statements that still carry it as a hypothesis hold under
`ExplicitFormula` alone. -/
structure BinetBound : Prop where
  lower : ∀ y : ℝ, 1 ≤ y → Real.log y - 1 / (2 * y) ≤ (digammaC (1 / 4 + I * (y : ℂ))).re
  upper : ∀ y : ℝ, 1 ≤ y → (digammaC (1 / 4 + I * (y : ℂ))).re ≤ Real.log (1 + y) + 1

/-- The complementary error function `erfc x = (2/√π) ∫_x^∞ e^{−t²} dt` (not in Mathlib). -/
def erfcB (x : ℝ) : ℝ := 2 / Real.sqrt Real.pi * ∫ t in Set.Ioi x, Real.exp (-t ^ 2)

lemma erfcB_nonneg (x : ℝ) : 0 ≤ erfcB x := by
  unfold erfcB
  exact mul_nonneg (by positivity)
    (MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun t _ => (Real.exp_pos _).le)

lemma binetG_abs (y : ℝ) : binetG |y| = binetG y := by
  unfold binetG
  rcases le_total 0 y with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, binet_re_neg]

lemma binetG_ge (hB : BinetBound) (y : ℝ) : -(aPsi + 1) ≤ binetG y := by
  have ha := binet_aPsi_nonneg
  rcases le_total |y| 1 with h | h
  · have := (abs_le.mp (binet_aPsi_le h)).1
    unfold binetG; linarith
  · rw [← binetG_abs]
    have hl := hB.lower |y| h
    have h1 : 0 ≤ Real.log |y| := Real.log_nonneg h
    have h2 : 1 / (2 * |y|) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    unfold binetG; linarith

lemma binetG_le (hB : BinetBound) (y : ℝ) : binetG y ≤ aPsi + 1 + |y| := by
  have ha := binet_aPsi_nonneg
  rcases le_total |y| 1 with h | h
  · have := (abs_le.mp (binet_aPsi_le h)).2
    unfold binetG; linarith [abs_nonneg y]
  · rw [← binetG_abs]
    have hu := hB.upper |y| h
    have h1 := Real.log_le_sub_one_of_pos (show 0 < 1 + |y| by positivity)
    unfold binetG; linarith

lemma binet_integrand (r : ℝ) : (digammaC (1 / 4 + I * ((r : ℂ) / 2))).re = binetG (r / 2) := by
  unfold binetG; push_cast; rfl

/-- Pointwise lower bound of the archimedean integrand: Binet in the window
`|r − c| < κS`, the crude bound `Re ψ ≥ −(a_ψ + 1)` outside. -/
lemma binet_low_le (hB : BinetBound) {S c κ : ℝ} (hc : 2 ≤ c - κ * S) (r : ℝ) :
    (Real.log ((c - κ * S) / 2) - 1 / (c - κ * S)) * Real.exp (-((r - c) / S) ^ 2)
      - (Real.log ((c - κ * S) / 2) - 1 / (c - κ * S) + aPsi + 1)
        * Set.indicator {r : ℝ | κ * S ≤ |r - c|} (fun r => Real.exp (-((r - c) / S) ^ 2)) r
      ≤ Real.exp (-((r - c) / S) ^ 2) * binetG (r / 2) := by
  have hp := Real.exp_pos (-((r - c) / S) ^ 2)
  by_cases hr : κ * S ≤ |r - c|
  · rw [Set.indicator_of_mem (show r ∈ {r : ℝ | κ * S ≤ |r - c|} from hr)]
    have := mul_le_mul_of_nonneg_left (binetG_ge hB (r / 2)) hp.le
    nlinarith
  · rw [Set.indicator_of_notMem (show r ∉ {r : ℝ | κ * S ≤ |r - c|} from hr), mul_zero, sub_zero]
    have hlt : c - κ * S < r := by
      have := neg_abs_le (r - c); push Not at hr; linarith
    have hy : 1 ≤ r / 2 := by linarith
    have hl := hB.lower (r / 2) hy
    rw [show 2 * (r / 2) = r by ring] at hl
    have h1 : Real.log ((c - κ * S) / 2) ≤ Real.log (r / 2) :=
      Real.log_le_log (by linarith) (by linarith)
    have h2 : 1 / r ≤ 1 / (c - κ * S) := one_div_le_one_div_of_le (by linarith) hlt.le
    have hL : Real.log ((c - κ * S) / 2) - 1 / (c - κ * S) ≤ binetG (r / 2) := by
      unfold binetG; linarith
    have := mul_le_mul_of_nonneg_left hL hp.le
    linarith

lemma binet_gauss_eq (S c r : ℝ) :
    Real.exp (-((r - c) / S) ^ 2) = Real.exp (-(S ^ 2)⁻¹ * (r - c) ^ 2) := by
  rw [div_pow]; ring_nf

lemma binet_int_h {S : ℝ} (hS : 0 < S) (c : ℝ) :
    ∫ r : ℝ, Real.exp (-((r - c) / S) ^ 2) = S * Real.sqrt Real.pi := by
  simp_rw [binet_gauss_eq]
  have := MeasureTheory.integral_sub_right_eq_self (μ := MeasureTheory.volume)
    (fun x : ℝ => Real.exp (-(S ^ 2)⁻¹ * x ^ 2)) c
  simp only at this
  rw [this, integral_gaussian, div_inv_eq_mul, Real.sqrt_mul Real.pi_pos.le,
    Real.sqrt_sq hS.le, mul_comm]

lemma binet_int_tail {S : ℝ} (hS : 0 < S) {κ : ℝ} (hκ : 0 < κ) (c : ℝ) :
    ∫ r : ℝ, Set.indicator {r : ℝ | κ * S ≤ |r - c|} (fun r => Real.exp (-((r - c) / S) ^ 2)) r
      = S * Real.sqrt Real.pi * erfcB κ := by
  set G : ℝ → ℝ := fun u => Set.indicator {u : ℝ | κ ≤ |u|} (fun u => Real.exp (-u ^ 2)) u
    with hGdef
  have e1 : ∀ r : ℝ, Set.indicator {r : ℝ | κ * S ≤ |r - c|}
      (fun r => Real.exp (-((r - c) / S) ^ 2)) r = G ((r - c) / S) := by
    intro r
    have hiff : (κ * S ≤ |r - c|) ↔ κ ≤ |(r - c) / S| := by
      rw [abs_div, abs_of_pos hS, le_div_iff₀ hS]
    simp only [hGdef, Set.indicator_apply, Set.mem_setOf_eq, hiff]
  simp_rw [e1]
  have e2 := MeasureTheory.integral_sub_right_eq_self (μ := MeasureTheory.volume)
    (fun x : ℝ => G (x / S)) c
  simp only at e2
  rw [e2, MeasureTheory.Measure.integral_comp_div G S, abs_of_pos hS, smul_eq_mul]
  have e3 : ∀ u : ℝ, G u = Set.indicator (Set.Ici κ) (fun t => Real.exp (-t ^ 2)) |u| := by
    intro u
    simp only [hGdef, Set.indicator_apply, Set.mem_setOf_eq, Set.mem_Ici, sq_abs]
  simp_rw [e3]
  have e4 := integral_comp_abs
    (f := fun x => Set.indicator (Set.Ici κ) (fun t => Real.exp (-t ^ 2)) x)
  rw [e4, MeasureTheory.setIntegral_indicator measurableSet_Ici]
  have e5 : Set.Ioi (0 : ℝ) ∩ Set.Ici κ = Set.Ici κ := by
    ext t; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ici]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨by linarith, h⟩
  rw [e5, MeasureTheory.integral_Ici_eq_integral_Ioi]
  unfold erfcB
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  field_simp

/-- **Lower bound of the archimedean term** (under Binet's bound), sharp form:
`archTerm S c ≥ (S/2√π)·[L − (L + a_ψ + 1)·erfc κ]`, `L = log((c − κS)/2) − 1/(c − κS)`. -/
theorem binet_arch_ge (hB : BinetBound) {S c κ : ℝ} (hS : 0 < S) (hκ : 0 < κ)
    (hc : 2 ≤ c - κ * S) :
    S / (2 * Real.sqrt Real.pi) * ((Real.log ((c - κ * S) / 2) - 1 / (c - κ * S))
      - (Real.log ((c - κ * S) / 2) - 1 / (c - κ * S) + aPsi + 1) * erfcB κ)
      ≤ archTerm S c := by
  set L := Real.log ((c - κ * S) / 2) - 1 / (c - κ * S) with hL
  have hb : 0 < (S ^ 2)⁻¹ := by positivity
  have hhint : MeasureTheory.Integrable (fun r : ℝ => Real.exp (-((r - c) / S) ^ 2)) := by
    simp_rw [binet_gauss_eq]
    exact (integrable_exp_neg_mul_sq hb).comp_sub_right c
  have hmom : MeasureTheory.Integrable
      (fun r : ℝ => |r - c| * Real.exp (-((r - c) / S) ^ 2)) := by
    have := ((integrable_mul_exp_neg_mul_sq hb).comp_sub_right c).norm
    refine this.congr (Filter.Eventually.of_forall fun r => ?_)
    simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), binet_gauss_eq]
  have hmeas : MeasurableSet {r : ℝ | κ * S ≤ |r - c|} :=
    measurableSet_le measurable_const (by fun_prop)
  have hgc : Continuous fun r : ℝ => binetG (r / 2) := by
    unfold binetG
    exact binet_cont.comp (continuous_id.div_const 2)
  have hFint : MeasureTheory.Integrable
      (fun r : ℝ => Real.exp (-((r - c) / S) ^ 2) * binetG (r / 2)) := by
    refine MeasureTheory.Integrable.mono'
      ((hhint.const_mul (aPsi + 1 + |c| / 2)).add (hmom.const_mul (1 / 2)))
      (((by fun_prop : Continuous fun r : ℝ => Real.exp (-((r - c) / S) ^ 2)).mul hgc)
        |>.aestronglyMeasurable) (Filter.Eventually.of_forall fun r => ?_)
    have hp := Real.exp_pos (-((r - c) / S) ^ 2)
    have hg : |binetG (r / 2)| ≤ aPsi + 1 + |c| / 2 + |r - c| / 2 := by
      have h1 := binetG_ge hB (r / 2)
      have h2 := binetG_le hB (r / 2)
      have h3 : |r / 2| ≤ |c| / 2 + |r - c| / 2 := by
        rw [abs_div, abs_two]
        have := abs_add_le c (r - c)
        rw [show c + (r - c) = r by ring] at this
        linarith
      have ha := binet_aPsi_nonneg
      rw [abs_le]; constructor <;> linarith [abs_nonneg c, abs_nonneg (r - c)]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hp]
    calc Real.exp (-((r - c) / S) ^ 2) * |binetG (r / 2)|
        ≤ Real.exp (-((r - c) / S) ^ 2) * (aPsi + 1 + |c| / 2 + |r - c| / 2) :=
          mul_le_mul_of_nonneg_left hg hp.le
      _ = _ := by simp only [Pi.add_apply]; ring
  have hlowint : MeasureTheory.Integrable (fun r : ℝ =>
      L * Real.exp (-((r - c) / S) ^ 2) - (L + aPsi + 1)
        * Set.indicator {r : ℝ | κ * S ≤ |r - c|} (fun r => Real.exp (-((r - c) / S) ^ 2)) r) :=
    (hhint.const_mul L).sub ((hhint.indicator hmeas).const_mul _)
  have hmono := MeasureTheory.integral_mono hlowint hFint (fun r => binet_low_le hB hc r)
  rw [MeasureTheory.integral_sub (hhint.const_mul L) ((hhint.indicator hmeas).const_mul _),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    binet_int_h hS c, binet_int_tail hS hκ c] at hmono
  unfold archTerm
  simp_rw [binet_integrand]
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hpi2 : Real.pi = Real.sqrt Real.pi ^ 2 := (Real.sq_sqrt Real.pi_pos.le).symm
  have e : S / (2 * Real.sqrt Real.pi) * (L - (L + aPsi + 1) * erfcB κ)
      = 1 / (2 * Real.pi) * (L * (S * Real.sqrt Real.pi)
        - (L + aPsi + 1) * (S * Real.sqrt Real.pi * erfcB κ)) := by
    rw [show (2 * Real.pi) = 2 * Real.sqrt Real.pi ^ 2 by rw [← hpi2]]
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_left hmono (by positivity)

/-- **Theorem W, quantitative part, sharp constants** (under the explicit formula and Binet's
bound): for `κ > 0`, `c − κS ≥ 2`,
`k_S(c) ≥ (S/2√π)·[log((c − κS)/2π) − 2B(S) − 1/(c − κS) − (L + a_ψ + 1)·erfc κ]
  − 2e^{(1/4 − c²)/S²}`, with `L = log((c − κS)/2) − 1/(c − κS)`. -/
theorem binet_theorem_W_sharp (Z : Spectrum ι) (hEF : ExplicitFormula Z) (hB : BinetBound)
    {S c κ : ℝ} (hS : 0 < S) (hκ : 0 < κ) (hc : 2 ≤ c - κ * S) :
    S / (2 * Real.sqrt Real.pi) * (Real.log ((c - κ * S) / (2 * Real.pi)) - 2 * primeB S
      - 1 / (c - κ * S)
      - (Real.log ((c - κ * S) / 2) - 1 / (c - κ * S) + aPsi + 1) * erfcB κ)
      - 2 * Real.exp ((1 / 4 - c ^ 2) / S ^ 2) ≤ k Z.γ S c := by
  have h1 := k_ge_explicit Z hEF S hS c
  have h2 := binet_arch_ge hB hS hκ hc
  have h3 := binet_pole_ge S c
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hlog : Real.log ((c - κ * S) / (2 * Real.pi))
      = Real.log ((c - κ * S) / 2) - Real.log Real.pi := by
    rw [← div_div, Real.log_div (by linarith) Real.pi_pos.ne']
  have hS2 : S / Real.sqrt Real.pi = 2 * (S / (2 * Real.sqrt Real.pi)) := by
    field_simp
  rw [hS2] at h1
  rw [hlog]
  set q := S / (2 * Real.sqrt Real.pi)
  set L := Real.log ((c - κ * S) / 2) - 1 / (c - κ * S)
  have e : q * (Real.log ((c - κ * S) / 2) - Real.log Real.pi - 2 * primeB S - 1 / (c - κ * S)
      - (L + aPsi + 1) * erfcB κ) - 2 * Real.exp ((1 / 4 - c ^ 2) / S ^ 2)
      = q * (L - (L + aPsi + 1) * erfcB κ) + (-2 * Real.exp ((1 / 4 - c ^ 2) / S ^ 2))
        - q * Real.log Real.pi - 2 * q * primeB S := by
    simp only [L]; ring
  rw [e]
  linarith

/-- The error term of Theorem W:
`ε_κ(S, c) = erfc(κ)·(a_ψ + 3 + 2 log(2 + c + κS)) + S e^{−κ²}/√π`. -/
def epsK (κ S c : ℝ) : ℝ :=
  erfcB κ * (aPsi + 3 + 2 * Real.log (2 + c + κ * S)) + S * Real.exp (-κ ^ 2) / Real.sqrt Real.pi

/-- **Corollary Λ (the constant Λ_R).** The smallest width from which every single-translate
smoothed density is nonnegative. RH ⇔ `Λ_R = 0`; unconditionally `Λ_R ≤ S_W = 0.5384…` (Theorems V and
W, certified in balls; not formalised). -/
def LambdaR (γ : ι → ℂ) : ℝ := sInf {S : ℝ | 0 < S ∧ ∀ c, 0 ≤ k γ S c}

/-! # Keystone -/

/-! ## The three implications -/

/-- **The product–heat identity on widths.** The descent `S ↦ S/√k` followed by emergence of squared
width `σ² = S²(1 − 1/k)` (variance `σ²/2`) returns to the width `S`. -/
theorem productHeat_width (S : ℝ) (k : ℕ) (hk : 0 < k) :
    (S / Real.sqrt k) ^ 2 + S ^ 2 * (1 - 1 / (k : ℝ)) = S ^ 2 := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rw [div_pow, Real.sq_sqrt hk'.le]
  field_simp
  ring

/-- **Implication III** (open): for every width and every centre, the smoothed density carried by
emergence is nonnegative. Maxim: *for every emergence, presence and convergence emerge*.
Stated as a `Prop`; it is never asserted in this file. -/
def ImplicationIII (γ : ι → ℂ) : Prop := ∀ S : ℝ, 0 < S → ∀ c : ℝ, 0 ≤ k γ S c

/-- Implication III is equivalent to RH (through Theorem R, `pure_of_k_nonneg`, and
`RH_of_pure`, both proved). This does not prove RH: it says what Implication III is. -/
theorem implicationIII_iff_RH (Z : Spectrum ι) : ImplicationIII Z.γ ↔ RiemannHypothesis :=
  ⟨fun h => RH_of_pure Z (pure_of_k_nonneg Z h),
    fun h S _ c => k_nonneg_of_pure Z.γ (pure_of_RH Z h) S c⟩

/-! ## The Hand: thumb, middle finger, index

The thumb is the lower bound `Λ_P(δ)`: a width at which a deviation `δ` makes a translate
negative (Theorem D / quarter-turn witness). The middle finger is an upper bound `K(S)` of
`k_S` on a window (Convergence: at phase 0 the pair weighs `2e^{δ²/S²}`). The index is the
upper bound `S₀(c)` from which `k_S(c) ≥ 0` (the paper's Theorem W). The Hand at notch `δ` is
closed when `k_S(c) ≥ 0` for all `|c| ≥ H` and `S ≥ 2δ·S₀(|c|)`. Notch `½` is `IsIndex`
(`pincer_half_iff_index`), the paper's Theorem W.

⏩ What Lean proves of notch `½`, and what it does not.
- **Proved, under `ExplicitFormula` alone** (`T16_02_HalfNotchBound.lean`: `half_notch_index`): an index with a CONSTANT `S₀ ≡ S₁`, for any `S₁ > 0`, above the height
  `H = Hhalf S₁ = exp(2·Ahalf S₁)`, where `Ahalf S₁ = Cpsi + log π + 2·primeB S₁ + 4√π/S₁`. `BinetBound` is
  discharged by `ClauseC.binetBound`; `PrimeNumberTheorem` is not used. The route is an archimedean
  bound with no window (`arch_ge_log`, `k_ge_cran`), not Theorem W.
- **Proved, under `ExplicitFormula` alone, a variable index** (`T16_05_VariableNotch.lean`: `half_notch_var_index`),
  above `Hhalf 1`.
- **Proved, the paper's index `S₀(c)` above `max(10³, H(6))`, under `ExplicitFormula` alone** (`SignW.index_W_root`,
  through `EmergenceWSmall.index_W_small`), from the sign enclosing `S₀(c)`; that sign fact is proved without certificate
  (`SignW.signCertificate_W`, every `c ≥ 10³`).
- **Proved, the paper's index from `c = 10³`, under `ExplicitFormula` alone** (`WRange.index_W_all`;
  for ζ with no hypothesis, `WRange.index_W_all_c`, `index_W_zeta_1000`): `k_S(c) > 0` for every
  `S ≥ S₀(c)`, by Lemmas W′, W″ on `[S₀(c), 6]`, Theorem W on `[6, 100]` and the fold beyond.
- **The window in one piece** (`WindowHyp.window_full_cert`): the certified
  range `[S*, S_top]` (`HandClauses.window_of_certificate`) and `S ≥ S_W` (Corollary Λ and strict
  propagation) overlap, since `S_W ≤ S_top`; positivity on the window holds for every `S ≥ S*`, under
  `PlattTrudgian`, `TrudgianS` and the certificates.
- **Nothing here touches RH**: `H(S₁) → ∞` as `S₁ → 0`, so the notches `δ < ½` are not closed at one
  common height. -/

/-- The Hand closed at notch `δ`, above the verified height `H`. -/
def PincerAt (γ : ι → ℂ) (S₀ : ℝ → ℝ) (H δ : ℝ) : Prop :=
  ∀ c : ℝ, H ≤ |c| → ∀ S : ℝ, 2 * δ * S₀ |c| ≤ S → 0 ≤ k γ S c

/-- Paper name: the Hand closed at notch `δ`. -/
abbrev HandClosedAt (γ : ι → ℂ) (S₀ : ℝ → ℝ) (H δ : ℝ) : Prop := PincerAt γ S₀ H δ

/-- The index: `S₀` is an index above height `H` if `k_S(c) ≥ 0` for every `S ≥ S₀(|c|)`. -/
def IsIndex (γ : ι → ℂ) (S₀ : ℝ → ℝ) (H : ℝ) : Prop :=
  ∀ c : ℝ, H ≤ |c| → ∀ S : ℝ, S₀ |c| ≤ S → 0 ≤ k γ S c

/-- The middle finger at width `S`: `K₀` bounds the smoothed density from above on the window `[a, b]`. This is the
form a ball certificate fills (computed outside Lean, at the width it computes). The form for every width, `IsMiddleAll`, is true and never empty (`k_S` is continuous
on a compact), but no certificate fills it: a certificate covers finitely many widths. -/
def IsMiddle (γ : ι → ℂ) (S K₀ a b : ℝ) : Prop :=
  ∀ c ∈ Set.Icc a b, k γ S c ≤ K₀

/-- The middle finger at every width: `K` bounds the smoothed density on `[a, b]` for all `S > 0`. Not fillable by a
certificate; it gives `IsMiddle` at each width (`IsMiddleAll.at`). -/
def IsMiddleAll (γ : ι → ℂ) (K : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ S : ℝ, 0 < S → ∀ c ∈ Set.Icc a b, k γ S c ≤ K S

theorem IsMiddleAll.at {γ : ι → ℂ} {K : ℝ → ℝ} {a b S : ℝ} (h : IsMiddleAll γ K a b) (hS : 0 < S) :
    IsMiddle γ S (K S) a b :=
  fun c hc => h S hS c hc

/-- Notch `½` is the index itself (the paper's Theorem W). This is a definitional identity; an index
exists under `ExplicitFormula`, with a constant `S₀` (`HalfNotchBound.half_notch_index`, see the note above
`PincerAt`). -/
theorem pincer_half_iff_index (γ : ι → ℂ) (S₀ : ℝ → ℝ) (H : ℝ) :
    PincerAt γ S₀ H (1 / 2) ↔ IsIndex γ S₀ H := by
  have e : ∀ x : ℝ, 2 * (1 / 2) * x = x := fun x => by ring
  simp only [PincerAt, IsIndex, e]

/-- **The index in 8R (exact identity; an exact reformulation of Theorem W's bracket, not a new result).** With `L = log((c − κS)/2π) > 0`,
`R' = 1/L`, `u = 1/(c − κS)` and `ε = ε_κ`, the bracket of Theorem W vanishes exactly when
`8R'(B + u + ε/2) = 4`. -/
theorem index_8R (L B u ε : ℝ) (hL : 0 < L) :
    L - 2 * B - 2 * u - ε = 0 ↔ 8 * (1 / L) * (B + u + ε / 2) = 4 := by
  have hL' : L ≠ 0 := hL.ne'
  have e : 8 * (1 / L) * (B + u + ε / 2) = 8 * (B + u + ε / 2) / L := by ring
  rw [e, div_eq_iff hL']
  constructor <;> intro h <;> linarith

/-! ## The last Schur complement

Proposition N and the window theorem are not formalised; the best squares of
three follow the last Schur complement. -/

/-- **The last Schur complement.** With a positive pivot, `a x² + 2bxy + cy²` is nonnegative iff the
last pivot `c − b²/a` is. -/
theorem lastSchurComplement_iff_last_pivot (a b c : ℝ) (ha : 0 < a) :
    (∀ x y : ℝ, 0 ≤ a * x ^ 2 + 2 * b * x * y + c * y ^ 2) ↔ 0 ≤ c - b ^ 2 / a := by
  constructor
  · intro h
    have h1 := h (-b / a) 1
    have e : a * (-b / a) ^ 2 + 2 * b * (-b / a) * 1 + c * 1 ^ 2 = c - b ^ 2 / a := by
      field_simp
      ring
    linarith
  · intro h x y
    have key : a * x ^ 2 + 2 * b * x * y + c * y ^ 2
        = a * (x + b / a * y) ^ 2 + (c - b ^ 2 / a) * y ^ 2 := by
      field_simp
      ring
    rw [key]
    have h1 : 0 ≤ a * (x + b / a * y) ^ 2 := mul_nonneg ha.le (sq_nonneg _)
    have h2 : 0 ≤ (c - b ^ 2 / a) * y ^ 2 := mul_nonneg h (sq_nonneg y)
    linarith

/-! ## The best squares of three (Proposition 7.4.a)

A banded symmetric form (`M i j = 0` for `|i − j| ≥ 3`) is positive semidefinite on the first
`n` terms iff it is a sum of positive semidefinite blocks on three consecutive terms. Hence
the largest `τ` for which `M − τ I` is a sum of such blocks is the smallest eigenvalue. Proof:
eliminate the last term (Schur complement, the step of `LDLᵀ`); the band is preserved. -/

/-- The quadratic form of `M` on the first `N` terms. -/
def qform (N : ℕ) (M : ℕ → ℕ → ℝ) (x : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, M i j * x i * x j

lemma qform_two (N : ℕ) (M : ℕ → ℕ → ℝ) (i n : ℕ) (_hin : i ≠ n) (hi : i < N) (hn : n < N)
    (t : ℝ) :
    qform N M (fun a => t * (if a = i then 1 else 0) + (if a = n then 1 else 0))
      = t ^ 2 * M i i + t * M i n + t * M n i + M n n := by
  unfold qform
  simp only [mul_add, add_mul, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_range, hi, hn, if_true, ite_mul, zero_mul]
  ring

lemma qform_one (N : ℕ) (M : ℕ → ℕ → ℝ) (n : ℕ) (hn : n < N) :
    qform N M (fun a => if a = n then 1 else 0) = M n n := by
  unfold qform
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_range, hn, if_true]

/-- Splitting off the last term. -/
lemma qform_succ (n : ℕ) (M : ℕ → ℕ → ℝ) (x : ℕ → ℝ) :
    qform (n + 1) M x = qform n M x + (∑ i ∈ Finset.range n, M i n * x i) * x n
      + (∑ j ∈ Finset.range n, M n j * x j) * x n + M n n * x n * x n := by
  unfold qform
  rw [Finset.sum_range_succ]
  simp only [Finset.sum_range_succ]
  rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_mul]
  have e : ∑ j ∈ Finset.range n, M n j * x n * x j = ∑ j ∈ Finset.range n, M n j * x j * x n :=
    Finset.sum_congr rfl fun j _ => by ring
  rw [e]
  ring

/-- The form of a sum of blocks is the sum of their forms. -/
lemma qform_list_sum (N : ℕ) (L : List (ℕ × (ℕ → ℕ → ℝ))) (x : ℕ → ℝ) :
    qform N (fun i j => (L.map fun p => p.2 i j).sum) x = (L.map fun p => qform N p.2 x).sum := by
  induction L with
  | nil => simp [qform]
  | cons p L ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [← ih]
    unfold qform
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring

/-! ## The Zariski site of Spec ℤ ∪ {∞}, on the wheels

The open sets of `Spec ℤ` with the Grothendieck topology of open covers. The prime wheel `p`
is the closed point `(p)`; `offWheel p = D(p)` is its complement; the sieve up to `n` is
`D(n!)`. -/

/-- The wheel site: open sets of `Spec ℤ`, topology of open covers. -/
def wheelZariskiSite : CategoryTheory.GrothendieckTopology (Opens (PrimeSpectrum ℤ)) :=
  Opens.grothendieckTopology (PrimeSpectrum ℤ)

/-- The open set off the prime wheel `p`. -/
def offWheel (p : ℕ) : Opens (PrimeSpectrum ℤ) :=
  PrimeSpectrum.basicOpen (p : ℤ)

/-! ## The Hand Corollary: RH ⇔ the Hand is closed at every notch -/

/-- The Hand closed at every notch gives `k_S(c) ≥ 0` for every width and every `|c| ≥ H`. -/
theorem nonneg_above_of_hand (γ : ι → ℂ) (S₀ : ℝ → ℝ) (H : ℝ) (hS₀ : ∀ c, 0 < S₀ c)
    (hP : ∀ δ : ℝ, 0 < δ → PincerAt γ S₀ H δ) :
    ∀ S : ℝ, 0 < S → ∀ c : ℝ, H ≤ |c| → 0 ≤ k γ S c := by
  intro S hS c hc
  have hpos := hS₀ |c|
  refine hP (S / (2 * S₀ |c|)) (div_pos hS (by linarith)) c hc S ?_
  have : 2 * (S / (2 * S₀ |c|)) * S₀ |c| = S := by field_simp
  exact this.le

/-- **Theorem R above the verified height.** If every zero below height `H` lies on the line
(Platt–Trudgian, classical) and `k_S(c) ≥ 0` for every width and every `|c| ≥ H`, the
spectrum is pure: the witness of Theorem R may be taken at a generic centre above `H`. -/
theorem pure_of_k_nonneg_above (Z : Spectrum ι) (H : ℝ)
    (hbelow : ∀ i, |(Z.γ i).re| < H → (Z.γ i).im = 0)
    (hpos : ∀ S : ℝ, 0 < S → ∀ c : ℝ, H ≤ |c| → 0 ≤ k Z.γ S c) : Pure Z.γ := by
  intro i₀
  by_contra hy
  have hya : 0 < |(Z.γ i₀).im| := abs_pos.mpr hy
  have hH : H ≤ |(Z.γ i₀).re| := by
    by_contra h; push Not at h; exact hy (hbelow i₀ h)
  have hsq : ∀ c, |(Z.γ i₀).re - c| < |(Z.γ i₀).im| →
      ((Z.γ i₀).re - c) ^ 2 < (Z.γ i₀).im ^ 2 := by
    intro c h
    have := pow_lt_pow_left₀ h (abs_nonneg _) two_ne_zero
    rwa [sq_abs, sq_abs] at this
  -- the witness is taken on the side of `x₀` away from `0`, hence above `H`
  rcases le_or_gt 0 (Z.γ i₀).re with hx | hx
  · obtain ⟨c, hc, S, hS, hk⟩ := exists_k_neg Z (Z.γ i₀).re ((Z.γ i₀).re + |(Z.γ i₀).im|)
      (by linarith) i₀ (fun c hc => hsq c (by rw [abs_lt]; constructor <;> linarith [hc.1, hc.2]))
    have : H ≤ |c| := by
      rw [abs_of_nonneg hx] at hH; rw [abs_of_pos (by linarith [hc.1])]; linarith [hc.1]
    exact absurd (hpos S hS c this) (not_le.mpr hk)
  · obtain ⟨c, hc, S, hS, hk⟩ := exists_k_neg Z ((Z.γ i₀).re - |(Z.γ i₀).im|) (Z.γ i₀).re
      (by linarith) i₀ (fun c hc => hsq c (by rw [abs_lt]; constructor <;> linarith [hc.1, hc.2]))
    have : H ≤ |c| := by
      rw [abs_of_neg hx] at hH; rw [abs_of_neg (by linarith [hc.2])]; linarith [hc.2]
    exact absurd (hpos S hS c this) (not_le.mpr hk)

/-- **Hand Corollary** (an exact reformulation of RH notch by notch, through Theorem R and
the verification of Platt and Trudgian; not a new result). Let `H` be a height up to which RH is verified (`hbelow`, classical:
Platt–Trudgian 2021) and `S₀ > 0` the index. RH holds iff the Hand is closed at every notch.
It restates RH notch by notch; the direction `⇒` is immediate (on the line each term of `k` is
positive). Conditional on `pure_of_k_nonneg_above` and `RH_of_pure`. -/
theorem hand_corollary (Z : Spectrum ι) (S₀ : ℝ → ℝ) (H : ℝ) (hS₀ : ∀ c, 0 < S₀ c)
    (hbelow : ∀ i, |(Z.γ i).re| < H → (Z.γ i).im = 0) :
    RiemannHypothesis ↔ ∀ δ : ℝ, 0 < δ → HandClosedAt Z.γ S₀ H δ := by
  constructor
  · intro h δ _
    unfold HandClosedAt PincerAt
    intro c _ S _
    exact k_nonneg_of_pure Z.γ (pure_of_RH Z h) S c
  · intro hP
    exact RH_of_pure Z (pure_of_k_nonneg_above Z H hbelow (nonneg_above_of_hand Z.γ S₀ H hS₀ hP))

/-! ## Analytic content of the Hand and middle-finger theorems -/

section Final2

section HandCount

/-- **Summation by parts against an affine count (general lemma).** Let `φ ≥ 0` decrease on
`[y₀, ∞)` and let `I` be a "tail functional" of `φ`: `I ≥ 0` and `(b − a)·φ(b) ≤ I(a) − I(b)`
for `y₀ ≤ a ≤ b` (e.g. `I(a) = ∫_a^∞ φ`). If the points `y i ≥ y₀` (`i ∈ s`, with
multiplicity) satisfy the count `#{i : y i ≤ z} ≤ D(z − y₀) + A` for all `z ≥ y₀`, then
`Σ φ(y i) ≤ A·φ(y₀) + D·I(y₀)`. -/
theorem hc_sum_antitone_le {κ : Type*} [DecidableEq κ] (φ Ifn : ℝ → ℝ) (D : ℝ) (hD : 0 ≤ D)
    (y : κ → ℝ) :
    ∀ (n : ℕ) (s : Finset κ) (y₀ A : ℝ), s.card = n → 0 ≤ A →
      AntitoneOn φ (Set.Ici y₀) → (∀ x, y₀ ≤ x → 0 ≤ φ x) → (∀ x, y₀ ≤ x → 0 ≤ Ifn x) →
      (∀ a b, y₀ ≤ a → a ≤ b → (b - a) * φ b ≤ Ifn a - Ifn b) →
      (∀ i ∈ s, y₀ ≤ y i) →
      (∀ z, y₀ ≤ z → (((s.filter (fun i => y i ≤ z)).card : ℕ) : ℝ) ≤ D * (z - y₀) + A) →
      ∑ i ∈ s, φ (y i) ≤ A * φ y₀ + D * Ifn y₀ := by
  intro n
  induction n with
  | zero =>
    intro s y₀ A hs hA _ hφ0 hI0 _ _ _
    rw [Finset.card_eq_zero.mp hs, Finset.sum_empty]
    exact add_nonneg (mul_nonneg hA (hφ0 y₀ le_rfl)) (mul_nonneg hD (hI0 y₀ le_rfl))
  | succ n ih =>
    intro s y₀ A hs hA hφ hφ0 hI0 hI hy hcount
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image s y hne
    set y₁ := y m with hy₁
    have hy₀₁ : y₀ ≤ y₁ := hy m hm
    -- the count at `y₁` contains `m`
    have hc1 := hcount y₁ hy₀₁
    have hmem : m ∈ s.filter (fun i => y i ≤ y₁) := Finset.mem_filter.mpr ⟨hm, le_rfl⟩
    have hpos : (1 : ℝ) ≤ ((s.filter (fun i => y i ≤ y₁)).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨m, hmem⟩
    set A' := D * (y₁ - y₀) + A - 1 with hA'
    have hA'0 : 0 ≤ A' := by rw [hA']; linarith
    have hcard' : (s.erase m).card = n := by rw [Finset.card_erase_of_mem hm]; omega
    have key := ih (s.erase m) y₁ A' hcard' hA'0
      (hφ.mono (Set.Ici_subset_Ici.mpr hy₀₁)) (fun x hx => hφ0 x (hy₀₁.trans hx))
      (fun x hx => hI0 x (hy₀₁.trans hx))
      (fun a b ha hab => hI a b (hy₀₁.trans ha) hab)
      (fun i hi => hmin i (Finset.mem_of_mem_erase hi))
      (by
        intro z hz
        have hc := hcount z (hy₀₁.trans hz)
        have hf : (s.erase m).filter (fun i => y i ≤ z)
            = (s.filter (fun i => y i ≤ z)).erase m := by
          ext i; simp [Finset.mem_filter, Finset.mem_erase]; tauto
        have hmz : m ∈ s.filter (fun i => y i ≤ z) := Finset.mem_filter.mpr ⟨hm, hz⟩
        rw [hf, Finset.card_erase_of_mem hmz]
        have h1 : 1 ≤ (s.filter (fun i => y i ≤ z)).card := Finset.card_pos.mpr ⟨m, hmz⟩
        rw [Nat.cast_sub h1]
        rw [hA']; push_cast; linarith)
    rw [← Finset.add_sum_erase s _ hm]
    have hφ1 : φ y₁ ≤ φ y₀ := hφ (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hy₀₁) hy₀₁
    have hI1 := hI y₀ y₁ le_rfl hy₀₁
    have e : φ y₁ + (A' * φ y₁ + D * Ifn y₁)
        = A * φ y₁ + D * ((y₁ - y₀) * φ y₁ + Ifn y₁) := by rw [hA']; ring
    calc φ (y m) + ∑ x ∈ s.erase m, φ (y x)
        ≤ φ y₁ + (A' * φ y₁ + D * Ifn y₁) := by rw [← hy₁]; linarith
      _ = A * φ y₁ + D * ((y₁ - y₀) * φ y₁ + Ifn y₁) := e
      _ ≤ A * φ y₀ + D * Ifn y₀ := by
          have := mul_le_mul_of_nonneg_left hφ1 hA
          have := mul_le_mul_of_nonneg_left (show (y₁ - y₀) * φ y₁ + Ifn y₁ ≤ Ifn y₀ by linarith) hD
          linarith

/-! ### The counting hypotheses (classical inputs, named) -/

/-- **Trudgian's count, in the paper's form.** On the ordinate range `[a, b]`, every ordinate
window `[α, β]` holds at most `D(β − α) + A` zeros, counted with multiplicity (any finite
family of indices whose ordinates lie in the window has at most that many elements). In the
paper `A = 2E(T) + 1` and `D = D(T) = log(T/2π)/2π + 1/T`, from `N(T) = ϑ(T)/π + 1 + S(T)` and
`|S(T)| ≤ E(T)` (Trudgian 2014), with `θ'/π ≤ D` on the range. -/
def TrudgianCount (γ : ι → ℂ) (a b D A : ℝ) : Prop :=
  ∀ α β : ℝ, a ≤ α → α ≤ β → β ≤ b → ∀ s : Finset ι,
    (∀ i ∈ s, α ≤ (γ i).re ∧ (γ i).re ≤ β) → (s.card : ℝ) ≤ D * (β - α) + A

/-- **The unit-slab count for the far tail.** Around the centre `c`, the slab of distances
`[Y + j, Y + j + 1)` holds at most `N j` zeros (both sides, conjugates included). In the paper
`Y = 20` and `N j = 4(log 2c + log(1 + j) + 8)`. -/
def SlabCount (γ : ι → ℂ) (c Y : ℝ) (N : ℕ → ℝ) : Prop :=
  ∀ (j : ℕ) (s : Finset ι), (∀ i ∈ s, Y + j ≤ |(γ i).re - c| ∧ |(γ i).re - c| < Y + j + 1) →
    (s.card : ℝ) ≤ N j

/-- The weight bound of one zero at distance `y`: `e^{(1/4 − y²)/S²}`. -/
def hcPhi (S y : ℝ) : ℝ := Real.exp ((1 / 4 - y ^ 2) / S ^ 2)

/-- Its tail integral: `e^{1/(4S²)}·(S√π/2)·erfc(a/S)` (`= ∫_a^∞ e^{(1/4 − y²)/S²} dy`). -/
def hcTail (S a : ℝ) : ℝ :=
  Real.exp (1 / (4 * S ^ 2)) * (S * Real.sqrt Real.pi / 2) * erfcB (a / S)

/-- `Φ` for a general weight `φ` and tail functional `I`: `A·φ(y₀) + D·I(y₀)`. -/
def handPhiG (φ Ifn : ℝ → ℝ) (D A y₀ : ℝ) : ℝ := A * φ y₀ + D * Ifn y₀

/-- The paper's `Φ(y₀) = (2E+1)e^{(1/4−y₀²)/S²} + D e^{1/(4S²)}(S√π/2) erfc(y₀/S)`
(with `A = 2E + 1`). -/
def handPhi (S D A y₀ : ℝ) : ℝ := handPhiG (hcPhi S) (hcTail S) D A y₀

/-- The tail `R = Σ_j N_j φ(Y + j)` (paper: `φ(y) = e^{(1/4 − y²)/S²}`, `Y = 20`). -/
def handTail (φ : ℝ → ℝ) (Y : ℝ) (N : ℕ → ℝ) : ℝ := ∑' j : ℕ, N j * φ (Y + j)

lemma hcPhi_pos (S y : ℝ) : 0 < hcPhi S y := Real.exp_pos _

lemma hcPhi_anti (S : ℝ) : AntitoneOn (hcPhi S) (Set.Ici 0) := by
  intro a ha b hb hab
  unfold hcPhi
  apply Real.exp_le_exp.mpr
  apply div_le_div_of_nonneg_right _ (sq_nonneg S)
  have : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ha hab 2
  linarith

lemma hcTail_nonneg (S a : ℝ) (hS : 0 < S) : 0 ≤ hcTail S a := by
  unfold hcTail
  have := erfcB_nonneg (a / S)
  positivity

lemma hcTail_sub (S a b : ℝ) (hS : 0 < S) (ha : 0 ≤ a) (hab : a ≤ b) :
    (b - a) * hcPhi S b ≤ hcTail S a - hcTail S b := by
  have hint : MeasureTheory.Integrable (fun u : ℝ => Real.exp (-u ^ 2)) := by
    simpa using integrable_exp_neg_mul_sq (b := 1) one_pos
  have hab' : a / S ≤ b / S := div_le_div_of_nonneg_right hab hS.le
  have hdiff : erfcB (a / S) - erfcB (b / S)
      = 2 / Real.sqrt Real.pi * ∫ u in (a / S)..(b / S), Real.exp (-u ^ 2) := by
    unfold erfcB
    rw [← mul_sub, intervalIntegral.integral_Ioi_sub_Ioi hint.integrableOn hab']
  have hlow : (b / S - a / S) * Real.exp (-(b / S) ^ 2)
      ≤ ∫ u in (a / S)..(b / S), Real.exp (-u ^ 2) := by
    have h := intervalIntegral.integral_mono_on (f := fun _ : ℝ => Real.exp (-(b / S) ^ 2)) hab' intervalIntegrable_const
      hint.intervalIntegrable (fun u hu => by
        apply Real.exp_le_exp.mpr
        have h0 : 0 ≤ u := le_trans (div_nonneg ha hS.le) hu.1
        have : u ^ 2 ≤ (b / S) ^ 2 := pow_le_pow_left₀ h0 hu.2 2
        show -(b / S) ^ 2 ≤ -u ^ 2
        linarith)
    rwa [intervalIntegral.integral_const, smul_eq_mul] at h
  have hsq : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have e1 : hcTail S a - hcTail S b
      = Real.exp (1 / (4 * S ^ 2)) * S * ∫ u in (a / S)..(b / S), Real.exp (-u ^ 2) := by
    unfold hcTail
    rw [show Real.exp (1 / (4 * S ^ 2)) * (S * Real.sqrt Real.pi / 2) * erfcB (a / S)
        - Real.exp (1 / (4 * S ^ 2)) * (S * Real.sqrt Real.pi / 2) * erfcB (b / S)
        = Real.exp (1 / (4 * S ^ 2)) * (S * Real.sqrt Real.pi / 2)
          * (erfcB (a / S) - erfcB (b / S)) by ring, hdiff]
    field_simp
  have e2 : (b - a) * hcPhi S b
      = Real.exp (1 / (4 * S ^ 2)) * S * ((b / S - a / S) * Real.exp (-(b / S) ^ 2)) := by
    unfold hcPhi
    have : (1 / 4 - b ^ 2) / S ^ 2 = 1 / (4 * S ^ 2) + -(b / S) ^ 2 := by
      field_simp; ring
    rw [this, Real.exp_add]
    field_simp
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_left hlow (by positivity)

/-! ### Bounding the contribution of one zero -/

lemma kterm_le_hcPhi (Z : Spectrum ι) (S c : ℝ) (hS : S ≠ 0) (i : ι) :
    |kterm Z.γ S c i| ≤ hcPhi S |(Z.γ i).re - c| := by
  rw [kterm_eq Z.γ S c hS i, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hc := Real.abs_cos_le_one (2 * ((Z.γ i).re - c) * (Z.γ i).im / S ^ 2)
  have h1 : Real.exp (ex Z.γ c i / S ^ 2) ≤ hcPhi S |(Z.γ i).re - c| := by
    unfold hcPhi ex
    apply Real.exp_le_exp.mpr
    apply div_le_div_of_nonneg_right _ (sq_nonneg S)
    have hs := Z.strip i
    have : (Z.γ i).im ^ 2 < 1 / 4 := by
      have := abs_lt.mp hs; nlinarith
    rw [sq_abs]; linarith
  calc Real.exp (ex Z.γ c i / S ^ 2) * |Real.cos _| ≤ Real.exp (ex Z.γ c i / S ^ 2) * 1 :=
        mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le
    _ ≤ _ := by rw [mul_one]; exact h1

lemma summable_kterm (Z : Spectrum ι) (S c : ℝ) (hS : S ≠ 0) : Summable (kterm Z.γ S c) := by
  have hS2 : 0 < S ^ 2 := by positivity
  have hg := (summable_gauss Z (1 / S ^ 2) c (by positivity)).mul_left
    (Real.exp (1 / (4 * S ^ 2)))
  refine hg.of_norm_bounded fun i => ?_
  rw [Real.norm_eq_abs]
  refine (kterm_le_hcPhi Z S c hS i).trans (le_of_eq ?_)
  unfold hcPhi
  rw [← Real.exp_add, sq_abs]
  congr 1
  field_simp
  ring

/-! ### One side: the summation by parts against Trudgian's count -/

/-- One side of the centre: points `y i ∈ [y₀, Y]` under an affine count sum to at most
`Φ(y₀)`. -/
lemma hc_side {κ : Type*} [DecidableEq κ] (φ Ifn : ℝ → ℝ) (hφ : AntitoneOn φ (Set.Ici 0))
    (hφ0 : ∀ x, 0 ≤ x → 0 ≤ φ x) (hI0 : ∀ x, 0 ≤ x → 0 ≤ Ifn x)
    (hI : ∀ a b, 0 ≤ a → a ≤ b → (b - a) * φ b ≤ Ifn a - Ifn b)
    (y : κ → ℝ) (s : Finset κ) (y₀ Y D A : ℝ) (hy₀ : 0 ≤ y₀) (hD : 0 ≤ D) (hA : 0 ≤ A)
    (hy : ∀ i ∈ s, y₀ ≤ y i ∧ y i ≤ Y)
    (hc : ∀ v, y₀ ≤ v → v ≤ Y → ∀ u ⊆ s, (∀ i ∈ u, y i ≤ v) →
      (u.card : ℝ) ≤ D * (v - y₀) + A) :
    ∑ i ∈ s, φ (y i) ≤ handPhiG φ Ifn D A y₀ := by
  unfold handPhiG
  refine hc_sum_antitone_le φ Ifn D hD y s.card s y₀ A rfl hA
    (hφ.mono (Set.Ici_subset_Ici.mpr hy₀)) (fun x hx => hφ0 x (hy₀.trans hx))
    (fun x hx => hI0 x (hy₀.trans hx)) (fun a b ha hab => hI a b (hy₀.trans ha) hab)
    (fun i hi => (hy i hi).1) ?_
  intro z hz
  by_cases hzY : z ≤ Y
  · exact hc z hz hzY _ (Finset.filter_subset (fun i => y i ≤ z) s) (fun i hi => (Finset.mem_filter.mp hi).2)
  · push Not at hzY
    by_cases hY : y₀ ≤ Y
    · have := hc Y hY le_rfl _ (Finset.filter_subset (fun i => y i ≤ z) s)
        (fun i hi => (hy i (Finset.mem_filter.mp hi).1).2)
      have : D * (Y - y₀) ≤ D * (z - y₀) := mul_le_mul_of_nonneg_left (by linarith) hD
      linarith
    · push Not at hY
      have hs : s = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro i hi
        have := hy i hi
        linarith [this.1, this.2]
      subst hs
      simp only [Finset.filter_empty, Finset.card_empty, Nat.cast_zero]
      have : 0 ≤ D * (z - y₀) := mul_nonneg hD (by linarith)
      linarith

/-- The far tail by unit slabs. -/
lemma hc_tail {κ : Type*} [DecidableEq κ] (φ : ℝ → ℝ) (hφ : AntitoneOn φ (Set.Ici 0))
    (hφ0 : ∀ x, 0 ≤ x → 0 ≤ φ x) (d : κ → ℝ) (s : Finset κ) (Y : ℝ) (hY : 0 ≤ Y)
    (N : ℕ → ℝ) (hN0 : ∀ j, 0 ≤ N j)
    (hslab : ∀ (j : ℕ) (u : Finset κ), (∀ i ∈ u, Y + j ≤ d i ∧ d i < Y + j + 1) →
      (u.card : ℝ) ≤ N j)
    (hNs : Summable (fun j : ℕ => N j * φ (Y + j)))
    (hs : ∀ i ∈ s, Y < d i) :
    ∑ i ∈ s, φ (d i) ≤ handTail φ Y N := by
  set f : κ → ℕ := fun i => ⌊d i - Y⌋₊ with hf
  have h1 : ∑ i ∈ s, φ (d i) ≤ ∑ i ∈ s, φ (Y + (f i : ℝ)) := by
    apply Finset.sum_le_sum
    intro i hi
    have hdY : 0 ≤ d i - Y := by linarith [hs i hi]
    have hfl : ((f i : ℕ) : ℝ) ≤ d i - Y := Nat.floor_le hdY
    have h0 : 0 ≤ Y + (f i : ℝ) := by positivity
    exact hφ (Set.mem_Ici.mpr h0) (Set.mem_Ici.mpr (by linarith)) (by linarith)
  have h2 : ∑ i ∈ s, φ (Y + (f i : ℝ))
      = ∑ j ∈ s.image f, ((s.filter (fun i => f i = j)).card : ℝ) * φ (Y + j) := by
    rw [Finset.sum_comp (fun j : ℕ => φ (Y + (j : ℝ))) f]
    simp [nsmul_eq_mul]
  have h3 : ∑ j ∈ s.image f, ((s.filter (fun i => f i = j)).card : ℝ) * φ (Y + j)
      ≤ ∑ j ∈ s.image f, N j * φ (Y + j) := by
    apply Finset.sum_le_sum
    intro j _
    apply mul_le_mul_of_nonneg_right _ (hφ0 _ (by positivity))
    apply hslab j
    intro i hi
    obtain ⟨his, hfi⟩ := Finset.mem_filter.mp hi
    have hdY : 0 ≤ d i - Y := by linarith [hs i his]
    have hfl : ((f i : ℕ) : ℝ) ≤ d i - Y := Nat.floor_le hdY
    have hlt : d i - Y < ((f i : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [← hfi]
    constructor <;> linarith
  have h4 : ∑ j ∈ s.image f, N j * φ (Y + j) ≤ handTail φ Y N :=
    hNs.sum_le_tsum _ (fun j _ => mul_nonneg (hN0 j) (hφ0 _ (by positivity)))
  linarith

/-- **The rest of the zeros, bounded.** Around the centre `c`, if every point of the finite
family `s` below `c` is at distance `≥ y₋` and every one above `c` at distance `≥ y₊`, then
`Σ_{i ∈ s} φ(|x_i − c|) ≤ Φ(y₋) + Φ(y₊) + R`. -/
lemma hc_rest {κ : Type*} [DecidableEq κ] (φ Ifn : ℝ → ℝ) (hφ : AntitoneOn φ (Set.Ici 0))
    (hφ0 : ∀ x, 0 ≤ x → 0 ≤ φ x) (hI0 : ∀ x, 0 ≤ x → 0 ≤ Ifn x)
    (hI : ∀ a b, 0 ≤ a → a ≤ b → (b - a) * φ b ≤ Ifn a - Ifn b)
    (x : κ → ℝ) (c ym yp Y D A : ℝ) (N : ℕ → ℝ) (hym : 0 ≤ ym) (hyp : 0 ≤ yp) (hY : 0 ≤ Y)
    (hD : 0 ≤ D) (hA : 0 ≤ A)
    (hcount : ∀ α β : ℝ, c - Y ≤ α → α ≤ β → β ≤ c + Y → ∀ u : Finset κ,
      (∀ i ∈ u, α ≤ x i ∧ x i ≤ β) → (u.card : ℝ) ≤ D * (β - α) + A)
    (hslab : ∀ (j : ℕ) (u : Finset κ), (∀ i ∈ u, Y + j ≤ |x i - c| ∧ |x i - c| < Y + j + 1) →
      (u.card : ℝ) ≤ N j)
    (hNs : Summable (fun j : ℕ => N j * φ (Y + j)))
    (s : Finset κ) (hbelow : ∀ i ∈ s, x i < c → ym ≤ c - x i)
    (habove : ∀ i ∈ s, c ≤ x i → yp ≤ x i - c) :
    ∑ i ∈ s, φ (|x i - c|)
      ≤ handPhiG φ Ifn D A ym + handPhiG φ Ifn D A yp + handTail φ Y N := by
  have hN0 : ∀ j, 0 ≤ N j := fun j => by
    have := hslab j ∅ (by simp); simpa using this
  rw [← Finset.sum_filter_add_sum_filter_not s (fun i => |x i - c| ≤ Y)]
  set s₀ := s.filter (fun i => |x i - c| ≤ Y) with hs₀
  rw [← Finset.sum_filter_add_sum_filter_not s₀ (fun i => x i < c)]
  -- below the centre
  have hB : ∑ i ∈ s₀.filter (fun i => x i < c), φ (|x i - c|) ≤ handPhiG φ Ifn D A ym := by
    have e : ∀ i ∈ s₀.filter (fun i => x i < c), φ (|x i - c|) = φ (c - x i) := by
      intro i hi
      have := (Finset.mem_filter.mp hi).2
      rw [abs_of_neg (by linarith)]; ring_nf
    rw [Finset.sum_congr rfl e]
    apply hc_side φ Ifn hφ hφ0 hI0 hI (fun i => c - x i) _ ym Y D A hym hD hA
    · intro i hi
      obtain ⟨hi0, hlt⟩ := Finset.mem_filter.mp hi
      obtain ⟨his, hiY⟩ := Finset.mem_filter.mp hi0
      refine ⟨hbelow i his hlt, ?_⟩
      rw [abs_of_neg (by linarith)] at hiY; linarith
    · intro v hv hvY u hu huv
      have := hcount (c - v) (c - ym) (by linarith) (by linarith) (by linarith) u (by
        intro i hi
        have hi' := hu hi
        obtain ⟨hi0, hlt⟩ := Finset.mem_filter.mp hi'
        obtain ⟨his, _⟩ := Finset.mem_filter.mp hi0
        have h1 := hbelow i his hlt
        have h2 : c - x i ≤ v := huv i hi
        constructor <;> linarith)
      have e2 : c - ym - (c - v) = v - ym := by ring
      rwa [e2] at this
  -- above the centre
  have hA' : ∑ i ∈ s₀.filter (fun i => ¬ x i < c), φ (|x i - c|)
      ≤ handPhiG φ Ifn D A yp := by
    have e : ∀ i ∈ s₀.filter (fun i => ¬ x i < c), φ (|x i - c|) = φ (x i - c) := by
      intro i hi
      have := (Finset.mem_filter.mp hi).2
      rw [abs_of_nonneg (by linarith)]
    rw [Finset.sum_congr rfl e]
    apply hc_side φ Ifn hφ hφ0 hI0 hI (fun i => x i - c) _ yp Y D A hyp hD hA
    · intro i hi
      obtain ⟨hi0, hlt⟩ := Finset.mem_filter.mp hi
      obtain ⟨his, hiY⟩ := Finset.mem_filter.mp hi0
      push Not at hlt
      refine ⟨habove i his hlt, ?_⟩
      rw [abs_of_nonneg (by linarith)] at hiY; exact hiY
    · intro v hv hvY u hu huv
      have := hcount (c + yp) (c + v) (by linarith) (by linarith) (by linarith) u (by
        intro i hi
        have hi' := hu hi
        obtain ⟨hi0, hlt⟩ := Finset.mem_filter.mp hi'
        obtain ⟨his, _⟩ := Finset.mem_filter.mp hi0
        push Not at hlt
        have h1 := habove i his hlt
        have h2 : x i - c ≤ v := huv i hi
        constructor <;> linarith)
      have e2 : c + v - (c + yp) = v - yp := by ring
      rwa [e2] at this
  -- beyond `Y`
  have hT : ∑ i ∈ s.filter (fun i => ¬ |x i - c| ≤ Y), φ (|x i - c|) ≤ handTail φ Y N := by
    apply hc_tail φ hφ hφ0 (fun i => |x i - c|) _ Y hY N hN0 hslab hNs
    intro i hi
    have := (Finset.mem_filter.mp hi).2
    push Not at this; exact this
  linarith

/-! ### The Hand Theorem from the count -/

/-- The finite families of the complement of `{i₁, i₂}`, seen in `ι`. -/
lemma hc_compl_mem [DecidableEq ι] (i₁ i₂ : ι)
    (u : Finset ↑((({i₁, i₂} : Finset ι) : Set ι)ᶜ)) :
    ∀ i ∈ u.map (Function.Embedding.subtype _), i ≠ i₁ ∧ i ≠ i₂ := by
  intro i hi
  obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hi
  have := j.2
  simp only [Set.mem_compl_iff, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff, not_or] at this
  exact this

/-! ### The middle finger from the count -/

lemma kterm_nonneg_of_im_zero (γ : ι → ℂ) (S c : ℝ) (hS : S ≠ 0) (i : ι) (h : (γ i).im = 0) :
    0 ≤ kterm γ S c i := by
  rw [kterm_eq γ S c hS i, h]
  simp only [mul_zero, zero_div, Real.cos_zero, mul_one]
  exact (Real.exp_pos _).le

end HandCount

end Final2

/-! ## Theorems Q and V -/

section Final5

section ThmQV
open Filter Topology

/-! # Theorem Q (almost positivity under `3·10¹²`) -/

/-- **Platt–Trudgian** (Platt & Trudgian, *The Riemann hypothesis is true up to `3·10¹²`*,
Bull. LMS 53 (2021)): every zero of height `|Re γ| ≤ H` lies on the critical line
(`H = 3 000 175 332 800`). Named hypothesis (certified computation). -/
structure PlattTrudgian (Z : Spectrum ι) (H : ℝ) : Prop where
  real : ∀ i, |(Z.γ i).re| ≤ H → (Z.γ i).im = 0

/-- **Trudgian's window count** (Trudgian, *An improved upper bound for the argument of the
Riemann zeta-function on the critical line II*, J. Number Theory 134 (2014)): for `t ≥ H` the
number of zeros (with multiplicity) of height in `[t, t + 1]`, and in `[−t − 1, −t]`, is at most
`ν(t)`. Derived from `TrudgianS` for the paper's `ν` (`trudgianWindowCount_rs`). -/
structure TrudgianWindowCount (Z : Spectrum ι) (ν : ℝ → ℝ) (H : ℝ) : Prop where
  pos : ∀ t : ℝ, H ≤ t → (({i | t ≤ (Z.γ i).re ∧ (Z.γ i).re ≤ t + 1} : Set ι).ncard : ℝ) ≤ ν t
  neg : ∀ t : ℝ, H ≤ t → (({i | t ≤ -(Z.γ i).re ∧ -(Z.γ i).re ≤ t + 1} : Set ι).ncard : ℝ) ≤ ν t

/-- The paper's `ν(t) = (1/2π) log((t+1)/2π) + 2(0.112 log(t+1) + 0.278 log log(t+1) + 2.51) + 1`. -/
def nuTrudgian (t : ℝ) : ℝ :=
  1 / (2 * Real.pi) * Real.log ((t + 1) / (2 * Real.pi))
    + 2 * (0.112 * Real.log (t + 1) + 0.278 * Real.log (Real.log (t + 1)) + 2.51) + 1

/-- `ε_S(L) = 2 e^{1/(4S²)} Σ_{n ≥ 0} ν(H + n) e^{−(L+n)²/S²}`. -/
def thmQV_eps (ν : ℝ → ℝ) (H S L : ℝ) : ℝ :=
  2 * Real.exp (1 / (4 * S ^ 2)) * ∑' n : ℕ, ν (H + n) * Real.exp (-(L + n) ^ 2 / S ^ 2)

/-! ### Counting lemmas -/

lemma thmQV_fin_window (Z : Spectrum ι) (ρ : ι → ℝ) (hρ : ∀ i, |ρ i| = |(Z.γ i).re|) (t : ℝ) :
    ({i | t ≤ ρ i ∧ ρ i ≤ t + 1} : Set ι).Finite := by
  refine (finite_re_le Z (|t| + 1)).subset fun i hi => ?_
  obtain ⟨h1, h2⟩ := hi
  show |(Z.γ i).re| ≤ |t| + 1
  rw [← hρ i, abs_le]
  constructor <;> linarith [neg_abs_le t, le_abs_self t]

/-- Grouping a finite sum of zeros by unit windows `[H + n, H + n + 1]` of the height `ρ`. -/
lemma thmQV_fiber_sum (ρ : ι → ℝ) (H : ℝ) (ν : ℝ → ℝ) (w : ℕ → ℝ)
    (hfin : ∀ n : ℕ, ({i | H + n ≤ ρ i ∧ ρ i ≤ H + n + 1} : Set ι).Finite)
    (hcnt : ∀ n : ℕ, (({i | H + n ≤ ρ i ∧ ρ i ≤ H + n + 1} : Set ι).ncard : ℝ) ≤ ν (H + n))
    (hw : ∀ n, 0 ≤ w n) (hsum : Summable (fun n : ℕ => ν (H + n) * w n))
    (φ : ι → ℝ) (hφ : ∀ i (n : ℕ), H + n ≤ ρ i → φ i ≤ w n)
    (t : Finset ι) (ht : ∀ i ∈ t, H ≤ ρ i) :
    ∑ i ∈ t, φ i ≤ ∑' n : ℕ, ν (H + n) * w n := by
  classical
  have hν0 : ∀ n : ℕ, 0 ≤ ν (H + n) := fun n => le_trans (Nat.cast_nonneg _) (hcnt n)
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun i => ⌊ρ i - H⌋₊) (t := t.image fun i => ⌊ρ i - H⌋₊)
    (fun i hi => Finset.mem_image_of_mem _ hi)]
  calc ∑ j ∈ t.image (fun i => ⌊ρ i - H⌋₊), ∑ i ∈ t with ⌊ρ i - H⌋₊ = j, φ i
      ≤ ∑ j ∈ t.image (fun i => ⌊ρ i - H⌋₊), ν (H + j) * w j := by
        refine Finset.sum_le_sum fun j _ => ?_
        have h1 : ∑ i ∈ t with ⌊ρ i - H⌋₊ = j, φ i
            ≤ (t.filter (fun i => ⌊ρ i - H⌋₊ = j)).card • w j := by
          refine Finset.sum_le_card_nsmul _ _ _ fun i hi => ?_
          obtain ⟨hit, hij⟩ := Finset.mem_filter.mp hi
          refine hφ i j ?_
          have h0 : 0 ≤ ρ i - H := by linarith [ht i hit]
          have := Nat.floor_le h0
          rw [hij] at this; linarith
        have h2 : ((t.filter (fun i => ⌊ρ i - H⌋₊ = j)).card : ℝ) ≤ ν (H + j) := by
          refine le_trans ?_ (hcnt j)
          rw [← Set.ncard_coe_finset]
          have hsub : (↑(t.filter (fun i => ⌊ρ i - H⌋₊ = j)) : Set ι)
              ⊆ {i | H + j ≤ ρ i ∧ ρ i ≤ H + j + 1} := by
            intro i hi
            rw [Finset.mem_coe, Finset.mem_filter] at hi
            obtain ⟨hit, hij⟩ := hi
            have h0 : 0 ≤ ρ i - H := by linarith [ht i hit]
            have hl := Nat.floor_le h0
            have hu := Nat.lt_floor_add_one (ρ i - H)
            rw [hij] at hl hu
            exact ⟨by linarith, by linarith⟩
          exact_mod_cast Set.ncard_le_ncard hsub (hfin j)
        rw [nsmul_eq_mul] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right h2 (hw j))
    _ ≤ _ := hsum.sum_le_tsum _ (fun j _ => mul_nonneg (hν0 j) (hw j))

/-! ### Growth of `ν` and summability -/

lemma thmQV_summable_growth (ν : ℝ → ℝ) (H A p q s : ℝ) (hs : 0 < s)
    (hν0 : ∀ n : ℕ, 0 ≤ ν (H + n)) (hg : ∀ n : ℕ, ν (H + n) ≤ A * (1 + n)) :
    Summable (fun n : ℕ => ν (H + n) * Real.exp ((p - (q + n) ^ 2) / s ^ 2)) := by
  set r := 1 / s ^ 2 with hr
  have hr0 : 0 < r := by positivity
  set K := Real.exp ((p + q ^ 2 + 1 / 2) / s ^ 2) with hK
  have hA : 0 ≤ A := by have := (hν0 0).trans (hg 0); simpa using this
  have hmaj : Summable (fun n : ℕ => A * K * ((n : ℝ) ^ 0 * Real.exp (-r * n)
      + (n : ℝ) ^ 1 * Real.exp (-r * n))) :=
    ((Real.summable_pow_mul_exp_neg_nat_mul 0 hr0).add
      (Real.summable_pow_mul_exp_neg_nat_mul 1 hr0)).mul_left _
  refine hmaj.of_nonneg_of_le (fun n => mul_nonneg (hν0 n) (Real.exp_pos _).le) fun n => ?_
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have he : Real.exp ((p - (q + n) ^ 2) / s ^ 2) ≤ K * Real.exp (-r * n) := by
    rw [hK, ← Real.exp_add, Real.exp_le_exp, hr]
    have h1 : (n : ℝ) ^ 2 ≤ 2 * (q + n) ^ 2 + 2 * q ^ 2 := by nlinarith [sq_nonneg (q + n + q)]
    have h2 : 2 * (n : ℝ) - 1 ≤ (n : ℝ) ^ 2 := by nlinarith [sq_nonneg ((n : ℝ) - 1)]
    have : p - (q + n) ^ 2 ≤ p + q ^ 2 + 1 / 2 + -1 * n := by nlinarith
    have hs2 : 0 < s ^ 2 := by positivity
    have e : (p + q ^ 2 + 1 / 2) / s ^ 2 + -(1 / s ^ 2) * n = (p + q ^ 2 + 1 / 2 + -1 * n) / s ^ 2 := by
      field_simp
    rw [e]
    exact div_le_div_of_nonneg_right this hs2.le
  calc ν (H + n) * Real.exp ((p - (q + n) ^ 2) / s ^ 2)
      ≤ (A * (1 + n)) * (K * Real.exp (-r * n)) :=
        mul_le_mul (hg n) he (Real.exp_pos _).le (by positivity)
    _ = _ := by ring

lemma nuTrudgian_growth {H : ℝ} (hH : 0 ≤ H) (n : ℕ) :
    nuTrudgian (H + n) ≤ 7 * (H + 1) * (1 + n) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  set t := H + n + 1 with ht
  have ht1 : 1 ≤ t := by linarith
  have hpi := Real.pi_gt_three
  have hl1 : Real.log (t / (2 * Real.pi)) ≤ t := by
    have := Real.log_le_sub_one_of_pos (show 0 < t / (2 * Real.pi) by positivity)
    have : t / (2 * Real.pi) ≤ t := div_le_self (by linarith) (by linarith)
    linarith
  have hl2 : Real.log t ≤ t := by linarith [Real.log_le_sub_one_of_pos (show 0 < t by linarith)]
  have hl0 : 0 ≤ Real.log t := Real.log_nonneg ht1
  have hl3 : Real.log (Real.log t) ≤ t := (Real.log_le_self hl0).trans hl2
  have hpi' : 1 / (2 * Real.pi) ≤ 1 / 6 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hb : t ≤ (H + 1) * (1 + n) := by nlinarith
  unfold nuTrudgian
  rw [show H + n + 1 = t from rfl]
  have hpos : 0 < 1 / (2 * Real.pi) := by positivity
  have h1 : 1 / (2 * Real.pi) * Real.log (t / (2 * Real.pi)) ≤ 1 / 6 * t := by
    rcases le_total 0 (Real.log (t / (2 * Real.pi))) with h | h
    · calc _ ≤ 1 / 6 * Real.log (t / (2 * Real.pi)) := mul_le_mul_of_nonneg_right hpi' h
        _ ≤ _ := by linarith
    · nlinarith
  nlinarith

lemma nuTrudgian_ge_one {t : ℝ} (ht : 2 * Real.pi ≤ t) : 1 ≤ nuTrudgian t := by
  have hpi := Real.pi_gt_three
  have h1 : 0 ≤ Real.log ((t + 1) / (2 * Real.pi)) :=
    Real.log_nonneg (by rw [le_div_iff₀ (by positivity)]; linarith)
  have he : Real.exp 1 ≤ t + 1 := by linarith [Real.exp_one_lt_d9]
  have h2 : 1 ≤ Real.log (t + 1) := by
    rw [Real.le_log_iff_exp_le (by linarith)]; exact he
  have h3 : 0 ≤ Real.log (Real.log (t + 1)) := Real.log_nonneg h2
  unfold nuTrudgian
  have : 0 ≤ 1 / (2 * Real.pi) * Real.log ((t + 1) / (2 * Real.pi)) := by positivity
  nlinarith

/-- With the paper's `ν` (and `H ≥ 2π`), the series of `ε_S(L)` and of `R` converge. -/
lemma nuTrudgian_summable {H : ℝ} (hH : 2 * Real.pi ≤ H) (p q s : ℝ) (hs : 0 < s) :
    Summable (fun n : ℕ => nuTrudgian (H + n) * Real.exp ((p - (q + n) ^ 2) / s ^ 2)) := by
  have hpi := Real.pi_gt_three
  refine thmQV_summable_growth nuTrudgian H (7 * (H + 1)) p q s hs (fun n => ?_)
    (nuTrudgian_growth (by linarith))
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith [nuTrudgian_ge_one (show 2 * Real.pi ≤ H + n by linarith)]

/-! ### The bound of a combination of translates -/

lemma thmQV_norm_transl_le_sum (S : ℝ) (hS : 0 < S) (cs : Finset ℝ) (a : ℝ → ℝ) (z : ℂ)
    (hz : |z.im| < 1 / 2) :
    ‖transl S cs a z‖ ≤ ∑ c ∈ cs, |a c| * (Real.exp (1 / (8 * S ^ 2)) *
      Real.exp (-((z.re - c) ^ 2) * (1 / (2 * S ^ 2)))) := by
  unfold transl
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (norm_g_sub_le S c hS.ne' z hz) (abs_nonneg _)

/-- The squares of a combination of translates are summable over the zeros. -/
lemma thmQV_summable_transl_sq (Z : Spectrum ι) (S : ℝ) (hS : 0 < S) (cs : Finset ℝ)
    (a : ℝ → ℝ) : Summable (fun i => ((transl S cs a (Z.γ i)) ^ 2).re) := by
  set E := Real.exp (1 / (8 * S ^ 2))
  set u := 1 / (2 * S ^ 2)
  have hu : 0 < u := by positivity
  set A := ∑ c ∈ cs, |a c|
  have hA : 0 ≤ A := Finset.sum_nonneg fun c _ => abs_nonneg _
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hmaj : Summable (fun i => A * E * ∑ c ∈ cs, |a c| * (E *
      Real.exp (-(((Z.γ i).re - c) ^ 2) * u))) :=
    (summable_sum fun c _ => ((summable_gauss Z u c hu).mul_left E).mul_left |a c|).mul_left _
  refine Summable.of_norm_bounded hmaj fun i => ?_
  have h1 := thmQV_norm_transl_le_sum S hS cs a (Z.γ i) (Z.strip i)
  have h2 : ∑ c ∈ cs, |a c| * (E * Real.exp (-(((Z.γ i).re - c) ^ 2) * u)) ≤ A * E := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    exact mul_le_of_le_one_right hE (Real.exp_le_one_iff.mpr
      (by nlinarith [sq_nonneg ((Z.γ i).re - c)]))
  rw [Real.norm_eq_abs]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_pow, sq]
  exact mul_le_mul (h1.trans h2) h1 (norm_nonneg _) (by positivity)

/-- A zero at height `|x| ≥ H + n`, all centres in `[−(H − L), H − L]`:
`|G(γ)|² ≤ ‖a‖₁² e^{1/(4S²)} e^{−(L+n)²/S²}`. -/
lemma thmQV_far_bound (Z : Spectrum ι) {H S L : ℝ} (hS : 0 < S) (hL : 0 < L) (cs : Finset ℝ)
    (a : ℝ → ℝ) (hcs : ∀ c ∈ cs, |c| ≤ H - L) (i : ι) (n : ℕ)
    (hi : H + n ≤ |(Z.γ i).re|) :
    |((transl S cs a (Z.γ i)) ^ 2).re|
      ≤ (∑ c ∈ cs, |a c|) ^ 2 * (Real.exp (1 / (4 * S ^ 2)) * Real.exp (-(L + n) ^ 2 / S ^ 2)) := by
  set E := Real.exp (1 / (8 * S ^ 2))
  set A := ∑ c ∈ cs, |a c|
  set β := E * Real.exp (-(L + n) ^ 2 * (1 / (2 * S ^ 2)))
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 := thmQV_norm_transl_le_sum S hS cs a (Z.γ i) (Z.strip i)
  have h2 : ‖transl S cs a (Z.γ i)‖ ≤ A * β := by
    refine h1.trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun c hc => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
    have hd : L + n ≤ |(Z.γ i).re - c| := by
      have := hcs c hc
      have := abs_sub_abs_le_abs_sub (Z.γ i).re c
      linarith
    have hsq : (L + n) ^ 2 ≤ ((Z.γ i).re - c) ^ 2 := by
      have := pow_le_pow_left₀ (by linarith) hd 2
      rwa [sq_abs] at this
    have : 0 < 1 / (2 * S ^ 2) := by positivity
    nlinarith
  have hβ : β ^ 2 = Real.exp (1 / (4 * S ^ 2)) * Real.exp (-(L + n) ^ 2 / S ^ 2) := by
    simp only [β, E, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1; field_simp; ring
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_pow, ← hβ, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h2 2

/-- `transl` at a real point is real. -/
lemma thmQV_transl_ofReal (S : ℝ) (cs : Finset ℝ) (a : ℝ → ℝ) (x : ℝ) :
    transl S cs a (x : ℂ)
      = ((∑ c ∈ cs, a c * Real.exp (-((x - c) ^ 2) / (2 * S ^ 2)) : ℝ) : ℂ) := by
  have h : ∀ c : ℝ, g S ((x : ℂ) - c) = ((Real.exp (-((x - c) ^ 2) / (2 * S ^ 2)) : ℝ) : ℂ) :=
    fun c => by
      have := g_ofReal S (x - c)
      push_cast at this ⊢
      exact this
  simp only [transl, h, Complex.ofReal_sum, Complex.ofReal_mul]

/-- Sum over a finite set of zeros all of height `|Re γ| > H`, by the two halves. -/
lemma thmQV_far_sum (Z : Spectrum ι) {ν : ℝ → ℝ} {H : ℝ} (hC : TrudgianWindowCount Z ν H)
    (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) (hsum : Summable (fun n : ℕ => ν (H + n) * w n))
    (φ : ι → ℝ) (hφ : ∀ i (n : ℕ), H + n ≤ |(Z.γ i).re| → φ i ≤ w n)
    (t : Finset ι) (ht : ∀ i ∈ t, H < |(Z.γ i).re|) :
    ∑ i ∈ t, φ i ≤ 2 * ∑' n : ℕ, ν (H + n) * w n := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not t (fun i => 0 ≤ (Z.γ i).re)]
  have hP := thmQV_fiber_sum (fun i => (Z.γ i).re) H ν w
    (fun n => thmQV_fin_window Z _ (fun i => rfl) _)
    (fun n => hC.pos _ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])) hw hsum φ
    (fun i n h => hφ i n (h.trans (le_abs_self _)))
    (t.filter (fun i => 0 ≤ (Z.γ i).re)) (fun i hi => by
      obtain ⟨hit, h0⟩ := Finset.mem_filter.mp hi
      have := ht i hit; rw [abs_of_nonneg h0] at this; exact this.le)
  have hN := thmQV_fiber_sum (fun i => -(Z.γ i).re) H ν w
    (fun n => thmQV_fin_window Z _ (fun i => abs_neg _) _)
    (fun n => hC.neg _ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])) hw hsum φ
    (fun i n h => hφ i n (h.trans (neg_le_abs _)))
    (t.filter (fun i => ¬ 0 ≤ (Z.γ i).re)) (fun i hi => by
      obtain ⟨hit, h0⟩ := Finset.mem_filter.mp hi
      have := ht i hit; rw [abs_of_neg (not_le.mp h0)] at this; exact this.le)
  linarith

/-- **Theorem Q (almost positivity)**, the inequality: for `S, L > 0` and a real finite
combination `G = Σ a_k g_S(z − c_k)` of translates with `|c_k| ≤ H − L`, under Trudgian's
window count,
`Q_S(G) ≥ Σ_{|Re γ| ≤ H} G(γ)² − ε_S(L) ‖a‖₁²`. (No use of Platt–Trudgian here.) -/
theorem thmQV_theoremQ_ineq (Z : Spectrum ι) {ν : ℝ → ℝ} {H S L : ℝ}
    (hC : TrudgianWindowCount Z ν H) (hS : 0 < S) (hL : 0 < L)
    (hsum : Summable (fun n : ℕ => ν (H + n) * Real.exp (-(L + n) ^ 2 / S ^ 2)))
    (cs : Finset ℝ) (a : ℝ → ℝ) (hcs : ∀ c ∈ cs, |c| ≤ H - L) :
    ∑ i ∈ (finite_re_le Z H).toFinset, ((transl S cs a (Z.γ i)) ^ 2).re
        - thmQV_eps ν H S L * (∑ c ∈ cs, |a c|) ^ 2
      ≤ Q Z.γ (transl S cs a) := by
  classical
  set V := (finite_re_le Z H).toFinset
  set f : ι → ℝ := fun i => ((transl S cs a (Z.γ i)) ^ 2).re with hf
  set A := ∑ c ∈ cs, |a c|
  set K := A ^ 2 * Real.exp (1 / (4 * S ^ 2))
  have hsf : Summable f := thmQV_summable_transl_sq Z S hS cs a
  have hQ : Q Z.γ (transl S cs a) = ∑ i ∈ V, f i + ∑' j : ↑((V : Set ι)ᶜ), f j :=
    (hsf.sum_add_tsum_compl).symm
  have hsc : Summable (fun j : ↑((V : Set ι)ᶜ) => f j) := hsf.subtype _
  set w : ℕ → ℝ := fun n => K * Real.exp (-(L + n) ^ 2 / S ^ 2) with hw
  have hw0 : ∀ n, 0 ≤ w n := fun n => by positivity
  have hwsum : Summable (fun n : ℕ => ν (H + n) * w n) := by
    have := hsum.mul_left K
    refine this.congr fun n => ?_
    simp only [hw]; ring
  have htsw : ∑' n : ℕ, ν (H + n) * w n
      = K * ∑' n : ℕ, ν (H + n) * Real.exp (-(L + n) ^ 2 / S ^ 2) := by
    rw [← tsum_mul_left]; congr 1; funext n; simp only [hw]; ring
  have hbound : ∑' j : ↑((V : Set ι)ᶜ), |f j| ≤ thmQV_eps ν H S L * A ^ 2 := by
    refine Real.tsum_le_of_sum_le (fun _ => abs_nonneg _) fun u => ?_
    refine ((Finset.sum_map u (Function.Embedding.subtype _) (fun i => |f i|)).symm).trans_le ?_
    refine (thmQV_far_sum Z hC w hw0 hwsum (fun i => |f i|) (fun i n hi => ?_) _
      (fun i hi => ?_)).trans ?_
    · have := thmQV_far_bound Z hS hL cs a hcs i n hi
      simp only [hw, K, f]; linarith
    · obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hi
      have hj := j.2
      simp only [V, Set.mem_compl_iff, Finset.mem_coe, Set.Finite.mem_toFinset,
        Set.mem_setOf_eq, not_le] at hj
      exact hj
    · rw [htsw]; unfold thmQV_eps; simp only [K]; linarith [le_refl (0:ℝ)]
  have hneg : -(∑' j : ↑((V : Set ι)ᶜ), |f j|) ≤ ∑' j : ↑((V : Set ι)ᶜ), f j := by
    rw [← tsum_neg]
    exact hsc.abs.neg.tsum_le_tsum (fun j => neg_abs_le _) hsc
  rw [hQ]
  linarith

/-- **Theorem Q (almost positivity)**, as stated in the paper: under Platt–Trudgian and
Trudgian's count, every term of the first sum is the square of a real number, and
`Q_S(G) ≥ Σ_{|Re γ| ≤ H} G(γ)² − ε_S(L)‖a‖₁² ≥ −ε_S(L)‖a‖₁²`. -/
theorem thmQV_theoremQ (Z : Spectrum ι) {ν : ℝ → ℝ} {H S L : ℝ} (hPT : PlattTrudgian Z H)
    (hC : TrudgianWindowCount Z ν H) (hS : 0 < S) (hL : 0 < L)
    (hsum : Summable (fun n : ℕ => ν (H + n) * Real.exp (-(L + n) ^ 2 / S ^ 2)))
    (cs : Finset ℝ) (a : ℝ → ℝ) (hcs : ∀ c ∈ cs, |c| ≤ H - L) :
    (∀ i ∈ (finite_re_le Z H).toFinset, ∃ r : ℝ, transl S cs a (Z.γ i) = r ∧
        ((transl S cs a (Z.γ i)) ^ 2).re = r ^ 2) ∧
    -(thmQV_eps ν H S L * (∑ c ∈ cs, |a c|) ^ 2)
      ≤ ∑ i ∈ (finite_re_le Z H).toFinset, ((transl S cs a (Z.γ i)) ^ 2).re
        - thmQV_eps ν H S L * (∑ c ∈ cs, |a c|) ^ 2 ∧
    ∑ i ∈ (finite_re_le Z H).toFinset, ((transl S cs a (Z.γ i)) ^ 2).re
        - thmQV_eps ν H S L * (∑ c ∈ cs, |a c|) ^ 2
      ≤ Q Z.γ (transl S cs a) := by
  have hreal : ∀ i ∈ (finite_re_le Z H).toFinset, ∃ r : ℝ, transl S cs a (Z.γ i) = r ∧
      ((transl S cs a (Z.γ i)) ^ 2).re = r ^ 2 := by
    intro i hi
    rw [Set.Finite.mem_toFinset] at hi
    have him := hPT.real i hi
    have hγ : Z.γ i = ((Z.γ i).re : ℂ) := Complex.ext (by simp) (by simp [him])
    refine ⟨∑ c ∈ cs, a c * Real.exp (-(((Z.γ i).re - c) ^ 2) / (2 * S ^ 2)), ?_, ?_⟩
    · rw [hγ, thmQV_transl_ofReal]; simp only [Complex.ofReal_re]
    · rw [hγ, thmQV_transl_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re]; simp only [Complex.ofReal_re]
  refine ⟨hreal, ?_, thmQV_theoremQ_ineq Z hC hS hL hsum cs a hcs⟩
  have : 0 ≤ ∑ i ∈ (finite_re_le Z H).toFinset, ((transl S cs a (Z.γ i)) ^ 2).re :=
    Finset.sum_nonneg fun i hi => by
      obtain ⟨r, -, hr⟩ := hreal i hi; rw [hr]; exact sq_nonneg r
  linarith

/-- **Corollary Q.1 (where a counterexample must live)**, analytic form: if `Q_S(G) < 0` then
`Σ_{|Re γ| ≤ H} G(γ)² < ε_S(L) ‖a‖₁²`. -/
theorem thmQV_corollaryQ1 (Z : Spectrum ι) {ν : ℝ → ℝ} {H S L : ℝ}
    (hC : TrudgianWindowCount Z ν H) (hS : 0 < S) (hL : 0 < L)
    (hsum : Summable (fun n : ℕ => ν (H + n) * Real.exp (-(L + n) ^ 2 / S ^ 2)))
    (cs : Finset ℝ) (a : ℝ → ℝ) (hcs : ∀ c ∈ cs, |c| ≤ H - L)
    (hneg : Q Z.γ (transl S cs a) < 0) :
    ∑ i ∈ (finite_re_le Z H).toFinset, ((transl S cs a (Z.γ i)) ^ 2).re
      < thmQV_eps ν H S L * (∑ c ∈ cs, |a c|) ^ 2 := by
  have := thmQV_theoremQ_ineq Z hC hS hL hsum cs a hcs
  linarith

/-- Theorem Q with the paper's `ν` (`H ≥ 2π`): no summability hypothesis left. -/
theorem thmQV_theoremQ_paper (Z : Spectrum ι) {H S L : ℝ} (hH : 2 * Real.pi ≤ H)
    (hPT : PlattTrudgian Z H) (hC : TrudgianWindowCount Z nuTrudgian H) (hS : 0 < S) (hL : 0 < L)
    (cs : Finset ℝ) (a : ℝ → ℝ) (hcs : ∀ c ∈ cs, |c| ≤ H - L) :
    -(thmQV_eps nuTrudgian H S L * (∑ c ∈ cs, |a c|) ^ 2)
      ≤ ∑ i ∈ (finite_re_le Z H).toFinset, ((transl S cs a (Z.γ i)) ^ 2).re
        - thmQV_eps nuTrudgian H S L * (∑ c ∈ cs, |a c|) ^ 2 ∧
    ∑ i ∈ (finite_re_le Z H).toFinset, ((transl S cs a (Z.γ i)) ^ 2).re
        - thmQV_eps nuTrudgian H S L * (∑ c ∈ cs, |a c|) ^ 2
      ≤ Q Z.γ (transl S cs a) := by
  have hsum : Summable (fun n : ℕ => nuTrudgian (H + n) * Real.exp (-(L + n) ^ 2 / S ^ 2)) := by
    have := nuTrudgian_summable hH 0 L S hS
    simpa only [zero_sub] using this
  exact (thmQV_theoremQ Z hPT hC hS hL hsum cs a hcs).2

/-! # Theorem V (verified range, without ε) -/

/-- `R(μ, D, σ) = Σ_{j ≥ 0} ν(H + j)(e^{(1/4 + D² − (μ+j)²)/σ²} + e^{(1/4 + D² − (H+j)²)/σ²})`. -/
def thmQV_R (ν : ℝ → ℝ) (H μ D σ : ℝ) : ℝ :=
  ∑' j : ℕ, ν (H + j) * (Real.exp ((1 / 4 + D ^ 2 - (μ + j) ^ 2) / σ ^ 2)
    + Real.exp ((1 / 4 + D ^ 2 - (H + j) ^ 2) / σ ^ 2))

/-- `D_μ = G₁/2` if `μ ≥ G₁/2`, `G₁` otherwise. -/
def thmQV_Dmu (G₁ μ : ℝ) : ℝ := if G₁ / 2 ≤ μ then G₁ / 2 else G₁

lemma thmQV_Dmu_anti {G₁ μ μ' : ℝ} (hG : 0 ≤ G₁) (h : μ ≤ μ') :
    thmQV_Dmu G₁ μ' ≤ thmQV_Dmu G₁ μ := by
  unfold thmQV_Dmu; split_ifs <;> linarith

lemma thmQV_abs_kterm_le (Z : Spectrum ι) {S : ℝ} (hS : 0 < S) (c : ℝ) (i : ι) :
    |kterm Z.γ S c i| ≤ Real.exp ((1 / 4 - ((Z.γ i).re - c) ^ 2) / S ^ 2) := by
  rw [kterm_eq _ _ _ hS.ne', abs_mul, abs_of_pos (Real.exp_pos _)]
  refine (mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)).trans ?_
  rw [Real.exp_le_exp]
  unfold ex
  have h := abs_lt.mp (Z.strip i)
  have : (Z.γ i).im ^ 2 ≤ 1 / 4 := by nlinarith
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

lemma thmQV_kterm_real (Z : Spectrum ι) {S : ℝ} (hS : 0 < S) (c : ℝ) (i : ι)
    (him : (Z.γ i).im = 0) :
    kterm Z.γ S c i = Real.exp (-((Z.γ i).re - c) ^ 2 / S ^ 2) := by
  rw [kterm_eq _ _ _ hS.ne', ex, him]
  simp only [mul_zero, zero_div, Real.cos_zero, mul_one]
  congr 1; ring

lemma thmQV_summable_kterm (Z : Spectrum ι) {S : ℝ} (hS : 0 < S) (c : ℝ) :
    Summable (kterm Z.γ S c) := by
  refine Summable.of_norm_bounded ((summable_gauss Z (1 / S ^ 2) c (by positivity)).mul_left
    (Real.exp (1 / (4 * S ^ 2)))) fun i => ?_
  rw [Real.norm_eq_abs]
  refine (thmQV_abs_kterm_le Z hS c i).trans (le_of_eq ?_)
  rw [← Real.exp_add]; congr 1; field_simp; ring

/-- One side (`ρ = Re γ` or `ρ = −Re γ`) of the unverified zeros, at distance `≥ m + n` from `c`
when `ρ ≥ H + n`: their total contribution is at most `e^{−D²/S²} Σ ν(H+n) e^{(1/4+D²−(m+n)²)/σ²}`
(the exponents being negative, each term increases with `S ≤ σ`). -/
lemma thmQV_side_sum (Z : Spectrum ι) {ν : ℝ → ℝ} {H D σ S c m : ℝ} (ρ : ι → ℝ)
    (hfin : ∀ n : ℕ, ({i | H + n ≤ ρ i ∧ ρ i ≤ H + n + 1} : Set ι).Finite)
    (hcnt : ∀ n : ℕ, (({i | H + n ≤ ρ i ∧ ρ i ≤ H + n + 1} : Set ι).ncard : ℝ) ≤ ν (H + n))
    (hS : 0 < S) (hSσ : S ≤ σ) (hm : 0 ≤ m)
    (hsum : Summable (fun n : ℕ => ν (H + n) * Real.exp ((1 / 4 + D ^ 2 - (m + n) ^ 2) / σ ^ 2)))
    (hneg : ∀ n : ℕ, 1 / 4 + D ^ 2 - (m + n) ^ 2 < 0)
    (hdist : ∀ i (n : ℕ), H + n ≤ ρ i → m + n ≤ |(Z.γ i).re - c|)
    (t : Finset ι) (ht : ∀ i ∈ t, H ≤ ρ i) :
    ∑ i ∈ t, |kterm Z.γ S c i|
      ≤ Real.exp (-D ^ 2 / S ^ 2)
        * ∑' n : ℕ, ν (H + n) * Real.exp ((1 / 4 + D ^ 2 - (m + n) ^ 2) / σ ^ 2) := by
  set K := Real.exp (-D ^ 2 / S ^ 2) with hKdef
  have hK : 0 ≤ K := (Real.exp_pos _).le
  have hσ : 0 < σ := lt_of_lt_of_le hS hSσ
  have hφ : ∀ i (n : ℕ), H + n ≤ ρ i →
      |kterm Z.γ S c i| ≤ K * Real.exp ((1 / 4 + D ^ 2 - (m + n) ^ 2) / σ ^ 2) := by
    intro i n hi
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hd := hdist i n hi
    have hsq : (m + n) ^ 2 ≤ ((Z.γ i).re - c) ^ 2 := by
      have := pow_le_pow_left₀ (by linarith) hd 2
      rwa [sq_abs] at this
    refine (thmQV_abs_kterm_le Z hS c i).trans ?_
    have e : Real.exp ((1 / 4 - ((Z.γ i).re - c) ^ 2) / S ^ 2)
        = K * Real.exp ((1 / 4 + D ^ 2 - ((Z.γ i).re - c) ^ 2) / S ^ 2) := by
      rw [hKdef, ← Real.exp_add]; congr 1; ring
    rw [e]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hK
    have hE := hneg n
    have h1 : (1 / 4 + D ^ 2 - ((Z.γ i).re - c) ^ 2) / S ^ 2
        ≤ (1 / 4 + D ^ 2 - (m + n) ^ 2) / S ^ 2 :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have h2 : (1 / 4 + D ^ 2 - (m + n) ^ 2) / S ^ 2 ≤ (1 / 4 + D ^ 2 - (m + n) ^ 2) / σ ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : S ^ 2 ≤ σ ^ 2 := pow_le_pow_left₀ hS.le hSσ 2
      nlinarith
    linarith
  have h := thmQV_fiber_sum ρ H ν (fun n => K * Real.exp ((1 / 4 + D ^ 2 - (m + n) ^ 2) / σ ^ 2))
    hfin hcnt (fun n => by positivity) ((hsum.mul_left K).congr fun n => by ring)
    (fun i => |kterm Z.γ S c i|) hφ t ht
  refine h.trans (le_of_eq ?_)
  rw [← tsum_mul_left]; congr 1; funext n; ring

lemma thmQV_R_summable (ν : ℝ → ℝ) {H A μ D σ : ℝ} (hσ : 0 < σ)
    (hν0 : ∀ n : ℕ, 0 ≤ ν (H + n)) (hg : ∀ n : ℕ, ν (H + n) ≤ A * (1 + n)) :
    Summable (fun j : ℕ => ν (H + j) * (Real.exp ((1 / 4 + D ^ 2 - (μ + j) ^ 2) / σ ^ 2)
      + Real.exp ((1 / 4 + D ^ 2 - (H + j) ^ 2) / σ ^ 2))) :=
  ((thmQV_summable_growth ν H A (1 / 4 + D ^ 2) μ σ hσ hν0 hg).add
    (thmQV_summable_growth ν H A (1 / 4 + D ^ 2) H σ hσ hν0 hg)).congr fun j => by ring

/-- `R < 1` and `ν ≥ 1` force every exponent of `R` to be negative. -/
lemma thmQV_R_terms (ν : ℝ → ℝ) {H μ D σ : ℝ} (hσ : 0 < σ)
    (hsum : Summable (fun j : ℕ => ν (H + j) * (Real.exp ((1 / 4 + D ^ 2 - (μ + j) ^ 2) / σ ^ 2)
      + Real.exp ((1 / 4 + D ^ 2 - (H + j) ^ 2) / σ ^ 2))))
    (hν1 : ∀ j : ℕ, 1 ≤ ν (H + j)) (hR : thmQV_R ν H μ D σ < 1) (j : ℕ) :
    1 / 4 + D ^ 2 - (μ + j) ^ 2 < 0 ∧ 1 / 4 + D ^ 2 - (H + j) ^ 2 < 0 := by
  have hle := hsum.le_tsum j (fun k _ => mul_nonneg (by linarith [hν1 k]) (by positivity))
  have hlt : ν (H + j) * (Real.exp ((1 / 4 + D ^ 2 - (μ + j) ^ 2) / σ ^ 2)
      + Real.exp ((1 / 4 + D ^ 2 - (H + j) ^ 2) / σ ^ 2)) < 1 := lt_of_le_of_lt hle hR
  have hA := Real.exp_pos ((1 / 4 + D ^ 2 - (μ + j) ^ 2) / σ ^ 2)
  have hB := Real.exp_pos ((1 / 4 + D ^ 2 - (H + j) ^ 2) / σ ^ 2)
  have h1 := hν1 j
  have hA1 : Real.exp ((1 / 4 + D ^ 2 - (μ + j) ^ 2) / σ ^ 2) < 1 := by nlinarith
  have hB1 : Real.exp ((1 / 4 + D ^ 2 - (H + j) ^ 2) / σ ^ 2) < 1 := by nlinarith
  have hσ2 : 0 < σ ^ 2 := by positivity
  constructor
  · by_contra h; have := Real.one_le_exp (div_nonneg (not_lt.mp h) hσ2.le); linarith
  · by_contra h; have := Real.one_le_exp (div_nonneg (not_lt.mp h) hσ2.le); linarith

/-- **Theorem V, core.** Under Platt–Trudgian and Trudgian's count (with `ν ≥ 1` on `[H, ∞)` and
`ν(H + n) ≤ A(1 + n)`), if a verified zero lies at distance `≤ D` of `c`, `|c| ≤ H − μ`, `μ ≥ 0`,
and `R(μ, D, σ) < 1`, then `k_S(c) > 0` for every `0 < S ≤ σ`. -/
theorem thmQV_V_core (Z : Spectrum ι) {ν : ℝ → ℝ} {H A μ D σ S c : ℝ}
    (hPT : PlattTrudgian Z H) (hC : TrudgianWindowCount Z ν H)
    (hν1 : ∀ t, H ≤ t → 1 ≤ ν t) (hνg : ∀ n : ℕ, ν (H + n) ≤ A * (1 + n))
    (hS : 0 < S) (hSσ : S ≤ σ) (hμ : 0 ≤ μ) (hcμ : |c| ≤ H - μ)
    (hR : thmQV_R ν H μ D σ < 1) (i₀ : ι) (hi₀ : |(Z.γ i₀).re| ≤ H)
    (hD : |(Z.γ i₀).re - c| ≤ D) : 0 < k Z.γ S c := by
  classical
  have hσ : 0 < σ := lt_of_lt_of_le hS hSσ
  have hH : 0 ≤ H := by linarith [abs_nonneg c]
  have hν1' : ∀ n : ℕ, 1 ≤ ν (H + n) := fun n =>
    hν1 _ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hν0 : ∀ n : ℕ, 0 ≤ ν (H + n) := fun n => by linarith [hν1' n]
  have hRs := thmQV_R_summable ν (μ := μ) (D := D) hσ hν0 hνg
  have hneg := thmQV_R_terms ν hσ hRs hν1' hR
  have hsA := thmQV_summable_growth ν H A (1 / 4 + D ^ 2) μ σ hσ hν0 hνg
  have hsB := thmQV_summable_growth ν H A (1 / 4 + D ^ 2) H σ hσ hν0 hνg
  have hRsplit : thmQV_R ν H μ D σ
      = ∑' n : ℕ, ν (H + n) * Real.exp ((1 / 4 + D ^ 2 - (μ + n) ^ 2) / σ ^ 2)
        + ∑' n : ℕ, ν (H + n) * Real.exp ((1 / 4 + D ^ 2 - (H + n) ^ 2) / σ ^ 2) := by
    unfold thmQV_R; rw [← hsA.tsum_add hsB]; congr 1; funext n; ring
  set V := (finite_re_le Z H).toFinset with hVdef
  have hks := thmQV_summable_kterm Z hS c
  rw [k_split Z.γ S c V hks]
  set K := Real.exp (-D ^ 2 / S ^ 2) with hKdef
  have hi₀V : i₀ ∈ V := by rw [hVdef, Set.Finite.mem_toFinset]; exact hi₀
  have hVpos : ∀ i ∈ V, 0 ≤ kterm Z.γ S c i := fun i hi => by
    rw [hVdef, Set.Finite.mem_toFinset] at hi
    rw [thmQV_kterm_real Z hS c i (hPT.real i hi)]; exact (Real.exp_pos _).le
  have hfirst : K ≤ ∑ i ∈ V, kterm Z.γ S c i := by
    refine le_trans ?_ (Finset.single_le_sum hVpos hi₀V)
    rw [thmQV_kterm_real Z hS c i₀ (hPT.real i₀ hi₀), hKdef]
    apply Real.exp_le_exp.mpr
    have hsq : ((Z.γ i₀).re - c) ^ 2 ≤ D ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) hD 2; rwa [sq_abs] at this
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_right hsq (by positivity)
  have hsc : Summable (fun j : ↑((V : Set ι)ᶜ) => kterm Z.γ S c j) := hks.subtype _
  have finP := fun n : ℕ => thmQV_fin_window Z (fun i => (Z.γ i).re) (fun i => rfl) (H + n)
  have finN := fun n : ℕ => thmQV_fin_window Z (fun i => -(Z.γ i).re) (fun i => abs_neg _) (H + n)
  have cntP : ∀ n : ℕ, (({i | H + n ≤ (Z.γ i).re ∧ (Z.γ i).re ≤ H + n + 1} : Set ι).ncard : ℝ)
      ≤ ν (H + n) := fun n => hC.pos _ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have cntN : ∀ n : ℕ, (({i | H + n ≤ -(Z.γ i).re ∧ -(Z.γ i).re ≤ H + n + 1} : Set ι).ncard : ℝ)
      ≤ ν (H + n) := fun n => hC.neg _ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have htail : ∑' j : ↑((V : Set ι)ᶜ), |kterm Z.γ S c j| ≤ K * thmQV_R ν H μ D σ := by
    refine Real.tsum_le_of_sum_le (fun _ => abs_nonneg _) fun u => ?_
    refine ((Finset.sum_map u (Function.Embedding.subtype _)
      (fun i => |kterm Z.γ S c i|)).symm).trans_le ?_
    set t := u.map (Function.Embedding.subtype _)
    have ht : ∀ i ∈ t, H < |(Z.γ i).re| := fun i hi => by
      obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hi
      have hj := j.2
      simp only [hVdef, Set.mem_compl_iff, Finset.mem_coe, Set.Finite.mem_toFinset,
        Set.mem_setOf_eq, not_le] at hj
      exact hj
    rw [← Finset.sum_filter_add_sum_filter_not t (fun i => 0 ≤ (Z.γ i).re)]
    have htP : ∀ i ∈ t.filter (fun i => 0 ≤ (Z.γ i).re), H ≤ (Z.γ i).re := fun i hi => by
      obtain ⟨hit, h0⟩ := Finset.mem_filter.mp hi
      have := ht i hit; rw [abs_of_nonneg h0] at this; exact this.le
    have htN : ∀ i ∈ t.filter (fun i => ¬ 0 ≤ (Z.γ i).re), H ≤ -(Z.γ i).re := fun i hi => by
      obtain ⟨hit, h0⟩ := Finset.mem_filter.mp hi
      have := ht i hit; rw [abs_of_neg (not_le.mp h0)] at this; exact this.le
    rw [hRsplit, mul_add]
    rcases le_total 0 c with hc | hc
    · rw [abs_of_nonneg hc] at hcμ
      have dP : ∀ i (n : ℕ), H + n ≤ (Z.γ i).re → μ + n ≤ |(Z.γ i).re - c| :=
        fun i n h => le_trans (by linarith) (le_abs_self _)
      have dN : ∀ i (n : ℕ), H + n ≤ -(Z.γ i).re → H + n ≤ |(Z.γ i).re - c| :=
        fun i n h => le_trans (by linarith) (neg_le_abs _)
      have hP := thmQV_side_sum Z (fun i => (Z.γ i).re) finP cntP hS hSσ hμ hsA
        (fun n => (hneg n).1) dP _ htP
      have hN := thmQV_side_sum Z (fun i => -(Z.γ i).re) finN cntN hS hSσ hH hsB
        (fun n => (hneg n).2) dN _ htN
      linarith
    · rw [abs_of_nonpos hc] at hcμ
      have dP : ∀ i (n : ℕ), H + n ≤ (Z.γ i).re → H + n ≤ |(Z.γ i).re - c| :=
        fun i n h => le_trans (by linarith) (le_abs_self _)
      have dN : ∀ i (n : ℕ), H + n ≤ -(Z.γ i).re → μ + n ≤ |(Z.γ i).re - c| :=
        fun i n h => le_trans (by linarith) (neg_le_abs _)
      have hP := thmQV_side_sum Z (fun i => (Z.γ i).re) finP cntP hS hSσ hH hsB
        (fun n => (hneg n).2) dP _ htP
      have hN := thmQV_side_sum Z (fun i => -(Z.γ i).re) finN cntN hS hSσ hμ hsA
        (fun n => (hneg n).1) dN _ htN
      linarith
  have hneg' : -(∑' j : ↑((V : Set ι)ᶜ), |kterm Z.γ S c j|)
      ≤ ∑' j : ↑((V : Set ι)ᶜ), kterm Z.γ S c j := by
    rw [← tsum_neg]; exact hsc.abs.neg.tsum_le_tsum (fun j => neg_abs_le _) hsc
  have hKpos : 0 < K := Real.exp_pos _
  have : K * thmQV_R ν H μ D σ < K := mul_lt_of_lt_one_right hKpos hR
  linarith

/-- **Theorem V (verified range, without ε)**, with the near-zero facts as hypotheses:
(a) every `c ∈ [0, H − d₁]` has a verified zero within `γ₁`; (b) every `c ∈ [H − d₁, H − μ*]`
has a verified zero within `D_{H−c}`. If `R(d₁, γ₁, σ) < 1` and `R(μ*, D_{μ*}, σ) < 1`
(admissible values; the paper takes the smallest ones), then `k_S(c) > 0` for
`|c| ≤ H − μ*` and `0 < S ≤ σ`. -/
theorem thmQV_theoremV (Z : Spectrum ι) {ν : ℝ → ℝ} {H A σ γ₁ d₁ G₁ μs : ℝ}
    (hPT : PlattTrudgian Z H) (hC : TrudgianWindowCount Z ν H)
    (hν1 : ∀ t, H ≤ t → 1 ≤ ν t) (hνg : ∀ n : ℕ, ν (H + n) ≤ A * (1 + n))
    (hd₁0 : 0 ≤ d₁) (hμs0 : 0 ≤ μs) (hG₁ : 0 ≤ G₁)
    (hd₁ : thmQV_R ν H d₁ γ₁ σ < 1) (hμs : thmQV_R ν H μs (thmQV_Dmu G₁ μs) σ < 1)
    (hnearA : ∀ c, 0 ≤ c → c ≤ H - d₁ → ∃ i, |(Z.γ i).re| ≤ H ∧ |(Z.γ i).re - c| ≤ γ₁)
    (hnearB : ∀ c, H - d₁ ≤ c → c ≤ H - μs →
      ∃ i, |(Z.γ i).re| ≤ H ∧ |(Z.γ i).re - c| ≤ thmQV_Dmu G₁ (H - c))
    (c : ℝ) (hc : |c| ≤ H - μs) (S : ℝ) (hS : 0 < S) (hSσ : S ≤ σ) : 0 < k Z.γ S c := by
  -- a verified zero near `|c|` gives one near `c`, by the symmetry `γ ↦ −γ`
  have hsymm : ∀ D : ℝ, (∃ i, |(Z.γ i).re| ≤ H ∧ abs ((Z.γ i).re - |c|) ≤ D) →
      ∃ i, |(Z.γ i).re| ≤ H ∧ |(Z.γ i).re - c| ≤ D := by
    rintro D ⟨i, hi, hiD⟩
    rcases le_total 0 c with h | h
    · rw [abs_of_nonneg h] at hiD; exact ⟨i, hi, hiD⟩
    · obtain ⟨j, hj⟩ := Z.neg i
      have hre : (Z.γ j).re = -(Z.γ i).re := by rw [hj, Complex.neg_re]
      refine ⟨j, by rwa [hre, abs_neg], ?_⟩
      rw [abs_of_nonpos h] at hiD
      rw [hre, show -(Z.γ i).re - c = -((Z.γ i).re - -c) by ring, abs_neg]; exact hiD
  rcases le_or_gt |c| (H - d₁) with h1 | h1
  · obtain ⟨i, hi, hiD⟩ := hsymm γ₁ (hnearA |c| (abs_nonneg c) h1)
    exact thmQV_V_core Z hPT hC hν1 hνg hS hSσ hd₁0 h1 hd₁ i hi hiD
  · obtain ⟨i, hi, hiD⟩ := hsymm (thmQV_Dmu G₁ μs) (by
      obtain ⟨i, hi, hiD⟩ := hnearB |c| h1.le hc
      exact ⟨i, hi, hiD.trans (thmQV_Dmu_anti hG₁ (by linarith))⟩)
    exact thmQV_V_core Z hPT hC hν1 hνg hS hSσ hμs0 hc hμs i hi hiD

/-! ### The near-zero facts (a), (b) from a zero-gap property -/

/-- **Zero gap**: every interval `[T, T + G(T)]` with `T ≥ t_G` (and `T + G(T) ≤ H`) contains the
height of a zero. -/
structure ZeroGap (Z : Spectrum ι) (G : ℝ → ℝ) (tG H : ℝ) : Prop where
  gap : ∀ T, tG ≤ T → T + G T ≤ H → ∃ i, T ≤ (Z.γ i).re ∧ (Z.γ i).re ≤ T + G T

/-- The counting function `N(T) = #{ρ : 0 < t_ρ ≤ T}` (with multiplicity). -/
def thmQV_N (Z : Spectrum ι) (T : ℝ) : ℕ := ({i | 0 < (Z.γ i).re ∧ (Z.γ i).re ≤ T} : Set ι).ncard

/-- **Trudgian's bound on `S(T)`**, with `S(T) = N(T) − 1 − ϑ(T)/π` (Riemann–von Mangoldt;
`ϑ` the Riemann–Siegel theta function): `|S(T)| ≤ E(T)` for `T ≥ t_G`. Named hypothesis
(Trudgian, *J. Number Theory* 134 (2014), Theorem 1: `|S(T)| ≤ 0.112 log T + 0.278 log log T + 2.510`
for `T ≥ e`, the `trudE` of `T16_03_CertifiedBounds.lean`). Platt–Trudgian (2021) states no bound on `S(T)`:
this one is cited on its own. -/
structure TrudgianS (Z : Spectrum ι) (ϑ E : ℝ → ℝ) (tG : ℝ) : Prop where
  bound : ∀ T, tG ≤ T → |(thmQV_N Z T : ℝ) - 1 - ϑ T / Real.pi| ≤ E T

/-- **Increment of ϑ** over `[T, T + G(T)]`: `ϑ(T + G) − ϑ(T) > π(E(T) + E(T + G))`. Stated here for
any `ϑ`, `E`, `G`. For the Riemann–Siegel `ϑ`, Trudgian's `E` and the paper's `G`, from `t_G = 28` and for
EVERY `H`, it is **proved** in the companion file `T16_08_ZeroGap.lean` (`ThetaGap.thetaIncrement_rs`), in closed
form; the 2 540 pieces in balls of the paper's gap lemma compute it on a bounded range. -/
structure ThetaIncrement (ϑ E G : ℝ → ℝ) (tG H : ℝ) : Prop where
  incr : ∀ T, tG ≤ T → T + G T ≤ H → Real.pi * (E T + E (T + G T)) < ϑ (T + G T) - ϑ T

/-- Trudgian's bound and the increment of ϑ place a zero in every `[T, T + G(T)]`. -/
theorem thmQV_zeroGap (Z : Spectrum ι) {ϑ E G : ℝ → ℝ} {tG H : ℝ}
    (hS : TrudgianS Z ϑ E tG) (hθ : ThetaIncrement ϑ E G tG H) (hG : ∀ T, tG ≤ T → 0 ≤ G T) :
    ZeroGap Z G tG H := by
  refine ⟨fun T hT hTH => ?_⟩
  by_contra hno
  push Not at hno
  have hset : ({i | 0 < (Z.γ i).re ∧ (Z.γ i).re ≤ T + G T} : Set ι)
      = {i | 0 < (Z.γ i).re ∧ (Z.γ i).re ≤ T} := by
    ext i
    simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨h0, h1⟩
      refine ⟨h0, ?_⟩
      by_contra h2
      exact absurd h1 (not_le.mpr (hno i (not_le.mp h2).le))
    · rintro ⟨h0, h1⟩; exact ⟨h0, by linarith [hG T hT]⟩
  have hN : thmQV_N Z (T + G T) = thmQV_N Z T := by unfold thmQV_N; rw [hset]
  have h1 := abs_le.mp (hS.bound T hT)
  have h2 := abs_le.mp (hS.bound (T + G T) (by linarith [hG T hT]))
  have h3 := hθ.incr T hT hTH
  rw [hN] at h2
  have hpi := Real.pi_pos
  have : ϑ (T + G T) / Real.pi - ϑ T / Real.pi ≤ E T + E (T + G T) := by linarith
  rw [← sub_div, div_le_iff₀ hpi] at this
  nlinarith

/-- **The certified low zeros** (Arb computation of the paper): heights `z 0, …, z m`, each within `η`
of the ordinate of a verified zero, with `z 0 ≤ γ₁ − η`, consecutive gaps `≤ 2(γ₁ − η)`, and
`z m + γ₁ − η ≥ t₀`. A ball certificate gives an enclosure, not an exact ordinate: `η` is its radius, and
`γ₁` is widened by it. The exact form is the case `η = 0`. -/
structure LowZeros (Z : Spectrum ι) (H γ₁ t₀ : ℝ) : Prop where
  pts : ∃ (m : ℕ) (z : ℕ → ℝ) (η : ℝ), 0 ≤ η ∧ z 0 ≤ γ₁ - η ∧
    (∀ j < m, z (j + 1) - z j ≤ 2 * (γ₁ - η)) ∧ t₀ ≤ z m + (γ₁ - η) ∧
    ∀ j ≤ m, ∃ i, |(Z.γ i).re| ≤ H ∧ |(Z.γ i).re - z j| ≤ η

lemma thmQV_cover (m : ℕ) (z : ℕ → ℝ) {γ₁ t₀ : ℝ} (h0 : z 0 ≤ γ₁)
    (hstep : ∀ j < m, z (j + 1) - z j ≤ 2 * γ₁) (hlast : t₀ ≤ z m + γ₁) (c : ℝ) (hc0 : 0 ≤ c)
    (hct : c ≤ t₀) : ∃ j ≤ m, |z j - c| ≤ γ₁ := by
  classical
  have hex : ∃ j, c ≤ z j + γ₁ ∧ j ≤ m := ⟨m, by linarith, le_rfl⟩
  obtain ⟨hcj, hjm⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, hjm, abs_le.mpr ⟨by linarith, ?_⟩⟩
  rcases hj : Nat.find hex with _ | j'
  · rw [hj] at hcj; linarith
  · have hmin := Nat.find_min hex (show j' < Nat.find hex by omega)
    rw [hj] at hjm hcj
    have hj'm : j' ≤ m := by omega
    have : ¬ c ≤ z j' + γ₁ := fun h' => hmin ⟨h', hj'm⟩
    have hs := hstep j' (by omega)
    linarith

/-- **(a) from the gap**: below `t₀ = t_G + G(t_G)/2` by the certified low zeros, above by
`G(t_G)/2 ≤ γ₁` and the gap property (`G` antitone on `[t_G, ∞)`). -/
theorem thmQV_nearA (Z : Spectrum ι) {G : ℝ → ℝ} {tG H γ₁ d₁ : ℝ}
    (hgap : ZeroGap Z G tG H) (hanti : AntitoneOn G (Set.Ici tG)) (htG : 0 ≤ tG)
    (hGt : G tG / 2 ≤ γ₁) (hG0 : 0 ≤ G tG) (hγd : γ₁ ≤ d₁)
    (hlow : LowZeros Z H γ₁ (tG + G tG / 2)) :
    ∀ c, 0 ≤ c → c ≤ H - d₁ → ∃ i, |(Z.γ i).re| ≤ H ∧ |(Z.γ i).re - c| ≤ γ₁ := by
  intro c hc0 hcH
  rcases le_or_gt c (tG + G tG / 2) with h | h
  · obtain ⟨m, z, η, _, h0, hstep, hlast, hz⟩ := hlow.pts
    obtain ⟨j, hjm, hj⟩ := thmQV_cover m z h0 hstep hlast c hc0 h
    obtain ⟨i, hi, hiz⟩ := hz j hjm
    refine ⟨i, hi, (abs_sub_le _ (z j) _).trans ?_⟩
    linarith
  · set T := c - G tG / 2 with hTd
    have hT : tG ≤ T := by linarith
    have hGT : G T ≤ G tG := hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hT) hT
    obtain ⟨i, hi1, hi2⟩ := hgap.gap T hT (by linarith)
    refine ⟨i, abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-- **(b) from the gap**: near `H`, `G ≤ G₁` from `H − d₁ − G₁ − 1` on (`G` antitone and
`G(H − d₁ − G₁ − 1) ≤ G₁`, the paper's fixed point). -/
theorem thmQV_nearB (Z : Spectrum ι) {G : ℝ → ℝ} {tG H d₁ G₁ : ℝ}
    (hgap : ZeroGap Z G tG H) (hanti : AntitoneOn G (Set.Ici tG)) (htG : 0 ≤ tG)
    (hstart : tG ≤ H - d₁ - G₁ - 1) (hG₁ : G (H - d₁ - G₁ - 1) ≤ G₁) (hG₁0 : 0 ≤ G₁) :
    ∀ c, H - d₁ ≤ c → c ≤ H →
      ∃ i, |(Z.γ i).re| ≤ H ∧ |(Z.γ i).re - c| ≤ thmQV_Dmu G₁ (H - c) := by
  intro c hc1 hc2
  have hbound : ∀ T, H - d₁ - G₁ - 1 ≤ T → G T ≤ G₁ := fun T hT =>
    (hanti (Set.mem_Ici.mpr hstart) (Set.mem_Ici.mpr (hstart.trans hT)) hT).trans hG₁
  unfold thmQV_Dmu
  split_ifs with h
  · set T := c - G₁ / 2 with hTd
    have hT : H - d₁ - G₁ - 1 ≤ T := by linarith
    have hGT := hbound T hT
    obtain ⟨i, hi1, hi2⟩ := hgap.gap T (hstart.trans hT) (by linarith)
    refine ⟨i, abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  · set T := c - G₁ with hTd
    have hT : H - d₁ - G₁ - 1 ≤ T := by linarith
    have hGT := hbound T hT
    obtain ⟨i, hi1, hi2⟩ := hgap.gap T (hstart.trans hT) (by linarith)
    refine ⟨i, abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-- **Theorem V (verified range, without ε)**, assembled: Platt–Trudgian, Trudgian's window count
`ν` (`ν ≥ 1`, linear growth), Trudgian's bound on `S(T)`, the increment of `ϑ`, `G` positive and
antitone on `[t_G, ∞)` with `G(t_G)/2 ≤ γ₁`, the certified low zeros up to `t_G + G(t_G)/2`,
the fixed-point bound `G(H − d₁ − G₁ − 1) ≤ G₁`, and admissible `d₁, μ*`:
`R(d₁, γ₁, σ) < 1`, `R(μ*, D_{μ*}, σ) < 1`. Then `k_S(c) > 0` for `|c| ≤ H − μ*`, `0 < S ≤ σ`. -/
theorem thmQV_theoremV_full (Z : Spectrum ι) {ν ϑ E G : ℝ → ℝ} {H A σ γ₁ d₁ G₁ μs tG : ℝ}
    (hPT : PlattTrudgian Z H) (hC : TrudgianWindowCount Z ν H)
    (hν1 : ∀ t, H ≤ t → 1 ≤ ν t) (hνg : ∀ n : ℕ, ν (H + n) ≤ A * (1 + n))
    (hTS : TrudgianS Z ϑ E tG) (hθ : ThetaIncrement ϑ E G tG H)
    (hGpos : ∀ T, tG ≤ T → 0 ≤ G T) (hanti : AntitoneOn G (Set.Ici tG)) (htG : 0 ≤ tG)
    (hGt : G tG / 2 ≤ γ₁) (hlow : LowZeros Z H γ₁ (tG + G tG / 2))
    (hstart : tG ≤ H - d₁ - G₁ - 1) (hG₁ : G (H - d₁ - G₁ - 1) ≤ G₁)
    (hσ : 0 < σ) (hγ₁ : 0 ≤ γ₁) (hd₁0 : 0 ≤ d₁) (hμs0 : 0 ≤ μs)
    (hd₁ : thmQV_R ν H d₁ γ₁ σ < 1) (hμs : thmQV_R ν H μs (thmQV_Dmu G₁ μs) σ < 1)
    (c : ℝ) (hc : |c| ≤ H - μs) (S : ℝ) (hS : 0 < S) (hSσ : S ≤ σ) : 0 < k Z.γ S c := by
  have hH : 0 ≤ H := by linarith [abs_nonneg c]
  have hν1' : ∀ n : ℕ, 1 ≤ ν (H + n) := fun n =>
    hν1 _ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hν0 : ∀ n : ℕ, 0 ≤ ν (H + n) := fun n => by linarith [hν1' n]
  -- `R(d₁, γ₁, σ) < 1` forces `d₁ > γ₁`
  have hγd : γ₁ ≤ d₁ := by
    have := (thmQV_R_terms ν hσ (thmQV_R_summable ν (μ := d₁) (D := γ₁) hσ hν0 hνg) hν1' hd₁ 0).1
    simp only [Nat.cast_zero, add_zero] at this
    nlinarith
  have hG₁0 : 0 ≤ G₁ := le_trans (hGpos _ hstart) hG₁
  have hgap := thmQV_zeroGap (H := H) Z hTS hθ hGpos
  exact thmQV_theoremV Z hPT hC hν1 hνg hd₁0 hμs0 hG₁0 hd₁ hμs
    (thmQV_nearA Z hgap hanti htG hGt (hGpos tG le_rfl) hγd hlow)
    (fun c h1 h2 => thmQV_nearB Z hgap hanti htG hstart hG₁ hG₁0 c h1 (by linarith))
    c hc S hS hSσ

/-- Theorem V with the paper's `ν` (`H ≥ 2π`). -/
theorem thmQV_theoremV_paper (Z : Spectrum ι) {ϑ E G : ℝ → ℝ} {H σ γ₁ d₁ G₁ μs tG : ℝ}
    (hH : 2 * Real.pi ≤ H)
    (hPT : PlattTrudgian Z H) (hC : TrudgianWindowCount Z nuTrudgian H)
    (hTS : TrudgianS Z ϑ E tG) (hθ : ThetaIncrement ϑ E G tG H)
    (hGpos : ∀ T, tG ≤ T → 0 ≤ G T) (hanti : AntitoneOn G (Set.Ici tG)) (htG : 0 ≤ tG)
    (hGt : G tG / 2 ≤ γ₁) (hlow : LowZeros Z H γ₁ (tG + G tG / 2))
    (hstart : tG ≤ H - d₁ - G₁ - 1) (hG₁ : G (H - d₁ - G₁ - 1) ≤ G₁)
    (hσ : 0 < σ) (hγ₁ : 0 ≤ γ₁) (hd₁0 : 0 ≤ d₁) (hμs0 : 0 ≤ μs)
    (hd₁ : thmQV_R nuTrudgian H d₁ γ₁ σ < 1)
    (hμs : thmQV_R nuTrudgian H μs (thmQV_Dmu G₁ μs) σ < 1)
    (c : ℝ) (hc : |c| ≤ H - μs) (S : ℝ) (hS : 0 < S) (hSσ : S ≤ σ) : 0 < k Z.γ S c :=
  thmQV_theoremV_full Z hPT hC (fun t ht => nuTrudgian_ge_one (by linarith))
    (nuTrudgian_growth (by linarith [Real.pi_pos])) hTS hθ hGpos hanti htG hGt hlow hstart hG₁
    hσ hγ₁ hd₁0 hμs0 hd₁ hμs c hc S hS hSσ

end ThmQV

end Final5

/-! ## The last line (call to action) -/

/-- If the Hand closes at every notch, every single-translate smoothed density is nonnegative (below `H`
by the verified range `hV`, above `H` by the notch `δ = S / (2 S₀(|c|))`). -/
theorem nonneg_of_pincer (γ : ι → ℂ) (S₀ : ℝ → ℝ) (H : ℝ) (hS₀ : ∀ c, 0 ≤ S₀ c)
    (hV : ∀ c : ℝ, |c| < H → ∀ S : ℝ, 0 < S → 0 ≤ k γ S c)
    (hP : ∀ δ : ℝ, 0 < δ → PincerAt γ S₀ H δ) :
    ∀ S : ℝ, 0 < S → ∀ c : ℝ, 0 ≤ k γ S c := by
  intro S hS c
  by_cases h : |c| < H
  · exact hV c h S hS
  · push Not at h
    by_cases h0 : S₀ |c| = 0
    · exact hP 1 one_pos c h S (by rw [h0]; linarith)
    · have hpos : 0 < S₀ |c| := lt_of_le_of_ne (hS₀ _) (Ne.symm h0)
      refine hP (S / (2 * S₀ |c|)) (div_pos hS (by linarith)) c h S ?_
      have : 2 * (S / (2 * S₀ |c|)) * S₀ |c| = S := by field_simp
      exact this.le

/- No `sorry` and no `axiom`.
  Proved without any `sorry` (`#print axioms`: only `propext`, `Classical.choice`,
  `Quot.sound`): `RH_of_pure`, `zeta_ne_zero_real`,
  `approximation`, `zeroCount`, `rh_of_translates_density`, `summable_Q`, `presence`, `barrier`, `barrier_blind`, `convergence`, `pure_of_k_nonneg`
  (Theorem R), `pure_of_k_nonneg_above`, `emergence_semigroup` (Lemma H),
  `propagation`, `implicationIII_iff_RH`, `hand_corollary`, `rh_of_hand`.
  open: none as a `sorry` — Implication III / RH is stated as the `Prop` `ImplicationIII` and as
    the hypothesis `hP` below, never asserted.
  `axiom`s: none. Classical results (Platt–Trudgian, Trudgian's bound on S(T)) and certified
  computations (K of the middle finger) enter as explicit hypotheses (`hbelow`,
  `IsMiddle`). -/

/-- **The last line.** The Hand at every notch gives the Riemann hypothesis (direction `⇐` of
the Hand Corollary, through Theorem R and `RH_of_pure`), the verification of Platt and Trudgian
being `hbelow`. The notch `½` is proved under `ExplicitFormula` with a constant index
(`HalfNotchBound.half_notch_index`), and, for ζ, with the paper's index `S₀(|c|)` above the verified height
(`SignW.index_W_zeta`; from `10³`, `WRange.index_W_zeta_1000`); the notches `δ < ½` are open:
together they are Implication III. -/
theorem rh_of_hand (Z : Spectrum ι) (S₀ : ℝ → ℝ) (H : ℝ) (hS₀ : ∀ c, 0 < S₀ c)
    (hbelow : ∀ i, |(Z.γ i).re| < H → (Z.γ i).im = 0)
    (hP : ∀ δ : ℝ, 0 < δ → HandClosedAt Z.γ S₀ H δ) : RiemannHypothesis :=
  (hand_corollary Z S₀ H hS₀ hbelow).mpr hP

end Topimatic
