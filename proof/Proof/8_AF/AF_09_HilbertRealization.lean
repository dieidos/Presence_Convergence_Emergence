/- Principal attachment: AF; location: Proof.
Used by the 33 anchors: AF, T1. -/
import Proof.«4_Entry_before_P».«42_Density_and_rigidity».T03_02_Density
import Proof.«1_Framework».T01_02_ZetaSpectrum
import Proof.«4_Entry_before_P».«42_Density_and_rigidity».T03_01_OneWidthDensity

/-!
# Theorem 4.2.b: aligning Lean with the article

* `form_neg_one_of_density`: the value `−1` as the paper derives it, from the density, through the vector
  `i(e_γ − e_γ̄)`; `form_neg_one_of_not_pure` reaches it by another path.

No `sorry`, no `axiom`.
-/

open Complex Topimatic Topimatic.RigidityFull
open scoped ENNReal

noncomputable section

namespace Topimatic.RigidityAlign

variable {ι : Type*}

/-! ## The density in `ℓ²` -/


/-! ## The value `−1`, from the density -/

/-- **The value `−1`, as the paper derives it.** A zero off the line gives the vector `i(e_γ − e_γ̄)` of
`Fix J`, which the density reaches: the ratio then comes as close to `−1` as one wishes. -/
theorem form_neg_one_of_density (Z : Spectrum ι) (hoff : ¬ Pure Z.γ) (S : ℝ) (hS : 0 < S)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (cs : Finset ℝ) (a : ℝ → ℝ), Summable (fun i => ‖transl S cs a (Z.γ i)‖ ^ 2) ∧
      0 < ∑' i, ‖transl S cs a (Z.γ i)‖ ^ 2 ∧
      Q Z.γ (transl S cs a) ≤ (-1 + ε) * ∑' i, ‖transl S cs a (Z.γ i)‖ ^ 2 := by
  obtain ⟨i₀, hy⟩ : ∃ i₀, (Z.γ i₀).im ≠ 0 := by
    by_contra h
    push Not at h
    exact hoff h
  obtain ⟨c₀, hc₀, hlev⟩ := RigidityFull.exists_generic Z
  have hA := (all_classes Z S hS c₀ hc₀ hlev i₀).2 hy
  set η := min (1 / 4) (ε / 8) with hη
  have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
  obtain ⟨G, ⟨cs, a, rfl⟩, hs, hl⟩ := hA η hη0
  have hsN := summable_norm_transl Z S hS cs a
  set T := tV Z (Z.γ i₀) I with hT
  have hTre : ∀ i, (T i).re = 0 := by
    intro i
    simp only [hT, tV]
    split_ifs <;> simp
  have hTi : T i₀ = I := by simp [hT, tV]
  -- each term of `Q + ‖ΦG‖²` is twice a squared real part, which `T` does not have
  have hpt : ∀ i, ((transl S cs a (Z.γ i)) ^ 2).re
      ≤ -‖transl S cs a (Z.γ i)‖ ^ 2 + 2 * ‖transl S cs a (Z.γ i) - T i‖ ^ 2 := by
    intro i
    set w := transl S cs a (Z.γ i) with hw
    have h1 : w.re ^ 2 ≤ ‖w - T i‖ ^ 2 := by
      have e : (w - T i).re = w.re := by rw [Complex.sub_re, hTre i, sub_zero]
      have h2 := Complex.abs_re_le_norm (w - T i)
      rw [e] at h2
      calc w.re ^ 2 = |w.re| ^ 2 := (sq_abs _).symm
        _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) h2 2
    have hq : (w ^ 2).re = w.re * w.re - w.im * w.im := by rw [sq, Complex.mul_re]
    have hn : ‖w‖ ^ 2 = w.re * w.re + w.im * w.im := by
      rw [Complex.sq_norm, Complex.normSq_apply]
    rw [hq, hn]
    nlinarith
  have hQ : Q Z.γ (transl S cs a)
      ≤ -(∑' i, ‖transl S cs a (Z.γ i)‖ ^ 2) + 2 * ∑' i, ‖transl S cs a (Z.γ i) - T i‖ ^ 2 := by
    calc Q Z.γ (transl S cs a)
        ≤ ∑' i, (-‖transl S cs a (Z.γ i)‖ ^ 2 + 2 * ‖transl S cs a (Z.γ i) - T i‖ ^ 2) :=
          (thmQV_summable_transl_sq Z S hS cs a).tsum_le_tsum hpt (hsN.neg.add (hs.mul_left 2))
      _ = _ := by rw [hsN.neg.tsum_add (hs.mul_left 2), tsum_neg, tsum_mul_left]
  -- the norm stays away from zero: at `i₀`, `T` has modulus one
  have hd : ‖transl S cs a (Z.γ i₀) - T i₀‖ ^ 2 ≤ ∑' i, ‖transl S cs a (Z.γ i) - T i‖ ^ 2 :=
    hs.le_tsum i₀ fun _ _ => by positivity
  have hd2 : ‖transl S cs a (Z.γ i₀) - T i₀‖ ≤ 1 / 2 := by
    have h4 : η ≤ 1 / 4 := min_le_left _ _
    have h5 : ‖transl S cs a (Z.γ i₀) - T i₀‖ ^ 2 < (1 / 2) ^ 2 := by
      have : ((1 : ℝ) / 2) ^ 2 = 1 / 4 := by norm_num
      linarith
    exact (lt_of_pow_lt_pow_left₀ 2 (by norm_num) h5).le
  have hG0 : 1 / 2 ≤ ‖transl S cs a (Z.γ i₀)‖ := by
    have h1 : ‖T i₀‖ = 1 := by rw [hTi, Complex.norm_I]
    have h2 := norm_sub_norm_le (T i₀) (transl S cs a (Z.γ i₀))
    rw [norm_sub_rev (T i₀), h1] at h2
    linarith
  have hN : 1 / 4 ≤ ∑' i, ‖transl S cs a (Z.γ i)‖ ^ 2 := by
    have h1 := hsN.le_tsum i₀ fun _ _ => by positivity
    have h2 : (1 / 2 : ℝ) ^ 2 ≤ ‖transl S cs a (Z.γ i₀)‖ ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hG0 2
    have : ((1 : ℝ) / 2) ^ 2 = 1 / 4 := by norm_num
    linarith
  refine ⟨cs, a, hsN, by linarith, ?_⟩
  have h8 : η ≤ ε / 8 := min_le_right _ _
  nlinarith

/-! ## `W = A*MA` -/

section Mirror

variable {n : Type*} [Fintype n] [DecidableEq n]


end Mirror

/-! ## `A*MA` is real: the involution of the zeros, with their orders -/

section Involution

open Filter Topology

lemma xi_one_sub (s : ℂ) : xi (1 - s) = xi s := by
  unfold xi
  rw [completedRiemannZeta₀_one_sub]
  ring

lemma order_one_sub_xi (s : ℂ) (n : ℕ) (h : analyticOrderAt xi s = n) :
    analyticOrderAt xi (1 - s) = n := by
  have han : ∀ w, AnalyticAt ℂ xi w := fun w => differentiable_xi.analyticAt w
  obtain ⟨u, hu, hu0, hev⟩ := (han s).analyticOrderAt_eq_natCast.mp h
  have hmap : Tendsto (fun z : ℂ => 1 - z) (𝓝 (1 - s)) (𝓝 s) :=
    (continuous_const.sub continuous_id).tendsto' (1 - s) s (by simp)
  refine (han (1 - s)).analyticOrderAt_eq_natCast.mpr
    ⟨fun z => (-1) ^ n * u (1 - z), ?_, ?_, ?_⟩
  · have hu' : AnalyticAt ℂ u (1 - (1 - s)) := by rwa [sub_sub_cancel]
    exact analyticAt_const.mul (hu'.comp (by fun_prop))
  · simp only [sub_sub_cancel]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hu0
  · filter_upwards [hmap.eventually hev] with z hz
    rw [← xi_one_sub z, hz]
    simp only [smul_eq_mul]
    have e : 1 - z - s = -(z - (1 - s)) := by ring
    rw [e, neg_pow]
    ring

lemma order_conj_zeta (s : ℂ) (hs : s ≠ 1) (n : ℕ) (h : analyticOrderAt riemannZeta s = n) :
    analyticOrderAt riemannZeta ((starRingEnd ℂ) s) = n := by
  have hs' : (starRingEnd ℂ) s ≠ 1 := fun e => hs (by
    have := congrArg (starRingEnd ℂ) e
    simpa using this)
  have han : ∀ w : ℂ, w ≠ 1 → AnalyticAt ℂ riemannZeta w := fun w hw =>
    ZetaSpectrum.analyticOnNhd_zeta w hw
  obtain ⟨u, hu, hu0, hev⟩ := (han s hs).analyticOrderAt_eq_natCast.mp h
  have hmap : Tendsto (fun z : ℂ => (starRingEnd ℂ) z) (𝓝 ((starRingEnd ℂ) s)) (𝓝 s) :=
    Complex.continuous_conj.tendsto' _ s (by simp)
  refine (han _ hs').analyticOrderAt_eq_natCast.mpr
    ⟨fun z => (starRingEnd ℂ) (u ((starRingEnd ℂ) z)), ?_, ?_, ?_⟩
  · rw [Complex.analyticAt_iff_eventually_differentiableAt]
    have hd := Complex.analyticAt_iff_eventually_differentiableAt.mp hu
    filter_upwards [hmap.eventually hd] with z hz
    have h3 := hz.star_star
    have e : star ((starRingEnd ℂ) z) = z := by simp
    rw [e] at h3
    exact h3
  · simpa using hu0
  · filter_upwards [hmap.eventually hev, eventually_ne_nhds hs'] with z hz hz1
    have hz2 : (starRingEnd ℂ) z ≠ 1 := fun e => hz1 (by
      have := congrArg (starRingEnd ℂ) e
      simpa using this)
    have hconj := ZetaSpectrum.zeta_conj hz2
    rw [Complex.conj_conj] at hconj
    rw [hconj, hz]
    simp [smul_eq_mul, map_mul, map_pow, map_sub]

/-- **The order of `ζ` is the same at a zero and at its mirror.** -/
lemma order_mirror (s : ℂ) (h0 : 0 < s.re) (h1 : s.re < 1) :
    analyticOrderAt riemannZeta (1 - (starRingEnd ℂ) s) = analyticOrderAt riemannZeta s := by
  have hs1 : s ≠ 1 := by rintro rfl; simp at h1
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (ZetaSpectrum.order_ne_top hs1)
  rw [← hn]
  have h2 := order_conj_zeta s hs1 n hn.symm
  have hc0 : 0 < ((starRingEnd ℂ) s).re := by simpa using h0
  have hc1 : ((starRingEnd ℂ) s).re < 1 := by simpa using h1
  rw [analyticOrderAt_zeta_eq_xi _ hc0 hc1] at h2
  have h3 := order_one_sub_xi _ n h2
  have hm0 : 0 < (1 - (starRingEnd ℂ) s).re := by simp; linarith
  have hm1 : (1 - (starRingEnd ℂ) s).re < 1 := by simp; linarith
  rw [analyticOrderAt_zeta_eq_xi _ hm0 hm1]
  exact h3

/-- **The mirror on the indices.** Multiplicities included, there is a permutation of the indices that sends
each ordinate to its conjugate. -/
theorem exists_mirror_equiv (Z : Spectrum ι) : ∃ e : ι ≃ ι, ∀ i, Z.γ (e i) = (starRingEnd ℂ) (Z.γ i) := by
  classical
  have hfib : ∀ w : ℂ, Nonempty ({i // Z.γ i = w} ≃ {i // Z.γ i = (starRingEnd ℂ) w}) := by
    intro w
    by_cases hw : ∃ i, Z.γ i = w
    · obtain ⟨i, hi⟩ := hw
      set s : ℂ := 1 / 2 + I * w with hs
      set s' : ℂ := 1 / 2 + I * (starRingEnd ℂ) w with hs'
      have hmir : s' = 1 - (starRingEnd ℂ) s := by
        simp only [hs, hs', map_add, map_mul, Complex.conj_I, map_div₀, map_one, map_ofNat]
        ring
      have hb := abs_lt.mp (Z.strip i)
      rw [hi] at hb
      have hre : s.re = 1 / 2 - w.im := re_rho w
      have h0 : 0 < s.re := by rw [hre]; linarith [hb.2]
      have h1 : s.re < 1 := by rw [hre]; linarith [hb.1]
      have hzero : riemannZeta s = 0 := by rw [hs, ← hi]; exact Z.zero i
      obtain ⟨j, hj⟩ := Z.conj i
      have hzero' : riemannZeta s' = 0 := by
        rw [hs', ← hi, ← hj]; exact Z.zero j
      have hre' : s'.re = 1 / 2 + w.im := by
        have := re_rho ((starRingEnd ℂ) w)
        rw [Complex.conj_im] at this
        rw [hs', this]
        ring
      have h0' : 0 < s'.re := by rw [hre']; linarith [hb.1]
      have h1' : s'.re < 1 := by rw [hre']; linarith [hb.2]
      have hinj : ∀ a b : ℂ, 1 / 2 + I * a = 1 / 2 + I * b ↔ a = b := fun a b =>
        ⟨fun e => mul_left_cancel₀ I_ne_zero (add_left_cancel e), fun e => by rw [e]⟩
      have heq1 : {x // Z.γ x = w} ≃ {x // 1 / 2 + I * Z.γ x = s} :=
        Equiv.subtypeEquivRight fun x => (hinj _ _).symm
      have heq2 : {x // Z.γ x = (starRingEnd ℂ) w} ≃ {x // 1 / 2 + I * Z.γ x = s'} :=
        Equiv.subtypeEquivRight fun x => (hinj _ _).symm
      have hm1 := Z.mult s hzero h0 h1
      have hm2 := Z.mult s' hzero' h0' h1'
      rw [hmir] at hm2
      have hord := order_mirror s h0 h1
      rw [hord, ← hm1] at hm2
      rw [← hmir] at hm2
      have hcard : Nat.card {x // 1 / 2 + I * Z.γ x = s'} = Nat.card {x // 1 / 2 + I * Z.γ x = s} := by
        exact_mod_cast hm2
      have hpos : Nat.card {x // 1 / 2 + I * Z.γ x = s} ≠ 0 := by
        intro h00
        have hNT : ZetaSpectrum.IsNT s := ⟨hzero, h0, h1⟩
        have := hNT.order_pos
        rw [← hm1, h00] at this
        simp at this
      have hf1 : Finite {x // 1 / 2 + I * Z.γ x = s} := Nat.finite_of_card_ne_zero hpos
      have hf2 : Finite {x // 1 / 2 + I * Z.γ x = s'} := Nat.finite_of_card_ne_zero (hcard ▸ hpos)
      haveI := Fintype.ofFinite {x // 1 / 2 + I * Z.γ x = s}
      haveI := Fintype.ofFinite {x // 1 / 2 + I * Z.γ x = s'}
      have hc' : Fintype.card {x // 1 / 2 + I * Z.γ x = s} = Fintype.card {x // 1 / 2 + I * Z.γ x = s'} := by
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
        exact hcard.symm
      exact ⟨heq1.trans ((Fintype.equivOfCardEq hc').trans heq2.symm)⟩
    · have h1 : IsEmpty {i // Z.γ i = w} := ⟨fun x => hw ⟨x.1, x.2⟩⟩
      have h2 : IsEmpty {i // Z.γ i = (starRingEnd ℂ) w} := ⟨fun x => by
        obtain ⟨j, hj⟩ := Z.conj x.1
        refine hw ⟨j, ?_⟩
        rw [hj, x.2, Complex.conj_conj]⟩
      exact ⟨Equiv.equivOfIsEmpty _ _⟩
  let F : ∀ w : ℂ, {i // Z.γ i = w} ≃ {i // Z.γ i = (starRingEnd ℂ) w} := fun w => (hfib w).some
  let σ : ℂ ≃ ℂ :=
    ⟨starRingEnd ℂ, starRingEnd ℂ, Complex.conj_conj, Complex.conj_conj⟩
  let e : ι ≃ ι := (Equiv.sigmaFiberEquiv Z.γ).symm.trans
    ((Equiv.sigmaCongr σ fun w => F w).trans (Equiv.sigmaFiberEquiv Z.γ))
  refine ⟨e, fun i => ?_⟩
  exact (F (Z.γ i) ⟨i, rfl⟩).2

variable {n : Type*} [Fintype n] [DecidableEq n]


end Involution

end Topimatic.RigidityAlign

