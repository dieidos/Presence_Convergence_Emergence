/- Principal attachment: T15; location: Proof.
Used by the 33 anchors: none; support of T15, imported by its link T15_24_Link (not a proved step of the path). -/
import Proof.«1_Framework».T01_01_Foundation
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_03_NeutralPhase
import Proof.«2_Emergence».T16_01_FineBracket
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_06_MiddleFinger
import Proof.«5_The_P_cycle».«51_Barrier_for_upper_bounds».T04_01_PropositionN

/-!
# Proposition N and the middle finger: remaining alignment with the paper

Written for T4; a module of the `Proof` library of `lakefile.toml` (the default target is `Proof`). No `sorry`, no `axiom`.

* `propN_fine_major`: Proposition N at the fine bracket, for any majorant of `B(S)`, as the paper defines `S₀`.
* `index_limit_S0`: the limit of the index for the true sum at the root, `S₀` bounded.
* `no_root_above`, `root_lt`, `index_limit_root`, `root_tendsto_zero`, `domain_le_ten`, `root_exists`, `spurious_root`:
  `S₀` is bounded, tends to `0`, exists; and the domain of its definition cannot be dropped.
-/

open Complex Filter Topology Topimatic Topimatic.Fine Topimatic.Pinch Topimatic.IndexFine

noncomputable section

namespace Topimatic.IndexAlign

variable {ι : Type*}

/-- **Proposition N, fine bracket, any majorant of `B`.** The paper defines `S₀` with `B` or with a majorant `b ≥ B(S)`,
for any `a_ψ`-like constant `a ≥ 0` and any `e = erfc κ ≥ 0`. No hypothesis of Kronecker: `b` majorises `B` itself. -/
theorem propN_fine_major (hP : PrimeNumberTheorem) (ε : ℝ) (hε : 0 < ε) :
    ∃ c₀ : ℝ, ∀ c : ℝ, c₀ ≤ c → ∀ S κ a e b : ℝ, 0 < S → 0 ≤ κ → 2 ≤ c - κ * S → 0 ≤ a → 0 ≤ e →
      primeB S ≤ b → 0 ≤ fine a e (c - κ * S) - 2 * b →
      (1 - ε) / (2 * Real.sqrt (Real.log (Real.log c))) ≤ S := by
  obtain ⟨c₀, hc₀⟩ := propN_thmW_bracket hP ε hε
  refine ⟨c₀, fun c hc S κ a e b hS hκ hx ha he hb hcrit => ?_⟩
  set x := c - κ * S with hxdef
  have hx0 : 0 < x := by linarith
  have hlog : 0 ≤ Real.log (x / 2) := Real.log_nonneg (by linarith)
  have hinv : 1 / x ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hx0 (by norm_num)]; linarith
  have hinv0 : 0 ≤ 1 / x := by positivity
  have hfac : 0 ≤ (Real.log (x / 2) - 1 / x + a + 1) * e := mul_nonneg (by linarith) he
  refine hc₀ c hc S κ (1 / x + (Real.log (x / 2) - 1 / x + a + 1) * e + 2 * (b - primeB S))
    hS hκ hx0 (by linarith) ?_
  unfold fine at hcrit
  linarith

/-- **The limit of the index, for the true sum at the root.** `S` is the root of the fine bracket, bounded. -/
theorem index_limit_S0 (κ M : ℝ) (S : ℝ → ℝ) (hκ : 0 ≤ κ)
    (hS : ∀ᶠ c in atTop, 0 ≤ S c ∧ S c ≤ M)
    (hroot : ∀ᶠ c in atTop, fine aPsi (erfcB κ) (c - κ * S c) = 2 * primeB (S c)) :
    Tendsto (fun c => 8 * (1 / Real.log (c / (2 * Real.pi))) * primeB (S c)) atTop
      (𝓝 (4 * (1 - erfcB κ))) :=
  index_limit aPsi (erfcB κ) κ M S (fun c => primeB (S c)) hκ hS hroot







/-! ## The index is bounded: `S₀` needs no hypothesis but its domain -/

lemma fine_continuousAt (a e : ℝ) {x : ℝ} (hx : 0 < x) : ContinuousAt (fine a e) x := by
  have hpi := Real.pi_pos
  have hx0 : x ≠ 0 := hx.ne'
  have h1 : x / (2 * Real.pi) ≠ 0 := by positivity
  have h2 : x / 2 ≠ 0 := by positivity
  unfold fine
  exact (((continuousAt_id.div_const _).log h1).sub (continuousAt_const.div continuousAt_id hx0)).sub
    ((((((continuousAt_id.div_const _).log h2).sub (continuousAt_const.div continuousAt_id hx0)).add
      continuousAt_const).add continuousAt_const).mul continuousAt_const)

lemma fine_tendsto (a e : ℝ) (he : e < 1) : Tendsto (fine a e) atTop atTop := by
  have hlog : Tendsto (fun x : ℝ => Real.log (x / 2)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const two_pos)
  have hinv : Tendsto (fun x : ℝ => -(1 / x)) atTop (𝓝 (-0)) :=
    (tendsto_const_nhds.div_atTop tendsto_id).neg
  have h1 : Tendsto (fun x : ℝ => Real.log (x / 2) + -(1 / x)) atTop atTop := hlog.atTop_add hinv
  have h2 : Tendsto (fun x : ℝ => (1 - e) * (Real.log (x / 2) + -(1 / x))) atTop atTop :=
    h1.const_mul_atTop (by linarith)
  have h3 : Tendsto (fun x : ℝ => (1 - e) * (Real.log (x / 2) + -(1 / x))
      + (-Real.log Real.pi - (a + 1) * e)) atTop atTop :=
    tendsto_atTop_add_const_right _ _ h2
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [fine_eq a e hx]
  ring

/-- **No root above any fixed width.** For `c` large and `s₀`, every `S` with `κS ≤ c/2` has `fine > 2B(s₀)`. -/
theorem no_root_above (a e κ s₀ : ℝ) (he : e < 1) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c, c₀ ≤ c → ∀ S, κ * S ≤ c / 2 →
      2 * primeB s₀ < fine a e (c - κ * S) := by
  have h : Tendsto (fun c : ℝ => fine a e (c / 2)) atTop atTop :=
    (fine_tendsto a e he).comp (tendsto_id.atTop_div_const two_pos)
  obtain ⟨c₁, hc₁⟩ := eventually_atTop.mp (h.eventually_gt_atTop (2 * primeB s₀))
  refine ⟨max c₁ 1, by positivity, fun c hc S hS => ?_⟩
  have hc1 : c₁ ≤ c := (le_max_left _ _).trans hc
  have hc0 : (0 : ℝ) < c := lt_of_lt_of_le (by positivity) hc
  have hb := hc₁ c hc1
  rcases eq_or_lt_of_le (show c / 2 ≤ c - κ * S by linarith) with h1 | h1
  · rw [← h1]; exact hb
  · exact hb.trans (fine_strict_mono a he (by positivity) h1)

/-- **`S₀ → 0`, without any hypothesis of boundedness.** A root of the fine bracket with `κS ≤ c/2` is below any `s₀ > 0`
once `c` is large. The condition `κS ≤ c/2` cannot be dropped: see `spurious_root`. -/
theorem root_lt (a e κ s₀ : ℝ) (he : e < 1) (hs : 0 < s₀) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c, c₀ ≤ c → ∀ S, κ * S ≤ c / 2 →
      fine a e (c - κ * S) = 2 * primeB S → S < s₀ := by
  obtain ⟨c₀, h0, h⟩ := no_root_above a e κ s₀ he
  refine ⟨c₀, h0, fun c hc S hS hr => ?_⟩
  by_contra hlt
  have hanti := asymB_primeB_anti hs (not_lt.mp hlt)
  have := h c hc S hS
  linarith

/-- **The limit of the index, with no hypothesis of boundedness:** `S` a root with `κS ≤ c/2`. -/
theorem index_limit_root {κ : ℝ} (hκ : 1 ≤ κ) (S : ℝ → ℝ)
    (hS : ∀ᶠ c in atTop, 0 < S c ∧ κ * S c ≤ c / 2)
    (hroot : ∀ᶠ c in atTop, fine aPsi (erfcB κ) (c - κ * S c) = 2 * primeB (S c)) :
    Tendsto (fun c => 8 * (1 / Real.log (c / (2 * Real.pi))) * primeB (S c)) atTop
      (𝓝 (4 * (1 - erfcB κ))) := by
  have he : erfcB κ < 1 := by linarith [asymB_erfcB_lt_half hκ]
  obtain ⟨c₀, -, h⟩ := root_lt aPsi (erfcB κ) κ 1 he one_pos
  refine index_limit_S0 κ 1 S (by linarith) ?_ hroot
  filter_upwards [hS, hroot, eventually_ge_atTop c₀] with c h1 h2 h3
  exact ⟨h1.1.le, (h c h3 _ h1.2 h2).le⟩

/-- **`S₀(c) → 0`.** -/
theorem root_tendsto_zero {κ : ℝ} (hκ : 1 ≤ κ) (S : ℝ → ℝ)
    (hS : ∀ᶠ c in atTop, 0 < S c ∧ κ * S c ≤ c / 2)
    (hroot : ∀ᶠ c in atTop, fine aPsi (erfcB κ) (c - κ * S c) = 2 * primeB (S c)) :
    Tendsto S atTop (𝓝 0) := by
  have he : erfcB κ < 1 := by linarith [asymB_erfcB_lt_half hκ]
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨c₀, -, h⟩ := root_lt aPsi (erfcB κ) κ ε he hε
  filter_upwards [hS, hroot, eventually_ge_atTop c₀] with c h1 h2 h3
  rw [Real.dist_eq, sub_zero, abs_of_pos h1.1]
  exact h c h3 _ h1.2 h2

/-- The paper's domain `S ≤ 10` satisfies `κS ≤ c/2` for `c` large. -/
theorem domain_le_ten {κ : ℝ} (hκ : 1 ≤ κ) (S : ℝ → ℝ) (hS : ∀ᶠ c in atTop, 0 < S c ∧ S c ≤ 10) :
    ∀ᶠ c in atTop, 0 < S c ∧ κ * S c ≤ c / 2 := by
  filter_upwards [hS, eventually_ge_atTop (20 * κ)] with c h1 h2
  refine ⟨h1.1, ?_⟩
  have := mul_le_mul_of_nonneg_left h1.2 (by linarith : (0 : ℝ) ≤ κ)
  linarith

lemma primeB_continuousOn {s : ℝ} (hs : 0 < s) : ContinuousOn primeB (Set.Ici s) := by
  unfold primeB
  refine continuousOn_tsum (u := fun n => primeTerm s 0 n) (fun n => ?_)
    (summable_primeTerm_zero hs) (fun n S hS => ?_)
  · have e : (fun S => primeTerm S 0 n) = fun S => ArithmeticFunction.vonMangoldt n / Real.sqrt n
        * Real.exp (-(S ^ 2 * Real.log n ^ 2) / 4) := funext fun S => primeTerm_zero_eq S n
    rw [e]
    exact Continuous.continuousOn (by fun_prop)
  · show ‖primeTerm S 0 n‖ ≤ primeTerm s 0 n
    rw [Real.norm_of_nonneg (primeTerm_zero_nonneg S n), primeTerm_zero_eq, primeTerm_zero_eq]
    apply mul_le_mul_of_nonneg_left _
      (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _))
    apply Real.exp_le_exp.mpr
    have h : s ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ hs.le hS 2
    have := mul_le_mul_of_nonneg_right h (sq_nonneg (Real.log n))
    linarith

lemma bracket_continuousOn (a e c κ s b : ℝ) (hs : 0 < s) (hκ : 0 ≤ κ)
    (hx : 0 < c - κ * b) :
    ContinuousOn (fun S => fine a e (c - κ * S) - 2 * primeB S) (Set.Icc s b) := by
  refine ContinuousOn.sub (fun S hS => ?_)
    (((primeB_continuousOn hs).mono Set.Icc_subset_Ici_self).const_smul (2 : ℝ) |>.congr fun _ _ => by simp)
  have hpos : 0 < c - κ * S := by
    have := mul_le_mul_of_nonneg_left hS.2 hκ
    linarith
  have hin : ContinuousAt (fun S : ℝ => c - κ * S) S := by fun_prop
  exact (ContinuousAt.comp (f := fun S : ℝ => c - κ * S) (fine_continuousAt a e hpos) hin).continuousWithinAt

/-- **The bracket is negative at the end of the domain,** `x = 2`. -/
lemma fine_two_neg (a e : ℝ) (ha : 0 ≤ a) (he : 0 ≤ e) : fine a e 2 < 0 := by
  have hpi : 1 < Real.pi := by linarith [Real.pi_gt_three]
  have hl : 0 < Real.log Real.pi := Real.log_pos hpi
  have e1 : Real.log (2 / (2 * Real.pi)) = -Real.log Real.pi := by
    rw [← Real.log_inv]; congr 1; field_simp
  have e2 : Real.log ((2 : ℝ) / 2) = 0 := by norm_num
  unfold fine
  rw [e1, e2]
  have : 0 ≤ (0 - 1 / 2 + a + 1) * e := mul_nonneg (by linarith) he
  linarith

/-- **"`S₀` bounded" is not a theorem about every root.** For `c` large there is also a root with `κS > c/2`, near the end
of the domain, where `B` is tiny and `x` small. So `S₀` must be defined with a domain, as the paper does (`S ≤ 10`). -/
theorem spurious_root {κ : ℝ} (hκ : 1 ≤ κ) :
    ∃ c₀ : ℝ, ∀ c, c₀ ≤ c → ∃ S, c / 2 < κ * S ∧ 2 ≤ c - κ * S ∧
      fine aPsi (erfcB κ) (c - κ * S) = 2 * primeB S := by
  have he : erfcB κ < 1 := by linarith [asymB_erfcB_lt_half hκ]
  have hκ0 : 0 < κ := by linarith
  obtain ⟨c₁, -, h⟩ := no_root_above aPsi (erfcB κ) κ 1 he
  refine ⟨max c₁ (2 * κ + 4), fun c hc => ?_⟩
  have hc1 : c₁ ≤ c := (le_max_left _ _).trans hc
  have hc2 : 2 * κ + 4 ≤ c := (le_max_right _ _).trans hc
  set s := c / (2 * κ) with hsdef
  set b := (c - 2) / κ with hbdef
  have hs1 : 1 ≤ s := by rw [hsdef, le_div_iff₀ (by positivity)]; linarith
  have hκs : κ * s = c / 2 := by rw [hsdef]; field_simp
  have hκb : κ * b = c - 2 := by rw [hbdef]; field_simp
  have hsb : s ≤ b := by
    have : κ * s ≤ κ * b := by rw [hκs, hκb]; linarith
    exact le_of_mul_le_mul_left this hκ0
  have hs0 : 0 < s := by linarith
  have hcont := bracket_continuousOn aPsi (erfcB κ) c κ s b hs0 hκ0.le (by rw [hκb]; norm_num)
  have hFs : 0 < fine aPsi (erfcB κ) (c - κ * s) - 2 * primeB s := by
    have h1 := h c hc1 s (by rw [hκs])
    have h2 := asymB_primeB_anti one_pos hs1
    linarith
  have hFb : fine aPsi (erfcB κ) (c - κ * b) - 2 * primeB b < 0 := by
    have e : c - κ * b = 2 := by rw [hκb]; ring
    rw [e]
    have h1 := fine_two_neg aPsi (erfcB κ) binet_aPsi_nonneg (erfcB_nonneg κ)
    have h2 := primeB_nonneg b
    linarith
  obtain ⟨S, hS, hF⟩ := intermediate_value_Icc' hsb hcont ⟨hFb.le, hFs.le⟩
  simp only at hF
  refine ⟨S, ?_, ?_, by linarith⟩
  · have hne : S ≠ s := by
      rintro rfl
      linarith
    have hlt : s < S := lt_of_le_of_ne hS.1 (Ne.symm hne)
    have := mul_lt_mul_of_pos_left hlt hκ0
    linarith
  · have := mul_le_mul_of_nonneg_left hS.2 hκ0.le
    linarith

/-- **The index exists.** For `c` large, the fine bracket has a root in `(0, 1)`. -/
theorem root_exists (hP : PrimeNumberTheorem) {κ : ℝ} (hκ : 1 ≤ κ) :
    ∃ c₀ : ℝ, ∀ c, c₀ ≤ c → ∃ S, 0 < S ∧ S < 1 ∧ 2 ≤ c - κ * S ∧
      fine aPsi (erfcB κ) (c - κ * S) = 2 * primeB S := by
  have he : erfcB κ < 1 := by linarith [asymB_erfcB_lt_half hκ]
  have he0 := erfcB_nonneg κ
  have hκ0 : 0 < κ := by linarith
  have hpi := Real.pi_pos
  obtain ⟨c₁, -, h⟩ := no_root_above aPsi (erfcB κ) κ 1 he
  obtain ⟨u₁, hu₁, hlow⟩ := primeB_lower hP
  refine ⟨max c₁ (2 * κ + 8), fun c hc => ?_⟩
  have hc1 : c₁ ≤ c := (le_max_left _ _).trans hc
  have hc2 : 2 * κ + 8 ≤ c := (le_max_right _ _).trans hc
  set L := Real.log (c / (2 * Real.pi)) with hL
  have hL0 : 0 ≤ L := by
    apply Real.log_nonneg
    rw [le_div_iff₀ (by positivity)]
    linarith [Real.pi_lt_four]
  set u := max u₁ (4 * (9 / 4 + L + 1)) with hu
  have hu1 : 1 ≤ u := hu₁.trans (le_max_left _ _)
  have hu0 : 0 < u := by linarith
  set s := 1 / Real.sqrt u with hs
  have hsq : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu0
  have hs0 : 0 < s := by positivity
  have hs2 : s ^ 2 = 1 / u := by
    rw [hs, div_pow, one_pow, Real.sq_sqrt hu0.le]
  have hs1 : s ≤ 1 := by
    rw [hs, div_le_one hsq]
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt hu1
  have hinv : 1 / s ^ 2 = u := by rw [hs2]; field_simp
  have hB := hlow s hs0 (by rw [hinv]; exact le_max_left _ _)
  have hexp : L + 2 ≤ Real.exp (1 / (4 * s ^ 2) - 9 / 4) := by
    have e : 1 / (4 * s ^ 2) = u / 4 := by rw [hs2]; field_simp
    rw [e]
    have hge : L + 1 ≤ u / 4 - 9 / 4 := by
      have := le_max_right u₁ (4 * (9 / 4 + L + 1))
      rw [← hu] at this
      linarith
    have := Real.add_one_le_exp (u / 4 - 9 / 4)
    linarith
  have hcont := bracket_continuousOn aPsi (erfcB κ) c κ s 1 hs0 hκ0.le (by linarith)
  have hF1 : 0 < fine aPsi (erfcB κ) (c - κ * 1) - 2 * primeB 1 := by
    have h1 := h c hc1 1 (by linarith)
    linarith
  have hx : 2 ≤ c - κ * s := by
    have := mul_le_mul_of_nonneg_left hs1 hκ0.le
    linarith
  have hFs : fine aPsi (erfcB κ) (c - κ * s) - 2 * primeB s < 0 := by
    set x := c - κ * s with hxdef
    have hx0 : 0 < x := by linarith
    have hxc : x ≤ c := by have := mul_nonneg hκ0.le hs0.le; linarith
    have hmono : Real.log (x / (2 * Real.pi)) ≤ L := Real.log_le_log (by positivity) (by gcongr)
    have hlog : 0 ≤ Real.log (x / 2) := Real.log_nonneg (by linarith)
    have hin : 1 / x ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hx0 (by norm_num)]; linarith
    have hin0 : 0 ≤ 1 / x := by positivity
    have hfac : 0 ≤ (Real.log (x / 2) - 1 / x + aPsi + 1) * erfcB κ :=
      mul_nonneg (by linarith [binet_aPsi_nonneg]) he0
    unfold fine
    linarith
  obtain ⟨S, hS, hF⟩ := intermediate_value_Icc hs1 hcont ⟨hFs.le, hF1.le⟩
  simp only at hF
  have hne : S ≠ 1 := by
    rintro rfl
    linarith
  refine ⟨S, lt_of_lt_of_le hs0 hS.1, lt_of_le_of_ne hS.2 hne, ?_, by linarith⟩
  have := mul_le_mul_of_nonneg_left hS.2 hκ0.le
  linarith

end Topimatic.IndexAlign

