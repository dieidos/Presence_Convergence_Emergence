/- Principal attachment: T5; location: Proof.
Used by the 33 anchors: none (outside the closure of the 33 anchors).
Role: support of T5, attached to its link of the schema path; not a proved step of the path. -/
import Proof.«2_Emergence».T16_08_ZeroGap

/-! The two published hypotheses `PlattTrudgian Z H` and `TrudgianS Z rsTheta trudE 28`: what can be
formalised around them, without proving them.

1. **Platt–Trudgian at small height, with no computation.** There is `h > 0` such that ζ does not
   vanish in the strip `0 < Re s < 1`, `|Im s| ≤ h` (`zeta_ne_zero_low`); hence `PlattTrudgian Z h`
   is a theorem (`plattTrudgian_low`). The height `h` is not explicit (a compactness argument around
   `[0, 1]`, using `(s − 1) ζ(s) → 1` at `1` and `ζ(σ) ≠ 0` on `(0, 1)`).
2. **The published form of Platt–Trudgian.** The paper states "all zeros `β + iγ` with
   `0 < γ ≤ H` have `β = 1/2`". `PlattTrudgian` is about `|γ| ≤ H`. The two are equivalent for every
   `Spectrum` (`plattTrudgian_iff_published`): symmetry `γ ↦ −γ`, and no zero at height `0`.
3. **`TrudgianS` reduced to the off-ordinate form.** Trudgian's theorem bounds `S(T)`, and the
   Riemann–von Mangoldt identity `N(T) = ϑ(T)/π + 1 + S(T)` holds at the `T` that are not ordinates
   of zeros. `TrudgianS` also counts the zeros with ordinate `T`. The bound at off-ordinate `T` alone
   suffices (`trudgianS_of_offOrdinates`): just to the right of `T` the count does not change, and
   `ϑ`, `E` are continuous. For `ϑ = rsTheta`, `E = trudE`, from `T ≥ e` (Trudgian's range) one gets
   `TrudgianS Z rsTheta trudE 28` (`trudgianS_28_of_offOrdinates`).

Neither the Platt–Trudgian computation, nor Trudgian's bound on `S(T)`, nor the Riemann–von Mangoldt
identity is formalised here. -/

noncomputable section

open Complex Filter Topology

namespace Topimatic.PublishedHypotheses

variable {ι : Type*}

/-! ## 1. No zero at small height -/

/-- `(s − 1) ζ(s)`, extended by `1` at `s = 1`. -/
def zetaReg (s : ℂ) : ℂ := if s = 1 then 1 else (s - 1) * riemannZeta s

lemma zetaReg_continuous : Continuous zetaReg := by
  rw [continuous_iff_continuousAt]
  intro s
  by_cases hs : s = 1
  · subst hs
    have h := riemannZeta_residue_one
    have hne : Tendsto zetaReg (𝓝[≠] 1) (𝓝 (zetaReg 1)) := by
      rw [show zetaReg 1 = 1 by simp [zetaReg]]
      refine h.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      simp [zetaReg, show z ≠ 1 from hz]
    have hpu : Tendsto zetaReg (pure 1) (𝓝 (zetaReg 1)) := tendsto_pure_nhds _ _
    have := hne.sup hpu
    rwa [nhdsNE_sup_pure] at this
  · have hc : ContinuousAt (fun z => (z - 1) * riemannZeta z) s :=
      (continuousAt_id.sub continuousAt_const).mul (differentiableAt_riemannZeta hs).continuousAt
    refine hc.congr ?_
    filter_upwards [isOpen_ne.mem_nhds hs] with z hz
    simp [zetaReg, show z ≠ 1 from hz]

lemma zetaReg_ne_zero_real (σ : ℝ) (h0 : 0 ≤ σ) (h1 : σ ≤ 1) : zetaReg σ ≠ 0 := by
  rcases h1.lt_or_eq with h1 | h1
  · have hne : (σ : ℂ) ≠ 1 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    simp only [zetaReg, hne, if_false]
    refine mul_ne_zero (sub_ne_zero.mpr hne) ?_
    rcases h0.lt_or_eq with h0 | h0
    · exact zeta_ne_zero_real σ h0 h1
    · rw [← h0]; simp [riemannZeta_zero]
  · subst h1; simp [zetaReg]

/-- **ζ does not vanish at small height in the critical strip** (height not explicit). -/
theorem zeta_ne_zero_low :
    ∃ h > 0, ∀ s : ℂ, 0 < s.re → s.re < 1 → |s.im| ≤ h → riemannZeta s ≠ 0 := by
  set K : Set ℂ := (fun σ : ℝ => (σ : ℂ)) '' Set.Icc 0 1 with hK
  have hKc : IsCompact K := isCompact_Icc.image continuous_ofReal
  have hU : IsOpen (zetaReg ⁻¹' {0}ᶜ) := isOpen_compl_singleton.preimage zetaReg_continuous
  have hKU : K ⊆ zetaReg ⁻¹' {0}ᶜ := by
    rintro _ ⟨σ, ⟨h0, h1⟩, rfl⟩
    exact zetaReg_ne_zero_real σ h0 h1
  obtain ⟨δ, hδ, hsub⟩ := hKc.exists_thickening_subset_open hU hKU
  refine ⟨δ / 2, by positivity, fun s h0 h1 him => ?_⟩
  have hmem : s ∈ Metric.thickening δ K := by
    rw [Metric.mem_thickening_iff]
    refine ⟨(s.re : ℂ), ⟨s.re, ⟨h0.le, h1.le⟩, rfl⟩, ?_⟩
    rw [Complex.dist_of_re_eq (by simp), Complex.ofReal_im, Real.dist_eq, sub_zero]
    linarith
  have hz : zetaReg s ≠ 0 := hsub hmem
  have hs1 : s ≠ 1 := by intro h; rw [h] at h1; simp at h1
  simp only [zetaReg, hs1, if_false] at hz
  exact right_ne_zero_of_mul hz

/-- For some `h > 0`, no zero of a `Spectrum` has height `|Re γ| ≤ h`. -/
theorem exists_low_height_free (Z : Spectrum ι) : ∃ h > 0, ∀ i, h < |(Z.γ i).re| := by
  obtain ⟨h, hh, hz⟩ := zeta_ne_zero_low
  refine ⟨h, hh, fun i => ?_⟩
  by_contra hle
  have hle := not_lt.mp hle
  have hb := abs_lt.mp (Z.strip i)
  have him : (1 / 2 + I * Z.γ i).im = (Z.γ i).re := by simp
  refine hz (1 / 2 + I * Z.γ i) ?_ ?_ (by rw [him]; exact hle) (Z.zero i)
  · rw [re_rho]; linarith
  · rw [re_rho]; linarith

/-- **`PlattTrudgian` at small height is a theorem** (vacuously: no zero below `h`). -/
theorem plattTrudgian_low (Z : Spectrum ι) : ∃ h > 0, PlattTrudgian Z h := by
  obtain ⟨h, hh, hfree⟩ := exists_low_height_free Z
  exact ⟨h, hh, ⟨fun i hi => absurd hi (not_le.mpr (hfree i))⟩⟩

/-! ## 2. The published form of Platt–Trudgian -/

/-- The Platt–Trudgian statement (2021, Theorem 1) as written: every zero `β + iγ` with
`0 < γ ≤ H` has `β = 1/2`. In `Spectrum` coordinates: `ρ = 1/2 + iγ_i`, `γ = Re γ_i`, `β = 1/2 − Im γ_i`. -/
def PlattTrudgianPublished (Z : Spectrum ι) (H : ℝ) : Prop :=
  ∀ i, 0 < (Z.γ i).re → (Z.γ i).re ≤ H → (Z.γ i).im = 0

theorem plattTrudgian_of_published (Z : Spectrum ι) {H : ℝ} (h : PlattTrudgianPublished Z H) :
    PlattTrudgian Z H := by
  refine ⟨fun i hi => ?_⟩
  rcases lt_trichotomy (Z.γ i).re 0 with hneg | h0 | hpos
  · obtain ⟨j, hj⟩ := Z.neg i
    have hre : (Z.γ j).re = -(Z.γ i).re := by rw [hj, Complex.neg_re]
    have him : (Z.γ j).im = -(Z.γ i).im := by rw [hj, Complex.neg_im]
    rw [abs_of_neg hneg] at hi
    have := h j (by linarith) (by linarith)
    linarith
  · exact absurd h0 (re_ne_zero Z i)
  · exact h i hpos (le_trans (le_abs_self _) hi)

theorem published_of_plattTrudgian (Z : Spectrum ι) {H : ℝ} (h : PlattTrudgian Z H) :
    PlattTrudgianPublished Z H := fun i _ hi => h.real i (by rwa [abs_of_pos ‹_›])

/-- **`PlattTrudgian` states exactly the published result**, for every `Spectrum` and every `H`. -/
theorem plattTrudgian_iff_published (Z : Spectrum ι) (H : ℝ) :
    PlattTrudgian Z H ↔ PlattTrudgianPublished Z H :=
  ⟨published_of_plattTrudgian Z, plattTrudgian_of_published Z⟩

/-- A verified height holds for every lower height. -/
theorem PlattTrudgian.mono {Z : Spectrum ι} {H H' : ℝ} (h : PlattTrudgian Z H) (hH : H' ≤ H) :
    PlattTrudgian Z H' := ⟨fun i hi => h.real i (hi.trans hH)⟩


/-! ## 3. `TrudgianS` from the off-ordinate bound -/

/-- Trudgian's bound at the `T` that are not the ordinate of any zero only: there `S(T)` is defined
without convention, and Riemann–von Mangoldt gives `S(T) = N(T) − 1 − ϑ(T)/π`. -/
structure TrudgianSOffOrdinates (Z : Spectrum ι) (ϑ E : ℝ → ℝ) (tG : ℝ) : Prop where
  bound : ∀ T, tG ≤ T → (∀ i, (Z.γ i).re ≠ T) →
    |(thmQV_N Z T : ℝ) - 1 - ϑ T / Real.pi| ≤ E T

/-- **The off-ordinate bound gives `TrudgianS`**, as soon as `ϑ` and `E` are right-continuous. -/
theorem trudgianS_of_offOrdinates (Z : Spectrum ι) {ϑ E : ℝ → ℝ} {tG : ℝ}
    (hϑ : ∀ T, tG ≤ T → ContinuousWithinAt ϑ (Set.Ioi T) T)
    (hE : ∀ T, tG ≤ T → ContinuousWithinAt E (Set.Ioi T) T)
    (h : TrudgianSOffOrdinates Z ϑ E tG) : TrudgianS Z ϑ E tG := by
  refine ⟨fun T hT => ?_⟩
  set F : Set ι := {i | T < (Z.γ i).re ∧ (Z.γ i).re ≤ T + 1} with hFdef
  have hF : F.Finite := (finite_re_le Z (|T| + 1)).subset fun i hi => by
    obtain ⟨h1, h2⟩ := hi
    show |(Z.γ i).re| ≤ |T| + 1
    rw [abs_le]; constructor <;> linarith [neg_abs_le T, le_abs_self T]
  have hev : ∀ᶠ t in 𝓝[>] T, ∀ i ∈ F, t < (Z.γ i).re :=
    (eventually_all_finite hF).2 fun i hi =>
      Filter.mem_of_superset (Ioo_mem_nhdsGT hi.1) fun t ht => ht.2
  have hbound : ∀ᶠ t in 𝓝[>] T,
      |(thmQV_N Z T : ℝ) - 1 - ϑ t / Real.pi| ≤ E t := by
    filter_upwards [hev, Ioo_mem_nhdsGT (show T < T + 1 by linarith)] with t ht1 ht2
    have hN : thmQV_N Z t = thmQV_N Z T := by
      unfold thmQV_N
      congr 1
      ext i
      simp only [Set.mem_setOf_eq]
      constructor
      · rintro ⟨h0, h1⟩
        refine ⟨h0, ?_⟩
        by_contra h2
        have hi : i ∈ F := ⟨not_le.mp h2, by linarith [ht2.2]⟩
        linarith [ht1 i hi]
      · rintro ⟨h0, h1⟩; exact ⟨h0, by linarith [ht2.1]⟩
    have hno : ∀ i, (Z.γ i).re ≠ t := by
      intro i hi
      have hiF : i ∈ F := ⟨by rw [hi]; exact ht2.1, by rw [hi]; exact ht2.2.le⟩
      linarith [ht1 i hiF]
    have := h.bound t (by linarith [ht2.1]) hno
    rwa [hN] at this
  have h1 : Tendsto (fun t => |(thmQV_N Z T : ℝ) - 1 - ϑ t / Real.pi|) (𝓝[>] T)
      (𝓝 |(thmQV_N Z T : ℝ) - 1 - ϑ T / Real.pi|) :=
    (continuous_abs.tendsto _).comp (tendsto_const_nhds.sub ((hϑ T hT).tendsto.div_const _))
  exact le_of_tendsto_of_tendsto h1 (hE T hT).tendsto hbound

/-- A higher threshold weakens the statement. -/
theorem TrudgianSOffOrdinates.mono {Z : Spectrum ι} {ϑ E : ℝ → ℝ} {t t' : ℝ}
    (h : TrudgianSOffOrdinates Z ϑ E t) (ht : t ≤ t') : TrudgianSOffOrdinates Z ϑ E t' :=
  ⟨fun T hT hno => h.bound T (ht.trans hT) hno⟩

/-- `E = trudE` is continuous above `1`. -/
lemma trudE_continuousAt {T : ℝ} (hT : 1 < T) : ContinuousAt EmergenceBound.trudE T := by
  have h0 : T ≠ 0 := by positivity
  have hl : Real.log T ≠ 0 := (Real.log_pos hT).ne'
  unfold EmergenceBound.trudE
  exact ((continuousAt_const.mul (Real.continuousAt_log h0)).add
    (continuousAt_const.mul ((Real.continuousAt_log h0).log hl))).add continuousAt_const

/-- **`TrudgianS` for the Riemann–Siegel ϑ and Trudgian's `E`**, from the off-ordinate bound, for
every threshold `t_G > 1`. -/
theorem trudgianS_rs_of_offOrdinates (Z : Spectrum ι) {tG : ℝ} (htG : 1 < tG)
    (h : TrudgianSOffOrdinates Z ThetaGap.rsTheta EmergenceBound.trudE tG) :
    TrudgianS Z ThetaGap.rsTheta EmergenceBound.trudE tG :=
  trudgianS_of_offOrdinates Z
    (fun T _ => (ThetaGap.rsTheta_hasDeriv T).continuousAt.continuousWithinAt)
    (fun T hT => (trudE_continuousAt (by linarith)).continuousWithinAt) h

/-- **The form used by `T16_08_ZeroGap`**, `TrudgianS Z rsTheta trudE 28`, from Trudgian's
off-ordinate bound on its published range `T ≥ e`. -/
theorem trudgianS_28_of_offOrdinates (Z : Spectrum ι)
    (h : TrudgianSOffOrdinates Z ThetaGap.rsTheta EmergenceBound.trudE (Real.exp 1)) :
    TrudgianS Z ThetaGap.rsTheta EmergenceBound.trudE 28 := by
  have he : Real.exp 1 ≤ 28 := by linarith [Real.exp_one_lt_d9]
  exact trudgianS_rs_of_offOrdinates Z (by norm_num) (h.mono he)

end Topimatic.PublishedHypotheses

