/- Principal attachment: T1; location: Proof.
Used by the 33 anchors: A12, A13, AF, T1, T13, T14, T7. -/
import Proof.«1_Framework».T01_01_Foundation
import Proof.«4_Entry_before_P».«42_Density_and_rigidity».T03_01_OneWidthDensity

/-!
# The spectrum of `riemannZeta` as a `Spectrum`

The contract `Topimatic.Spectrum` of `T01_01_Foundation.lean` is instantiated here for `riemannZeta`:
the index is the set of nontrivial zeros, each repeated as many times as its order of vanishing.
No `sorry`, no `axiom`. This file does not prove the Riemann hypothesis.
-/

open Complex Topimatic

noncomputable section

namespace Topimatic.ZetaSpectrum

/-- `ζ` is analytic off `1`. -/
lemma analyticOnNhd_zeta : AnalyticOnNhd ℂ riemannZeta {(1 : ℂ)}ᶜ := by
  refine DifferentiableOn.analyticOnNhd (fun s hs => ?_) isOpen_compl_singleton
  exact (differentiableAt_riemannZeta hs).differentiableWithinAt

lemma preconnected_compl_one : IsPreconnected ({(1 : ℂ)}ᶜ : Set ℂ) :=
  (isConnected_compl_singleton_of_one_lt_rank
    (by simp [Complex.rank_real_complex]) (1 : ℂ)).isPreconnected

/-- The order of `ζ` at a point other than `1` is finite. -/
lemma order_ne_top {s : ℂ} (hs : s ≠ 1) : analyticOrderAt riemannZeta s ≠ ⊤ := by
  intro h
  have hev : riemannZeta =ᶠ[nhds s] 0 := analyticOrderAt_eq_top.mp h
  have hz := analyticOnNhd_zeta.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    preconnected_compl_one (show s ∈ ({(1 : ℂ)}ᶜ : Set ℂ) from hs) hev
  have h2 : riemannZeta 2 = 0 := hz (show (2 : ℂ) ∈ ({(1 : ℂ)}ᶜ : Set ℂ) by norm_num)
  exact riemannZeta_ne_zero_of_one_le_re (s := 2) (by norm_num) h2

/-- `ζ(s̄) = conj ζ(s)` off the pole, by the identity theorem from `Re s > 1`. -/
lemma zeta_conj {s : ℂ} (hs : s ≠ 1) :
    riemannZeta ((starRingEnd ℂ) s) = (starRingEnd ℂ) (riemannZeta s) := by
  set g : ℂ → ℂ := fun z => (starRingEnd ℂ) (riemannZeta ((starRingEnd ℂ) z)) with hg
  have hgd : AnalyticOnNhd ℂ g {(1 : ℂ)}ᶜ := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) isOpen_compl_singleton
    have hz' : (starRingEnd ℂ) z ≠ 1 := by
      intro h
      apply hz
      have := congrArg (starRingEnd ℂ) h
      simpa using this
    have hd := differentiableAt_riemannZeta hz'
    have h3 : DifferentiableAt ℂ (star ∘ riemannZeta ∘ star) z := by
      have := hd.star_star
      rwa [show star ((starRingEnd ℂ) z) = z from by simp] at this
    exact h3.differentiableWithinAt
  have hev : riemannZeta =ᶠ[nhds (2 : ℂ)] g := by
    have hopen : {z : ℂ | 1 < z.re} ∈ nhds (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [hopen] with z hz
    have hz' : 1 < ((starRingEnd ℂ) z).re := by simpa using hz
    simp only [hg]
    rw [zeta_eq_tsum_one_div_nat_cpow hz, zeta_eq_tsum_one_div_nat_cpow hz',
      Complex.conj_tsum]
    refine tsum_congr fun n => ?_
    rw [map_div₀, map_one]
    congr 1
    have := Complex.conj_cpow (n : ℂ) z (by rw [Complex.natCast_arg]; exact Real.pi_ne_zero.symm)
    rwa [map_natCast] at this
  have heq := analyticOnNhd_zeta.eqOn_of_preconnected_of_eventuallyEq hgd
    preconnected_compl_one (show (2 : ℂ) ∈ ({(1 : ℂ)}ᶜ : Set ℂ) by norm_num) hev
  have := heq (show s ∈ ({(1 : ℂ)}ᶜ : Set ℂ) from hs)
  have h2 := congrArg (starRingEnd ℂ) this
  simpa [hg] using h2.symm

/-- The nontrivial zeros. -/
def IsNT (s : ℂ) : Prop := riemannZeta s = 0 ∧ 0 < s.re ∧ s.re < 1

lemma IsNT.ne_one {s : ℂ} (h : IsNT s) : s ≠ 1 := by
  intro e; have := h.2.2; rw [e] at this; simp at this

lemma IsNT.conj {s : ℂ} (h : IsNT s) : IsNT ((starRingEnd ℂ) s) :=
  ⟨by rw [zeta_conj h.ne_one, h.1, map_zero], by simpa using h.2.1, by simpa using h.2.2⟩

lemma IsNT.one_sub {s : ℂ} (h : IsNT s) : IsNT (1 - s) := by
  refine ⟨?_, by simp; linarith [h.2.2], by simp; linarith [h.2.1]⟩
  have hn : ∀ n : ℕ, s ≠ -n := by
    intro n e
    have := h.2.1
    rw [e] at this
    simp at this
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  rw [riemannZeta_one_sub hn h.ne_one, h.1, mul_zero]

lemma IsNT.order_pos {s : ℂ} (h : IsNT s) : 0 < (analyticOrderAt riemannZeta s).toNat := by
  have ha : AnalyticAt ℂ riemannZeta s := analyticOnNhd_zeta s h.ne_one
  have h0 : analyticOrderAt riemannZeta s ≠ 0 := by
    rw [Ne, ha.analyticOrderAt_eq_zero]; exact not_not.mpr h.1
  rw [Nat.pos_iff_ne_zero]
  intro e
  rcases (ENat.toNat_eq_zero).mp e with e | e
  · exact h0 e
  · exact order_ne_top h.ne_one e

/-- The index: each nontrivial zero, repeated as often as its order. -/
def Idx : Type := Σ s : {s : ℂ // IsNT s}, Fin (analyticOrderAt riemannZeta s.1).toNat

/-- The ordinate attached to an index: `ρ = 1/2 + I γ`. -/
def gam (i : Idx) : ℂ := -I * (i.1.1 - 1 / 2)

lemma rho_gam (i : Idx) : 1 / 2 + I * gam i = i.1.1 := by
  unfold gam
  have : I * (-I * (i.1.1 - 1 / 2)) = i.1.1 - 1 / 2 := by
    rw [← mul_assoc, mul_neg, I_mul_I]; ring
  rw [this]; ring

/-- A point of the index above the zero `s`. -/
def pt {s : ℂ} (h : IsNT s) : Idx := ⟨⟨s, h⟩, ⟨0, h.order_pos⟩⟩

lemma gam_im (i : Idx) : (gam i).im = 1 / 2 - i.1.1.re := by
  have := re_rho (gam i)
  rw [rho_gam] at this
  linarith

/-- The fibre of the index above a zero has as many points as the order. -/
lemma card_fibre {s : ℂ} (h : IsNT s) :
    Nat.card {i : Idx // 1 / 2 + I * gam i = s} = (analyticOrderAt riemannZeta s).toNat := by
  have e : {i : Idx // 1 / 2 + I * gam i = s} ≃ Fin (analyticOrderAt riemannZeta s).toNat :=
    { toFun := fun x => by
        obtain ⟨⟨⟨t, ht⟩, k⟩, hx⟩ := x
        have ht' : t = s := (rho_gam ⟨⟨t, ht⟩, k⟩).symm.trans hx
        subst ht'
        exact k
      invFun := fun k => ⟨⟨⟨s, h⟩, k⟩, rho_gam _⟩
      left_inv := by
        rintro ⟨⟨⟨t, ht⟩, k⟩, hx⟩
        have ht' : t = s := (rho_gam ⟨⟨t, ht⟩, k⟩).symm.trans hx
        subst ht'
        rfl
      right_inv := fun k => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- **The count of zeros without a `Spectrum`:** the same computation as `card_le_of_norm_le`. -/
lemma card_le (r : ℝ) (hr : 0 ≤ r) (u : Finset Idx) (hu : ∀ i ∈ u, ‖gam i‖ ≤ r) :
    (u.card : ℝ) ≤ (12 + |Real.log ‖xi 2‖|) / Real.log 2 * (r + 3) ^ 2 := by
  classical
  set ρ : Idx → ℂ := fun i => 1 / 2 + I * gam i with hρ
  have hρ' : ∀ i, ρ i = i.1.1 := rho_gam
  have hcard : (u.card : ℝ) ≤ ∑ v ∈ u.image ρ, ((analyticOrderAt xi v).toNat : ℝ) := by
    rw [Finset.card_eq_sum_card_image ρ u]
    push_cast
    apply Finset.sum_le_sum
    intro v hv
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hv
    have hNT : IsNT (ρ i) := by rw [hρ']; exact i.1.2
    have horder : analyticOrderAt xi (ρ i) = analyticOrderAt riemannZeta (ρ i) :=
      (analyticOrderAt_zeta_eq_xi _ hNT.2.1 hNT.2.2).symm
    rw [horder, ← card_fibre hNT]
    have hfin : Finite {j : Idx // 1 / 2 + I * gam j = ρ i} := by
      apply Nat.finite_of_card_ne_zero
      rw [card_fibre hNT]
      exact hNT.order_pos.ne'
    have hle : (u.filter (fun j => ρ j = ρ i)).card ≤ Nat.card {j : Idx // 1 / 2 + I * gam j = ρ i} := by
      haveI : Finite ↑{j : Idx | ρ j = ρ i} := hfin
      have hfs : ({j : Idx | ρ j = ρ i}).Finite := Set.toFinite _
      rw [show Nat.card {j : Idx // 1 / 2 + I * gam j = ρ i} = Set.ncard {j : Idx | ρ j = ρ i} from
        Nat.card_coe_set_eq _, ← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard (fun j hj => (Finset.mem_filter.mp hj).2) hfs
    exact_mod_cast hle
  have hT : ∀ v ∈ u.image ρ, ‖v - 2‖ ≤ r + 3 / 2 := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
    have e : ρ i - 2 = I * gam i + (-3 / 2 : ℂ) := by rw [hρ]; ring
    rw [e]
    calc ‖I * gam i + (-3 / 2 : ℂ)‖ ≤ ‖I * gam i‖ + ‖(-3 / 2 : ℂ)‖ := norm_add_le _ _
      _ ≤ r + 3 / 2 := by
        rw [norm_mul, Complex.norm_I, one_mul]
        have : ‖(-3 / 2 : ℂ)‖ = 3 / 2 := by
          rw [norm_div, norm_neg]; simp
        linarith [hu i hi]
  have hJ := xi_count (r + 3 / 2) (by linarith) (u.image ρ) hT
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1 : 1 ≤ (r + 3) ^ 2 := by nlinarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hl]
  have : -Real.log ‖xi 2‖ ≤ |Real.log ‖xi 2‖| * (r + 3) ^ 2 := by
    nlinarith [abs_nonneg (Real.log ‖xi 2‖), neg_abs_le (Real.log ‖xi 2‖)]
  nlinarith

lemma summable_count : Summable (fun i : Idx => ((1 + ‖gam i‖ ^ 2) ^ 2)⁻¹) :=
  summable_of_count gam _ (div_nonneg (by positivity) (Real.log_pos one_lt_two).le)
    (fun r hr u hu => card_le r hr u hu)

/-- `e^{−εx²} ≤ K (1 + x² + 1/4)^{−2}`, for the density field. -/
lemma exp_le (ε : ℝ) (hε : 0 < ε) (x : ℝ) :
    Real.exp (-ε * x ^ 2) ≤ (2 * (2 / ε ^ 2 + 2 / ε + 2)) * ((1 + (x ^ 2 + 1 / 4)) ^ 2)⁻¹ := by
  set t := ε * x ^ 2 with ht
  have ht0 : 0 ≤ t := by positivity
  have hx : x ^ 2 = t / ε := by rw [ht]; field_simp
  have hE : 1 + t + t ^ 2 / 2 ≤ Real.exp t := Real.quadratic_le_exp_of_nonneg ht0
  have hpos : 0 < 1 + t + t ^ 2 / 2 := by positivity
  have h1 : Real.exp (-ε * x ^ 2) = (Real.exp t)⁻¹ := by
    rw [← Real.exp_neg]; congr 1; rw [ht]; ring
  rw [h1, ← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (Real.exp_pos t)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hE (by positivity))
  rw [hx]
  have hε2 : 0 < ε ^ 2 := by positivity
  have key : (1 + (t / ε + 1 / 4)) ^ 2 ≤ 2 * (5 / 4) ^ 2 + 2 * (t / ε) ^ 2 := by
    nlinarith [sq_nonneg (5 / 4 - t / ε)]
  have hdiv : (t / ε) ^ 2 = t ^ 2 / ε ^ 2 := by rw [div_pow]
  have hA : 0 ≤ 2 / ε ^ 2 := by positivity
  have hB : 0 ≤ 2 / ε := by positivity
  have hmain : 2 * (5 / 4 : ℝ) ^ 2 + 2 * (t / ε) ^ 2 ≤
      2 * (2 / ε ^ 2 + 2 / ε + 2) * (1 + t + t ^ 2 / 2) := by
    rw [hdiv]
    have hexp : 2 * (2 / ε ^ 2 + 2 / ε + 2) * (1 + t + t ^ 2 / 2)
        = 4 * (1 / ε ^ 2 + 1 / ε + 1) * (1 + t + t ^ 2 / 2) := by ring
    rw [hexp]
    have hC : 0 ≤ 1 / ε ^ 2 := by positivity
    have hD : 0 ≤ 1 / ε := by positivity
    have e : t ^ 2 / ε ^ 2 = (1 / ε ^ 2) * t ^ 2 := by ring
    rw [e]
    nlinarith [mul_nonneg hC ht0, mul_nonneg hD ht0, mul_nonneg hC (sq_nonneg t),
      mul_nonneg hD (sq_nonneg t), sq_nonneg t]
  exact le_trans (key.trans hmain) (le_of_eq (by ring))

/-- **The spectrum of `ζ`.** Every statement of `T01_01_Foundation.lean` on `Z : Spectrum ι` now applies
to the nontrivial zeros of `riemannZeta`. -/
def spectrum : Spectrum Idx where
  γ := gam
  zero := fun i => by rw [rho_gam]; exact i.1.2.1
  strip := fun i => by
    rw [gam_im, abs_lt]
    have h := i.1.2.2
    constructor <;> linarith [h.1, h.2]
  complete := fun s hz h0 h1 => by
    refine ⟨pt (s := s) ⟨hz, h0, h1⟩, ?_⟩
    rw [rho_gam]; rfl
  neg := fun i => by
    refine ⟨pt i.1.2.one_sub, ?_⟩
    show -I * ((1 - i.1.1) - 1 / 2) = -gam i
    unfold gam; ring
  conj := fun i => by
    have h : IsNT (1 - (starRingEnd ℂ) i.1.1) := i.1.2.conj.one_sub
    refine ⟨pt h, ?_⟩
    show -I * ((1 - (starRingEnd ℂ) i.1.1) - 1 / 2) = (starRingEnd ℂ) (gam i)
    unfold gam
    simp only [map_mul, map_neg, map_sub, Complex.conj_I, map_div₀, map_one, map_ofNat]
    ring
  density := fun ε hε => by
    refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun i => ?_)
      (summable_count.mul_left (2 * (2 / ε ^ 2 + 2 / ε + 2)))
    refine (exp_le ε hε (gam i).re).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply inv_anti₀ (by positivity)
    apply pow_le_pow_left₀ (by positivity)
    have hs : ‖gam i‖ ^ 2 = (gam i).re ^ 2 + (gam i).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hb : (gam i).im ^ 2 ≤ 1 / 4 := by
      have h := i.1.2.2
      rw [gam_im]
      nlinarith [h.1, h.2]
    rw [hs]
    linarith
  mult := fun s hz h0 h1 => by
    have h : IsNT s := ⟨hz, h0, h1⟩
    rw [card_fibre h]
    exact ENat.coe_toNat (order_ne_top h.ne_one)

/-- The Riemann hypothesis is exactly the purity of this spectrum. -/
theorem rh_iff_pure : RiemannHypothesis ↔ Pure spectrum.γ :=
  ⟨pure_of_RH spectrum, RH_of_pure spectrum⟩



/-- **Rigidity for `ζ` itself:** if RH fails, the normalised infimum is `-1`, at every width. -/
theorem ratio_neg_one_zeta (hRH : ¬ RiemannHypothesis) (S : ℝ) (hS : 0 < S) :
    IsGLB {r : ℝ | ∃ cs : Finset ℝ, ∃ a : ℝ → ℝ,
      Summable (fun i => ‖transl S cs a (spectrum.γ i)‖ ^ 2) ∧
      0 < ∑' i, ‖transl S cs a (spectrum.γ i)‖ ^ 2 ∧
      r = Q spectrum.γ (transl S cs a) / ∑' i, ‖transl S cs a (spectrum.γ i)‖ ^ 2} (-1) :=
  ratio_isGLB_neg_one spectrum (zeroCount spectrum) (fun h => hRH (rh_iff_pure.mpr h)) S hS

end Topimatic.ZetaSpectrum

