/- Principal attachment: A7; location: Proof.
Used by the 33 anchors: T13, T7. -/
import Proof.«1_Framework».T01_01_Foundation
import Proof.«7_The_E_cycle».«71_Presence».A07_01_LatticeEstimate
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_01_TwoReadings
import Proof.«1_Framework».T01_02_ZetaSpectrum
import Proof.«4_Entry_before_P».«42_Density_and_rigidity».T03_01_OneWidthDensity
import Proof.«7_The_E_cycle».«71_Presence».A07_02_GlobalCount

/-!
# Theorem A at any step and any width, for every `Spectrum`

No `sorry`, no `axiom`.

* `spectrum_symmetric`, `spectrum_conj_symmetric`: the symmetries `γ ↦ -γ` and `γ ↦ γ̄`, with
  multiplicities, hold for every `Spectrum`. The named hypothesis `thmA_SpectrumSymmetric` is
  discharged.
* `interior_free`, `border_free`,
  `count_free`: Theorem A for `S > 0`, `h > 0`.
-/

open Complex Topimatic Topimatic.PresenceLattice Topimatic.ZetaSpectrum

noncomputable section

namespace Topimatic.PresenceCount

variable {ι : Type*}

/-! ## The symmetries, with multiplicities -/

lemma xi_one_sub (s : ℂ) : xi (1 - s) = xi s := by
  unfold xi
  rw [completedRiemannZeta₀_one_sub]
  ring

lemma order_one_sub {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    analyticOrderAt riemannZeta (1 - s) = analyticOrderAt riemannZeta s := by
  have h0' : 0 < (1 - s).re := by simp; linarith
  have h1' : (1 - s).re < 1 := by simp; linarith
  rw [analyticOrderAt_zeta_eq_xi _ h0' h1', analyticOrderAt_zeta_eq_xi _ h0 h1]
  have hg : AnalyticAt ℂ (fun z : ℂ => 1 - z) s := by fun_prop
  have hd : deriv (fun z : ℂ => 1 - z) s ≠ 0 := by
    have hd1 : deriv (fun z : ℂ => 1 - z) s = -1 := by
      simpa using ((hasDerivAt_id' s).const_sub (1 : ℂ)).deriv
    rw [hd1]
    norm_num
  have hc := analyticOrderAt_comp_of_deriv_ne_zero (f := xi) hg hd
  have e : (xi ∘ fun z : ℂ => 1 - z) = xi := by
    funext z; exact xi_one_sub z
  rw [e] at hc
  exact hc.symm

/-- One direction of the conjugation of orders. -/
lemma order_conj_aux {s : ℂ} (hs : s ≠ 1) {n : ℕ} (h : analyticOrderAt riemannZeta s = n) :
    analyticOrderAt riemannZeta ((starRingEnd ℂ) s) = n := by
  have hs' : (starRingEnd ℂ) s ≠ 1 := by
    intro e
    apply hs
    have := congrArg (starRingEnd ℂ) e
    simpa using this
  have ha : AnalyticAt ℂ riemannZeta s := analyticOnNhd_zeta s hs
  have ha' : AnalyticAt ℂ riemannZeta ((starRingEnd ℂ) s) := analyticOnNhd_zeta _ hs'
  obtain ⟨g, hg, hg0, hev⟩ := ha.analyticOrderAt_eq_natCast.mp h
  have hconj : Filter.Tendsto (starRingEnd ℂ) (nhds ((starRingEnd ℂ) s)) (nhds s) := by
    have := Complex.continuous_conj.tendsto ((starRingEnd ℂ) s)
    simpa using this
  refine ha'.analyticOrderAt_eq_natCast.mpr
    ⟨fun z => (starRingEnd ℂ) (g ((starRingEnd ℂ) z)), ?_, ?_, ?_⟩
  · rw [Complex.analyticAt_iff_eventually_differentiableAt]
    have hd := Complex.analyticAt_iff_eventually_differentiableAt.mp hg
    filter_upwards [hconj.eventually hd] with z hz
    have h3 := hz.star_star
    rwa [show star ((starRingEnd ℂ) z) = z from by simp] at h3
  · simpa using hg0
  · have hne : ∀ᶠ z in nhds ((starRingEnd ℂ) s), z ≠ 1 := isOpen_ne.mem_nhds hs'
    filter_upwards [hconj.eventually hev, hne] with z hz hz1
    have hz2 : (starRingEnd ℂ) z ≠ 1 := by
      intro e
      apply hz1
      have := congrArg (starRingEnd ℂ) e
      simpa using this
    have hc := zeta_conj hz2
    rw [Complex.conj_conj] at hc
    rw [hc, hz]
    simp [smul_eq_mul]

lemma order_conj {s : ℂ} (hs : s ≠ 1) :
    analyticOrderAt riemannZeta ((starRingEnd ℂ) s) = analyticOrderAt riemannZeta s := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (order_ne_top hs)
  rw [← hn]
  exact order_conj_aux hs hn.symm

/-- A bijection of the fibres gives a bijection of the base. -/
lemma exists_equiv_of_fibres {β : Type*} (f : ι → β) (σ : β ≃ β)
    (h : ∀ b, Nonempty ({i // f i = b} ≃ {i // f i = σ b})) :
    ∃ e : ι ≃ ι, ∀ i, f (e i) = σ (f i) := by
  let E := fun b => Classical.choice (h b)
  refine ⟨(Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongr σ (fun b => E b)).trans (Equiv.sigmaFiberEquiv f)), fun i => ?_⟩
  exact (E (f i) ⟨i, rfl⟩).2

/-- The point of the critical strip attached to an index is a nontrivial zero. -/
lemma isNT_of_index (Z : Spectrum ι) (i : ι) : IsNT (1 / 2 + I * Z.γ i) := by
  have hb := abs_lt.mp (Z.strip i)
  refine ⟨Z.zero i, ?_, ?_⟩ <;> rw [re_rho] <;> linarith [hb.1, hb.2]

lemma fibres_equiv (Z : Spectrum ι) (σ : ℂ ≃ ℂ) (hNT : ∀ b, IsNT b ↔ IsNT (σ b))
    (hord : ∀ b, IsNT b → analyticOrderAt riemannZeta (σ b) = analyticOrderAt riemannZeta b)
    (b : ℂ) :
    Nonempty ({i // (1 / 2 + I * Z.γ i) = b} ≃ {i // (1 / 2 + I * Z.γ i) = σ b}) := by
  by_cases hb : IsNT b
  · have hb' := (hNT b).mp hb
    have c1 := Z.mult b hb.1 hb.2.1 hb.2.2
    have c2 := Z.mult (σ b) hb'.1 hb'.2.1 hb'.2.2
    rw [hord b hb, ← c1] at c2
    have hcard : Nat.card {i // (1 / 2 + I * Z.γ i) = σ b}
        = Nat.card {i // (1 / 2 + I * Z.γ i) = b} := by exact_mod_cast c2
    have hpos : Nat.card {i // (1 / 2 + I * Z.γ i) = b} ≠ 0 := by
      have ho := hb.order_pos
      intro h0
      rw [h0] at c1
      rw [← c1] at ho
      simp at ho
    have f1 : Finite {i // (1 / 2 + I * Z.γ i) = b} := Nat.finite_of_card_ne_zero hpos
    have f2 : Finite {i // (1 / 2 + I * Z.γ i) = σ b} :=
      Nat.finite_of_card_ne_zero (by rw [hcard]; exact hpos)
    exact ⟨(Finite.equivFinOfCardEq hcard.symm).trans (Finite.equivFin _).symm⟩
  · have e1 : IsEmpty {i // (1 / 2 + I * Z.γ i) = b} :=
      ⟨fun x => hb (x.2 ▸ isNT_of_index Z x.1)⟩
    have e2 : IsEmpty {i // (1 / 2 + I * Z.γ i) = σ b} :=
      ⟨fun x => hb ((hNT b).mpr (x.2 ▸ isNT_of_index Z x.1))⟩
    exact ⟨Equiv.equivOfIsEmpty _ _⟩

/-- `s ↦ 1 - s`. -/
def sigmaNeg : ℂ ≃ ℂ where
  toFun s := 1 - s
  invFun s := 1 - s
  left_inv s := by ring
  right_inv s := by ring

/-- `s ↦ 1 - s̄`. -/
def sigmaConj : ℂ ≃ ℂ where
  toFun s := 1 - (starRingEnd ℂ) s
  invFun s := 1 - (starRingEnd ℂ) s
  left_inv s := by simp
  right_inv s := by simp

/-- **The symmetry `γ ↦ -γ`, with multiplicities, holds for every `Spectrum`.** The named hypothesis
of Theorem A is a theorem. -/
theorem spectrum_symmetric (Z : Spectrum ι) : thmA_SpectrumSymmetric Z := by
  have hNT : ∀ b, IsNT b ↔ IsNT (sigmaNeg b) := fun b =>
    ⟨fun h => h.one_sub, fun h => by
      have := IsNT.one_sub h
      simpa [sigmaNeg] using this⟩
  obtain ⟨e, he⟩ := exists_equiv_of_fibres (fun i => (1 / 2 + I * Z.γ i : ℂ)) sigmaNeg
    (fibres_equiv Z sigmaNeg hNT (fun b hb => order_one_sub hb.2.1 hb.2.2))
  refine ⟨⟨e, fun i => ?_⟩⟩
  have h := he i
  simp only [sigmaNeg, Equiv.coe_fn_mk] at h
  have hI : I * (Z.γ (e i) + Z.γ i) = 0 := by linear_combination h
  have := (mul_eq_zero.mp hI).resolve_left I_ne_zero
  linear_combination this

/-- **The symmetry `γ ↦ γ̄`, with multiplicities.** -/
theorem spectrum_conj_symmetric (Z : Spectrum ι) :
    ∃ e : ι ≃ ι, ∀ i, Z.γ (e i) = (starRingEnd ℂ) (Z.γ i) := by
  have hNT : ∀ b, IsNT b ↔ IsNT (sigmaConj b) := fun b =>
    ⟨fun h => h.conj.one_sub, fun h => by
      have := (IsNT.one_sub h).conj
      simpa [sigmaConj] using this⟩
  have hord : ∀ b, IsNT b →
      analyticOrderAt riemannZeta (sigmaConj b) = analyticOrderAt riemannZeta b := by
    intro b hb
    show analyticOrderAt riemannZeta (1 - (starRingEnd ℂ) b) = _
    rw [order_one_sub (by simpa using hb.2.1) (by simpa using hb.2.2), order_conj hb.ne_one]
  obtain ⟨e, he⟩ := exists_equiv_of_fibres (fun i => (1 / 2 + I * Z.γ i : ℂ)) sigmaConj
    (fibres_equiv Z sigmaConj hNT hord)
  refine ⟨e, fun i => ?_⟩
  have h := he i
  simp only [sigmaConj, Equiv.coe_fn_mk, map_add, map_mul, Complex.conj_I, map_div₀, map_one,
    map_ofNat] at h
  have hI : I * (Z.γ (e i) - (starRingEnd ℂ) (Z.γ i)) = 0 := by linear_combination h
  have := (mul_eq_zero.mp hI).resolve_left I_ne_zero
  linear_combination this



/-! ## The objects at any step -/

/-- `ω(z) = (h/S√π) Σ_{c ∈ C} G_S(z − c)`. -/
def omegaH (S a h : ℝ) (C : Finset ℤ) (z : ℂ) : ℂ :=
  ((h / (S * Real.sqrt Real.pi) : ℝ) : ℂ) * ∑ n ∈ C, thmA_G S (z - thmA_cen a h n)

/-- `τ_S(L, h)`. -/
def tauH (S L h : ℝ) : ℝ :=
  2 * h / (S * Real.sqrt Real.pi) * Real.exp ((1 / 4 - L ^ 2) / S ^ 2)
    / (1 - Real.exp (-(2 * L * h) / S ^ 2))

/-- `𝒯_C = (h/2S√π) Σ_{c ∈ C} Q_S(F_{S,c})`. -/
def traceH (Z : Spectrum ι) (S a h : ℝ) (C : Finset ℤ) : ℝ :=
  h / (2 * S * Real.sqrt Real.pi) * ∑ n ∈ C, Q Z.γ (F S (thmA_cen a h n))

/-- `ω` on the zeros of positive height, `0` on the others. -/
def omegaPosH (Z : Spectrum ι) (S a h : ℝ) (C : Finset ℤ) (i : ι) : ℂ :=
  if 0 < (Z.γ i).re then omegaH S a h C (Z.γ i) else 0

/-- The rest `R`. -/
def restH (Z : Spectrum ι) (S a h : ℝ) (C : Finset ℤ) : ℝ :=
  h / (S * Real.sqrt Real.pi) * ∑ n ∈ C,
    ((∑' i, if 0 < (Z.γ i).re then 0 else (thmA_G S (Z.γ i - thmA_cen a h n)).re)
      + ∑' i, (thmA_X S (thmA_cen a h n) (Z.γ i)).re)

/-! ## The lattice at any step -/

lemma lattice_eq (S a h : ℝ) (z : ℂ) :
    latticeTrace S a h z = ∑' n : ℤ, thmA_G S (z - thmA_cen a h n) := by
  unfold latticeTrace thmA_G thmA_cen; push_cast; rfl

/-- The series of the lattice converges at any step. -/
theorem lattice_summable (S a h : ℝ) (hS : 0 < S) (hh : 0 < h) (z : ℂ) :
    Summable (fun n : ℤ => thmA_G S (z - thmA_cen a h n)) := by
  have hS' : (S : ℂ) ≠ 0 := by exact_mod_cast hS.ne'
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  set w : ℂ := z - a with hw
  set A : ℝ := h ^ 2 / (Real.pi * S ^ 2) with hA
  have hA0 : 0 < A := by have := Real.pi_pos; positivity
  set B : ℂ := w * h / ((Real.pi : ℂ) * (S : ℂ) ^ 2) with hB
  have him : 0 < (I * (A : ℂ)).im := by simpa using hA0
  have hs := ((summable_jacobiTheta₂_term_iff (-(I * B)) (I * (A : ℂ))).mpr him).mul_left
    (Complex.exp (-(w ^ 2) / (S : ℂ) ^ 2))
  refine hs.congr (fun n => ?_)
  unfold jacobiTheta₂_term thmA_G thmA_cen
  rw [← Complex.exp_add]
  congr 1
  have hI : I * I = -1 := Complex.I_mul_I
  rw [hB, hA, hw]
  push_cast
  field_simp
  ring_nf
  simp only [I_sq]
  ring

lemma presenceG (S a h : ℝ) (hS : 0 < S) (hh : 0 < h) (z : ℂ) (hz : |z.im| < 1 / 2) :
    ‖(∑' n : ℤ, thmA_G S (z - thmA_cen a h n)) - ((S * Real.sqrt Real.pi / h : ℝ) : ℂ)‖
      ≤ (S * Real.sqrt Real.pi / h) * eps S h := by
  rw [← lattice_eq]
  exact presence_free S a h hS hh z hz

lemma normG_le (S a h : ℝ) (z : ℂ) (hz : |z.im| < 1 / 2) (n : ℤ) :
    ‖thmA_G S (z - thmA_cen a h n)‖
      ≤ Real.exp (1 / (4 * S ^ 2)) * Real.exp (-((z.re - thmA_cen a h n) ^ 2) / S ^ 2) := by
  have := thmA_norm_G_le S (z - thmA_cen a h n) (by simpa using hz)
  rw [show (z - ((thmA_cen a h n : ℝ) : ℂ)).re = z.re - thmA_cen a h n by simp] at this
  exact this

lemma G_ofReal (S a h x : ℝ) (n : ℤ) :
    thmA_G S ((x : ℂ) - thmA_cen a h n)
      = ((Real.exp (-((x - thmA_cen a h n) ^ 2) / S ^ 2) : ℝ) : ℂ) := by
  rw [← Complex.ofReal_sub, thmA_G_ofReal]


lemma real_lattice (S a h : ℝ) (hS : 0 < S) (hh : 0 < h) (x : ℝ) :
    Summable (fun n : ℤ => Real.exp (-((x - thmA_cen a h n) ^ 2) / S ^ 2)) ∧
    ∑' n : ℤ, Real.exp (-((x - thmA_cen a h n) ^ 2) / S ^ 2)
      ≤ (S * Real.sqrt Real.pi / h) * (1 + eps S h) := by
  have hs := lattice_summable S a h hS hh (x : ℂ)
  have hsr : Summable (fun n : ℤ => Real.exp (-((x - thmA_cen a h n) ^ 2) / S ^ 2)) := by
    rw [← Complex.summable_ofReal]
    exact hs.congr (fun n => G_ofReal S a h x n)
  refine ⟨hsr, ?_⟩
  have hp := presenceG S a h hS hh (x : ℂ) (by simp)
  rw [tsum_congr (fun n => G_ofReal S a h x n), ← Complex.ofReal_tsum, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs] at hp
  have := (abs_le.mp hp).2
  linarith [mul_comm (S * Real.sqrt Real.pi / h) (eps S h)]

lemma one_sub_ratio_pos (S h D : ℝ) (hS : 0 < S) (hh : 0 < h) (hD : 0 < D) :
    0 < 1 - Real.exp (-(2 * D * h) / S ^ 2) := by
  have := thmA_ratio_lt_one S h D hS hh hD
  linarith

/-! ## Points 1 to 3 at any step -/

/-- **Theorem A, point 1, for `S > 0`, `h > 0`.** -/
theorem interior_free (S a h A B L : ℝ) (hS : 0 < S) (hh : 0 < h) (hL : 0 < L) (C : Finset ℤ)
    (hC : ∀ n, n ∈ C ↔ A ≤ thmA_cen a h n ∧ thmA_cen a h n ≤ B)
    (z : ℂ) (hz : |z.im| < 1 / 2) (hx : A + L ≤ z.re ∧ z.re ≤ B - L) :
    ‖omegaH S a h C z - 1‖ ≤ eps S h + tauH S L h := by
  classical
  have hsq : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  set Gn : ℤ → ℂ := fun n => thmA_G S (z - thmA_cen a h n) with hGn
  have hsum : Summable Gn := lattice_summable S a h hS hh z
  have hsplit : ∀ n, Gn n = (if n ∈ C then Gn n else 0) + (if n ∈ C then 0 else Gn n) := by
    intro n; split_ifs <;> simp
  have hs1 : Summable (fun n => if n ∈ C then Gn n else 0) :=
    summable_of_ne_finset_zero (s := C) (fun n hn => if_neg hn)
  have hs2 : Summable (fun n => if n ∈ C then 0 else Gn n) := by
    refine (hsum.sub hs1).congr (fun n => ?_); split_ifs <;> simp
  have htsum : ∑' n, Gn n = ∑ n ∈ C, Gn n + ∑' n, (if n ∈ C then 0 else Gn n) := by
    rw [tsum_congr hsplit, hs1.tsum_add hs2, tsum_eq_sum (s := C) (fun n hn => if_neg hn)]
    congr 1
    exact Finset.sum_congr rfl (fun n hn => if_pos hn)
  have hpres := presenceG S a h hS hh z hz
  obtain ⟨hsr, hbr⟩ := thmA_sum_right S h L z.re a hS hh hL
  obtain ⟨hsl, hbl⟩ := thmA_sum_left S h L z.re a hS hh hL
  have hRestle : ∀ n, ‖(if n ∈ C then 0 else Gn n)‖
      ≤ Real.exp (1 / (4 * S ^ 2)) * (thmA_fr S h L z.re a n + thmA_fl S h L z.re a n) := by
    intro n
    have hnn1 := thmA_fr_nonneg S h L z.re a n
    have hnn2 := thmA_fl_nonneg S h L z.re a n
    by_cases hn : n ∈ C
    · rw [if_pos hn, norm_zero]
      exact mul_nonneg (Real.exp_pos _).le (add_nonneg hnn1 hnn2)
    · rw [if_neg hn]
      have hG := normG_le S a h z hz n
      have hnC := (not_congr (hC n)).mp hn
      rw [not_and_or, not_le, not_le] at hnC
      refine hG.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
      rcases hnC with h' | h'
      · have : thmA_cen a h n ≤ z.re - L := by linarith
        unfold thmA_fl; rw [if_pos this]; linarith
      · have : z.re + L ≤ thmA_cen a h n := by linarith
        unfold thmA_fr; rw [if_pos this]; linarith
  have hRest := tsum_of_norm_bounded ((hsr.hasSum.add hsl.hasSum).mul_left
    (Real.exp (1 / (4 * S ^ 2)))) hRestle
  set K : ℝ := S * Real.sqrt Real.pi / h with hK
  have hK0 : 0 < K := by positivity
  set c : ℝ := h / (S * Real.sqrt Real.pi) with hc
  have hc0 : 0 < c := by positivity
  have hcK : c * K = 1 := by rw [hc, hK]; field_simp
  have hone : (c : ℂ) * (K : ℂ) = 1 := by exact_mod_cast hcK
  have hω : omegaH S a h C z - 1 = (c : ℂ) *
      ((∑' n, Gn n - (K : ℂ)) - ∑' n, (if n ∈ C then 0 else Gn n)) := by
    rw [htsum]; unfold omegaH
    linear_combination hone
  have h1q := one_sub_ratio_pos S h L hS hh hL
  set r := Real.exp (-(2 * L * h) / S ^ 2) with hr
  calc ‖omegaH S a h C z - 1‖
      = c * ‖(∑' n, Gn n - (K : ℂ)) - ∑' n, (if n ∈ C then 0 else Gn n)‖ := by
        rw [hω, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc0]
    _ ≤ c * (K * eps S h + Real.exp (1 / (4 * S ^ 2)) * (∑' n, thmA_fr S h L z.re a n
          + ∑' n, thmA_fl S h L z.re a n)) := by
        gcongr
        exact (norm_sub_le _ _).trans (add_le_add hpres hRest)
    _ ≤ c * (K * eps S h + Real.exp (1 / (4 * S ^ 2)) * (Real.exp (-(L ^ 2) / S ^ 2) / (1 - r)
          + Real.exp (-(L ^ 2) / S ^ 2) / (1 - r))) := by
        gcongr
    _ = eps S h + tauH S L h := by
        unfold tauH
        rw [← thmA_exp_merge, ← hr]
        have e1 : c * (K * eps S h) = eps S h := by rw [← mul_assoc, hcK, one_mul]
        have e2 : 2 * h / (S * Real.sqrt Real.pi) = 2 * c := by rw [hc]; ring
        rw [mul_add, e1, e2]
        ring


/-- **Theorem A, point 3, for `S > 0`, `h > 0`.** -/
theorem border_free (S a h : ℝ) (hS : 0 < S) (hh : 0 < h) (C : Finset ℤ) (z : ℂ)
    (hz : |z.im| < 1 / 2) :
    ‖omegaH S a h C z‖ ≤ Real.exp (1 / (4 * S ^ 2)) * (1 + eps S h) := by
  obtain ⟨hs, hb⟩ := real_lattice S a h hS hh z.re
  have hsq : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hc₀ : 0 < h / (S * Real.sqrt Real.pi) := by positivity
  calc ‖omegaH S a h C z‖
      = h / (S * Real.sqrt Real.pi) * ‖∑ n ∈ C, thmA_G S (z - thmA_cen a h n)‖ := by
        unfold omegaH; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc₀]
    _ ≤ h / (S * Real.sqrt Real.pi) * ∑ n ∈ C, ‖thmA_G S (z - thmA_cen a h n)‖ := by
        gcongr; exact norm_sum_le _ _
    _ ≤ h / (S * Real.sqrt Real.pi) * ∑ n ∈ C, (Real.exp (1 / (4 * S ^ 2))
          * Real.exp (-((z.re - thmA_cen a h n) ^ 2) / S ^ 2)) := by
        gcongr with n hn; exact normG_le S a h z hz n
    _ = h / (S * Real.sqrt Real.pi) * (Real.exp (1 / (4 * S ^ 2))
          * ∑ n ∈ C, Real.exp (-((z.re - thmA_cen a h n) ^ 2) / S ^ 2)) := by
        rw [← Finset.mul_sum]
    _ ≤ h / (S * Real.sqrt Real.pi) * (Real.exp (1 / (4 * S ^ 2))
          * ∑' n, Real.exp (-((z.re - thmA_cen a h n) ^ 2) / S ^ 2)) := by
        gcongr; exact hs.sum_le_tsum C (fun n _ => (Real.exp_pos _).le)
    _ ≤ h / (S * Real.sqrt Real.pi) * (Real.exp (1 / (4 * S ^ 2))
          * ((S * Real.sqrt Real.pi / h) * (1 + eps S h))) := by gcongr
    _ = _ := by field_simp


/-! ## The decomposition -/

lemma summable_omega (Z : Spectrum ι) (S a h : ℝ) (hS : 0 < S) (C : Finset ℤ) :
    Summable (fun i => omegaH S a h C (Z.γ i)) := by
  unfold omegaH
  exact (summable_sum (fun n _ => thmA_summable_G Z S hS _)).mul_left _

lemma summable_norm_omega (Z : Spectrum ι) (S a h : ℝ) (hS : 0 < S) (hh : 0 < h) (C : Finset ℤ) :
    Summable (fun i => ‖omegaH S a h C (Z.γ i)‖) := by
  have hsq : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hc₀ : 0 < h / (S * Real.sqrt Real.pi) := by positivity
  have hb : Summable (fun i => h / (S * Real.sqrt Real.pi) * ∑ n ∈ C, (Real.exp (1 / (4 * S ^ 2))
      * Real.exp (-(((Z.γ i).re - thmA_cen a h n) ^ 2) / S ^ 2))) :=
    (summable_sum (fun n _ => (thmA_sg Z S hS _).mul_left _)).mul_left _
  refine Summable.of_nonneg_of_le (fun i => norm_nonneg _) (fun i => ?_) hb
  unfold omegaH
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc₀]
  gcongr
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun n _ => ?_))
  exact thmA_norm_Gz_le Z S _ i

/-- The decomposition, with the real part. -/
theorem decomp_re (Z : Spectrum ι) (S a h : ℝ) (hS : 0 < S) (C : Finset ℤ) :
    Summable (omegaPosH Z S a h C) ∧
    traceH Z S a h C = (∑' i, omegaPosH Z S a h C i).re + restH Z S a h C := by
  have hsym := spectrum_symmetric Z
  have hG : ∀ n : ℤ, Summable (fun i => thmA_G S (Z.γ i - thmA_cen a h n)) :=
    fun n => thmA_summable_G Z S hS _
  have hωp : Summable (omegaPosH Z S a h C) :=
    thmA_summable_ite (summable_omega Z S a h hS C) (fun i => 0 < (Z.γ i).re)
  refine ⟨hωp, ?_⟩
  have hre : (∑' i, omegaPosH Z S a h C i).re = h / (S * Real.sqrt Real.pi) * ∑ n ∈ C,
      ∑' i, (if 0 < (Z.γ i).re then (thmA_G S (Z.γ i - thmA_cen a h n)).re else 0) := by
    rw [Complex.re_tsum hωp]
    have hpt : ∀ i, (omegaPosH Z S a h C i).re = h / (S * Real.sqrt Real.pi) * ∑ n ∈ C,
        (if 0 < (Z.γ i).re then (thmA_G S (Z.γ i - thmA_cen a h n)).re else 0) := by
      intro i; unfold omegaPosH omegaH
      split_ifs with h'
      · rw [Complex.re_ofReal_mul, Complex.re_sum]
      · simp
    rw [tsum_congr hpt, tsum_mul_left, Summable.tsum_finsetSum
      (fun n _ => thmA_summable_ite (thmA_re_summable (hG n)) _)]
  have hsplit : ∀ n : ℤ, ∑' i, (thmA_G S (Z.γ i - thmA_cen a h n)).re
      = ∑' i, (if 0 < (Z.γ i).re then (thmA_G S (Z.γ i - thmA_cen a h n)).re else 0)
        + ∑' i, (if 0 < (Z.γ i).re then 0 else (thmA_G S (Z.γ i - thmA_cen a h n)).re) := by
    intro n
    have h1 := thmA_summable_ite (thmA_re_summable (hG n)) (fun i => 0 < (Z.γ i).re)
    have h2 := thmA_summable_ite' (thmA_re_summable (hG n)) (fun i => 0 < (Z.γ i).re)
    rw [← (h1.hasSum.add h2.hasSum).tsum_eq]
    exact tsum_congr (fun i => by split_ifs <;> simp)
  unfold traceH restH
  rw [hre]
  simp_rw [thmA_Q_wheel Z hsym S hS, hsplit]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  have hsq : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  field_simp
  ring




/-! ## Point 4 -/



/-! ## The count -/

open Classical in
/-- **Theorem A, the count, for `S > 0`, `h > 0`, for every `Spectrum`, with no named hypothesis.** -/
theorem count_free (Z : Spectrum ι) (S a h A B L : ℝ) (hS : 0 < S) (hh : 0 < h) (hA : 0 ≤ A)
    (hL : 0 < L) (C : Finset ℤ)
    (hC : ∀ n, n ∈ C ↔ A ≤ thmA_cen a h n ∧ thmA_cen a h n ≤ B) :
    {i | thmA_Int Z A B L i}.Finite ∧ {i | thmA_Bord Z A B L i}.Finite ∧
    Summable (fun i => if thmA_Ext Z A B L i then ‖omegaH S a h C (Z.γ i)‖ else 0) ∧
    |traceH Z S a h C - {i | thmA_Int Z A B L i}.ncard|
      ≤ (eps S h + tauH S L h) * {i | thmA_Int Z A B L i}.ncard
        + Real.exp (1 / (4 * S ^ 2)) * (1 + eps S h) * {i | thmA_Bord Z A B L i}.ncard
        + ∑' i, (if thmA_Ext Z A B L i then ‖omegaH S a h C (Z.γ i)‖ else 0)
        + |restH Z S a h C| := by
  classical
  have hfI : {i | thmA_Int Z A B L i}.Finite :=
    (finite_re_le Z (|A| + |B| + L)).subset (fun i hi => by
      obtain ⟨h1, h2⟩ := hi
      show |(Z.γ i).re| ≤ |A| + |B| + L
      rw [abs_le]; constructor <;>
        linarith [neg_abs_le A, le_abs_self B, abs_nonneg A, abs_nonneg B])
  have hfB : {i | thmA_Bord Z A B L i}.Finite :=
    (finite_re_le Z (|A| + |B| + L)).subset (fun i hi => by
      obtain ⟨_, ⟨h1, h2⟩, _⟩ := hi
      show |(Z.γ i).re| ≤ |A| + |B| + L
      rw [abs_le]; constructor <;>
        linarith [neg_abs_le A, le_abs_self B, abs_nonneg A, abs_nonneg B])
  have hω := summable_omega Z S a h hS C
  have hωn := summable_norm_omega Z S a h hS hh C
  have hsE := thmA_summable_ite hωn (fun i => thmA_Ext Z A B L i)
  refine ⟨hfI, hfB, hsE, ?_⟩
  obtain ⟨-, hdec⟩ := decomp_re Z S a h hS C
  have hpt : ∀ i, omegaPosH Z S a h C i
      = (if thmA_Int Z A B L i then omegaH S a h C (Z.γ i) else 0)
      + (if thmA_Bord Z A B L i then omegaH S a h C (Z.γ i) else 0)
      + (if thmA_Ext Z A B L i then omegaH S a h C (Z.γ i) else 0) := by
    intro i
    unfold omegaPosH thmA_Bord thmA_Ext
    by_cases hi : thmA_Int Z A B L i
    · have hp : 0 < (Z.γ i).re := by obtain ⟨h1, _⟩ := hi; linarith
      have hw : A - L ≤ (Z.γ i).re ∧ (Z.γ i).re ≤ B + L := by
        obtain ⟨h1, h2⟩ := hi; constructor <;> linarith
      rw [if_pos hp, if_pos hi, if_neg (fun h => h.2.2 hi), if_neg (fun h => h.2 hw)]
      simp
    · by_cases hp : 0 < (Z.γ i).re
      · by_cases hw : A - L ≤ (Z.γ i).re ∧ (Z.γ i).re ≤ B + L
        · rw [if_pos hp, if_neg hi, if_pos ⟨hp, hw, hi⟩, if_neg (fun h => h.2 hw)]
          simp
        · rw [if_pos hp, if_neg hi, if_neg (fun h => hw h.2.1), if_pos ⟨hp, hw⟩]
          simp
      · rw [if_neg hp, if_neg hi, if_neg (fun h => hp h.1), if_neg (fun h => hp h.1)]
        simp
  have hs1 := thmA_summable_ite hω (fun i => thmA_Int Z A B L i)
  have hs2 := thmA_summable_ite hω (fun i => thmA_Bord Z A B L i)
  have hs3 := thmA_summable_ite hω (fun i => thmA_Ext Z A B L i)
  have hSig : ∑' i, omegaPosH Z S a h C i
      = ∑' i, (if thmA_Int Z A B L i then omegaH S a h C (Z.γ i) else 0)
      + ∑' i, (if thmA_Bord Z A B L i then omegaH S a h C (Z.γ i) else 0)
      + ∑' i, (if thmA_Ext Z A B L i then omegaH S a h C (Z.γ i) else 0) := by
    rw [tsum_congr hpt]
    exact ((hs1.hasSum.add hs2.hasSum).add hs3.hasSum).tsum_eq
  have hI : ∑' i, (if thmA_Int Z A B L i then omegaH S a h C (Z.γ i) else 0)
      = ∑ i ∈ hfI.toFinset, omegaH S a h C (Z.γ i) := by
    rw [tsum_eq_sum (s := hfI.toFinset) (fun i hi => if_neg (by
      intro h; exact hi ((Set.Finite.mem_toFinset hfI).mpr h)))]
    exact Finset.sum_congr rfl (fun i hi => if_pos ((Set.Finite.mem_toFinset hfI).mp hi))
  have hB : ∑' i, (if thmA_Bord Z A B L i then omegaH S a h C (Z.γ i) else 0)
      = ∑ i ∈ hfB.toFinset, omegaH S a h C (Z.γ i) := by
    rw [tsum_eq_sum (s := hfB.toFinset) (fun i hi => if_neg (by
      intro h; exact hi ((Set.Finite.mem_toFinset hfB).mpr h)))]
    exact Finset.sum_congr rfl (fun i hi => if_pos ((Set.Finite.mem_toFinset hfB).mp hi))
  have hcI : ({i | thmA_Int Z A B L i}.ncard : ℝ) = hfI.toFinset.card := by
    rw [Set.ncard_eq_toFinset_card _ hfI]
  have hcB : ({i | thmA_Bord Z A B L i}.ncard : ℝ) = hfB.toFinset.card := by
    rw [Set.ncard_eq_toFinset_card _ hfB]
  have hbI : |(∑ i ∈ hfI.toFinset, omegaH S a h C (Z.γ i)).re - hfI.toFinset.card|
      ≤ (eps S h + tauH S L h) * hfI.toFinset.card := by
    rw [Complex.re_sum]
    have e : ∑ i ∈ hfI.toFinset, (omegaH S a h C (Z.γ i)).re - (hfI.toFinset.card : ℝ)
        = ∑ i ∈ hfI.toFinset, ((omegaH S a h C (Z.γ i)).re - 1) := by
      rw [Finset.sum_sub_distrib]; simp
    rw [e]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i ∈ hfI.toFinset, |(omegaH S a h C (Z.γ i)).re - 1|
        ≤ ∑ i ∈ hfI.toFinset, (eps S h + tauH S L h) := by
          refine Finset.sum_le_sum (fun i hi => ?_)
          have hP := (Set.Finite.mem_toFinset hfI).mp hi
          have := interior_free S a h A B L hS hh hL C hC (Z.γ i) (Z.strip i) hP
          calc |(omegaH S a h C (Z.γ i)).re - 1| = |(omegaH S a h C (Z.γ i) - 1).re| := by
                simp
            _ ≤ ‖omegaH S a h C (Z.γ i) - 1‖ := Complex.abs_re_le_norm _
            _ ≤ _ := this
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hbB : |(∑ i ∈ hfB.toFinset, omegaH S a h C (Z.γ i)).re|
      ≤ Real.exp (1 / (4 * S ^ 2)) * (1 + eps S h) * hfB.toFinset.card := by
    refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
    calc ∑ i ∈ hfB.toFinset, ‖omegaH S a h C (Z.γ i)‖
        ≤ ∑ i ∈ hfB.toFinset, Real.exp (1 / (4 * S ^ 2)) * (1 + eps S h) :=
          Finset.sum_le_sum (fun i _ => border_free S a h hS hh C (Z.γ i) (Z.strip i))
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hbE : |(∑' i, (if thmA_Ext Z A B L i then omegaH S a h C (Z.γ i) else 0)).re|
      ≤ ∑' i, (if thmA_Ext Z A B L i then ‖omegaH S a h C (Z.γ i)‖ else 0) := by
    have hn : ∀ i, ‖(if thmA_Ext Z A B L i then omegaH S a h C (Z.γ i) else 0)‖
        = (if thmA_Ext Z A B L i then ‖omegaH S a h C (Z.γ i)‖ else 0) := by
      intro i; split_ifs <;> simp
    refine (Complex.abs_re_le_norm _).trans ?_
    refine (norm_tsum_le_tsum_norm ?_).trans (le_of_eq (tsum_congr hn))
    exact hsE.congr (fun i => (hn i).symm)
  rw [hdec, hSig, hI, hB, Complex.add_re, Complex.add_re, hcI, hcB]
  have k1 := abs_le.mp hbI
  have k2 := abs_le.mp hbB
  have k3 := abs_le.mp hbE
  have k4 := abs_nonneg (restH Z S a h C)
  have k5 := le_abs_self (restH Z S a h C)
  have k6 := neg_abs_le (restH Z S a h C)
  rw [abs_le]
  constructor <;> linarith [k1.1, k1.2, k2.1, k2.2, k3.1, k3.2]


/-! ## The instances of the paper -/






/-! ## The law of the step -/






/-! ## Poisson, and the threshold of the phase -/






end Topimatic.PresenceCount

