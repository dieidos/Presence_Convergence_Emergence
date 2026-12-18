/- Principal attachment: A12; location: Proof.
Used by the 33 anchors: A12, A13, AF, T1. -/
import Proof.«6_The_C_cycle».«64_Collective_reception».A12_03_PrimeLineIntegral
import Proof.«6_The_C_cycle».«64_Collective_reception».A12_04_XiLogDerivative
import Proof.«6_The_C_cycle».«64_Collective_reception».A12_05_ZeroAvoidingHeights
import Proof.«6_The_C_cycle».«64_Collective_reception».A12_06_RectangleResidues
import Proof.«1_Framework».T01_02_ZetaSpectrum
import Proof.«4_Entry_before_P».«42_Density_and_rigidity».T03_01_OneWidthDensity

/-!
# Towards `ExplicitFormula`, step E5: the zeros of `ξ`, summed over `Idx`

`h(s) = exp(−((−i(s − ½) − c)/S)²)` (`hC`), entire; on `Re s = σ` it is `EF.hLine S c σ`.
On the rectangle `[−1, 2] × [−T_k, T_k]`, with the heights `T_k ∈ [k + 1, k + 2]` of E3
(`EF3.heights`, and their reflections `−T_k` by E2):
* `rect_residue`: `∮ h ξ'/ξ = 2πi Σ_ρ m_ρ h(ρ)`, the zeros of the rectangle with their orders
  (E4, E5a);
* `finsum_eq_tsum`: this finite sum is a sum over `Idx`, each zero repeated as often as its order;
* `tendsto_zeros`: it tends to `Σ_{i : Idx} h(ρ_i)` (dominated convergence);
* `tendsto_horiz`: the horizontal sides tend to `0` (`‖ξ'/ξ‖ ≤ bnd`, a polynomial, against the
  Gaussian);
* `vertical_limit` (**E5**): the two vertical sides tend to `2πi Σ_{i : Idx} h(ρ_i)`.
No `sorry`, no `axiom`.
-/

open Topimatic MeasureTheory Filter Topology Complex
open scoped Interval

noncomputable section

namespace Topimatic.EF5

/-! ## The test function -/

/-- `h(s) = exp(−((−i(s − ½) − c)/S)²)`. At `s = ½ + iγ`, `h = exp(−((γ − c)/S)²)`. -/
def hC (S c : ℝ) (s : ℂ) : ℂ := cexp (-(((-I * (s - 1 / 2) - (c : ℂ)) / (S : ℂ)) ^ 2))

lemma hC_line (S c σ t : ℝ) : hC S c ((σ : ℂ) + (t : ℂ) * I) = EF.hLine S c σ t := by
  unfold hC EF.hLine
  have e : -I * ((σ : ℂ) + (t : ℂ) * I - 1 / 2) - (c : ℂ)
      = (t : ℂ) + I * ((1 / 2 - σ : ℝ) : ℂ) - (c : ℂ) := by
    push_cast
    linear_combination (-(t : ℂ)) * I_sq
  rw [e]

lemma hC_eq (S c : ℝ) (s : ℂ) : hC S c s = EF.hLine S c s.re s.im := by
  rw [← hC_line, Complex.re_add_im]

lemma norm_hC (S c : ℝ) (hS : S ≠ 0) (s : ℂ) :
    ‖hC S c s‖ = Real.exp (((1 / 2 - s.re) ^ 2 - (s.im - c) ^ 2) / S ^ 2) := by
  rw [hC_eq, EF.norm_hLine _ _ _ _ hS]

lemma differentiable_hC (S c : ℝ) : Differentiable ℂ (hC S c) := by
  unfold hC
  fun_prop

lemma sq_sub_ge (T c : ℝ) : T ^ 2 / 2 - c ^ 2 ≤ (T - c) ^ 2 := by
  nlinarith [sq_nonneg (T - 2 * c)]

/-- For `−1 ≤ Re s ≤ 2`, a Gaussian bound in the height. -/
lemma norm_hC_horiz {S : ℝ} (hS : 0 < S) (c : ℝ) {s : ℂ} (h1 : -1 ≤ s.re) (h2 : s.re ≤ 2) :
    ‖hC S c s‖ ≤ Real.exp ((9 / 4 + c ^ 2) / S ^ 2) * Real.exp (-(s.im ^ 2) / (2 * S ^ 2)) := by
  rw [norm_hC S c hS.ne', ← Real.exp_add, Real.exp_le_exp]
  have hS2 : 0 < S ^ 2 := by positivity
  have a : (1 / 2 - s.re) ^ 2 ≤ 9 / 4 := by nlinarith
  have b := sq_sub_ge s.im c
  have key : (1 / 2 - s.re) ^ 2 - (s.im - c) ^ 2 ≤ 9 / 4 + c ^ 2 - s.im ^ 2 / 2 := by linarith
  calc ((1 / 2 - s.re) ^ 2 - (s.im - c) ^ 2) / S ^ 2
      ≤ (9 / 4 + c ^ 2 - s.im ^ 2 / 2) / S ^ 2 := div_le_div_of_nonneg_right key hS2.le
    _ = (9 / 4 + c ^ 2) / S ^ 2 + -(s.im ^ 2) / (2 * S ^ 2) := by field_simp; ring

/-! ## The heights -/

/-- The height `T_k ∈ [k + 1, k + 2]` of E3. -/
def Tk (k : ℕ) : ℝ := Classical.choose (EF3.heights (k + 1) (by omega))

lemma Tk_spec (k : ℕ) : ((k + 1 : ℕ) : ℝ) ≤ Tk k ∧ Tk k ≤ ((k + 1 : ℕ) : ℝ) + 1 ∧
    ∀ σ : ℝ, -1 ≤ σ → σ ≤ 2 →
      xi ((σ : ℂ) + (Tk k : ℂ) * I) ≠ 0 ∧
      ‖deriv xi ((σ : ℂ) + (Tk k : ℂ) * I) / xi ((σ : ℂ) + (Tk k : ℂ) * I)‖ ≤ EF3.bnd (k + 1) :=
  Classical.choose_spec (EF3.heights (k + 1) (by omega))

lemma Tk_ge (k : ℕ) : (k : ℝ) + 1 ≤ Tk k := by
  have := (Tk_spec k).1
  push_cast at this
  exact this

lemma Tk_pos (k : ℕ) : 0 < Tk k := by
  have := Tk_ge k
  have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  linarith

/-- The height `−T_k`, by the reflection E2. -/
lemma low_side (k : ℕ) {σ : ℝ} (h1 : -1 ≤ σ) (h2 : σ ≤ 2) :
    xi ((σ : ℂ) + ((-Tk k : ℝ) : ℂ) * I) ≠ 0 ∧
    ‖deriv xi ((σ : ℂ) + ((-Tk k : ℝ) : ℂ) * I) / xi ((σ : ℂ) + ((-Tk k : ℝ) : ℂ) * I)‖
      ≤ EF3.bnd (k + 1) := by
  have e : (σ : ℂ) + ((-Tk k : ℝ) : ℂ) * I = 1 - (((1 - σ : ℝ) : ℂ) + (Tk k : ℂ) * I) := by
    push_cast; ring
  obtain ⟨hne, hb⟩ := (Tk_spec k).2.2 (1 - σ) (by linarith) (by linarith)
  rw [e, EF.xi_logDeriv_one_sub, norm_neg, EF.xi_one_sub]
  exact ⟨hne, hb⟩

/-! ## The zeros of `ξ` are the nontrivial zeros of `ζ` -/

lemma xi_zero_val : xi 0 = 1 := by simp [xi]

lemma xi_one_val : xi 1 = 1 := by simp [xi]

lemma isNT_of_xi {s : ℂ} (h : xi s = 0) : ZetaSpectrum.IsNT s := by
  have key : ∀ u : ℂ, xi u = 0 → riemannZeta u = 0 := by
    intro u hu
    have h0 : u ≠ 0 := by rintro rfl; rw [xi_zero_val] at hu; exact one_ne_zero hu
    have h1 : u ≠ 1 := by rintro rfl; rw [xi_one_val] at hu; exact one_ne_zero hu
    rw [zeta_eq_xi_mul u h0 h1, hu, zero_mul]
  have hz := key s h
  refine ⟨hz, ?_, ?_⟩
  · by_contra hre
    have hre' : s.re ≤ 0 := not_lt.mp hre
    have h' : xi (1 - s) = 0 := by rw [EF.xi_one_sub]; exact h
    exact riemannZeta_ne_zero_of_one_le_re (by simp; linarith) (key (1 - s) h')
  · by_contra hre
    exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp hre) hz

lemma xi_eq_zero_of_isNT {s : ℂ} (h : ZetaSpectrum.IsNT s) : xi s = 0 := by
  have ho := h.order_pos
  rw [analyticOrderAt_zeta_eq_xi s h.2.1 h.2.2] at ho
  by_contra hne
  rw [(EF3.xi_analytic s).analyticOrderAt_eq_zero.mpr hne] at ho
  simp at ho

/-! ## The rectangles -/

def zk (k : ℕ) : ℂ := ⟨-1, -Tk k⟩

def wk (k : ℕ) : ℂ := ⟨2, Tk k⟩

/-- The closed rectangle `[−1, 2] × [−T_k, T_k]`. -/
def Rk (k : ℕ) : Set ℂ := [[(-1 : ℝ), 2]] ×ℂ [[-Tk k, Tk k]]

lemma mem_Rk {k : ℕ} {z : ℂ} : z ∈ Rk k ↔ (-1 ≤ z.re ∧ z.re ≤ 2) ∧ (-Tk k ≤ z.im ∧ z.im ≤ Tk k) := by
  rw [Rk, Complex.mem_reProdIm, Set.uIcc_of_le (by norm_num),
    Set.uIcc_of_le (by linarith [Tk_pos k]), Set.mem_Icc, Set.mem_Icc]

lemma zeros_rect_finite (k : ℕ) : {z | z ∈ Rk k ∧ xi z = 0}.Finite := by
  refine (EF3.zeros_finite 0 (Tk k + 2)).subset ?_
  rintro z ⟨hz, h0⟩
  refine ⟨?_, h0⟩
  obtain ⟨⟨a1, a2⟩, b1, b2⟩ := mem_Rk.mp hz
  rw [Metric.mem_closedBall, dist_zero_right]
  calc ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
    _ ≤ 2 + Tk k := add_le_add (abs_le.mpr ⟨by linarith, a2⟩) (abs_le.mpr ⟨b1, b2⟩)
    _ = Tk k + 2 := by ring

/-- The zeros of `ξ` in the closed rectangle. -/
def Zs (k : ℕ) : Finset ℂ := (zeros_rect_finite k).toFinset

lemma mem_Zs {k : ℕ} {z : ℂ} : z ∈ Zs k ↔ z ∈ Rk k ∧ xi z = 0 := by
  rw [Zs, Set.Finite.mem_toFinset]
  rfl

/-- The zeros of the closed rectangle are strictly inside. -/
lemma inside_of_mem {k : ℕ} {z : ℂ} (hz : z ∈ Zs k) :
    (zk k).re < z.re ∧ z.re < (wk k).re ∧ (zk k).im < z.im ∧ z.im < (wk k).im := by
  obtain ⟨hR, h0⟩ := mem_Zs.mp hz
  have hNT := isNT_of_xi h0
  obtain ⟨⟨a1, a2⟩, b1, b2⟩ := mem_Rk.mp hR
  have e : (z.re : ℂ) + (z.im : ℂ) * I = z := Complex.re_add_im z
  refine ⟨?_, ?_, ?_, ?_⟩
  · show -1 < z.re
    linarith [hNT.2.1]
  · show z.re < 2
    linarith [hNT.2.2]
  · show -Tk k < z.im
    rcases b1.lt_or_eq with h | h
    · exact h
    · exfalso
      apply (low_side k a1 a2).1
      rw [h, e]
      exact h0
  · show z.im < Tk k
    rcases b2.lt_or_eq with h | h
    · exact h
    · exfalso
      apply ((Tk_spec k).2.2 z.re a1 a2).1
      rw [← h, e]
      exact h0

/-! ## The residue sum on the rectangle -/

/-- The integrand `h · ξ'/ξ`. -/
def fC (S c : ℝ) (s : ℂ) : ℂ := hC S c s * logDeriv xi s

open Classical in
lemma rect_residue (S c : ℝ) (k : ℕ) :
    EF.rectInt (fC S c) (zk k) (wk k)
      = 2 * Real.pi * I * ∑ ρ ∈ Zs k, (analyticOrderAt xi ρ).toNat • hC S c ρ := by
  obtain ⟨G, L, hGd, hG0, hLZ, hFG, hcount⟩ := EF5a.factor (Rk k) (Zs k) _ xi differentiable_xi
    (fun s hs h0 => mem_Zs.mpr ⟨hs, h0⟩) (fun ρ _ => EF3.xi_order_ne_top ρ) rfl
  have hxi : xi = fun u => G u * EF.polyL L u := funext fun u => hFG u
  have hres := EF.rectInt_logDeriv_prod (h := hC S c) (G := G) (z := zk k) (w := wk k)
    (differentiable_hC S c) hGd (fun s hs => hG0 s hs) L (fun ρ hρ => inside_of_mem (hLZ ρ hρ))
  have hf : fC S c = fun s => hC S c s * logDeriv (fun u => G u * EF.polyL L u) s := by
    unfold fC; rw [← hxi]
  rw [hf, hres, Finset.sum_list_map_count]
  congr 1
  rw [Finset.sum_subset (s₁ := L.toFinset) (s₂ := Zs k)
    (fun ρ hρ => hLZ ρ (List.mem_toFinset.mp hρ))
    (fun ρ _ hρ => by rw [List.count_eq_zero.mpr (fun h => hρ (List.mem_toFinset.mpr h)), zero_smul])]
  exact Finset.sum_congr rfl fun ρ hρ => by rw [hcount ρ hρ]

/-- The finite sum is a sum over `Idx`: each zero is repeated as often as its order. -/
lemma finsum_eq_tsum (Z : Finset ℂ) (hZ : ∀ z ∈ Z, ZetaSpectrum.IsNT z) (h : ℂ → ℂ) :
    ∑ ρ ∈ Z, (analyticOrderAt xi ρ).toNat • h ρ
      = ∑' i : ZetaSpectrum.Idx, (open Classical in if i.1.1 ∈ Z then h i.1.1 else 0) := by
  classical
  set F : Finset ZetaSpectrum.Idx :=
    (Z.subtype ZetaSpectrum.IsNT).sigma (fun _ => Finset.univ) with hF
  have hmem : ∀ i : ZetaSpectrum.Idx, i ∈ F ↔ i.1.1 ∈ Z := by
    intro i
    exact Finset.mem_sigma.trans (by simp [Finset.mem_subtype])
  rw [tsum_eq_sum (s := F) (fun i hi => if_neg (fun h' => hi ((hmem i).mpr h')))]
  rw [Finset.sum_congr rfl (fun i hi => if_pos ((hmem i).mp hi))]
  refine Eq.trans ?_ (Finset.sum_sigma (Z.subtype ZetaSpectrum.IsNT) (fun _ => Finset.univ)
    (fun b => h b.1.1)).symm
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [Finset.sum_subtype_of_mem (f := fun ρ => (analyticOrderAt riemannZeta ρ).toNat • h ρ) hZ]
  refine Finset.sum_congr rfl fun ρ hρ => ?_
  rw [analyticOrderAt_zeta_eq_xi ρ (hZ ρ hρ).2.1 (hZ ρ hρ).2.2]

lemma gam_re (i : ZetaSpectrum.Idx) : (ZetaSpectrum.spectrum.γ i).re = i.1.1.im := by
  show (ZetaSpectrum.gam i).re = _
  simp [ZetaSpectrum.gam]

lemma summable_norm_hC {S : ℝ} (hS : 0 < S) (c : ℝ) :
    Summable (fun i : ZetaSpectrum.Idx => ‖hC S c i.1.1‖) := by
  have hs := (summable_gauss ZetaSpectrum.spectrum (1 / S ^ 2) c (by positivity)).mul_left
    (Real.exp (1 / (4 * S ^ 2)))
  refine hs.of_nonneg_of_le (fun i => norm_nonneg _) (fun i => ?_)
  rw [gam_re, norm_hC S c hS.ne', ← Real.exp_add, Real.exp_le_exp]
  have h0 := i.1.2.2.1
  have h1 := i.1.2.2.2
  have hS2 : 0 < S ^ 2 := by positivity
  have a : (1 / 2 - i.1.1.re) ^ 2 ≤ 1 / 4 := by nlinarith
  calc ((1 / 2 - i.1.1.re) ^ 2 - (i.1.1.im - c) ^ 2) / S ^ 2
      ≤ (1 / 4 - (i.1.1.im - c) ^ 2) / S ^ 2 := by gcongr
    _ = 1 / (4 * S ^ 2) + -((i.1.1.im - c) ^ 2) * (1 / S ^ 2) := by field_simp; ring

/-- **The zeros, with multiplicities:** the residue sums tend to `Σ_{i : Idx} h(ρ_i)`. -/
theorem tendsto_zeros {S : ℝ} (hS : 0 < S) (c : ℝ) :
    Tendsto (fun k => ∑ ρ ∈ Zs k, (analyticOrderAt xi ρ).toNat • hC S c ρ) atTop
      (𝓝 (∑' i : ZetaSpectrum.Idx, hC S c i.1.1)) := by
  classical
  have e : ∀ k, ∑ ρ ∈ Zs k, (analyticOrderAt xi ρ).toNat • hC S c ρ
      = ∑' i : ZetaSpectrum.Idx, (if i.1.1 ∈ Zs k then hC S c i.1.1 else 0) := by
    intro k
    rw [finsum_eq_tsum (Zs k) (fun z hz => isNT_of_xi (mem_Zs.mp hz).2) (hC S c)]
  simp_rw [e]
  refine tendsto_tsum_of_dominated_convergence (bound := fun i => ‖hC S c i.1.1‖)
    (summable_norm_hC hS c) (fun i => ?_) (Eventually.of_forall fun k i => ?_)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈|i.1.1.im|⌉₊] with k hk
    refine (if_pos ?_).symm
    refine mem_Zs.mpr ⟨mem_Rk.mpr ?_, xi_eq_zero_of_isNT i.1.2⟩
    have h0 := i.1.2.2.1
    have h1 := i.1.2.2.2
    have hc : |i.1.1.im| ≤ k := (Nat.le_ceil _).trans (by exact_mod_cast hk)
    have hT := Tk_ge k
    have := abs_le.mp hc
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · split_ifs
    · exact le_rfl
    · simp

/-! ## The horizontal sides -/

lemma norm_fC_horiz {S : ℝ} (hS : 0 < S) (c : ℝ) (k : ℕ) {x : ℝ} (h1 : -1 ≤ x) (h2 : x ≤ 2)
    (τ : ℝ) (hτ : τ = Tk k ∨ τ = -Tk k) :
    ‖fC S c ((x : ℂ) + (τ : ℂ) * I)‖
      ≤ Real.exp ((9 / 4 + c ^ 2) / S ^ 2) * Real.exp (-(Tk k ^ 2) / (2 * S ^ 2))
        * EF3.bnd (k + 1) := by
  unfold fC
  rw [norm_mul, logDeriv_apply]
  have hre : ((x : ℂ) + (τ : ℂ) * I).re = x := by simp
  have him : ((x : ℂ) + (τ : ℂ) * I).im = τ := by simp
  have hh := norm_hC_horiz hS c (s := (x : ℂ) + (τ : ℂ) * I) (by rw [hre]; exact h1)
    (by rw [hre]; exact h2)
  have hτ2 : τ ^ 2 = Tk k ^ 2 := by rcases hτ with h | h <;> subst h <;> ring
  rw [him, hτ2] at hh
  have hb : ‖deriv xi ((x : ℂ) + (τ : ℂ) * I) / xi ((x : ℂ) + (τ : ℂ) * I)‖ ≤ EF3.bnd (k + 1) := by
    rcases hτ with h | h
    · subst h; exact ((Tk_spec k).2.2 x h1 h2).2
    · subst h; exact (low_side k h1 h2).2
  exact mul_le_mul hh hb (norm_nonneg _) (by positivity)

lemma norm_horiz_le {S : ℝ} (hS : 0 < S) (c : ℝ) (k : ℕ) (τ : ℝ) (hτ : τ = Tk k ∨ τ = -Tk k) :
    ‖∫ x : ℝ in (-1 : ℝ)..2, fC S c ((x : ℂ) + (τ : ℂ) * I)‖
      ≤ Real.exp ((9 / 4 + c ^ 2) / S ^ 2) * Real.exp (-(Tk k ^ 2) / (2 * S ^ 2))
        * EF3.bnd (k + 1) * 3 := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := -1) (b := 2)
    (f := fun x : ℝ => fC S c ((x : ℂ) + (τ : ℂ) * I))
    (C := Real.exp ((9 / 4 + c ^ 2) / S ^ 2) * Real.exp (-(Tk k ^ 2) / (2 * S ^ 2))
      * EF3.bnd (k + 1))
    (fun x hx => by
      rw [Set.uIoc_of_le (by norm_num)] at hx
      exact norm_fC_horiz hS c k (by linarith [hx.1]) hx.2 τ hτ)
  have e : |(2 : ℝ) - -1| = 3 := by norm_num
  rwa [e] at h

/-- The constants of the polynomial bound of `bnd`. -/
def βb : ℝ := (675 + |Real.log ‖xi 2‖|) / Real.log 2

def Mb : ℝ := 28 * (305 + 2 * βb) + 2 * βb ^ 2 + 2 * βb

lemma βb_nonneg : 0 ≤ βb := div_nonneg (by positivity) (Real.log_pos one_lt_two).le

lemma Mb_nonneg : 0 ≤ Mb := by
  unfold Mb
  have := βb_nonneg
  have := sq_nonneg βb
  linarith

lemma Bk_le (x : ℝ) (hx : 1 ≤ x) : EF3.Bk (x + 5) ≤ βb * x ^ 2 := by
  unfold EF3.Bk βb
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hl]
  have ha := abs_nonneg (Real.log ‖xi 2‖)
  have hx2 : 1 ≤ x ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hx2 ha,
    mul_nonneg (by linarith : (0 : ℝ) ≤ 15 * x - (2 * x + 13))
      (by linarith : (0 : ℝ) ≤ 15 * x + (2 * x + 13))]

/-- `bnd n ≤ Mb n⁴`. -/
lemma bnd_le (n : ℕ) (hn : 1 ≤ n) : EF3.bnd n ≤ Mb * (n : ℝ) ^ 4 := by
  have hx : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hB := Bk_le (n : ℝ) hx
  have hB0 := EF3.Bk_nonneg ((n : ℝ) + 5)
  have hβ := βb_nonneg
  unfold EF3.bnd Mb
  set x : ℝ := (n : ℝ) with hxdef
  set B := EF3.Bk (x + 5) with hBdef
  have hx2 : 1 ≤ x ^ 2 := by nlinarith
  have hx4 : x ^ 2 ≤ x ^ 4 := by nlinarith
  have h1 : 3 * (x + 9) ^ 2 + (x + 4 + 2 * B) ≤ (305 + 2 * βb) * x ^ 2 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 10 * x - (x + 9))
      (by linarith : (0 : ℝ) ≤ 10 * x + (x + 9))]
  have h2 : B * (B + 1) ≤ βb * x ^ 2 * (βb * x ^ 2 + 1) :=
    mul_le_mul hB (by linarith) (by linarith) (by positivity)
  have h3 : βb * x ^ 2 * (βb * x ^ 2 + 1) ≤ (βb ^ 2 + βb) * x ^ 4 := by
    nlinarith [mul_le_mul_of_nonneg_left hx4 hβ]
  have h4 : 28 * ((305 + 2 * βb) * x ^ 2) ≤ 28 * ((305 + 2 * βb) * x ^ 4) := by
    have : 0 ≤ 305 + 2 * βb := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hx4 this]
  nlinarith [h1, h2, h3, h4]

/-- `T⁴ e^{−T²/(2S²)} → 0`. -/
lemma tendsto_poly_gauss {S : ℝ} (hS : 0 < S) :
    Tendsto (fun T : ℝ => T ^ 4 * Real.exp (-(T ^ 2) / (2 * S ^ 2))) atTop (𝓝 0) := by
  set b : ℝ := 1 / (2 * S ^ 2) with hb
  have hb0 : 0 < b := by positivity
  have h1 : Tendsto (fun T : ℝ => (b * T) ^ 4 * Real.exp (-(b * T))) atTop (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).comp (tendsto_id.const_mul_atTop hb0)
  have h2 := h1.const_mul (b ^ 4)⁻¹
  rw [mul_zero] at h2
  refine squeeze_zero' ?_ ?_ h2
  · filter_upwards with T
    positivity
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    have e : (b ^ 4)⁻¹ * ((b * T) ^ 4 * Real.exp (-(b * T))) = T ^ 4 * Real.exp (-(b * T)) := by
      field_simp
    rw [e]
    have e2 : -(T ^ 2) / (2 * S ^ 2) = -(b * T) * T := by rw [hb]; field_simp
    rw [e2]
    have hbT : 0 ≤ b * T := by positivity
    gcongr
    nlinarith

lemma tendsto_Tk : Tendsto Tk atTop atTop := by
  refine tendsto_atTop_mono (fun k => ?_) tendsto_natCast_atTop_atTop
  linarith [Tk_ge k]

/-- **The horizontal sides tend to `0`.** -/
theorem tendsto_horiz {S : ℝ} (hS : 0 < S) (c : ℝ) :
    Tendsto (fun k => (∫ x : ℝ in (-1 : ℝ)..2, fC S c ((x : ℂ) + ((-Tk k : ℝ) : ℂ) * I))
      - ∫ x : ℝ in (-1 : ℝ)..2, fC S c ((x : ℂ) + (Tk k : ℂ) * I)) atTop (𝓝 0) := by
  set E := Real.exp ((9 / 4 + c ^ 2) / S ^ 2) with hE
  have hlim : Tendsto (fun k => 6 * E * Mb * (Tk k ^ 4 * Real.exp (-(Tk k ^ 2) / (2 * S ^ 2))))
      atTop (𝓝 0) := by
    have := ((tendsto_poly_gauss hS).comp tendsto_Tk).const_mul (6 * E * Mb)
    rw [mul_zero] at this
    exact this
  refine squeeze_zero_norm (fun k => ?_) hlim
  set X := Real.exp (-(Tk k ^ 2) / (2 * S ^ 2)) with hX
  have h1 := norm_horiz_le hS c k (-Tk k) (Or.inr rfl)
  have h2 := norm_horiz_le hS c k (Tk k) (Or.inl rfl)
  have hb := bnd_le (k + 1) (by omega)
  have hk1 : ((k + 1 : ℕ) : ℝ) ^ 4 ≤ Tk k ^ 4 := by
    have := (Tk_spec k).1
    gcongr
  have hb' : EF3.bnd (k + 1) ≤ Mb * Tk k ^ 4 := hb.trans (mul_le_mul_of_nonneg_left hk1 Mb_nonneg)
  have hEX : 0 ≤ E * X := by positivity
  calc ‖(∫ x : ℝ in (-1 : ℝ)..2, fC S c ((x : ℂ) + ((-Tk k : ℝ) : ℂ) * I))
        - ∫ x : ℝ in (-1 : ℝ)..2, fC S c ((x : ℂ) + (Tk k : ℂ) * I)‖
      ≤ ‖∫ x : ℝ in (-1 : ℝ)..2, fC S c ((x : ℂ) + ((-Tk k : ℝ) : ℂ) * I)‖
        + ‖∫ x : ℝ in (-1 : ℝ)..2, fC S c ((x : ℂ) + (Tk k : ℂ) * I)‖ := norm_sub_le _ _
    _ ≤ E * X * EF3.bnd (k + 1) * 3 + E * X * EF3.bnd (k + 1) * 3 := add_le_add h1 h2
    _ ≤ E * X * (Mb * Tk k ^ 4) * 3 + E * X * (Mb * Tk k ^ 4) * 3 := by gcongr
    _ = 6 * E * Mb * (Tk k ^ 4 * X) := by ring

/-! ## E5 -/

lemma rectInt_split (S c : ℝ) (k : ℕ) :
    EF.rectInt (fC S c) (zk k) (wk k)
      = ((∫ x : ℝ in (-1 : ℝ)..2, fC S c ((x : ℂ) + ((-Tk k : ℝ) : ℂ) * I))
        - ∫ x : ℝ in (-1 : ℝ)..2, fC S c ((x : ℂ) + (Tk k : ℂ) * I))
        + (I • (∫ y : ℝ in -Tk k..Tk k, fC S c (((2 : ℝ) : ℂ) + (y : ℂ) * I))
          - I • (∫ y : ℝ in -Tk k..Tk k, fC S c (((-1 : ℝ) : ℂ) + (y : ℂ) * I))) := by
  show (∫ x : ℝ in (-1 : ℝ)..2, fC S c ((x : ℂ) + ((-Tk k : ℝ) : ℂ) * I))
      - (∫ x : ℝ in (-1 : ℝ)..2, fC S c ((x : ℂ) + (Tk k : ℂ) * I))
      + I • (∫ y : ℝ in -Tk k..Tk k, fC S c (((2 : ℝ) : ℂ) + (y : ℂ) * I))
      - I • (∫ y : ℝ in -Tk k..Tk k, fC S c (((-1 : ℝ) : ℂ) + (y : ℂ) * I)) = _
  abel

/-- **E5.** The vertical sides of `[−1, 2] × [−T_k, T_k]` tend to `2πi Σ_{i : Idx} h(ρ_i)`, each
zero repeated as often as its order. -/
theorem vertical_limit {S : ℝ} (hS : 0 < S) (c : ℝ) :
    Tendsto (fun k => I • (∫ y : ℝ in -Tk k..Tk k, fC S c (((2 : ℝ) : ℂ) + (y : ℂ) * I))
        - I • (∫ y : ℝ in -Tk k..Tk k, fC S c (((-1 : ℝ) : ℂ) + (y : ℂ) * I))) atTop
      (𝓝 (2 * Real.pi * I * ∑' i : ZetaSpectrum.Idx, hC S c i.1.1)) := by
  have hlim := (tendsto_zeros hS c).const_mul (2 * (Real.pi : ℂ) * I)
  have h := hlim.sub (tendsto_horiz hS c)
  rw [sub_zero] at h
  refine h.congr (fun k => ?_)
  rw [← rect_residue S c k, rectInt_split S c k]
  abel

end Topimatic.EF5

