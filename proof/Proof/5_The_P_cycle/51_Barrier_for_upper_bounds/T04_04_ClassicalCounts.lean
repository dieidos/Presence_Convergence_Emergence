/- Principal attachment: T4; location: Proof.
Used by the 33 anchors: T4. -/
import Proof.«1_Framework».T01_01_Foundation
import Proof.«5_The_P_cycle».«51_Barrier_for_upper_bounds».T04_01_PropositionN

/-!
# The classical hypotheses of the window and the Hand (T5)

* `kronecker_theorem`: Kronecker's theorem, proved: `KroneckerTheorem` stops being a hypothesis.
  Method: the mean over `t` of `∏ (2 cos π(t α_j − β_j))^{2N}` is its constant term, by independence;
  so the product is somewhere large, which forces each `t α_j − β_j` near an integer.
* `trudgianCount_of_S`: `TrudgianCount` from Trudgian's published bound on `S(T)` and a slope bound
  on `ϑ`. The `+1` of `A = 2E + 1` absorbs the left limit.
* `slabCount_of_windows`: `SlabCount` from two windows per slice.

Not here: the prime number theorem (absent from Mathlib, Wiener–Ikehara missing). No `sorry`, no `axiom`.
-/

open Complex Filter Topology Set MeasureTheory
open scoped BigOperators

noncomputable section

namespace Topimatic.ClassicalCounts

/-! ## Kronecker -/

/-- Exponentials beat polynomials. -/
lemma exists_N (k : ℕ) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    ∃ N : ℕ, 0 < N ∧ ρ ^ (2 * N) * (2 * (2 * (N : ℝ)) ^ k) < 1 := by
  have hr : |ρ ^ 2| < 1 := by
    rw [abs_of_nonneg (by positivity)]
    nlinarith
  have ht := tendsto_pow_const_mul_const_pow_of_abs_lt_one k hr
  have hc : (0 : ℝ) < 2 * 2 ^ k := by positivity
  have hev := ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (2 * 2 ^ k) by positivity))
  obtain ⟨N, hN, hN1⟩ := (hev.and (eventually_gt_atTop 0)).exists
  refine ⟨N, hN1, ?_⟩
  have e : ρ ^ (2 * N) * (2 * (2 * (N : ℝ)) ^ k) = (2 * 2 ^ k) * ((N : ℝ) ^ k * (ρ ^ 2) ^ N) := by
    rw [mul_pow, ← pow_mul]; ring
  rw [e]
  have := mul_lt_mul_of_pos_left hN hc
  have e2 : (2 * 2 ^ k : ℝ) * (1 / (2 * 2 ^ k)) = 1 := by field_simp
  linarith

/-- `(2 cos πx)^{2N}` as a trigonometric polynomial. -/
lemma cos_pow_expand (x : ℝ) (N : ℕ) :
    (((2 * Real.cos (Real.pi * x)) ^ (2 * N) : ℝ) : ℂ)
      = ∑ m ∈ Finset.range (2 * N + 1), ((Nat.choose (2 * N) m : ℂ)
          * cexp (2 * Real.pi * I * (x * ((m : ℂ) - N)))) := by
  have h2 : ((2 * Real.cos (Real.pi * x) : ℝ) : ℂ)
      = cexp ((Real.pi * x : ℝ) * I) + cexp (-((Real.pi * x : ℝ) : ℂ) * I) := by
    push_cast
    have := Complex.two_cos ((Real.pi : ℂ) * x)
    rw [← this]
  push_cast at h2 ⊢
  rw [h2, add_pow]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' : m ≤ 2 * N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add, mul_comm]
  congr 2
  rw [Nat.cast_sub hm']
  push_cast
  ring

variable {κ : Type} [Fintype κ]

/-- The frequency of a multi-index. -/
def lam (α : κ → ℝ) (N : ℕ) (p : κ → ℕ) : ℝ := ∑ j, ((p j : ℝ) - N) * α j

/-- The coefficient of a multi-index. -/
def coef (β : κ → ℝ) (N : ℕ) (p : κ → ℕ) : ℂ :=
  ∏ j, ((Nat.choose (2 * N) (p j) : ℂ) * cexp (-(2 * Real.pi * I * (β j * ((p j : ℂ) - N)))))

/-- The product of the kernels at `t`. -/
def kern (α β : κ → ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  ∏ j, (2 * Real.cos (Real.pi * (t * α j - β j))) ^ (2 * N)

lemma kern_continuous (α β : κ → ℝ) (N : ℕ) : Continuous (kern α β N) := by
  unfold kern
  fun_prop

/-- The expansion of the product. -/
lemma kern_expand [DecidableEq κ] (α β : κ → ℝ) (N : ℕ) (t : ℝ) :
    ((kern α β N t : ℝ) : ℂ)
      = ∑ p ∈ Fintype.piFinset (fun _ : κ => Finset.range (2 * N + 1)),
          coef β N p * cexp ((2 * Real.pi * I * lam α N p) * t) := by
  unfold kern
  rw [Complex.ofReal_prod]
  simp_rw [cos_pow_expand]
  rw [Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold coef lam
  have e : ∀ j, (Nat.choose (2 * N) (p j) : ℂ)
      * cexp (2 * Real.pi * I * (((t * α j - β j : ℝ) : ℂ) * ((p j : ℂ) - N)))
      = ((Nat.choose (2 * N) (p j) : ℂ) * cexp (-(2 * Real.pi * I * (β j * ((p j : ℂ) - N)))))
        * cexp ((2 * Real.pi * I * (((p j : ℝ) - N) * α j : ℝ)) * t) := by
    intro j
    rw [mul_assoc ((Nat.choose (2 * N) (p j)) : ℂ), ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [Finset.prod_congr rfl fun j _ => e j, Finset.prod_mul_distrib, ← Complex.exp_sum]
  congr 2
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul]

/-- The integral of one exponential of non-zero frequency is bounded in the interval. -/
lemma integral_exp_bound (lam' : ℝ) (h : lam' ≠ 0) (a b : ℝ) :
    ‖∫ t in a..b, cexp ((2 * Real.pi * I * lam') * (t : ℂ))‖ ≤ 2 / (2 * Real.pi * |lam'|) := by
  have hπ := Real.pi_pos
  have hc : (2 * Real.pi * I * lam' : ℂ) ≠ 0 := by
    simp [hπ.ne', h, Complex.I_ne_zero]
  rw [integral_exp_mul_complex hc, norm_div]
  have hn : ‖(2 * Real.pi * I * lam' : ℂ)‖ = 2 * Real.pi * |lam'| := by
    simp [abs_of_pos hπ]
  have hu : ∀ s : ℝ, ‖cexp ((2 * Real.pi * I * lam') * (s : ℂ))‖ = 1 := by
    intro s
    have : (2 * Real.pi * I * lam' : ℂ) * s = ((2 * Real.pi * lam' * s : ℝ) : ℂ) * I := by
      push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  rw [hn]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc _ ≤ ‖cexp ((2 * Real.pi * I * lam') * (b : ℂ))‖ + ‖cexp ((2 * Real.pi * I * lam') * (a : ℂ))‖ :=
        norm_sub_le _ _
    _ = 2 := by rw [hu, hu]; norm_num

/-- The mean of the kernel is its constant term: a lower bound uniform in the interval. -/
lemma kern_integral_lower [DecidableEq κ] (α β : κ → ℝ)
    (hα : ∀ m : κ → ℤ, ∑ j, (m j : ℝ) * α j = 0 → ∀ j, m j = 0) (N : ℕ) :
    ∃ W : ℝ, 0 ≤ W ∧ ∀ a b : ℝ, ((Nat.centralBinom N : ℝ) ^ Fintype.card κ) * (b - a) - W
      ≤ ∫ t in a..b, kern α β N t := by
  classical
  set P := Fintype.piFinset (fun _ : κ => Finset.range (2 * N + 1)) with hP
  set p₀ : κ → ℕ := fun _ => N with hp₀
  have hp₀P : p₀ ∈ P := by
    rw [hP, Fintype.mem_piFinset]
    intro j
    exact Finset.mem_range.mpr (by simp [hp₀]; omega)
  set W := ∑ p ∈ P.erase p₀, ‖coef β N p‖ * (2 / (2 * Real.pi * |lam α N p|)) with hW
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun p _ => by positivity
  refine ⟨W, hW0, fun a b => ?_⟩
  have hlam : ∀ p ∈ P.erase p₀, lam α N p ≠ 0 := by
    intro p hp h0
    apply (Finset.mem_erase.mp hp).1
    funext j
    have hz := hα (fun i => (p i : ℤ) - N) (by
      unfold lam at h0
      simpa using h0) j
    show p j = N
    omega
  have hcont : ∀ p : κ → ℕ, IntervalIntegrable
      (fun t : ℝ => coef β N p * cexp ((2 * Real.pi * I * lam α N p) * (t : ℂ))) volume a b := by
    intro p
    apply Continuous.intervalIntegrable
    fun_prop
  have hint : (((∫ t in a..b, kern α β N t : ℝ)) : ℂ)
      = ∑ p ∈ P, coef β N p * ∫ t in a..b, cexp ((2 * Real.pi * I * lam α N p) * (t : ℂ)) := by
    rw [← intervalIntegral.integral_ofReal]
    simp_rw [kern_expand]
    rw [intervalIntegral.integral_finset_sum fun p _ => hcont p]
    refine Finset.sum_congr rfl fun p _ => ?_
    exact intervalIntegral.integral_const_mul (coef β N p) _
  have hc₀ : coef β N p₀ = (((Nat.centralBinom N : ℝ) ^ Fintype.card κ : ℝ) : ℂ) := by
    unfold coef
    simp only [hp₀, sub_self, mul_zero, neg_zero, Complex.exp_zero, mul_one]
    rw [Finset.prod_const, Finset.card_univ, Nat.centralBinom]
    push_cast
    rfl
  have hl₀ : lam α N p₀ = 0 := by
    unfold lam
    simp [hp₀]
  have h₀ : coef β N p₀ * ∫ t in a..b, cexp ((2 * Real.pi * I * lam α N p₀) * (t : ℂ))
      = ((((Nat.centralBinom N : ℝ) ^ Fintype.card κ * (b - a) : ℝ)) : ℂ) := by
    rw [hl₀, hc₀]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, intervalIntegral.integral_const]
    have hs : (b - a) • (1 : ℂ) = ((b - a : ℝ) : ℂ) := Complex.real_smul.trans (mul_one _)
    refine (congrArg (fun z => (((Nat.centralBinom N : ℝ) ^ Fintype.card κ : ℝ) : ℂ) * z) hs).trans ?_
    push_cast
    ring
  rw [← Finset.add_sum_erase P _ hp₀P, h₀] at hint
  set C := (Nat.centralBinom N : ℝ) ^ Fintype.card κ * (b - a) with hC
  have hrest : ‖∑ p ∈ P.erase p₀, coef β N p
      * ∫ t in a..b, cexp ((2 * Real.pi * I * lam α N p) * (t : ℂ))‖ ≤ W := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (integral_exp_bound _ (hlam p hp) a b) (norm_nonneg _)
  have hre := congrArg Complex.re hint
  rw [Complex.ofReal_re, Complex.add_re, Complex.ofReal_re] at hre
  have hb := (Complex.abs_re_le_norm _).trans hrest
  have := (abs_le.mp hb).1
  linarith

/-- **Kronecker's theorem**, continuous form. -/
theorem kronecker_theorem : KroneckerTheorem := by
  refine ⟨?_⟩
  intro κ _ α hα β T ε hT hε
  classical
  set e := min ε (1 / 2) with he
  have he0 : 0 < e := lt_min hε (by norm_num)
  have he1 : e ≤ 1 / 2 := min_le_right _ _
  have hπ := Real.pi_pos
  set ρ := Real.cos (Real.pi * e) with hρ
  have hρ0 : 0 ≤ ρ := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by nlinarith) (by nlinarith)
  have hρ1 : ρ < 1 := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi_div_two (le_refl (0 : ℝ)) (by nlinarith : Real.pi * e ≤ Real.pi / 2)
      (by positivity)
    rwa [Real.cos_zero] at this
  set k := Fintype.card κ with hk
  obtain ⟨N, hN0, hN⟩ := exists_N k hρ0 hρ1
  obtain ⟨W, hW0, hW⟩ := kern_integral_lower α β hα N
  set C := (Nat.centralBinom N : ℝ) ^ k with hC
  have hb0 : 0 < (Nat.centralBinom N : ℝ) := by exact_mod_cast Nat.centralBinom_pos N
  have hC0 : 0 < C := by positivity
  set L := 2 * (W + 1) / C with hL
  have hL0 : 0 < L := by positivity
  -- a point where the kernel is large
  obtain ⟨t, ht, htg⟩ : ∃ t ∈ Icc (T + 1) (T + 1 + L), C / 2 ≤ kern α β N t := by
    by_contra hno
    push Not at hno
    have hle : (∫ t in (T + 1)..(T + 1 + L), kern α β N t) ≤ ∫ _t in (T + 1)..(T + 1 + L), C / 2 :=
      intervalIntegral.integral_mono_on (by linarith) ((kern_continuous α β N).intervalIntegrable _ _)
        intervalIntegrable_const fun x hx => (hno x hx).le
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    have h1 := hW (T + 1) (T + 1 + L)
    have e1 : T + 1 + L - (T + 1) = L := by ring
    rw [e1] at h1 hle
    have e2 : C * L = 2 * (W + 1) := by rw [hL]; field_simp
    nlinarith
  refine ⟨t, by linarith [ht.1], fun j => ?_⟩
  set x := t * α j - β j with hx
  refine ⟨round x, ?_⟩
  have e3 : t * α j - (round x : ℝ) - β j = x - round x := by rw [hx]; ring
  rw [e3]
  by_contra hfar
  push Not at hfar
  set y := x - round x with hy
  have hy1 : |y| ≤ 1 / 2 := abs_sub_round x
  have hey : e ≤ |y| := (min_le_left _ _).trans hfar
  -- the kernel at j is small
  have hcos : Real.cos (Real.pi * x) ^ 2 ≤ ρ ^ 2 := by
    have h1 : Real.cos (Real.pi * x) ^ 2 = Real.cos (Real.pi * y) ^ 2 := by
      rw [Real.cos_sq, Real.cos_sq]
      have : 2 * (Real.pi * x) = 2 * (Real.pi * y) + (round x : ℤ) * (2 * Real.pi) := by
        rw [hy]; ring
      rw [this, Real.cos_add_int_mul_two_pi]
    rw [h1]
    have h2 : Real.cos (Real.pi * y) = Real.cos (Real.pi * |y|) := by
      rw [← Real.cos_abs (Real.pi * y), abs_mul, abs_of_pos hπ]
    have h3 : Real.cos (Real.pi * |y|) ≤ ρ :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith)
        (mul_le_mul_of_nonneg_left hey hπ.le)
    have h4 : 0 ≤ Real.cos (Real.pi * |y|) :=
      Real.cos_nonneg_of_neg_pi_div_two_le_of_le
        (by have := abs_nonneg y; nlinarith) (by nlinarith)
    rw [h2]
    exact pow_le_pow_left₀ h4 h3 2
  have hsmall : Real.cos (Real.pi * x) ^ (2 * N) ≤ ρ ^ (2 * N) := by
    rw [pow_mul, pow_mul]
    exact pow_le_pow_left₀ (by positivity) hcos N
  -- the kernel, normalised
  set v : κ → ℝ := fun i => Real.cos (Real.pi * (t * α i - β i)) ^ (2 * N) with hv
  have hv0 : ∀ i, 0 ≤ v i := fun i => by
    show 0 ≤ Real.cos _ ^ (2 * N)
    rw [pow_mul]; positivity
  have hv1 : ∀ i, v i ≤ 1 := fun i => by
    show Real.cos _ ^ (2 * N) ≤ 1
    rw [pow_mul]
    apply pow_le_one₀ (by positivity)
    nlinarith [Real.cos_sq_add_sin_sq (Real.pi * (t * α i - β i)), sq_nonneg (Real.sin (Real.pi * (t * α i - β i)))]
  have hkern : kern α β N t = ((4 : ℝ) ^ N) ^ k * ∏ i, v i := by
    unfold kern
    have : ∀ i, (2 * Real.cos (Real.pi * (t * α i - β i))) ^ (2 * N) = (4 : ℝ) ^ N * v i := by
      intro i
      show _ = (4 : ℝ) ^ N * Real.cos _ ^ (2 * N)
      rw [mul_pow, pow_mul 2 2 N]
      norm_num
    rw [Finset.prod_congr rfl fun i _ => this i, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ]
  have hprod : ∏ i, v i ≤ v j := by
    rw [← Finset.mul_prod_erase Finset.univ v (Finset.mem_univ j)]
    exact mul_le_of_le_one_right (hv0 j) (Finset.prod_le_one (fun i _ => hv0 i) fun i _ => hv1 i)
  -- the central binomial
  have hbin : (4 : ℝ) ^ N ≤ 2 * (N : ℝ) * (Nat.centralBinom N : ℝ) := by
    have := Nat.four_pow_le_two_mul_self_mul_centralBinom N hN0
    exact_mod_cast this
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have h4 : (0 : ℝ) < (4 : ℝ) ^ N := by positivity
  have hbin2 : ((4 : ℝ) ^ N) ^ k ≤ (2 * (N : ℝ)) ^ k * C := by
    rw [hC, ← mul_pow]
    exact pow_le_pow_left₀ h4.le hbin k
  -- assembling
  have hvj : v j ≤ ρ ^ (2 * N) := hsmall
  have hprod2 : ∏ i, v i ≤ ρ ^ (2 * N) := hprod.trans hvj
  rw [hkern] at htg
  have hpow0 : 0 < (2 * (N : ℝ)) ^ k := by positivity
  have hP0 : 0 ≤ ∏ i, v i := Finset.prod_nonneg fun i _ => hv0 i
  have h5 : C / 2 ≤ (2 * (N : ℝ)) ^ k * C * ρ ^ (2 * N) :=
    htg.trans (mul_le_mul hbin2 hprod2 hP0 (by positivity))
  have h6 : 1 ≤ ρ ^ (2 * N) * (2 * (2 * (N : ℝ)) ^ k) := by
    have : C * 1 ≤ C * (ρ ^ (2 * N) * (2 * (2 * (N : ℝ)) ^ k)) := by nlinarith
    exact le_of_mul_le_mul_left this hC0
  linarith

/-! ## The counts -/

variable {ι : Type*}

/-- **`TrudgianCount` from Trudgian's bound on `S(T)` and a slope bound on `ϑ`.** The first is published
(`TrudgianS`); the second is `ϑ′/π ≤ D`. On `[a, b]`, `a` above `0` and above `t_G`, with room `ε₀`. -/
theorem trudgianCount_of_S (Z : Spectrum ι) {ϑ E : ℝ → ℝ} {tG a b D Em ε₀ : ℝ}
    (hS : TrudgianS Z ϑ E tG) (hε₀ : 0 < ε₀) (_hD : 0 ≤ D) (hDε : D * ε₀ ≤ 1)
    (ha : tG + ε₀ ≤ a) (ha0 : ε₀ < a)
    (hE : ∀ T, a - ε₀ ≤ T → T ≤ b → E T ≤ Em)
    (hϑ : ∀ u v, a - ε₀ ≤ u → u ≤ v → v ≤ b → ϑ v - ϑ u ≤ Real.pi * (D * (v - u))) :
    TrudgianCount Z.γ a b D (2 * Em + 1) := by
  classical
  intro α β haα hαβ hβb s hs
  set U := ({i | 0 < (Z.γ i).re ∧ (Z.γ i).re ≤ β} : Set ι) with hU
  set V := ({i | 0 < (Z.γ i).re ∧ (Z.γ i).re ≤ α - ε₀} : Set ι) with hV
  have hUfin : U.Finite := (finite_re_le Z β).subset fun i hi => by
    have h1 := hi.1; have h2 := hi.2
    show |(Z.γ i).re| ≤ β
    rw [abs_of_pos h1]; exact h2
  have hsU : (s : Set ι) ⊆ U := fun i hi => by
    have := hs i hi
    exact ⟨by linarith [this.1], this.2⟩
  have hVU : V ⊆ U := fun i hi => ⟨hi.1, by linarith [hi.2]⟩
  have hdisj : Disjoint (s : Set ι) V := by
    rw [Set.disjoint_left]
    intro i hi hiV
    have h1 := (hs i hi).1
    have h2 := hiV.2
    linarith
  have hcard : s.card + V.ncard ≤ U.ncard := by
    rw [← Set.ncard_coe_finset s, ← Set.ncard_union_eq hdisj (s.finite_toSet) (hUfin.subset hVU)]
    exact Set.ncard_le_ncard (Set.union_subset hsU hVU) hUfin
  have hβ := (abs_le.mp (hS.bound β (by linarith))).2
  have hα := (abs_le.mp (hS.bound (α - ε₀) (by linarith))).1
  have hN1 : (thmQV_N Z β : ℝ) = U.ncard := rfl
  have hN2 : (thmQV_N Z (α - ε₀) : ℝ) = V.ncard := rfl
  rw [hN1] at hβ
  rw [hN2] at hα
  have hc : (s.card : ℝ) + V.ncard ≤ U.ncard := by exact_mod_cast hcard
  have hθ := hϑ (α - ε₀) β (by linarith) (by linarith) hβb
  have hπ := Real.pi_pos
  have hθ2 : ϑ β / Real.pi - ϑ (α - ε₀) / Real.pi ≤ D * (β - (α - ε₀)) := by
    rw [← sub_div, div_le_iff₀ hπ]; linarith
  have hE1 := hE β (by linarith) hβb
  have hE2 := hE (α - ε₀) (by linarith) (by linarith)
  have e : D * (β - (α - ε₀)) = D * (β - α) + D * ε₀ := by ring
  linarith

/-- **`SlabCount` from two windows per slice.** -/
theorem slabCount_of_windows (γ : ι → ℂ) (c Y : ℝ) (Dr Ar Dl Al : ℕ → ℝ)
    (hr : ∀ j : ℕ, TrudgianCount γ (c + Y + j) (c + Y + j + 1) (Dr j) (Ar j))
    (hl : ∀ j : ℕ, TrudgianCount γ (c - Y - j - 1) (c - Y - j) (Dl j) (Al j)) :
    SlabCount γ c Y (fun j => Dr j + Ar j + (Dl j + Al j)) := by
  classical
  intro j s hs
  set sr := s.filter (fun i => c ≤ (γ i).re) with hsr
  set sl := s.filter (fun i => ¬ c ≤ (γ i).re) with hsl
  have hcard : (s.card : ℝ) = sr.card + sl.card := by
    rw [hsr, hsl]
    exact_mod_cast (Finset.card_filter_add_card_filter_not _).symm
  have h1 := hr j (c + Y + j) (c + Y + j + 1) le_rfl (by linarith) le_rfl sr (fun i hi => by
    obtain ⟨his, hc⟩ := Finset.mem_filter.mp hi
    obtain ⟨h1, h2⟩ := hs i his
    rw [abs_of_nonneg (by linarith)] at h1 h2
    constructor <;> linarith)
  have h2 := hl j (c - Y - j - 1) (c - Y - j) le_rfl (by linarith) le_rfl sl (fun i hi => by
    obtain ⟨his, hc⟩ := Finset.mem_filter.mp hi
    obtain ⟨h1, h2⟩ := hs i his
    have hneg : (γ i).re - c < 0 := by linarith [not_le.mp hc]
    rw [abs_of_neg hneg] at h1 h2
    constructor <;> linarith)
  have e1 : c + Y + j + 1 - (c + Y + j) = 1 := by ring
  have e2 : c - Y - j - (c - Y - j - 1) = 1 := by ring
  rw [e1, mul_one] at h1
  rw [e2, mul_one] at h2
  show (s.card : ℝ) ≤ _
  linarith

end Topimatic.ClassicalCounts

