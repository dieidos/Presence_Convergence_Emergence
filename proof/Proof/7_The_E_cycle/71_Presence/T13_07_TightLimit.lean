/- Principal attachment: T13; location: Proof.
Used by the 33 anchors: none (outside the closure of the 33 anchors).
Role: support of T13, attached to its link of the schema path; not a proved step of the path. -/
import Proof.«5_The_P_cycle».«53_Returning_readings».T07_18_TightAssembly
import Proof.«5_The_P_cycle».«53_Returning_readings».T07_15_TightConverse

/-! From a tight block to coincident terms: the Hankel form is nonnegative above a height.

Diagram: T13 (the moments), T10 (the pivot of one more term) and edge AF. This file proves a
right-hand side on a domain, with no hypothesis on the zeros:

  **for `m ≥ T0 S N N`, the order-`N` Hankel form of the moments of ζ at the centre `m` is
  nonnegative** (`hank_nonneg_high`).

The passage: for `ε > 0`, the `N` centres `m + εk` (`cBlock`) and the coefficients `vBlock`
(finite differences) give exactly
  `G_ε(z) = P(σ_ε(z)) · g_S(z − m)`,  `σ_ε(z) = (S²/ε)(e^{ε(z−m)/S²} − 1)`  (`Gv_block`),
and `σ_ε(z) → z − m` (`expSlope_tendsto`). Hence the form of the block tends to the form of the
coincident terms (`Q_block_tendsto`, dominated convergence over the zeros, for every spectrum).
The block is tight above `m`, hence nonnegative by `XorTight.tightCase_high`; so is the limit. -/

noncomputable section

open Matrix Topimatic Filter Topology

namespace Topimatic.XorTight

open RigidityFull EmergenceReturn

variable {ι : Type*} {N : ℕ}

/-! ## The tight block approaching coincident terms -/

/-- The step `ε_j = 1/(j+1)`. -/
def eps (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)

lemma eps_pos (j : ℕ) : 0 < eps j := by unfold eps; positivity

lemma eps_le_one (j : ℕ) : eps j ≤ 1 := by
  unfold eps
  rw [div_le_one (by positivity)]
  have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  linarith

lemma eps_tendsto : Tendsto eps atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

/-- The centres of the block: `m + εk`, `k < N`. -/
def cBlock (m ε : ℝ) (N : ℕ) : Fin N → ℝ := fun k => m + ε * ((k : ℕ) : ℝ)

/-- The coefficients of the block: finite differences of the coefficients `p`. -/
def vBlock (S ε : ℝ) (p : Fin N → ℝ) : Fin N → ℝ :=
  fun k => Real.exp ((ε * ((k : ℕ) : ℝ)) ^ 2 / (2 * S ^ 2))
    * ∑ a : Fin N, p a * (S ^ 2 / ε) ^ (a : ℕ) * (((a : ℕ).choose (k : ℕ) : ℕ) : ℝ)
        * (-1) ^ ((a : ℕ) - (k : ℕ))

/-- The slope: `σ_ε(z) = (S²/ε)(e^{ε(z−m)/S²} − 1)`. -/
def expSlope (S m ε : ℝ) (z : ℂ) : ℂ :=
  ((S ^ 2 / ε : ℝ) : ℂ) * (Complex.exp (((ε / S ^ 2 : ℝ) : ℂ) * (z - m)) - 1)

/-- The binomial formula over `Fin N`. -/
lemma binom_fin (a : Fin N) (E : ℂ) :
    ∑ k : Fin N, ((((a : ℕ).choose (k : ℕ) : ℕ) : ℂ)) * (-1) ^ ((a : ℕ) - (k : ℕ)) * E ^ (k : ℕ)
      = (E - 1) ^ (a : ℕ) := by
  rw [Fin.sum_univ_eq_sum_range
    (fun k => ((((a : ℕ).choose k : ℕ) : ℂ)) * (-1) ^ ((a : ℕ) - k) * E ^ k) N]
  have hsub : Finset.range ((a : ℕ) + 1) ⊆ Finset.range N :=
    Finset.range_subset_range.mpr a.2
  rw [← Finset.sum_subset hsub (fun k _ hk => by
    have hlt : (a : ℕ) < k := by
      rw [Finset.mem_range, not_lt] at hk
      exact hk
    rw [Nat.choose_eq_zero_of_lt hlt]
    simp)]
  rw [sub_eq_add_neg, add_pow]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- **The block is a polynomial in the slope, times the Gaussian centred at `m`.** -/
theorem Gv_block {S : ℝ} (hS : S ≠ 0) (ε m : ℝ) (p : Fin N → ℝ) (z : ℂ) :
    Gv S (cBlock m ε N) (vBlock S ε p) z
      = (∑ a : Fin N, (p a : ℂ) * expSlope S m ε z ^ (a : ℕ)) * g S (z - m) := by
  set E : ℂ := Complex.exp (((ε / S ^ 2 : ℝ) : ℂ) * (z - m)) with hE
  have hterm : ∀ k : Fin N,
      ((vBlock S ε p k : ℝ) : ℂ) * g S (z - ((cBlock m ε N k : ℝ) : ℂ))
        = (∑ a : Fin N, (p a : ℂ) * ((S ^ 2 / ε : ℝ) : ℂ) ^ (a : ℕ)
            * ((((a : ℕ).choose (k : ℕ) : ℕ) : ℂ)) * (-1) ^ ((a : ℕ) - (k : ℕ)))
          * E ^ (k : ℕ) * g S (z - m) := by
    intro k
    have e1 : Real.exp ((ε * ((k : ℕ) : ℝ)) ^ 2 / (2 * S ^ 2))
        * Real.exp (-((m + ε * ((k : ℕ) : ℝ) - m) ^ 2) / (2 * S ^ 2)) = 1 := by
      rw [← Real.exp_add]
      have : (ε * ((k : ℕ) : ℝ)) ^ 2 / (2 * S ^ 2)
          + -((m + ε * ((k : ℕ) : ℝ) - m) ^ 2) / (2 * S ^ 2) = 0 := by ring
      rw [this, Real.exp_zero]
    have e2 : Complex.exp ((((m + ε * ((k : ℕ) : ℝ) - m) / S ^ 2 : ℝ) : ℂ) * (z - m))
        = E ^ (k : ℕ) := by
      rw [hE, ← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    unfold vBlock cBlock
    rw [g_shift hS m (m + ε * ((k : ℕ) : ℝ)) z, e2]
    have e3 : ((Real.exp ((ε * ((k : ℕ) : ℝ)) ^ 2 / (2 * S ^ 2)) : ℝ) : ℂ)
        * ((Real.exp (-((m + ε * ((k : ℕ) : ℝ) - m) ^ 2) / (2 * S ^ 2)) : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, e1, Complex.ofReal_one]
    push_cast
    push_cast at e3
    linear_combination
      ((∑ a : Fin N, (p a : ℂ) * ((S : ℂ) ^ 2 / (ε : ℂ)) ^ (a : ℕ)
          * ((((a : ℕ).choose (k : ℕ) : ℕ) : ℂ)) * (-1) ^ ((a : ℕ) - (k : ℕ)))
        * E ^ (k : ℕ) * g S (z - m)) * e3
  unfold Gv
  rw [Finset.sum_congr rfl fun k _ => hterm k, ← Finset.sum_mul]
  congr 1
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hb := binom_fin a E
  unfold expSlope
  rw [mul_pow, ← hE, ← hb, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

/-! ## The slope tends to `z − m` -/

/-- `‖e^y − 1‖ ≤ ‖y‖ e^{‖y‖}`. -/
lemma norm_cexp_sub_one_le (y : ℂ) : ‖Complex.exp y - 1‖ ≤ ‖y‖ * Real.exp ‖y‖ := by
  have hexp : HasSum (fun p : ℕ => y ^ p / (p.factorial : ℂ)) (Complex.exp y) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp y
  have hshift : HasSum (fun p : ℕ => y ^ (p + 1) / ((p + 1).factorial : ℂ))
      (Complex.exp y - 1) := by
    have := (hasSum_nat_add_iff' 1).mpr hexp
    simpa using this
  have hreal : HasSum (fun p : ℕ => ‖y‖ ^ p / (p.factorial : ℝ)) (Real.exp ‖y‖) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  have hg := hreal.mul_left ‖y‖
  refine hshift.norm_le_of_bounded hg fun p => ?_
  rw [norm_div, norm_pow, Complex.norm_natCast]
  have hf1 : (0 : ℝ) < (p.factorial : ℝ) := by exact_mod_cast p.factorial_pos
  have hf2 : (p.factorial : ℝ) ≤ ((p + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (Nat.le_succ p)
  rw [pow_succ]
  calc ‖y‖ ^ p * ‖y‖ / ((p + 1).factorial : ℝ)
      ≤ ‖y‖ ^ p * ‖y‖ / (p.factorial : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hf1 hf2
    _ = ‖y‖ * (‖y‖ ^ p / (p.factorial : ℝ)) := by ring

/-- The slope is dominated, uniformly in `ε ∈ (0, 1]`. -/
lemma norm_expSlope_le {S ε : ℝ} (hS : 0 < S) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (m : ℝ) (z : ℂ) :
    ‖expSlope S m ε z‖ ≤ ‖z - m‖ * Real.exp (‖z - m‖ / S ^ 2) := by
  have hS2 : 0 < S ^ 2 := by positivity
  set y : ℂ := ((ε / S ^ 2 : ℝ) : ℂ) * (z - m) with hy
  have hny : ‖y‖ = ε / S ^ 2 * ‖z - m‖ := by
    rw [hy, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hle : ‖y‖ ≤ ‖z - m‖ / S ^ 2 := by
    rw [hny, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_left (norm_nonneg _) hε1) hS2.le
  have h1 := norm_cexp_sub_one_le y
  unfold expSlope
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), ← hy]
  calc S ^ 2 / ε * ‖Complex.exp y - 1‖
      ≤ S ^ 2 / ε * (‖y‖ * Real.exp ‖y‖) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = ‖z - m‖ * Real.exp ‖y‖ := by rw [hny]; field_simp
    _ ≤ ‖z - m‖ * Real.exp (‖z - m‖ / S ^ 2) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) (norm_nonneg _)

/-- **The slope tends to `z − m`.** -/
theorem expSlope_tendsto {S : ℝ} (hS : 0 < S) (m : ℝ) (z : ℂ) :
    Tendsto (fun j => expSlope S m (eps j) z) atTop (𝓝 (z - m)) := by
  have hS2 : 0 < S ^ 2 := by positivity
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun j => eps j * (‖z - m‖ ^ 2 / S ^ 2)) atTop (𝓝 0) := by
    simpa using eps_tendsto.mul_const (‖z - m‖ ^ 2 / S ^ 2)
  have hsmall : ∀ᶠ j in atTop, eps j * (‖z - m‖ / S ^ 2) < 1 := by
    have h : Tendsto (fun j => eps j * (‖z - m‖ / S ^ 2)) atTop (𝓝 0) := by
      simpa using eps_tendsto.mul_const (‖z - m‖ / S ^ 2)
    exact h.eventually (gt_mem_nhds zero_lt_one)
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [hsmall] with j hj
  have hε := eps_pos j
  set y : ℂ := ((eps j / S ^ 2 : ℝ) : ℂ) * (z - m) with hy
  have hny : ‖y‖ = eps j / S ^ 2 * ‖z - m‖ := by
    rw [hy, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hy1 : ‖y‖ ≤ 1 := by
    rw [hny]
    have : eps j / S ^ 2 * ‖z - m‖ = eps j * (‖z - m‖ / S ^ 2) := by ring
    rw [this]
    exact hj.le
  have hid : ((S ^ 2 / eps j : ℝ) : ℂ) * y = z - m := by
    rw [hy, ← mul_assoc, ← Complex.ofReal_mul]
    have : S ^ 2 / eps j * (eps j / S ^ 2) = 1 := by field_simp
    rw [this, Complex.ofReal_one, one_mul]
  have hdiff : expSlope S m (eps j) z - (z - m)
      = ((S ^ 2 / eps j : ℝ) : ℂ) * (Complex.exp y - 1 - y) := by
    unfold expSlope
    rw [← hy, mul_sub, mul_sub, hid]
    ring
  rw [hdiff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  calc S ^ 2 / eps j * ‖Complex.exp y - 1 - y‖
      ≤ S ^ 2 / eps j * ‖y‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (Complex.norm_exp_sub_one_sub_id_le hy1) (by positivity)
    _ = eps j * (‖z - m‖ ^ 2 / S ^ 2) := by rw [hny]; field_simp

/-- The block tends to the coincident terms, at every point. -/
theorem Gv_block_tendsto {S : ℝ} (hS : 0 < S) (m : ℝ) (p : Fin N → ℝ) (z : ℂ) :
    Tendsto (fun j => Gv S (cBlock m (eps j) N) (vBlock S (eps j) p) z) atTop
      (𝓝 (jet S m p z)) := by
  have he : (fun j => Gv S (cBlock m (eps j) N) (vBlock S (eps j) p) z)
      = fun j => (∑ a : Fin N, (p a : ℂ) * expSlope S m (eps j) z ^ (a : ℕ)) * g S (z - m) :=
    funext fun j => Gv_block hS.ne' (eps j) m p z
  rw [he]
  unfold jet
  refine Tendsto.mul_const _ ?_
  refine tendsto_finset_sum _ fun a _ => ?_
  exact ((expSlope_tendsto hS m z).pow (a : ℕ)).const_mul (p a : ℂ)

/-! ## Domination -/

/-- The mass of the coefficients. -/
def pM (p : Fin N → ℝ) : ℝ := ∑ a : Fin N, |p a|

/-- The domination constant of the block. -/
def blockC (S : ℝ) (p : Fin N → ℝ) : ℝ :=
  (pM p * (N.factorial : ℝ)) ^ 2 * Real.exp (1 + N / S ^ 2) * Real.exp (1 / (4 * S ^ 2))
    * Real.exp ((2 * (1 + N / S ^ 2)) ^ 2 * S ^ 2 / 2)

/-- The polynomial in the slope, dominated uniformly in `ε ∈ (0, 1]`. -/
lemma norm_poly_expSlope_le {S ε : ℝ} (hS : 0 < S) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (m : ℝ)
    (p : Fin N → ℝ) (z : ℂ) :
    ‖∑ a : Fin N, (p a : ℂ) * expSlope S m ε z ^ (a : ℕ)‖
      ≤ pM p * (N.factorial : ℝ) * Real.exp ((1 + N / S ^ 2) * ‖z - m‖) := by
  set r := ‖z - m‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg _
  have hS2 : 0 < S ^ 2 := by positivity
  have hσ := norm_expSlope_le hS hε0 hε1 m z
  refine (norm_sum_le _ _).trans ?_
  unfold pM
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  have ha : ((a : ℕ) : ℝ) ≤ N := by exact_mod_cast a.2.le
  have hfa : ((a : ℕ).factorial : ℝ) ≤ (N.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le a.2.le
  have hfa0 : (0 : ℝ) < ((a : ℕ).factorial : ℝ) := by exact_mod_cast (a : ℕ).factorial_pos
  have hpow : r ^ (a : ℕ) ≤ ((a : ℕ).factorial : ℝ) * Real.exp r := by
    have := Real.pow_div_factorial_le_exp r hr0 (a : ℕ)
    rw [div_le_iff₀ hfa0] at this
    linarith
  have h1 : ‖expSlope S m ε z‖ ^ (a : ℕ) ≤ (r * Real.exp (r / S ^ 2)) ^ (a : ℕ) :=
    pow_le_pow_left₀ (norm_nonneg _) hσ _
  have h2 : (r * Real.exp (r / S ^ 2)) ^ (a : ℕ)
      ≤ (N.factorial : ℝ) * Real.exp ((1 + N / S ^ 2) * r) := by
    rw [mul_pow, ← Real.exp_nat_mul]
    have hexp : Real.exp (((a : ℕ) : ℝ) * (r / S ^ 2)) ≤ Real.exp (N / S ^ 2 * r) := by
      apply Real.exp_le_exp.mpr
      have : ((a : ℕ) : ℝ) * (r / S ^ 2) ≤ (N : ℝ) * (r / S ^ 2) :=
        mul_le_mul_of_nonneg_right ha (by positivity)
      calc ((a : ℕ) : ℝ) * (r / S ^ 2) ≤ (N : ℝ) * (r / S ^ 2) := this
        _ = N / S ^ 2 * r := by ring
    calc r ^ (a : ℕ) * Real.exp (((a : ℕ) : ℝ) * (r / S ^ 2))
        ≤ ((N.factorial : ℝ) * Real.exp r) * Real.exp (N / S ^ 2 * r) :=
          mul_le_mul (hpow.trans (mul_le_mul_of_nonneg_right hfa (Real.exp_pos _).le)) hexp
            (Real.exp_pos _).le (by positivity)
      _ = (N.factorial : ℝ) * Real.exp ((1 + N / S ^ 2) * r) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  calc |p a| * ‖expSlope S m ε z‖ ^ (a : ℕ)
      ≤ |p a| * ((N.factorial : ℝ) * Real.exp ((1 + N / S ^ 2) * r)) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) (abs_nonneg _)
    _ = |p a| * (N.factorial : ℝ) * Real.exp ((1 + N / S ^ 2) * r) := by ring

/-- Domination of the block, zero by zero, uniform in `j`. -/
lemma block_sq_bound (Z : Spectrum ι) {S : ℝ} (hS : 0 < S) (m : ℝ) (p : Fin N → ℝ) (j : ℕ)
    (i : ι) :
    |((Gv S (cBlock m (eps j) N) (vBlock S (eps j) p) (Z.γ i)) ^ 2).re|
      ≤ blockC S p * Real.exp (-(((Z.γ i).re - m) ^ 2) * (1 / (2 * S ^ 2))) := by
  set x := (Z.γ i).re - m with hx
  set B : ℝ := 1 + N / S ^ 2 with hB
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have hK0 : 0 ≤ pM p * (N.factorial : ℝ) :=
    mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
  rw [Gv_block hS.ne' (eps j) m p (Z.γ i)]
  have h1 : |(((∑ a : Fin N, (p a : ℂ) * expSlope S m (eps j) (Z.γ i) ^ (a : ℕ))
        * g S (Z.γ i - m)) ^ 2).re|
      ≤ ‖∑ a : Fin N, (p a : ℂ) * expSlope S m (eps j) (Z.γ i) ^ (a : ℕ)‖ ^ 2
        * ‖g S (Z.γ i - m)‖ ^ 2 := by
    rw [← mul_pow, ← norm_mul, ← norm_pow]
    exact Complex.abs_re_le_norm _
  have hpoly := pow_le_pow_left₀ (norm_nonneg _)
    (norm_poly_expSlope_le hS (eps_pos j) (eps_le_one j) m p (Z.γ i)) 2
  have hg : ‖g S (Z.γ i - m)‖ ^ 2
      ≤ Real.exp (1 / (4 * S ^ 2)) * Real.exp (-(x ^ 2) * (1 / S ^ 2)) := by
    rw [← norm_pow, g_sq]
    exact norm_exp_le Z hS m i
  have hexp : Real.exp (B * ‖Z.γ i - m‖) ^ 2 ≤ Real.exp (2 * B * |x|) * Real.exp B := by
    rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
    have := mul_le_mul_of_nonneg_left (norm_sub_le Z m i) hB0
    push_cast
    linarith
  have h3 := exp_abs_gauss hS (2 * B) x
  refine h1.trans ?_
  calc ‖∑ a : Fin N, (p a : ℂ) * expSlope S m (eps j) (Z.γ i) ^ (a : ℕ)‖ ^ 2
        * ‖g S (Z.γ i - m)‖ ^ 2
      ≤ (pM p * (N.factorial : ℝ) * Real.exp (B * ‖Z.γ i - m‖)) ^ 2
          * (Real.exp (1 / (4 * S ^ 2)) * Real.exp (-(x ^ 2) * (1 / S ^ 2))) :=
        mul_le_mul hpoly hg (by positivity) (by positivity)
    _ = (pM p * (N.factorial : ℝ)) ^ 2 * Real.exp (B * ‖Z.γ i - m‖) ^ 2
          * (Real.exp (1 / (4 * S ^ 2)) * Real.exp (-(x ^ 2) * (1 / S ^ 2))) := by ring
    _ ≤ (pM p * (N.factorial : ℝ)) ^ 2 * (Real.exp (2 * B * |x|) * Real.exp B)
          * (Real.exp (1 / (4 * S ^ 2)) * Real.exp (-(x ^ 2) * (1 / S ^ 2))) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hexp (by positivity)) (by positivity)
    _ = (pM p * (N.factorial : ℝ)) ^ 2 * Real.exp B * Real.exp (1 / (4 * S ^ 2))
          * (Real.exp (2 * B * |x|) * Real.exp (-(x ^ 2) * (1 / S ^ 2))) := by ring
    _ ≤ (pM p * (N.factorial : ℝ)) ^ 2 * Real.exp B * Real.exp (1 / (4 * S ^ 2))
          * (Real.exp ((2 * B) ^ 2 * S ^ 2 / 2) * Real.exp (-(x ^ 2) * (1 / (2 * S ^ 2)))) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = blockC S p * Real.exp (-(x ^ 2) * (1 / (2 * S ^ 2))) := by
        unfold blockC; ring

/-! ## The limit, and the Hankel form above the height -/

/-- **The form of the tight block tends to the form of the coincident terms**, for every
spectrum. -/
theorem Q_block_tendsto (Z : Spectrum ι) {S : ℝ} (hS : 0 < S) (m : ℝ) (p : Fin N → ℝ) :
    Tendsto (fun j => Q Z.γ (Gv S (cBlock m (eps j) N) (vBlock S (eps j) p))) atTop
      (𝓝 (Q Z.γ (jet S m p))) := by
  unfold Q
  refine tendsto_tsum_of_dominated_convergence
    (bound := fun i => blockC S p * Real.exp (-(((Z.γ i).re - m) ^ 2) * (1 / (2 * S ^ 2))))
    ((summable_gauss Z (1 / (2 * S ^ 2)) m (by positivity)).mul_left _) (fun i => ?_) ?_
  · exact (Complex.continuous_re.tendsto _).comp ((Gv_block_tendsto hS m p (Z.γ i)).pow 2)
  · exact Filter.Eventually.of_forall fun j i => by
      rw [Real.norm_eq_abs]
      exact block_sq_bound Z hS m p j i

/-- The block `m + ε_j k` is tight above `m`, with gap at most `N`. -/
lemma tight_cBlock (m : ℝ) (j : ℕ) : Tight m (N : ℝ) (cBlock m (eps j) N) := by
  have hε := eps_pos j
  have hε1 := eps_le_one j
  refine ⟨fun k => ?_, fun k l => ?_⟩
  · unfold cBlock
    have : (0 : ℝ) ≤ eps j * ((k : ℕ) : ℝ) := by positivity
    linarith
  · unfold cBlock
    have hk : ((k : ℕ) : ℝ) ≤ N := by exact_mod_cast k.2.le
    have hl : ((l : ℕ) : ℝ) ≤ N := by exact_mod_cast l.2.le
    have hk0 : (0 : ℝ) ≤ ((k : ℕ) : ℝ) := Nat.cast_nonneg _
    have hl0 : (0 : ℝ) ≤ ((l : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [abs_le]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_right hε1 hk0,
      mul_le_mul_of_nonneg_right hε1 hl0, mul_nonneg hε.le hk0, mul_nonneg hε.le hl0]

/-- **The order-`N` Hankel form of the moments of ζ is nonnegative at every centre
`m ≥ T0 S N N`.** No hypothesis on the zeros. -/
theorem hank_nonneg_high {S : ℝ} (hS : 0 < S) (N : ℕ) {m : ℝ} (hm : T0 S (N : ℝ) N ≤ m)
    (p : Fin N → ℝ) : 0 ≤ quad (hank ZetaSpectrum.spectrum.γ S m N) p := by
  rw [← Q_jet ZetaSpectrum.spectrum hS]
  refine ge_of_tendsto' (Q_block_tendsto ZetaSpectrum.spectrum hS m p) fun j => ?_
  rw [← quad_Wm _ S hS, ← primeMatrix_eq_Wm S hS]
  exact tightCase_high hS (Nat.cast_nonneg N) N hm _ (tight_cBlock m j) _


end Topimatic.XorTight

