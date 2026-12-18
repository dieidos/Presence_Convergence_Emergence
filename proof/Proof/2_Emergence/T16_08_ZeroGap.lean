/- Principal attachment: T16; location: Proof.
Used by the 33 anchors: none; support of T16, imported by its link T16_47_Link (not a proved step of the path). -/
import Proof.«5_The_P_cycle».«54_Almost_all_centres».A04_01_AnalyticBounds
import Proof.«2_Emergence».T16_03_CertifiedBounds
import Proof.«2_Emergence».T16_07_ArchimedeanConstant

/-!
# The gap lemma of Theorem V, without any certificate

`ThetaIncrement ϑ trudE trudG 28 H` for every `H`, as soon as `ϑ' (t) = ½ Re ψ(¼ + it/2) − ½ log π`.
The inequality is proved in closed form for every `T ≥ 28`, without an upper end; the 2 540 pieces in balls of the paper's gap lemma compute it on a bounded range.

No `sorry`, no `axiom`.
-/

open Topimatic Topimatic.EmergenceBound Topimatic.ClauseC Filter Topology

namespace Topimatic.ThetaGap

/-! ## 1. `Re ψ(¼ + iy) ≥ log y − (7/8)/y²` for `y ≥ 1`, from the series -/

/-- `f(u) = u/(u² + y²)`. -/
noncomputable def f (y u : ℝ) : ℝ := u / (u ^ 2 + y ^ 2)

/-- `H(u) = ½ log(u² + y²)`, a primitive of `f`. -/
noncomputable def Hf (y u : ℝ) : ℝ := Real.log (u ^ 2 + y ^ 2) / 2

lemma hasDeriv_Hf {y : ℝ} (hy : 0 < y) (u : ℝ) : HasDerivAt (Hf y) (f y u) u := by
  have hne : u ^ 2 + y ^ 2 ≠ 0 := by positivity
  have d : HasDerivAt (fun u : ℝ => u ^ 2 + y ^ 2) (2 * u) u := by
    have := (hasDerivAt_pow 2 u).add_const (y ^ 2)
    simpa using this
  have h := (d.log hne).div_const 2
  unfold f
  exact h.congr_deriv (by field_simp)

/-- The second difference of `f`, in closed form. -/
lemma second_diff {y : ℝ} (hy : 0 < y) (a t : ℝ) :
    f y (a + t) + f y (a - t) - 2 * f y a
      = 2 * t ^ 2 * a * (a ^ 2 - 3 * y ^ 2 - t ^ 2)
        / ((a ^ 2 + y ^ 2) * ((a + t) ^ 2 + y ^ 2) * ((a - t) ^ 2 + y ^ 2)) := by
  have h1 : a ^ 2 + y ^ 2 ≠ 0 := by positivity
  have h2 : (a + t) ^ 2 + y ^ 2 ≠ 0 := by positivity
  have h3 : (a - t) ^ 2 + y ^ 2 ≠ 0 := by positivity
  unfold f
  field_simp
  ring

/-- The midpoint rule, one sided: a lower bound on the second difference gives one on the step. -/
lemma midpoint_aux {a y C : ℝ} (hy : 0 < y)
    (h : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), -(C * t ^ 2) ≤ f y (a + t) + f y (a - t) - 2 * f y a) :
    f y a ≤ Hf y (a + 1 / 2) - Hf y (a - 1 / 2) + C / 24 := by
  let g : ℝ → ℝ := fun t => Hf y (a + t) - Hf y (a - t) - 2 * t * f y a + C * t ^ 3 / 3
  have hd : ∀ t, HasDerivAt g (f y (a + t) + f y (a - t) - 2 * f y a + C * t ^ 2) t := by
    intro t
    have h1 : HasDerivAt (fun t => Hf y (a + t)) (f y (a + t)) t :=
      HasDerivAt.comp_const_add a t (hasDeriv_Hf hy (a + t))
    have h2 : HasDerivAt (fun t => Hf y (a - t)) (-f y (a - t)) t :=
      HasDerivAt.comp_const_sub a t (hasDeriv_Hf hy (a - t))
    have h3 : HasDerivAt (fun t : ℝ => 2 * t * f y a) (2 * f y a) t := by
      have := ((hasDerivAt_id t).const_mul (2 : ℝ)).mul_const (f y a)
      simpa using this
    have h4 : HasDerivAt (fun t : ℝ => C * t ^ 3 / 3) (C * t ^ 2) t := by
      have := ((hasDerivAt_pow 3 t).const_mul C).div_const 3
      refine this.congr_deriv ?_
      norm_num
      ring
    have := ((h1.fun_sub h2).fun_sub h3).fun_add h4
    exact this.congr_deriv (by ring)
  have hm : MonotoneOn g (Set.Icc 0 (1 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [(hd t).deriv]
    have := h t (interior_subset ht)
    linarith
  have h01 := hm (Set.left_mem_Icc.mpr (by norm_num)) (Set.right_mem_Icc.mpr (by norm_num))
    (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have e0 : g 0 = 0 := by simp [g]
  have e1 : g (1 / 2) = Hf y (a + 1 / 2) - Hf y (a - 1 / 2) - f y a + C / 24 := by
    simp only [g]
    ring
  rw [e0, e1] at h01
  linarith

/-- The concave zone: the loss is `(13/48) a / y⁴`. -/
lemma mid_near {a y : ℝ} (ha : 0 ≤ a) (hy : 1 ≤ y) :
    f y a ≤ Hf y (a + 1 / 2) - Hf y (a - 1 / 2) + 13 / 48 * a / y ^ 4 := by
  have hy0 : 0 < y := by linarith
  have hC : (13 / 2 * a / y ^ 4) / 24 = 13 / 48 * a / y ^ 4 := by ring
  rw [← hC]
  refine midpoint_aux hy0 fun t ht => ?_
  rw [second_diff hy0]
  set D := (a ^ 2 + y ^ 2) * ((a + t) ^ 2 + y ^ 2) * ((a - t) ^ 2 + y ^ 2) with hD
  have hy2 : (1 : ℝ) ≤ y ^ 2 := by nlinarith
  have ht2 : t ^ 2 ≤ 1 / 4 := by nlinarith [ht.1, ht.2]
  have hDpos : 0 < D := by rw [hD]; positivity
  have hD6 : y ^ 6 ≤ D := by
    have h1 : y ^ 2 ≤ a ^ 2 + y ^ 2 := by nlinarith [sq_nonneg a]
    have h2 : y ^ 2 ≤ (a + t) ^ 2 + y ^ 2 := by nlinarith [sq_nonneg (a + t)]
    have h3 : y ^ 2 ≤ (a - t) ^ 2 + y ^ 2 := by nlinarith [sq_nonneg (a - t)]
    calc y ^ 6 = y ^ 2 * y ^ 2 * y ^ 2 := by ring
      _ ≤ D := by rw [hD]; gcongr
  have hCpos : 0 ≤ 13 / 2 * a / y ^ 4 * t ^ 2 := by positivity
  have hCy : 13 / 2 * a / y ^ 4 * t ^ 2 * y ^ 6 = 13 / 2 * a * t ^ 2 * y ^ 2 := by
    field_simp
  have hNum : -(13 / 2 * a * t ^ 2 * y ^ 2) ≤ 2 * t ^ 2 * a * (a ^ 2 - 3 * y ^ 2 - t ^ 2) := by
    have hk : 0 ≤ 2 * t ^ 2 * a := by positivity
    have hb : -(13 / 4 * y ^ 2) ≤ a ^ 2 - 3 * y ^ 2 - t ^ 2 := by nlinarith [sq_nonneg a]
    have := mul_le_mul_of_nonneg_left hb hk
    nlinarith
  rw [le_div_iff₀ hDpos]
  have := mul_le_mul_of_nonneg_left hD6 hCpos
  nlinarith

/-- The convex zone: no loss. -/
lemma mid_far {a y : ℝ} (ha : 0 ≤ a) (hy : 1 ≤ y) (h : 3 * y ^ 2 + 1 / 4 ≤ a ^ 2) :
    f y a ≤ Hf y (a + 1 / 2) - Hf y (a - 1 / 2) := by
  have hy0 : 0 < y := by linarith
  have := midpoint_aux (a := a) (C := 0) hy0 fun t ht => by
    rw [second_diff hy0]
    have ht2 : t ^ 2 ≤ 1 / 4 := by nlinarith [ht.1, ht.2]
    have hn : 0 ≤ a ^ 2 - 3 * y ^ 2 - t ^ 2 := by linarith
    have : 0 ≤ 2 * t ^ 2 * a * (a ^ 2 - 3 * y ^ 2 - t ^ 2)
        / ((a ^ 2 + y ^ 2) * ((a + t) ^ 2 + y ^ 2) * ((a - t) ^ 2 + y ^ 2)) := by positivity
    simpa using this
  simpa using this

/-- The potential of the losses. -/
noncomputable def Qp (y u : ℝ) : ℝ := 7 / 50 * min u (5 * y / 2) ^ 2 / y ^ 4

lemma Qp_mono {y u v : ℝ} (hy : 0 < y) (hu : 0 ≤ u) (huv : u ≤ v) : Qp y u ≤ Qp y v := by
  unfold Qp
  have h0 : 0 ≤ min u (5 * y / 2) := le_min hu (by positivity)
  have h1 : min u (5 * y / 2) ≤ min v (5 * y / 2) := min_le_min_right _ huv
  gcongr

lemma Hf_neg_quarter {y : ℝ} (hy : 0 < y) : Real.log y ≤ Hf y (-(1 / 4)) := by
  unfold Hf
  have h1 : Real.log (y ^ 2) ≤ Real.log ((-(1 / 4 : ℝ)) ^ 2 + y ^ 2) :=
    Real.log_le_log (by positivity) (by nlinarith)
  rw [Real.log_pow] at h1
  push_cast at h1
  linarith

/-- The sum lies under the telescope, up to `(7/8)/y²`. -/
lemma sum_le_fine {y : ℝ} (hy : 1 ≤ y) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), au j / (au j ^ 2 + y ^ 2)
      ≤ Hf y (au n + 1 / 2) - Real.log y + Qp y (au n + 1 / 2) := by
  have hy0 : 0 < y := by linarith
  have hy2 : (1 : ℝ) ≤ y ^ 2 := by nlinarith
  have hy4 : 0 < y ^ 4 := by positivity
  induction n with
  | zero =>
    rw [Finset.sum_range_one]
    have ha : au 0 = 1 / 4 := by simp [au]
    have h := mid_near (a := 1 / 4) (by norm_num) hy
    have hq := Hf_neg_quarter hy0
    have e1 : (1 / 4 : ℝ) - 1 / 2 = -(1 / 4) := by norm_num
    rw [e1] at h
    have hmin : min ((1 / 4 : ℝ) + 1 / 2) (5 * y / 2) = 1 / 4 + 1 / 2 :=
      min_eq_left (by linarith)
    have hQ : 13 / 48 * (1 / 4 : ℝ) / y ^ 4 ≤ Qp y (1 / 4 + 1 / 2) := by
      unfold Qp
      rw [hmin]
      exact div_le_div_of_nonneg_right (by norm_num) hy4.le
    rw [ha]
    unfold f at h
    linarith
  | succ n ih =>
    rw [Finset.sum_range_succ, au_succ n]
    have hpos := au_pos n
    set a := au n + 1 with hadef
    have ha1 : 1 ≤ a := by rw [hadef]; linarith
    have eb : au n + 1 / 2 = a - 1 / 2 := by rw [hadef]; ring
    rw [eb] at ih
    by_cases hc : 3 * y ^ 2 + 1 / 4 ≤ a ^ 2
    · have h := mid_far (by linarith) hy hc
      have hQ := Qp_mono hy0 (u := a - 1 / 2) (v := a + 1 / 2) (by linarith) (by linarith)
      unfold f at h
      linarith
    · push Not at hc
      have h := mid_near (a := a) (by linarith) hy
      have ha2 : a ≤ 2 * y := by nlinarith
      have m1 : min (a + 1 / 2) (5 * y / 2) = a + 1 / 2 := min_eq_left (by linarith)
      have m2 : min (a - 1 / 2) (5 * y / 2) = a - 1 / 2 := min_eq_left (by linarith)
      have hQ : Qp y (a + 1 / 2) - Qp y (a - 1 / 2) = 7 / 25 * a / y ^ 4 := by
        unfold Qp
        rw [m1, m2]
        field_simp
        ring
      have hle : 13 / 48 * a / y ^ 4 ≤ 7 / 25 * a / y ^ 4 :=
        div_le_div_of_nonneg_right (by nlinarith) hy4.le
      unfold f at h
      linarith

lemma Qp_le {y u : ℝ} (hy : 0 < y) (hu : 0 ≤ u) : Qp y u ≤ 7 / 8 / y ^ 2 := by
  unfold Qp
  have h0 : 0 ≤ min u (5 * y / 2) := le_min hu (by positivity)
  have h1 : min u (5 * y / 2) ≤ 5 * y / 2 := min_le_right _ _
  have h2 : min u (5 * y / 2) ^ 2 ≤ (5 * y / 2) ^ 2 := pow_le_pow_left₀ h0 h1 2
  have e : 7 / 8 / y ^ 2 = 7 / 50 * (5 * y / 2) ^ 2 / y ^ 4 := by
    field_simp
    ring
  rw [e]
  gcongr

lemma tendsto_log_sub_Hf (y : ℝ) :
    Tendsto (fun n : ℕ => Real.log n - Hf y (au n + 1 / 2)) atTop (𝓝 0) := by
  have hx : Tendsto (fun n : ℕ => ((n : ℝ))⁻¹) atTop (𝓝 0) := by
    simpa [one_div] using tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hin : Tendsto (fun n : ℕ => (1 + 3 / 4 * ((n : ℝ))⁻¹) ^ 2 + y ^ 2 * ((n : ℝ))⁻¹ ^ 2) atTop (𝓝 1) := by
    have h := (((tendsto_const_nhds (x := (1 : ℝ))).add (hx.const_mul (3 / 4))).pow 2).add
      ((hx.pow 2).const_mul (y ^ 2))
    simpa using h
  have hlog := (Real.continuousAt_log (one_ne_zero)).tendsto.comp hin
  rw [Real.log_one] at hlog
  have h := hlog.const_mul (-(1 / 2 : ℝ))
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have e : (1 + 3 / 4 * ((n : ℝ))⁻¹) ^ 2 + y ^ 2 * ((n : ℝ))⁻¹ ^ 2
      = ((au n + 1 / 2) ^ 2 + y ^ 2) / (n : ℝ) ^ 2 := by
    unfold au
    field_simp
    ring
  simp only [Function.comp]
  have hA : 0 < (au n + 1 / 2) ^ 2 + y ^ 2 := by have := au_pos n; positivity
  unfold Hf
  rw [e, Real.log_div hA.ne' (pow_ne_zero 2 hn0), Real.log_pow]
  push_cast
  ring

/-- **`log y − (7/8)/y² ≤ Re ψ(¼ + iy)` for `y ≥ 1`.** -/
theorem binetG_lower_fine {y : ℝ} (hy : 1 ≤ y) : Real.log y - 7 / 8 / y ^ 2 ≤ binetG y := by
  have hy0 : 0 < y := by linarith
  have hl := (tendsto_log_sub_Hf y).add_const (Real.log y - 7 / 8 / y ^ 2)
  rw [zero_add] at hl
  refine le_of_tendsto_of_tendsto' hl (tendsto_binetG y) fun n => ?_
  have h1 := sum_le_fine hy n
  have h2 := Qp_le hy0 (u := au n + 1 / 2) (by have := au_pos n; linarith)
  linarith

/-! ## 2. Bounds on `E` and `G` -/

lemma log2_lo : (0.6931 : ℝ) < Real.log 2 := by
  have := Real.log_two_gt_d9
  linarith

lemma log2_hi : Real.log 2 < 0.6932 := by
  have := Real.log_two_lt_d9
  linarith

lemma two_pi_lt : 2 * Real.pi < 28 := by
  have := Real.pi_lt_d2
  linarith

lemma log_ge_three {T : ℝ} (hT : 28 ≤ T) : 3 ≤ Real.log T := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have h := Real.exp_one_lt_d9
  have hp := Real.exp_one_pow 3
  have h4 : Real.exp 1 ^ 3 ≤ (2.7183 : ℝ) ^ 3 := pow_le_pow_left₀ (Real.exp_pos _).le (by linarith) 3
  rw [hp] at h4
  norm_num at h4 ⊢
  linarith

lemma loglog_ge_one {T : ℝ} (hT : 28 ≤ T) : 1 ≤ Real.log (Real.log T) := by
  have h3 := log_ge_three hT
  rw [Real.le_log_iff_exp_le (by linarith)]
  have h := Real.exp_one_lt_d9
  linarith

/-- `E(T) ≥ 0.112 log T + 2.788`. -/
lemma trudE_ge {T : ℝ} (hT : 28 ≤ T) : 0.112 * Real.log T + 0.278 + 2.51 ≤ trudE T := by
  have := loglog_ge_one hT
  unfold trudE
  linarith

/-- `G(28) ≤ 33`. -/
lemma trudG_28_le : trudG 28 ≤ 33 := by
  have hpi := Real.pi_pos
  have hpi2 := Real.pi_lt_d2
  have hl2 := log2_hi
  have hl : Real.log 28 ≤ 3.466 := by
    have h1 : Real.log 28 ≤ Real.log (2 ^ 5) := Real.log_le_log (by norm_num) (by norm_num)
    rw [Real.log_pow] at h1
    push_cast at h1
    linarith
  have hl3 := log_ge_three (T := 28) le_rfl
  have hll : Real.log (Real.log 28) ≤ 2.466 := by
    have := Real.log_le_sub_one_of_pos (show 0 < Real.log 28 by linarith)
    linarith
  have hll1 := loglog_ge_one (T := 28) le_rfl
  have hE : trudE 28 ≤ 3.584 := by
    unfold trudE
    norm_num at hl hll ⊢
    linarith
  have hE0 : 0 ≤ trudE 28 := by
    unfold trudE
    positivity
  have hL : 1.3862 ≤ Real.log (28 / (2 * Real.pi)) := by
    have h4 : (4 : ℝ) ≤ 28 / (2 * Real.pi) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have h1 : Real.log (2 ^ 2) ≤ Real.log (28 / (2 * Real.pi)) :=
      Real.log_le_log (by norm_num) (by norm_num at h4 ⊢; linarith)
    rw [Real.log_pow] at h1
    push_cast at h1
    have := log2_lo
    norm_num at this ⊢
    linarith
  unfold trudG
  rw [div_le_iff₀ (by linarith)]
  have hmul : Real.pi * trudE 28 ≤ 3.15 * 3.584 := mul_le_mul hpi2.le hE hE0 (by norm_num)
  norm_num at hL hmul ⊢
  linarith

/-- `G ≤ 33` from `28` on. -/
lemma trudG_le {T : ℝ} (hT : 28 ≤ T) : trudG T ≤ 33 :=
  (trudG_antitone two_pi_lt (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hT) hT).trans trudG_28_le

/-- `E` over a step: its concavity, through `log(1 + x) ≤ x`. -/
lemma trudE_step {T G : ℝ} (hT : 28 ≤ T) (hG : 0 ≤ G) :
    trudE (T + G) ≤ trudE T + 0.112 * (G / T) + 0.278 * (G / T / Real.log T) := by
  have hT0 : 0 < T := by linarith
  have hl := log_ge_three hT
  have hl0 : 0 < Real.log T := by linarith
  have hx : 0 ≤ G / T := by positivity
  set r := Real.log (1 + G / T) with hr
  have hr0 : 0 ≤ r := Real.log_nonneg (by linarith)
  have hrx : r ≤ G / T := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + G / T by linarith)
    rw [hr]
    linarith
  have e1 : Real.log (T + G) = Real.log T + r := by
    have : T + G = T * (1 + G / T) := by field_simp
    rw [this, Real.log_mul hT0.ne' (by positivity)]
  have e2 : Real.log (Real.log T + r) ≤ Real.log (Real.log T) + r / Real.log T := by
    have : Real.log T + r = Real.log T * (1 + r / Real.log T) := by field_simp
    rw [this, Real.log_mul hl0.ne' (by positivity)]
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + r / Real.log T by positivity)
    linarith
  have e3 : r / Real.log T ≤ G / T / Real.log T := div_le_div_of_nonneg_right hrx hl0.le
  unfold trudE
  rw [e1]
  norm_num at e2 e3 hrx ⊢
  linarith

/-- **The numerical core, in closed form**, for every `T ≥ 28`. -/
theorem key_V {T : ℝ} (hT : 28 ≤ T) :
    Real.pi * (0.112 + 0.278 / Real.log T) + 7 / 4 / T
      < 1 / 2 * trudG T * T / (trudG T + 2 * T) := by
  have hpi := Real.pi_pos
  have hpi1 := Real.pi_gt_d2
  have hpi2 := Real.pi_lt_d2
  have hT0 : 0 < T := by linarith
  have hl := log_ge_three hT
  have hl0 : 0 < Real.log T := by linarith
  have hG0 : 0 < trudG T := trudG_pos (lt_of_lt_of_le two_pi_lt hT)
  have hG33 := trudG_le hT
  have hE := trudE_ge hT
  set ℓ := Real.log T with hℓ
  set G := trudG T with hGdef
  have hLe : Real.log (T / (2 * Real.pi)) = ℓ - Real.log (2 * Real.pi) :=
    Real.log_div hT0.ne' (by positivity)
  have hlog2pi : 1 ≤ Real.log (2 * Real.pi) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    exact two_pi_gt_e.le
  have hL0 : 0 < Real.log (T / (2 * Real.pi)) :=
    Real.log_pos ((one_lt_div (by positivity)).mpr (lt_of_lt_of_le two_pi_lt hT))
  have hL1 : Real.log (T / (2 * Real.pi)) ≤ ℓ - 1 := by linarith
  have hGL : G * Real.log (T / (2 * Real.pi)) = 4 * Real.pi * trudE T := by
    rw [hGdef]
    unfold trudG
    exact div_mul_cancel₀ _ hL0.ne'
  have hden : 0 < G + 2 * T := by positivity
  rcases le_total T 100 with h100 | h100
  · -- from `28` to `100`
    have hl100 : ℓ ≤ 4.86 := by
      have h1 : ℓ ≤ Real.log (2 ^ 7) := Real.log_le_log hT0 (by norm_num; linarith)
      rw [Real.log_pow] at h1
      push_cast at h1
      have := log2_hi
      norm_num at this ⊢
      linarith
    have hE3 : (3.124 : ℝ) ≤ trudE T := by
      norm_num at hE ⊢
      linarith
    have hG8 : 8 ≤ G := by
      by_contra hc
      push Not at hc
      have h1 : G * Real.log (T / (2 * Real.pi)) ≤ 8 * 3.86 :=
        mul_le_mul hc.le (by norm_num at hl100 hL1 ⊢; linarith) hL0.le (by norm_num)
      have h2 : 3.14 * 3.124 ≤ Real.pi * trudE T :=
        mul_le_mul hpi1.le hE3 (by norm_num) hpi.le
      norm_num at h1 h2
      nlinarith
    have hV : 1 ≤ 1 / 2 * G * T / (G + 2 * T) := by
      rw [le_div_iff₀ hden]
      nlinarith [mul_nonneg (sub_nonneg.mpr hG8) (show (0 : ℝ) ≤ T / 2 - 1 by linarith)]
    have hb : 0.278 / ℓ ≤ 0.278 / 3 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hl
    have ht : 7 / 4 / T ≤ 7 / 4 / 28 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hT
    have hm : Real.pi * (0.112 + 0.278 / ℓ) ≤ 3.15 * (0.112 + 0.278 / 3) :=
      mul_le_mul hpi2.le (by linarith) (by positivity) (by norm_num)
    norm_num at hm ht ⊢
    linarith
  · -- from `100` on
    have hV : G / 4 - G ^ 2 / (8 * T) ≤ 1 / 2 * G * T / (G + 2 * T) := by
      have e : 1 / 2 * G * T / (G + 2 * T) - (G / 4 - G ^ 2 / (8 * T))
          = G ^ 3 / (8 * T * (G + 2 * T)) := by
        field_simp
        ring
      have : 0 ≤ G ^ 3 / (8 * T * (G + 2 * T)) := by positivity
      linarith
    have hEL : 0.112 + 0.278 / ℓ + 2.51 / ℓ ≤ trudE T / Real.log (T / (2 * Real.pi)) := by
      rw [le_div_iff₀ hL0]
      have hc : 0 ≤ 0.112 + 0.278 / ℓ + 2.51 / ℓ := by positivity
      have h1 := mul_le_mul_of_nonneg_left (show Real.log (T / (2 * Real.pi)) ≤ ℓ by linarith) hc
      have e : (0.112 + 0.278 / ℓ + 2.51 / ℓ) * ℓ = 0.112 * ℓ + 0.278 + 2.51 := by
        field_simp
      linarith
    have hG4 : G / 4 = Real.pi * (trudE T / Real.log (T / (2 * Real.pi))) := by
      rw [hGdef]
      unfold trudG
      ring
    have hlt : ℓ ≤ 0.0486 * T := by
      have hanti := Real.log_div_self_antitoneOn
        (show (100 : ℝ) ∈ {x : ℝ | Real.exp 1 ≤ x} by
          have := Real.exp_one_lt_d9
          simp only [Set.mem_setOf_eq]
          linarith)
        (show T ∈ {x : ℝ | Real.exp 1 ≤ x} by
          have := Real.exp_one_lt_d9
          simp only [Set.mem_setOf_eq]
          linarith) h100
      simp only at hanti
      have hl100 : Real.log 100 ≤ 4.86 := by
        have h1 : Real.log 100 ≤ Real.log (2 ^ 7) := Real.log_le_log (by norm_num) (by norm_num)
        rw [Real.log_pow] at h1
        push_cast at h1
        have := log2_hi
        norm_num at this ⊢
        linarith
      rw [div_le_iff₀ hT0] at hanti
      have hq : Real.log 100 / 100 * T ≤ 0.0486 * T :=
        mul_le_mul_of_nonneg_right (by norm_num at hl100 ⊢; linarith) hT0.le
      exact hanti.trans hq
    have hGsq : G ^ 2 ≤ 1089 := by nlinarith
    have hrest : G ^ 2 / (8 * T) + 7 / 4 / T ≤ 137.875 / T := by
      have e : G ^ 2 / (8 * T) + 7 / 4 / T = (G ^ 2 / 8 + 7 / 4) / T := by
        field_simp
      rw [e]
      exact div_le_div_of_nonneg_right (by norm_num at hGsq ⊢; linarith) hT0.le
    have hq : 137.875 / T < 7.88 / ℓ := by
      rw [div_lt_div_iff₀ hT0 hl0]
      norm_num at hlt ⊢
      linarith
    have hq2 : 7.88 / ℓ ≤ Real.pi * (2.51 / ℓ) := by
      have e : Real.pi * (2.51 / ℓ) = Real.pi * 2.51 / ℓ := by ring
      rw [e]
      exact div_le_div_of_nonneg_right (by norm_num at hpi1 ⊢; linarith) hl0.le
    have hm := mul_le_mul_of_nonneg_left hEL hpi.le
    rw [← hG4] at hm
    have e : Real.pi * (0.112 + 0.278 / ℓ + 2.51 / ℓ)
        = Real.pi * (0.112 + 0.278 / ℓ) + Real.pi * (2.51 / ℓ) := by ring
    rw [e] at hm
    linarith

/-! ## 3. The increment of `ϑ` -/

/-- A primitive of the lower bound on `ϑ'`. -/
noncomputable def thetaMin (t : ℝ) : ℝ := (t * Real.log (t / (2 * Real.pi)) - t) / 2 + 7 / 4 / t

lemma hasDeriv_thetaMin {t : ℝ} (ht : 0 < t) :
    HasDerivAt thetaMin (Real.log (t / (2 * Real.pi)) / 2 - 7 / 4 / t ^ 2) t := by
  have hpi := Real.pi_pos
  have hl : HasDerivAt (fun t : ℝ => Real.log (t / (2 * Real.pi)))
      (1 / (2 * Real.pi) / (t / (2 * Real.pi))) t :=
    ((hasDerivAt_id' t).div_const (2 * Real.pi)).log (by positivity)
  have hm := (hasDerivAt_id' t).fun_mul hl
  have hi : HasDerivAt (fun t : ℝ => (7 / 4 : ℝ) / t) ((0 * t - 7 / 4 * 1) / t ^ 2) t :=
    (hasDerivAt_const t (7 / 4 : ℝ)).fun_div (hasDerivAt_id' t) ht.ne'
  have := ((hm.fun_sub (hasDerivAt_id' t)).div_const 2).fun_add hi
  refine this.congr_deriv ?_
  field_simp
  ring

/-- `ϑ` grows at least as fast as `thetaMin`. -/
lemma thetaMin_le {ϑ : ℝ → ℝ}
    (hϑ : ∀ t, 28 ≤ t → HasDerivAt ϑ (binetG (t / 2) / 2 - Real.log Real.pi / 2) t)
    {T G : ℝ} (hT : 28 ≤ T) (hG : 0 ≤ G) :
    thetaMin (T + G) - thetaMin T ≤ ϑ (T + G) - ϑ T := by
  have hpi := Real.pi_pos
  have hd : ∀ t ∈ Set.Icc T (T + G), HasDerivAt (fun t => ϑ t - thetaMin t)
      (binetG (t / 2) / 2 - Real.log Real.pi / 2
        - (Real.log (t / (2 * Real.pi)) / 2 - 7 / 4 / t ^ 2)) t := fun t ht =>
    (hϑ t (hT.trans ht.1)).fun_sub (hasDeriv_thetaMin (by linarith [ht.1]))
  have hm : MonotoneOn (fun t => ϑ t - thetaMin t) (Set.Icc T (T + G)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt) fun t ht => ?_
    have ht' := interior_subset ht
    rw [(hd t ht').deriv]
    have ht28 : 28 ≤ t := hT.trans ht'.1
    have ht0 : 0 < t := by linarith
    have hb := binetG_lower_fine (y := t / 2) (by linarith)
    have e1 : Real.log (t / (2 * Real.pi)) = Real.log (t / 2) - Real.log Real.pi := by
      rw [← div_div, Real.log_div (by positivity) hpi.ne']
    have e2 : 7 / 8 / (t / 2) ^ 2 = 7 / 2 / t ^ 2 := by
      field_simp
      ring
    have e3 : 7 / 4 / t ^ 2 = (7 / 2 / t ^ 2) / 2 := by ring
    rw [e1, e3]
    rw [e2] at hb
    linarith
  have h := hm (Set.left_mem_Icc.mpr (by linarith)) (Set.right_mem_Icc.mpr (by linarith))
    (by linarith : T ≤ T + G)
  simp only at h
  linarith

/-- The increment of `thetaMin`, with `log(1 + x) ≥ 2x/(x + 2)`. -/
lemma thetaMin_diff {T G : ℝ} (hT : 0 < T) (hG : 0 < G) :
    G * Real.log (T / (2 * Real.pi)) / 2 + 1 / 2 * (G ^ 2 / (G + 2 * T)) - 7 / 4 * G / T ^ 2
      ≤ thetaMin (T + G) - thetaMin T := by
  have hpi := Real.pi_pos
  set L := Real.log (T / (2 * Real.pi)) with hL
  have hx : 0 ≤ G / T := by positivity
  set r := Real.log (1 + G / T) with hr
  have e1 : Real.log ((T + G) / (2 * Real.pi)) = L + r := by
    have : (T + G) / (2 * Real.pi) = T / (2 * Real.pi) * (1 + G / T) := by field_simp
    rw [this, Real.log_mul (by positivity) (by positivity)]
  have hr2 : 2 * (G / T) / (G / T + 2) ≤ r := Real.le_log_one_add_of_nonneg hx
  have e2 : 2 * (G / T) / (G / T + 2) = 2 * G / (G + 2 * T) := by
    field_simp
  rw [e2] at hr2
  have hQ : (T + G) * (2 * G / (G + 2 * T)) - G = G ^ 2 / (G + 2 * T) := by
    field_simp
    ring
  have hm := mul_le_mul_of_nonneg_left hr2 (show 0 ≤ T + G by positivity)
  have hinv : 7 / 4 / (T + G) - 7 / 4 / T + 7 / 4 * G / T ^ 2 = 7 / 4 * G ^ 2 / (T ^ 2 * (T + G)) := by
    field_simp
    ring
  have hinv0 : 0 ≤ 7 / 4 * G ^ 2 / (T ^ 2 * (T + G)) := by positivity
  unfold thetaMin
  rw [e1]
  nlinarith

/-- **The gap lemma, from `ϑ'` alone.** -/
theorem theta_increment_core {ϑ : ℝ → ℝ}
    (hϑ : ∀ t, 28 ≤ t → HasDerivAt ϑ (binetG (t / 2) / 2 - Real.log Real.pi / 2) t)
    {T : ℝ} (hT : 28 ≤ T) :
    Real.pi * (trudE T + trudE (T + trudG T)) < ϑ (T + trudG T) - ϑ T := by
  have hpi := Real.pi_pos
  have hT0 : 0 < T := by linarith
  have hl0 : 0 < Real.log T := by linarith [log_ge_three hT]
  have hG0 : 0 < trudG T := trudG_pos (lt_of_lt_of_le two_pi_lt hT)
  have hL0 : 0 < Real.log (T / (2 * Real.pi)) :=
    Real.log_pos ((one_lt_div (by positivity)).mpr (lt_of_lt_of_le two_pi_lt hT))
  have hGL : trudG T * Real.log (T / (2 * Real.pi)) = 4 * Real.pi * trudE T := by
    unfold trudG
    exact div_mul_cancel₀ _ hL0.ne'
  have h1 := thetaMin_le hϑ hT hG0.le
  have h2 := thetaMin_diff hT0 hG0
  have h3 := trudE_step hT hG0.le
  have h4 := key_V hT
  set G := trudG T with hG
  have hq : 0 < G / T := by positivity
  have h5 := mul_lt_mul_of_pos_left h4 hq
  have e1 : G / T * (1 / 2 * G * T / (G + 2 * T)) = 1 / 2 * (G ^ 2 / (G + 2 * T)) := by
    field_simp
  have e2 : G / T * (Real.pi * (0.112 + 0.278 / Real.log T) + 7 / 4 / T)
      = Real.pi * (0.112 * (G / T) + 0.278 * (G / T / Real.log T)) + 7 / 4 * G / T ^ 2 := by
    ring
  rw [e1, e2] at h5
  have h6 := mul_le_mul_of_nonneg_left h3 hpi.le
  rw [hGL] at h2
  nlinarith

/-- **`ThetaIncrement` is a theorem, at every height.** -/
theorem thetaIncrement_of_deriv {ϑ : ℝ → ℝ}
    (hϑ : ∀ t, 28 ≤ t → HasDerivAt ϑ (binetG (t / 2) / 2 - Real.log Real.pi / 2) t) (H : ℝ) :
    ThetaIncrement ϑ trudE trudG 28 H :=
  ⟨fun _ hT _ => theta_increment_core hϑ hT⟩

/-- The Riemann–Siegel `ϑ`: `ϑ(0) = 0`, `ϑ'(t) = ½ Re ψ(¼ + it/2) − ½ log π`. -/
noncomputable def rsTheta (T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, (binetG (t / 2) / 2 - Real.log Real.pi / 2)

lemma rsTheta_hasDeriv (t : ℝ) :
    HasDerivAt rsTheta (binetG (t / 2) / 2 - Real.log Real.pi / 2) t := by
  have hc : Continuous fun t : ℝ => binetG (t / 2) / 2 - Real.log Real.pi / 2 :=
    (continuous_gr.div_const 2).sub continuous_const
  exact (hc.integral_hasStrictDerivAt 0 t).hasDerivAt

/-- `ThetaIncrement` for the Riemann–Siegel `ϑ`, no hypothesis. -/
theorem thetaIncrement_rs (H : ℝ) : ThetaIncrement rsTheta trudE trudG 28 H :=
  thetaIncrement_of_deriv (fun t _ => rsTheta_hasDeriv t) H

variable {ι : Type*}

/-- `Λ_R ≤ S_W`, `BinetBound` and `ThetaIncrement` removed; `t_G = 28`. -/
theorem lambdaR_le_S_W_noTheta (Z : Spectrum ι) (hEF : ExplicitFormula Z)
    {H S κ γ₁ d₁ G₁ μs : ℝ} (hH : 2 * Real.pi ≤ H)
    (hPT : PlattTrudgian Z H) (hC : TrudgianWindowCount Z nuTrudgian H)
    (hTS : TrudgianS Z rsTheta trudE 28)
    (hGt : trudG 28 / 2 ≤ γ₁) (hlow : LowZeros Z H γ₁ (28 + trudG 28 / 2))
    (hstart : 28 ≤ H - d₁ - G₁ - 1) (hG₁ : trudG (H - d₁ - G₁ - 1) ≤ G₁)
    (hS : 0 < S) (hγ₁ : 0 ≤ γ₁) (hd₁0 : 0 ≤ d₁) (hμs0 : 0 ≤ μs)
    (hd₁ : thmQV_R nuTrudgian H d₁ γ₁ S < 1)
    (hμs : thmQV_R nuTrudgian H μs (thmQV_Dmu G₁ μs) S < 1)
    (hκ : 1 ≤ κ) (hdom : 2 ≤ (H - μs) - κ * S)
    (hbr : 0 < bracket S κ (H - μs) - 2 * primeB S) : LambdaR Z.γ ≤ S :=
  EmergenceLink.lambdaR_le_S_W' Z hEF hH hPT hC hTS (thetaIncrement_rs H) two_pi_lt hGt hlow hstart
    hG₁ hS hγ₁ hd₁0 hμs0 hd₁ hμs hκ hdom hbr

end Topimatic.ThetaGap

