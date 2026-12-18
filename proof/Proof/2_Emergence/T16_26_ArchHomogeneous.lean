/- Principal attachment: T16; location: Proof.
Used by the 33 anchors: none (outside the closure of the 33 anchors).
Role: support of T16, attached to its link of the schema path; not a proved step of the path. -/
import Proof.«2_Emergence».T16_19_ArchSecond
import Proof.«5_The_P_cycle».«51_Barrier_for_upper_bounds».T04_01_PropositionN

/-! Homogeneous first and second differences of the archimedean term: the bound is proportional
to `t` (resp. `h²`), including outside the window `|v| < κS`, thanks to two global bounds on
`Re ψ(¼ + iy)`, valid for all reals:
  `|G(y₂) − G(y₁)| ≤ 20 |y₂ − y₁|`  and  `|G(y+δ) + G(y−δ) − 2G(y)| ≤ 408 δ²`.
(`ClauseC.V` carries a tail term that does not vanish with `h`, so it
cannot feed the smooth-form lemma when the centres merge.) -/

open Topimatic MeasureTheory Filter Topology Topimatic.ClauseC

noncomputable section

namespace Topimatic.ArchHomogeneous

/-! ## Global bounds, term by term -/

/-- First difference of a term `u/(u² + y²)`, with no condition on `y`. -/
lemma term_diff_global {u : ℝ} (hu : 0 < u) (y₁ y₂ : ℝ) :
    |u / (u ^ 2 + y₁ ^ 2) - u / (u ^ 2 + y₂ ^ 2)| ≤ |y₂ - y₁| * (1 / u ^ 2) := by
  have hA1 : 0 < u ^ 2 + y₁ ^ 2 := by positivity
  have hA2 : 0 < u ^ 2 + y₂ ^ 2 := by positivity
  have e : u / (u ^ 2 + y₁ ^ 2) - u / (u ^ 2 + y₂ ^ 2)
      = (y₂ - y₁) * (u * (y₂ + y₁) / ((u ^ 2 + y₁ ^ 2) * (u ^ 2 + y₂ ^ 2))) := by
    field_simp
    ring
  rw [e, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [abs_div, abs_of_pos (mul_pos hA1 hA2), div_le_div_iff₀ (mul_pos hA1 hA2) (by positivity),
    one_mul, abs_mul, abs_of_pos hu]
  have h1 : |y₂ + y₁| ≤ |y₂| + |y₁| := abs_add_le _ _
  have hy1 : 2 * (u * |y₁|) ≤ u ^ 2 + y₁ ^ 2 := by nlinarith [sq_nonneg (u - |y₁|), sq_abs y₁]
  have hy2 : 2 * (u * |y₂|) ≤ u ^ 2 + y₂ ^ 2 := by nlinarith [sq_nonneg (u - |y₂|), sq_abs y₂]
  have hu2 : u ^ 2 ≤ u ^ 2 + y₁ ^ 2 := by nlinarith [sq_nonneg y₁]
  have hu2' : u ^ 2 ≤ u ^ 2 + y₂ ^ 2 := by nlinarith [sq_nonneg y₂]
  have hu0 : 0 ≤ u ^ 2 := sq_nonneg u
  have a1 : u * |y₁| * u ^ 2 ≤ (u ^ 2 + y₁ ^ 2) / 2 * (u ^ 2 + y₂ ^ 2) :=
    mul_le_mul (by linarith) hu2' hu0 (by positivity)
  have a2 : u * |y₂| * u ^ 2 ≤ (u ^ 2 + y₂ ^ 2) / 2 * (u ^ 2 + y₁ ^ 2) :=
    mul_le_mul (by linarith) hu2 hu0 (by positivity)
  have a3 : u * |y₂ + y₁| * u ^ 2 ≤ u * (|y₂| + |y₁|) * u ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hu.le) hu0
  nlinarith

/-- Second difference of a term, with no condition on `y`. -/
lemma term_second_global {u : ℝ} (hu : 0 < u) (y δ : ℝ) :
    |u / (u ^ 2 + (y + δ) ^ 2) + u / (u ^ 2 + (y - δ) ^ 2) - 2 * (u / (u ^ 2 + y ^ 2))|
      ≤ 6 * δ ^ 2 * (1 / u ^ 3) := by
  set P : ℝ := u ^ 2 + (y + δ) ^ 2 with hPdef
  set M : ℝ := u ^ 2 + (y - δ) ^ 2 with hMdef
  set A : ℝ := u ^ 2 + y ^ 2 with hAdef
  have hP : 0 < P := by positivity
  have hM : 0 < M := by positivity
  have hA : 0 < A := by positivity
  rw [ArchSecond.term_second_diff_eq hu]
  -- u² (u² + y² + δ²) ≤ P M
  have hPM : u ^ 2 * (u ^ 2 + y ^ 2 + δ ^ 2) ≤ P * M := by
    have e : P * M - u ^ 2 * (u ^ 2 + y ^ 2 + δ ^ 2)
        = u ^ 2 * (y ^ 2 + δ ^ 2) + (y ^ 2 - δ ^ 2) ^ 2 := by
      rw [hPdef, hMdef]; ring
    have : 0 ≤ u ^ 2 * (y ^ 2 + δ ^ 2) + (y ^ 2 - δ ^ 2) ^ 2 := by positivity
    linarith
  have hnum : |3 * y ^ 2 - u ^ 2 - δ ^ 2| ≤ 3 * (u ^ 2 + y ^ 2 + δ ^ 2) := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg u, sq_nonneg δ, sq_nonneg y]
  have hu2A : u ^ 2 ≤ A := by rw [hAdef]; nlinarith [sq_nonneg y]
  have hc : 0 ≤ 2 * u * δ ^ 2 / (P * M) := by positivity
  rw [abs_mul, abs_of_nonneg hc, abs_div, abs_of_pos hA]
  rw [div_mul_div_comm, div_le_iff₀ (by positivity)]
  have hu3 : (0 : ℝ) < u ^ 3 := by positivity
  have e : 6 * δ ^ 2 * (1 / u ^ 3) * (P * M * A) = 6 * δ ^ 2 * (P * M * A) / u ^ 3 := by ring
  rw [e, le_div_iff₀ hu3]
  have b1 : u ^ 2 * (u ^ 2 + y ^ 2 + δ ^ 2) * u ^ 2 ≤ P * M * A :=
    mul_le_mul hPM hu2A (sq_nonneg u) (by positivity)
  have hk : 0 ≤ 2 * u * δ ^ 2 := by positivity
  calc 2 * u * δ ^ 2 * |3 * y ^ 2 - u ^ 2 - δ ^ 2| * u ^ 3
      ≤ 2 * u * δ ^ 2 * (3 * (u ^ 2 + y ^ 2 + δ ^ 2)) * u ^ 3 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnum hk) hu3.le
    _ = 6 * δ ^ 2 * (u ^ 2 * (u ^ 2 + y ^ 2 + δ ^ 2) * u ^ 2) := by ring
    _ ≤ 6 * δ ^ 2 * (P * M * A) := mul_le_mul_of_nonneg_left b1 (by positivity)

/-! ## The two sums `Σ 1/u_j²` and `Σ 1/u_j³` -/

lemma au_step (j : ℕ) : au (j + 1) = au j + 1 := by unfold au; push_cast; ring

lemma inv_sq_step (n : ℕ) : 1 / au (n + 1) ^ 2 ≤ 1 / au n - 1 / au (n + 1) := by
  have h0 := au_pos n
  rw [au_step]
  rw [div_sub_div _ _ h0.ne' (by positivity : au n + 1 ≠ 0),
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

lemma sum_inv_sq (n : ℕ) : ∑ j ∈ Finset.range (n + 1), 1 / au j ^ 2 ≤ 20 - 1 / au n := by
  induction n with
  | zero => simp [au]; norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ]
    linarith [inv_sq_step n]

lemma sum_inv_cube (n : ℕ) : ∑ j ∈ Finset.range (n + 1), 1 / au j ^ 3 ≤ 68 - 1 / au n := by
  induction n with
  | zero => simp [au]; norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h1 : (1 : ℝ) ≤ au (n + 1) := by rw [au_step]; linarith [au_pos n]
    have hc : 1 / au (n + 1) ^ 3 ≤ 1 / au (n + 1) ^ 2 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ h1 (by norm_num))
    linarith [inv_sq_step n]

/-! ## Global bounds on `Re ψ(¼ + iy)` -/

/-- `Re ψ(¼ + iy)` is Lipschitz on the whole line. -/
theorem binetG_lipschitz (y₁ y₂ : ℝ) : |binetG y₂ - binetG y₁| ≤ 20 * |y₂ - y₁| := by
  have hlim := ((tendsto_binetG y₂).sub (tendsto_binetG y₁)).congr (fun n => by
    show _ = ∑ j ∈ Finset.range (n + 1), (au j / (au j ^ 2 + y₁ ^ 2) - au j / (au j ^ 2 + y₂ ^ 2))
    rw [Finset.sum_sub_distrib]; ring)
  refine le_of_tendsto' hlim.abs fun n => ?_
  calc |∑ j ∈ Finset.range (n + 1), (au j / (au j ^ 2 + y₁ ^ 2) - au j / (au j ^ 2 + y₂ ^ 2))|
      ≤ ∑ j ∈ Finset.range (n + 1), |au j / (au j ^ 2 + y₁ ^ 2) - au j / (au j ^ 2 + y₂ ^ 2)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range (n + 1), |y₂ - y₁| * (1 / au j ^ 2) :=
        Finset.sum_le_sum fun j _ => term_diff_global (au_pos j) y₁ y₂
    _ = |y₂ - y₁| * ∑ j ∈ Finset.range (n + 1), 1 / au j ^ 2 := by rw [Finset.mul_sum]
    _ ≤ |y₂ - y₁| * 20 := by
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have : 0 ≤ 1 / au n := by have := au_pos n; positivity
        linarith [sum_inv_sq n]
    _ = 20 * |y₂ - y₁| := by ring

/-- The second difference of `Re ψ(¼ + iy)`, on the whole line. -/
theorem binetG_second_global (y δ : ℝ) :
    |binetG (y + δ) + binetG (y - δ) - 2 * binetG y| ≤ 408 * δ ^ 2 := by
  have hlim := (((tendsto_binetG (y + δ)).add (tendsto_binetG (y - δ))).sub
    ((tendsto_binetG y).const_mul 2)).congr (fun n => by
    show _ = -∑ j ∈ Finset.range (n + 1),
      (au j / (au j ^ 2 + (y + δ) ^ 2) + au j / (au j ^ 2 + (y - δ) ^ 2)
        - 2 * (au j / (au j ^ 2 + y ^ 2)))
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring)
  refine le_of_tendsto' hlim.abs fun n => ?_
  rw [abs_neg]
  calc |∑ j ∈ Finset.range (n + 1),
        (au j / (au j ^ 2 + (y + δ) ^ 2) + au j / (au j ^ 2 + (y - δ) ^ 2)
          - 2 * (au j / (au j ^ 2 + y ^ 2)))|
      ≤ ∑ j ∈ Finset.range (n + 1),
        |au j / (au j ^ 2 + (y + δ) ^ 2) + au j / (au j ^ 2 + (y - δ) ^ 2)
          - 2 * (au j / (au j ^ 2 + y ^ 2))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range (n + 1), 6 * δ ^ 2 * (1 / au j ^ 3) :=
        Finset.sum_le_sum fun j _ => term_second_global (au_pos j) y δ
    _ = 6 * δ ^ 2 * ∑ j ∈ Finset.range (n + 1), 1 / au j ^ 3 := by rw [Finset.mul_sum]
    _ ≤ 6 * δ ^ 2 * 68 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have : 0 ≤ 1 / au n := by have := au_pos n; positivity
        linarith [sum_inv_cube n]
    _ = 408 * δ ^ 2 := by ring

/-- `Re ψ(¼ + iy)` increases with `|y|`. -/
theorem binetG_mono_sq {y₁ y₂ : ℝ} (h : y₁ ^ 2 ≤ y₂ ^ 2) : binetG y₁ ≤ binetG y₂ := by
  have hlim := ((tendsto_binetG y₂).sub (tendsto_binetG y₁)).congr (fun n => by
    show _ = ∑ j ∈ Finset.range (n + 1), (au j / (au j ^ 2 + y₁ ^ 2) - au j / (au j ^ 2 + y₂ ^ 2))
    rw [Finset.sum_sub_distrib]; ring)
  have : 0 ≤ binetG y₂ - binetG y₁ := by
    refine ge_of_tendsto' hlim fun n => Finset.sum_nonneg fun j _ => ?_
    have hu := au_pos j
    have : au j / (au j ^ 2 + y₂ ^ 2) ≤ au j / (au j ^ 2 + y₁ ^ 2) := by
      apply div_le_div_of_nonneg_left hu.le (by positivity)
      linarith
    linarith
  linarith

/-! ## Two integration lemmas against the Gaussian -/

/-- A function bounded by `A` inside the window and by `A + B` outside integrates to at most
`S√π (A + B erfc κ)`. -/
lemma abs_integral_ew_le {S κ : ℝ} (hS : 0 < S) (hκ : 0 < κ) {F : ℝ → ℝ}
    (hF : Integrable (fun v => ew S v * F v)) {A B : ℝ}
    (hpt : ∀ v, |F v| ≤ A + Set.indicator {v : ℝ | κ * S ≤ |v|} (fun _ => B) v) :
    |∫ v, ew S v * F v| ≤ S * Real.sqrt Real.pi * (A + B * erfcR κ) := by
  have hmeas : MeasurableSet {v : ℝ | κ * S ≤ |v|} :=
    measurableSet_le measurable_const (by fun_prop)
  have iE := integrable_ew hS
  have a1 : Integrable (fun v => A * ew S v) := iE.const_mul A
  have a2 : Integrable (fun v => B * Set.indicator {v : ℝ | κ * S ≤ |v|} (ew S) v) :=
    (iE.indicator hmeas).const_mul B
  have hpt' : ∀ v, |ew S v * F v|
      ≤ A * ew S v + B * Set.indicator {v : ℝ | κ * S ≤ |v|} (ew S) v := by
    intro v
    rw [abs_mul, abs_of_pos (ew_pos S v)]
    have := mul_le_mul_of_nonneg_left (hpt v) (ew_pos S v).le
    refine this.trans (le_of_eq ?_)
    by_cases hv : κ * S ≤ |v|
    · simp only [Set.indicator_of_mem (show v ∈ {v : ℝ | κ * S ≤ |v|} from hv)]
      ring
    · simp only [Set.indicator_of_notMem (show v ∉ {v : ℝ | κ * S ≤ |v|} from hv)]
      ring
  calc |∫ v, ew S v * F v| ≤ ∫ v, |ew S v * F v| := abs_integral_le_integral_abs
    _ ≤ ∫ v, (A * ew S v + B * Set.indicator {v : ℝ | κ * S ≤ |v|} (ew S) v) :=
        integral_mono hF.abs (a1.add a2) hpt'
    _ = S * Real.sqrt Real.pi * (A + B * erfcR κ) := by
        rw [integral_add a1 a2, integral_const_mul, integral_const_mul, integral_ew hS,
          integral_tail hS hκ]
        ring

/-- A function that is nonnegative inside the window and bounded below by `−B|v|` outside. -/
lemma integral_ew_ge {S κ : ℝ} (hS : 0 < S) (hκ : 0 < κ) {F : ℝ → ℝ}
    (hF : Integrable (fun v => ew S v * F v)) {B : ℝ}
    (hpt : ∀ v, -(Set.indicator {v : ℝ | κ * S ≤ |v|} (fun v => B * |v|) v) ≤ F v) :
    -(B * (S ^ 2 * Real.exp (-κ ^ 2))) ≤ ∫ v, ew S v * F v := by
  have hmeas : MeasurableSet {v : ℝ | κ * S ≤ |v|} :=
    measurableSet_le measurable_const (by fun_prop)
  have iM := integrable_mom hS
  have a : Integrable (fun v => -(B * Set.indicator {v : ℝ | κ * S ≤ |v|}
      (fun v => |v| * ew S v) v)) := ((iM.indicator hmeas).const_mul B).neg
  have hpt' : ∀ v, -(B * Set.indicator {v : ℝ | κ * S ≤ |v|} (fun v => |v| * ew S v) v)
      ≤ ew S v * F v := by
    intro v
    have := mul_le_mul_of_nonneg_left (hpt v) (ew_pos S v).le
    refine le_trans (le_of_eq ?_) this
    by_cases hv : κ * S ≤ |v|
    · simp only [Set.indicator_of_mem (show v ∈ {v : ℝ | κ * S ≤ |v|} from hv)]
      ring
    · simp only [Set.indicator_of_notMem (show v ∉ {v : ℝ | κ * S ≤ |v|} from hv)]
      ring
  calc -(B * (S ^ 2 * Real.exp (-κ ^ 2)))
      = ∫ v, -(B * Set.indicator {v : ℝ | κ * S ≤ |v|} (fun v => |v| * ew S v) v) := by
        rw [integral_neg, integral_const_mul, integral_tail_mom hS hκ]
    _ ≤ ∫ v, ew S v * F v := integral_mono a hF hpt'

/-! ## The three homogeneous bounds on the archimedean term -/

/-- The archimedean slope per unit of `t`: window part, then tail part. -/
def L1 (x e : ℝ) : ℝ := 2 / x * (1 + 3 * Real.sqrt 3 / (4 * x)) + 20 * e

/-- The archimedean curvature per unit of `h²`: window part, then tail part. -/
def L2 (x e : ℝ) : ℝ := 3 / (2 * x) * (2 / x + 3 * Real.sqrt 3 / (2 * x ^ 2)) + 102 * e

lemma half_pi_scale {S : ℝ} (X : ℝ) :
    1 / (2 * Real.pi) * (S * Real.sqrt Real.pi * X) = S / (2 * Real.sqrt Real.pi) * X := by
  have hsp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hpi2 : Real.pi = Real.sqrt Real.pi ^ 2 := (Real.sq_sqrt Real.pi_pos.le).symm
  rw [show (2 * Real.pi) = 2 * Real.sqrt Real.pi ^ 2 by rw [← hpi2]]
  field_simp

/-- **First difference of the archimedean term, homogeneous in `t`.** -/
theorem arch_first_hom {S t c κ : ℝ}
    (hS : 0 < S) (ht : 0 < t) (hκ : 0 < κ) (hx : 0 < c - t - κ * S) :
    |archTerm S (c + t) - archTerm S (c - t)|
      ≤ S / (2 * Real.sqrt Real.pi) * (t * L1 (c - t - κ * S) (erfcR κ)) := by
  have i1 := integrable_ew_shift hS (c + t)
  have i2 := integrable_ew_shift hS (c - t)
  have hfun : (fun v => ew S v * (binetG ((v + (c + t)) / 2) - binetG ((v + (c - t)) / 2)))
      = fun v => ew S v * binetG ((v + (c + t)) / 2) - ew S v * binetG ((v + (c - t)) / 2) := by
    funext v; ring
  have iF : Integrable
      (fun v => ew S v * (binetG ((v + (c + t)) / 2) - binetG ((v + (c - t)) / 2))) := by
    rw [hfun]; exact i1.sub i2
  have e0 : archTerm S (c + t) - archTerm S (c - t) = 1 / (2 * Real.pi)
      * ∫ v, ew S v * (binetG ((v + (c + t)) / 2) - binetG ((v + (c - t)) / 2)) := by
    rw [archTerm_shift, archTerm_shift, hfun, integral_sub i1 i2]; ring
  set A : ℝ := t * (2 / (c - t - κ * S) * (1 + 3 * Real.sqrt 3 / (4 * (c - t - κ * S)))) with hA
  have hA0 : 0 ≤ A := by positivity
  have hpt : ∀ v, |binetG ((v + (c + t)) / 2) - binetG ((v + (c - t)) / 2)|
      ≤ A + Set.indicator {v : ℝ | κ * S ≤ |v|} (fun _ => 20 * t) v := by
    intro v
    by_cases hv : κ * S ≤ |v|
    · rw [Set.indicator_of_mem (show v ∈ {v : ℝ | κ * S ≤ |v|} from hv)]
      have h := binetG_lipschitz ((v + (c - t)) / 2) ((v + (c + t)) / 2)
      rw [show (v + (c + t)) / 2 - (v + (c - t)) / 2 = t by ring, abs_of_pos ht] at h
      linarith
    · rw [Set.indicator_of_notMem (show v ∉ {v : ℝ | κ * S ≤ |v|} from hv), add_zero]
      have h := pointwise_variation hS ht hκ hx v
      rw [Set.indicator_of_notMem (show v ∉ {v : ℝ | κ * S ≤ |v|} from hv),
        Set.indicator_of_notMem (show v ∉ {v : ℝ | κ * S ≤ |v|} from hv), add_zero, add_zero] at h
      refine h.trans (le_of_eq ?_)
      rw [hA]; ring
  have hint := abs_integral_ew_le hS hκ iF hpt
  rw [e0, abs_mul, abs_of_pos (show 0 < 1 / (2 * Real.pi) by positivity)]
  have hfin := mul_le_mul_of_nonneg_left hint (show 0 ≤ 1 / (2 * Real.pi) by positivity)
  refine hfin.trans (le_of_eq ?_)
  rw [half_pi_scale]
  unfold L1
  rw [hA]; ring

/-- **Second difference of the archimedean term, homogeneous in `h²`.** -/
theorem arch_second_hom {S h c κ : ℝ}
    (hS : 0 < S) (hh : 0 < h) (hκ : 0 < κ) (hx : 0 < c - h - κ * S) :
    |archTerm S (c + h) + archTerm S (c - h) - 2 * archTerm S c|
      ≤ S / (2 * Real.sqrt Real.pi) * (h ^ 2 * L2 (c - h - κ * S) (erfcR κ)) := by
  have i1 := integrable_ew_shift hS (c + h)
  have i2 := integrable_ew_shift hS (c - h)
  have i3 := integrable_ew_shift hS c
  have i12 : Integrable (fun v => ew S v * binetG ((v + (c + h)) / 2)
      + ew S v * binetG ((v + (c - h)) / 2)) := i1.add i2
  have i3' : Integrable (fun v => 2 * (ew S v * binetG ((v + c) / 2))) := i3.const_mul 2
  have hfun : (fun v => ew S v * (binetG ((v + (c + h)) / 2) + binetG ((v + (c - h)) / 2)
        - 2 * binetG ((v + c) / 2)))
      = fun v => ew S v * binetG ((v + (c + h)) / 2) + ew S v * binetG ((v + (c - h)) / 2)
        - 2 * (ew S v * binetG ((v + c) / 2)) := by
    funext v; ring
  have iF : Integrable (fun v => ew S v * (binetG ((v + (c + h)) / 2)
      + binetG ((v + (c - h)) / 2) - 2 * binetG ((v + c) / 2))) := by
    rw [hfun]; exact i12.sub i3'
  have e0 : archTerm S (c + h) + archTerm S (c - h) - 2 * archTerm S c = 1 / (2 * Real.pi)
      * ∫ v, ew S v * (binetG ((v + (c + h)) / 2) + binetG ((v + (c - h)) / 2)
        - 2 * binetG ((v + c) / 2)) := by
    rw [archTerm_shift, archTerm_shift, archTerm_shift, hfun, integral_sub i12 i3',
      integral_add i1 i2, integral_const_mul]
    ring
  set A : ℝ := h ^ 2 * (3 / (2 * (c - h - κ * S))
      * (2 / (c - h - κ * S) + 3 * Real.sqrt 3 / (2 * (c - h - κ * S) ^ 2))) with hA
  have hA0 : 0 ≤ A := by positivity
  have hpt : ∀ v, |binetG ((v + (c + h)) / 2) + binetG ((v + (c - h)) / 2)
        - 2 * binetG ((v + c) / 2)|
      ≤ A + Set.indicator {v : ℝ | κ * S ≤ |v|} (fun _ => 102 * h ^ 2) v := by
    intro v
    by_cases hv : κ * S ≤ |v|
    · rw [Set.indicator_of_mem (show v ∈ {v : ℝ | κ * S ≤ |v|} from hv)]
      have hg := binetG_second_global ((v + c) / 2) (h / 2)
      rw [show (v + c) / 2 + h / 2 = (v + (c + h)) / 2 by ring,
        show (v + c) / 2 - h / 2 = (v + (c - h)) / 2 by ring] at hg
      have e : 408 * (h / 2) ^ 2 = 102 * h ^ 2 := by ring
      linarith
    · rw [Set.indicator_of_notMem (show v ∉ {v : ℝ | κ * S ≤ |v|} from hv), add_zero]
      have hp := ArchSecond.pointwise_second hS hh hκ hx v
      rw [Set.indicator_of_notMem (show v ∉ {v : ℝ | κ * S ≤ |v|} from hv),
        Set.indicator_of_notMem (show v ∉ {v : ℝ | κ * S ≤ |v|} from hv), add_zero, add_zero] at hp
      refine hp.trans (le_of_eq ?_)
      rw [hA]; ring
  have hint := abs_integral_ew_le hS hκ iF hpt
  rw [e0, abs_mul, abs_of_pos (show 0 < 1 / (2 * Real.pi) by positivity)]
  have hfin := mul_le_mul_of_nonneg_left hint (show 0 ≤ 1 / (2 * Real.pi) by positivity)
  refine hfin.trans (le_of_eq ?_)
  rw [half_pi_scale]
  unfold L2
  rw [hA]; ring

/-- **The archimedean term does not come back down**: for `0 ≤ b ≤ a` with midpoint beyond the
window, `arch(a) − arch(b) ≥ −(5/π) S² e^{−κ²}`, independently of `a − b`. -/
theorem arch_mono_hom {S a b κ : ℝ} (hS : 0 < S) (hκ : 0 < κ) (hb : 0 ≤ b) (hab : b ≤ a)
    (hm : κ * S ≤ (a + b) / 2) :
    -(5 / Real.pi * (S ^ 2 * Real.exp (-κ ^ 2))) ≤ archTerm S a - archTerm S b := by
  have i1 := integrable_ew_shift hS a
  have i2 := integrable_ew_shift hS b
  have hfun : (fun v => ew S v * (binetG ((v + a) / 2) - binetG ((v + b) / 2)))
      = fun v => ew S v * binetG ((v + a) / 2) - ew S v * binetG ((v + b) / 2) := by
    funext v; ring
  have iF : Integrable (fun v => ew S v * (binetG ((v + a) / 2) - binetG ((v + b) / 2))) := by
    rw [hfun]; exact i1.sub i2
  have e0 : archTerm S a - archTerm S b = 1 / (2 * Real.pi)
      * ∫ v, ew S v * (binetG ((v + a) / 2) - binetG ((v + b) / 2)) := by
    rw [archTerm_shift, archTerm_shift, hfun, integral_sub i1 i2]; ring
  have hpt : ∀ v, -(Set.indicator {v : ℝ | κ * S ≤ |v|} (fun v => 10 * |v|) v)
      ≤ binetG ((v + a) / 2) - binetG ((v + b) / 2) := by
    intro v
    by_cases hsq : (v + b) ^ 2 ≤ (v + a) ^ 2
    · have hmono : binetG ((v + b) / 2) ≤ binetG ((v + a) / 2) :=
        binetG_mono_sq (by rw [div_pow, div_pow]; exact div_le_div_of_nonneg_right hsq (by norm_num))
      have hind : 0 ≤ Set.indicator {v : ℝ | κ * S ≤ |v|} (fun v => 10 * |v|) v :=
        Set.indicator_nonneg (fun v _ => by positivity) v
      linarith
    · push Not at hsq
      have hvm : 2 * v + (a + b) < 0 := by
        by_contra hcon
        push Not at hcon
        have : 0 ≤ (a - b) * (2 * v + (a + b)) := mul_nonneg (by linarith) hcon
        nlinarith
      have hv0 : v < 0 := by nlinarith [mul_nonneg hκ.le hS.le]
      have hv : κ * S ≤ |v| := by rw [abs_of_neg hv0]; linarith
      rw [Set.indicator_of_mem (show v ∈ {v : ℝ | κ * S ≤ |v|} from hv)]
      have h0 : binetG 0 ≤ binetG ((v + a) / 2) := binetG_mono_sq (by nlinarith [sq_nonneg ((v + a) / 2)])
      have hl := binetG_lipschitz 0 ((v + b) / 2)
      have hvb : v + b ≤ 0 := by linarith
      rw [sub_zero, abs_div, abs_two, abs_of_nonpos hvb] at hl
      have := (abs_le.mp hl).2
      rw [abs_of_neg hv0]
      linarith
  have hint := integral_ew_ge hS hκ iF hpt
  rw [e0]
  have hfin := mul_le_mul_of_nonneg_left hint (show 0 ≤ 1 / (2 * Real.pi) by positivity)
  refine le_trans (le_of_eq ?_) hfin
  have := Real.pi_pos
  field_simp
  ring

end Topimatic.ArchHomogeneous

