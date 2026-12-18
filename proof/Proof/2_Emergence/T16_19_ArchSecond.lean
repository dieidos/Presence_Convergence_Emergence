/- Principal attachment: T16; location: Proof.
Used by the 33 anchors: none (outside the closure of the 33 anchors).
Role: support of T16, attached to its link of the schema path; not a proved step of the path. -/
import Proof.«5_The_P_cycle».«54_Almost_all_centres».A04_01_AnalyticBounds

/-! The second difference of `Re ψ` on the line `¼ + iy`, then its transfer to the archimedean term,
following the pattern of `ClauseC.arch_variation`. -/

open Topimatic MeasureTheory Filter Topology Topimatic.ClauseC

noncomputable section

namespace Topimatic.ArchSecond

/-- Second difference of a series term `u/(u² + y²)`: closed form. -/
lemma term_second_diff_eq {u y δ : ℝ} (hu : 0 < u) :
    u / (u ^ 2 + (y + δ) ^ 2) + u / (u ^ 2 + (y - δ) ^ 2) - 2 * (u / (u ^ 2 + y ^ 2))
      = 2 * u * δ ^ 2 / ((u ^ 2 + (y + δ) ^ 2) * (u ^ 2 + (y - δ) ^ 2))
        * ((3 * y ^ 2 - u ^ 2 - δ ^ 2) / (u ^ 2 + y ^ 2)) := by
  have hP : u ^ 2 + (y + δ) ^ 2 ≠ 0 := by positivity
  have hM : u ^ 2 + (y - δ) ^ 2 ≠ 0 := by positivity
  have hA : u ^ 2 + y ^ 2 ≠ 0 := by positivity
  field_simp
  ring

/-- Second difference of a term: upper bound. -/
lemma term_second_diff_le {u y δ : ℝ} (hu : 0 < u) (hδ : 0 ≤ δ) (hy : δ < y) :
    |u / (u ^ 2 + (y + δ) ^ 2) + u / (u ^ 2 + (y - δ) ^ 2) - 2 * (u / (u ^ 2 + y ^ 2))|
      ≤ 3 * δ ^ 2 / (y - δ) * (2 * u * (y - δ) / (u ^ 2 + (y - δ) ^ 2) ^ 2) := by
  have hyd : 0 < y - δ := sub_pos.mpr hy
  have hy0 : 0 < y := lt_of_le_of_lt hδ hy
  set P : ℝ := u ^ 2 + (y + δ) ^ 2 with hPdef
  set M : ℝ := u ^ 2 + (y - δ) ^ 2 with hMdef
  set A : ℝ := u ^ 2 + y ^ 2 with hAdef
  have hP : 0 < P := by positivity
  have hM : 0 < M := by positivity
  have hA : 0 < A := by positivity
  have hMP : M ≤ P := by
    rw [hMdef, hPdef]
    nlinarith [mul_nonneg hδ hy0.le]
  rw [term_second_diff_eq hu]
  have hnum : |3 * y ^ 2 - u ^ 2 - δ ^ 2| ≤ 3 * A := by
    rw [hAdef]
    have hδy : δ ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hδ hy.le 2
    rw [abs_le]
    constructor
    · nlinarith [sq_nonneg u]
    · nlinarith [sq_nonneg u, sq_nonneg δ]
  have hNA : |(3 * y ^ 2 - u ^ 2 - δ ^ 2) / A| ≤ 3 := by
    rw [abs_div, abs_of_pos hA, div_le_iff₀ hA]
    exact hnum
  have hc : 0 ≤ 2 * u * δ ^ 2 / (P * M) := by positivity
  rw [abs_mul, abs_of_nonneg hc]
  have h1 : 2 * u * δ ^ 2 / (P * M) * |(3 * y ^ 2 - u ^ 2 - δ ^ 2) / A|
      ≤ 2 * u * δ ^ 2 / (P * M) * 3 := mul_le_mul_of_nonneg_left hNA hc
  have h2 : 2 * u * δ ^ 2 / (P * M) ≤ 2 * u * δ ^ 2 / (M * M) := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_right hMP hM.le
  have h3 : 3 * δ ^ 2 / (y - δ) * (2 * u * (y - δ) / M ^ 2) = 2 * u * δ ^ 2 / (M * M) * 3 := by
    field_simp
  rw [h3]
  linarith [mul_le_mul_of_nonneg_right h2 (by norm_num : (0 : ℝ) ≤ 3)]

/-- **The second difference of `Re ψ` on the line `¼ + iy`.** For `0 ≤ δ < y`:
`|Re ψ(¼ + i(y+δ)) + Re ψ(¼ + i(y−δ)) − 2 Re ψ(¼ + iy)| ≤ (3δ²/(y−δ)) (1/(y−δ) + (3√3/8)/(y−δ)²)`. -/
theorem digamma_second_difference {y δ : ℝ} (hδ : 0 ≤ δ) (hy : δ < y) :
    |binetG (y + δ) + binetG (y - δ) - 2 * binetG y|
      ≤ 3 * δ ^ 2 / (y - δ) * (1 / (y - δ) + 3 * Real.sqrt 3 / 8 / (y - δ) ^ 2) := by
  have hyd : 0 < y - δ := sub_pos.mpr hy
  have hlim := (((tendsto_binetG (y + δ)).add (tendsto_binetG (y - δ))).sub
    ((tendsto_binetG y).const_mul 2)).congr (fun n => by
    show _ = -∑ j ∈ Finset.range (n + 1),
      (au j / (au j ^ 2 + (y + δ) ^ 2) + au j / (au j ^ 2 + (y - δ) ^ 2)
        - 2 * (au j / (au j ^ 2 + y ^ 2)))
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring)
  refine le_of_tendsto' hlim.abs fun n => ?_
  rw [abs_neg]
  have hc : 0 ≤ 3 * δ ^ 2 / (y - δ) := by positivity
  calc |∑ j ∈ Finset.range (n + 1),
        (au j / (au j ^ 2 + (y + δ) ^ 2) + au j / (au j ^ 2 + (y - δ) ^ 2)
          - 2 * (au j / (au j ^ 2 + y ^ 2)))|
      ≤ ∑ j ∈ Finset.range (n + 1),
        |au j / (au j ^ 2 + (y + δ) ^ 2) + au j / (au j ^ 2 + (y - δ) ^ 2)
          - 2 * (au j / (au j ^ 2 + y ^ 2))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range (n + 1),
        3 * δ ^ 2 / (y - δ) * (2 * au j * (y - δ) / (au j ^ 2 + (y - δ) ^ 2) ^ 2) :=
        Finset.sum_le_sum fun j _ => term_second_diff_le (au_pos j) hδ hy
    _ = 3 * δ ^ 2 / (y - δ)
        * ∑ j ∈ Finset.range (n + 1), 2 * au j * (y - δ) / (au j ^ 2 + (y - δ) ^ 2) ^ 2 := by
        rw [Finset.mul_sum]
    _ ≤ 3 * δ ^ 2 / (y - δ) * (1 / (y - δ) + 3 * Real.sqrt 3 / 8 / (y - δ) ^ 2) :=
        mul_le_mul_of_nonneg_left (sum_bound hyd n) hc

/-! ## Transfer to the archimedean term -/


/-- The pointwise bound on the second difference, inside and outside the window. -/
lemma pointwise_second {S h c κ : ℝ}
    (hS : 0 < S) (hh : 0 < h) (hκ : 0 < κ) (hx : 0 < c - h - κ * S) (v : ℝ) :
    |binetG ((v + (c + h)) / 2) + binetG ((v + (c - h)) / 2) - 2 * binetG ((v + c) / 2)|
      ≤ 3 * h ^ 2 / (2 * (c - h - κ * S))
          * (2 / (c - h - κ * S) + 3 * Real.sqrt 3 / (2 * (c - h - κ * S) ^ 2))
        + Set.indicator {v : ℝ | κ * S ≤ |v|}
            (fun _ => 4 * (aPsi + 1 + Real.log (1 + (c + h) / 2))) v
        + Set.indicator {v : ℝ | κ * S ≤ |v|} (fun v => 4 / (2 + c + h) * |v|) v := by
  set x := c - h - κ * S with hxdef
  have hκS : 0 < κ * S := by positivity
  have hch : 0 < c - h := by linarith
  have hc : 0 < c + h := by linarith
  have hc0 : 0 < c := by linarith
  have hW : 0 ≤ 3 * h ^ 2 / (2 * x) * (2 / x + 3 * Real.sqrt 3 / (2 * x ^ 2)) := by positivity
  by_cases hv : κ * S ≤ |v|
  · rw [Set.indicator_of_mem (show v ∈ {v : ℝ | κ * S ≤ |v|} from hv),
      Set.indicator_of_mem (show v ∈ {v : ℝ | κ * S ≤ |v|} from hv)]
    have hlogb : ∀ b : ℝ, |b| ≤ c + h →
        |binetG ((v + b) / 2)| ≤ aPsi + 1 + Real.log (1 + (c + h) / 2) + 1 / (2 + c + h) * |v| := by
      intro b hb
      refine (abs_binetG_le _).trans ?_
      have hy : |(v + b) / 2| ≤ (|v| + (c + h)) / 2 := by
        rw [abs_div, abs_two]
        have := abs_add_le v b
        linarith
      have hA : 0 < 2 + c + h := by linarith
      have h1 : Real.log (1 + |(v + b) / 2|) ≤ Real.log (1 + (|v| + (c + h)) / 2) :=
        Real.log_le_log (by positivity) (by linarith)
      have h2 : 1 + (|v| + (c + h)) / 2 = (1 + (c + h) / 2) * (1 + |v| / (2 + c + h)) := by
        field_simp; ring
      have h3 : Real.log (1 + |v| / (2 + c + h)) ≤ |v| / (2 + c + h) := by
        have := Real.log_le_sub_one_of_pos (show 0 < 1 + |v| / (2 + c + h) by positivity)
        linarith
      rw [h2, Real.log_mul (by positivity) (by positivity)] at h1
      have h4 : |v| / (2 + c + h) = 1 / (2 + c + h) * |v| := by ring
      linarith
    have h1 := hlogb (c + h) (by rw [abs_of_pos hc])
    have h2 := hlogb (c - h) (by rw [abs_of_pos hch]; linarith)
    have h3 := hlogb c (by rw [abs_of_pos hc0]; linarith)
    have t1 := abs_sub (binetG ((v + (c + h)) / 2) + binetG ((v + (c - h)) / 2))
      (2 * binetG ((v + c) / 2))
    have t2 := abs_add_le (binetG ((v + (c + h)) / 2)) (binetG ((v + (c - h)) / 2))
    have t3 : |2 * binetG ((v + c) / 2)| = 2 * |binetG ((v + c) / 2)| := by
      rw [abs_mul, abs_two]
    have h4 : 4 / (2 + c + h) * |v| = 4 * (1 / (2 + c + h) * |v|) := by ring
    linarith
  · rw [Set.indicator_of_notMem (show v ∉ {v : ℝ | κ * S ≤ |v|} from hv),
      Set.indicator_of_notMem (show v ∉ {v : ℝ | κ * S ≤ |v|} from hv), add_zero, add_zero]
    push Not at hv
    have hlow : x ≤ v + (c - h) := by
      have := neg_abs_le v
      linarith
    have hx2 : 0 < x / 2 := by positivity
    have hδ : (0 : ℝ) ≤ h / 2 := by positivity
    have hy : h / 2 < (v + c) / 2 := by linarith
    have hz : x / 2 ≤ (v + c) / 2 - h / 2 := by linarith
    have hz0 : 0 < (v + c) / 2 - h / 2 := lt_of_lt_of_le hx2 hz
    have key := digamma_second_difference hδ hy
    rw [show (v + (c + h)) / 2 = (v + c) / 2 + h / 2 by ring,
      show (v + (c - h)) / 2 = (v + c) / 2 - h / 2 by ring]
    refine key.trans ?_
    have hsq0 : 0 ≤ 3 * Real.sqrt 3 / 8 := by positivity
    have hi0 : 3 * (h / 2) ^ 2 / ((v + c) / 2 - h / 2) ≤ 3 * (h / 2) ^ 2 / (x / 2) :=
      div_le_div_of_nonneg_left (by positivity) hx2 hz
    have hi1 : 1 / ((v + c) / 2 - h / 2) ≤ 1 / (x / 2) := one_div_le_one_div_of_le hx2 hz
    have hi2 : 3 * Real.sqrt 3 / 8 / ((v + c) / 2 - h / 2) ^ 2 ≤ 3 * Real.sqrt 3 / 8 / (x / 2) ^ 2 := by
      apply div_le_div_of_nonneg_left hsq0 (by positivity)
      exact pow_le_pow_left₀ hx2.le hz 2
    have e : 3 * h ^ 2 / (2 * x) * (2 / x + 3 * Real.sqrt 3 / (2 * x ^ 2))
        = 3 * (h / 2) ^ 2 / (x / 2) * (1 / (x / 2) + 3 * Real.sqrt 3 / 8 / (x / 2) ^ 2) := by
      field_simp; ring
    rw [e]
    exact mul_le_mul hi0 (by linarith) (by positivity) (by positivity)


end Topimatic.ArchSecond

