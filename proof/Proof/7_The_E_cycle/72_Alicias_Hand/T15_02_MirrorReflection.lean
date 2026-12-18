/- Principal attachment: T15; location: Proof.
Used by the 33 anchors: none; support of T15, imported by its link T15_24_Link (not a proved step of the path). -/
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_01_TwoReadings

/-!
# The bridge: the reflection of the centres is the mirror

Module of the project. No `sorry`, no `axiom`.

On the pair `x₁ ± iδ`, write `w = z - x₁`, so the pair is `w = ±iδ`.

* `reflect_is_mirror`: for ANY finite combination, reflecting the centres about `x₁` is the mirror.
* `Gp_even`, `Gm_odd`: hence `G₊` is M-even and `G₋` M-odd.
* `heart_Gp`, `heart_Gm`: the signed heart of the pair reads `+1` on `G₊` and `-1` on `G₋`.
* `Gm_sq_family`: `Q(G₋) = k₊ + k₋ - 2 e^{-t²/S²} k(x₁)`, for any finite family of zeros.
* `pair_min_at_chi`: the deepest point of `-8 M sin²θ` is the unique `t` with `θ = χ`, `tan χ = δ/t`.
-/

open Complex Topimatic Topimatic.TwoLevels

namespace Topimatic.PairBridge

noncomputable section

/-! ## The bridge -/

/-- A real combination of translates, read at the distance `w` from the point of reflection. -/
def comb {ι : Type*} (s : Finset ι) (S : ℝ) (a c : ι → ℝ) (w : ℂ) : ℂ :=
  ∑ i ∈ s, (a i : ℂ) * g S (w - (c i : ℂ))

/-- The same combination, its centres reflected about `0`. -/
def combRefl {ι : Type*} (s : Finset ι) (S : ℝ) (a c : ι → ℝ) (w : ℂ) : ℂ :=
  ∑ i ∈ s, (a i : ℂ) * g S (w + (c i : ℂ))

theorem g_even (S : ℝ) (w : ℂ) : g S (-w) = g S w := by
  unfold g
  rw [neg_sq]

/-- **The bridge.** On any point `w`, the reflected combination at `w` is the combination at `-w`.
On the pair, `-iδ` is the conjugate of `iδ`: the reflection of the centres is the mirror `M`. -/
theorem reflect_is_mirror {ι : Type*} (s : Finset ι) (S : ℝ) (a c : ι → ℝ) (δ : ℝ) :
    combRefl s S a c ((δ : ℂ) * I) = comb s S a c (((-δ : ℝ) : ℂ) * I) := by
  unfold comb combRefl
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [← g_even S]
  congr 1
  push_cast
  ring

/-- `G₊` is M-even on the pair. -/
theorem Gp_even (S t δ : ℝ) : Gp S t (((-δ : ℝ) : ℂ) * I) = Gp S t ((δ : ℂ) * I) := by
  unfold Gp
  have h1 : ((-δ : ℝ) : ℂ) * I - t = -((δ : ℂ) * I + t) := by push_cast; ring
  have h2 : ((-δ : ℝ) : ℂ) * I + t = -((δ : ℂ) * I - t) := by push_cast; ring
  rw [h1, h2, g_even, g_even]
  ring

/-- `G₋` is M-odd on the pair. -/
theorem Gm_odd (S t δ : ℝ) : Gm S t (((-δ : ℝ) : ℂ) * I) = -Gm S t ((δ : ℂ) * I) := by
  unfold Gm
  have h1 : ((-δ : ℝ) : ℂ) * I - t = -((δ : ℂ) * I + t) := by push_cast; ring
  have h2 : ((-δ : ℝ) : ℂ) * I + t = -((δ : ℂ) * I - t) := by push_cast; ring
  rw [h1, h2, g_even, g_even]
  ring

/-! ## The signed heart on the pair -/

/-- The outward on one pair: `x = (u, v)`, with `Mx = (v, u)`. Squared conjunction `‖x + Mx‖²`. -/
def conj2 (u v : ℂ) : ℝ := 2 * Complex.normSq (u + v)

/-- Squared exclusion `‖x - Mx‖²`. -/
def excl2 (u v : ℂ) : ℝ := 2 * Complex.normSq (u - v)

/-- The signed heart: `(a - b)/(a + b)`, `a = ‖x + Mx‖`, `b = ‖x - Mx‖`. -/
def heart2 (u v : ℂ) : ℝ :=
  (Real.sqrt (conj2 u v) - Real.sqrt (excl2 u v)) / (Real.sqrt (conj2 u v) + Real.sqrt (excl2 u v))

/-- **`G₊` is a pure conjunction.** The heart of the pair is `+1`, whenever `G₊` does not vanish. -/
theorem heart_Gp (S t δ : ℝ) (h : Gp S t ((δ : ℂ) * I) ≠ 0) :
    excl2 (Gp S t ((δ : ℂ) * I)) (Gp S t (((-δ : ℝ) : ℂ) * I)) = 0 ∧
    heart2 (Gp S t ((δ : ℂ) * I)) (Gp S t (((-δ : ℝ) : ℂ) * I)) = 1 := by
  rw [Gp_even]
  set u := Gp S t ((δ : ℂ) * I)
  have hb : excl2 u u = 0 := by simp [excl2]
  have ha : conj2 u u ≠ 0 := by
    unfold conj2
    have : u + u ≠ 0 := by
      intro h0
      apply h
      have : (2 : ℂ) * u = 0 := by rw [two_mul]; exact h0
      simpa using this
    have h2 : Complex.normSq (u + u) ≠ 0 := by simpa [Complex.normSq_eq_zero] using this
    simpa using h2
  have hA : 0 < conj2 u u := lt_of_le_of_ne (by unfold conj2; linarith [Complex.normSq_nonneg (u + u)]) ha.symm
  refine ⟨hb, ?_⟩
  unfold heart2
  rw [hb, Real.sqrt_zero, sub_zero, add_zero, div_self (Real.sqrt_pos.mpr hA).ne']

/-- **`G₋` is a pure exclusion.** The heart of the pair is `-1`, whenever `G₋` does not vanish. -/
theorem heart_Gm (S t δ : ℝ) (h : Gm S t ((δ : ℂ) * I) ≠ 0) :
    conj2 (Gm S t ((δ : ℂ) * I)) (Gm S t (((-δ : ℝ) : ℂ) * I)) = 0 ∧
    heart2 (Gm S t ((δ : ℂ) * I)) (Gm S t (((-δ : ℝ) : ℂ) * I)) = -1 := by
  rw [Gm_odd]
  set u := Gm S t ((δ : ℂ) * I)
  have ha : conj2 u (-u) = 0 := by simp [conj2]
  have hb : excl2 u (-u) ≠ 0 := by
    unfold excl2
    have : u - -u ≠ 0 := by
      intro h0
      apply h
      have : (2 : ℂ) * u = 0 := by rw [two_mul]; simpa using h0
      simpa using this
    have h2 : Complex.normSq (u - -u) ≠ 0 := by simpa [Complex.normSq_eq_zero] using this
    simpa using h2
  have hB : 0 < excl2 u (-u) := lt_of_le_of_ne (by unfold excl2; linarith [Complex.normSq_nonneg (u - -u)]) hb.symm
  refine ⟨ha, ?_⟩
  unfold heart2
  rw [ha, Real.sqrt_zero, zero_sub, zero_add, neg_div, div_self (Real.sqrt_pos.mpr hB).ne']

/-! ## The smoothed density of `G₋` -/

/-- Pointwise: `G₋² = k₊ + k₋ - 2 e^{-t²/S²} k`. -/
theorem Gm_sq (S t : ℝ) (hS : S ≠ 0) (w : ℂ) :
    Gm S t w ^ 2
      = kk S (w - t) + kk S (w + t) - 2 * cexp (-((t : ℂ) ^ 2) / (S : ℂ) ^ 2) * kk S w := by
  unfold Gm
  rw [← g_sq S hS (w - t), ← g_sq S hS (w + t)]
  have h := g_mul S t hS w
  linear_combination (-2 : ℂ) * h

/-- **`Q(G₋) = k₊ + k₋ - 2 e^{-t²/S²} k(x₁)`**, for any finite family of zeros. -/
theorem Gm_sq_family {ι : Type*} (s : Finset ι) (z : ι → ℂ) (S t : ℝ) (hS : S ≠ 0) :
    ∑ i ∈ s, Gm S t (z i) ^ 2
      = ∑ i ∈ s, kk S (z i - t) + ∑ i ∈ s, kk S (z i + t)
        - 2 * cexp (-((t : ℂ) ^ 2) / (S : ℂ) ^ 2) * ∑ i ∈ s, kk S (z i) := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => Gm_sq S t hS (z i)

/-! ## The deepest point: `θ = χ` -/

/-- The depth of the pair at `t`, up to the factor `8 e^{δ²/S²}`. -/
def depth (S δ t : ℝ) : ℝ := Real.exp (-(t ^ 2) / S ^ 2) * Real.sin (t * δ / S ^ 2) ^ 2

/-- The law of the two-wheel witness. -/
def AtChi (S δ t : ℝ) : Prop := t * δ / S ^ 2 = Real.arctan (δ / t)

theorem depth_even (S δ t : ℝ) : depth S δ (-t) = depth S δ t := by
  unfold depth
  have h : -t * δ / S ^ 2 = -(t * δ / S ^ 2) := by ring
  rw [h, Real.sin_neg, neg_sq, neg_sq]

theorem hasDerivAt_depth (S δ t : ℝ) :
    HasDerivAt (depth S δ)
      (Real.exp (-(t ^ 2) / S ^ 2) * (2 / S ^ 2) * Real.sin (t * δ / S ^ 2)
        * (δ * Real.cos (t * δ / S ^ 2) - t * Real.sin (t * δ / S ^ 2))) t := by
  have h1 : HasDerivAt (fun x : ℝ => -(x ^ 2) / S ^ 2) (-(2 * t) / S ^ 2) t := by
    have := ((hasDerivAt_id t).pow 2).neg
    convert this.div_const (S ^ 2) using 1
    simp
  have h2 : HasDerivAt (fun x : ℝ => x * δ / S ^ 2) (δ / S ^ 2) t := by
    have := ((hasDerivAt_id t).mul_const δ).div_const (S ^ 2)
    convert this using 1
    simp
  have h3 : HasDerivAt (fun x : ℝ => Real.exp (-(x ^ 2) / S ^ 2) * Real.sin (x * δ / S ^ 2) ^ 2) _ t :=
    h1.exp.mul (h2.sin.pow 2)
  refine h3.congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  ring

/-- At a critical point of the depth, away from a node of the sine, `sin²θ = δ²/(δ² + t²)`:
the depth there is a strictly decreasing function of `t`. -/
theorem sin_sq_at_critical (θ δ t : ℝ) (hδ : 0 < δ) (h : δ * Real.cos θ = t * Real.sin θ) :
    Real.sin θ ^ 2 = δ ^ 2 / (δ ^ 2 + t ^ 2) := by
  have hpos : 0 < δ ^ 2 + t ^ 2 := by positivity
  rw [eq_div_iff hpos.ne']
  have hc := Real.sin_sq_add_cos_sq θ
  have : δ ^ 2 * Real.cos θ ^ 2 = t ^ 2 * Real.sin θ ^ 2 := by
    calc δ ^ 2 * Real.cos θ ^ 2 = (δ * Real.cos θ) ^ 2 := by ring
      _ = (t * Real.sin θ) ^ 2 := by rw [h]
      _ = t ^ 2 * Real.sin θ ^ 2 := by ring
  have hc' : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith
  rw [hc'] at this
  linarith

/-- At `θ = χ`, the critical equation holds. -/
theorem critical_at_chi (S δ t : ℝ) (ht : 0 < t) (h : AtChi S δ t) :
    δ * Real.cos (t * δ / S ^ 2) = t * Real.sin (t * δ / S ^ 2) := by
  rw [h, Real.sin_arctan, Real.cos_arctan]
  have hr : 0 < Real.sqrt (1 + (δ / t) ^ 2) := by positivity
  field_simp

/-- **`θ = χ` has a solution.** -/
theorem exists_atChi (S δ : ℝ) (hS : 0 < S) (hδ : 0 < δ) : ∃ t, 0 < t ∧ AtChi S δ t := by
  have hS2 : 0 < S ^ 2 := by positivity
  set F : ℝ → ℝ := fun t => t * δ / S ^ 2 - Real.arctan (δ / t) with hF
  -- A large endpoint: θ = π/2 is above the arctangent.
  set b : ℝ := Real.pi * S ^ 2 / (2 * δ) with hb
  have hb0 : 0 < b := by positivity
  have hFb : 0 < F b := by
    have h1 : b * δ / S ^ 2 = Real.pi / 2 := by rw [hb]; field_simp
    have h2 := Real.arctan_lt_pi_div_two (δ / b)
    simp only [hF]
    linarith
  -- A small endpoint: `θ` is small and `δ/t` is at least `1`.
  set a : ℝ := min δ (S ^ 2 / (2 * δ)) with ha
  have ha0 : 0 < a := by
    apply lt_min hδ; positivity
  have hFa : F a < 0 := by
    have h1 : a * δ / S ^ 2 ≤ 1 / 2 := by
      have : a ≤ S ^ 2 / (2 * δ) := min_le_right _ _
      rw [div_le_iff₀ hS2]
      calc a * δ ≤ S ^ 2 / (2 * δ) * δ := by gcongr
        _ = 1 / 2 * S ^ 2 := by field_simp
    have h2 : Real.pi / 4 ≤ Real.arctan (δ / a) := by
      rw [← Real.arctan_one]
      apply Real.arctan_mono
      rw [le_div_iff₀ ha0, one_mul]
      exact min_le_left _ _
    have h3 : (1 : ℝ) / 2 < Real.pi / 4 := by
      have := Real.pi_gt_three
      linarith
    simp only [hF]
    linarith
  have hab : a ≤ b := by
    by_contra hlt
    rw [not_le] at hlt
    -- `F` is monotone on the positive axis.
    have hmono : F b ≤ F a := by
      simp only [hF]
      have h1 : b * δ / S ^ 2 ≤ a * δ / S ^ 2 := by
        apply div_le_div_of_nonneg_right _ hS2.le
        exact mul_le_mul_of_nonneg_right hlt.le hδ.le
      have h2 : Real.arctan (δ / a) ≤ Real.arctan (δ / b) :=
        Real.arctan_mono (div_le_div_of_nonneg_left hδ.le hb0 hlt.le)
      nlinarith
    linarith
  have hcont : ContinuousOn F (Set.Icc a b) := by
    apply ContinuousOn.sub
    · exact (continuousOn_id.mul continuousOn_const).div_const _
    · apply Real.continuous_arctan.comp_continuousOn
      apply continuousOn_const.div continuousOn_id
      intro x hx
      exact (lt_of_lt_of_le ha0 hx.1).ne'
  have hzero : (0 : ℝ) ∈ Set.Icc (F a) (F b) := ⟨hFa.le, hFb.le⟩
  obtain ⟨t, htI, htz⟩ := intermediate_value_Icc hab hcont hzero
  refine ⟨t, lt_of_lt_of_le ha0 htI.1, ?_⟩
  unfold AtChi
  simp only [hF] at htz
  linarith

/-- **`θ = χ` has only one solution.** -/
theorem atChi_unique (S δ s t : ℝ) (hS : S ≠ 0) (hδ : 0 < δ) (hs : 0 < s) (ht : 0 < t)
    (hvs : AtChi S δ s) (hvt : AtChi S δ t) : s = t := by
  have hS2 : 0 < S ^ 2 := by positivity
  unfold AtChi at hvs hvt
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have h1 : s * δ / S ^ 2 < t * δ / S ^ 2 := by
      apply div_lt_div_of_pos_right _ hS2; nlinarith
    have h2 : Real.arctan (δ / t) < Real.arctan (δ / s) :=
      Real.arctan_strictMono (div_lt_div_of_pos_left hδ hs h)
    linarith
  · have h1 : t * δ / S ^ 2 < s * δ / S ^ 2 := by
      apply div_lt_div_of_pos_right _ hS2; nlinarith
    have h2 : Real.arctan (δ / s) < Real.arctan (δ / t) :=
      Real.arctan_strictMono (div_lt_div_of_pos_left hδ ht h)
    linarith

/-- The witness at `θ = χ` lies strictly under the Thumb, `θ < π/2`. -/
theorem atChi_under_thumb (S δ t : ℝ) (hS : S ≠ 0) (hδ : 0 < δ) (h : AtChi S δ t) :
    t < Real.pi * S ^ 2 / (2 * δ) := by
  have hS2 : 0 < S ^ 2 := by positivity
  have h1 := Real.arctan_lt_pi_div_two (δ / t)
  unfold AtChi at h
  rw [← h] at h1
  rw [lt_div_iff₀ (by positivity)]
  rw [div_lt_iff₀ hS2] at h1
  nlinarith

/-- A critical point of the depth at positive `t` lies at or beyond `θ = χ`. -/
theorem critical_beyond_chi (S δ tm t : ℝ) (hS : S ≠ 0) (hδ : 0 < δ) (ht : 0 < t)
    (hm : AtChi S δ tm) (hc : δ * Real.cos (t * δ / S ^ 2) = t * Real.sin (t * δ / S ^ 2)) :
    tm ≤ t := by
  have hS2 : 0 < S ^ 2 := by positivity
  by_contra hlt
  rw [not_le] at hlt
  have hθ0 : 0 < t * δ / S ^ 2 := by positivity
  have hθt : t * δ / S ^ 2 < tm * δ / S ^ 2 := by
    apply div_lt_div_of_pos_right _ hS2; nlinarith
  unfold AtChi at hm
  have hθ : t * δ / S ^ 2 < Real.arctan (δ / tm) := by rw [← hm]; exact hθt
  have hlt2 : Real.arctan (δ / tm) < Real.arctan (δ / t) :=
    Real.arctan_strictMono (div_lt_div_of_pos_left hδ ht hlt)
  -- Below `π/2`: the cosine is positive, so the critical equation says `tan θ = δ/t`.
  have hhalf : t * δ / S ^ 2 < Real.pi / 2 := lt_trans hθ (Real.arctan_lt_pi_div_two _)
  have hcos : 0 < Real.cos (t * δ / S ^ 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hhalf⟩
  have htan : Real.tan (t * δ / S ^ 2) = δ / t := by
    rw [Real.tan_eq_sin_div_cos, div_eq_div_iff hcos.ne' ht.ne']
    linarith
  have heq : t * δ / S ^ 2 = Real.arctan (δ / t) := by
    rw [← htan, Real.arctan_tan (by linarith [Real.pi_pos]) hhalf]
  linarith

/-- **The deepest point of the pair is `θ = χ`.** The depth at `θ = χ` dominates the depth at every
real `t`; so `-8 M sin²θ` reaches its minimum there (not claimed unique), with value `-8 M sin²χ`. -/
theorem pair_min_at_chi (S δ tm : ℝ) (hS : 0 < S) (hδ : 0 < δ) (htm : 0 < tm) (hm : AtChi S δ tm) :
    ∀ t : ℝ, depth S δ t ≤ depth S δ tm := by
  have hS2 : 0 < S ^ 2 := by positivity
  have hcrit := critical_at_chi S δ tm htm hm
  -- The depth at `θ = χ` is positive.
  have hθm0 : 0 < tm * δ / S ^ 2 := by positivity
  have hθmhalf : tm * δ / S ^ 2 < Real.pi / 2 := by
    rw [hm]; exact Real.arctan_lt_pi_div_two _
  have hsinm : 0 < Real.sin (tm * δ / S ^ 2) :=
    Real.sin_pos_of_pos_of_lt_pi hθm0 (by linarith [Real.pi_pos])
  have hdm : 0 < depth S δ tm := by unfold depth; positivity
  have hcont : Continuous (depth S δ) := by
    unfold depth; fun_prop
  -- Far from the origin the Gaussian lies under the depth at `θ = χ`.
  have hfar : ∀ᶠ x in Filter.cocompact ℝ, depth S δ x ≤ depth S δ tm := by
    have hlim : Filter.Tendsto (fun x : ℝ => Real.exp (-(x ^ 2) / S ^ 2)) (Filter.cocompact ℝ)
        (nhds 0) := by
      have h1 : Filter.Tendsto (fun x : ℝ => x ^ 2 / S ^ 2) (Filter.cocompact ℝ) Filter.atTop := by
        have hn : Filter.Tendsto (fun x : ℝ => |x|) (Filter.cocompact ℝ) Filter.atTop := by
          simpa using tendsto_norm_cocompact_atTop (E := ℝ)
        have hp : Filter.Tendsto (fun x : ℝ => x ^ 2) Filter.atTop Filter.atTop :=
          Filter.tendsto_pow_atTop (by norm_num)
        have := (hp.comp hn).atTop_div_const hS2
        refine this.congr fun x => ?_
        simp [Function.comp, sq_abs]
      have h2 := Real.tendsto_exp_neg_atTop_nhds_zero.comp h1
      refine h2.congr fun x => ?_
      simp only [Function.comp]
      congr 1
      ring
    have hev := hlim.eventually (gt_mem_nhds hdm)
    filter_upwards [hev] with x hx
    have hsq : Real.sin (x * δ / S ^ 2) ^ 2 ≤ 1 := Real.sin_sq_le_one _
    unfold depth at hx ⊢
    have hpos := Real.exp_pos (-(x ^ 2) / S ^ 2)
    nlinarith
  obtain ⟨t₀, ht₀⟩ := hcont.exists_forall_ge' tm hfar
  -- Replace the maximiser by a positive one.
  have hd0 : depth S δ 0 = 0 := by simp [depth]
  have ht₀ne : t₀ ≠ 0 := by
    rintro rfl
    have := ht₀ tm
    rw [hd0] at this
    linarith
  obtain ⟨t₁, ht₁pos, ht₁⟩ : ∃ t₁, 0 < t₁ ∧ ∀ x, depth S δ x ≤ depth S δ t₁ := by
    rcases lt_or_gt_of_ne ht₀ne with h | h
    · refine ⟨-t₀, by linarith, fun x => ?_⟩
      rw [depth_even]; exact ht₀ x
    · exact ⟨t₀, h, ht₀⟩
  have hd1 : 0 < depth S δ t₁ := lt_of_lt_of_le hdm (ht₁ tm)
  have hsin1 : Real.sin (t₁ * δ / S ^ 2) ≠ 0 := by
    intro h0
    unfold depth at hd1
    simp [h0] at hd1
  -- The derivative vanishes at the maximiser.
  have hmax : IsLocalMax (depth S δ) t₁ := Filter.Eventually.of_forall ht₁
  have hder := hmax.hasDerivAt_eq_zero (hasDerivAt_depth S δ t₁)
  have hcrit1 : δ * Real.cos (t₁ * δ / S ^ 2) = t₁ * Real.sin (t₁ * δ / S ^ 2) := by
    have hexp := Real.exp_pos (-(t₁ ^ 2) / S ^ 2)
    have hc2 : (2 / S ^ 2) ≠ 0 := by positivity
    have := hder
    have h' : δ * Real.cos (t₁ * δ / S ^ 2) - t₁ * Real.sin (t₁ * δ / S ^ 2) = 0 := by
      by_contra hne
      exact (mul_ne_zero (mul_ne_zero (mul_ne_zero hexp.ne' hc2) hsin1) hne) this
    linarith
  have hle : tm ≤ t₁ := critical_beyond_chi S δ tm t₁ hS.ne' hδ ht₁pos hm hcrit1
  -- Both depths have the closed form, which decreases with `t`.
  have hform : ∀ t, δ * Real.cos (t * δ / S ^ 2) = t * Real.sin (t * δ / S ^ 2) →
      depth S δ t = Real.exp (-(t ^ 2) / S ^ 2) * (δ ^ 2 / (δ ^ 2 + t ^ 2)) := by
    intro t ht
    unfold depth
    rw [sin_sq_at_critical _ δ t hδ ht]
  intro t
  refine (ht₁ t).trans ?_
  rw [hform t₁ hcrit1, hform tm hcrit]
  have hsq : tm ^ 2 ≤ t₁ ^ 2 := by nlinarith
  have hexp : Real.exp (-(t₁ ^ 2) / S ^ 2) ≤ Real.exp (-(tm ^ 2) / S ^ 2) := by
    apply Real.exp_le_exp.mpr
    apply div_le_div_of_nonneg_right _ hS2.le
    linarith
  have hfrac : δ ^ 2 / (δ ^ 2 + t₁ ^ 2) ≤ δ ^ 2 / (δ ^ 2 + tm ^ 2) := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    linarith
  exact mul_le_mul hexp hfrac (by positivity) (by positivity)

/-! ## False worlds and the far copies -/


/-! ## The side: the reading of a decentred `G₊`

With the midpoint at `x₁ + a`, the pair sits at `w = iδ - a`. `G₊` is no longer real there: its
imaginary part says on which side of `x₁` the midpoint is, and it vanishes at `a = 0` (`Gp_even`).
Its slope at `a = 0` is `(2M/S²)(δ cos θ - t sin θ)`: it vanishes exactly at `θ = χ`
(`critical_at_chi`), where `G₋` is deepest. One centres with `G₊` away from `θ = χ`. -/

/-- The imaginary part of `G₊` on the pair, the midpoint moved by `a`. -/
def sideIm (S t δ a : ℝ) : ℝ :=
  Real.exp ((δ ^ 2 - (a + t) ^ 2) / (2 * S ^ 2)) * Real.sin ((a + t) * δ / S ^ 2)
    + Real.exp ((δ ^ 2 - (a - t) ^ 2) / (2 * S ^ 2)) * Real.sin ((a - t) * δ / S ^ 2)

theorem g_shift (S δ u : ℝ) (hS : S ≠ 0) :
    g S ((δ : ℂ) * I - u)
      = (Real.exp ((δ ^ 2 - u ^ 2) / (2 * S ^ 2)) : ℂ) * cexp ((u * δ / S ^ 2 : ℝ) * I) := by
  have hS' : (S : ℂ) ≠ 0 := by exact_mod_cast hS
  unfold g
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  ring_nf
  simp only [I_sq]
  ring

/-- Centred, the side is zero: the palindrome closes. -/
theorem sideIm_zero (S t δ : ℝ) : sideIm S t δ 0 = 0 := by
  unfold sideIm
  have h1 : (0 - t) * δ / S ^ 2 = -((0 + t) * δ / S ^ 2) := by ring
  have h2 : (0 - t) ^ 2 = (0 + t) ^ 2 := by ring
  rw [h1, h2, Real.sin_neg]
  ring

/-- **The slope of the side at the centre:** `(2M/S²)(δ cos θ - t sin θ)`, `M = e^{(δ² - t²)/2S²}`. -/
theorem hasDerivAt_sideIm (S t δ : ℝ) (hS : S ≠ 0) :
    HasDerivAt (sideIm S t δ)
      (2 * Real.exp ((δ ^ 2 - t ^ 2) / (2 * S ^ 2)) / S ^ 2
        * (δ * Real.cos (t * δ / S ^ 2) - t * Real.sin (t * δ / S ^ 2))) 0 := by
  have hS2 : (S ^ 2) ≠ 0 := pow_ne_zero 2 hS
  have piece : ∀ c : ℝ, HasDerivAt
      (fun a : ℝ => Real.exp ((δ ^ 2 - (a + c) ^ 2) / (2 * S ^ 2)) * Real.sin ((a + c) * δ / S ^ 2))
      (Real.exp ((δ ^ 2 - (0 + c) ^ 2) / (2 * S ^ 2)) * (-(2 * (0 + c)) / (2 * S ^ 2))
          * Real.sin ((0 + c) * δ / S ^ 2)
        + Real.exp ((δ ^ 2 - (0 + c) ^ 2) / (2 * S ^ 2)) * (Real.cos ((0 + c) * δ / S ^ 2) * (δ / S ^ 2))) 0 := by
    intro c
    have hu : HasDerivAt (fun a : ℝ => a + c) 1 0 := (hasDerivAt_id 0).add_const c
    have he : HasDerivAt (fun a : ℝ => (δ ^ 2 - (a + c) ^ 2) / (2 * S ^ 2)) (-(2 * (0 + c)) / (2 * S ^ 2)) 0 := by
      have := ((hu.pow 2).const_sub (δ ^ 2)).div_const (2 * S ^ 2)
      convert this using 1
      simp
    have hs : HasDerivAt (fun a : ℝ => (a + c) * δ / S ^ 2) (δ / S ^ 2) 0 := by
      have := (hu.mul_const δ).div_const (S ^ 2)
      convert this using 1
      simp
    exact he.exp.mul hs.sin
  have hsum := (piece t).add (piece (-t))
  unfold sideIm
  have hfun : (fun a : ℝ => Real.exp ((δ ^ 2 - (a + t) ^ 2) / (2 * S ^ 2)) * Real.sin ((a + t) * δ / S ^ 2)
      + Real.exp ((δ ^ 2 - (a - t) ^ 2) / (2 * S ^ 2)) * Real.sin ((a - t) * δ / S ^ 2))
      = (fun a : ℝ => Real.exp ((δ ^ 2 - (a + t) ^ 2) / (2 * S ^ 2)) * Real.sin ((a + t) * δ / S ^ 2))
        + (fun a : ℝ => Real.exp ((δ ^ 2 - (a + -t) ^ 2) / (2 * S ^ 2)) * Real.sin ((a + -t) * δ / S ^ 2)) := by
    funext a
    simp only [Pi.add_apply]
    ring_nf
  rw [hfun]
  refine hsum.congr_deriv ?_
  have e1 : (0 + -t) ^ 2 = t ^ 2 := by ring
  have e2 : (0 + -t) * δ / S ^ 2 = -(t * δ / S ^ 2) := by ring
  have e3 : (0 + t) ^ 2 = t ^ 2 := by ring
  have e4 : (0 + t) * δ / S ^ 2 = t * δ / S ^ 2 := by ring
  rw [e1, e2, e3, e4, Real.sin_neg, Real.cos_neg]
  field_simp
  ring

/-- **The slope vanishes exactly at `θ = χ`**, for `0 < θ < π/2`: where `G₋` is deepest, `G₊` cannot tell the side
at first order. -/
theorem side_slope_zero_iff (S t δ : ℝ) (ht : 0 < t)
    (h0 : 0 < t * δ / S ^ 2) (h1 : t * δ / S ^ 2 < Real.pi / 2) :
    (δ * Real.cos (t * δ / S ^ 2) - t * Real.sin (t * δ / S ^ 2) = 0) ↔ AtChi S δ t := by
  have hcos : 0 < Real.cos (t * δ / S ^ 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h1⟩
  constructor
  · intro h
    have htan : Real.tan (t * δ / S ^ 2) = δ / t := by
      rw [Real.tan_eq_sin_div_cos, div_eq_div_iff hcos.ne' ht.ne']
      linarith
    unfold AtChi
    rw [← htan, Real.arctan_tan (by linarith [Real.pi_pos]) h1]
  · intro h
    have := critical_at_chi S δ t ht h
    linarith

/-- The modulus of a translate on the pair. -/
theorem norm_g_shift (S δ u : ℝ) (hS : S ≠ 0) :
    ‖g S ((δ : ℂ) * I - u)‖ = Real.exp ((δ ^ 2 - u ^ 2) / (2 * S ^ 2)) := by
  rw [g_shift S δ u hS, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

/-- **The centre is unique.** From `Im G₊ = 0` together with `Re G₋ = 0` on the pair,
the midpoint is `x₁` exactly. -/
theorem centre_unique (S t δ a : ℝ) (hS : S ≠ 0) (ht : t ≠ 0)
    (hp : (Gp S t ((δ : ℂ) * I - a)).im = 0) (hm : (Gm S t ((δ : ℂ) * I - a)).re = 0) : a = 0 := by
  set z1 := g S ((δ : ℂ) * I - a - t)
  set z2 := g S ((δ : ℂ) * I - a + t)
  have hp' : (z1 + z2).im = 0 := hp
  have hm' : (z1 - z2).re = 0 := hm
  -- z₂ is the conjugate of z₁: equal moduli.
  have hconj : z2 = (starRingEnd ℂ) z1 := by
    apply Complex.ext
    · simp only [Complex.conj_re]
      rw [Complex.sub_re] at hm'
      linarith
    · simp only [Complex.conj_im]
      rw [Complex.add_im] at hp'
      linarith
  have hnorm : ‖z2‖ = ‖z1‖ := by rw [hconj, Complex.norm_conj]
  have e1 : (δ : ℂ) * I - a - t = (δ : ℂ) * I - ((a + t : ℝ) : ℂ) := by push_cast; ring
  have e2 : (δ : ℂ) * I - a + t = (δ : ℂ) * I - ((a - t : ℝ) : ℂ) := by push_cast; ring
  have n1 : ‖z1‖ = Real.exp ((δ ^ 2 - (a + t) ^ 2) / (2 * S ^ 2)) := by
    show ‖g S ((δ : ℂ) * I - a - t)‖ = _
    rw [e1, norm_g_shift S δ _ hS]
  have n2 : ‖z2‖ = Real.exp ((δ ^ 2 - (a - t) ^ 2) / (2 * S ^ 2)) := by
    show ‖g S ((δ : ℂ) * I - a + t)‖ = _
    rw [e2, norm_g_shift S δ _ hS]
  rw [n1, n2] at hnorm
  have hS2 : (2 * S ^ 2) ≠ 0 := by positivity
  have h := Real.exp_injective hnorm
  have h' : (δ ^ 2 - (a - t) ^ 2) = (δ ^ 2 - (a + t) ^ 2) := by
    field_simp at h
    linarith
  have hat : a * t = 0 := by nlinarith
  rcases mul_eq_zero.mp hat with h0 | h0
  · exact h0
  · exact absurd h0 ht

end

/-! ## The wall `θ = χ`: one equation, three faces

The same factor `F = δ cos θ - t sin θ` governs, at the pair:
* the depth of `G₋` in `t` (`hasDerivAt_depth`: `exp(-t²/S²)·(2/S²)·sin θ·F`), the Hand's strongest grip;
* the slope of the side at the centre (`hasDerivAt_sideIm`: `(2M/S²)·F`), the reversibility of the centre;
* the imaginary part of `(t + iδ) g(t + iδ)`, the complex derivative of the centre function at its real zero.
In the Hand's range `0 < θ < π/2`, each vanishes exactly on the wall `θ = χ`. -/

/-- The third face, in closed form. -/
theorem im_centre_derivative (S t δ : ℝ) (hS : S ≠ 0) :
    (((t : ℂ) + (δ : ℂ) * I) * g S ((t : ℂ) + (δ : ℂ) * I)).im
      = Real.exp ((δ ^ 2 - t ^ 2) / (2 * S ^ 2))
        * (δ * Real.cos (t * δ / S ^ 2) - t * Real.sin (t * δ / S ^ 2)) := by
  have hS' : (S : ℂ) ≠ 0 := by exact_mod_cast hS
  have hg : g S ((t : ℂ) + (δ : ℂ) * I)
      = (Real.exp ((δ ^ 2 - t ^ 2) / (2 * S ^ 2)) : ℂ) * cexp ((-(t * δ / S ^ 2) : ℝ) * I) := by
    unfold g
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp
    ring_nf
    simp only [I_sq]
    ring
  rw [hg]
  have hc := Complex.exp_ofReal_mul_I_re (-(t * δ / S ^ 2))
  have hs := Complex.exp_ofReal_mul_I_im (-(t * δ / S ^ 2))
  rw [Real.cos_neg] at hc
  rw [Real.sin_neg] at hs
  simp only [Complex.mul_im, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, hc, hs]
  ring

/-- **The wall theorem.** In the Hand's range `0 < θ < π/2`, with `t, δ > 0`: the depth of `G₋` is
stationary in `t`, the side has no slope at the centre, and the centre function's derivative is real,
each exactly when `θ = χ`. -/
theorem wall_theorem (S t δ : ℝ) (hS : S ≠ 0) (ht : 0 < t)
    (h0 : 0 < t * δ / S ^ 2) (h1 : t * δ / S ^ 2 < Real.pi / 2) :
    (Real.exp (-(t ^ 2) / S ^ 2) * (2 / S ^ 2) * Real.sin (t * δ / S ^ 2)
        * (δ * Real.cos (t * δ / S ^ 2) - t * Real.sin (t * δ / S ^ 2)) = 0 ↔ AtChi S δ t) ∧
    (2 * Real.exp ((δ ^ 2 - t ^ 2) / (2 * S ^ 2)) / S ^ 2
        * (δ * Real.cos (t * δ / S ^ 2) - t * Real.sin (t * δ / S ^ 2)) = 0 ↔ AtChi S δ t) ∧
    ((((t : ℂ) + (δ : ℂ) * I) * g S ((t : ℂ) + (δ : ℂ) * I)).im = 0 ↔ AtChi S δ t) := by
  have key := side_slope_zero_iff S t δ ht h0 h1
  have hsin : 0 < Real.sin (t * δ / S ^ 2) :=
    Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])
  have hS2 : 0 < S ^ 2 := by positivity
  have e1 : 0 < Real.exp (-(t ^ 2) / S ^ 2) * (2 / S ^ 2) * Real.sin (t * δ / S ^ 2) := by positivity
  have e2 : 0 < 2 * Real.exp ((δ ^ 2 - t ^ 2) / (2 * S ^ 2)) / S ^ 2 := by positivity
  have e3 : 0 < Real.exp ((δ ^ 2 - t ^ 2) / (2 * S ^ 2)) := Real.exp_pos _
  refine ⟨?_, ?_, ?_⟩
  · rw [← key]
    constructor
    · intro h; exact (mul_eq_zero.mp h).resolve_left e1.ne'
    · intro h; rw [h, mul_zero]
  · rw [← key]
    constructor
    · intro h; exact (mul_eq_zero.mp h).resolve_left e2.ne'
    · intro h; rw [h, mul_zero]
  · rw [im_centre_derivative S t δ hS, ← key]
    constructor
    · intro h; exact (mul_eq_zero.mp h).resolve_left e3.ne'
    · intro h; rw [h, mul_zero]

end Topimatic.PairBridge

