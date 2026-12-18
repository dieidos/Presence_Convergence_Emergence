/- Principal attachment: T3; location: Proof.
Used by the 33 anchors: none (Lemma T.2 with the centres kπ/L ≥ 0). -/
import Proof.«4_Entry_before_P».«42_Density_and_rigidity».T03_01_OneWidthDensity

/-! # Lemma T.2 with the centres `kπ/L ≥ 0`

The approximation of Lemma T.2 (`approximation`) takes its centres on a lattice `δℤ`
(`approximation_on_lattice`, the same Riemann sums). Since `F_{S,−c} = F_{S,c}`, a combination on
`δℤ` is a combination on the non-negative points `kπ/L`, `k ∈ ℕ`, of the lattice `(π/L)ℤ`,
`L = π/δ` (`comb_abs`). Hence `approximation_nonneg_lattice`: Lemma T.2 as stated, with real
coefficients and centres `c = kπ/L ≥ 0`, the wheel `c = 0` included. No `sorry`, no `axiom`. -/

open Complex TopologicalSpace

noncomputable section

namespace Topimatic

open MeasureTheory Filter in
/-- **Lemma T.2 on a lattice.** As `approximation`, and the centres lie on a lattice `δℤ`, `δ > 0`. -/
theorem approximation_on_lattice (S : ℝ) (hS : 0 < S) (f : ℝ → ℝ) (hf : ∀ n : ℕ, ContDiff ℝ n f)
    (hc : HasCompactSupport f) (heven : ∀ ξ, f (-ξ) = f ξ) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ cs : Finset ℝ, (∀ c ∈ cs, ∃ k : ℤ, c = k * δ) ∧ ∃ a : ℝ → ℝ,
      ∀ z : ℂ, |z.im| ≤ 1 / 2 →
      (1 + ‖z‖) ^ 2 * ‖comb S cs a z - PW (fun ξ => (f ξ : ℂ)) z‖ ≤ ε := by
  classical
  obtain ⟨C, hC0, hC⟩ := phi_lip S hS f hf hc
  obtain ⟨G, hG0, hG⟩ := weighted_g_le S hS
  obtain ⟨K, hK0, hK⟩ := HT_decay S f hf hc
  set K₀ := Real.sqrt (2 * Real.pi) / S with hK₀def
  have hK₀ : 0 < K₀ := by positivity
  set B : ℝ → ℝ := fun c => (1 + c ^ 2)⁻¹ with hBdef
  have hBint : Integrable B := integrable_inv_one_add_sq
  have hB0 : ∀ c, 0 ≤ B c := fun c => by simp only [hBdef]; positivity
  -- choice of `M` (tail)
  set T := 4 * G * K * K₀ with hT
  have htend : Tendsto (fun M : ℝ => T * ((∫ c, B c) - ∫ c in -M..M, B c)) atTop (nhds 0) := by
    have h1 := intervalIntegral_tendsto_integral hBint tendsto_neg_atTop_atBot tendsto_id
    have h2 := (h1.const_sub (∫ c, B c)).const_mul T
    simpa using h2
  obtain ⟨M, hMev, hM1⟩ := ((htend.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 2))).and
    (eventually_ge_atTop 1)).exists
  have hM0 : 0 < M := by linarith
  -- choice of `N` (cells)
  set N : ℕ := ⌈max M (2 * K₀ * C * M ^ 2 / ε)⌉₊ + 1 with hNdef
  have hN1 : (1 : ℝ) ≤ N := by simp only [hNdef]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌈max M (2 * K₀ * C * M ^ 2 / ε)⌉₊]
  have hNM : M ≤ N := by
    simp only [hNdef]; push_cast
    linarith [le_max_left M (2 * K₀ * C * M ^ 2 / ε), Nat.le_ceil (max M (2 * K₀ * C * M ^ 2 / ε))]
  have hNC : 2 * K₀ * C * M ^ 2 / ε ≤ N := by
    simp only [hNdef]; push_cast
    linarith [le_max_right M (2 * K₀ * C * M ^ 2 / ε),
      Nat.le_ceil (max M (2 * K₀ * C * M ^ 2 / ε))]
  have hNh : (0 : ℝ) < N + 1 / 2 := by linarith
  set δ := M / (N + 1 / 2) with hδ
  have hδ0 : 0 < δ := div_pos hM0 hNh
  have hδ1 : δ ≤ 1 := by rw [hδ, div_le_one hNh]; linarith
  have hMδ : M = (N + 1 / 2) * δ := by rw [hδ]; field_simp
  set x : ℕ → ℝ := fun k => ((k : ℝ) - N) * δ with hx
  set A : ℕ → ℝ := fun k => -M + k * δ with hA
  have hAx : ∀ k, x k = A k + δ / 2 := fun k => by simp only [hx, hA]; rw [hMδ]; ring
  have hxinj : Function.Injective x := fun k l h => by
    simp only [hx] at h
    have := mul_right_cancel₀ hδ0.ne' h
    exact_mod_cast (by linarith : (k : ℝ) = l)
  have hlat : ∀ c ∈ (Finset.range (2 * N + 1)).image x, ∃ k : ℤ, c = k * δ := by
    intro c hc
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hc
    exact ⟨(k : ℤ) - N, by simp only [hx]; push_cast; ring⟩
  refine ⟨δ, hδ0, (Finset.range (2 * N + 1)).image x, hlat, fun c => K₀ * δ * (HT S f c).re / 2,
    fun z hz => ?_⟩
  set W := (1 + ‖z‖) ^ 2 with hW
  have hWpos : 0 < W := by positivity
  set φ : ℝ → ℂ := fun c => g S (z - c) * HT S f c with hφ
  have hφcont : Continuous φ := by
    have : Continuous fun c : ℝ => g S (z - c) := by unfold g; fun_prop
    exact this.mul (HT_continuous S f hf hc)
  have hφb : ∀ c, ‖φ c‖ ≤ 4 * G * K / W * B c := fun c => by
    have := phi_tail S f G K hG0 hG hK z hz c
    rw [div_mul_eq_mul_div, le_div_iff₀ hWpos, mul_comm]
    exact this
  have hφint : Integrable φ :=
    (hBint.const_mul (4 * G * K / W)).mono' hφcont.aestronglyMeasurable
      (Eventually.of_forall hφb)
  -- the transform as an integral of translates
  have hPW : PW (fun ξ => (f ξ : ℂ)) z = (K₀ : ℂ) * ∫ c, φ c := by
    rw [PW_eq_translates S hS f (hf 0).continuous hc z]
    rfl
  -- the combination as a Riemann sum
  have hcomb : comb S ((Finset.range (2 * N + 1)).image x) (fun c => K₀ * δ * (HT S f c).re / 2) z
      = (K₀ : ℂ) * ∑ k ∈ Finset.range (2 * N + 1), (δ : ℂ) * φ (x k) := by
    unfold comb
    rw [Finset.sum_image (fun k _ l _ h => hxinj h)]
    have hrefl : ∀ k ∈ Finset.range (2 * N + 1), x (2 * N + 1 - 1 - k) = -x k := by
      intro k hk
      rw [Finset.mem_range] at hk
      simp only [hx]
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    have h2 : ∑ k ∈ Finset.range (2 * N + 1),
        ((K₀ * δ * (HT S f (x k)).re / 2 : ℝ) : ℂ) * g S (z + x k)
        = ∑ k ∈ Finset.range (2 * N + 1),
          ((K₀ * δ * (HT S f (x k)).re / 2 : ℝ) : ℂ) * g S (z - x k) := by
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [hrefl k hk, HT_neg S f heven]
      push_cast; ring_nf
    simp only [F, mul_add, Finset.sum_add_distrib]
    have e1 : ∀ k, g S (z + ((x k : ℝ) : ℂ)) = g S (z + x k) := fun k => rfl
    rw [show (∑ k ∈ Finset.range (2 * N + 1), ((K₀ * δ * (HT S f (x k)).re / 2 : ℝ) : ℂ)
        * g S (z + ↑(x k))) = _ from h2, ← two_mul, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hφ]
    obtain ⟨r, hr⟩ : ∃ r : ℝ, HT S f (x k) = r := ⟨_, HT_real S f heven (x k)⟩
    rw [hr, Complex.ofReal_re]
    push_cast
    ring
  -- decomposition of the error
  have hA0 : A 0 = -M := by simp [hA]
  have hAN : A (2 * N + 1) = M := by simp only [hA]; push_cast; rw [hMδ]; ring
  have hsumint : ∑ k ∈ Finset.range (2 * N + 1), ∫ c in A k..A (k + 1), φ c
      = ∫ c in -M..M, φ c := by
    rw [intervalIntegral.sum_integral_adjacent_intervals
      (fun k _ => hφcont.intervalIntegrable _ _), hA0, hAN]
  have hcell : ∀ k, W * ‖(∫ c in A k..A (k + 1), φ c) - (δ : ℂ) * φ (x k)‖ ≤ C * δ ^ 2 / 2 := by
    intro k
    have hlen : A (k + 1) - A k = δ := by simp only [hA]; push_cast; ring
    have hle : A k ≤ A (k + 1) := by linarith
    have e : (∫ c in A k..A (k + 1), φ c) - (δ : ℂ) * φ (x k)
        = ∫ c in A k..A (k + 1), (φ c - φ (x k)) := by
      rw [intervalIntegral.integral_sub (hφcont.intervalIntegrable _ _) intervalIntegrable_const,
        intervalIntegral.integral_const, hlen]
      congr 1
    rw [e]
    have hb : ∀ c ∈ Set.uIoc (A k) (A (k + 1)), ‖φ c - φ (x k)‖ ≤ C * (δ / 2) / W := by
      intro c hc'
      rw [Set.uIoc_of_le hle] at hc'
      obtain ⟨h1, h2⟩ := hc'
      have hcx : |c - x k| ≤ δ / 2 := by
        rw [hAx, abs_le]; constructor <;> linarith
      have := hC z hz c (x k) (hcx.trans (by linarith))
      rw [le_div_iff₀ hWpos, mul_comm]
      exact this.trans (mul_le_mul_of_nonneg_left hcx hC0)
    have := intervalIntegral.norm_integral_le_of_norm_le_const hb
    rw [hlen, abs_of_pos hδ0] at this
    calc W * ‖∫ c in A k..A (k + 1), (φ c - φ (x k))‖
        ≤ W * (C * (δ / 2) / W * δ) := mul_le_mul_of_nonneg_left this hWpos.le
      _ = C * δ ^ 2 / 2 := by field_simp
  have htail : W * ‖(∫ c, φ c) - ∫ c in -M..M, φ c‖ ≤ 4 * G * K * ((∫ c, B c) - ∫ c in -M..M, B c) := by
    have hle : -M ≤ M := by linarith
    have hs : MeasurableSet (Set.Ioc (-M) M) := measurableSet_Ioc
    rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
      ← integral_add_compl hs hφint, ← integral_add_compl hs hBint, add_sub_cancel_left,
      add_sub_cancel_left]
    have h1 : ‖∫ c in (Set.Ioc (-M) M)ᶜ, φ c‖ ≤ ∫ c in (Set.Ioc (-M) M)ᶜ, 4 * G * K / W * B c :=
      (norm_integral_le_integral_norm _).trans
        (setIntegral_mono_on hφint.norm.integrableOn
          (hBint.const_mul _).integrableOn hs.compl fun c _ => hφb c)
    rw [integral_const_mul] at h1
    calc W * ‖∫ c in (Set.Ioc (-M) M)ᶜ, φ c‖
        ≤ W * (4 * G * K / W * ∫ c in (Set.Ioc (-M) M)ᶜ, B c) :=
          mul_le_mul_of_nonneg_left h1 hWpos.le
      _ = 4 * G * K * ∫ c in (Set.Ioc (-M) M)ᶜ, B c := by field_simp
  -- assemble
  rw [hcomb, hPW, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hK₀]
  have hsplit : ∑ k ∈ Finset.range (2 * N + 1), (δ : ℂ) * φ (x k) - ∫ c, φ c
      = -((∫ c, φ c) - ∫ c in -M..M, φ c)
        - ∑ k ∈ Finset.range (2 * N + 1), ((∫ c in A k..A (k + 1), φ c) - (δ : ℂ) * φ (x k)) := by
    rw [Finset.sum_sub_distrib, hsumint]; ring
  rw [hsplit]
  have hsum : W * ‖∑ k ∈ Finset.range (2 * N + 1), ((∫ c in A k..A (k + 1), φ c)
      - (δ : ℂ) * φ (x k))‖ ≤ (2 * N + 1) * (C * δ ^ 2 / 2) := by
    calc W * ‖∑ k ∈ Finset.range (2 * N + 1), ((∫ c in A k..A (k + 1), φ c) - (δ : ℂ) * φ (x k))‖
        ≤ W * ∑ k ∈ Finset.range (2 * N + 1),
            ‖(∫ c in A k..A (k + 1), φ c) - (δ : ℂ) * φ (x k)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) hWpos.le
      _ = ∑ k ∈ Finset.range (2 * N + 1),
            W * ‖(∫ c in A k..A (k + 1), φ c) - (δ : ℂ) * φ (x k)‖ := Finset.mul_sum _ _ _
      _ ≤ ∑ k ∈ Finset.range (2 * N + 1), C * δ ^ 2 / 2 := Finset.sum_le_sum fun k _ => hcell k
      _ = (2 * N + 1) * (C * δ ^ 2 / 2) := by simp
  have hcellsmall : K₀ * ((2 * N + 1) * (C * δ ^ 2 / 2)) ≤ ε / 2 := by
    have e : K₀ * ((2 * N + 1) * (C * δ ^ 2 / 2)) = K₀ * C * M ^ 2 / (N + 1 / 2) := by
      rw [hMδ]; field_simp
    rw [e, div_le_iff₀ hNh]
    have := hNC
    rw [div_le_iff₀ hε] at this
    nlinarith
  have hnorm := norm_sub_le (-((∫ c, φ c) - ∫ c in -M..M, φ c))
    (∑ k ∈ Finset.range (2 * N + 1), ((∫ c in A k..A (k + 1), φ c) - (δ : ℂ) * φ (x k)))
  rw [norm_neg] at hnorm
  have hT' : K₀ * (4 * G * K * ((∫ c, B c) - ∫ c in -M..M, B c)) < ε / 2 := by
    have := hMev; simp only [hT] at this; linarith
  calc W * (K₀ * ‖-((∫ c, φ c) - ∫ c in -M..M, φ c) - ∑ k ∈ Finset.range (2 * N + 1),
        ((∫ c in A k..A (k + 1), φ c) - (δ : ℂ) * φ (x k))‖)
      ≤ K₀ * (W * ‖(∫ c, φ c) - ∫ c in -M..M, φ c‖ + W * ‖∑ k ∈ Finset.range (2 * N + 1),
        ((∫ c in A k..A (k + 1), φ c) - (δ : ℂ) * φ (x k))‖) := by
        rw [← mul_add, ← mul_assoc, mul_comm W K₀, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnorm hWpos.le) hK₀.le
    _ ≤ K₀ * (4 * G * K * ((∫ c, B c) - ∫ c in -M..M, B c) + (2 * N + 1) * (C * δ ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_left (add_le_add htail hsum) hK₀.le
    _ ≤ ε := by rw [mul_add]; linarith

/-- The wheels are even in the centre: `F_{S,−c} = F_{S,c}`. -/
lemma F_abs_centre (S c : ℝ) (z : ℂ) : F S |c| z = F S c z := by
  rcases abs_choice c with h | h
  · rw [h]
  · rw [h]; unfold F; push_cast; ring_nf

/-- A combination of wheels is a combination on the absolute values of its centres. -/
lemma comb_abs (S : ℝ) (cs : Finset ℝ) (a : ℝ → ℝ) (z : ℂ) :
    comb S cs a z = comb S (cs.image (fun c => |c|))
      (fun c' => ∑ c ∈ cs.filter (fun c => |c| = c'), a c) z := by
  classical
  unfold comb
  have hmaps : ∀ c ∈ cs, (fun c => |c|) c ∈ cs.image (fun c => |c|) :=
    fun c hc => Finset.mem_image_of_mem _ hc
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun c' _ => ?_
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [← (Finset.mem_filter.mp hc).2, F_abs_centre]

/-- **Lemma T.2, as stated: centres `c = kπ/L ≥ 0`.** At a fixed width `S`, every even, real,
smooth, compactly supported `f` has its transform approximated, uniformly on the strip
`|Im z| ≤ 1/2` with the weight `(1 + ‖z‖)²`, by combinations of wheels with real coefficients and
centres `kπ/L`, `k ∈ ℕ`, for some `L > 0`. -/
theorem approximation_nonneg_lattice (S : ℝ) (hS : 0 < S) (f : ℝ → ℝ)
    (hf : ∀ n : ℕ, ContDiff ℝ n f) (hc : HasCompactSupport f) (heven : ∀ ξ, f (-ξ) = f ξ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ L : ℝ, 0 < L ∧ ∃ cs : Finset ℝ, (∀ c ∈ cs, ∃ k : ℕ, c = k * Real.pi / L) ∧
      ∃ a : ℝ → ℝ, ∀ z : ℂ, |z.im| ≤ 1 / 2 →
        (1 + ‖z‖) ^ 2 * ‖comb S cs a z - PW (fun ξ => (f ξ : ℂ)) z‖ ≤ ε := by
  classical
  obtain ⟨δ, hδ, cs, hlat, a, ha⟩ := approximation_on_lattice S hS f hf hc heven ε hε
  refine ⟨Real.pi / δ, div_pos Real.pi_pos hδ, cs.image (fun c => |c|), ?_,
    fun c' => ∑ c ∈ cs.filter (fun c => |c| = c'), a c, fun z hz => ?_⟩
  · intro c' hc'
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hc'
    obtain ⟨k, rfl⟩ := hlat c hc
    refine ⟨k.natAbs, ?_⟩
    rw [abs_mul, abs_of_pos hδ, Nat.cast_natAbs, Int.cast_abs]
    field_simp
  · rw [← comb_abs]; exact ha z hz


end Topimatic
