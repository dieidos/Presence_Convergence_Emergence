/- Principal attachment: T14; location: Proof.
Used by the 33 anchors: T14. -/
import Proof.«1_Framework».T01_01_Foundation
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_03_NeutralPhase
import Proof.«1_Framework».T01_02_ZetaSpectrum
import Proof.«4_Entry_before_P».«42_Density_and_rigidity».T03_01_OneWidthDensity

/-!
# Theorem C: closing the gaps between the paper and Lean

No `sorry`, no `axiom`.
Part I: the pair, the kernel, its bounds, the powers, the parabolas, the two-wheel optimum.
Part II: Theorem R with infinitely many `k`, at every width; the odd widths of Corollary R.1.
-/

open Complex Topimatic Filter Topology

noncomputable section

namespace Topimatic.ConvergenceFull

variable {ι : Type*}

/-! ## Part I -/


/-- **Proof of T.1, point 2.** `K(−iδ) = −2i M_S^{1/2}` at the quarter turn. -/
theorem kernel_at_thumb (S δ : ℝ) (hS : S ≠ 0) (hδ : δ ≠ 0) :
    let η : ℝ := Real.pi * S ^ 2 / (2 * δ)
    g S (((-δ : ℝ) : ℂ) * I - (η : ℂ)) - g S (((-δ : ℝ) : ℂ) * I + (η : ℂ))
      = -2 * I * ((Real.exp ((δ ^ 2 - η ^ 2) / (2 * S ^ 2)) : ℝ) : ℂ) := by
  intro η
  rw [detection_kernel S η (-δ) hS]
  have h : η * (-δ) / S ^ 2 = -(Real.pi / 2) := by
    simp only [η]; field_simp
  have hs : Complex.sin (((-(Real.pi / 2) : ℝ)) : ℂ) = -1 := by
    push_cast; rw [Complex.sin_neg, Complex.sin_pi_div_two]
  rw [h, hs, neg_sq]
  ring

/-- The modulus of a Gaussian off the real line. -/
lemma norm_g (S u v : ℝ) :
    ‖g S ((u : ℂ) + (v : ℂ) * I)‖ = Real.exp ((v ^ 2 - u ^ 2) / (2 * S ^ 2)) := by
  have e : -(((u : ℂ) + (v : ℂ) * I) ^ 2) / (2 * (S : ℂ) ^ 2)
      = ((-(1 / (2 * S ^ 2)) : ℝ) : ℂ) * ((u : ℂ) + (v : ℂ) * I) ^ 2 := by
    push_cast; ring
  have hre : (((u : ℂ) + (v : ℂ) * I) ^ 2).re = u ^ 2 - v ^ 2 := by
    simp [sq, Complex.mul_re]
  rw [g, Complex.norm_exp, e, Complex.re_ofReal_mul, hre]
  congr 1
  ring

/-- The kernel of the two wheels. -/
def K (S η : ℝ) (w : ℂ) : ℂ := g S (w - η) - g S (w + η)

lemma norm_K_le (S η u v : ℝ) :
    ‖K S η ((u : ℂ) + (v : ℂ) * I)‖ ≤ Real.exp ((v ^ 2 - (u - η) ^ 2) / (2 * S ^ 2))
      + Real.exp ((v ^ 2 - (u + η) ^ 2) / (2 * S ^ 2)) := by
  have e1 : (u : ℂ) + (v : ℂ) * I - (η : ℂ) = ((u - η : ℝ) : ℂ) + (v : ℂ) * I := by push_cast; ring
  have e2 : (u : ℂ) + (v : ℂ) * I + (η : ℂ) = ((u + η : ℝ) : ℂ) + (v : ℂ) * I := by push_cast; ring
  rw [K, e1, e2]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_g, norm_g]


/-- **Proof of T.1, point 1.** For `|u| ≥ η`, `|K(w)| ≤ 2 e^{(v²−(|u|−η)²)/2S²}`. -/
theorem norm_K_le_far (S η u v : ℝ) (hη : 0 ≤ η) (hu : η ≤ |u|) :
    ‖K S η ((u : ℂ) + (v : ℂ) * I)‖ ≤ 2 * Real.exp ((v ^ 2 - (|u| - η) ^ 2) / (2 * S ^ 2)) := by
  have hd : 0 ≤ 2 * S ^ 2 := by positivity
  have h0 : 0 ≤ |u| - η := by linarith
  have a1 : |u| - η ≤ |u - η| := by
    have := abs_sub_abs_le_abs_sub u η
    rwa [abs_of_nonneg hη] at this
  have a2 : |u| - η ≤ |u + η| := by
    have := abs_sub_abs_le_abs_sub u (-η)
    rwa [abs_neg, abs_of_nonneg hη, sub_neg_eq_add] at this
  have s1 : (|u| - η) ^ 2 ≤ (u - η) ^ 2 := by
    have := pow_le_pow_left₀ h0 a1 2; rwa [sq_abs] at this
  have s2 : (|u| - η) ^ 2 ≤ (u + η) ^ 2 := by
    have := pow_le_pow_left₀ h0 a2 2; rwa [sq_abs] at this
  have h1 : Real.exp ((v ^ 2 - (u - η) ^ 2) / (2 * S ^ 2))
      ≤ Real.exp ((v ^ 2 - (|u| - η) ^ 2) / (2 * S ^ 2)) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) hd)
  have h2 : Real.exp ((v ^ 2 - (u + η) ^ 2) / (2 * S ^ 2))
      ≤ Real.exp ((v ^ 2 - (|u| - η) ^ 2) / (2 * S ^ 2)) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) hd)
  linarith [norm_K_le S η u v]













/-- The modulus of a term, summable over the zeros. -/
lemma summable_exp_ex (Z : Spectrum ι) (S c : ℝ) (hS : 0 < S) :
    Summable fun i => Real.exp (ex Z.γ c i / S ^ 2) := by
  have hu : 0 < 1 / S ^ 2 := by positivity
  refine ((summable_gauss Z (1 / S ^ 2) c hu).mul_left (Real.exp (1 / (4 * S ^ 2)))).of_nonneg_of_le
    (fun i => (Real.exp_pos _).le) fun i => ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  have h1 := abs_lt.mp (Z.strip i)
  have him : (Z.γ i).im ^ 2 ≤ 1 / 4 := by nlinarith
  have e : 1 / (4 * S ^ 2) + -(((Z.γ i).re - c) ^ 2) * (1 / S ^ 2)
      = (1 / 4 - ((Z.γ i).re - c) ^ 2) / S ^ 2 := by
    field_simp
    ring
  rw [e]
  exact div_le_div_of_nonneg_right (by unfold ex; linarith) (by positivity)



/-- A zero of the pair at the quarter turn contributes `−e^{(δ²−t²)/S²}`. -/
theorem kterm_thumb (γ : ι → ℂ) (i : ι) (x t δ S : ℝ) (hS : S ≠ 0)
    (hst : S ^ 2 = 2 * t * δ / Real.pi) (ht : 0 < t) (hδ : 0 < δ)
    (hx : (γ i).re = x) (hy : (γ i).im ^ 2 = δ ^ 2) :
    kterm γ S (x + t) i = -Real.exp ((δ ^ 2 - t ^ 2) / S ^ 2) := by
  have h0 : 2 * t * δ ≠ 0 := by positivity
  have hpi := Real.pi_ne_zero
  rw [kterm_eq γ S (x + t) hS, hx]
  have e : ex γ (x + t) i = δ ^ 2 - t ^ 2 := by
    unfold ex; rw [hx, hy]; ring
  rw [e]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy with h | h
  · have : 2 * (x - (x + t)) * (γ i).im / S ^ 2 = -Real.pi := by
      rw [h, hst]; field_simp; ring
    rw [this, Real.cos_neg, Real.cos_pi]; ring
  · have : 2 * (x - (x + t)) * (γ i).im / S ^ 2 = Real.pi := by
      rw [h, hst]; field_simp; ring
    rw [this, Real.cos_pi]; ring

/-! ## Part II: infinitely many `k` -/

lemma cos_le_of_near (x : ℝ) (h1 : 2 * Real.pi / 3 ≤ x) (h2 : x ≤ 4 * Real.pi / 3) :
    Real.cos x ≤ -1 / 2 := by
  have hpi := Real.pi_pos
  have hab : |x - Real.pi| ≤ Real.pi / 3 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg (x - Real.pi)) (by linarith) hab
  rw [Real.cos_pi_div_three, Real.cos_abs, Real.cos_sub_pi] at h
  linarith

lemma cos_small_step (θ : ℝ) (hθ : 0 < θ) (hθ2 : θ ≤ 2 * Real.pi / 3) (K : ℕ) :
    ∃ n : ℕ, K ≤ n ∧ 1 ≤ n ∧ Real.cos (n * θ) ≤ -1 / 2 := by
  have hpi := Real.pi_pos
  obtain ⟨m, hm⟩ := exists_nat_ge (((K : ℝ) + 1) * θ / (2 * Real.pi))
  have hm' : ((K : ℝ) + 1) * θ ≤ m * (2 * Real.pi) := (div_le_iff₀ (by positivity)).mp hm
  set A : ℝ := m * (2 * Real.pi) + 2 * Real.pi / 3 with hA
  have hA0 : 0 ≤ A / θ := by positivity
  have hK : (K : ℝ) + 1 ≤ A / θ := by
    rw [le_div_iff₀ hθ]; linarith
  have hk1 : A / θ ≤ (⌈A / θ⌉₊ : ℝ) := Nat.le_ceil _
  have hk2 : (⌈A / θ⌉₊ : ℝ) < A / θ + 1 := Nat.ceil_lt_add_one hA0
  have hKn : K + 1 ≤ ⌈A / θ⌉₊ := by exact_mod_cast hK.trans hk1
  refine ⟨⌈A / θ⌉₊, by omega, by omega, ?_⟩
  have l1 : A ≤ (⌈A / θ⌉₊ : ℝ) * θ := (div_le_iff₀ hθ).mp hk1
  have l2 : (⌈A / θ⌉₊ : ℝ) * θ < A + θ := by
    have := mul_lt_mul_of_pos_right hk2 hθ
    rwa [add_mul, one_mul, div_mul_cancel₀ _ hθ.ne'] at this
  rw [← Real.cos_sub_nat_mul_two_pi _ m]
  apply cos_le_of_near <;> linarith

/-- If `ψ ∉ 2πℤ`, then `cos(nψ) ≤ −1/2` for infinitely many `n`. -/
theorem cos_frequently (ψ : ℝ) (h : ∀ n : ℤ, ψ ≠ 2 * Real.pi * n) (K : ℕ) :
    ∃ n : ℕ, K ≤ n ∧ 1 ≤ n ∧ Real.cos (n * ψ) ≤ -1 / 2 := by
  have hpi := Real.pi_pos
  set r : ℤ := round (ψ / (2 * Real.pi)) with hr
  set β : ℝ := ψ - 2 * Real.pi * r with hβ
  have hβ0 : β ≠ 0 := sub_ne_zero.mpr (h r)
  have hβπ : |β| ≤ Real.pi := by
    have := abs_sub_round (ψ / (2 * Real.pi))
    have e : β = 2 * Real.pi * (ψ / (2 * Real.pi) - r) := by
      rw [hβ]; field_simp
    rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    nlinarith
  set θ : ℝ := |β| with hθ
  have hθ0 : 0 < θ := abs_pos.mpr hβ0
  have hcos : ∀ n : ℕ, Real.cos (n * ψ) = Real.cos (n * θ) := by
    intro n
    have e : (n : ℝ) * ψ = n * β + ((n * r : ℤ) : ℝ) * (2 * Real.pi) := by
      rw [hβ]; push_cast; ring
    rw [e, Real.cos_add_int_mul_two_pi, hθ, ← Real.cos_abs ((n : ℝ) * β), abs_mul, Nat.abs_cast]
  by_cases hsmall : θ ≤ 2 * Real.pi / 3
  · obtain ⟨n, h1, h2, h3⟩ := cos_small_step θ hθ0 hsmall K
    exact ⟨n, h1, h2, by rw [hcos]; exact h3⟩
  · push Not at hsmall
    by_cases hp : θ = Real.pi
    · refine ⟨2 * K + 1, by omega, by omega, ?_⟩
      rw [hcos, hp]
      push_cast
      rw [cos_odd_pi]
      norm_num
    · have hlt : θ < Real.pi := lt_of_le_of_ne hβπ hp
      obtain ⟨n, h1, h2, h3⟩ := cos_small_step (2 * Real.pi - 2 * θ) (by linarith) (by linarith) K
      refine ⟨2 * n, by omega, by omega, ?_⟩
      rw [hcos]
      have e : ((2 * n : ℕ) : ℝ) * θ = n * (2 * Real.pi) - n * (2 * Real.pi - 2 * θ) := by
        push_cast; ring
      rw [e, Real.cos_nat_mul_two_pi_sub]
      exact h3

/-- **Dominant term.** With `M` the largest exponent, attained only on one pair, the normalised
smoothed density is `N cos(φ u)` up to a term that vanishes along any `u → ∞`. -/
theorem dominant_tendsto (Z : Spectrum ι) (c : ℝ) (m : ι) (hm : 0 < ex Z.γ c m)
    (hmax : ∀ i, ex Z.γ c i ≤ ex Z.γ c m)
    (hJ : ∀ i, ex Z.γ c i = ex Z.γ c m →
      (Z.γ i).re = (Z.γ m).re ∧ (Z.γ i).im ^ 2 = (Z.γ m).im ^ 2) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ (u : ℕ → ℝ) (u₀ : ℝ), 0 < u₀ → (∀ n, u₀ ≤ u n) → Tendsto u atTop atTop →
      Tendsto (fun n => Real.exp (-ex Z.γ c m * u n) * k Z.γ (Real.sqrt (u n))⁻¹ c
        - N * Real.cos (2 * ((Z.γ m).re - c) * (Z.γ m).im * u n)) atTop (𝓝 0) := by
  classical
  set M := ex Z.γ c m with hM
  set J : Finset ι := (finite_ex_pos Z c).toFinset.filter (fun i => ex Z.γ c i = M) with hJdef
  have hmemJ : ∀ i, i ∈ J ↔ ex Z.γ c i = M := by
    intro i
    simp only [hJdef, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
    exact ⟨fun h => h.2, fun h => ⟨by rw [h]; exact hm, h⟩⟩
  have hmJ : m ∈ J := (hmemJ m).mpr rfl
  refine ⟨J.card, Finset.card_pos.mpr ⟨m, hmJ⟩, fun u u₀ hu₀ hu_ge hutop => ?_⟩
  have hupos : ∀ n, 0 < u n := fun n => lt_of_lt_of_le hu₀ (hu_ge n)
  set φ := 2 * ((Z.γ m).re - c) * (Z.γ m).im with hφ
  set S : ℕ → ℝ := fun n => (Real.sqrt (u n))⁻¹ with hSdef
  have hSpos : ∀ n, 0 < S n := fun n => inv_pos.mpr (Real.sqrt_pos.mpr (hupos n))
  have hdiv : ∀ n (X : ℝ), X / S n ^ 2 = X * u n := by
    intro n X
    simp only [hSdef]
    rw [inv_pow, Real.sq_sqrt (hupos n).le, div_inv_eq_mul]
  set f : ℕ → ι → ℝ := fun n i => Real.exp (-M * u n) * kterm Z.γ (S n) c i with hfdef
  have hf : ∀ n i, f n i = Real.exp ((ex Z.γ c i - M) * u n)
      * Real.cos (2 * ((Z.γ i).re - c) * (Z.γ i).im * u n) := by
    intro n i
    simp only [hfdef]
    rw [kterm_eq _ _ _ (hSpos n).ne', hdiv, hdiv, ← mul_assoc, ← Real.exp_add]
    congr 2; ring
  have hfJ : ∀ n i, i ∈ J → f n i = Real.cos (φ * u n) := by
    intro n i hi
    have hi' := (hmemJ i).mp hi
    obtain ⟨hx, hy⟩ := hJ i hi'
    rw [hf, hi', sub_self, zero_mul, Real.exp_zero, one_mul, hx]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy with h | h
    · rw [h]
    · rw [h, hφ, show 2 * ((Z.γ m).re - c) * -(Z.γ m).im * u n
        = -(2 * ((Z.γ m).re - c) * (Z.γ m).im * u n) by ring, Real.cos_neg]
  have hle : ∀ i, ex Z.γ c i - M ≤ 0 := fun i => sub_nonpos.mpr (hmax i)
  have hbound : ∀ n i,
      ‖f n i‖ ≤ Real.exp (u₀ / 4) * Real.exp (-(((Z.γ i).re - c) ^ 2) * u₀) := by
    intro n i
    rw [hf, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
    have hc1 := Real.abs_cos_le_one (2 * ((Z.γ i).re - c) * (Z.γ i).im * u n)
    have he : Real.exp ((ex Z.γ c i - M) * u n)
        ≤ Real.exp (u₀ / 4 + -(((Z.γ i).re - c) ^ 2) * u₀) := by
      rw [Real.exp_le_exp]
      have h1 := abs_lt.mp (Z.strip i)
      have h2 : (ex Z.γ c i - M) * u n ≤ (ex Z.γ c i - M) * u₀ :=
        mul_le_mul_of_nonpos_left (hu_ge n) (hle i)
      have h3 : ex Z.γ c i - M ≤ 1 / 4 - ((Z.γ i).re - c) ^ 2 := by
        unfold ex; nlinarith
      nlinarith
    calc Real.exp ((ex Z.γ c i - M) * u n) * |Real.cos _|
        ≤ Real.exp ((ex Z.γ c i - M) * u n) := mul_le_of_le_one_right (Real.exp_pos _).le hc1
      _ ≤ _ := he
  set B : ι → ℝ := fun i => Real.exp (u₀ / 4) * Real.exp (-(((Z.γ i).re - c) ^ 2) * u₀) with hB
  have hBsum : Summable B := (summable_gauss Z u₀ c hu₀).mul_left _
  set p : ℕ → ι → ℝ := fun n i => f n i - if i ∈ J then Real.cos (φ * u n) else 0 with hp
  have hplim : ∀ i, Tendsto (fun n => p n i) atTop (𝓝 0) := by
    intro i
    by_cases hi : i ∈ J
    · have : (fun n => p n i) = fun _ => (0 : ℝ) := by
        funext n; simp only [hp, if_pos hi]; rw [hfJ n i hi, sub_self]
      rw [this]; exact tendsto_const_nhds
    · simp only [hp, if_neg hi, sub_zero]
      have hlt : ex Z.γ c i - M < 0 :=
        sub_neg.mpr (lt_of_le_of_ne (hmax i) fun h => hi ((hmemJ i).mpr h))
      apply squeeze_zero_norm (a := fun n => Real.exp ((ex Z.γ c i - M) * u n))
      · intro n
        rw [hf, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
      · exact Real.tendsto_exp_atBot.comp (hutop.const_mul_atTop_of_neg hlt)
  have hpbound : ∀ n i, ‖p n i‖ ≤ B i := by
    intro n i
    by_cases hi : i ∈ J
    · simp only [hp, if_pos hi]
      rw [hfJ n i hi, sub_self, norm_zero]
      exact (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
    · simp only [hp, if_neg hi, sub_zero]
      exact hbound n i
  have hT := tendsto_tsum_of_dominated_convergence hBsum hplim (Eventually.of_forall (hpbound ·))
  rw [tsum_zero] at hT
  refine hT.congr fun n => ?_
  have hfs : Summable (f n) := Summable.of_norm_bounded hBsum (hbound n)
  have hfin : HasSum (fun i => if i ∈ J then Real.cos (φ * u n) else 0)
      (∑ i ∈ J, if i ∈ J then Real.cos (φ * u n) else 0) :=
    hasSum_sum_of_ne_finset_zero fun i hi => if_neg hi
  have hsumJ : (∑ i ∈ J, if i ∈ J then Real.cos (φ * u n) else 0) = J.card * Real.cos (φ * u n) := by
    rw [Finset.sum_congr rfl fun i hi => if_pos hi, Finset.sum_const, nsmul_eq_mul]
  have htf : ∑' i, f n i = Real.exp (-M * u n) * k Z.γ (S n) c := by
    simp only [hfdef]; rw [tsum_mul_left, k_eq_tsum_kterm]
  simp only [hp]
  rw [(hfs.hasSum.sub hfin).tsum_eq, htf, hsumJ]

/-- A centre generic at the width `S`: no tie between heights, no phase in `2πℤ`. -/
lemma exists_generic_phase (Z : Spectrum ι) (a b S : ℝ) (hab : a < b) (hS : S ≠ 0) :
    ∃ c ∈ Set.Ioo a b, (∀ i j, (Z.γ i).re ≠ (Z.γ j).re → ex Z.γ c i ≠ ex Z.γ c j) ∧
      ∀ (i : ι) (n : ℤ), (Z.γ i).im ≠ 0 →
        2 * ((Z.γ i).re - c) * (Z.γ i).im / S ^ 2 ≠ 2 * Real.pi * n := by
  haveI := countable_index Z
  set tie : ι × ι → ℝ := fun p =>
    ((Z.γ p.2).im ^ 2 - (Z.γ p.2).re ^ 2 - (Z.γ p.1).im ^ 2 + (Z.γ p.1).re ^ 2)
      / (2 * ((Z.γ p.1).re - (Z.γ p.2).re)) with htie
  set ph : ι × ℤ → ℝ := fun p =>
    (Z.γ p.1).re - Real.pi * p.2 * S ^ 2 / (Z.γ p.1).im with hph
  set B : Set ℝ := Set.range tie ∪ Set.range ph with hBdef
  have hB : B.Countable := (Set.countable_range _).union (Set.countable_range _)
  have hne : (Set.Ioo a b \ B).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty, Set.diff_eq_empty] at h
    have h1 := MeasureTheory.measure_mono (μ := MeasureTheory.volume) h
    rw [hB.measure_zero, Real.volume_Ioo] at h1
    simp at h1
    linarith
  obtain ⟨c, hc, hcB⟩ := hne
  refine ⟨c, hc, ?_, ?_⟩
  · intro i j hij h
    apply hcB
    refine Or.inl ⟨(i, j), ?_⟩
    have hd : (Z.γ i).re - (Z.γ j).re ≠ 0 := sub_ne_zero.mpr hij
    simp only [htie]
    unfold ex at h
    rw [div_eq_iff (mul_ne_zero two_ne_zero hd)]
    ring_nf at h ⊢
    linarith
  · intro i n hy h
    apply hcB
    refine Or.inr ⟨(i, n), ?_⟩
    have hS2 : S ^ 2 ≠ 0 := pow_ne_zero 2 hS
    rw [div_eq_iff hS2] at h
    have h' : ((Z.γ i).re - c) * (Z.γ i).im = Real.pi * n * S ^ 2 := by linarith
    simp only [hph]
    have e : Real.pi * n * S ^ 2 / (Z.γ i).im = (Z.γ i).re - c := by
      rw [div_eq_iff hy]; linarith
    rw [e]; ring

/-- **Theorem R, "more precisely"; Theorem C (ii); Implication I.** If a zero is off the line,
then for every `S > 0` there is a centre `c` with `k_{S/√n}(c) < 0` for infinitely many `n`. -/
theorem exists_k_below_frequently (Z : Spectrum ι) (i₀ : ι) (hi : (Z.γ i₀).im ≠ 0) (S : ℝ) (hS : 0 < S) :
    ∃ c : ℝ, ∀ B : ℝ, ∃ᶠ n : ℕ in atTop, k Z.γ (S / Real.sqrt n) c < B := by
  have hya : 0 < |(Z.γ i₀).im| := abs_pos.mpr hi
  obtain ⟨c, hc, hgen, hph⟩ := exists_generic_phase Z (Z.γ i₀).re ((Z.γ i₀).re + |(Z.γ i₀).im|) S
    (by linarith) hS.ne'
  have hpos : 0 < ex Z.γ c i₀ := by
    obtain ⟨h1, h2⟩ := hc
    have h3 : ((Z.γ i₀).re - c) ^ 2 < |(Z.γ i₀).im| ^ 2 := by nlinarith
    rw [sq_abs] at h3
    unfold ex; linarith
  obtain ⟨m, hm, hmax⟩ := exists_max Z c i₀ hpos
  have hy : (Z.γ m).im ≠ 0 := by
    intro h
    have := hm
    simp only [ex, h] at this
    nlinarith [sq_nonneg ((Z.γ m).re - c)]
  have hJ : ∀ i, ex Z.γ c i = ex Z.γ c m →
      (Z.γ i).re = (Z.γ m).re ∧ (Z.γ i).im ^ 2 = (Z.γ m).im ^ 2 := by
    intro i hie
    have hx : (Z.γ i).re = (Z.γ m).re := by
      by_contra hne; exact hgen i m hne hie
    refine ⟨hx, ?_⟩
    have := hie; simp only [ex, hx] at this; linarith
  obtain ⟨N, hN, hlim⟩ := dominant_tendsto Z c m hm hmax hJ
  have hS2 : 0 < S ^ 2 := by positivity
  set u : ℕ → ℝ := fun n => ((n : ℝ) + 1) / S ^ 2 with hu
  have hu_ge : ∀ n, 1 / S ^ 2 ≤ u n := fun n => by
    simp only [hu]
    exact div_le_div_of_nonneg_right (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) hS2.le
  have hutop : Tendsto u atTop atTop := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    simp only [hu, div_eq_mul_inv]
    exact h1.atTop_mul_const (by positivity)
  have hT := hlim u (1 / S ^ 2) (by positivity) hu_ge hutop
  set ψ := 2 * ((Z.γ m).re - c) * (Z.γ m).im / S ^ 2 with hψ
  have hψn : ∀ n : ℤ, ψ ≠ 2 * Real.pi * n := fun n => hph m n hy
  refine ⟨c, fun B => ?_⟩
  have small : Tendsto (fun n => Real.exp (-ex Z.γ c m * u n) * B) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp (hutop.const_mul_atTop_of_neg (neg_lt_zero.mpr hm))).mul_const B
  have hev := hT.eventually (Metric.ball_mem_nhds 0 (show (0 : ℝ) < 1 / 4 by norm_num))
  obtain ⟨A, hA⟩ := eventually_atTop.mp (hev.and (small.eventually (lt_mem_nhds (by norm_num : -(1/4:ℝ) < 0))))
  rw [frequently_atTop]
  intro K
  obtain ⟨n, hn1, hn2, hn3⟩ := cos_frequently ψ hψn (max K (A + 1))
  have hnK : K ≤ n := le_trans (le_max_left _ _) hn1
  have hnA : A + 1 ≤ n := le_trans (le_max_right _ _) hn1
  refine ⟨n, hnK, ?_⟩
  obtain ⟨q, rfl⟩ : ∃ q, n = q + 1 := ⟨n - 1, by omega⟩
  obtain ⟨hq,hB⟩ := hA q (by omega)
  simp only [Real.dist_eq, sub_zero] at hq
  rw [abs_lt] at hq
  have eS : (Real.sqrt (u q))⁻¹ = S / Real.sqrt ((q + 1 : ℕ) : ℝ) := by
    simp only [hu]
    rw [Real.sqrt_div (by positivity), Real.sqrt_sq hS.le, inv_div]
    push_cast
    rfl
  have ecos : 2 * ((Z.γ m).re - c) * (Z.γ m).im * u q = ((q + 1 : ℕ) : ℝ) * ψ := by
    simp only [hu, hψ]; push_cast; ring
  rw [eS, ecos] at hq
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hval : (N : ℝ) * Real.cos (((q + 1 : ℕ) : ℝ) * ψ) ≤ -1 / 2 := by nlinarith
  by_contra hcon
  push Not at hcon
  have scaled := mul_le_mul_of_nonneg_left hcon (Real.exp_pos (-ex Z.γ c m * u q)).le
  change -(1/4:ℝ) < Real.exp (-ex Z.γ c m * u q) * B at hB
  linarith only [scaled,hB,hq.2,hval]

/-- The zero-threshold consequence used by the existing callers. -/
theorem exists_k_neg_frequently (Z : Spectrum ι) (i₀ : ι) (hi : (Z.γ i₀).im ≠ 0) (S : ℝ) (hS : 0 < S) :
    ∃ c : ℝ, ∃ᶠ n : ℕ in atTop, k Z.γ (S / Real.sqrt n) c < 0 := by
  obtain ⟨c,h⟩ := exists_k_below_frequently Z i₀ hi S hS
  exact ⟨c,h 0⟩

/-- A centre-dependent eventual finite floor suffices, at one fixed starting
width. Both the floor and its starting index may depend on the centre. -/
theorem pure_of_pointwise_eventual_floor (Z : Spectrum ι) (S : ℝ) (hS : 0 < S)
    (floor : ∀ c : ℝ, ∃ B : ℝ, ∀ᶠ n : ℕ in atTop, B ≤ k Z.γ (S / Real.sqrt n) c) :
    Pure Z.γ := by
  intro i
  by_contra moved
  obtain ⟨c,below⟩ := exists_k_below_frequently Z i moved S hS
  obtain ⟨B,eventual⟩ := floor c
  obtain ⟨n,neg,low⟩ := ((below B).and_eventually eventual).exists
  exact (not_lt_of_ge low) neg


/-! ## Part III: Corollary T.1 -/

/-- The proof of `convergence`, along any sequence of widths: `u n = 1/S_n²`, `u n ≥ 1`, `u → ∞`. -/
theorem convergence_seq (Z : Spectrum ι) (δ γ₀ : ℝ) (hδ : 0 < δ) (hγ₀ : γ₀ ≠ 0)
    (hmax : ∀ i, |(Z.γ i).im| ≤ δ) (u : ℕ → ℝ) (hutop : Tendsto u atTop atTop) (hu1 : ∀ n, 1 ≤ u n) :
    Tendsto (fun n => Real.exp (-(δ ^ 2 * u n))
        * Q Z.γ (D (Real.sqrt (u n))⁻¹ γ₀ (Real.pi * (Real.sqrt (u n))⁻¹ ^ 2 / (2 * δ))))
      atTop (𝓝 (∑' i, if ((Z.γ i).re = γ₀ ∨ (Z.γ i).re = -γ₀) ∧ (Z.γ i).im ^ 2 = δ ^ 2
        then (-4 : ℝ) else 0)) := by
  classical
  have hupos : ∀ n, 0 < u n := fun n => lt_of_lt_of_le one_pos (hu1 n)
  have hy2 : ∀ i, (Z.γ i).im ^ 2 ≤ δ ^ 2 := fun i => by
    have := hmax i; nlinarith [abs_nonneg (Z.γ i).im, sq_abs (Z.γ i).im]
  set S : ℕ → ℝ := fun n => (Real.sqrt (u n))⁻¹ with hSdef
  have hSpos : ∀ n, 0 < S n := fun n => inv_pos.mpr (Real.sqrt_pos.mpr (hupos n))
  have hS2 : ∀ n, S n ^ 2 = (u n)⁻¹ := fun n => by
    simp only [hSdef]; rw [inv_pow, Real.sq_sqrt (hupos n).le]
  have hηn : ∀ n, Real.pi * S n ^ 2 / (2 * δ) = Real.pi / (2 * δ * u n) := fun n => by
    rw [hS2]; field_simp
  -- the normalised Gaussian `T p₀ s`
  set T : ℕ → ℂ → ℝ → ℝ → ℂ := fun n w p₀ s => Complex.exp (((-(u n / 2)) : ℝ)
      * ((w - ((p₀ + s * (Real.pi / (2 * δ * u n)) : ℝ) : ℂ)) ^ 2 + (δ : ℂ) ^ 2)) with hTdef
  have hgT : ∀ n (w : ℂ) (P : ℝ), ((Real.exp (-(δ ^ 2 * u n / 2)) : ℝ) : ℂ) * g (S n) (w - P)
      = Complex.exp (((-(u n / 2)) : ℝ) * ((w - (P : ℂ)) ^ 2 + (δ : ℂ) ^ 2)) := by
    intro n w P
    have hu' : ((u n : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hupos n).ne'
    have hSC : ((S n : ℝ) : ℂ) ^ 2 = ((u n : ℝ) : ℂ)⁻¹ := by exact_mod_cast hS2 n
    rw [g, Complex.ofReal_exp, ← Complex.exp_add, hSC]
    congr 1
    push_cast
    field_simp
    ring
  -- `H_n(i) = e^{−δ²u/2} D(γ_i)` as four normalised Gaussians
  set H : ℕ → ι → ℂ := fun n i => ((Real.exp (-(δ ^ 2 * u n / 2)) : ℝ) : ℂ)
      * D (S n) γ₀ (Real.pi * S n ^ 2 / (2 * δ)) (Z.γ i) with hHdef
  have hH : ∀ n i, H n i = T n (Z.γ i) γ₀ 1 + T n (Z.γ i) (-γ₀) (-1)
      - T n (Z.γ i) γ₀ (-1) - T n (Z.γ i) (-γ₀) 1 := by
    intro n i
    simp only [hHdef, hTdef, D, F, hηn]
    have e1 : Z.γ i + ((γ₀ + Real.pi / (2 * δ * u n) : ℝ) : ℂ)
        = Z.γ i - ((-γ₀ + -1 * (Real.pi / (2 * δ * u n)) : ℝ) : ℂ) := by push_cast; ring
    have e2 : Z.γ i + ((γ₀ - Real.pi / (2 * δ * u n) : ℝ) : ℂ)
        = Z.γ i - ((-γ₀ + 1 * (Real.pi / (2 * δ * u n)) : ℝ) : ℂ) := by push_cast; ring
    have e3 : Z.γ i - ((γ₀ + Real.pi / (2 * δ * u n) : ℝ) : ℂ)
        = Z.γ i - ((γ₀ + 1 * (Real.pi / (2 * δ * u n)) : ℝ) : ℂ) := by push_cast; ring
    have e4 : Z.γ i - ((γ₀ - Real.pi / (2 * δ * u n) : ℝ) : ℂ)
        = Z.γ i - ((γ₀ + -1 * (Real.pi / (2 * δ * u n)) : ℝ) : ℂ) := by push_cast; ring
    rw [e1, e2, e3, e4, mul_sub, mul_add, mul_add, hgT, hgT, hgT, hgT]
    ring
  -- the normalised smoothed density
  set f : ℕ → ι → ℝ := fun n i => ((H n i) ^ 2).re with hfdef
  have hfQ : ∀ n, ∑' i, f n i = Real.exp (-(δ ^ 2 * u n)) * Q Z.γ (D (S n) γ₀ (Real.pi * S n ^ 2 / (2 * δ))) := by
    intro n
    simp only [hfdef, hHdef, Q]
    rw [← tsum_mul_left]
    congr 1; funext i
    rw [mul_pow, ← Complex.ofReal_pow, Complex.re_ofReal_mul, ← Real.exp_nat_mul]
    congr 2; push_cast; ring
  -- pointwise limits
  set lim1 : ℂ → ℝ → ℝ → ℂ := fun w p₀ s => if w.re = p₀ ∧ w.im ^ 2 = δ ^ 2
      then Complex.exp (((s * w.im * Real.pi / (2 * δ)) : ℝ) * I) else 0 with hlim1
  have hT : ∀ i (p₀ s : ℝ), s ^ 2 = 1 →
      Filter.Tendsto (fun n => T n (Z.γ i) p₀ s) Filter.atTop (nhds (lim1 (Z.γ i) p₀ s)) :=
    fun i p₀ s hs => tendsto_T δ hδ u hutop hupos (Z.γ i) (hy2 i) p₀ s hs
  set Lh : ι → ℂ := fun i => lim1 (Z.γ i) γ₀ 1 + lim1 (Z.γ i) (-γ₀) (-1)
      - lim1 (Z.γ i) γ₀ (-1) - lim1 (Z.γ i) (-γ₀) 1 with hLh
  have hHlim : ∀ i, Filter.Tendsto (fun n => H n i) Filter.atTop (nhds (Lh i)) := by
    intro i
    simp_rw [hH]
    exact (((hT i γ₀ 1 (by norm_num)).add (hT i (-γ₀) (-1) (by norm_num))).sub
      (hT i γ₀ (-1) (by norm_num))).sub (hT i (-γ₀) 1 (by norm_num))
  set G : ι → ℝ := fun i => if ((Z.γ i).re = γ₀ ∨ (Z.γ i).re = -γ₀) ∧ (Z.γ i).im ^ 2 = δ ^ 2
      then -4 else 0 with hGdef
  have hLsq : ∀ i, ((Lh i) ^ 2).re = G i := by
    intro i
    simp only [hLh, hlim1, hGdef]
    have hθ : ∀ θ : ℝ, θ ^ 2 = (Real.pi / 2) ^ 2 → Real.cos (2 * θ) = -1 := by
      intro θ h
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h
      · rw [h, show 2 * (Real.pi / 2) = Real.pi by ring, Real.cos_pi]
      · rw [h, show 2 * -(Real.pi / 2) = -Real.pi by ring, Real.cos_neg, Real.cos_pi]
    by_cases h1 : (Z.γ i).re = γ₀ ∧ (Z.γ i).im ^ 2 = δ ^ 2
    · have h2 : ¬ ((Z.γ i).re = -γ₀ ∧ (Z.γ i).im ^ 2 = δ ^ 2) := fun h =>
        hγ₀ (by linarith [h1.1, h.1])
      rw [if_pos h1, if_neg h2, if_pos h1, if_neg h2, if_pos ⟨Or.inl h1.1, h1.2⟩]
      have e : (1 * (Z.γ i).im * Real.pi / (2 * δ)) = (Z.γ i).im * Real.pi / (2 * δ) := by ring
      have e' : (-1 * (Z.γ i).im * Real.pi / (2 * δ)) = -((Z.γ i).im * Real.pi / (2 * δ)) := by ring
      rw [e, e', add_zero, sub_zero, sq_exp_sub_exp, Complex.ofReal_re,
        hθ _ (by rw [div_pow, mul_pow, h1.2]; field_simp)]
      norm_num
    · by_cases h2 : (Z.γ i).re = -γ₀ ∧ (Z.γ i).im ^ 2 = δ ^ 2
      · rw [if_neg h1, if_pos h2, if_neg h1, if_pos h2, if_pos ⟨Or.inr h2.1, h2.2⟩]
        have e : (1 * (Z.γ i).im * Real.pi / (2 * δ)) = (Z.γ i).im * Real.pi / (2 * δ) := by ring
        have e' : (-1 * (Z.γ i).im * Real.pi / (2 * δ)) = -((Z.γ i).im * Real.pi / (2 * δ)) := by
          ring
        have hneg : ((0 : ℂ) + Complex.exp ((((-((Z.γ i).im * Real.pi / (2 * δ)))) : ℝ) * I) - 0
            - Complex.exp ((((Z.γ i).im * Real.pi / (2 * δ) : ℝ) : ℂ) * I)) ^ 2
            = (Complex.exp ((((Z.γ i).im * Real.pi / (2 * δ) : ℝ) : ℂ) * I)
              - Complex.exp ((((-((Z.γ i).im * Real.pi / (2 * δ)))) : ℝ) * I)) ^ 2 := by ring
        rw [e, e', hneg, sq_exp_sub_exp, Complex.ofReal_re,
          hθ _ (by rw [div_pow, mul_pow, h2.2]; field_simp)]
        norm_num
      · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2, if_neg (by tauto)]
        simp
  have hlim : ∀ i, Filter.Tendsto (fun n => f n i) Filter.atTop (nhds (G i)) := by
    intro i
    rw [← hLsq]
    exact ((Complex.continuous_re.comp (continuous_pow 2)).tendsto _).comp (hHlim i)
  -- domination
  set η₀ := Real.pi / (2 * δ) with hη₀
  have hη_le : ∀ n, Real.pi / (2 * δ * u n) ≤ η₀ := fun n => by
    simp only [hη₀]
    apply div_le_div_of_nonneg_left Real.pi_pos.le (by positivity)
    have := hu1 n
    nlinarith
  have hTnorm : ∀ n i (p₀ s : ℝ), s ^ 2 = 1 →
      ‖T n (Z.γ i) p₀ s‖ ≤ Real.exp (η₀ ^ 2 / 2) * Real.exp (-(((Z.γ i).re - p₀) ^ 2) * (1 / 4)) := by
    intro n i p₀ s hs
    simp only [hTdef]
    rw [Complex.norm_exp, re_arg, ← Real.exp_add, Real.exp_le_exp]
    have hun := hu1 n
    set e := s * (Real.pi / (2 * δ * u n))
    have he : e ^ 2 ≤ η₀ ^ 2 := by
      have h0 : 0 ≤ Real.pi / (2 * δ * u n) := by positivity
      have : e ^ 2 = (Real.pi / (2 * δ * u n)) ^ 2 := by simp only [e]; rw [mul_pow, hs, one_mul]
      rw [this]; exact pow_le_pow_left₀ h0 (hη_le n) 2
    have hsq : ((Z.γ i).re - p₀) ^ 2 / 2 - e ^ 2 ≤ ((Z.γ i).re - (p₀ + e)) ^ 2 := by
      nlinarith [sq_nonneg ((Z.γ i).re - p₀ - 2 * e)]
    have hyy := hy2 i
    -- `−(u/2)(d² − y² + δ²) ≤ −d²/2 · (u/2) ≤ η₀²/2 − (x − p₀)²/4`
    have hd : 0 ≤ ((Z.γ i).re - (p₀ + e)) ^ 2 := sq_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hsq (by positivity : (0:ℝ) ≤ u n / 2)]
  have hbound : ∀ n i, ‖f n i‖ ≤ 4 * (Real.exp (η₀ ^ 2 / 2)) ^ 2 * 4
      * (Real.exp (-(((Z.γ i).re - γ₀) ^ 2) * (1 / 4)) + Real.exp (-(((Z.γ i).re - -γ₀) ^ 2) * (1 / 4))) := by
    intro n i
    simp only [hfdef]
    rw [Real.norm_eq_abs]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_pow, hH]
    have b1 := hTnorm n i γ₀ 1 (by norm_num)
    have b2 := hTnorm n i (-γ₀) (-1) (by norm_num)
    have b3 := hTnorm n i γ₀ (-1) (by norm_num)
    have b4 := hTnorm n i (-γ₀) 1 (by norm_num)
    set A := Real.exp (η₀ ^ 2 / 2)
    set X := Real.exp (-(((Z.γ i).re - γ₀) ^ 2) * (1 / 4))
    set Y := Real.exp (-(((Z.γ i).re - -γ₀) ^ 2) * (1 / 4))
    have hX1 : X ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ((Z.γ i).re - γ₀)])
    have hY1 : Y ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ((Z.γ i).re - -γ₀)])
    have hn : ‖T n (Z.γ i) γ₀ 1 + T n (Z.γ i) (-γ₀) (-1) - T n (Z.γ i) γ₀ (-1)
        - T n (Z.γ i) (-γ₀) 1‖ ≤ 2 * A * (X + Y) := by
      have n1 := norm_sub_le (T n (Z.γ i) γ₀ 1 + T n (Z.γ i) (-γ₀) (-1) - T n (Z.γ i) γ₀ (-1))
        (T n (Z.γ i) (-γ₀) 1)
      have n2 := norm_sub_le (T n (Z.γ i) γ₀ 1 + T n (Z.γ i) (-γ₀) (-1)) (T n (Z.γ i) γ₀ (-1))
      have n3 := norm_add_le (T n (Z.γ i) γ₀ 1) (T n (Z.γ i) (-γ₀) (-1))
      nlinarith
    have hA : 0 ≤ A := (Real.exp_pos _).le
    have hXY : 0 ≤ X + Y := by positivity
    calc ‖T n (Z.γ i) γ₀ 1 + T n (Z.γ i) (-γ₀) (-1) - T n (Z.γ i) γ₀ (-1)
          - T n (Z.γ i) (-γ₀) 1‖ ^ 2 ≤ (2 * A * (X + Y)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hn 2
      _ = 4 * A ^ 2 * (X + Y) * (X + Y) := by ring
      _ ≤ 4 * A ^ 2 * (X + Y) * 4 := by
          apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 4 * A ^ 2 * 4 * (X + Y) := by ring
  have hsumb : Summable fun i => 4 * (Real.exp (η₀ ^ 2 / 2)) ^ 2 * 4
      * (Real.exp (-(((Z.γ i).re - γ₀) ^ 2) * (1 / 4))
        + Real.exp (-(((Z.γ i).re - -γ₀) ^ 2) * (1 / 4))) :=
    ((summable_gauss Z (1 / 4) γ₀ (by norm_num)).add
      (summable_gauss Z (1 / 4) (-γ₀) (by norm_num))).mul_left _
  have hTan := tendsto_tsum_of_dominated_convergence hsumb hlim
    (Filter.Eventually.of_forall (hbound ·))
  exact hTan.congr hfQ

/-- The same limit as `S → 0⁺`. -/
theorem convergence_tendsto (Z : Spectrum ι) (δ γ₀ : ℝ) (hδ : 0 < δ) (hγ₀ : γ₀ ≠ 0)
    (hmax : ∀ i, |(Z.γ i).im| ≤ δ) :
    Tendsto (fun S : ℝ => Real.exp (-(δ ^ 2 / S ^ 2))
        * Q Z.γ (D S γ₀ (Real.pi * S ^ 2 / (2 * δ))))
      (𝓝[>] 0) (𝓝 (∑' i, if ((Z.γ i).re = γ₀ ∨ (Z.γ i).re = -γ₀) ∧ (Z.γ i).im ^ 2 = δ ^ 2
        then (-4 : ℝ) else 0)) := by
  apply tendsto_of_seq_tendsto
  intro s hs
  have hs0 : Tendsto s atTop (𝓝 0) := tendsto_nhds_of_tendsto_nhdsWithin hs
  have hpos : ∀ᶠ n in atTop, 0 < s n := hs.eventually self_mem_nhdsWithin
  have hlt : ∀ᶠ n in atTop, s n < 1 := hs0.eventually (Iio_mem_nhds one_pos)
  have hsq : Tendsto (fun n => s n ^ 2) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using hs0.pow 2, ?_⟩
    filter_upwards [hpos] with n hn
    exact pow_pos hn 2
  have hinv : Tendsto (fun n => (s n ^ 2)⁻¹) atTop atTop := tendsto_inv_nhdsGT_zero.comp hsq
  set u : ℕ → ℝ := fun n => max (s n ^ 2)⁻¹ 1 with hu
  have hutop : Tendsto u atTop atTop := tendsto_atTop_mono (fun n => le_max_left _ _) hinv
  have hT := convergence_seq Z δ γ₀ hδ hγ₀ hmax u hutop (fun n => le_max_right _ _)
  refine hT.congr' ?_
  filter_upwards [hpos, hlt] with n h0 h1
  have h2 : s n ^ 2 ≤ 1 := by nlinarith
  have h3 : 0 < s n ^ 2 := pow_pos h0 2
  have hun : u n = (s n ^ 2)⁻¹ := max_eq_left ((one_le_inv₀ h3).mpr h2)
  have hr : (Real.sqrt (u n))⁻¹ = s n := by
    rw [hun, Real.sqrt_inv, Real.sqrt_sq h0.le, inv_inv]
  simp only [Function.comp]
  have e : δ ^ 2 * (s n ^ 2)⁻¹ = δ ^ 2 / s n ^ 2 := (div_eq_mul_inv _ _).symm
  rw [hr, hun, e]

/-! ### Multiplicities (proof of Theorem R, § 7.3) -/

lemma xi_one_sub (s : ℂ) : xi (1 - s) = xi s := by
  unfold xi
  rw [completedRiemannZeta₀_one_sub]
  ring

lemma order_xi_one_sub (s : ℂ) : analyticOrderAt xi (1 - s) = analyticOrderAt xi s := by
  have hg : AnalyticAt ℂ (fun z : ℂ => 1 - z) s := analyticAt_const.sub analyticAt_id
  have hd : deriv (fun z : ℂ => 1 - z) s ≠ 0 := by
    have h : HasDerivAt (fun z : ℂ => 1 - z) (-1) s := (hasDerivAt_id s).const_sub 1
    rw [h.deriv]
    norm_num
  have h := analyticOrderAt_comp_of_deriv_ne_zero (f := xi) hg hd
  have e : xi ∘ (fun z : ℂ => 1 - z) = xi := by
    funext z; exact xi_one_sub z
  rw [e] at h
  exact h.symm

lemma order_zeta_one_sub (s : ℂ) (h0 : 0 < s.re) (h1 : s.re < 1) :
    analyticOrderAt riemannZeta (1 - s) = analyticOrderAt riemannZeta s := by
  rw [analyticOrderAt_zeta_eq_xi (1 - s) (by simp; linarith) (by simp; linarith),
    analyticOrderAt_zeta_eq_xi s h0 h1, order_xi_one_sub]

lemma order_conj_le (s : ℂ) (hs : s ≠ 1) (n : ℕ)
    (h : (n : ℕ∞) ≤ analyticOrderAt riemannZeta s) :
    (n : ℕ∞) ≤ analyticOrderAt riemannZeta ((starRingEnd ℂ) s) := by
  have hs' : (starRingEnd ℂ) s ≠ 1 := by
    intro e
    apply hs
    have := congrArg (starRingEnd ℂ) e
    simpa using this
  have hA := ZetaSpectrum.analyticOnNhd_zeta s hs
  have hA' := ZetaSpectrum.analyticOnNhd_zeta ((starRingEnd ℂ) s) hs'
  rw [natCast_le_analyticOrderAt hA] at h
  rw [natCast_le_analyticOrderAt hA']
  obtain ⟨G, hG, hev⟩ := h
  have hconj : Tendsto (starRingEnd ℂ) (𝓝 ((starRingEnd ℂ) s)) (𝓝 s) := by
    have := Complex.continuous_conj.tendsto ((starRingEnd ℂ) s)
    simpa using this
  refine ⟨star ∘ G ∘ star, ?_, ?_⟩
  · rw [Complex.analyticAt_iff_eventually_differentiableAt]
    filter_upwards [hconj.eventually hG.eventually_analyticAt] with z hz
    have := hz.differentiableAt.star_star
    have e : star ((starRingEnd ℂ) z) = z := by simp
    rwa [e] at this
  · have hne : ∀ᶠ z in 𝓝 ((starRingEnd ℂ) s), (starRingEnd ℂ) z ≠ 1 :=
      hconj.eventually (isOpen_ne.mem_nhds hs)
    filter_upwards [hconj.eventually hev, hne] with z hz hz1
    have h1 := ZetaSpectrum.zeta_conj hz1
    rw [Complex.conj_conj] at h1
    rw [h1, hz]
    simp [map_mul, map_pow, map_sub, smul_eq_mul]

lemma order_conj (s : ℂ) (hs : s ≠ 1) :
    analyticOrderAt riemannZeta ((starRingEnd ℂ) s) = analyticOrderAt riemannZeta s := by
  have hs' : (starRingEnd ℂ) s ≠ 1 := by
    intro e
    apply hs
    have := congrArg (starRingEnd ℂ) e
    simpa using this
  apply le_antisymm
  · refine ENat.forall_natCast_le_iff_le.mp fun n hn => ?_
    have := order_conj_le _ hs' n hn
    simpa using this
  · exact ENat.forall_natCast_le_iff_le.mp fun n hn => order_conj_le s hs n hn

lemma card_fib (Z : Spectrum ι) (w : ℂ) (h : ZetaSpectrum.IsNT (1 / 2 + I * w)) :
    ((Nat.card {i // Z.γ i = w} : ℕ) : ℕ∞) = analyticOrderAt riemannZeta (1 / 2 + I * w) := by
  have hiff : ∀ i, (1 / 2 + I * Z.γ i = 1 / 2 + I * w) ↔ Z.γ i = w := by
    intro i
    constructor
    · intro e
      have : I * Z.γ i = I * w := add_left_cancel e
      exact mul_left_cancel₀ Complex.I_ne_zero this
    · intro e; rw [e]
  have hc : Nat.card {i // 1 / 2 + I * Z.γ i = 1 / 2 + I * w} = Nat.card {i // Z.γ i = w} :=
    Nat.card_congr (Equiv.subtypeEquivRight hiff)
  rw [← Z.mult _ h.1 h.2.1 h.2.2, hc]

/-- **Multiplicities (proof of Theorem R, § 7.3).** `γ` and `−γ` have the same multiplicity. -/
theorem card_fib_neg (Z : Spectrum ι) (w : ℂ) (h : ZetaSpectrum.IsNT (1 / 2 + I * w)) :
    Nat.card {i // Z.γ i = -w} = Nat.card {i // Z.γ i = w} := by
  have e : (1 : ℂ) / 2 + I * -w = 1 - (1 / 2 + I * w) := by ring
  have hN : ZetaSpectrum.IsNT (1 / 2 + I * -w) := by rw [e]; exact h.one_sub
  have h1 := card_fib Z (-w) hN
  have h2 := card_fib Z w h
  rw [e, order_zeta_one_sub _ h.2.1 h.2.2, ← h2] at h1
  exact_mod_cast h1

/-- **Multiplicities (proof of Theorem R, § 7.3).** `γ` and `γ̄` have the same multiplicity: `ρ` and `1 − ρ̄`. -/
theorem card_fib_conj (Z : Spectrum ι) (w : ℂ) (h : ZetaSpectrum.IsNT (1 / 2 + I * w)) :
    Nat.card {i // Z.γ i = (starRingEnd ℂ) w} = Nat.card {i // Z.γ i = w} := by
  have e : (1 : ℂ) / 2 + I * (starRingEnd ℂ) w = 1 - (starRingEnd ℂ) (1 / 2 + I * w) := by
    simp only [map_add, map_mul, Complex.conj_I, map_div₀, map_one, map_ofNat]
    ring
  have hc := h.conj
  have hN : ZetaSpectrum.IsNT (1 / 2 + I * (starRingEnd ℂ) w) := by rw [e]; exact hc.one_sub
  have h1 := card_fib Z _ hN
  have h2 := card_fib Z w h
  rw [e, order_zeta_one_sub _ hc.2.1 hc.2.2, order_conj _ h.ne_one, ← h2] at h1
  exact_mod_cast h1

/-! ### The count -/

open Classical in
/-- The indicator of the fibre over `w`. -/
def eFib (Z : Spectrum ι) (w : ℂ) (i : ι) : ℝ := if Z.γ i = w then 1 else 0

lemma hasSum_eFib (Z : Spectrum ι) (w : ℂ) : HasSum (eFib Z w) (Nat.card {i // Z.γ i = w}) := by
  classical
  have hfin : {i | Z.γ i = w}.Finite := by
    refine (finite_re_le Z |w.re|).subset fun i hi => ?_
    simp only [Set.mem_setOf_eq] at hi ⊢
    rw [hi]
  have hs : HasSum (eFib Z w) (∑ i ∈ hfin.toFinset, eFib Z w i) :=
    hasSum_sum_of_ne_finset_zero fun i hi => by
      simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq] at hi
      simp only [eFib]; rw [if_neg hi]
  have hc : (∑ i ∈ hfin.toFinset, eFib Z w i) = ((hfin.toFinset.card : ℕ) : ℝ) := by
    rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ)) fun i hi => by
      simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq] at hi
      simp only [eFib]; rw [if_pos hi]]
    simp
  have hn : Nat.card {i // Z.γ i = w} = hfin.toFinset.card := by
    have : Nat.card ↑{i | Z.γ i = w} = hfin.toFinset.card := by
      rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ hfin]
    exact this
  rw [hn, ← hc]
  exact hs

lemma ind4 (p q r s : Prop) [Decidable ((p ∨ q) ∧ (r ∨ s))] [Decidable p] [Decidable q]
    [Decidable r] [Decidable s] (h1 : ¬ (p ∧ q)) (h2 : ¬ (r ∧ s)) :
    (if (p ∨ q) ∧ (r ∨ s) then (-4 : ℝ) else 0)
      = -4 * ((if p then (if s then 1 else 0) else 0) + (if p then (if r then 1 else 0) else 0)
        + (if q then (if r then 1 else 0) else 0) + (if q then (if s then 1 else 0) else 0)) := by
  by_cases hp : p <;> by_cases hq : q <;> by_cases hr : r <;> by_cases hs : s <;> simp_all

/-- **Corollary T.1.** `Q_S(D_S) = −16 m M_S (1 + o(1))` as `S → 0⁺`, with
`m = #{i : γ_i = γ₀ − iδ}`, the multiplicity. -/
theorem witness_multiplicity_asymptotic (Z : Spectrum ι) (δ γ₀ : ℝ) (hδ : 0 < δ) (hγ₀ : γ₀ ≠ 0)
    (hmax : ∀ i, |(Z.γ i).im| ≤ δ) (hatt : ∃ i, Z.γ i = (γ₀ : ℂ) - (δ : ℂ) * I) :
    Tendsto (fun S : ℝ => Q Z.γ (D S γ₀ (Real.pi * S ^ 2 / (2 * δ)))
        / Real.exp ((δ ^ 2 - (Real.pi * S ^ 2 / (2 * δ)) ^ 2) / S ^ 2))
      (𝓝[>] 0) (𝓝 (-16 * (Nat.card {i // Z.γ i = (γ₀ : ℂ) - (δ : ℂ) * I} : ℝ))) := by
  classical
  obtain ⟨i₀, hi₀⟩ := hatt
  set w : ℂ := (γ₀ : ℂ) - (δ : ℂ) * I with hw
  have hNT : ZetaSpectrum.IsNT (1 / 2 + I * w) := by
    have hre : (1 / 2 + I * Z.γ i₀).re = 1 / 2 - (Z.γ i₀).im := re_rho _
    have hb := abs_lt.mp (Z.strip i₀)
    rw [← hi₀]
    exact ⟨Z.zero i₀, by rw [hre]; linarith, by rw [hre]; linarith⟩
  set m : ℝ := (Nat.card {i // Z.γ i = w} : ℝ) with hm
  have hconjNT : ZetaSpectrum.IsNT (1 / 2 + I * (starRingEnd ℂ) w) := by
    have e : (1 : ℂ) / 2 + I * (starRingEnd ℂ) w = 1 - (starRingEnd ℂ) (1 / 2 + I * w) := by
      simp only [map_add, map_mul, Complex.conj_I, map_div₀, map_one, map_ofNat]
      ring
    rw [e]; exact hNT.conj.one_sub
  have c2 : (Nat.card {i // Z.γ i = (starRingEnd ℂ) w} : ℝ) = m := by
    rw [hm, card_fib_conj Z w hNT]
  have c3 : (Nat.card {i // Z.γ i = -(starRingEnd ℂ) w} : ℝ) = m := by
    rw [card_fib_neg Z _ hconjNT, c2]
  have c4 : (Nat.card {i // Z.γ i = -w} : ℝ) = m := by
    rw [hm, card_fib_neg Z w hNT]
  have hS1 := hasSum_eFib Z w
  have hS2 := hasSum_eFib Z ((starRingEnd ℂ) w)
  have hS3 := hasSum_eFib Z (-(starRingEnd ℂ) w)
  have hS4 := hasSum_eFib Z (-w)
  rw [c2] at hS2
  rw [c3] at hS3
  rw [c4] at hS4
  have hG : (fun i => if ((Z.γ i).re = γ₀ ∨ (Z.γ i).re = -γ₀) ∧ (Z.γ i).im ^ 2 = δ ^ 2
      then (-4 : ℝ) else 0)
      = fun i => -4 * (eFib Z w i + eFib Z ((starRingEnd ℂ) w) i
        + eFib Z (-w) i + eFib Z (-(starRingEnd ℂ) w) i) := by
    funext i
    have hsq : (Z.γ i).im ^ 2 = δ ^ 2 ↔ ((Z.γ i).im = δ ∨ (Z.γ i).im = -δ) :=
      sq_eq_sq_iff_eq_or_eq_neg
    have hA : ∀ a b : ℝ, (if Z.γ i = (a : ℂ) + (b : ℂ) * I then (1 : ℝ) else 0)
        = if (Z.γ i).re = a then (if (Z.γ i).im = b then 1 else 0) else 0 := by
      intro a b
      by_cases h1 : (Z.γ i).re = a
      · by_cases h2 : (Z.γ i).im = b
        · have : Z.γ i = (a : ℂ) + (b : ℂ) * I := by
            rw [← h1, ← h2]; exact (Complex.re_add_im _).symm
          rw [if_pos this, if_pos h1, if_pos h2]
        · have : Z.γ i ≠ (a : ℂ) + (b : ℂ) * I := fun h => h2 (by rw [h]; simp)
          rw [if_neg this, if_pos h1, if_neg h2]
      · have : Z.γ i ≠ (a : ℂ) + (b : ℂ) * I := fun h => h1 (by rw [h]; simp)
        rw [if_neg this, if_neg h1]
    have e1 : w = (γ₀ : ℂ) + ((-δ : ℝ) : ℂ) * I := by rw [hw]; push_cast; ring
    have e2 : (starRingEnd ℂ) w = (γ₀ : ℂ) + (δ : ℂ) * I := by
      rw [hw]; simp [map_sub, map_mul, Complex.conj_I, Complex.conj_ofReal]
    have e3 : -(starRingEnd ℂ) w = ((-γ₀ : ℝ) : ℂ) + ((-δ : ℝ) : ℂ) * I := by rw [e2]; push_cast; ring
    have e4 : -w = ((-γ₀ : ℝ) : ℂ) + (δ : ℂ) * I := by rw [hw]; push_cast; ring
    have hne1 : ¬ ((Z.γ i).re = γ₀ ∧ (Z.γ i).re = -γ₀) := fun h => hγ₀ (by linarith [h.1, h.2])
    have hne2 : ¬ ((Z.γ i).im = δ ∧ (Z.γ i).im = -δ) := fun h => hδ.ne' (by linarith [h.1, h.2])
    have key := ind4 ((Z.γ i).re = γ₀) ((Z.γ i).re = -γ₀) ((Z.γ i).im = δ) ((Z.γ i).im = -δ) hne1 hne2
    simp only [hsq]
    rw [key]
    simp only [eFib]
    rw [e3, e4, e2, e1, hA, hA, hA, hA]
  have hsum := (((hS1.add hS2).add hS4).add hS3).mul_left (-4 : ℝ)
  have hL : (∑' i, if ((Z.γ i).re = γ₀ ∨ (Z.γ i).re = -γ₀) ∧ (Z.γ i).im ^ 2 = δ ^ 2
      then (-4 : ℝ) else 0) = -16 * m := by
    rw [hG, hsum.tsum_eq]; ring
  have hF := convergence_tendsto Z δ γ₀ hδ hγ₀ hmax
  rw [hL] at hF
  have hC : Tendsto (fun S : ℝ => Real.exp (Real.pi ^ 2 * S ^ 2 / (4 * δ ^ 2))) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous fun S : ℝ => Real.exp (Real.pi ^ 2 * S ^ 2 / (4 * δ ^ 2)) := by fun_prop
    have := hc.tendsto 0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div,
      Real.exp_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hmul := hF.mul hC
  rw [mul_one] at hmul
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with S hS
  have hS0 : S ≠ 0 := ne_of_gt hS
  have e : Real.exp ((δ ^ 2 - (Real.pi * S ^ 2 / (2 * δ)) ^ 2) / S ^ 2)
      = Real.exp (δ ^ 2 / S ^ 2) * Real.exp (-(Real.pi ^ 2 * S ^ 2 / (4 * δ ^ 2))) := by
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  rw [e, Real.exp_neg, Real.exp_neg]
  have h1 := (Real.exp_pos (δ ^ 2 / S ^ 2)).ne'
  have h2 := (Real.exp_pos (Real.pi ^ 2 * S ^ 2 / (4 * δ ^ 2))).ne'
  field_simp


/-! ### T.1, point 2: the extremal quadruplet -/

lemma D_eq_K (S γ₀ η : ℝ) (z : ℂ) : D S γ₀ η z = K S η (z - γ₀) - K S η (z + γ₀) := by
  have e1 : ∀ a b : ℂ, a - b - η = a - (b + η) := fun a b => by ring
  simp only [D, F, K]
  push_cast
  have h1 : z - (γ₀ : ℂ) - η = z - (γ₀ + η) := by ring
  have h2 : z - (γ₀ : ℂ) + η = z - (γ₀ - η) := by ring
  have h3 : z + (γ₀ : ℂ) - η = z + (γ₀ - η) := by ring
  have h4 : z + (γ₀ : ℂ) + η = z + (γ₀ + η) := by ring
  rw [h1, h2, h3, h4]
  ring

lemma g_neg (S : ℝ) (w : ℂ) : g S (-w) = g S w := by
  simp [g]

lemma g_conj (S : ℝ) (w : ℂ) : g S ((starRingEnd ℂ) w) = (starRingEnd ℂ) (g S w) := by
  simp only [g]
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, map_pow, map_neg, Complex.conj_ofReal, map_ofNat]

/-- `D_S` is even: the two heights contribute alike. -/
theorem D_neg (S γ₀ η : ℝ) (z : ℂ) : D S γ₀ η (-z) = D S γ₀ η z := by
  simp only [D, F]
  have h : ∀ c : ℂ, g S (-z - c) = g S (z + c) := fun c => by
    rw [← g_neg S (-z - c)]; congr 1; ring
  have h' : ∀ c : ℂ, g S (-z + c) = g S (z - c) := fun c => by
    rw [← g_neg S (-z + c)]; congr 1; ring
  rw [h, h', h, h']
  ring

/-- `D_S` is real on the real line: conjugate zeros contribute conjugate terms. -/
theorem D_conj (S γ₀ η : ℝ) (z : ℂ) :
    D S γ₀ η ((starRingEnd ℂ) z) = (starRingEnd ℂ) (D S γ₀ η z) := by
  simp only [D, F, map_sub, map_add, ← g_conj, Complex.conj_ofReal]

/-- **T.1, point 2.** At `γ₀ − iδ`, `|D_S² + 4M_S| ≤ 4M_S(2ε₁ + ε₁²)`, `ε₁ = e^{−2γ₀(γ₀−η)/S²}`. -/
theorem quadruplet_term (S δ γ₀ : ℝ) (hS : S ≠ 0) (hδ : 0 < δ) (hγ₀ : 0 < γ₀)
    (hη : Real.pi * S ^ 2 / (2 * δ) ≤ 2 * γ₀) :
    let η : ℝ := Real.pi * S ^ 2 / (2 * δ)
    let M : ℝ := Real.exp ((δ ^ 2 - η ^ 2) / S ^ 2)
    let ε : ℝ := Real.exp (-(2 * γ₀ * (γ₀ - η)) / S ^ 2)
    ‖D S γ₀ η ((γ₀ : ℂ) - (δ : ℂ) * I) ^ 2 + 4 * (M : ℂ)‖ ≤ 4 * M * (2 * ε + ε ^ 2) := by
  intro η M ε
  have hη0 : 0 ≤ η := by positivity
  set R : ℝ := Real.exp ((δ ^ 2 - η ^ 2) / (2 * S ^ 2)) with hR
  have hRM : R ^ 2 = M := by
    rw [hR, ← Real.exp_nat_mul]
    simp only [M]
    congr 1
    push_cast
    field_simp
  have hk : K S η (((-δ : ℝ) : ℂ) * I) = -2 * I * (R : ℂ) := kernel_at_thumb S δ hS hδ.ne'
  have e0 : (γ₀ : ℂ) - (δ : ℂ) * I - (γ₀ : ℂ) = ((-δ : ℝ) : ℂ) * I := by push_cast; ring
  have e1 : (γ₀ : ℂ) - (δ : ℂ) * I + (γ₀ : ℂ) = ((2 * γ₀ : ℝ) : ℂ) + ((-δ : ℝ) : ℂ) * I := by
    push_cast; ring
  set K' : ℂ := K S η (((2 * γ₀ : ℝ) : ℂ) + ((-δ : ℝ) : ℂ) * I) with hK'
  have hfar := norm_K_le_far S η (2 * γ₀) (-δ) hη0 (by
    rw [abs_of_pos (by positivity : (0 : ℝ) < 2 * γ₀)]; exact hη)
  rw [abs_of_pos (by positivity : (0 : ℝ) < 2 * γ₀)] at hfar
  have hsplit : Real.exp (((-δ) ^ 2 - (2 * γ₀ - η) ^ 2) / (2 * S ^ 2)) = R * ε := by
    rw [hR, ← Real.exp_add]
    congr 1
    field_simp
    ring
  rw [hsplit] at hfar
  have hRpos : 0 < R := Real.exp_pos _
  have hεpos : 0 < ε := Real.exp_pos _
  have hD : D S γ₀ η ((γ₀ : ℂ) - (δ : ℂ) * I) = -2 * I * (R : ℂ) - K' := by
    rw [D_eq_K, e0, e1, hk]
  have halg : (-2 * I * (R : ℂ) - K') ^ 2 + 4 * (M : ℂ) = 4 * I * (R : ℂ) * K' + K' ^ 2 := by
    have hI : I ^ 2 = -1 := Complex.I_sq
    have hMc : (M : ℂ) = (R : ℂ) ^ 2 := by rw [← hRM]; push_cast; ring
    rw [hMc]
    linear_combination (4 * (R : ℂ) ^ 2) * hI
  rw [hD, halg]
  have hn1 : ‖4 * I * (R : ℂ) * K'‖ = 4 * R * ‖K'‖ := by
    simp [Complex.norm_real, abs_of_pos hRpos]
  have hn2 : ‖K' ^ 2‖ = ‖K'‖ ^ 2 := norm_pow _ _
  have hK0 : 0 ≤ ‖K'‖ := norm_nonneg _
  have hb : ‖K'‖ ≤ 2 * (R * ε) := hfar
  have h2 : ‖K'‖ ^ 2 ≤ (2 * (R * ε)) ^ 2 := pow_le_pow_left₀ hK0 hb 2
  have h3 : 4 * R * ‖K'‖ ≤ 4 * R * (2 * (R * ε)) := by
    apply mul_le_mul_of_nonneg_left hb (by positivity)
  calc ‖4 * I * (R : ℂ) * K' + K' ^ 2‖ ≤ ‖4 * I * (R : ℂ) * K'‖ + ‖K' ^ 2‖ := norm_add_le _ _
    _ = 4 * R * ‖K'‖ + ‖K'‖ ^ 2 := by rw [hn1, hn2]
    _ ≤ 4 * R * (2 * (R * ε)) + (2 * (R * ε)) ^ 2 := add_le_add h3 h2
    _ = 4 * M * (2 * ε + ε ^ 2) := by rw [← hRM]; ring

/-- **T.1, point 2, assembled.** The four points `±γ₀ ± iδ`, each of multiplicity `m`, contribute
`−16 m M_S (1 + O(ε₁))`. -/
theorem quadruplet_sum (S δ γ₀ : ℝ) (m : ℕ) (hS : S ≠ 0) (hδ : 0 < δ) (hγ₀ : 0 < γ₀)
    (hη : Real.pi * S ^ 2 / (2 * δ) ≤ 2 * γ₀) :
    let η : ℝ := Real.pi * S ^ 2 / (2 * δ)
    let M : ℝ := Real.exp ((δ ^ 2 - η ^ 2) / S ^ 2)
    let ε : ℝ := Real.exp (-(2 * γ₀ * (γ₀ - η)) / S ^ 2)
    let w : ℂ := (γ₀ : ℂ) - (δ : ℂ) * I
    |(m : ℝ) * ((D S γ₀ η w ^ 2).re + (D S γ₀ η ((starRingEnd ℂ) w) ^ 2).re
        + (D S γ₀ η (-w) ^ 2).re + (D S γ₀ η (-(starRingEnd ℂ) w) ^ 2).re) + 16 * m * M|
      ≤ 16 * m * M * (2 * ε + ε ^ 2) := by
  intro η M ε w
  have h : ‖D S γ₀ η w ^ 2 + 4 * (M : ℂ)‖ ≤ 4 * M * (2 * ε + ε ^ 2) :=
    quadruplet_term S δ γ₀ hS hδ hγ₀ hη
  set z : ℂ := D S γ₀ η w with hz
  have h2 : D S γ₀ η ((starRingEnd ℂ) w) = (starRingEnd ℂ) z := D_conj S γ₀ η w
  have h3 : D S γ₀ η (-w) = z := D_neg S γ₀ η w
  have h4 : D S γ₀ η (-(starRingEnd ℂ) w) = (starRingEnd ℂ) z := by
    rw [D_neg, h2]
  have hre : (((starRingEnd ℂ) z) ^ 2).re = (z ^ 2).re := by
    rw [← map_pow, Complex.conj_re]
  rw [h2, h3, h4, hre]
  have hr : |(z ^ 2).re + 4 * M| ≤ 4 * M * (2 * ε + ε ^ 2) := by
    have e : (z ^ 2 + 4 * (M : ℂ)).re = (z ^ 2).re + 4 * M := by
      simp
    rw [← e]
    exact (Complex.abs_re_le_norm _).trans h
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have e2 : (m : ℝ) * ((z ^ 2).re + (z ^ 2).re + (z ^ 2).re + (z ^ 2).re) + 16 * m * M
      = (4 * m) * ((z ^ 2).re + 4 * M) := by
    ring
  rw [e2, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * m)]
  calc 4 * (m : ℝ) * |(z ^ 2).re + 4 * M| ≤ 4 * m * (4 * M * (2 * ε + ε ^ 2)) :=
        mul_le_mul_of_nonneg_left hr (by positivity)
    _ = 16 * m * M * (2 * ε + ε ^ 2) := by ring


end Topimatic.ConvergenceFull

