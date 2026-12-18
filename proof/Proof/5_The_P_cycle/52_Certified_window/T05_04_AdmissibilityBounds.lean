/- Principal attachment: T5; location: Proof.
Used by the 33 anchors: none; support of T5, imported by its link T05_08_Link (not a proved step of the path). -/
import Proof.«5_The_P_cycle».«52_Certified_window».T05_03_TrudgianCounts
import Proof.«5_The_P_cycle».«51_Barrier_for_upper_bounds».T04_08_WidthSign
import Proof.«5_The_P_cycle».«52_Certified_window».T05_02_PublishedInstances
import Proof.«1_Framework».T01_10_Equivalences

/-!
# Corollary Λ with fewer named hypotheses

The statements `TrudgianWindow.lambdaR_le_S_W_rs` and `lambdaR_le_S_N_rs` take `ExplicitFormula`,
`PlattTrudgian`, `TrudgianS`, `LowZeros` and numerical inequalities as arguments. This module removes
what can be removed.

* `lambdaR_le_nine`: `Λ_R ≤ 9` under `TrudgianS Z rsTheta trudE 28` only: no `PlattTrudgian`, no
  `LowZeros`, no numerical argument (`ExplicitFormula` is proved: `HandChain.explicitFormula_all`).
  - For `|c| ≤ 10³` (`k_pos_low`, which uses `TrudgianS` only): the zero gap places a zero within `62`
    of every `c`. Each zero with `|Re γ − c| ≤ 81` has a nonnegative term, because `|Im γ| < 1/2`.
    The zeros farther away are counted from `TrudgianS`: `#{|Re γ| ≤ T} ≤ (T + 28)²/6`.
  - For `|c| ≥ 10³` (`k_pos_high`): Theorem W at `S = 9` (`SignW.Phi_gt_half_of_ge_six`).
* `lowZeros_of_gap`: `LowZeros Z H γ₁ (28 + G(28)/2)` is a theorem for `γ₁ ≥ 62` and `H ≥ 62`, from
  `TrudgianS`. The certificate of the low zeros is needed only for `γ₁ < 62`.
* `lambdaR_le_S_W_noLow`: `lambdaR_le_S_W_rs` without `LowZeros` and without `hGt` (`γ₁ = 62`).
* `lambdaR_le_S_W_pub`, `lambdaR_le_S_N_pub`: at the published height `H = 3 000 175 332 800`, with
  `d₁ = μ* = 100` and `G₁ = 4`, the numerical arguments `hd₁`, `hμs`, `hstart`, `hG₁` and `hdom` are
  proved. What is left is `PlattTrudgian`, `TrudgianS`, and the sign of the bracket (`hbr`, or `htop`
  and `hslices` for `S_N`); `ExplicitFormula` is not needed (proved, `HandChain.explicitFormula_all`).
* `lambdaR_le_S_W_cert`: `d₁ = 100`, `γ₁ = 62`; left: `PlattTrudgian`, `TrudgianS`, and the three
  certified numbers `hG₁`, `hμs`, `hbr` at `H − μ*` (`G₁ = 3.11275`, `R = 0.9999967`, computed outside Lean).

No `sorry`, no `axiom`.
-/

open Topimatic Topimatic.Fine Topimatic.EmergenceBound Topimatic.EmergenceWPrime
  Topimatic.EmergenceAlign Topimatic.ThetaGap Topimatic.ThetaSlope Topimatic.TrudgianWindow

noncomputable section

namespace Topimatic.LambdaHyp

variable {ι : Type*}

/-! ## Counting the zeros from `TrudgianS` -/

/-- The mirror `γ ↦ −γ̄` matches `{0 < −Re γ ≤ T}` and `{0 < Re γ ≤ T}`, with multiplicity. -/
lemma neg_count_eq (Z : Spectrum ι) (T : ℝ) :
    ({i | 0 < -(Z.γ i).re ∧ -(Z.γ i).re ≤ T} : Set ι).ncard
      = ({i | 0 < (Z.γ i).re ∧ (Z.γ i).re ≤ T} : Set ι).ncard := by
  classical
  have hex : ∀ i, ∃ j, Z.γ j = mirror (Z.γ i) := fun i => by
    obtain ⟨j₁, h₁⟩ := Z.conj i
    obtain ⟨j₂, h₂⟩ := Z.neg j₁
    exact ⟨j₂, by rw [h₂, h₁, mirror]⟩
  have hfib : ∀ i, Nat.card {j // Z.γ j = mirror (Z.γ i)} = Nat.card {j // Z.γ j = Z.γ i} := by
    intro i
    have hNT := ConvergenceAlign.isNT_of_index Z i _ rfl
    rw [show mirror (Z.γ i) = -((starRingEnd ℂ) (Z.γ i)) from rfl,
      ConvergenceFull.card_fib_neg Z _ (ConvergenceAlign.isNT_conj _ hNT),
      ConvergenceFull.card_fib_conj Z _ hNT]
  have hA : ({i | 0 < -(Z.γ i).re ∧ -(Z.γ i).re ≤ T} : Set ι).Finite :=
    (finite_re_le Z T).subset fun i hi => by
      have h1 := hi.1; have h2 := hi.2
      show |(Z.γ i).re| ≤ T
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hB : ({i | 0 < (Z.γ i).re ∧ (Z.γ i).re ≤ T} : Set ι).Finite :=
    (finite_re_le Z T).subset fun i hi => by
      have h1 := hi.1; have h2 := hi.2
      show |(Z.γ i).re| ≤ T
      exact abs_le.mpr ⟨by linarith, h2⟩
  rw [Set.ncard_eq_toFinset_card _ hA, Set.ncard_eq_toFinset_card _ hB,
    card_eq_sum_fib Z hA.toFinset (fun i j hi hji => by
      simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq] at hi ⊢
      rw [hji]; exact hi),
    card_eq_sum_fib Z hB.toFinset (fun i j hi hji => by
      simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq] at hi ⊢
      rw [hji]; exact hi)]
  have himg : hB.toFinset.image Z.γ = (hA.toFinset.image Z.γ).image mirror := by
    rw [Finset.image_image]
    ext w'
    simp only [Finset.mem_image, Set.Finite.mem_toFinset, Set.mem_setOf_eq, Function.comp]
    constructor
    · rintro ⟨j, hj, rfl⟩
      obtain ⟨i, hi⟩ := hex j
      refine ⟨i, ?_, ?_⟩
      · rw [hi, mirror_re, neg_neg]; exact hj
      · rw [hi, mirror_mirror]
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨j, hj⟩ := hex i
      refine ⟨j, ?_, hj⟩
      rw [hj, mirror_re]; exact hi
  rw [himg, Finset.sum_image (fun a _ b _ h => mirror_injective h)]
  refine Finset.sum_congr rfl fun w hw => ?_
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
  exact (hfib i).symm

/-- `#{|Re γ| ≤ T} ≤ 2 N(T)`: no zero has height `0` (`re_ne_zero`). -/
lemma count_abs_le (Z : Spectrum ι) (T : ℝ) :
    (({i | |(Z.γ i).re| ≤ T} : Set ι).ncard : ℝ) ≤ 2 * (thmQV_N Z T : ℝ) := by
  set P := ({i | 0 < (Z.γ i).re ∧ (Z.γ i).re ≤ T} : Set ι) with hP
  set Q := ({i | 0 < -(Z.γ i).re ∧ -(Z.γ i).re ≤ T} : Set ι) with hQ
  have hsub : ({i | |(Z.γ i).re| ≤ T} : Set ι) ⊆ P ∪ Q := by
    intro i hi
    have h0 := re_ne_zero Z i
    have hi' := abs_le.mp (show |(Z.γ i).re| ≤ T from hi)
    rcases lt_or_gt_of_ne h0 with h | h
    · right; exact ⟨by linarith, by linarith⟩
    · left; exact ⟨h, hi'.2⟩
  have hPf : P.Finite := (finite_re_le Z T).subset fun i hi => by
    have h1 := hi.1; have h2 := hi.2
    show |(Z.γ i).re| ≤ T
    exact abs_le.mpr ⟨by linarith, h2⟩
  have hQf : Q.Finite := (finite_re_le Z T).subset fun i hi => by
    have h1 := hi.1; have h2 := hi.2
    show |(Z.γ i).re| ≤ T
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have h1 : ({i | |(Z.γ i).re| ≤ T} : Set ι).ncard ≤ P.ncard + Q.ncard :=
    (Set.ncard_le_ncard hsub (hPf.union hQf)).trans (Set.ncard_union_le P Q)
  have hQP : Q.ncard = P.ncard := neg_count_eq Z T
  have h2 : ((({i | |(Z.γ i).re| ≤ T} : Set ι).ncard : ℕ) : ℝ) ≤ (P.ncard : ℝ) + Q.ncard := by
    exact_mod_cast h1
  rw [hQP] at h2
  have hN : (thmQV_N Z T : ℝ) = P.ncard := rfl
  linarith

lemma rsTheta_zero : rsTheta 0 = 0 := by simp [rsTheta]

/-- `ϑ(T) ≤ π D(T) T` for `T ≥ ½`. -/
lemma rsTheta_le {T : ℝ} (hT : 1 / 2 ≤ T) : rsTheta T ≤ Real.pi * (slopeD T * T) := by
  have hd := fun t => rsTheta_hasDeriv t
  have key := (convex_Icc (0 : ℝ) T).image_sub_le_mul_sub_of_deriv_le (f := rsTheta)
    (C := Real.pi * slopeD T)
    (fun t _ => (hd t).continuousAt.continuousWithinAt)
    (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      rw [(hd t).deriv]
      have ht' := interior_subset ht
      exact ThetaSlope.deriv_le (by linarith [ht'.1]) (by linarith [ht'.2]) hT)
    0 ⟨le_rfl, by linarith⟩ T ⟨by linarith, le_rfl⟩ (by linarith)
  simp only [rsTheta_zero, sub_zero] at key
  rw [← mul_assoc]; exact key

/-- `N(T) ≤ T²/12` for `T ≥ 28`, from `TrudgianS`. -/
lemma N_le (Z : Spectrum ι) (hTS : TrudgianS Z rsTheta trudE 28) {T : ℝ} (hT : 28 ≤ T) :
    (thmQV_N Z T : ℝ) ≤ T ^ 2 / 12 := by
  have hπ := Real.pi_pos
  have hπ3 := Real.pi_gt_three
  have hT0 : 0 < T := by linarith
  have h1 := (abs_le.mp (hTS.bound T hT)).2
  have h2 := rsTheta_le (T := T) (by linarith)
  have h4 : rsTheta T / Real.pi ≤ slopeD T * T := by rw [div_le_iff₀ hπ]; linarith
  have h3 := slopeD_le (b := T) (by linarith)
  have hq : 1 ≤ T / (2 * Real.pi) := by rw [le_div_iff₀ (by positivity)]; linarith [Real.pi_lt_d2]
  have h5 : Real.log (T / (2 * Real.pi)) ≤ T / 6 := by
    have := Real.log_le_sub_one_of_pos (show 0 < T / (2 * Real.pi) by positivity)
    have : T / (2 * Real.pi) ≤ T / 6 := div_le_div_of_nonneg_left hT0.le (by norm_num) (by linarith)
    linarith
  have h6 : 1 / (2 * Real.pi) * Real.log (T / (2 * Real.pi)) ≤ T / 36 := by
    calc 1 / (2 * Real.pi) * Real.log (T / (2 * Real.pi)) ≤ 1 / 6 * (T / 6) :=
          mul_le_mul (one_div_le_one_div_of_le (by norm_num) (by linarith)) h5
            (Real.log_nonneg hq) (by norm_num)
      _ = T / 36 := by ring
  have h7 : slopeD T * T ≤ (T / 36 + 1 / 2) * T :=
    mul_le_mul_of_nonneg_right (by linarith) hT0.le
  have hl : Real.log T ≤ T - 1 := Real.log_le_sub_one_of_pos hT0
  have hl0 : 0 < Real.log T := Real.log_pos (by linarith)
  have hll : Real.log (Real.log T) ≤ Real.log T - 1 := Real.log_le_sub_one_of_pos hl0
  have hE : trudE T ≤ 0.39 * T + 2.51 := by unfold trudE; linarith
  have hfin : (thmQV_N Z T : ℝ) ≤ 1 + (T / 36 + 1 / 2) * T + (0.39 * T + 2.51) := by linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hT) (sub_nonneg.mpr hT)]

/-- **The count of zeros of height `≤ T`**: `#{|Re γ| ≤ T} ≤ (T + 28)²/6` for `T ≥ 0`. -/
theorem count_le (Z : Spectrum ι) (hTS : TrudgianS Z rsTheta trudE 28) {T : ℝ} (hT : 0 ≤ T) :
    (({i | |(Z.γ i).re| ≤ T} : Set ι).ncard : ℝ) ≤ (T + 28) ^ 2 / 6 := by
  have hsub : ({i | |(Z.γ i).re| ≤ T} : Set ι) ⊆ {i | |(Z.γ i).re| ≤ T + 28} :=
    fun i hi => by
      have := hi
      show |(Z.γ i).re| ≤ T + 28
      exact le_trans this (by linarith)
  have h1 : (({i | |(Z.γ i).re| ≤ T} : Set ι).ncard : ℝ)
      ≤ (({i | |(Z.γ i).re| ≤ T + 28} : Set ι).ncard : ℝ) := by
    exact_mod_cast Set.ncard_le_ncard hsub (finite_re_le Z _)
  have h2 := count_abs_le Z (T + 28)
  have h3 := N_le Z hTS (T := T + 28) (by linarith)
  linarith

/-! ## A zero near every centre -/

lemma log_28_ge : (1.386 : ℝ) ≤ Real.log (28 / (2 * Real.pi)) := by
  have h4 : (4 : ℝ) ≤ 28 / (2 * Real.pi) := by
    rw [le_div_iff₀ (by positivity)]; linarith [Real.pi_lt_d2]
  have h := Real.log_le_log (by norm_num) h4
  have h2 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have := Real.log_two_gt_d9
  linarith

lemma trudE_28_le : trudE 28 ≤ 3.3 := by
  have h32 : Real.log 28 ≤ Real.log 32 := Real.log_le_log (by norm_num) (by norm_num)
  have h5 : Real.log 32 = 5 * Real.log 2 := by
    rw [show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow]; norm_num
  have hl2 := Real.log_two_lt_d9
  have hl0 : 0 < Real.log 28 := Real.log_pos (by norm_num)
  have hl4 : Real.log (Real.log 28) ≤ Real.log 4 := Real.log_le_log hl0 (by linarith)
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  unfold trudE
  norm_num at hl2 ⊢
  linarith

lemma trudE_28_nonneg : 0 ≤ trudE 28 := by
  have hl0 : 0 < Real.log 28 := Real.log_pos (by norm_num)
  have hl1 : 0 ≤ Real.log (Real.log 28) := by
    apply Real.log_nonneg
    rw [Real.le_log_iff_exp_le (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  unfold trudE
  positivity

/-- `G(28) ≤ 34`. -/
lemma trudG_28_le : trudG 28 ≤ 34 := by
  have hL := log_28_ge
  have hE := trudE_28_le
  have hE0 := trudE_28_nonneg
  have hπE : Real.pi * trudE 28 ≤ 3.15 * 3.3 :=
    mul_le_mul (le_of_lt Real.pi_lt_d2) hE hE0 (by norm_num)
  unfold trudG
  rw [div_le_iff₀ (by linarith)]
  nlinarith

lemma gap_rs (Z : Spectrum ι) (hTS : TrudgianS Z rsTheta trudE 28) (H : ℝ) :
    ZeroGap Z trudG 28 H :=
  thmQV_zeroGap Z hTS (thetaIncrement_rs H)
    (fun _ hT => (trudG_pos (lt_of_lt_of_le two_pi_lt hT)).le)

/-- **A zero within `62` of every centre**, from `TrudgianS` (the zero gap from `t_G = 28`). -/
theorem zero_near (Z : Spectrum ι) (hTS : TrudgianS Z rsTheta trudE 28) (c : ℝ) :
    ∃ i, |(Z.γ i).re - c| ≤ 62 := by
  have hG := trudG_28_le
  have hG0 : 0 < trudG 28 := trudG_pos two_pi_lt
  have hpos : ∀ c : ℝ, 0 ≤ c → ∃ i, |(Z.γ i).re - c| ≤ 62 := by
    intro c hc
    rcases le_or_gt c 45 with h | h
    · obtain ⟨i, h1, h2⟩ := (gap_rs Z hTS (c + 100)).gap 28 le_rfl (by linarith)
      exact ⟨i, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    · have hT : (28 : ℝ) ≤ c - 17 := by linarith
      have hGT : trudG (c - 17) ≤ trudG 28 :=
        trudG_antitone two_pi_lt (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hT) hT
      have hGT0 : 0 < trudG (c - 17) := trudG_pos (lt_of_lt_of_le two_pi_lt hT)
      obtain ⟨i, h1, h2⟩ := (gap_rs Z hTS (c + 100)).gap (c - 17) hT (by linarith)
      exact ⟨i, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  rcases le_total 0 c with hc | hc
  · exact hpos c hc
  · obtain ⟨i, hi⟩ := hpos (-c) (by linarith)
    obtain ⟨j, hj⟩ := Z.neg i
    refine ⟨j, ?_⟩
    rw [hj, Complex.neg_re, show -(Z.γ i).re - c = -((Z.γ i).re - -c) by ring, abs_neg]
    exact hi

/-! ## Positivity at `S = 9` for `|c| ≤ 10³`, from `TrudgianS` only -/

lemma kterm_nine (Z : Spectrum ι) (c : ℝ) (i : ι) :
    kterm Z.γ 9 c i = Real.exp (((Z.γ i).im ^ 2 - ((Z.γ i).re - c) ^ 2) / 81)
      * Real.cos (2 * ((Z.γ i).re - c) * (Z.γ i).im / 81) := by
  rw [kterm_eq _ _ _ (by norm_num : (9 : ℝ) ≠ 0), show (9 : ℝ) ^ 2 = 81 by norm_num]
  rfl

lemma cos_ge_half {x : ℝ} (hx : |x| ≤ 1) : 1 / 2 ≤ Real.cos x := by
  have h := Real.one_sub_sq_div_two_le_cos (x := x)
  have : x ^ 2 ≤ 1 := by
    rw [← sq_abs]; nlinarith [abs_nonneg x]
  linarith

lemma arg_le (Z : Spectrum ι) (c : ℝ) (i : ι) {M : ℝ} (hM : |(Z.γ i).re - c| ≤ M) :
    |2 * ((Z.γ i).re - c) * (Z.γ i).im / 81| ≤ M / 81 := by
  have hb := Z.strip i
  rw [abs_div, abs_mul, abs_mul, abs_two, show |(81 : ℝ)| = 81 by norm_num]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  have h0 := abs_nonneg ((Z.γ i).re - c)
  have h1 := abs_nonneg (Z.γ i).im
  have := mul_le_mul hM hb.le h1 (by linarith)
  nlinarith

/-- A zero at distance `≤ 81` contributes a nonnegative term. -/
lemma kterm_nonneg_near (Z : Spectrum ι) (c : ℝ) (i : ι) (h : |(Z.γ i).re - c| ≤ 81) :
    0 ≤ kterm Z.γ 9 c i := by
  rw [kterm_nine]
  have := cos_ge_half (le_trans (arg_le Z c i h) (by norm_num))
  exact mul_nonneg (Real.exp_pos _).le (by linarith)

/-- A zero at distance `≤ 62` contributes at least `½ e^{−62²/81}`. -/
lemma kterm_ge_near (Z : Spectrum ι) (c : ℝ) (i : ι) (h : |(Z.γ i).re - c| ≤ 62) :
    1 / 2 * Real.exp (-3844 / 81) ≤ kterm Z.γ 9 c i := by
  rw [kterm_nine]
  have hcos := cos_ge_half (le_trans (arg_le Z c i h) (by norm_num))
  have hsq : ((Z.γ i).re - c) ^ 2 ≤ 3844 := by
    have := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs] at this; norm_num at this; linarith
  have hexp : Real.exp (-3844 / 81) ≤ Real.exp (((Z.γ i).im ^ 2 - ((Z.γ i).re - c) ^ 2) / 81) := by
    apply Real.exp_le_exp.mpr
    apply div_le_div_of_nonneg_right _ (by norm_num)
    nlinarith [sq_nonneg (Z.γ i).im]
  calc 1 / 2 * Real.exp (-3844 / 81)
      = Real.exp (-3844 / 81) * (1 / 2) := by ring
    _ ≤ Real.exp (((Z.γ i).im ^ 2 - ((Z.γ i).re - c) ^ 2) / 81)
          * Real.cos (2 * ((Z.γ i).re - c) * (Z.γ i).im / 81) :=
        mul_le_mul hexp hcos (by norm_num) (Real.exp_pos _).le

/-- `(A + x)² ≤ A² eˣ` for `A ≥ 2`, `x ≥ 0`. -/
lemma sq_le_exp {A x : ℝ} (hA : 2 ≤ A) (hx : 0 ≤ x) : (A + x) ^ 2 ≤ A ^ 2 * Real.exp x := by
  have hA0 : 0 < A := by linarith
  have h1 : A + x ≤ A * Real.exp (x / A) := by
    have h := Real.add_one_le_exp (x / A)
    have e : A * (x / A) = x := by field_simp
    calc A + x = A * (x / A + 1) := by rw [mul_add, e, mul_one]; ring
      _ ≤ A * Real.exp (x / A) := mul_le_mul_of_nonneg_left h hA0.le
  have h2 : Real.exp (x / A) ≤ Real.exp (x / 2) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_left hx (by norm_num) hA)
  have h3 : A + x ≤ A * Real.exp (x / 2) := h1.trans (mul_le_mul_of_nonneg_left h2 hA0.le)
  have h4 : (A + x) ^ 2 ≤ (A * Real.exp (x / 2)) ^ 2 := pow_le_pow_left₀ (by linarith) h3 2
  have e : (A * Real.exp (x / 2)) ^ 2 = A ^ 2 * Real.exp x := by
    rw [mul_pow, sq (Real.exp (x / 2)), ← Real.exp_add]; congr 2; ring
  linarith

/-- **`k₉(c) > 0` for `|c| ≤ 10³`, from `TrudgianS` alone** (no `PlattTrudgian`, no `LowZeros`,
no explicit formula). -/
theorem k_pos_low (Z : Spectrum ι) (hTS : TrudgianS Z rsTheta trudE 28) {c : ℝ}
    (hc : |c| ≤ 1000) : 0 < k Z.γ 9 c := by
  classical
  obtain ⟨i₀, hi₀⟩ := zero_near Z hTS c
  have hVf : ({i | |(Z.γ i).re - c| ≤ 81} : Set ι).Finite :=
    (finite_re_le Z (|c| + 81)).subset fun i hi => by
      have h := hi
      have h' := abs_sub_abs_le_abs_sub (Z.γ i).re c
      show |(Z.γ i).re| ≤ |c| + 81
      have : |(Z.γ i).re - c| ≤ 81 := h
      linarith
  set V := hVf.toFinset with hVdef
  have hks := thmQV_summable_kterm Z (by norm_num : (0 : ℝ) < 9) c
  rw [k_split Z.γ 9 c V hks]
  -- the near zeros
  have hi₀V : i₀ ∈ V := by
    rw [hVdef, Set.Finite.mem_toFinset]; show |(Z.γ i₀).re - c| ≤ 81; linarith
  have hVpos : ∀ i ∈ V, 0 ≤ kterm Z.γ 9 c i := fun i hi => by
    rw [hVdef, Set.Finite.mem_toFinset] at hi
    exact kterm_nonneg_near Z c i hi
  have hfirst : 1 / 2 * Real.exp (-3844 / 81) ≤ ∑ i ∈ V, kterm Z.γ 9 c i :=
    (kterm_ge_near Z c i₀ hi₀).trans (Finset.single_le_sum hVpos hi₀V)
  -- the far zeros
  set A := |c| + 110 with hAdef
  have hA2 : 2 ≤ A := by rw [hAdef]; linarith [abs_nonneg c]
  set C := A ^ 2 / 6 with hCdef
  set K := Real.exp (1 / 324 - 81) with hKdef
  set r := Real.exp (-1) with hrdef
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := by have := Real.exp_neg_one_lt_d9; rw [hrdef]; linarith
  have hrh : r ≤ 1 / 2 := by have := Real.exp_neg_one_lt_d9; rw [hrdef]; linarith
  have hC0 : 0 ≤ C := by positivity
  have hK0 : 0 ≤ K := (Real.exp_pos _).le
  set ρ : ι → ℝ := fun i => |(Z.γ i).re - c| with hρ
  have hwin : ∀ n : ℕ, ({i | (81 : ℝ) + n ≤ ρ i ∧ ρ i ≤ 81 + n + 1} : Set ι)
      ⊆ {i | |(Z.γ i).re| ≤ |c| + 82 + n} := fun n i hi => by
    have h2 := hi.2
    have h' := abs_sub_abs_le_abs_sub (Z.γ i).re c
    show |(Z.γ i).re| ≤ |c| + 82 + n
    have : |(Z.γ i).re - c| ≤ 81 + n + 1 := h2
    linarith
  have hfin : ∀ n : ℕ, ({i | (81 : ℝ) + n ≤ ρ i ∧ ρ i ≤ 81 + n + 1} : Set ι).Finite :=
    fun n => (finite_re_le Z _).subset (hwin n)
  have hcnt : ∀ n : ℕ, (({i | (81 : ℝ) + n ≤ ρ i ∧ ρ i ≤ 81 + n + 1} : Set ι).ncard : ℝ)
      ≤ (fun x => C * Real.exp (x - 81)) (81 + n) := by
    intro n
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h1 : (({i | (81 : ℝ) + n ≤ ρ i ∧ ρ i ≤ 81 + n + 1} : Set ι).ncard : ℝ)
        ≤ (({i | |(Z.γ i).re| ≤ |c| + 82 + n} : Set ι).ncard : ℝ) := by
      exact_mod_cast Set.ncard_le_ncard (hwin n) (finite_re_le Z _)
    have h2 := count_le Z hTS (T := |c| + 82 + n) (by positivity)
    have h3 := sq_le_exp hA2 hn
    have e : |c| + 82 + n + 28 = A + n := by rw [hAdef]; ring
    rw [e] at h2
    show _ ≤ C * Real.exp (81 + n - 81)
    rw [show (81 : ℝ) + n - 81 = n by ring, hCdef]
    have : (A + n) ^ 2 / 6 ≤ A ^ 2 * Real.exp n / 6 := by linarith
    calc _ ≤ (A + n) ^ 2 / 6 := h1.trans h2
      _ ≤ A ^ 2 * Real.exp n / 6 := this
      _ = A ^ 2 / 6 * Real.exp n := by ring
  have hw : ∀ n : ℕ, 0 ≤ K * Real.exp (-(2 * (n : ℝ))) := fun n => by positivity
  have e : ∀ n : ℕ, (fun x => C * Real.exp (x - 81)) (81 + n) * (K * Real.exp (-(2 * (n : ℝ))))
      = (C * K) * r ^ n := by
    intro n
    have h : Real.exp (81 + (n : ℝ) - 81) * Real.exp (-(2 * (n : ℝ))) = Real.exp (n * -1) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hrdef, ← Real.exp_nat_mul, ← h]
    ring
  have hsum : Summable (fun n : ℕ =>
      (fun x => C * Real.exp (x - 81)) (81 + n) * (K * Real.exp (-(2 * (n : ℝ))))) :=
    ((summable_geometric_of_lt_one hr0 hr1).mul_left (C * K)).congr fun n => (e n).symm
  have htot : ∑' n : ℕ, (fun x => C * Real.exp (x - 81)) (81 + n) * (K * Real.exp (-(2 * (n : ℝ))))
      ≤ 2 * (C * K) := by
    rw [tsum_congr e, tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
    have h1r : 0 < 1 - r := by linarith
    have : (1 - r)⁻¹ ≤ 2 := by
      rw [← one_div, div_le_iff₀ h1r]; linarith
    have hCK : 0 ≤ C * K := mul_nonneg hC0 hK0
    nlinarith
  have hφ : ∀ i (n : ℕ), (81 : ℝ) + n ≤ ρ i →
      |kterm Z.γ 9 c i| ≤ K * Real.exp (-(2 * (n : ℝ))) := by
    intro i n hin
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hd : (81 : ℝ) + n ≤ |(Z.γ i).re - c| := hin
    have hsq : (81 + (n : ℝ)) ^ 2 ≤ ((Z.γ i).re - c) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hd 2
      rwa [sq_abs] at this
    refine (thmQV_abs_kterm_le Z (by norm_num : (0 : ℝ) < 9) c i).trans ?_
    rw [hKdef, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    rw [show (9 : ℝ) ^ 2 = 81 by norm_num, div_le_iff₀ (by norm_num)]
    nlinarith [sq_nonneg (n : ℝ)]
  have htail : ∑' j : ↑((V : Set ι)ᶜ), |kterm Z.γ 9 c j| ≤ 2 * (C * K) := by
    refine Real.tsum_le_of_sum_le (fun _ => abs_nonneg _) fun u => ?_
    refine ((Finset.sum_map u (Function.Embedding.subtype _)
      (fun i => |kterm Z.γ 9 c i|)).symm).trans_le ?_
    set t := u.map (Function.Embedding.subtype _)
    have ht : ∀ i ∈ t, (81 : ℝ) ≤ ρ i := fun i hi => by
      obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hi
      have hj := j.2
      simp only [hVdef, Set.mem_compl_iff, Finset.mem_coe, Set.Finite.mem_toFinset,
        Set.mem_setOf_eq, not_le] at hj
      exact hj.le
    have h := thmQV_fiber_sum ρ 81 (fun x => C * Real.exp (x - 81))
      (fun n => K * Real.exp (-(2 * (n : ℝ)))) hfin hcnt hw hsum
      (fun i => |kterm Z.γ 9 c i|) hφ t ht
    exact h.trans htot
  have hsc : Summable (fun j : ↑((V : Set ι)ᶜ) => kterm Z.γ 9 c j) := hks.subtype _
  have hneg' : -(∑' j : ↑((V : Set ι)ᶜ), |kterm Z.γ 9 c j|)
      ≤ ∑' j : ↑((V : Set ι)ᶜ), kterm Z.γ 9 c j := by
    rw [← tsum_neg]; exact hsc.abs.neg.tsum_le_tsum (fun j => neg_abs_le _) hsc
  -- the comparison: `4C < e^{X}`, `X = 81 − 1/324 − 3844/81 ≥ 20`
  have hC : C ≤ 205350 := by
    have : A ≤ 1110 := by rw [hAdef]; linarith
    have := pow_le_pow_left₀ (by linarith) this 2
    rw [hCdef]; norm_num at this ⊢; linarith
  have h20 : (2 : ℝ) ^ 20 ≤ Real.exp 20 := by
    have h := Real.exp_one_pow 20
    have h2 : (2 : ℝ) ^ 20 ≤ Real.exp 1 ^ 20 :=
      pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) 20
    rw [h] at h2; push_cast at h2; exact h2
  have hX : Real.exp 20 ≤ Real.exp (-3844 / 81 - (1 / 324 - 81)) :=
    Real.exp_le_exp.mpr (by norm_num)
  have hsplit : Real.exp (-3844 / 81) = K * Real.exp (-3844 / 81 - (1 / 324 - 81)) := by
    rw [hKdef, ← Real.exp_add]; congr 1; ring
  have hKpos : 0 < K := Real.exp_pos _
  have hcmp : 2 * (C * K) < 1 / 2 * Real.exp (-3844 / 81) := by
    rw [hsplit]
    have h4C : 4 * C < Real.exp (-3844 / 81 - (1 / 324 - 81)) := by norm_num at h20; linarith
    nlinarith
  linarith

/-! ## Positivity at `S = 9` for `|c| ≥ 10³`: Theorem W -/

/-- **`k₉(c) > 0` for `|c| ≥ 10³`**, under the explicit formula (Theorem W, `BinetBound` proved). -/
theorem k_pos_high (Z : Spectrum ι) (hEF : ExplicitFormula Z) {c : ℝ} (hc : 1000 ≤ |c|) :
    0 < k Z.γ 9 c := by
  have hpos : ∀ c : ℝ, 1000 ≤ c → 0 < k Z.γ 9 c := by
    intro c hc
    refine k_pos_of_Phi Z hEF ClauseC.binetBound (by norm_num) (by linarith) ?_
    have hΦ := SignW.Phi_gt_half_of_ge_six (erfcB_nonneg 6) erfcB_six_le WSeams.aPsi_le hc
      (by norm_num : (6 : ℝ) ≤ 9) (by norm_num : (9 : ℝ) ≤ 10)
    have hsp := SignW.sqrt_pi_le_two
    have hc2 : (1000 : ℝ) ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ (by norm_num) hc 2
    have he : Real.exp ((1 / 4 - c ^ 2) / 9 ^ 2) ≤ Real.exp (-1) :=
      Real.exp_le_exp.mpr (by rw [div_le_iff₀ (by norm_num)]; nlinarith)
    have he1 := Real.exp_neg_one_lt_d9
    have h89 : 4 * Real.sqrt Real.pi / 9 ≤ 8 / 9 := by linarith
    calc 4 * Real.sqrt Real.pi / 9 * Real.exp ((1 / 4 - c ^ 2) / 9 ^ 2)
        ≤ 8 / 9 * 0.3678794412 :=
          mul_le_mul h89 (he.trans he1.le) (Real.exp_pos _).le (by norm_num)
      _ < 1 / 2 := by norm_num
      _ < Phi aPsi (erfcB 6) c 9 := hΦ
  rcases le_total 0 c with h0 | h0
  · rw [abs_of_nonneg h0] at hc; exact hpos c hc
  · rw [abs_of_nonpos h0] at hc
    rw [← neg_neg c, k_even Z hEF (by norm_num : (0 : ℝ) < 9) (-c)]
    exact hpos (-c) hc

/-! ## Corollary Λ at width `9` -/

/-- **`k₉(c) > 0` for every `c`**, under `ExplicitFormula` and `TrudgianS`. -/
theorem k_pos_nine (Z : Spectrum ι) (hEF : ExplicitFormula Z)
    (hTS : TrudgianS Z rsTheta trudE 28) (c : ℝ) : 0 < k Z.γ 9 c := by
  rcases le_or_gt |c| 1000 with h | h
  · exact k_pos_low Z hTS h
  · exact k_pos_high Z hEF h.le

/-- **`Λ_R ≤ 9`, under `TrudgianS` only**: no `PlattTrudgian`, no `LowZeros`, no numerical argument
(`ExplicitFormula` is proved for every `Spectrum`: `HandChain.explicitFormula_all`). -/
theorem lambdaR_le_nine (Z : Spectrum ι) (hTS : TrudgianS Z rsTheta trudE 28) :
    LambdaR Z.γ ≤ 9 :=
  lambdaR_le (by norm_num) fun c => (k_pos_nine Z (HandChain.explicitFormula_all Z) hTS c).le

/-! ## `LowZeros` is a theorem for `γ₁ ≥ 62` -/

/-- **`LowZeros` from `TrudgianS`** for `γ₁ ≥ 62`: one zero of `[28, 28 + G(28)] ⊂ [28, 62]` covers
`[0, 28 + G(28)/2]`. -/
theorem lowZeros_of_gap (Z : Spectrum ι) (hTS : TrudgianS Z rsTheta trudE 28) {H γ₁ : ℝ}
    (hH : 62 ≤ H) (hγ₁ : 62 ≤ γ₁) : LowZeros Z H γ₁ (28 + trudG 28 / 2) := by
  have hG := trudG_28_le
  have hG0 : 0 < trudG 28 := trudG_pos two_pi_lt
  obtain ⟨i, h1, h2⟩ := (gap_rs Z hTS 62).gap 28 le_rfl (by linarith)
  refine ⟨⟨0, fun _ => (Z.γ i).re, 0, le_rfl, ?_, fun j hj => absurd hj (Nat.not_lt_zero j), ?_,
    fun j _ => ⟨i, abs_le.mpr ⟨by linarith, by linarith⟩, by simp⟩⟩⟩
  · show (Z.γ i).re ≤ γ₁ - 0; linarith
  · show 28 + trudG 28 / 2 ≤ (Z.γ i).re + (γ₁ - 0); linarith

/-- **`Λ_R ≤ S_W` without `LowZeros`** (`γ₁ = 62`): `lambdaR_le_S_W_rs` with `hlow` and `hGt` proved. -/
theorem lambdaR_le_S_W_noLow (Z : Spectrum ι)
    {H S κ d₁ G₁ μs : ℝ} (hH : 2 * Real.pi ≤ H)
    (hPT : PlattTrudgian Z H)
    (hTS : TrudgianS Z rsTheta trudE 28)
    (hstart : 28 ≤ H - d₁ - G₁ - 1) (hG₁ : trudG (H - d₁ - G₁ - 1) ≤ G₁)
    (hS : 0 < S) (hd₁0 : 0 ≤ d₁) (hμs0 : 0 ≤ μs)
    (hd₁ : thmQV_R nuTrudgian H d₁ 62 S < 1)
    (hμs : thmQV_R nuTrudgian H μs (thmQV_Dmu G₁ μs) S < 1)
    (hκ : 1 ≤ κ) (hdom : 2 ≤ (H - μs) - κ * S)
    (hbr : 0 < bracket S κ (H - μs) - 2 * primeB S) : LambdaR Z.γ ≤ S := by
  have hG₁0 : 0 ≤ G₁ := (trudG_pos (lt_of_lt_of_le two_pi_lt hstart)).le.trans hG₁
  have hH0 : 0 ≤ H := by linarith [Real.pi_pos]
  have hν1' : ∀ j : ℕ, 1 ≤ nuTrudgian (H + j) := fun j =>
    nuTrudgian_ge_one (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
  have hν0 : ∀ j : ℕ, 0 ≤ nuTrudgian (H + j) := fun j => by linarith [hν1' j]
  have hRs := thmQV_R_summable nuTrudgian (μ := d₁) (D := 62) hS hν0 (nuTrudgian_growth hH0)
  have h62 := (thmQV_R_terms nuTrudgian hS hRs hν1' hd₁ 0).1
  simp only [Nat.cast_zero, add_zero] at h62
  have hd62 : 62 ≤ d₁ := by nlinarith
  exact lambdaR_le_S_W_rs Z (HandChain.explicitFormula_all Z) hH hPT hTS (by linarith [trudG_28_le])
    (lowZeros_of_gap Z hTS (by linarith) le_rfl) hstart hG₁ hS (by norm_num) hd₁0 hμs0 hd₁ hμs
    hκ hdom hbr

/-! ## The numerical arguments at the published height -/

/-- `R(μ, D, S) < 1` for `μ ≥ 100`, `D ≤ 62`, `0 < S ≤ 1` and `μ ≤ H ≤ 10¹³`. -/
theorem R_lt_one {H μ D S : ℝ} (hH : H ≤ 10 ^ 13) (hμ : 100 ≤ μ) (hμH : μ ≤ H) (hD0 : 0 ≤ D)
    (hD : D ≤ 62) (hS : 0 < S) (hS1 : S ≤ 1) : thmQV_R nuTrudgian H μ D S < 1 := by
  have hH0 : 0 ≤ H := by linarith
  have hν1' : ∀ j : ℕ, 1 ≤ nuTrudgian (H + j) := fun j =>
    nuTrudgian_ge_one (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j), Real.pi_lt_d2])
  have hν0 : ∀ j : ℕ, 0 ≤ nuTrudgian (H + j) := fun j => by linarith [hν1' j]
  set r := Real.exp (-1) with hrdef
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := by have := Real.exp_neg_one_lt_d9; rw [hrdef]; linarith
  set B := 14 * (H + 1) * Real.exp (-6155) with hBdef
  have hB0 : 0 ≤ B := mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (Real.exp_pos _).le
  have hS2 : 0 < S ^ 2 := by positivity
  have hS21 : S ^ 2 ≤ 1 := by nlinarith
  have hD2 : D ^ 2 ≤ 3844 := by nlinarith
  have hexp : ∀ (j : ℕ) (q : ℝ), 100 ≤ q →
      Real.exp ((1 / 4 + D ^ 2 - (q + j) ^ 2) / S ^ 2)
        ≤ Real.exp (-6155) * Real.exp (-(200 * (j : ℝ))) := by
    intro j q hq
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hq2 : (100 + (j : ℝ)) ^ 2 ≤ (q + j) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have hx : 1 / 4 + D ^ 2 - (q + j) ^ 2 ≤ -6155 - 200 * j := by nlinarith
    rw [div_le_iff₀ hS2]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 6155 + 200 * j) (by linarith : 0 ≤ 1 - S ^ 2)]
  have hterm : ∀ j : ℕ, nuTrudgian (H + j) * (Real.exp ((1 / 4 + D ^ 2 - (μ + j) ^ 2) / S ^ 2)
      + Real.exp ((1 / 4 + D ^ 2 - (H + j) ^ 2) / S ^ 2)) ≤ B * r ^ j := by
    intro j
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have h1 := hexp j μ hμ
    have h2 := hexp j H (by linarith)
    have hν := nuTrudgian_growth hH0 j
    have hj1 : 1 + (j : ℝ) ≤ Real.exp j := by linarith [Real.add_one_le_exp (j : ℝ)]
    have hrj : r ^ j = Real.exp (-(j : ℝ)) := by
      rw [hrdef, ← Real.exp_nat_mul]; congr 1; ring
    have hcomb : Real.exp j * Real.exp (-(200 * (j : ℝ))) ≤ Real.exp (-(j : ℝ)) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    have hE := Real.exp_pos (-6155)
    have hE2 := Real.exp_pos (-(200 * (j : ℝ)))
    have hH1 : 0 ≤ 7 * (H + 1) := by linarith
    calc nuTrudgian (H + j) * (Real.exp ((1 / 4 + D ^ 2 - (μ + j) ^ 2) / S ^ 2)
          + Real.exp ((1 / 4 + D ^ 2 - (H + j) ^ 2) / S ^ 2))
        ≤ (7 * (H + 1) * (1 + j)) * (2 * (Real.exp (-6155) * Real.exp (-(200 * (j : ℝ))))) :=
          mul_le_mul hν (by linarith) (by positivity) (mul_nonneg hH1 (by linarith))
      _ ≤ (7 * (H + 1) * Real.exp j) * (2 * (Real.exp (-6155) * Real.exp (-(200 * (j : ℝ))))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj1 hH1) (by positivity)
      _ = 14 * (H + 1) * Real.exp (-6155) * (Real.exp j * Real.exp (-(200 * (j : ℝ)))) := by ring
      _ ≤ 14 * (H + 1) * Real.exp (-6155) * Real.exp (-(j : ℝ)) :=
          mul_le_mul_of_nonneg_left hcomb hB0
      _ = B * r ^ j := by rw [hrj]
  have hsumR := thmQV_R_summable nuTrudgian (μ := μ) (D := D) hS hν0 (nuTrudgian_growth hH0)
  have hgeom := (summable_geometric_of_lt_one hr0 hr1).mul_left B
  have h1r : 0 < 1 - r := by linarith
  have hinv : (1 - r)⁻¹ ≤ 2 := by
    have := Real.exp_neg_one_lt_d9
    rw [← one_div, div_le_iff₀ h1r]; linarith
  have h50 : (2 : ℝ) ^ 50 ≤ Real.exp 50 := by
    have h := Real.exp_one_pow 50
    have h2 : (2 : ℝ) ^ 50 ≤ Real.exp 1 ^ 50 :=
      pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) 50
    rw [h] at h2; push_cast at h2; exact h2
  have hsmall : Real.exp (-6155) ≤ Real.exp (-50) := Real.exp_le_exp.mpr (by norm_num)
  have e50 : Real.exp (-50) * Real.exp 50 = 1 := by rw [← Real.exp_add]; norm_num
  have hE50 := Real.exp_pos (-50)
  have hfin : B * 2 < 1 := by
    rw [hBdef]
    have hlt : 28 * (H + 1) < Real.exp 50 := by norm_num at h50; linarith
    have h3 : 28 * (H + 1) * Real.exp (-6155) ≤ 28 * (H + 1) * Real.exp (-50) :=
      mul_le_mul_of_nonneg_left hsmall (by linarith)
    have h4 : 28 * (H + 1) * Real.exp (-50) < Real.exp 50 * Real.exp (-50) :=
      mul_lt_mul_of_pos_right hlt hE50
    nlinarith
  unfold thmQV_R
  calc ∑' j : ℕ, nuTrudgian (H + j) * (Real.exp ((1 / 4 + D ^ 2 - (μ + j) ^ 2) / S ^ 2)
        + Real.exp ((1 / 4 + D ^ 2 - (H + j) ^ 2) / S ^ 2))
      ≤ ∑' j : ℕ, B * r ^ j := hsumR.tsum_le_tsum hterm hgeom
    _ = B * (1 - r)⁻¹ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
    _ ≤ B * 2 := mul_le_mul_of_nonneg_left hinv hB0
    _ < 1 := hfin

/-- `G(T) ≤ 4` for `2·10¹² ≤ T ≤ 10¹³`. -/
theorem trudG_le_four {T : ℝ} (h1 : 2 * 10 ^ 12 ≤ T) (h2 : T ≤ 10 ^ 13) : trudG T ≤ 4 := by
  have hπ := Real.pi_pos
  have hπ4 := Real.pi_lt_d2
  have hT0 : 0 < T := by linarith
  -- `log T ≤ 30`
  have hlog : Real.log T ≤ 30 := by
    rw [Real.log_le_iff_le_exp hT0]
    have h := Real.exp_one_pow 30
    have h3 : (2.7182818283 : ℝ) ^ 30 ≤ Real.exp 1 ^ 30 :=
      pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 30
    rw [h] at h3; push_cast at h3
    have : (10 : ℝ) ^ 13 ≤ (2.7182818283 : ℝ) ^ 30 := by norm_num
    linarith
  -- `log (T/2π) ≥ 26`
  have hL : 26 ≤ Real.log (T / (2 * Real.pi)) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have h := Real.exp_one_pow 26
    have h3 : Real.exp 1 ^ 26 ≤ (2.7182818286 : ℝ) ^ 26 :=
      pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le 26
    rw [h] at h3; push_cast at h3
    have : (2.7182818286 : ℝ) ^ 26 ≤ 2 * 10 ^ 11 := by norm_num
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hl0 : 0 < Real.log T := Real.log_pos (by linarith)
  have hll : Real.log (Real.log T) ≤ 3.5 := by
    have h32 : Real.log (Real.log T) ≤ Real.log 32 := Real.log_le_log hl0 (by linarith)
    have h5 : Real.log 32 = 5 * Real.log 2 := by
      rw [show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_lt_d9
    norm_num at this ⊢; linarith
  have hll0 : 0 ≤ Real.log (Real.log T) := by
    apply Real.log_nonneg
    rw [Real.le_log_iff_exp_le hT0]
    have : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    linarith
  have hE : trudE T ≤ 6.9 := by unfold trudE; norm_num; linarith
  have hE0 : 0 ≤ trudE T := by unfold trudE; positivity
  have hπE : Real.pi * trudE T ≤ 3.15 * 6.9 := mul_le_mul hπ4.le hE hE0 (by norm_num)
  unfold trudG
  rw [div_le_iff₀ (by linarith)]
  nlinarith

lemma H_eq : Published.H = 3000175332800 := by
  unfold Published.H Registry.verifiedHeight; norm_num

lemma Dmu_four : thmQV_Dmu 4 100 = 2 := by unfold thmQV_Dmu; norm_num

/-- **`Λ_R ≤ S_W` at the published height, numerical arguments proved.** `d₁ = μ* = 100`,
`G₁ = 4`, `γ₁ = 62`; left: `PlattTrudgian` at `3 000 175 332 800`, `TrudgianS`, and the sign of the
bracket `hbr` at `H − 100`. -/
theorem lambdaR_le_S_W_pub (Z : Spectrum ι)
    (hPT : PlattTrudgian Z Published.H) (hTS : TrudgianS Z rsTheta trudE 28)
    {S κ : ℝ} (hS : 0 < S) (hS1 : S ≤ 1) (hκ : 1 ≤ κ) (hκ10 : κ ≤ 10)
    (hbr : 0 < bracket S κ (Published.H - 100) - 2 * primeB S) : LambdaR Z.γ ≤ S := by
  have hκS : κ * S ≤ 10 := by nlinarith
  refine lambdaR_le_S_W_noLow Z (d₁ := 100) (G₁ := 4) (μs := 100) Published.two_pi_le_H hPT
    hTS (by rw [H_eq]; norm_num) (trudG_le_four (by rw [H_eq]; norm_num) (by rw [H_eq]; norm_num))
    hS (by norm_num) (by norm_num)
    (R_lt_one (by rw [H_eq]; norm_num) le_rfl (by rw [H_eq]; norm_num) (by norm_num) le_rfl hS hS1)
    (by rw [Dmu_four]
        exact R_lt_one (by rw [H_eq]; norm_num) le_rfl (by rw [H_eq]; norm_num) (by norm_num)
          (by norm_num) hS hS1)
    hκ (by rw [H_eq]; linarith) hbr

/-- **`Λ_R ≤ S_W` at the published height, with the paper's `μ*` and `G₁`.** `d₁ = 100` and `γ₁ = 62`:
`LowZeros`, `hGt`, `hd₁`, `hstart` and `hdom` are proved. Left: `PlattTrudgian`, `TrudgianS`, and the
three certified numbers of the paper, `hG₁`, `hμs` and `hbr` (at `H − μ*`). -/
theorem lambdaR_le_S_W_cert (Z : Spectrum ι)
    (hPT : PlattTrudgian Z Published.H) (hTS : TrudgianS Z rsTheta trudE 28)
    {S κ G₁ μs : ℝ} (hS : 0 < S) (hS1 : S ≤ 1) (hκ : 1 ≤ κ) (hκ10 : κ ≤ 10)
    (hμs0 : 0 ≤ μs) (hμs10 : μs ≤ 10) (hG₁10 : G₁ ≤ 10)
    (hG₁ : trudG (Published.H - 100 - G₁ - 1) ≤ G₁)
    (hμs : thmQV_R nuTrudgian Published.H μs (thmQV_Dmu G₁ μs) S < 1)
    (hbr : 0 < bracket S κ (Published.H - μs) - 2 * primeB S) : LambdaR Z.γ ≤ S := by
  have hκS : κ * S ≤ 10 := by nlinarith
  exact lambdaR_le_S_W_noLow Z (d₁ := 100) Published.two_pi_le_H hPT hTS
    (by rw [H_eq]; linarith) hG₁ hS (by norm_num) hμs0
    (R_lt_one (by rw [H_eq]; norm_num) le_rfl (by rw [H_eq]; norm_num) (by norm_num) le_rfl hS hS1)
    hμs hκ (by rw [H_eq]; linarith) hbr

/-- **`Λ_R ≤ S_N` at the published height**, numerical arguments and `LowZeros` proved; left:
`PlattTrudgian`, `TrudgianS`, and the certificate `htop`, `hslices` (from `H − 100`). -/
theorem lambdaR_le_S_N_pub (Z : Spectrum ι)
    (hPT : PlattTrudgian Z Published.H) (hTS : TrudgianS Z rsTheta trudE 28)
    {S κ C : ℝ} (hS : 0 < S) (hS1 : S ≤ 1) (hκ : 1 ≤ κ) (hκ10 : κ ≤ 10)
    (horder : Published.H - 100 ≤ C)
    (htop : 0 < bracket S κ C - 2 * primeB S)
    (hslices : ∀ c, Published.H - 100 ≤ c → c ≤ C → ∃ lo : ℝ, Published.H - 100 ≤ lo ∧ lo ≤ c ∧
      ∃ P : Finset ℕ, 0 < bracket S κ lo - 2 * primeB S
        + 2 * ∑ n ∈ P, primeTerm S 0 n * (1 - Real.cos (c * Real.log n))) :
    LambdaR Z.γ ≤ S := by
  have hκS : κ * S ≤ 10 := by nlinarith
  exact lambdaR_le_S_N_rs Z (HandChain.explicitFormula_all Z) (d₁ := 100) (G₁ := 4) (μs := 100) (γ₁ := 62)
    Published.two_pi_le_H hPT hTS (by linarith [trudG_28_le])
    (lowZeros_of_gap Z hTS (by rw [H_eq]; norm_num) le_rfl)
    (by rw [H_eq]; norm_num) (trudG_le_four (by rw [H_eq]; norm_num) (by rw [H_eq]; norm_num))
    hS (by norm_num) (by norm_num) (by norm_num)
    (R_lt_one (by rw [H_eq]; norm_num) le_rfl (by rw [H_eq]; norm_num) (by norm_num) le_rfl hS hS1)
    (by rw [Dmu_four]
        exact R_lt_one (by rw [H_eq]; norm_num) le_rfl (by rw [H_eq]; norm_num) (by norm_num)
          (by norm_num) hS hS1)
    hκ (by rw [H_eq]; linarith) horder htop hslices

end Topimatic.LambdaHyp

