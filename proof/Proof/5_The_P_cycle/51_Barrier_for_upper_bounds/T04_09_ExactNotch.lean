/- Principal attachment: T4; location: Proof.
Used by the 33 anchors: T4. -/
import Proof.«5_The_P_cycle».«51_Barrier_for_upper_bounds».T04_08_WidthSign
import Proof.«5_The_P_cycle».«51_Barrier_for_upper_bounds».T04_03_CountAndUniformBounds
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_06_MiddleFinger
import Proof.«5_The_P_cycle».«51_Barrier_for_upper_bounds».T04_01_PropositionN

/-!
# Corollary N′ (B) at the exact index of Theorem W

The index of
Theorem W in the text is `S0W c`, the root of `Φ(·, c) − η_c` in `[1/log c, 6]` (`SignW.S0W_spec`). This
module transports the barrier of class (B) to `S0W`.

* `S0W_lower`: `(1 − ε)/(2√(log log c)) ≤ S0W c` for `c` large (Proposition N at the fine bracket,
  `IndexFine.propN_fine`, since `Φ(S0W c, c) = η_c > 0`).
* `S0W_upper`: `S0W c < (1 + ε)/(2√(log log c))` for `c` large. At `S₁ = (1 + ε)/(2√(log log c))`,
  `asymB_upper` applied at the centre `√c` gives `2B(S₁) < ½ log c`; then `Φ(S₁, c) > ½ > η_c`, and
  `Φ(·, c)` is strictly increasing on `[1/log c, 6]` (`SignW.Phi_strictMonoOn_inv_log`).
* `S0W_index`: `S0W c · 2√(log log c) → 1`.
* `classB_floor_S0W`, `classB_contra_S0W`, `nPrime_S0W`: Corollary N′ with the index `S0W`.

Named hypothesis: `PrimeNumberTheorem`, for (B) and for the asymptotics. No `sorry`, no `axiom`.
-/

open Topimatic Topimatic.Fine Topimatic.EmergenceBound Topimatic.EmergenceWPrime
  Topimatic.EmergenceAlign Topimatic.EmergenceWSmall Topimatic.SignW Filter Topology

noncomputable section

namespace Topimatic.NPrimeExact

/-! ## The exact index against `1/(2√(log log c))` -/

lemma two_sqrt_loglog_pos {c : ℝ} (hc : Real.exp (Real.exp 1) ≤ c) :
    0 < 2 * Real.sqrt (Real.log (Real.log c)) := by
  have hc0 : 0 < c := lt_of_lt_of_le (Real.exp_pos _) hc
  have hlc : Real.exp 1 ≤ Real.log c := by rw [Real.le_log_iff_exp_le hc0]; exact hc
  have hlc0 : 0 < Real.log c := lt_of_lt_of_le (Real.exp_pos _) hlc
  have hℓ1 : 1 ≤ Real.log (Real.log c) := by rw [Real.le_log_iff_exp_le hlc0]; exact hlc
  have := Real.sqrt_pos.mpr (show 0 < Real.log (Real.log c) by linarith)
  linarith

lemma S0W_pos {c : ℝ} (hc : 1000 ≤ c) : 0 < S0W c :=
  lt_of_lt_of_le (inv_log_pos hc) (S0W_spec hc).1.1

/-- **Lower bound of the exact index** (prime number theorem). -/
theorem S0W_lower (hP : PrimeNumberTheorem) (ε : ℝ) (hε : 0 < ε) :
    ∃ c₀ : ℝ, ∀ c, c₀ ≤ c → (1 - ε) / (2 * Real.sqrt (Real.log (Real.log c))) ≤ S0W c := by
  obtain ⟨c₀, hc₀⟩ := IndexFine.propN_fine hP ε hε
  refine ⟨max c₀ 1000, fun c hc => ?_⟩
  have hc1 : 1000 ≤ c := le_trans (le_max_right _ _) hc
  obtain ⟨hS, hΦ⟩ := S0W_spec hc1
  refine hc₀ c (le_trans (le_max_left _ _) hc) (S0W c) 6 (S0W_pos hc1) (by norm_num)
    (by linarith [hS.2]) ?_
  have := etaW_pos hc1
  unfold Phi at hΦ
  linarith

lemma sqrt_shift {ℓ r : ℝ} (hr0 : 0 ≤ r) (h : r ^ 2 * ℓ ≤ ℓ - Real.log 2) :
    r * Real.sqrt ℓ ≤ Real.sqrt (ℓ - Real.log 2) := by
  have h1 : Real.sqrt (r ^ 2 * ℓ) = r * Real.sqrt ℓ := by
    rw [Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr0]
  rw [← h1]
  exact Real.sqrt_le_sqrt h

set_option maxHeartbeats 1600000 in
/-- **Upper bound of the exact index** (prime number theorem). -/
theorem S0W_upper (hP : PrimeNumberTheorem) (ε : ℝ) (hε : 0 < ε) :
    ∃ c₀ : ℝ, ∀ c, c₀ ≤ c → S0W c < (1 + ε) / (2 * Real.sqrt (Real.log (Real.log c))) := by
  obtain ⟨c₁, hc₁⟩ := asymB_upper hP (κ := 1) le_rfl (ε / 2) (by positivity)
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (1 + ε / 2) / (1 + ε) := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; positivity
  have hrε : r * (1 + ε) = 1 + ε / 2 := by rw [hr]; field_simp
  have hr1 : r < 1 := by nlinarith
  have hr2 : 0 < 1 - r ^ 2 := by nlinarith
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = max (max 1 ((1 + ε) ^ 2)) (Real.log 2 / (1 - r ^ 2)) := ⟨_, rfl⟩
  have hL1 : 1 ≤ L := by rw [hL]; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hL2 : (1 + ε) ^ 2 ≤ L := by rw [hL]; exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hL3 : Real.log 2 / (1 - r ^ 2) ≤ L := by rw [hL]; exact le_max_right _ _
  refine ⟨max (max 1000 ((max c₁ 0) ^ 2)) (Real.exp (max 20 (Real.exp L))), fun c hc => ?_⟩
  have hc1 : 1000 ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc
  have hc2 : (max c₁ 0) ^ 2 ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have hc3 : Real.exp (max 20 (Real.exp L)) ≤ c := le_trans (le_max_right _ _) hc
  have hc0 : 0 < c := by linarith
  obtain ⟨y, hy⟩ : ∃ y, y = Real.log c := ⟨_, rfl⟩
  have hyL : max 20 (Real.exp L) ≤ y := by rw [hy, Real.le_log_iff_exp_le hc0]; exact hc3
  have hy20 : 20 ≤ y := le_trans (le_max_left _ _) hyL
  have hyeL : Real.exp L ≤ y := le_trans (le_max_right _ _) hyL
  have hy0 : 0 < y := by linarith
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = Real.log y := ⟨_, rfl⟩
  have hLℓ : L ≤ ℓ := by rw [hℓ, Real.le_log_iff_exp_le hy0]; exact hyeL
  have hℓ1 : 1 ≤ ℓ := by linarith
  have hℓε : (1 + ε) ^ 2 ≤ ℓ := by linarith
  have hℓ2 : Real.log 2 / (1 - r ^ 2) ≤ ℓ := by linarith
  have hℓ0 : 0 < ℓ := by linarith
  -- the centre `√c`
  have hsc : Real.log (Real.log (Real.sqrt c)) = ℓ - Real.log 2 := by
    rw [Real.log_sqrt hc0.le, ← hy, Real.log_div hy0.ne' two_ne_zero, ← hℓ]
  have hshift : r ^ 2 * ℓ ≤ ℓ - Real.log 2 := by
    rw [div_le_iff₀ hr2] at hℓ2; nlinarith
  have hrsq := sqrt_shift hr0.le hshift
  have hℓ'0 : 0 < ℓ - Real.log 2 := by
    have := mul_pos (pow_pos hr0 2) hℓ0
    linarith
  have hsl : 0 < Real.sqrt ℓ := Real.sqrt_pos.mpr hℓ0
  have hsl' : 0 < Real.sqrt (ℓ - Real.log 2) := Real.sqrt_pos.mpr hℓ'0
  have hsc1 : c₁ ≤ Real.sqrt c := by
    have h := Real.sqrt_le_sqrt hc2
    rw [Real.sqrt_sq (le_max_right _ _)] at h
    exact le_trans (le_max_left _ _) h
  obtain ⟨-, -, hbr⟩ := hc₁ (Real.sqrt c) hsc1
  rw [hsc] at hbr
  -- the width `S₁`
  obtain ⟨S₁, hS₁⟩ : ∃ S₁, S₁ = (1 + ε) / (2 * Real.sqrt ℓ) := ⟨_, rfl⟩
  rw [← hy, ← hℓ, ← hS₁]
  have hS₁0 : 0 < S₁ := by rw [hS₁]; positivity
  have hsqε : 1 + ε ≤ Real.sqrt ℓ := by
    have h := Real.sqrt_le_sqrt hℓε
    rwa [Real.sqrt_sq (by linarith)] at h
  have hS₁1 : S₁ ≤ 1 := by rw [hS₁, div_le_one (by positivity)]; linarith
  have hS₁' : (1 + ε / 2) / (2 * Real.sqrt (ℓ - Real.log 2)) ≤ S₁ := by
    rw [hS₁, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left hrsq (show 0 ≤ 1 + ε by linarith)
    have h2 : (1 + ε / 2) * (2 * Real.sqrt ℓ) = 2 * ((1 + ε) * (r * Real.sqrt ℓ)) := by
      rw [← hrε]; ring
    rw [h2]
    linarith
  have hy4 : 2 * Real.sqrt ℓ ≤ y := by
    have hℓy : ℓ ≤ y := by rw [hℓ]; linarith [Real.log_le_sub_one_of_pos hy0]
    have h1 : Real.sqrt ℓ ≤ Real.sqrt y := Real.sqrt_le_sqrt hℓy
    have h2 : 2 ≤ Real.sqrt y := by
      have h := Real.sqrt_le_sqrt (show (2 : ℝ) ^ 2 ≤ y by linarith)
      rwa [Real.sqrt_sq (by norm_num)] at h
    have h3 := mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg y)
    have h4 := Real.mul_self_sqrt hy0.le
    linarith
  have hS₁y : 1 / y ≤ S₁ := by
    rw [hS₁, div_le_div_iff₀ hy0 (by positivity)]
    nlinarith [mul_pos hε hy0]
  -- `2B(S₁) < ½ log c`, from the bound of Theorem W at the centre `√c`
  have hb := hbr S₁ ⟨hS₁', hS₁1⟩
  unfold asymB_bracket at hb
  have h2c : 2 ≤ Real.sqrt c := by
    have h := Real.sqrt_le_sqrt (show (2 : ℝ) ^ 2 ≤ c by linarith)
    rwa [Real.sqrt_sq (by norm_num)] at h
  have hx' : 0 < Real.sqrt c - 1 * S₁ := by linarith
  have hX : 0 < Real.log ((Real.sqrt c - 1 * S₁) / (2 * Real.pi)) - 2 * primeB S₁
      - 2 / (Real.sqrt c - 1 * S₁) - epsK 1 S₁ (Real.sqrt c) := by
    by_contra hneg
    have hq : 0 ≤ S₁ / (2 * Real.sqrt Real.pi) := by positivity
    have h1 := mul_le_mul_of_nonneg_left (not_lt.mp hneg) hq
    rw [mul_zero] at h1
    have h2 : 0 ≤ 2 * Real.exp ((1 / 4 - Real.sqrt c ^ 2) / S₁ ^ 2) := by positivity
    linarith
  have heps := asymB_epsK_nonneg (κ := 1) (S := S₁) (c := Real.sqrt c) (by norm_num) hS₁0.le
    (Real.sqrt_nonneg _)
  have hinv : 0 ≤ 2 / (Real.sqrt c - 1 * S₁) := div_nonneg (by norm_num) hx'.le
  have hlogc : Real.log ((Real.sqrt c - 1 * S₁) / (2 * Real.pi)) ≤ y / 2 := by
    rw [hy, ← Real.log_sqrt hc0.le]
    apply Real.log_le_log (div_pos hx' (by positivity))
    have hpi : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    calc (Real.sqrt c - 1 * S₁) / (2 * Real.pi) ≤ Real.sqrt c - 1 * S₁ := div_le_self hx'.le hpi
      _ ≤ Real.sqrt c := by linarith
  have hB : 2 * primeB S₁ < y / 2 := by linarith
  -- `Φ(S₁, c) > ½`
  have hxp : 0 < c - 6 * S₁ := by linarith
  have hhalf : Real.log (c / 4) ≤ Real.log ((c - 6 * S₁) / 2) :=
    Real.log_le_log (by positivity) (by linarith)
  have hl4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hc4 : Real.log (c / 4) = y - 2 * Real.log 2 := by
    rw [Real.log_div hc0.ne' (by norm_num), ← hy, hl4]
  have hinvx : 1 / (c - 6 * S₁) ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hl2 := EmergenceWPrime.log2_hi
  have hlogpi : Real.log Real.pi ≤ 1.39 := by
    have h1 : Real.log Real.pi ≤ Real.log 4 :=
      Real.log_le_log Real.pi_pos (by linarith [Real.pi_lt_d4])
    linarith
  have he0 := erfcB_nonneg 6
  have he := erfcB_six_le
  have ha := WSeams.aPsi_le
  have hΦ : 1 / 2 < Phi aPsi (erfcB 6) c S₁ := by
    unfold Phi
    rw [fine_eq _ _ hxp]
    have hL' : y - 2 * Real.log 2 - 1 / 100 ≤ Real.log ((c - 6 * S₁) / 2) - 1 / (c - 6 * S₁) := by
      linarith
    have hL0 : 0 ≤ y - 2 * Real.log 2 - 1 / 100 := by linarith
    have hm1 : (1 - erfcB 6) * (y - 2 * Real.log 2 - 1 / 100)
        ≤ (1 - erfcB 6) * (Real.log ((c - 6 * S₁) / 2) - 1 / (c - 6 * S₁)) :=
      mul_le_mul_of_nonneg_left hL' (by linarith)
    have hm0 : (19 / 20) * (y - 2 * Real.log 2 - 1 / 100)
        ≤ (1 - erfcB 6) * (y - 2 * Real.log 2 - 1 / 100) :=
      mul_le_mul_of_nonneg_right (by linarith) hL0
    have hm2 : (aPsi + 1) * erfcB 6 ≤ (11 / 2) * (1 / 20) :=
      (mul_le_mul_of_nonneg_right (by linarith) he0).trans
        (mul_le_mul_of_nonneg_left he (by norm_num))
    linarith
  -- the root lies below `S₁`
  have heta := etaW_lt_half hc1
  obtain ⟨hS, hΦ0⟩ := S0W_spec hc1
  rw [← hy] at hS
  by_contra hle
  have hle' := not_lt.mp hle
  have hmem : S₁ ∈ Set.Icc (1 / y) 6 := ⟨hS₁y, by linarith⟩
  have hmono := (Phi_strictMonoOn_inv_log hc1).monotoneOn
  rw [← hy] at hmono
  have := hmono hmem hS hle'
  linarith

/-- **The exact index is asymptotic to `1/(2√(log log c))`** (prime number theorem). -/
theorem S0W_index (hP : PrimeNumberTheorem) :
    Tendsto (fun c => S0W c * (2 * Real.sqrt (Real.log (Real.log c)))) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨c₁, hc₁⟩ := S0W_upper hP (δ / 2) (by positivity)
  obtain ⟨c₂, hc₂⟩ := S0W_lower hP (δ / 2) (by positivity)
  refine ⟨max (max c₁ c₂) (Real.exp (Real.exp 1)), fun c hc => ?_⟩
  have hup := hc₁ c (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc)
  have hlow := hc₂ c (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc)
  have hq0 := two_sqrt_loglog_pos (le_trans (le_max_right _ _) hc)
  obtain ⟨q, hq⟩ : ∃ q, q = 2 * Real.sqrt (Real.log (Real.log c)) := ⟨_, rfl⟩
  rw [← hq] at hup hlow hq0 ⊢
  have h1 : S0W c * q < 1 + δ / 2 := by
    have := mul_lt_mul_of_pos_right hup hq0
    rwa [div_mul_cancel₀ _ hq0.ne'] at this
  have h2 : 1 - δ / 2 ≤ S0W c * q := by
    have := mul_le_mul_of_nonneg_right hlow hq0.le
    rwa [div_mul_cancel₀ _ hq0.ne'] at this
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- The hypothesis of `NPrime.classB_floor`, at the exact index. -/
theorem S0W_floor_hyp (hP : PrimeNumberTheorem) {η : ℝ} (hη : 0 < η) :
    ∃ c₁ : ℝ, ∀ c, c₁ ≤ c →
      0 < S0W c ∧ S0W c * (2 * Real.sqrt (Real.log (Real.log c))) ≤ 1 + η := by
  obtain ⟨c₀, hc₀⟩ := S0W_upper hP η hη
  refine ⟨max (max c₀ 1000) (Real.exp (Real.exp 1)), fun c hc => ?_⟩
  have hc1 : 1000 ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have hq0 := two_sqrt_loglog_pos (le_trans (le_max_right _ _) hc)
  have hup := hc₀ c (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc)
  refine ⟨S0W_pos hc1, ?_⟩
  have := mul_lt_mul_of_pos_right hup hq0
  rw [div_mul_cancel₀ _ hq0.ne'] at this
  exact this.le

/-! ## Corollary N′ (B) at the exact index -/

lemma eta_of_delta {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ < 1 / 2) :
    0 < (1 - 2 * δ) / (4 * δ) ∧ 2 * δ * (1 + (1 - 2 * δ) / (4 * δ)) < 1 := by
  refine ⟨div_pos (by linarith) (by linarith), ?_⟩
  have : 2 * δ * (1 + (1 - 2 * δ) / (4 * δ)) = (1 + 2 * δ) / 2 := by field_simp; ring
  rw [this]; linarith

/-- **Class (B) at the exact index of Theorem W** (Corollary N′, part B; prime number theorem). For
`0 < δ < ½` and `c` large, no criterion of the shape of Theorem W fed by a bound `β` of the prime sum
uniform in the centre holds at the width `2δ S0W(c)`. -/
theorem classB_floor_S0W (hP : PrimeNumberTheorem) {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ < 1 / 2) :
    ∃ c₀ : ℝ, ∀ (β : ℝ → ℝ) (H : ℝ), (∀ S : ℝ, 0 < S → ∀ c, H ≤ c → primeSum S c ≤ β S) →
      ∀ c : ℝ, c₀ ≤ c → ∀ c' E : ℝ, 0 < c' → c' ≤ c → 0 ≤ E →
        ¬ (0 ≤ Real.log (c' / (2 * Real.pi)) - 2 * β (2 * δ * S0W c) - E) := by
  obtain ⟨hη, hδη⟩ := eta_of_delta hδ hδ2
  obtain ⟨c₁, hc₁⟩ := S0W_floor_hyp hP hη
  exact NPrime.classB_floor hP hδ hδη hc₁

/-- **The contrapositive of (B), at the exact index.** -/
theorem classB_contra_S0W (hP : PrimeNumberTheorem) {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ < 1 / 2) :
    ∃ c₀ : ℝ, ∀ (β : ℝ → ℝ) (H c c' E : ℝ), c₀ ≤ c → 0 < c' → c' ≤ c → 0 ≤ E →
      0 ≤ Real.log (c' / (2 * Real.pi)) - 2 * β (2 * δ * S0W c) - E →
        ∃ S : ℝ, 0 < S ∧ ∃ c'' : ℝ, H ≤ c'' ∧ β S < primeSum S c'' := by
  obtain ⟨hη, hδη⟩ := eta_of_delta hδ hδ2
  obtain ⟨c₁, hc₁⟩ := S0W_floor_hyp hP hη
  exact NPrime.classB_contra hP hδ hδη hc₁

/-- **Corollary N′, at the exact index of Theorem W.** Below the notch ½:
(A) any predicate on the count data, sound on the worlds of two zeros at notch `δ`, rejects the count data
of two zeros on the line, which close the Hand at every notch;
(B) at the index `S0W` of Theorem W, for `0 < δ < ½` and `c` large, no criterion of the shape of Theorem W
fed by a bound of `P_S` uniform in the centre holds at the width `2δ S0W(c)`.
Prime number theorem for (B); (A) without hypothesis. -/
theorem nPrime_S0W (hP : PrimeNumberTheorem) {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ < 1 / 2) :
    (∀ (S₀ : ℝ → ℝ) (H : ℝ) (C : (ℝ → ℝ) → Prop),
      (∀ γ : Fin 2 → ℂ, C (NPrime.countData γ) → HandClosedAt γ S₀ H δ) →
        ∀ x₀ : ℝ, ¬ C (NPrime.countData (HandChain.falseWorld x₀ 0)) ∧
          HandClosedAt (HandChain.falseWorld x₀ 0) S₀ H δ) ∧
    (∃ c₀ : ℝ, ∀ (β : ℝ → ℝ) (H : ℝ), (∀ S : ℝ, 0 < S → ∀ c, H ≤ c → primeSum S c ≤ β S) →
      ∀ c : ℝ, c₀ ≤ c → ∀ c' E : ℝ, 0 < c' → c' ≤ c → 0 ≤ E →
        ¬ (0 ≤ Real.log (c' / (2 * Real.pi)) - 2 * β (2 * δ * S0W c) - E)) :=
  ⟨fun S₀ H C hsound x₀ =>
      ⟨NPrime.classA_blind S₀ H δ C hsound x₀, NPrime.pure_world_closed x₀ S₀ H δ⟩,
    classB_floor_S0W hP hδ hδ2⟩

end Topimatic.NPrimeExact

