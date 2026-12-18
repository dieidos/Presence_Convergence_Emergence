/- Principal attachment: T15; location: Proof.
Used by the 33 anchors: none; support of T15, imported by its link T15_24_Link (not a proved step of the path). -/
import Proof.«1_Framework».T01_01_Foundation
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_03_NeutralPhase
import Proof.«2_Emergence».T16_01_FineBracket
import Proof.«5_The_P_cycle».«51_Barrier_for_upper_bounds».T04_01_PropositionN

/-!
# Proposition N, the index and the middle finger: results of T4

No `sorry`, no `axiom`.

* `propN_fine`, `index_fine`: Proposition N and identity 5.1.a (i) at the fine bracket.
* `index_limit`: the limit `4(1 − erfc κ)`.
* `weight_half`: `e^{1/(4S²)}` is the weight of a zero at deviation `½`.
* `negWeight`, `middle_rest_weight`, `middle_exclusion`, `middle_sep`, `middle_gap`: the middle finger with
  the exact signed weight, under (Sep) and under (Gap), and with `K` at one width only.
* `threshold_numeric`: the arithmetic of the threshold `0.271`.

Named hypotheses: `PrimeNumberTheorem`, `ExplicitFormula`, `BinetBound`, `TrudgianCount`, `SlabCount` are
classical and published; in `middle_*`, the bound `hK` on `k`, the weight majorant `hφ`
and the final numerical comparison are certificates, computed in ball arithmetic outside Lean.
-/

open Complex Filter Topology Topimatic Topimatic.Fine Topimatic.Pinch

noncomputable section

namespace Topimatic.IndexFine

variable {ι : Type*}

/-! ## Proposition N at the fine bracket -/

/-- **Instantiation at the fine bracket.** The term `E` of `propN_thmW_bracket` is
`1/x + (log(x/2) − 1/x + a_ψ + 1) erfc κ`, nonnegative for `x ≥ 2`. Every width where the fine bracket is
`≥ 2B` satisfies the bound; in particular the root `S₀(c)`. -/
theorem propN_fine (hP : PrimeNumberTheorem) (ε : ℝ) (hε : 0 < ε) :
    ∃ c₀ : ℝ, ∀ c : ℝ, c₀ ≤ c → ∀ S κ : ℝ, 0 < S → 0 ≤ κ → 2 ≤ c - κ * S →
      0 ≤ fine aPsi (erfcB κ) (c - κ * S) - 2 * primeB S →
      (1 - ε) / (2 * Real.sqrt (Real.log (Real.log c))) ≤ S := by
  obtain ⟨c₀, hc₀⟩ := propN_thmW_bracket hP ε hε
  refine ⟨c₀, fun c hc S κ hS hκ hx hcrit => ?_⟩
  set x := c - κ * S with hxdef
  have hx0 : 0 < x := by linarith
  have hlog : 0 ≤ Real.log (x / 2) := Real.log_nonneg (by linarith)
  have hinv : 1 / x ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hx0 (by norm_num)]; linarith
  have hinv0 : 0 ≤ 1 / x := by positivity
  have hfac : 0 ≤ Real.log (x / 2) - 1 / x + aPsi + 1 := by
    have := binet_aPsi_nonneg; linarith
  have hE : 0 ≤ 1 / x + (Real.log (x / 2) - 1 / x + aPsi + 1) * erfcB κ :=
    add_nonneg hinv0 (mul_nonneg hfac (erfcB_nonneg κ))
  refine hc₀ c hc S κ (1 / x + (Real.log (x / 2) - 1 / x + aPsi + 1) * erfcB κ) hS hκ hx0 hE ?_
  unfold fine at hcrit
  linarith

/-- **Identity 5.1.a (i), at the fine bracket.** `index_8R` with `u = 1/(2x)`. -/
theorem index_fine (a e x B : ℝ) (hL : 0 < Real.log (x / (2 * Real.pi))) :
    fine a e x - 2 * B = 0 ↔
      8 * (1 / Real.log (x / (2 * Real.pi)))
        * (B + 1 / (2 * x) + (Real.log (x / 2) - 1 / x + a + 1) * e / 2) = 4 := by
  have h := index_8R (Real.log (x / (2 * Real.pi))) B (1 / (2 * x))
    ((Real.log (x / 2) - 1 / x + a + 1) * e) hL
  have e1 : 2 * (1 / (2 * x)) = 1 / x := by
    by_cases hx : x = 0
    · simp [hx]
    · field_simp
  rw [← h]
  unfold fine
  constructor <;> intro k <;> linarith

/-! ## The limit of the index -/

/-- **The limit at fixed `κ`.** If `S(c)` stays bounded and `S(c)` is the root of the fine bracket for a value
`b(c)` of the prime sum (the sum itself or any majorant), then `8R_ζ(c) b(c) → 4(1 − e)`, `e = erfc κ`.
The boundedness of `S₀` is the decrease of `S₀` in `c`. -/
theorem index_limit (a e κ M : ℝ) (S b : ℝ → ℝ) (hκ : 0 ≤ κ)
    (hS : ∀ᶠ c in atTop, 0 ≤ S c ∧ S c ≤ M)
    (hroot : ∀ᶠ c in atTop, fine a e (c - κ * S c) = 2 * b c) :
    Tendsto (fun c => 8 * (1 / Real.log (c / (2 * Real.pi))) * b c) atTop
      (𝓝 (4 * (1 - e))) := by
  have hpi := Real.pi_pos
  have hL : Tendsto (fun c : ℝ => Real.log (c / (2 * Real.pi))) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const (by positivity))
  have hratio0 : Tendsto (fun c : ℝ => κ * S c / c) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (tendsto_const_nhds (x := κ * M).div_atTop tendsto_id)
    · filter_upwards [hS, eventually_gt_atTop 0] with c hc hc0
      exact div_nonneg (mul_nonneg hκ hc.1) hc0.le
    · filter_upwards [hS, eventually_gt_atTop 0] with c hc hc0
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc.2 hκ) hc0.le
  have hratio : Tendsto (fun c : ℝ => (c - κ * S c) / c) atTop (𝓝 1) := by
    have : Tendsto (fun c : ℝ => 1 - κ * S c / c) atTop (𝓝 (1 - 0)) := tendsto_const_nhds.sub hratio0
    rw [sub_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with c hc
    field_simp
  have hlogr : Tendsto (fun c : ℝ => Real.log ((c - κ * S c) / c)) atTop (𝓝 0) := by
    have := (Real.continuousAt_log (one_ne_zero)).tendsto.comp hratio
    simpa using this
  have hx : Tendsto (fun c : ℝ => c - κ * S c) atTop atTop := by
    refine tendsto_atTop_mono' atTop (f₁ := fun c : ℝ => c - κ * M) ?_
      (tendsto_atTop_add_const_right _ _ tendsto_id)
    filter_upwards [hS] with c hc
    have := mul_le_mul_of_nonneg_left hc.2 hκ
    linarith
  have hinv : Tendsto (fun c : ℝ => 1 / (c - κ * S c)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hx
  set G : ℝ → ℝ := fun c => (1 - e) * (Real.log Real.pi + Real.log ((c - κ * S c) / c)
    - 1 / (c - κ * S c)) - Real.log Real.pi - (a + 1) * e with hG
  have hGl : Tendsto G atTop (𝓝 ((1 - e) * (Real.log Real.pi + 0 - 0) - Real.log Real.pi - (a + 1) * e)) :=
    (((tendsto_const_nhds.add hlogr).sub hinv).const_mul _ |>.sub tendsto_const_nhds).sub tendsto_const_nhds
  have hGL : Tendsto (fun c => G c / Real.log (c / (2 * Real.pi))) atTop (𝓝 0) := hGl.div_atTop hL
  have hmain : Tendsto (fun c => 4 * ((1 - e) + G c / Real.log (c / (2 * Real.pi)))) atTop
      (𝓝 (4 * ((1 - e) + 0))) := (tendsto_const_nhds.add hGL).const_mul 4
  rw [add_zero] at hmain
  refine hmain.congr' ?_
  have hLpos : ∀ᶠ c in atTop, 0 < Real.log (c / (2 * Real.pi)) := hL.eventually_gt_atTop 0
  have hxpos : ∀ᶠ c in atTop, 0 < c - κ * S c := hx.eventually_gt_atTop 0
  filter_upwards [hroot, hLpos, hxpos, eventually_gt_atTop 0] with c hr hLc hxc hc0
  have hf := fine_eq a e hxc
  have hlog : Real.log ((c - κ * S c) / 2)
      = Real.log (c / (2 * Real.pi)) + Real.log Real.pi + Real.log ((c - κ * S c) / c) := by
    rw [← Real.log_mul (by positivity) hpi.ne', ← Real.log_mul (by positivity) (by positivity)]
    congr 1
    field_simp
  have hb : b c = ((1 - e) * Real.log (c / (2 * Real.pi)) + G c) / 2 := by
    have : 2 * b c = (1 - e) * Real.log (c / (2 * Real.pi)) + G c := by
      rw [← hr, hf, hlog, hG]
      ring
    linarith
  rw [hb]
  field_simp
  ring





/-- **`e^{1/(4S²)}` is the weight of a zero at deviation `½`** (the scope of Proposition N): the pair at its own
ordinate contributes `2 e^{1/(4S²)}`. -/
theorem weight_half (x S : ℝ) (hS : S ≠ 0) :
    (Complex.exp (-(((x : ℂ) + ((1 / 2 : ℝ) : ℂ) * I - (x : ℂ)) ^ 2) / (S : ℂ) ^ 2)).re
      + (Complex.exp (-(((x : ℂ) + ((-(1 / 2 : ℝ) : ℝ) : ℂ) * I - (x : ℂ)) ^ 2) / (S : ℂ) ^ 2)).re
      = 2 * Real.exp (1 / (4 * S ^ 2)) := by
  rw [middle_pair x (1 / 2) S hS]
  congr 2
  have : S ^ 2 ≠ 0 := pow_ne_zero 2 hS
  field_simp
  norm_num

/-! ## The certificate `S²B(S) > 2` implies `δ_n > ½` -/



/-! ## The lower bound of clause (a) -/


/-! ## The middle finger with the exact signed weight -/

/-- The negative part of one zero of deviation `d` at distance `y`: the weight `φ_m` of the paper is its sup. -/
def negWeight (S y d : ℝ) : ℝ := Real.exp ((d ^ 2 - y ^ 2) / S ^ 2) * max 0 (-Real.cos (2 * y * d / S ^ 2))

lemma neg_kterm_le_negWeight (γ : ι → ℂ) (S c : ℝ) (hS : S ≠ 0) (i : ι) :
    -kterm γ S c i ≤ negWeight S |(γ i).re - c| |(γ i).im| := by
  rw [kterm_eq γ S c hS i]
  unfold negWeight ex
  have hexp : ((γ i).im ^ 2 - ((γ i).re - c) ^ 2) = (|(γ i).im| ^ 2 - |(γ i).re - c| ^ 2) := by
    rw [sq_abs, sq_abs]
  have hcos : Real.cos (2 * ((γ i).re - c) * (γ i).im / S ^ 2)
      = Real.cos (2 * |(γ i).re - c| * |(γ i).im| / S ^ 2) := by
    have h : 2 * |(γ i).re - c| * |(γ i).im| / S ^ 2 = |2 * ((γ i).re - c) * (γ i).im / S ^ 2| := by
      rw [abs_div, abs_mul, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2), abs_of_nonneg (sq_nonneg S)]
    rw [h, Real.cos_abs]
  rw [hexp, hcos]
  have hE := Real.exp_pos ((|(γ i).im| ^ 2 - |(γ i).re - c| ^ 2) / S ^ 2)
  have : -Real.cos (2 * |(γ i).re - c| * |(γ i).im| / S ^ 2)
      ≤ max 0 (-Real.cos (2 * |(γ i).re - c| * |(γ i).im| / S ^ 2)) := le_max_right _ _
  nlinarith

/-- **The rest of the zeros, at the exact signed weight.** `φ` is any non-increasing majorant of the negative
part; `m(y)` bounds the deviations allowed at distance `y`. -/
theorem middle_rest_weight [DecidableEq ι] (Z : Spectrum ι) (x₁ S r Y D A : ℝ) (N : ℕ → ℝ)
    (φ Ifn m : ℝ → ℝ) (hφ : AntitoneOn φ (Set.Ici 0)) (hφ0 : ∀ x, 0 ≤ x → 0 ≤ φ x)
    (hI0 : ∀ x, 0 ≤ x → 0 ≤ Ifn x) (hI : ∀ a b, 0 ≤ a → a ≤ b → (b - a) * φ b ≤ Ifn a - Ifn b)
    (hmaj : ∀ y d, 0 ≤ y → 0 ≤ d → d ≤ m y → negWeight S y d ≤ φ y)
    (i₁ i₂ : ι) (hS : 0 < S) (hr : 0 ≤ r) (hY : 0 ≤ Y) (hD : 0 ≤ D) (hA : 0 ≤ A)
    (hsep : ∀ i, i ≠ i₁ → i ≠ i₂ → (Z.γ i).im ≠ 0 → r ≤ |(Z.γ i).re - x₁|)
    (hdef : ∀ i, i ≠ i₁ → i ≠ i₂ → (Z.γ i).im ≠ 0 → |(Z.γ i).im| ≤ m |(Z.γ i).re - x₁|)
    (hcount : TrudgianCount Z.γ (x₁ - Y) (x₁ + Y) D A)
    (hslab : SlabCount Z.γ x₁ Y N)
    (hN : Summable (fun j : ℕ => N j * φ (Y + j))) :
    -(handPhiG φ Ifn D A r + handPhiG φ Ifn D A r + handTail φ Y N)
      ≤ ∑' i : ↑((({i₁, i₂} : Finset ι) : Set ι)ᶜ), kterm Z.γ S x₁ i := by
  have hsum := (summable_kterm Z S x₁ hS.ne').subtype ((({i₁, i₂} : Finset ι) : Set ι)ᶜ)
  rw [neg_le, ← tsum_neg]
  refine hsum.neg.tsum_le_of_sum_le (fun u => ?_)
  have hu := hc_compl_mem i₁ i₂ u
  set s := u.map (Function.Embedding.subtype _) with hs
  have e : ∑ i ∈ u, -kterm Z.γ S x₁ (i : ι) = ∑ i ∈ s, -kterm Z.γ S x₁ i := by
    rw [hs, Finset.sum_map]; rfl
  show ∑ i ∈ u, -kterm Z.γ S x₁ (i : ι) ≤ _
  rw [e, ← Finset.sum_filter_add_sum_filter_not s (fun i => (Z.γ i).im ≠ 0)]
  have hline : ∑ i ∈ s.filter (fun i => ¬ (Z.γ i).im ≠ 0), -kterm Z.γ S x₁ i ≤ 0 := by
    apply Finset.sum_nonpos
    intro i hi
    have := (Finset.mem_filter.mp hi).2
    push Not at this
    linarith [kterm_nonneg_of_im_zero Z.γ S x₁ hS.ne' i this]
  have hoff : ∑ i ∈ s.filter (fun i => (Z.γ i).im ≠ 0), -kterm Z.γ S x₁ i
      ≤ handPhiG φ Ifn D A r + handPhiG φ Ifn D A r + handTail φ Y N := by
    calc ∑ i ∈ s.filter (fun i => (Z.γ i).im ≠ 0), -kterm Z.γ S x₁ i
        ≤ ∑ i ∈ s.filter (fun i => (Z.γ i).im ≠ 0), φ |(Z.γ i).re - x₁| := by
          refine Finset.sum_le_sum fun i hi => ?_
          obtain ⟨his, him⟩ := Finset.mem_filter.mp hi
          obtain ⟨h1, h2⟩ := hu i his
          exact (neg_kterm_le_negWeight Z.γ S x₁ hS.ne' i).trans
            (hmaj _ _ (abs_nonneg _) (abs_nonneg _) (hdef i h1 h2 him))
      _ ≤ _ := by
        apply hc_rest φ Ifn hφ hφ0 hI0 hI
          (fun i => (Z.γ i).re) x₁ r r Y D A N hr hr hY hD hA hcount hslab hN
        · intro i hi hlt
          obtain ⟨his, him⟩ := Finset.mem_filter.mp hi
          obtain ⟨h1, h2⟩ := hu i his
          have h := hsep i h1 h2 him
          rw [abs_of_neg (by linarith)] at h
          linarith
        · intro i hi hle
          obtain ⟨his, him⟩ := Finset.mem_filter.mp hi
          obtain ⟨h1, h2⟩ := hu i his
          have h := hsep i h1 h2 him
          rw [abs_of_nonneg (by linarith)] at h
          exact h
  linarith

/-- **Middle finger, exact weight, one width.** Certificates: `hK` bounds `k` at the single width `S`, `hexcl` is the
final comparison, `hmaj` the weight table. The count is the named Trudgian count. -/
theorem middle_exclusion [DecidableEq ι] (Z : Spectrum ι) (x₁ δ S r Y D A K₀ : ℝ) (N : ℕ → ℝ)
    (φ Ifn m : ℝ → ℝ) (hφ : AntitoneOn φ (Set.Ici 0)) (hφ0 : ∀ x, 0 ≤ x → 0 ≤ φ x)
    (hI0 : ∀ x, 0 ≤ x → 0 ≤ Ifn x) (hI : ∀ a b, 0 ≤ a → a ≤ b → (b - a) * φ b ≤ Ifn a - Ifn b)
    (hmaj : ∀ y d, 0 ≤ y → 0 ≤ d → d ≤ m y → negWeight S y d ≤ φ y)
    (i₁ i₂ : ι) (hne : i₁ ≠ i₂)
    (h₁ : Z.γ i₁ = (x₁ : ℂ) + (δ : ℂ) * I) (h₂ : Z.γ i₂ = (x₁ : ℂ) + ((-δ : ℝ) : ℂ) * I)
    (hS : 0 < S) (hr : 0 ≤ r) (hY : 0 ≤ Y) (hD : 0 ≤ D) (hA : 0 ≤ A)
    (hsep : ∀ i, i ≠ i₁ → i ≠ i₂ → (Z.γ i).im ≠ 0 → r ≤ |(Z.γ i).re - x₁|)
    (hdef : ∀ i, i ≠ i₁ → i ≠ i₂ → (Z.γ i).im ≠ 0 → |(Z.γ i).im| ≤ m |(Z.γ i).re - x₁|)
    (hcount : TrudgianCount Z.γ (x₁ - Y) (x₁ + Y) D A)
    (hslab : SlabCount Z.γ x₁ Y N)
    (hN : Summable (fun j : ℕ => N j * φ (Y + j)))
    (hK : k Z.γ S x₁ ≤ K₀)
    (hexcl : K₀ < 2 * Real.exp (δ ^ 2 / S ^ 2)
      - (handPhiG φ Ifn D A r + handPhiG φ Ifn D A r + handTail φ Y N)) : False := by
  have hrest := middle_rest_weight Z x₁ S r Y D A N φ Ifn m hφ hφ0 hI0 hI hmaj i₁ i₂ hS hr hY hD hA
    hsep hdef hcount hslab hN
  have hk := hK
  rw [k_split Z.γ S x₁ {i₁, i₂} (summable_kterm Z S _ hS.ne'), Finset.sum_pair hne] at hk
  have hp := middle_pair x₁ δ S hS.ne'
  have e : kterm Z.γ S x₁ i₁ + kterm Z.γ S x₁ i₂ = 2 * Real.exp (δ ^ 2 / S ^ 2) := by
    unfold kterm; rw [h₁, h₂]; exact hp
  linarith

/-- **(Sep).** No hypothesis on the deviations: the strip is a field of `Spectrum`. -/
theorem middle_sep [DecidableEq ι] (Z : Spectrum ι) (x₁ δ S r Y D A K₀ : ℝ) (N : ℕ → ℝ)
    (φ Ifn : ℝ → ℝ) (hφ : AntitoneOn φ (Set.Ici 0)) (hφ0 : ∀ x, 0 ≤ x → 0 ≤ φ x)
    (hI0 : ∀ x, 0 ≤ x → 0 ≤ Ifn x) (hI : ∀ a b, 0 ≤ a → a ≤ b → (b - a) * φ b ≤ Ifn a - Ifn b)
    (hmaj : ∀ y d, 0 ≤ y → 0 ≤ d → d ≤ 1 / 2 → negWeight S y d ≤ φ y)
    (i₁ i₂ : ι) (hne : i₁ ≠ i₂)
    (h₁ : Z.γ i₁ = (x₁ : ℂ) + (δ : ℂ) * I) (h₂ : Z.γ i₂ = (x₁ : ℂ) + ((-δ : ℝ) : ℂ) * I)
    (hS : 0 < S) (hr : 0 ≤ r) (hY : 0 ≤ Y) (hD : 0 ≤ D) (hA : 0 ≤ A)
    (hsep : ∀ i, i ≠ i₁ → i ≠ i₂ → (Z.γ i).im ≠ 0 → r ≤ |(Z.γ i).re - x₁|)
    (hcount : TrudgianCount Z.γ (x₁ - Y) (x₁ + Y) D A)
    (hslab : SlabCount Z.γ x₁ Y N)
    (hN : Summable (fun j : ℕ => N j * φ (Y + j)))
    (hK : k Z.γ S x₁ ≤ K₀)
    (hexcl : K₀ < 2 * Real.exp (δ ^ 2 / S ^ 2)
      - (handPhiG φ Ifn D A r + handPhiG φ Ifn D A r + handTail φ Y N)) : False :=
  middle_exclusion Z x₁ δ S r Y D A K₀ N φ Ifn (fun _ => 1 / 2) hφ hφ0 hI0 hI hmaj i₁ i₂ hne h₁ h₂
    hS hr hY hD hA hsep (fun i _ _ _ => (Z.strip i).le) hcount hslab hN hK hexcl

/-- **(Gap).** Every other off-line zero closer than `L` has deviation at most `δ − Δ`; none is excluded by
distance (`r = 0`). `φ` majorises the negative part with deviations `≤ δ − Δ` below `L` and `≤ ½` beyond. -/
theorem middle_gap [DecidableEq ι] (Z : Spectrum ι) (x₁ δ Δ L S Y D A K₀ : ℝ) (N : ℕ → ℝ)
    (φ Ifn : ℝ → ℝ) (hφ : AntitoneOn φ (Set.Ici 0)) (hφ0 : ∀ x, 0 ≤ x → 0 ≤ φ x)
    (hI0 : ∀ x, 0 ≤ x → 0 ≤ Ifn x) (hI : ∀ a b, 0 ≤ a → a ≤ b → (b - a) * φ b ≤ Ifn a - Ifn b)
    (hnear : ∀ y d, 0 ≤ y → y < L → 0 ≤ d → d ≤ δ - Δ → negWeight S y d ≤ φ y)
    (hfar : ∀ y d, L ≤ y → 0 ≤ d → d ≤ 1 / 2 → negWeight S y d ≤ φ y)
    (i₁ i₂ : ι) (hne : i₁ ≠ i₂)
    (h₁ : Z.γ i₁ = (x₁ : ℂ) + (δ : ℂ) * I) (h₂ : Z.γ i₂ = (x₁ : ℂ) + ((-δ : ℝ) : ℂ) * I)
    (hS : 0 < S) (hY : 0 ≤ Y) (hD : 0 ≤ D) (hA : 0 ≤ A)
    (hgap : ∀ i, i ≠ i₁ → i ≠ i₂ → (Z.γ i).im ≠ 0 → |(Z.γ i).re - x₁| < L → |(Z.γ i).im| ≤ δ - Δ)
    (hcount : TrudgianCount Z.γ (x₁ - Y) (x₁ + Y) D A)
    (hslab : SlabCount Z.γ x₁ Y N)
    (hN : Summable (fun j : ℕ => N j * φ (Y + j)))
    (hK : k Z.γ S x₁ ≤ K₀)
    (hexcl : K₀ < 2 * Real.exp (δ ^ 2 / S ^ 2)
      - (handPhiG φ Ifn D A 0 + handPhiG φ Ifn D A 0 + handTail φ Y N)) : False := by
  classical
  refine middle_exclusion Z x₁ δ S 0 Y D A K₀ N φ Ifn (fun y => if y < L then δ - Δ else 1 / 2)
    hφ hφ0 hI0 hI ?_ i₁ i₂ hne h₁ h₂ hS le_rfl hY hD hA (fun i _ _ _ => abs_nonneg _) ?_
    hcount hslab hN hK hexcl
  · intro y d hy hd hdm
    by_cases h : y < L
    · simp only [h, if_true] at hdm
      exact hnear y d hy h hd hdm
    · simp only [h, if_false] at hdm
      exact hfar y d (not_lt.mp h) hd hdm
  · intro i h1 h2 him
    by_cases h : |(Z.γ i).re - x₁| < L
    · simp only [h, if_true]
      exact hgap i h1 h2 him h
    · simp only [h, if_false]
      exact (Z.strip i).le


/-- **The laws of the offset at one wheel.** At `t = 2πR`, the phase `θ = tδ/S²` reaches `π/4` exactly when
`S² = 8Rδ`, and `π/2` exactly when `S² = 8Rδ/2`: `8 = 2π/(π/4)`. -/
theorem phase_one_wheel (R δ S : ℝ) (hS : S ≠ 0) :
    (2 * Real.pi * R * δ / S ^ 2 = Real.pi / 4 ↔ S ^ 2 = 8 * R * δ) ∧
      (2 * Real.pi * R * δ / S ^ 2 = Real.pi / 2 ↔ S ^ 2 = 8 * R * δ / 2) := by
  have hpi := Real.pi_pos.ne'
  have hS2 : S ^ 2 ≠ 0 := pow_ne_zero 2 hS
  constructor
  · rw [div_eq_iff hS2]
    constructor
    · intro h
      have : Real.pi * (S ^ 2 - 8 * R * δ) = 0 := by linarith
      rcases mul_eq_zero.mp this with h0 | h0
      · exact absurd h0 hpi
      · linarith
    · intro h; rw [h]; ring
  · rw [div_eq_iff hS2]
    constructor
    · intro h
      have : Real.pi * (S ^ 2 - 8 * R * δ / 2) = 0 := by linarith
      rcases mul_eq_zero.mp this with h0 | h0
      · exact absurd h0 hpi
      · linarith
    · intro h; rw [h]; ring

/-! ## The threshold -/

/-- **Arithmetic of the threshold `0.271`.** With the certified `K(43/128) ≤ 3.8224` and `O ≤ 2⁻⁵²`, the comparison
of `middle_sep` holds for every `δ ≥ 0.271`, at `S = 43/128 = 0.3359375`. -/
theorem threshold_numeric (δ K₀ O : ℝ) (hδ : (271 : ℝ) / 1000 ≤ δ) (hK : K₀ ≤ 3.8224) (hO : O ≤ 1 / 2 ^ 52) :
    K₀ < 2 * Real.exp (δ ^ 2 / ((43 : ℝ) / 128) ^ 2) - O := by
  have hx : (13 : ℝ) / 20 ≤ δ ^ 2 / ((43 : ℝ) / 128) ^ 2 := by
    rw [le_div_iff₀ (by norm_num)]
    nlinarith
  have hexp : Real.exp ((13 : ℝ) / 20) ≤ Real.exp (δ ^ 2 / ((43 : ℝ) / 128) ^ 2) := Real.exp_le_exp.mpr hx
  have hsum := Real.sum_le_exp_of_nonneg (x := (13 : ℝ) / 20) (by norm_num) 7
  have hval : (1.9115 : ℝ) ≤ ∑ i ∈ Finset.range 7, ((13 : ℝ) / 20) ^ i / (i.factorial : ℝ) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hO' : O ≤ 1 / 1000000 := hO.trans (by norm_num)
  norm_num at hK hval hO'
  linarith

end Topimatic.IndexFine

