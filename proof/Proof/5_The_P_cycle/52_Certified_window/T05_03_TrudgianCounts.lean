/- Principal attachment: T5; location: Proof.
Used by the 33 anchors: none; support of T5, imported by its link T05_08_Link (not a proved step of the path). -/
import Proof.«7_The_E_cycle».«71_Presence».T13_03_WindowCounts
import Proof.«7_The_E_cycle».«73_Convergence».T14_03_MultiplicityAndCenter
import Proof.«2_Emergence».T16_13_RootCertificates

/-!
# The window count from Trudgian's bound on `S(T)`

`TrudgianWindowCount Z nuTrudgian H` stops being a hypothesis: it follows from
`TrudgianS Z rsTheta trudE t_G` (`t_G ≥ 28`, `H ≥ t_G + 1`), with the paper's `ν` unchanged.

* Positive side (`window_pos`). With `b = t + 1`, `D = slopeD b`, `ε = 1/(2(D + 1))`:
  `#{t ≤ γ ≤ t + 1} ≤ N(b) − N(t − ε) ≤ (ϑ(b) − ϑ(t − ε))/π + E(b) + E(t − ε)
  ≤ D(1 + ε) + 2E(b) ≤ D + ½ + 2E(b)`, and `D ≤ (1/2π) log(b/2π) + ½` (`slopeD_le`).
* Negative side (`window_neg_ncard`). `γ ↦ −γ̄` maps the window `[−t − 1, −t]` onto `[t, t + 1]`
  and keeps multiplicities (`ConvergenceFull.card_fib_neg`, `card_fib_conj`).

No `sorry`, no `axiom`.
-/

open Real Complex

noncomputable section

namespace Topimatic.TrudgianWindow

open Topimatic Topimatic.Fine Topimatic.EmergenceBound Topimatic.EmergenceWPrime Topimatic.EmergenceAlign
  Topimatic.ClauseC Topimatic.ThetaGap Topimatic.ThetaSlope

variable {ι : Type*}

/-! ## The slope against `(1/2π) log(b/2π)` -/

/-- `D(b) ≤ (1/2π) log(b/2π) + ½` for `b ≥ 1`. -/
lemma slopeD_le {b : ℝ} (hb : 1 ≤ b) :
    slopeD b ≤ 1 / (2 * Real.pi) * Real.log (b / (2 * Real.pi)) + 1 / 2 := by
  have hπ := Real.pi_pos
  have hπ3 := Real.pi_gt_three
  have hb0 : 0 < b := by linarith
  have h1 : Real.log (1 / 16 + b ^ 2 / 4) ≤ Real.log (b ^ 2 / 2) :=
    Real.log_le_log (by positivity) (by nlinarith)
  have h2 : Real.log (b ^ 2 / 2) = 2 * Real.log b - Real.log 2 := by
    rw [Real.log_div (by positivity) (by norm_num), Real.log_pow]; push_cast; ring
  have h3 : Real.log (b / (2 * Real.pi)) = Real.log b - Real.log 2 - Real.log Real.pi := by
    rw [Real.log_div hb0.ne' (by positivity), Real.log_mul (by norm_num) hπ.ne']; ring
  have hl2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  have hl20 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hib : 1 / b ≤ 1 := by rw [div_le_one hb0]; exact hb
  have key : Real.log (1 / 16 + b ^ 2 / 4) / 2 + 1 / b - Real.log Real.pi
      ≤ Real.log (b / (2 * Real.pi)) + Real.pi := by
    rw [h3]; linarith
  have e : 1 / (2 * Real.pi) * Real.log (b / (2 * Real.pi)) + 1 / 2
      = (Real.log (b / (2 * Real.pi)) + Real.pi) / (2 * Real.pi) := by
    field_simp
  rw [e]
  exact div_le_div_of_nonneg_right key (by positivity)

/-- `E` grows from `e` on. -/
lemma trudE_mono {x y : ℝ} (hx : 3 ≤ x) (hxy : x ≤ y) : trudE x ≤ trudE y := by
  have hx0 : 0 < x := by linarith
  have hl : Real.log x ≤ Real.log y := Real.log_le_log hx0 hxy
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  have hll : Real.log (Real.log x) ≤ Real.log (Real.log y) := Real.log_le_log hlx hl
  unfold trudE
  linarith

/-- The paper's `ν` reads `(1/2π) log(b/2π) + 2E(b) + 1`, `b = t + 1`. -/
lemma nuTrudgian_eq (t : ℝ) :
    nuTrudgian t = 1 / (2 * Real.pi) * Real.log ((t + 1) / (2 * Real.pi)) + 2 * trudE (t + 1) + 1 := by
  unfold nuTrudgian trudE; ring

/-! ## The positive window -/

/-- **The window `[t, t + 1]`** from `TrudgianS` with the Riemann–Siegel `ϑ` and Trudgian's `E`. -/
theorem window_pos (Z : Spectrum ι) {tG : ℝ} (hS : TrudgianS Z rsTheta trudE tG) (htG : 28 ≤ tG)
    {t : ℝ} (ht : tG + 1 ≤ t) :
    (({i | t ≤ (Z.γ i).re ∧ (Z.γ i).re ≤ t + 1} : Set ι).ncard : ℝ) ≤ nuTrudgian t := by
  classical
  have hπ := Real.pi_pos
  have hπ3 := Real.pi_gt_three
  have hπ4 := Real.pi_lt_d2
  set b := t + 1 with hb
  set D := slopeD b with hDdef
  have hD : 0 ≤ D := slopeD_nonneg (by linarith)
  set ε := 1 / (2 * (D + 1)) with hεdef
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 / 2 := by
    rw [hεdef, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hDε : D * ε ≤ 1 / 2 := by
    rw [hεdef, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  set W := ({i | t ≤ (Z.γ i).re ∧ (Z.γ i).re ≤ t + 1} : Set ι) with hW
  set U := ({i | 0 < (Z.γ i).re ∧ (Z.γ i).re ≤ b} : Set ι) with hU
  set V := ({i | 0 < (Z.γ i).re ∧ (Z.γ i).re ≤ t - ε} : Set ι) with hV
  have hUfin : U.Finite := (finite_re_le Z b).subset fun i hi => by
    have h1 := hi.1; have h2 := hi.2
    show |(Z.γ i).re| ≤ b
    rw [abs_of_pos h1]; exact h2
  have hWU : W ⊆ U := fun i hi => ⟨by linarith [hi.1], hi.2⟩
  have hVU : V ⊆ U := fun i hi => ⟨hi.1, by linarith [hi.2]⟩
  have hdisj : Disjoint W V := by
    rw [Set.disjoint_left]
    intro i hi hiV
    have h1 := hi.1
    have h2 := hiV.2
    linarith
  have hcard : W.ncard + V.ncard ≤ U.ncard := by
    rw [← Set.ncard_union_eq hdisj (hUfin.subset hWU) (hUfin.subset hVU)]
    exact Set.ncard_le_ncard (Set.union_subset hWU hVU) hUfin
  have hc : (W.ncard : ℝ) + V.ncard ≤ U.ncard := by exact_mod_cast hcard
  have hβ := (abs_le.mp (hS.bound b (by linarith))).2
  have hα := (abs_le.mp (hS.bound (t - ε) (by linarith))).1
  have hN1 : (thmQV_N Z b : ℝ) = U.ncard := rfl
  have hN2 : (thmQV_N Z (t - ε) : ℝ) = V.ncard := rfl
  rw [hN1] at hβ
  rw [hN2] at hα
  have hθ := rsTheta_slope (a := t) (b := b) (ε₀ := ε) (by linarith) (by linarith)
    (t - ε) b le_rfl (by linarith) le_rfl
  rw [← hDdef] at hθ
  have hθ2 : rsTheta b / Real.pi - rsTheta (t - ε) / Real.pi ≤ D * (b - (t - ε)) := by
    rw [← sub_div, div_le_iff₀ hπ]; linarith
  have e : D * (b - (t - ε)) = D + D * ε := by rw [hb]; ring
  have hE := trudE_mono (x := t - ε) (y := b) (by linarith) (by linarith)
  have hDle := slopeD_le (b := b) (by linarith)
  rw [← hDdef] at hDle
  rw [nuTrudgian_eq, ← hb]
  linarith

/-! ## The negative window: `γ ↦ −γ̄` -/

/-- The mirror `w ↦ −w̄`: it negates the height and keeps the distance to the line. -/
def mirror (w : ℂ) : ℂ := -(starRingEnd ℂ) w

lemma mirror_re (w : ℂ) : (mirror w).re = -w.re := by simp [mirror]

lemma mirror_mirror (w : ℂ) : mirror (mirror w) = w := by simp [mirror]

lemma mirror_injective : Function.Injective mirror := fun a b h => by
  rw [← mirror_mirror a, h, mirror_mirror]

/-- A finite set of indices closed under equal ordinates counts its fibres with multiplicity. -/
lemma card_eq_sum_fib (Z : Spectrum ι) [DecidableEq ℂ] (s : Finset ι)
    (hs : ∀ i j, i ∈ s → Z.γ j = Z.γ i → j ∈ s) :
    s.card = ∑ w ∈ s.image Z.γ, Nat.card {i // Z.γ i = w} := by
  rw [Finset.card_eq_sum_card_image Z.γ s]
  refine Finset.sum_congr rfl fun w hw => ?_
  obtain ⟨i₀, hi₀, hw'⟩ := Finset.mem_image.mp hw
  have hset : ({i | Z.γ i = w} : Set ι) = ↑(s.filter (fun a => Z.γ a = w)) := by
    ext i
    simp only [Set.mem_setOf_eq, Finset.coe_filter]
    constructor
    · intro h; exact ⟨hs i₀ i hi₀ (h.trans hw'.symm), h⟩
    · intro h; exact h.2
  have h : Nat.card ↑({i | Z.γ i = w} : Set ι) = (s.filter (fun a => Z.γ a = w)).card := by
    rw [Nat.card_coe_set_eq, hset, Set.ncard_coe_finset]
  exact h.symm

/-- **The two windows hold as many zeros**, with multiplicity. -/
theorem window_neg_ncard (Z : Spectrum ι) (t : ℝ) :
    ({i | t ≤ -(Z.γ i).re ∧ -(Z.γ i).re ≤ t + 1} : Set ι).ncard
      = ({i | t ≤ (Z.γ i).re ∧ (Z.γ i).re ≤ t + 1} : Set ι).ncard := by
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
  have hA := thmQV_fin_window Z (fun i => -(Z.γ i).re) (fun i => abs_neg _) t
  have hB := thmQV_fin_window Z (fun i => (Z.γ i).re) (fun i => rfl) t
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

/-! ## The window count -/

/-- **`TrudgianWindowCount` from `TrudgianS`**, for the paper's `ν`, the Riemann–Siegel `ϑ` and
Trudgian's `E`, from `t_G ≥ 28` and `H ≥ t_G + 1`. -/
theorem trudgianWindowCount_rs (Z : Spectrum ι) {tG H : ℝ} (hS : TrudgianS Z rsTheta trudE tG)
    (htG : 28 ≤ tG) (hH : tG + 1 ≤ H) : TrudgianWindowCount Z nuTrudgian H where
  pos t ht := window_pos Z hS htG (by linarith)
  neg t ht := by
    rw [window_neg_ncard Z t]
    exact window_pos Z hS htG (by linarith)

/-! ## Theorem V and `Λ_R ≤ S_W` without the window count -/

/-- **Theorem V** (`thmQV_theoremV_paper`), `TrudgianWindowCount` deduced from `TrudgianS`. -/
theorem thmQV_theoremV_rs (Z : Spectrum ι) {G : ℝ → ℝ} {H σ γ₁ d₁ G₁ μs tG : ℝ}
    (hH : 2 * Real.pi ≤ H) (hPT : PlattTrudgian Z H)
    (hTS : TrudgianS Z rsTheta trudE tG) (htG28 : 28 ≤ tG) (hH1 : tG + 1 ≤ H)
    (hθ : ThetaIncrement rsTheta trudE G tG H)
    (hGpos : ∀ T, tG ≤ T → 0 ≤ G T) (hanti : AntitoneOn G (Set.Ici tG)) (htG : 0 ≤ tG)
    (hGt : G tG / 2 ≤ γ₁) (hlow : LowZeros Z H γ₁ (tG + G tG / 2))
    (hstart : tG ≤ H - d₁ - G₁ - 1) (hG₁ : G (H - d₁ - G₁ - 1) ≤ G₁)
    (hσ : 0 < σ) (hγ₁ : 0 ≤ γ₁) (hd₁0 : 0 ≤ d₁) (hμs0 : 0 ≤ μs)
    (hd₁ : thmQV_R nuTrudgian H d₁ γ₁ σ < 1)
    (hμs : thmQV_R nuTrudgian H μs (thmQV_Dmu G₁ μs) σ < 1)
    (c : ℝ) (hc : |c| ≤ H - μs) (S : ℝ) (hS : 0 < S) (hSσ : S ≤ σ) : 0 < k Z.γ S c :=
  thmQV_theoremV_paper Z hH hPT (trudgianWindowCount_rs Z hTS htG28 hH1) hTS hθ hGpos hanti htG
    hGt hlow hstart hG₁ hσ hγ₁ hd₁0 hμs0 hd₁ hμs c hc S hS hSσ

/-- `Λ_R ≤ S_W` with `BinetBound`, `ThetaIncrement` and `TrudgianWindowCount` removed; `t_G = 28`.
The classical inputs left are `ExplicitFormula`, `PlattTrudgian`, `TrudgianS`. -/
theorem lambdaR_le_S_W_rs (Z : Spectrum ι) (hEF : ExplicitFormula Z)
    {H S κ γ₁ d₁ G₁ μs : ℝ} (hH : 2 * Real.pi ≤ H)
    (hPT : PlattTrudgian Z H)
    (hTS : TrudgianS Z rsTheta trudE 28)
    (hGt : trudG 28 / 2 ≤ γ₁) (hlow : LowZeros Z H γ₁ (28 + trudG 28 / 2))
    (hstart : 28 ≤ H - d₁ - G₁ - 1) (hG₁ : trudG (H - d₁ - G₁ - 1) ≤ G₁)
    (hS : 0 < S) (hγ₁ : 0 ≤ γ₁) (hd₁0 : 0 ≤ d₁) (hμs0 : 0 ≤ μs)
    (hd₁ : thmQV_R nuTrudgian H d₁ γ₁ S < 1)
    (hμs : thmQV_R nuTrudgian H μs (thmQV_Dmu G₁ μs) S < 1)
    (hκ : 1 ≤ κ) (hdom : 2 ≤ (H - μs) - κ * S)
    (hbr : 0 < bracket S κ (H - μs) - 2 * primeB S) : LambdaR Z.γ ≤ S := by
  have hG0 : 0 < trudG (H - d₁ - G₁ - 1) := trudG_pos (lt_of_lt_of_le two_pi_lt hstart)
  have hH1 : (28 : ℝ) + 1 ≤ H := by linarith
  exact lambdaR_le_S_W_noTheta Z hEF hH hPT (trudgianWindowCount_rs Z hTS le_rfl hH1) hTS hGt hlow
    hstart hG₁ hS hγ₁ hd₁0 hμs0 hd₁ hμs hκ hdom hbr

/-- `Λ_R ≤ S_N` (`EmergenceLink.lambdaR_le_S_N'`) with `ThetaIncrement` and `TrudgianWindowCount`
removed; `ϑ = rsTheta`, `t_G = 28`. -/
theorem lambdaR_le_S_N_rs (Z : Spectrum ι) (hEF : ExplicitFormula Z)
    {H S κ γ₁ d₁ G₁ μs C : ℝ} (hH : 2 * Real.pi ≤ H)
    (hPT : PlattTrudgian Z H)
    (hTS : TrudgianS Z rsTheta trudE 28)
    (hGt : trudG 28 / 2 ≤ γ₁) (hlow : LowZeros Z H γ₁ (28 + trudG 28 / 2))
    (hstart : 28 ≤ H - d₁ - G₁ - 1) (hG₁ : trudG (H - d₁ - G₁ - 1) ≤ G₁)
    (hS : 0 < S) (hγ₁ : 0 ≤ γ₁) (hd₁0 : 0 ≤ d₁) (hμs0 : 0 ≤ μs)
    (hd₁ : thmQV_R nuTrudgian H d₁ γ₁ S < 1)
    (hμs : thmQV_R nuTrudgian H μs (thmQV_Dmu G₁ μs) S < 1)
    (hκ : 1 ≤ κ) (hdom : 2 ≤ (H - μs) - κ * S) (horder : H - μs ≤ C)
    (htop : 0 < bracket S κ C - 2 * primeB S)
    (hslices : ∀ c, H - μs ≤ c → c ≤ C → ∃ lo : ℝ, H - μs ≤ lo ∧ lo ≤ c ∧ ∃ P : Finset ℕ,
      0 < bracket S κ lo - 2 * primeB S
        + 2 * ∑ n ∈ P, primeTerm S 0 n * (1 - Real.cos (c * Real.log n))) :
    LambdaR Z.γ ≤ S := by
  have hG0 : 0 < trudG (H - d₁ - G₁ - 1) := trudG_pos (lt_of_lt_of_le two_pi_lt hstart)
  have hH1 : (28 : ℝ) + 1 ≤ H := by linarith
  exact EmergenceLink.lambdaR_le_S_N' Z hEF hH hPT (trudgianWindowCount_rs Z hTS le_rfl hH1) hTS
    (thetaIncrement_rs H) two_pi_lt hGt hlow hstart hG₁ hS hγ₁ hd₁0 hμs0 hd₁ hμs hκ hdom horder htop
    hslices


/-- **Theorem Q** (`thmQV_theoremQ_paper`), `TrudgianWindowCount` deduced from `TrudgianS`
(`ϑ = rsTheta`, `t_G = 28`, `H ≥ 29`). -/
theorem thmQV_theoremQ_rs (Z : Spectrum ι) {H S L : ℝ} (hH : 29 ≤ H)
    (hPT : PlattTrudgian Z H) (hTS : TrudgianS Z rsTheta trudE 28) (hS : 0 < S) (hL : 0 < L)
    (cs : Finset ℝ) (a : ℝ → ℝ) (hcs : ∀ c ∈ cs, |c| ≤ H - L) :
    -(thmQV_eps nuTrudgian H S L * (∑ c ∈ cs, |a c|) ^ 2)
      ≤ ∑ i ∈ (finite_re_le Z H).toFinset, ((transl S cs a (Z.γ i)) ^ 2).re
        - thmQV_eps nuTrudgian H S L * (∑ c ∈ cs, |a c|) ^ 2 ∧
    ∑ i ∈ (finite_re_le Z H).toFinset, ((transl S cs a (Z.γ i)) ^ 2).re
        - thmQV_eps nuTrudgian H S L * (∑ c ∈ cs, |a c|) ^ 2
      ≤ Q Z.γ (transl S cs a) :=
  thmQV_theoremQ_paper Z (by linarith [Real.pi_lt_d2]) hPT
    (trudgianWindowCount_rs Z hTS le_rfl (by linarith)) hS hL cs a hcs

/-- **Corollary Q.1** (`thmQV_corollaryQ1`) with the paper's `ν`, `TrudgianWindowCount` deduced from
`TrudgianS` (`ϑ = rsTheta`, `t_G = 28`, `H ≥ 29`). -/
theorem thmQV_corollaryQ1_rs (Z : Spectrum ι) {H S L : ℝ} (hH : 29 ≤ H)
    (hTS : TrudgianS Z rsTheta trudE 28) (hS : 0 < S) (hL : 0 < L)
    (cs : Finset ℝ) (a : ℝ → ℝ) (hcs : ∀ c ∈ cs, |c| ≤ H - L)
    (hneg : Q Z.γ (transl S cs a) < 0) :
    ∑ i ∈ (finite_re_le Z H).toFinset, ((transl S cs a (Z.γ i)) ^ 2).re
      < thmQV_eps nuTrudgian H S L * (∑ c ∈ cs, |a c|) ^ 2 := by
  have hH' : 2 * Real.pi ≤ H := by linarith [Real.pi_lt_d2]
  have hsum : Summable (fun n : ℕ => nuTrudgian (H + n) * Real.exp (-(L + n) ^ 2 / S ^ 2)) := by
    have := nuTrudgian_summable hH' 0 L S hS
    simpa only [zero_sub] using this
  exact thmQV_corollaryQ1 Z (trudgianWindowCount_rs Z hTS le_rfl (by linarith)) hS hL hsum cs a hcs hneg

end Topimatic.TrudgianWindow

