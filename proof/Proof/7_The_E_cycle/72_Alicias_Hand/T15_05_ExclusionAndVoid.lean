/- Principal attachment: T15; location: Proof.
Used by the 33 anchors: A3, T5. -/
import Proof.«1_Framework».T01_01_Foundation
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_04_NeighborWeight
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_01_TwoReadings
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_03_NeutralPhase

/-!
# The window and the Hand (T5)

* Clause (a) of the recomposed Hand at any phase, for any admissible weight.
* The enveloping weight `wHat`, its summation by parts, and clause (a) with it.
* The later lobes of the exact weight.
* The global maximum of the pressure, and the gap to the Thumb.

Named hypotheses kept: `TrudgianCount`, `SlabCount`.
No `sorry`, no `axiom`.
-/

open Complex MeasureTheory Set
open Topimatic

noncomputable section

namespace Topimatic.HandClauses

variable {ι : Type*}

/-! ## Clause (a) at any phase -/

/-- The value of one zero at a centre. -/
lemma kterm_val (γ : ι → ℂ) (S c x d : ℝ) (hS : S ≠ 0) (j : ι) (h : γ j = (x : ℂ) + (d : ℂ) * I) :
    kterm γ S c j = Real.exp ((d ^ 2 - (x - c) ^ 2) / S ^ 2) * Real.cos (2 * (x - c) * d / S ^ 2) := by
  unfold kterm
  rw [h, zero_term S c x d hS, neg_div, Real.cos_neg]

/-- **The core.** Zeros outside `s` are either near `x₁` with a non-positive term, or far with a
term below an admissible weight. -/
theorem core [DecidableEq ι] (Z : Spectrum ι) (φ Ifn : ℝ → ℝ) (hφ : AntitoneOn φ (Ici 0))
    (hφ0 : ∀ x, 0 ≤ x → 0 ≤ φ x) (hI0 : ∀ x, 0 ≤ x → 0 ≤ Ifn x)
    (hI : ∀ a b, 0 ≤ a → a ≤ b → (b - a) * φ b ≤ Ifn a - Ifn b)
    (x₁ g c ym yp S Y D A : ℝ) (N : ℕ → ℝ) (s : Finset ι) (hS : 0 < S)
    (hym : 0 ≤ ym) (hyp : 0 ≤ yp) (hY : 0 ≤ Y) (hD : 0 ≤ D) (hA : 0 ≤ A)
    (hcount : TrudgianCount Z.γ (c - Y) (c + Y) D A) (hslab : SlabCount Z.γ c Y N)
    (hN : Summable (fun j : ℕ => N j * φ (Y + j)))
    (hnear : ∀ i, i ∉ s → |(Z.γ i).re - x₁| < g → kterm Z.γ S c i ≤ 0)
    (hfar : ∀ i, ¬ |(Z.γ i).re - x₁| < g → kterm Z.γ S c i ≤ φ |(Z.γ i).re - c|)
    (hbelow : ∀ i, ¬ |(Z.γ i).re - x₁| < g → (Z.γ i).re < c → ym ≤ c - (Z.γ i).re)
    (habove : ∀ i, ¬ |(Z.γ i).re - x₁| < g → c ≤ (Z.γ i).re → yp ≤ (Z.γ i).re - c) :
    k Z.γ S c ≤ ∑ i ∈ s, kterm Z.γ S c i
      + (handPhiG φ Ifn D A ym + handPhiG φ Ifn D A yp + handTail φ Y N) := by
  rw [k_split Z.γ S c s (summable_kterm Z S c hS.ne')]
  have hsum := (summable_kterm Z S c hS.ne').subtype ((s : Set ι)ᶜ)
  have hrest : ∑' i : ↑((s : Set ι)ᶜ), kterm Z.γ S c i
      ≤ handPhiG φ Ifn D A ym + handPhiG φ Ifn D A yp + handTail φ Y N := by
    refine hsum.tsum_le_of_sum_le (fun u => ?_)
    set v := u.map (Function.Embedding.subtype _) with hv
    have hvs : ∀ i ∈ v, i ∉ s := by
      intro i hi
      obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hi
      exact fun h => j.2 (Finset.mem_coe.mpr h)
    have e : ∑ i ∈ u, kterm Z.γ S c (i : ι) = ∑ i ∈ v, kterm Z.γ S c i := by
      rw [hv, Finset.sum_map]; rfl
    show ∑ i ∈ u, kterm Z.γ S c (i : ι) ≤ _
    rw [e, ← Finset.sum_filter_add_sum_filter_not v (fun i => |(Z.γ i).re - x₁| < g)]
    have hP : ∑ i ∈ v.filter (fun i => |(Z.γ i).re - x₁| < g), kterm Z.γ S c i ≤ 0 :=
      Finset.sum_nonpos fun i hi =>
        hnear i (hvs i (Finset.mem_filter.mp hi).1) (Finset.mem_filter.mp hi).2
    have hR : ∑ i ∈ v.filter (fun i => ¬ |(Z.γ i).re - x₁| < g), kterm Z.γ S c i
        ≤ handPhiG φ Ifn D A ym + handPhiG φ Ifn D A yp + handTail φ Y N := by
      calc _ ≤ ∑ i ∈ v.filter (fun i => ¬ |(Z.γ i).re - x₁| < g), φ |(Z.γ i).re - c| :=
            Finset.sum_le_sum fun i hi => hfar i (Finset.mem_filter.mp hi).2
        _ ≤ _ := by
          apply hc_rest φ Ifn hφ hφ0 hI0 hI (fun i => (Z.γ i).re) c ym yp Y D A N hym hyp hY hD hA
            hcount hslab hN
          · intro i hi hlt
            exact hbelow i (Finset.mem_filter.mp hi).2 hlt
          · intro i hi hle
            exact habove i (Finset.mem_filter.mp hi).2 hle
    linarith
  linarith

/-- The two zeros of the pair at either centre `x₁ ∓ t` weigh `2 M cos 2θ`, at any phase. -/
theorem pair_sum (γ : ι → ℂ) (x t δ S : ℝ) (hS : S ≠ 0) (i₁ i₂ : ι) (hne : i₁ ≠ i₂) [DecidableEq ι]
    (h₁ : γ i₁ = (x : ℂ) + (δ : ℂ) * I) (h₂ : γ i₂ = (x : ℂ) + ((-δ : ℝ) : ℂ) * I) :
    (∑ i ∈ ({i₁, i₂} : Finset ι), kterm γ S (x - t) i
        = 2 * Real.exp ((δ ^ 2 - t ^ 2) / S ^ 2) * Real.cos (2 * t * δ / S ^ 2)) ∧
    (∑ i ∈ ({i₁, i₂} : Finset ι), kterm γ S (x + t) i
        = 2 * Real.exp ((δ ^ 2 - t ^ 2) / S ^ 2) * Real.cos (2 * t * δ / S ^ 2)) := by
  rw [Finset.sum_pair hne, Finset.sum_pair hne, kterm_val γ S _ x δ hS i₁ h₁,
    kterm_val γ S _ x (-δ) hS i₂ h₂, kterm_val γ S _ x δ hS i₁ h₁, kterm_val γ S _ x (-δ) hS i₂ h₂]
  have e1 : x - (x - t) = t := by ring
  have e2 : x - (x + t) = -t := by ring
  rw [e1, e2]
  have c1 : 2 * t * -δ / S ^ 2 = -(2 * t * δ / S ^ 2) := by ring
  have c2 : 2 * -t * δ / S ^ 2 = -(2 * t * δ / S ^ 2) := by ring
  have c3 : 2 * -t * -δ / S ^ 2 = 2 * t * δ / S ^ 2 := by ring
  have s1 : (-δ) ^ 2 = δ ^ 2 := by ring
  have s2 : (-t) ^ 2 = t ^ 2 := by ring
  rw [c1, c2, c3, s1, s2, Real.cos_neg]
  constructor <;> ring

/-- **Clause (a), for any admissible weight.** The bound holds at each centre, hence for the
maximum. `hfar` says that the weight majorises every zero outside the separation. -/
theorem clause_a_weight [DecidableEq ι] (Z : Spectrum ι) (φ Ifn : ℝ → ℝ) (hφ : AntitoneOn φ (Ici 0))
    (hφ0 : ∀ x, 0 ≤ x → 0 ≤ φ x) (hI0 : ∀ x, 0 ≤ x → 0 ≤ Ifn x)
    (hI : ∀ a b, 0 ≤ a → a ≤ b → (b - a) * φ b ≤ Ifn a - Ifn b)
    (x₁ t δ S g Y D A : ℝ) (N : ℕ → ℝ) (i₁ i₂ : ι) (hne : i₁ ≠ i₂)
    (h₁ : Z.γ i₁ = (x₁ : ℂ) + (δ : ℂ) * I) (h₂ : Z.γ i₂ = (x₁ : ℂ) + ((-δ : ℝ) : ℂ) * I)
    (hS : 0 < S) (ht : 0 < t) (htg : t < g) (hY : 0 ≤ Y) (hD : 0 ≤ D) (hA : 0 ≤ A)
    (hsep : ∀ i, |(Z.γ i).re - x₁| < g → i = i₁ ∨ i = i₂)
    (hcm : TrudgianCount Z.γ (x₁ - t - Y) (x₁ - t + Y) D A) (hsm : SlabCount Z.γ (x₁ - t) Y N)
    (hcp : TrudgianCount Z.γ (x₁ + t - Y) (x₁ + t + Y) D A) (hsp : SlabCount Z.γ (x₁ + t) Y N)
    (hN : Summable (fun j : ℕ => N j * φ (Y + j)))
    (hfar : ∀ c i, kterm Z.γ S c i ≤ φ |(Z.γ i).re - c|) :
    max (k Z.γ S (x₁ - t)) (k Z.γ S (x₁ + t))
      ≤ 2 * Real.exp ((δ ^ 2 - t ^ 2) / S ^ 2) * Real.cos (2 * t * δ / S ^ 2)
        + (handPhiG φ Ifn D A (g - t) + handPhiG φ Ifn D A (g + t) + handTail φ Y N) := by
  obtain ⟨pm, pp⟩ := pair_sum Z.γ x₁ t δ S hS.ne' i₁ i₂ hne h₁ h₂
  have hnear : ∀ c i, i ∉ ({i₁, i₂} : Finset ι) → |(Z.γ i).re - x₁| < g → kterm Z.γ S c i ≤ 0 := by
    intro c i hi hg
    exact absurd (by simpa using hsep i hg) hi
  apply max_le
  · have := core Z φ Ifn hφ hφ0 hI0 hI x₁ g (x₁ - t) (g - t) (g + t) S Y D A N {i₁, i₂} hS
      (by linarith) (by linarith) hY hD hA hcm hsm hN (hnear _) (fun i _ => hfar _ i)
      (fun i hi hlt => by
        have h' := not_lt.mp hi
        rcases le_abs'.mp h' with h1 | h1 <;> linarith)
      (fun i hi hle => by
        have h' := not_lt.mp hi
        rcases le_abs'.mp h' with h1 | h1 <;> linarith)
    rw [pm] at this; exact this
  · have := core Z φ Ifn hφ hφ0 hI0 hI x₁ g (x₁ + t) (g + t) (g - t) S Y D A N {i₁, i₂} hS
      (by linarith) (by linarith) hY hD hA hcp hsp hN (hnear _) (fun i _ => hfar _ i)
      (fun i hi hlt => by
        have h' := not_lt.mp hi
        rcases le_abs'.mp h' with h1 | h1 <;> linarith)
      (fun i hi hle => by
        have h' := not_lt.mp hi
        rcases le_abs'.mp h' with h1 | h1 <;> linarith)
    rw [pp] at this; linarith

/-- **Clause (a): at any phase, with the paper's `Φ`.** For a pair of simple zeros, or a
double zero on the line (`δ = 0`, `i₁ ≠ i₂`). -/
theorem clause_a [DecidableEq ι] (Z : Spectrum ι) (x₁ t δ S g Y D A : ℝ) (N : ℕ → ℝ) (i₁ i₂ : ι)
    (hne : i₁ ≠ i₂) (h₁ : Z.γ i₁ = (x₁ : ℂ) + (δ : ℂ) * I)
    (h₂ : Z.γ i₂ = (x₁ : ℂ) + ((-δ : ℝ) : ℂ) * I)
    (hS : 0 < S) (ht : 0 < t) (htg : t < g) (hY : 0 ≤ Y) (hD : 0 ≤ D) (hA : 0 ≤ A)
    (hsep : ∀ i, |(Z.γ i).re - x₁| < g → i = i₁ ∨ i = i₂)
    (hcm : TrudgianCount Z.γ (x₁ - t - Y) (x₁ - t + Y) D A) (hsm : SlabCount Z.γ (x₁ - t) Y N)
    (hcp : TrudgianCount Z.γ (x₁ + t - Y) (x₁ + t + Y) D A) (hsp : SlabCount Z.γ (x₁ + t) Y N)
    (hN : Summable (fun j : ℕ => N j * hcPhi S (Y + j))) :
    max (k Z.γ S (x₁ - t)) (k Z.γ S (x₁ + t))
      ≤ 2 * Real.exp ((δ ^ 2 - t ^ 2) / S ^ 2) * Real.cos (2 * t * δ / S ^ 2)
        + (handPhi S D A (g - t) + handPhi S D A (g + t) + handTail (hcPhi S) Y N) :=
  clause_a_weight Z (hcPhi S) (hcTail S) (hcPhi_anti S) (fun x _ => (hcPhi_pos S x).le)
    (fun x _ => hcTail_nonneg S x hS) (fun a b ha hab => hcTail_sub S a b hS ha hab)
    x₁ t δ S g Y D A N i₁ i₂ hne h₁ h₂ hS ht htg hY hD hA hsep hcm hsm hcp hsp hN
    (fun c i => (le_abs_self _).trans (kterm_le_hcPhi Z S c hS.ne' i))




/-! ## The enveloping weight -/

open Topimatic.ExactWeight

/-- `ŵ(y) = sup_{y' ≥ y, 0 ≤ d < 1/2} max(f(y', d), 0)`. -/
def wHat (S y : ℝ) : ℝ :=
  sSup {v | ∃ y' d : ℝ, y ≤ y' ∧ 0 ≤ d ∧ d < 1 / 2 ∧ v = max (weight S y' d) 0}

lemma wHat_set_nonempty (S y : ℝ) :
    {v | ∃ y' d : ℝ, y ≤ y' ∧ 0 ≤ d ∧ d < 1 / 2 ∧ v = max (weight S y' d) 0}.Nonempty :=
  ⟨_, y, 0, le_rfl, le_rfl, by norm_num, rfl⟩

lemma wHat_mem_le (S : ℝ) (hS : 0 < S) (y' d : ℝ) (hd0 : 0 ≤ d) (hd : d < 1 / 2) :
    max (weight S y' d) 0 ≤ hcPhi S y' := by
  apply max_le _ (hcPhi_pos S y').le
  have := weight_le_paper S y' d hS (by rw [abs_of_nonneg hd0]; exact hd.le)
  simpa [hcPhi] using this

lemma wHat_bdd (S y : ℝ) (hS : 0 < S) :
    BddAbove {v | ∃ y' d : ℝ, y ≤ y' ∧ 0 ≤ d ∧ d < 1 / 2 ∧ v = max (weight S y' d) 0} := by
  refine ⟨Real.exp ((1 / 4) / S ^ 2), ?_⟩
  rintro v ⟨y', d, -, hd0, hd, rfl⟩
  refine (wHat_mem_le S hS y' d hd0 hd).trans ?_
  unfold hcPhi
  apply Real.exp_le_exp.mpr
  apply div_le_div_of_nonneg_right _ (sq_nonneg S)
  nlinarith [sq_nonneg y']

lemma wHat_nonneg (S y : ℝ) (hS : 0 < S) : 0 ≤ wHat S y :=
  (le_max_right (weight S y 0) 0).trans
    (le_csSup (wHat_bdd S y hS) ⟨y, 0, le_rfl, le_rfl, by norm_num, rfl⟩)

lemma wHat_anti (S : ℝ) (hS : 0 < S) : Antitone (wHat S) := by
  intro a b hab
  apply csSup_le_csSup (wHat_bdd S a hS) (wHat_set_nonempty S b)
  rintro v ⟨y', d, hy, hd0, hd, rfl⟩
  exact ⟨y', d, hab.trans hy, hd0, hd, rfl⟩

/-- Lemma, point (4), for the envelope: `ŵ(y) ≤ e^{(1/4 − y²)/S²}` for `y ≥ 0`. -/
theorem wHat_le_paper (S y : ℝ) (hS : 0 < S) (hy : 0 ≤ y) : wHat S y ≤ hcPhi S y := by
  apply csSup_le (wHat_set_nonempty S y)
  rintro v ⟨y', d, hyy, hd0, hd, rfl⟩
  exact (wHat_mem_le S hS y' d hd0 hd).trans (hcPhi_anti S (mem_Ici.mpr hy) (mem_Ici.mpr (hy.trans hyy)) hyy)

/-- Each zero weighs at most `ŵ` at its distance. -/
theorem kterm_le_wHat (Z : Spectrum ι) (S c : ℝ) (hS : 0 < S) (i : ι) :
    kterm Z.γ S c i ≤ wHat S |(Z.γ i).re - c| := by
  have hd := Z.strip i
  have e : kterm Z.γ S c i = weight S |(Z.γ i).re - c| |(Z.γ i).im| := by
    rw [kterm_eq Z.γ S c hS.ne' i]
    unfold weight ex
    rw [sq_abs, sq_abs]
    congr 1
    have : 2 * |(Z.γ i).re - c| * |(Z.γ i).im| / S ^ 2
        = |2 * ((Z.γ i).re - c) * (Z.γ i).im / S ^ 2| := by
      rw [abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos (by positivity : 0 < S ^ 2)]
    rw [this, Real.cos_abs]
  rw [e]
  exact (le_max_left _ _).trans
    (le_csSup (wHat_bdd S _ hS) ⟨_, _, le_rfl, abs_nonneg _, hd, rfl⟩)

/-- `I(a) = ∫_a^∞ ŵ`. -/
def wInt (S a : ℝ) : ℝ := ∫ u in Ioi a, wHat S u

lemma hcPhi_integrable (S : ℝ) (hS : 0 < S) : Integrable (hcPhi S) := by
  have h : Integrable (fun u : ℝ => Real.exp (-(1 / S ^ 2) * u ^ 2)) :=
    integrable_exp_neg_mul_sq (by positivity)
  refine (h.const_mul (Real.exp ((1 / 4) / S ^ 2))).congr (Filter.Eventually.of_forall fun u => ?_)
  show Real.exp ((1 / 4) / S ^ 2) * Real.exp (-(1 / S ^ 2) * u ^ 2) = hcPhi S u
  unfold hcPhi
  rw [← Real.exp_add]
  congr 1
  field_simp
  ring

lemma wHat_integrableOn (S a : ℝ) (hS : 0 < S) (ha : 0 ≤ a) : IntegrableOn (wHat S) (Ioi a) := by
  refine ((hcPhi_integrable S hS).integrableOn (s := Ioi a)).mono'
    (wHat_anti S hS).measurable.aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun u hu => ?_))
  have hu0 : 0 ≤ u := ha.trans (le_of_lt hu)
  rw [Real.norm_eq_abs, abs_of_nonneg (wHat_nonneg S u hS)]
  exact wHat_le_paper S u hS hu0

lemma wInt_nonneg (S a : ℝ) (hS : 0 < S) : 0 ≤ wInt S a :=
  setIntegral_nonneg measurableSet_Ioi fun u _ => wHat_nonneg S u hS

lemma wInt_sub (S a b : ℝ) (hS : 0 < S) (ha : 0 ≤ a) (hab : a ≤ b) :
    (b - a) * wHat S b ≤ wInt S a - wInt S b := by
  have hA := wHat_integrableOn S a hS ha
  have hii : IntervalIntegrable (wHat S) volume a b := (wHat_anti S hS).intervalIntegrable
  have hadd := intervalIntegral.integral_interval_add_Ioi hA (wHat_integrableOn S b hS (ha.trans hab))
  have hlow : (b - a) * wHat S b ≤ ∫ u in a..b, wHat S u := by
    have h := intervalIntegral.integral_mono_on (f := fun _ : ℝ => wHat S b) hab
      intervalIntegrable_const hii (fun u hu => wHat_anti S hS hu.2)
    simpa [intervalIntegral.integral_const, smul_eq_mul] using h
  unfold wInt
  linarith

/-- **Clause (a) with the exact weight, at any phase.** -/
theorem clause_a_hat [DecidableEq ι] (Z : Spectrum ι) (x₁ t δ S g Y D A : ℝ) (N : ℕ → ℝ) (i₁ i₂ : ι)
    (hne : i₁ ≠ i₂) (h₁ : Z.γ i₁ = (x₁ : ℂ) + (δ : ℂ) * I)
    (h₂ : Z.γ i₂ = (x₁ : ℂ) + ((-δ : ℝ) : ℂ) * I)
    (hS : 0 < S) (ht : 0 < t) (htg : t < g) (hY : 0 ≤ Y) (hD : 0 ≤ D) (hA : 0 ≤ A)
    (hsep : ∀ i, |(Z.γ i).re - x₁| < g → i = i₁ ∨ i = i₂)
    (hcm : TrudgianCount Z.γ (x₁ - t - Y) (x₁ - t + Y) D A) (hsm : SlabCount Z.γ (x₁ - t) Y N)
    (hcp : TrudgianCount Z.γ (x₁ + t - Y) (x₁ + t + Y) D A) (hsp : SlabCount Z.γ (x₁ + t) Y N)
    (hN : Summable (fun j : ℕ => N j * wHat S (Y + j))) :
    max (k Z.γ S (x₁ - t)) (k Z.γ S (x₁ + t))
      ≤ 2 * Real.exp ((δ ^ 2 - t ^ 2) / S ^ 2) * Real.cos (2 * t * δ / S ^ 2)
        + (handPhiG (wHat S) (wInt S) D A (g - t) + handPhiG (wHat S) (wInt S) D A (g + t)
          + handTail (wHat S) Y N) :=
  clause_a_weight Z (wHat S) (wInt S) ((wHat_anti S hS).antitoneOn _) (fun x _ => wHat_nonneg S x hS)
    (fun x _ => wInt_nonneg S x hS) (fun a b ha hab => wInt_sub S a b hS ha hab)
    x₁ t δ S g Y D A N i₁ i₂ hne h₁ h₂ hS ht htg hY hD hA hsep hcm hsm hcp hsp hN
    (fun c i => kterm_le_wHat Z S c hS i)

/-- Lemma, point (2), as the article writes it: with no later lobe, the sup over the deviation at `y`
is the weight on the line. -/
theorem sup_at_line (S y : ℝ) (hS : 0 < S) (hy : S ^ 2 ≤ 2 * y ^ 2) (hy0 : 0 ≤ y)
    (hyc : y ≤ 3 * Real.pi * S ^ 2 / 2) :
    IsGreatest {v | ∃ d : ℝ, 0 ≤ d ∧ d < 1 / 2 ∧ v = max (weight S y d) 0} (Real.exp (-(y ^ 2) / S ^ 2)) := by
  constructor
  · refine ⟨0, le_rfl, by norm_num, ?_⟩
    have : weight S y 0 = Real.exp (-(y ^ 2) / S ^ 2) := by
      unfold weight; simp
    rw [this, max_eq_left (Real.exp_pos _).le]
  · rintro v ⟨d, hd0, hd, rfl⟩
    exact max_le (weight_le_line S y d hS hy hy0 hyc hd0 hd) (Real.exp_pos _).le

/-- The paper's tail is the integral of the paper's weight. -/
lemma hcPhi_integral (S a : ℝ) (hS : 0 < S) : ∫ u in Ioi a, hcPhi S u = hcTail S a := by
  have e : ∀ u, hcPhi S u = Real.exp (1 / (4 * S ^ 2)) * Real.exp (-((1 / S) * u) ^ 2) := by
    intro u
    unfold hcPhi
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  simp_rw [e]
  rw [MeasureTheory.integral_const_mul]
  have h := integral_comp_mul_left_Ioi (fun t : ℝ => Real.exp (-t ^ 2)) a (show 0 < 1 / S by positivity)
  rw [h, smul_eq_mul]
  unfold hcTail erfcB
  have ha : 1 / S * a = a / S := by ring
  rw [ha]
  have hsq : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp

/-- **`Φ̂ ≤ Φ`.** -/
theorem phiHat_le_phi (S D A y₀ : ℝ) (hS : 0 < S) (hD : 0 ≤ D) (hA : 0 ≤ A) (hy : 0 ≤ y₀) :
    handPhiG (wHat S) (wInt S) D A y₀ ≤ handPhi S D A y₀ := by
  have h1 := wHat_le_paper S y₀ hS hy
  have h2 : wInt S y₀ ≤ hcTail S y₀ := by
    rw [← hcPhi_integral S y₀ hS]
    exact setIntegral_mono_on (wHat_integrableOn S y₀ hS hy)
      ((hcPhi_integrable S hS).integrableOn) measurableSet_Ioi
      (fun u hu => wHat_le_paper S u hS (hy.trans (le_of_lt hu)))
  unfold handPhi handPhiG
  have := mul_le_mul_of_nonneg_left h1 hA
  have := mul_le_mul_of_nonneg_left h2 hD
  linarith


/-! ## The global maximum of the pressure -/

open Topimatic.TwoLevels

/-- **The gap to the Thumb.** At the root `t_m`, `0 < t_p − t_m ≤ πS⁴/(4δ³)`. -/
theorem void_gap (S δ t : ℝ) (hS : S ≠ 0) (hδ : 0 < δ) (ht : 0 < t)
    (hv : 2 * t * δ / S ^ 2 = Real.pi / 2 + Real.arctan (δ / t)) :
    0 < Real.pi * S ^ 2 / (2 * δ) - t ∧
      Real.pi * S ^ 2 / (2 * δ) - t ≤ Real.pi * S ^ 4 / (4 * δ ^ 3) := by
  have hS2 : 0 < S ^ 2 := by positivity
  obtain ⟨-, htp⟩ := void_between S δ t hS hδ ht hv
  refine ⟨by linarith, ?_⟩
  have hc : Real.arctan (δ / t) = Real.pi / 2 - Real.arctan (t / δ) := by
    have h := Real.arctan_inv_of_pos (show 0 < t / δ by positivity)
    rw [inv_div] at h
    exact h
  have hat : Real.arctan (t / δ) ≤ t / δ := by
    have h := Real.le_tan (Real.arctan_pos.mpr (show 0 < t / δ by positivity)).le
      (Real.arctan_lt_pi_div_two _)
    rwa [Real.tan_arctan] at h
  have key : Real.pi * S ^ 2 / (2 * δ) - t = S ^ 2 / (2 * δ) * Real.arctan (t / δ) := by
    have e : t = S ^ 2 / (2 * δ) * (2 * t * δ / S ^ 2) := by field_simp
    rw [hv, hc] at e
    have e' : t = S ^ 2 / (2 * δ) * (Real.pi - Real.arctan (t / δ)) := by
      rw [show Real.pi - Real.arctan (t / δ)
        = Real.pi / 2 + (Real.pi / 2 - Real.arctan (t / δ)) by ring]; exact e
    have : Real.pi * S ^ 2 / (2 * δ) = S ^ 2 / (2 * δ) * Real.pi := by ring
    rw [this]; nlinarith
  rw [key]
  have hq : 0 ≤ S ^ 2 / (2 * δ) := by positivity
  have h1 : S ^ 2 / (2 * δ) * Real.arctan (t / δ) ≤ S ^ 2 / (2 * δ) * (t / δ) :=
    mul_le_mul_of_nonneg_left hat hq
  have h2 : t / δ ≤ Real.pi * S ^ 2 / (2 * δ) / δ := div_le_div_of_nonneg_right htp.le hδ.le
  have h3 : S ^ 2 / (2 * δ) * (t / δ) ≤ S ^ 2 / (2 * δ) * (Real.pi * S ^ 2 / (2 * δ) / δ) :=
    mul_le_mul_of_nonneg_left h2 hq
  have e4 : S ^ 2 / (2 * δ) * (Real.pi * S ^ 2 / (2 * δ) / δ) = Real.pi * S ^ 4 / (4 * δ ^ 3) := by
    field_simp; ring
  linarith

/-- At a stationary point of the pressure, `|cos 2θ| = δ/√(s² + δ²)`. -/
lemma abs_cos_at_stationary (s δ c n : ℝ) (hδ : 0 < δ) (hs : 0 < s) (h : s * c + δ * n = 0)
    (hu : c ^ 2 + n ^ 2 = 1) : |c| = δ / Real.sqrt (s ^ 2 + δ ^ 2) := by
  have hA : 0 < s ^ 2 + δ ^ 2 := by positivity
  have hr := Real.sqrt_pos.mpr hA
  rw [eq_div_iff hr.ne']
  have h2 : (|c| * Real.sqrt (s ^ 2 + δ ^ 2)) ^ 2 = δ ^ 2 := by
    rw [mul_pow, sq_abs, Real.sq_sqrt hA.le]
    have h5 : δ * n = -(s * c) := by linarith
    have h3 : (δ * n) ^ 2 = (s * c) ^ 2 := by rw [h5]; ring
    have hn : n ^ 2 = 1 - c ^ 2 := by linarith
    have h6 : δ ^ 2 * (1 - c ^ 2) = s ^ 2 * c ^ 2 := by rw [← hn]; linarith [mul_pow δ n 2, mul_pow s c 2]
    linarith
  have h4 : 0 ≤ |c| * Real.sqrt (s ^ 2 + δ ^ 2) := by positivity
  exact (pow_left_inj₀ h4 hδ.le (by norm_num)).mp h2

/-- The value of the pressure at a stationary point, as a function of the point. -/
def stV (S δ s : ℝ) : ℝ := 2 * Real.exp ((δ ^ 2 - s ^ 2) / S ^ 2) * (δ / Real.sqrt (s ^ 2 + δ ^ 2))

lemma stV_strictAnti (S δ s s1 : ℝ) (hS : 0 < S) (hδ : 0 < δ) (hs : 0 < s) (hss : s < s1) :
    stV S δ s1 < stV S δ s := by
  unfold stV
  have hS2 : 0 < S ^ 2 := by positivity
  have hsq : s ^ 2 < s1 ^ 2 := by nlinarith
  have he : Real.exp ((δ ^ 2 - s1 ^ 2) / S ^ 2) < Real.exp ((δ ^ 2 - s ^ 2) / S ^ 2) :=
    Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (by linarith) hS2)
  have hA : 0 < s ^ 2 + δ ^ 2 := by positivity
  have hr : Real.sqrt (s ^ 2 + δ ^ 2) ≤ Real.sqrt (s1 ^ 2 + δ ^ 2) := Real.sqrt_le_sqrt (by linarith)
  have hq : δ / Real.sqrt (s1 ^ 2 + δ ^ 2) ≤ δ / Real.sqrt (s ^ 2 + δ ^ 2) :=
    div_le_div_of_nonneg_left hδ.le (Real.sqrt_pos.mpr hA) hr
  have hq0 : 0 < δ / Real.sqrt (s1 ^ 2 + δ ^ 2) := by positivity
  have hE0 := Real.exp_pos ((δ ^ 2 - s ^ 2) / S ^ 2)
  nlinarith [mul_lt_mul_of_pos_right he hq0, mul_le_mul_of_nonneg_left hq hE0.le]

/-- A maximum of the pressure off the root gives a stationary point there. -/
lemma stationary_of_localMax (S δ s : ℝ) (hS : 0 < S)
    (h : IsLocalMax (fun x => -f S δ x) s) :
    s * Real.cos (2 * s * δ / S ^ 2) + δ * Real.sin (2 * s * δ / S ^ 2) = 0 := by
  have hd := (hasDerivAt_f S δ s).neg
  have h0 := h.hasDerivAt_eq_zero hd
  have hE := Real.exp_pos ((δ ^ 2 - s ^ 2) / S ^ 2)
  have hne : (4 / S ^ 2) * Real.exp ((δ ^ 2 - s ^ 2) / S ^ 2) ≠ 0 := by positivity
  have : (4 / S ^ 2) * Real.exp ((δ ^ 2 - s ^ 2) / S ^ 2)
      * (s * Real.cos (2 * s * δ / S ^ 2) + δ * Real.sin (2 * s * δ / S ^ 2)) = 0 := by linarith
  exact (mul_eq_zero.mp this).resolve_left hne

/-- Pressure at a stationary point is at most `stV`. -/
lemma pressure_le_stV (S δ s : ℝ) (hδ : 0 < δ) (hs : 0 < s)
    (h : s * Real.cos (2 * s * δ / S ^ 2) + δ * Real.sin (2 * s * δ / S ^ 2) = 0) :
    -f S δ s ≤ stV S δ s := by
  have hc := abs_cos_at_stationary s δ _ _ hδ hs h (Real.cos_sq_add_sin_sq _)
  unfold f stV
  rw [← hc]
  have hE := Real.exp_pos ((δ ^ 2 - s ^ 2) / S ^ 2)
  nlinarith [mul_le_mul_of_nonneg_left (neg_abs_le (Real.cos (2 * s * δ / S ^ 2))) hE.le]

/-- **The global maximum.** At the root `t_m` of `2θ = π/2 + χ`, the pressure `−f` has a
strict global maximum on `t > 0`. -/
theorem void_global_max (S δ tm t : ℝ) (hS : 0 < S) (hδ : 0 < δ) (htm : 0 < tm) (ht : 0 < t) (hne : t ≠ tm)
    (hv : 2 * tm * δ / S ^ 2 = Real.pi / 2 + Real.arctan (δ / tm)) : -f S δ t < -f S δ tm := by
  have hS2 : 0 < S ^ 2 := by positivity
  obtain ⟨hst, hval⟩ := stationary_at_void S δ tm htm hv
  have hχ : 0 < Real.arctan (δ / tm) := Real.arctan_pos.mpr (by positivity)
  have hχ1 := Real.arctan_lt_pi_div_two (δ / tm)
  have hsinχ : 0 < Real.sin (Real.arctan (δ / tm)) :=
    Real.sin_pos_of_pos_of_lt_pi hχ (by linarith [Real.pi_pos])
  have hE := Real.exp_pos ((δ ^ 2 - tm ^ 2) / S ^ 2)
  have hVal : 0 < -f S δ tm := by rw [hval]; simp only [neg_neg]; positivity
  have hcos : Real.cos (2 * tm * δ / S ^ 2) < 0 := by
    rw [hv, add_comm, Real.cos_add_pi_div_two]; linarith
  have heqV : -f S δ tm = stV S δ tm := by
    have hc := abs_cos_at_stationary tm δ _ _ hδ htm hst (Real.cos_sq_add_sin_sq _)
    unfold f stV
    rw [← hc, abs_of_neg hcos]; ring
  have hcont : Continuous (fun x => -f S δ x) :=
    (continuous_iff_continuousAt.mpr fun x => (hasDerivAt_f S δ x).continuousAt).neg
  by_contra hcon
  have hge : -f S δ tm ≤ -f S δ t := not_lt.mp hcon
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · -- below the root: no stationary point
    obtain ⟨s, hsI, hsM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := tm)).exists_isMaxOn
      (nonempty_Icc.mpr htm.le) hcont.continuousOn
    obtain ⟨s1, hs1I, hs1M, hs1ne⟩ : ∃ s1 ∈ Icc (0 : ℝ) tm, IsMaxOn (fun x => -f S δ x) (Icc 0 tm) s1 ∧ s1 ≠ tm := by
      by_cases h : s = tm
      · refine ⟨t, ⟨ht.le, hlt.le⟩, ?_, hne⟩
        intro x hx
        have h1 : -f S δ x ≤ -f S δ s := hsM hx
        rw [h] at h1
        exact h1.trans hge
      · exact ⟨s, hsI, hsM, h⟩
    have hs10 : s1 ≠ 0 := by
      rintro rfl
      have h1 : -f S δ tm ≤ -f S δ 0 := hs1M ⟨htm.le, le_rfl⟩
      have h2 : -f S δ 0 < 0 := by
        unfold f
        simp only [mul_zero, zero_mul, zero_div, Real.cos_zero, mul_one]
        have := Real.exp_pos ((δ ^ 2 - (0:ℝ) ^ 2) / S ^ 2)
        linarith
      linarith
    have hs1pos : 0 < s1 := lt_of_le_of_ne hs1I.1 (Ne.symm hs10)
    have hs1lt : s1 < tm := lt_of_le_of_ne hs1I.2 hs1ne
    have hloc : IsLocalMax (fun x => -f S δ x) s1 :=
      hs1M.isLocalMax (Icc_mem_nhds hs1pos hs1lt)
    have hst1 := stationary_of_localMax S δ s1 hS hloc
    set v := 2 * s1 * δ / S ^ 2 with hvdef
    have hv0 : 0 < v := by positivity
    have hvlt : v < 2 * tm * δ / S ^ 2 := div_lt_div_of_pos_right (by nlinarith) hS2
    have hvpi : v < Real.pi := by rw [hv] at hvlt; linarith
    have hsinv := Real.sin_pos_of_pos_of_lt_pi hv0 hvpi
    have hcosv : Real.cos v < 0 := by
      have h1 : s1 * Real.cos v = -(δ * Real.sin v) := by linarith
      have h2 : s1 * Real.cos v < 0 := by rw [h1]; have := mul_pos hδ hsinv; linarith
      by_contra hc
      have := mul_nonneg hs1pos.le (not_lt.mp hc)
      linarith
    have hvgt : Real.pi / 2 < v := by
      by_contra hc
      have := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) (not_lt.mp hc)
      linarith
    have hw0 : v - Real.pi / 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith [Real.pi_pos], by linarith⟩
    have hsw : Real.sin (v - Real.pi / 2) = -Real.cos v := Real.sin_sub_pi_div_two v
    have hcw : Real.cos (v - Real.pi / 2) = Real.sin v := Real.cos_sub_pi_div_two v
    have htan : Real.tan (v - Real.pi / 2) = δ / s1 := by
      rw [Real.tan_eq_sin_div_cos, hsw, hcw, div_eq_div_iff hsinv.ne' hs1pos.ne']
      linarith
    have hroot : v = Real.pi / 2 + Real.arctan (δ / s1) := by
      rw [← htan, Real.arctan_tan hw0.1 hw0.2]; ring
    exact hs1ne (void_unique S δ s1 tm hS.ne' hδ hs1pos htm hroot hv)
  · -- above the root
    set Val := -f S δ tm with hValdef
    set K := 2 / Val with hK
    have hK0 : 0 < K := by positivity
    set T := max t (Real.sqrt (δ ^ 2 + S ^ 2 * K)) + 1 with hT
    have hTt : t < T := by
      have := le_max_left t (Real.sqrt (δ ^ 2 + S ^ 2 * K)); rw [hT]; linarith
    have hTpos : 0 < T := by linarith
    have hTsq : δ ^ 2 + S ^ 2 * K ≤ T ^ 2 := by
      have h1 : Real.sqrt (δ ^ 2 + S ^ 2 * K) ≤ T := by
        have := le_max_right t (Real.sqrt (δ ^ 2 + S ^ 2 * K)); rw [hT]; linarith
      exact (Real.sqrt_le_left hTpos.le).mp h1
    have hPT : -f S δ T < Val := by
      have hexp : Real.exp ((δ ^ 2 - T ^ 2) / S ^ 2) ≤ Real.exp (-K) := by
        apply Real.exp_le_exp.mpr
        rw [div_le_iff₀ hS2]; nlinarith
      have hK1 : Real.exp (-K) * (K + 1) ≤ 1 := by
        have h := Real.add_one_le_exp K
        have h3 := mul_le_mul_of_nonneg_left h (Real.exp_pos (-K)).le
        rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h3
      have hbound : -f S δ T ≤ 2 * Real.exp (-K) := by
        unfold f
        have h1 := Real.neg_one_le_cos (2 * T * δ / S ^ 2)
        have hE1 := Real.exp_pos ((δ ^ 2 - T ^ 2) / S ^ 2)
        nlinarith
      have h2 : 2 * Real.exp (-K) < Val := by
        have hKV : K * Val = 2 := by rw [hK]; field_simp
        have he := Real.exp_pos (-K)
        nlinarith
      linarith
    obtain ⟨s, hsI, hsM⟩ := (isCompact_Icc (a := tm) (b := T)).exists_isMaxOn
      (nonempty_Icc.mpr (hgt.le.trans hTt.le)) hcont.continuousOn
    obtain ⟨s1, hs1I, hs1M, hs1ne⟩ : ∃ s1 ∈ Icc tm T, IsMaxOn (fun x => -f S δ x) (Icc tm T) s1 ∧ s1 ≠ tm := by
      by_cases h : s = tm
      · refine ⟨t, ⟨hgt.le, hTt.le⟩, ?_, hne⟩
        intro x hx
        have h1 : -f S δ x ≤ -f S δ s := hsM hx
        rw [h] at h1
        exact h1.trans hge
      · exact ⟨s, hsI, hsM, h⟩
    have hs1val : Val ≤ -f S δ s1 := hs1M ⟨le_rfl, hgt.le.trans hTt.le⟩
    have hs1T : s1 ≠ T := by rintro rfl; linarith
    have hs1gt : tm < s1 := lt_of_le_of_ne hs1I.1 (Ne.symm hs1ne)
    have hs1lt : s1 < T := lt_of_le_of_ne hs1I.2 hs1T
    have hloc : IsLocalMax (fun x => -f S δ x) s1 := hs1M.isLocalMax (Icc_mem_nhds hs1gt hs1lt)
    have hst1 := stationary_of_localMax S δ s1 hS hloc
    have h1 := pressure_le_stV S δ s1 hδ (htm.trans hs1gt) hst1
    have h2 := stV_strictAnti S δ tm s1 hS hδ htm hs1gt
    linarith

/-! ## The later lobes -/

/-- `tan u − u` grows on the arc. -/
lemma tan_sub_ge (a b : ℝ) (ha : -(Real.pi / 2) < a) (hab : a ≤ b) (hb : b < Real.pi / 2) :
    b - a ≤ Real.tan b - Real.tan a := by
  have hcos : ∀ x ∈ Icc a b, Real.cos x ≠ 0 := fun x hx =>
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1], by linarith [hx.2]⟩).ne'
  have hd : ∀ x ∈ Icc a b, HasDerivAt (fun x => Real.tan x - x) (1 / Real.cos x ^ 2 - 1) x := fun x hx =>
    (Real.hasDerivAt_tan (hcos x hx)).sub (hasDerivAt_id x)
  have hm : MonotoneOn (fun x => Real.tan x - x) (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
    · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hxI := interior_subset hx
      rw [(hd x hxI).deriv]
      have hc : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [hxI.1], by linarith [hxI.2]⟩
      have hc1 : Real.cos x ^ 2 ≤ 1 := by nlinarith [Real.cos_sq_add_sin_sq x, sq_nonneg (Real.sin x)]
      have : 1 ≤ 1 / Real.cos x ^ 2 := by
        rw [le_div_iff₀ (by positivity)]; linarith
      linarith
  have := hm (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  simp only at this
  linarith

/-- The phase on lobe `k`. -/
def uk (S y : ℝ) (k : ℕ) (d : ℝ) : ℝ := 2 * y * d / S ^ 2 - k * (2 * Real.pi)

/-- The slope of `log f` in `d`, on lobe `k`. -/
def slope (S y : ℝ) (k : ℕ) (d : ℝ) : ℝ := 2 * d / S ^ 2 - 2 * y / S ^ 2 * Real.tan (uk S y k d)

lemma uk_mono (S y : ℝ) (k : ℕ) (hS : 0 < S) (hy : 0 < y) {a b : ℝ} (hab : a ≤ b) :
    uk S y k a ≤ uk S y k b := by
  unfold uk
  have : 2 * y * a / S ^ 2 ≤ 2 * y * b / S ^ 2 :=
    div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  linarith

/-- The slope decreases along a lobe: `log f` is concave there, for `y ≥ S/√2`. -/
lemma slope_anti (S y : ℝ) (k : ℕ) (hS : 0 < S) (hy : 0 < y) (hyS : S ^ 2 ≤ 2 * y ^ 2) {a b : ℝ}
    (hab : a ≤ b) (ha : -(Real.pi / 2) < uk S y k a) (hb : uk S y k b < Real.pi / 2) :
    slope S y k b ≤ slope S y k a := by
  have ht := tan_sub_ge _ _ ha (uk_mono S y k hS hy hab) hb
  have hdu : uk S y k b - uk S y k a = 2 * y * (b - a) / S ^ 2 := by unfold uk; ring
  rw [hdu] at ht
  have hS2 : 0 < S ^ 2 := by positivity
  have hq : 0 < 2 * y / S ^ 2 := by positivity
  have h1 := mul_le_mul_of_nonneg_left ht hq.le
  have e : slope S y k a - slope S y k b
      = 2 * y / S ^ 2 * (Real.tan (uk S y k b) - Real.tan (uk S y k a)) - 2 * (b - a) / S ^ 2 := by
    unfold slope; ring
  have h2 : 2 * (b - a) / S ^ 2 ≤ 2 * y / S ^ 2 * (2 * y * (b - a) / S ^ 2) := by
    have e2 : 2 * y / S ^ 2 * (2 * y * (b - a) / S ^ 2)
        = (2 * (b - a) / S ^ 2) * (2 * y ^ 2 / S ^ 2) := by field_simp
    rw [e2]
    have h3 : 1 ≤ 2 * y ^ 2 / S ^ 2 := by rwa [le_div_iff₀ hS2, one_mul]
    have h4 : 0 ≤ 2 * (b - a) / S ^ 2 := by
      apply div_nonneg _ hS2.le; linarith
    nlinarith
  linarith

/-- `log f` on lobe `k`. -/
def logW (S y : ℝ) (k : ℕ) (d : ℝ) : ℝ :=
  (d ^ 2 - y ^ 2) / S ^ 2 + Real.log (Real.cos (uk S y k d))

lemma weight_eq_exp (S y : ℝ) (k : ℕ) (d : ℝ) (hc : 0 < Real.cos (uk S y k d)) :
    weight S y d = Real.exp (logW S y k d) := by
  have hc1 : Real.cos (uk S y k d) = Real.cos (2 * y * d / S ^ 2) := by
    unfold uk; rw [Real.cos_sub_nat_mul_two_pi]
  unfold weight logW
  rw [Real.exp_add, Real.exp_log hc, hc1]

lemma logW_deriv (S y : ℝ) (k : ℕ) (d : ℝ) (hc : 0 < Real.cos (uk S y k d)) :
    HasDerivAt (logW S y k) (slope S y k d) d := by
  have hu : HasDerivAt (uk S y k) (2 * y / S ^ 2) d := by
    unfold uk
    have := (((hasDerivAt_id d).const_mul (2 * y)).div_const (S ^ 2)).sub_const (k * (2 * Real.pi))
    simpa [Function.id_def] using this
  have h1 : HasDerivAt (fun x : ℝ => (x ^ 2 - y ^ 2) / S ^ 2) (2 * d / S ^ 2) d := by
    have := (((hasDerivAt_id d).pow 2).sub_const (y ^ 2)).div_const (S ^ 2)
    simpa [Function.id_def] using this
  have h2 := (hu.cos).log hc.ne'
  have h3 := h1.add h2
  unfold logW
  convert h3 using 1
  unfold slope
  rw [Real.tan_eq_sin_div_cos]
  field_simp
  ring

/-- **The maximum on a lobe.** On a lobe `k`, for `y ≥ S/√2`: if the slope at `d₁` is
`≥ 0`, then `f(y, d) ≤ f(y, d₁)` for `d ≤ d₁` (this gives the edge `d → 1/2`). -/
theorem lobe_max_left (S y d d₁ : ℝ) (k : ℕ) (hS : 0 < S) (hy : 0 < y) (hyS : S ^ 2 ≤ 2 * y ^ 2)
    (hdd : d ≤ d₁) (ha : -(Real.pi / 2) < uk S y k d) (hb : uk S y k d₁ < Real.pi / 2)
    (hsl : 0 ≤ slope S y k d₁) : weight S y d ≤ weight S y d₁ := by
  have hcos : ∀ x ∈ Icc d d₁, 0 < Real.cos (uk S y k x) := fun x hx =>
    Real.cos_pos_of_mem_Ioo ⟨lt_of_lt_of_le ha (uk_mono S y k hS hy hx.1),
      lt_of_le_of_lt (uk_mono S y k hS hy hx.2) hb⟩
  have hm : MonotoneOn (logW S y k) (Icc d d₁) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc d d₁)
    · exact fun x hx => (logW_deriv S y k x (hcos x hx)).continuousAt.continuousWithinAt
    · exact fun x hx => (logW_deriv S y k x (hcos x (interior_subset hx))).differentiableAt.differentiableWithinAt
    · intro x hx
      have hxI := interior_subset hx
      rw [(logW_deriv S y k x (hcos x hxI)).deriv]
      have := slope_anti S y k hS hy hyS hxI.2 (lt_of_lt_of_le ha (uk_mono S y k hS hy hxI.1)) hb
      linarith
  rw [weight_eq_exp S y k d (hcos d (left_mem_Icc.mpr hdd)), weight_eq_exp S y k d₁ (hcos d₁ (right_mem_Icc.mpr hdd))]
  exact Real.exp_le_exp.mpr (hm (left_mem_Icc.mpr hdd) (right_mem_Icc.mpr hdd) hdd)

/-- If the slope at `d₁` is `≤ 0`, then `f(y, d) ≤ f(y, d₁)` for `d ≥ d₁` on the lobe. At a
stationary point both forms hold: it is the maximum of the lobe. -/
theorem lobe_max_right (S y d d₁ : ℝ) (k : ℕ) (hS : 0 < S) (hy : 0 < y) (hyS : S ^ 2 ≤ 2 * y ^ 2)
    (hdd : d₁ ≤ d) (ha : -(Real.pi / 2) < uk S y k d₁) (hb : uk S y k d < Real.pi / 2)
    (hsl : slope S y k d₁ ≤ 0) : weight S y d ≤ weight S y d₁ := by
  have hcos : ∀ x ∈ Icc d₁ d, 0 < Real.cos (uk S y k x) := fun x hx =>
    Real.cos_pos_of_mem_Ioo ⟨lt_of_lt_of_le ha (uk_mono S y k hS hy hx.1),
      lt_of_le_of_lt (uk_mono S y k hS hy hx.2) hb⟩
  have hm : AntitoneOn (logW S y k) (Icc d₁ d) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc d₁ d)
    · exact fun x hx => (logW_deriv S y k x (hcos x hx)).continuousAt.continuousWithinAt
    · exact fun x hx => (logW_deriv S y k x (hcos x (interior_subset hx))).differentiableAt.differentiableWithinAt
    · intro x hx
      have hxI := interior_subset hx
      rw [(logW_deriv S y k x (hcos x hxI)).deriv]
      have := slope_anti S y k hS hy hyS hxI.1 ha (lt_of_le_of_lt (uk_mono S y k hS hy hxI.2) hb)
      linarith
  rw [weight_eq_exp S y k d (hcos d (right_mem_Icc.mpr hdd)), weight_eq_exp S y k d₁ (hcos d₁ (left_mem_Icc.mpr hdd))]
  exact Real.exp_le_exp.mpr (hm (left_mem_Icc.mpr hdd) (right_mem_Icc.mpr hdd) hdd)

/-- **The value on a lobe.** At the stationary point of a lobe, `tan(v − 2πk) = d/y`,
`f(y, d) = e^{(d² − y²)/S²} y/√(y² + d²)`. -/
theorem lobe_value (S y d : ℝ) (k : ℕ) (hy : 0 < y) (hc : 0 < Real.cos (uk S y k d))
    (ht : Real.tan (uk S y k d) = d / y) :
    weight S y d = Real.exp ((d ^ 2 - y ^ 2) / S ^ 2) * (y / Real.sqrt (y ^ 2 + d ^ 2)) := by
  have hcosv : Real.cos (uk S y k d) = Real.cos (2 * y * d / S ^ 2) := by
    unfold uk; rw [Real.cos_sub_nat_mul_two_pi]
  unfold weight
  rw [← hcosv]
  congr 1
  have hA : 0 < y ^ 2 + d ^ 2 := by positivity
  have hr := Real.sqrt_pos.mpr hA
  rw [eq_div_iff hr.ne']
  have h1 := Real.inv_one_add_tan_sq hc.ne'
  rw [ht] at h1
  have e : (Real.cos (uk S y k d) * Real.sqrt (y ^ 2 + d ^ 2)) ^ 2 = y ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hA.le, ← h1]
    field_simp
  have h4 : 0 ≤ Real.cos (uk S y k d) * Real.sqrt (y ^ 2 + d ^ 2) := by positivity
  exact (pow_left_inj₀ h4 hy.le (by norm_num)).mp e

/-! ## The window, as an implication -/

/-- **Theorem W with the signed sum**, fine bracket. Under the explicit formula and Binet's
bound. The absolute form is `binet_theorem_W_sharp`. -/
theorem W_signed (Z : Spectrum ι) (hEF : ExplicitFormula Z) (hB : BinetBound)
    {S c κ : ℝ} (hS : 0 < S) (hκ : 0 < κ) (hc : 2 ≤ c - κ * S) :
    ∃ P : ℝ, HasSum (primeTerm S c) P ∧
      S / (2 * Real.sqrt Real.pi) * (Real.log ((c - κ * S) / (2 * Real.pi)) - 2 * P
          - 1 / (c - κ * S)
          - (Real.log ((c - κ * S) / 2) - 1 / (c - κ * S) + aPsi + 1) * erfcB κ)
        - 2 * Real.exp ((1 / 4 - c ^ 2) / S ^ 2) ≤ k Z.γ S c := by
  obtain ⟨P, hP, hk⟩ := hEF.formula S hS c
  refine ⟨P, hP, ?_⟩
  have h2 := binet_arch_ge hB hS hκ hc
  have h3 := binet_pole_ge S c
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hlog : Real.log ((c - κ * S) / (2 * Real.pi))
      = Real.log ((c - κ * S) / 2) - Real.log Real.pi := by
    rw [← div_div, Real.log_div (by linarith) Real.pi_pos.ne']
  have hS2 : S / Real.sqrt Real.pi = 2 * (S / (2 * Real.sqrt Real.pi)) := by
    field_simp
  rw [hS2] at hk
  rw [hlog, hk]
  set q := S / (2 * Real.sqrt Real.pi)
  set L0 := Real.log ((c - κ * S) / 2) - 1 / (c - κ * S)
  have e : q * (Real.log ((c - κ * S) / 2) - Real.log Real.pi - 2 * P - 1 / (c - κ * S)
      - (L0 + aPsi + 1) * erfcB κ) - 2 * Real.exp ((1 / 4 - c ^ 2) / S ^ 2)
      = q * (L0 - (L0 + aPsi + 1) * erfcB κ) + (-2 * Real.exp ((1 / 4 - c ^ 2) / S ^ 2))
        - q * Real.log Real.pi - 2 * q * P := by
    simp only [L0]; ring
  rw [e]
  linarith

/-- **The certificate of the window, a statement about primes only.** At every width `S` of
`[S*, S_top]` and every centre of `[H, H + L]`, the bracket with the signed sum beats the poles. Its
value is computed in balls and IEEE 754 bounds (a computation that descends a chain of widths
from `S_top` to `S*`), outside Lean. No zero enters it.

The range of widths is bounded above. The earlier statement asked for every
`S ≥ S*` and could not hold on a nonempty window: `2 ≤ c − κS` forces `κ → 0`, so `erfc κ → 1`, the
bracket tends to `−log π − a_ψ − 1 < 0` and its right side to `−∞`, against poles that tend to `2`.
That argument is not formalised here; the paper-form variant `WindowAlign.window_of_certificate_at_H`
had the same defect, and its emptiness is proved there (`window_at_H_unbounded_empty`). -/
def WindowCertificate (H L Sstar Stop : ℝ) : Prop :=
  ∀ S ∈ Icc Sstar Stop, ∀ c ∈ Icc H (H + L), ∃ κ : ℝ, 0 < κ ∧ 2 ≤ c - κ * S ∧ ∀ P : ℝ,
    HasSum (primeTerm S c) P →
      2 * Real.exp ((1 / 4 - c ^ 2) / S ^ 2)
        < S / (2 * Real.sqrt Real.pi) * (Real.log ((c - κ * S) / (2 * Real.pi)) - 2 * P
          - 1 / (c - κ * S)
          - (Real.log ((c - κ * S) / 2) - 1 / (c - κ * S) + aPsi + 1) * erfcB κ)

/-- **Theorem 5.2.c, as an implication.** Certificate ⇒ `k_S(c) > 0` on the certified
widths `[S*, S_top]`. -/
theorem window_of_certificate (Z : Spectrum ι) (hEF : ExplicitFormula Z) (hB : BinetBound)
    (H L Sstar Stop : ℝ) (hSstar : 0 < Sstar) (hcert : WindowCertificate H L Sstar Stop) :
    ∀ S ∈ Icc Sstar Stop, ∀ c ∈ Icc H (H + L), 0 < k Z.γ S c := by
  intro S hSS c hc
  obtain ⟨κ, hκ, hx, hm⟩ := hcert S hSS c hc
  obtain ⟨P, hP, hk⟩ := W_signed Z hEF hB (lt_of_lt_of_le hSstar hSS.1) hκ hx
  have := hm P hP
  linarith

/-- **One link of the chain.** If a margin `m` has slope at most `C` on `[a, b]` and
`m(b) > (b − a) C`, then `m > 0` on all of `[a, b]`. In the chain, `C = S_b M₂(S_a)`. -/
theorem chain_link (m m' : ℝ → ℝ) (a b C : ℝ)
    (hd : ∀ S ∈ Icc a b, HasDerivWithinAt m (m' S) (Icc a b) S) (hm : ∀ S ∈ Icc a b, ‖m' S‖ ≤ C)
    (hC : 0 ≤ C) (hab : a ≤ b) (hlink : (b - a) * C < m b) : ∀ S ∈ Icc a b, 0 < m S := by
  intro S hS
  have h := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hd hm hS
    (right_mem_Icc.mpr hab)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith [hS.2] : 0 ≤ b - S)] at h
  have h1 := (abs_le.mp h).2
  have h2 : C * (b - S) ≤ (b - a) * C := by nlinarith [hS.1]
  linarith

/-! ## Remaining pieces of clause (a) and of (0), (b) -/






/-- **The width of the void is unique.** Under `t = 2πR`, `t_m = t` forces the width. -/
theorem void_width_unique (R δ S : ℝ) (hR : 0 < R) (hδ : 0 < δ) (hS : S ≠ 0)
    (hv : 2 * (2 * Real.pi * R) * δ / S ^ 2 = Real.pi / 2 + Real.arctan (δ / (2 * Real.pi * R))) :
    S ^ 2 = 8 * R * δ / (1 + 2 * Real.arctan (δ / (2 * Real.pi * R)) / Real.pi) := by
  have hS2 : S ^ 2 ≠ 0 := by positivity
  have hπ := Real.pi_pos
  have hχ : 0 < Real.arctan (δ / (2 * Real.pi * R)) := Real.arctan_pos.mpr (by positivity)
  set χ := Real.arctan (δ / (2 * Real.pi * R))
  have hd : 1 + 2 * χ / Real.pi ≠ 0 := by positivity
  rw [div_eq_iff hS2] at hv
  rw [eq_div_iff hd, ]
  field_simp
  nlinarith

/-! ## The slope in height -/

/-- The fine bracket at `x' = c − κS`. -/
def mF (aP e x' : ℝ) : ℝ :=
  Real.log (x' / (2 * Real.pi)) - 1 / x' - (Real.log (x' / 2) - 1 / x' + aP + 1) * e

/-- Trudgian's `E`. -/
def eT (a b e₀ T : ℝ) : ℝ := a * Real.log T + b * Real.log (Real.log T) + e₀

/-- The density of the count. -/
def dT (T : ℝ) : ℝ := (Real.log T - Real.log (2 * Real.pi)) / (2 * Real.pi) + 1 / T

/-- The margin of clause (a) at height `x`: bracket, poles, pair, count and far tail. `w₀ = t + κS`,
`w = t + Y`. `e₁`, `e₂` are the two weights at `g ∓ t`; the far tail is `Rc log(2(x + t)) + R₀`. -/
def marginAt (q e aP a b e₀ S t w₀ w e₁ e₂ Rc R₀ B U x : ℝ) : ℝ :=
  q * (mF aP e (x - w₀) - 2 * B) - 2 * Real.exp ((1 / 4 - (x - t) ^ 2) / S ^ 2) - U
    - (2 * eT a b e₀ (x + w) + 1) * e₁ - dT (x + w) * e₂ - (Rc * Real.log (2 * (x + t)) + R₀)

lemma log_diff_le (x T w : ℝ) (hT : 0 < T) (hx : T ≤ x) (hw : 0 ≤ w) :
    Real.log (x + w) - Real.log (T + w) ≤ Real.log x - Real.log T := by
  have hx0 : 0 < x := by linarith
  have hTw : 0 < T + w := by linarith
  rw [← Real.log_div (by linarith) hTw.ne', ← Real.log_div hx0.ne' hT.ne']
  apply Real.log_le_log (by positivity)
  rw [div_le_div_iff₀ hTw hT]
  nlinarith

lemma log_diff_ge (x T w : ℝ) (hTw : 0 < T - w) (hx : T ≤ x) (hw : 0 ≤ w) :
    Real.log x - Real.log T ≤ Real.log (x - w) - Real.log (T - w) := by
  have hT : 0 < T := by linarith
  have hx0 : 0 < x := by linarith
  have hxw : 0 < x - w := by linarith
  rw [← Real.log_div hx0.ne' hT.ne', ← Real.log_div hxw.ne' hTw.ne']
  apply Real.log_le_log (by positivity)
  rw [div_le_div_iff₀ hT hTw]
  nlinarith

/-- **The slope condition.** Under
`2(a + b/log T)e₁ + e₂/2π + Rc ≤ q(1 − e)`, the margin of clause (a) does not decrease in the height:
a positive margin at `T` is positive at every `x ≥ T`. -/
theorem margin_mono (q e aP a b e₀ S t w₀ w e₁ e₂ Rc R₀ B U T x : ℝ) (hS : 0 < S)
    (hq : 0 ≤ q) (he : e < 1) (ha : 0 ≤ a) (hb : 0 ≤ b) (he₁ : 0 ≤ e₁) (he₂ : 0 ≤ e₂) (hRc : 0 ≤ Rc)
    (ht : 0 ≤ t) (hw₀ : 0 ≤ w₀) (hw : 0 ≤ w) (hT1 : 1 < T) (hTt : t ≤ T) (hTw : 0 < T - w₀) (hx : T ≤ x)
    (hslope : 2 * (a + b / Real.log T) * e₁ + e₂ / (2 * Real.pi) + Rc ≤ q * (1 - e)) :
    marginAt q e aP a b e₀ S t w₀ w e₁ e₂ Rc R₀ B U T
      ≤ marginAt q e aP a b e₀ S t w₀ w e₁ e₂ Rc R₀ B U x := by
  have hT0 : 0 < T := by linarith
  have hx0 : 0 < x := by linarith
  have hlogT : 0 < Real.log T := Real.log_pos hT1
  have hS2 : 0 < S ^ 2 := by positivity
  set Δ := Real.log x - Real.log T with hΔ
  have hΔ0 : 0 ≤ Δ := by
    have := Real.log_le_log hT0 hx
    rw [hΔ]; linarith
  -- the bracket
  have hxw₀ : 0 < x - w₀ := by linarith
  have hd1 := log_diff_ge x T w₀ hTw hx hw₀
  have hF : (1 - e) * Δ ≤ mF aP e (x - w₀) - mF aP e (T - w₀) := by
    have e1 : ∀ y, 0 < y → mF aP e y = (1 - e) * (Real.log y - 1 / y)
        - Real.log (2 * Real.pi) + e * Real.log 2 - e * (aP + 1) := by
      intro y hy
      unfold mF
      rw [Real.log_div hy.ne' (by positivity), Real.log_div hy.ne' (by norm_num)]
      ring
    rw [e1 _ hxw₀, e1 _ hTw]
    have h1e : 0 < 1 - e := by linarith
    have hinv : 1 / (x - w₀) ≤ 1 / (T - w₀) := one_div_le_one_div_of_le hTw (by linarith)
    have : (1 - e) * Δ ≤ (1 - e) * ((Real.log (x - w₀) - 1 / (x - w₀)) - (Real.log (T - w₀) - 1 / (T - w₀))) :=
      mul_le_mul_of_nonneg_left (by linarith) h1e.le
    linarith
  -- the poles
  have hP : Real.exp ((1 / 4 - (x - t) ^ 2) / S ^ 2) ≤ Real.exp ((1 / 4 - (T - t) ^ 2) / S ^ 2) := by
    apply Real.exp_le_exp.mpr
    apply div_le_div_of_nonneg_right _ hS2.le
    have : (T - t) ^ 2 ≤ (x - t) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    linarith
  -- the count
  have hTw' : 1 < T + w := by linarith
  have hd2 := log_diff_le x T w hT0 hx hw
  set Δ2 := Real.log (x + w) - Real.log (T + w) with hΔ2
  have hΔ20 : 0 ≤ Δ2 := by
    have := Real.log_le_log (by linarith : 0 < T + w) (by linarith : T + w ≤ x + w)
    rw [hΔ2]; linarith
  have hlogTw : Real.log T ≤ Real.log (T + w) := Real.log_le_log hT0 (by linarith)
  have hlogTw0 : 0 < Real.log (T + w) := by linarith
  have hloglog : Real.log (Real.log (x + w)) - Real.log (Real.log (T + w)) ≤ Δ / Real.log T := by
    have hxw : 0 < Real.log (x + w) := Real.log_pos (by linarith)
    have h1 := Real.log_le_sub_one_of_pos (div_pos hxw hlogTw0)
    rw [Real.log_div hxw.ne' hlogTw0.ne'] at h1
    have h2 : Real.log (x + w) / Real.log (T + w) - 1 = Δ2 / Real.log (T + w) := by
      rw [hΔ2]; field_simp
    have h3 : Δ2 / Real.log (T + w) ≤ Δ2 / Real.log T :=
      div_le_div_of_nonneg_left hΔ20 hlogT hlogTw
    have h4 : Δ2 / Real.log T ≤ Δ / Real.log T := div_le_div_of_nonneg_right hd2 hlogT.le
    linarith
  have hE : eT a b e₀ (x + w) - eT a b e₀ (T + w) ≤ (a + b / Real.log T) * Δ := by
    unfold eT
    have h1 : a * (Real.log (x + w) - Real.log (T + w)) ≤ a * Δ :=
      mul_le_mul_of_nonneg_left hd2 ha
    have h2 := mul_le_mul_of_nonneg_left hloglog hb
    have e2 : b * (Δ / Real.log T) = b / Real.log T * Δ := by ring
    have e3 : (a + b / Real.log T) * Δ = a * Δ + b / Real.log T * Δ := by ring
    rw [e3]
    rw [e2] at h2
    linarith
  have hD : dT (x + w) - dT (T + w) ≤ Δ / (2 * Real.pi) := by
    unfold dT
    have hinv : 1 / (x + w) ≤ 1 / (T + w) := one_div_le_one_div_of_le (by linarith) (by linarith)
    have hπ : 0 < 2 * Real.pi := by positivity
    have : (Real.log (x + w) - Real.log (2 * Real.pi)) / (2 * Real.pi)
        - (Real.log (T + w) - Real.log (2 * Real.pi)) / (2 * Real.pi) = Δ2 / (2 * Real.pi) := by
      rw [hΔ2]; ring
    have h2 : Δ2 / (2 * Real.pi) ≤ Δ / (2 * Real.pi) := div_le_div_of_nonneg_right hd2 hπ.le
    linarith
  -- the far tail
  have hR : Real.log (2 * (x + t)) - Real.log (2 * (T + t)) ≤ Δ := by
    have hTt0 : 0 < T + t := by linarith
    rw [Real.log_mul (by norm_num) (by linarith), Real.log_mul (by norm_num) hTt0.ne']
    have := log_diff_le x T t hT0 hx ht
    linarith
  -- assembling
  have a1 : q * ((1 - e) * Δ) ≤ q * (mF aP e (x - w₀) - mF aP e (T - w₀)) :=
    mul_le_mul_of_nonneg_left hF hq
  have a2 := mul_le_mul_of_nonneg_right hE he₁
  have a3 := mul_le_mul_of_nonneg_right hD he₂
  have a4 := mul_le_mul_of_nonneg_left hR hRc
  have a5 := mul_le_mul_of_nonneg_right hslope hΔ0
  unfold marginAt
  have e3 : (a + b / Real.log T) * Δ * e₁ * 2 = 2 * (a + b / Real.log T) * e₁ * Δ := by ring
  have e4 : Δ / (2 * Real.pi) * e₂ = e₂ / (2 * Real.pi) * Δ := by ring
  have e5 : (2 * (a + b / Real.log T) * e₁ + e₂ / (2 * Real.pi) + Rc) * Δ
      = 2 * (a + b / Real.log T) * e₁ * Δ + e₂ / (2 * Real.pi) * Δ + Rc * Δ := by ring
  have e6 : q * (1 - e) * Δ = q * ((1 - e) * Δ) := by ring
  rw [e5, e6] at a5
  have b1 : q * (mF aP e (x - w₀) - mF aP e (T - w₀)) = q * mF aP e (x - w₀) - q * mF aP e (T - w₀) := by ring
  have b2 : (eT a b e₀ (x + w) - eT a b e₀ (T + w)) * e₁ = eT a b e₀ (x + w) * e₁ - eT a b e₀ (T + w) * e₁ := by ring
  have b3 : (dT (x + w) - dT (T + w)) * e₂ = dT (x + w) * e₂ - dT (T + w) * e₂ := by ring
  have b4 : Rc * (Real.log (2 * (x + t)) - Real.log (2 * (T + t)))
      = Rc * Real.log (2 * (x + t)) - Rc * Real.log (2 * (T + t)) := by ring
  rw [b1] at a1
  rw [b2] at a2
  rw [b3, e4] at a3
  rw [b4] at a4
  have g1 : q * (mF aP e (x - w₀) - 2 * B) = q * mF aP e (x - w₀) - q * (2 * B) := by ring
  have g2 : q * (mF aP e (T - w₀) - 2 * B) = q * mF aP e (T - w₀) - q * (2 * B) := by ring
  have g3 : (2 * eT a b e₀ (x + w) + 1) * e₁ = 2 * (eT a b e₀ (x + w) * e₁) + e₁ := by ring
  have g4 : (2 * eT a b e₀ (T + w) + 1) * e₁ = 2 * (eT a b e₀ (T + w) * e₁) + e₁ := by ring
  rw [g1, g2, g3, g4]
  linarith

end Topimatic.HandClauses



