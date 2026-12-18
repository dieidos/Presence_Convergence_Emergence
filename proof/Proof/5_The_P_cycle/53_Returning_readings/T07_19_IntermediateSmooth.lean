/- Principal attachment: T7; location: Proof.
Used by the 33 anchors: none (outside the closure of the 33 anchors).
Role: support of T7, attached to its link of the schema path; not a proved step of the path. -/
import Proof.«5_The_P_cycle».«53_Returning_readings».T07_14_IntermediatePackets
import Proof.«5_The_P_cycle».«53_Returning_readings».T07_17_SmoothPart

/-! The smooth part of a block made of two tight packets: archimedean place and poles, with no
cross term to estimate.

* `binetG_halfline`: `Re ψ(¼ + ir/2) ≥ log(a/2) − 1/a` for all `r ≥ a ≥ 2` (this is
  `ArchTight.binetG_near`, read on a half-line);
* `arch_weight_left`: a variant of `ArchTight.arch_weight_high` where the near region is the
  half-line `r ≥ a` and where the weight is dominated, for `r < a`, by two Gaussians;
* `GG_far_le`: far from a tight packet, the square of its combination is below a Gaussian
  (the inner step of `ArchTight.arch_tight`, exported);
* `arch_two`: the archimedean place of the whole block, by `G = G_x + G_y`,
  `G² ≤ 2(G_x² + G_y²)`;
* `pole_point_le`: the inner step of `SmoothPart.pole_tight`, exported;
* `pole_two`: `|poles of the block| ≤ poleCoef_x·N(x) + poleCoef_y·N(y)`;
* `smooth_split`: the smooth part = poles + archimedean place − `(S/2√π)·log π·geoNorm`
  (the inner step of `SmoothPart.smooth_ge`, exported).

Attachment: T7 and T10 (smooth part of the prime form), T16 (Binet bound), T15 (poles in real
terms). No equivalence. -/

noncomputable section

open Matrix Topimatic MeasureTheory

namespace Topimatic.IntermediateBlocks

open ConePinch ApproxPinchZeta TranslateCombination ClauseC XorTight TightMoments TightCharge ArchTight
open EmergenceReturn RigidityFull SmoothPart

/-! ### The archimedean place, near region a half-line -/

lemma binetG_halfline {a r : ℝ} (ha : 2 ≤ a) (hr : a ≤ r) :
    Real.log (a / 2) - 1 / a ≤ binetG (r / 2) := by
  have h := binetG_near (c₀ := r) (D := r - a) (r := r) (by linarith)
    (by rw [sub_self, abs_zero]; linarith)
  rwa [sub_sub_cancel] at h

/-- **The archimedean part of a weight dominated, to the left of `a`, by two Gaussians.** -/
theorem arch_weight_left {ι' : Type*} [Fintype ι'] {S a c₁ c₂ M₁ M₂ : ℝ} (hS : 0 < S)
    (ha : 2 ≤ a) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (κ μ : ι' → ℝ)
    (h0 : ∀ r : ℝ, 0 ≤ ∑ e, κ e * Real.exp (-((r - μ e) / S) ^ 2))
    (hMaj : ∀ r : ℝ, r < a → ∑ e, κ e * Real.exp (-((r - μ e) / S) ^ 2)
      ≤ M₁ * Real.exp (-(1 / (2 * S ^ 2)) * (r - c₁) ^ 2)
        + M₂ * Real.exp (-(1 / (2 * S ^ 2)) * (r - c₂) ^ 2)) :
    1 / (2 * Real.pi)
        * ((Real.log (a / 2) - 1 / a) * (S * Real.sqrt Real.pi * ∑ e, κ e)
          - (Real.log (a / 2) - 1 / a + aPsi + 1)
            * ((M₁ + M₂) * Real.sqrt (Real.pi / (1 / (2 * S ^ 2)))))
      ≤ ∑ e, κ e * archTerm S (μ e) := by
  have hB := ClauseC.binetBound
  set L : ℝ := Real.log (a / 2) - 1 / a with hL
  have hb2 : (0 : ℝ) < 1 / (2 * S ^ 2) := by positivity
  have hLb : 0 ≤ L + aPsi + 1 := by
    have ha' := binet_aPsi_nonneg
    have h1 : 0 ≤ Real.log (a / 2) := Real.log_nonneg (by linarith)
    have h2 : 1 / a ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) ha
    rw [hL]; linarith
  have hWi : Integrable (fun r : ℝ => ∑ e, κ e * Real.exp (-((r - μ e) / S) ^ 2)) :=
    integrable_finset_sum _ fun e _ => (HalfNotchBound.gauss_integrable' hS (μ e)).const_mul _
  have hWint : ∫ r : ℝ, ∑ e, κ e * Real.exp (-((r - μ e) / S) ^ 2)
      = S * Real.sqrt Real.pi * ∑ e, κ e := by
    rw [integral_finset_sum _ fun e _ => (HalfNotchBound.gauss_integrable' hS (μ e)).const_mul _]
    simp_rw [integral_const_mul, binet_int_h hS]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by ring
  have hM1i : Integrable (fun r : ℝ => M₁ * Real.exp (-(1 / (2 * S ^ 2)) * (r - c₁) ^ 2)) :=
    (ArchUpper.gauss_integrable hb2 c₁).const_mul _
  have hM2i : Integrable (fun r : ℝ => M₂ * Real.exp (-(1 / (2 * S ^ 2)) * (r - c₂) ^ 2)) :=
    (ArchUpper.gauss_integrable hb2 c₂).const_mul _
  have hMi : Integrable (fun r : ℝ => M₁ * Real.exp (-(1 / (2 * S ^ 2)) * (r - c₁) ^ 2)
      + M₂ * Real.exp (-(1 / (2 * S ^ 2)) * (r - c₂) ^ 2)) := hM1i.add hM2i
  have eG : (fun r : ℝ => (∑ e, κ e * Real.exp (-((r - μ e) / S) ^ 2)) * binetG (r / 2))
      = fun r : ℝ => ∑ e, κ e * (Real.exp (-((r - μ e) / S) ^ 2) * binetG (r / 2)) := by
    funext r
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun e _ => by ring
  have hAG : Integrable (fun r : ℝ => (∑ e, κ e * Real.exp (-((r - μ e) / S) ^ 2))
      * binetG (r / 2)) := by
    rw [eG]
    exact integrable_finset_sum _ fun e _ => (HalfNotchBound.integrable_hG hB hS (μ e)).const_mul _
  have hcomb : ∑ e, κ e * archTerm S (μ e)
      = 1 / (2 * Real.pi) * ∫ r : ℝ, (∑ e, κ e * Real.exp (-((r - μ e) / S) ^ 2))
        * binetG (r / 2) := by
    rw [eG, integral_finset_sum _ fun e _ =>
      (HalfNotchBound.integrable_hG hB hS (μ e)).const_mul _]
    simp_rw [integral_const_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    unfold archTerm
    simp_rw [binet_integrand]
    ring
  have hlow : ∫ r : ℝ, (L * ∑ e, κ e * Real.exp (-((r - μ e) / S) ^ 2)
        - (L + aPsi + 1) * (M₁ * Real.exp (-(1 / (2 * S ^ 2)) * (r - c₁) ^ 2)
          + M₂ * Real.exp (-(1 / (2 * S ^ 2)) * (r - c₂) ^ 2)))
      ≤ ∫ r : ℝ, (∑ e, κ e * Real.exp (-((r - μ e) / S) ^ 2)) * binetG (r / 2) := by
    refine integral_mono ((hWi.const_mul _).sub (hMi.const_mul _)) hAG fun r => ?_
    have hW0 := h0 r
    have hE0 : 0 ≤ M₁ * Real.exp (-(1 / (2 * S ^ 2)) * (r - c₁) ^ 2)
        + M₂ * Real.exp (-(1 / (2 * S ^ 2)) * (r - c₂) ^ 2) :=
      add_nonneg (mul_nonneg hM₁ (Real.exp_pos _).le) (mul_nonneg hM₂ (Real.exp_pos _).le)
    simp only
    rcases le_or_gt a r with hr | hr
    · have hn := binetG_halfline ha hr
      rw [← hL] at hn
      nlinarith [mul_le_mul_of_nonneg_left hn hW0, mul_nonneg hLb hE0]
    · have hf := binetG_ge hB (r / 2)
      have hm := hMaj r hr
      nlinarith [mul_le_mul_of_nonneg_left hf hW0, mul_le_mul_of_nonneg_left hm hLb]
  have hMint : ∫ r : ℝ, (M₁ * Real.exp (-(1 / (2 * S ^ 2)) * (r - c₁) ^ 2)
      + M₂ * Real.exp (-(1 / (2 * S ^ 2)) * (r - c₂) ^ 2))
      = (M₁ + M₂) * Real.sqrt (Real.pi / (1 / (2 * S ^ 2))) := by
    rw [integral_add hM1i hM2i, integral_const_mul, integral_const_mul,
      ArchUpper.gauss_integral, ArchUpper.gauss_integral]
    ring
  rw [integral_sub (hWi.const_mul _) (hMi.const_mul _), integral_const_mul,
    integral_const_mul, hWint, hMint] at hlow
  rw [hcomb]
  exact mul_le_mul_of_nonneg_left hlow (by positivity)

variable {m n : Type*} [Fintype m] [Fintype n]

/-! ### Far from a tight packet -/

/-- The tail coefficient of a packet of `d` terms, cut at `D'·S`. -/
def tailM (S r₀ D' : ℝ) (d : ℕ) : ℝ :=
  (d.factorial : ℝ) * Real.exp (lam S r₀ d ^ 2 - D' * (D' / 2 - 2 * Real.sqrt 2 * lam S r₀ d))

lemma tailM_nonneg (S r₀ D' : ℝ) (d : ℕ) : 0 ≤ tailM S r₀ D' d := by
  unfold tailM; positivity

/-- **Far from a tight packet**, the square of its combination is below a Gaussian of width
`S√2`. This is the inner step of `ArchTight.arch_tight`. -/
theorem GG_far_le {S r₀ D' : ℝ} (hS : 0 < S) (hr₀ : 0 ≤ r₀) (c v : n → ℝ) (c₀ : ℝ)
    (hc : ∀ i, |c i - c₀| ≤ r₀) (hD' : 4 * Real.sqrt 2 * lam S r₀ (Fintype.card n) ≤ D')
    (r : ℝ) (hr : D' * S < |r - c₀|) :
    GG S c v r ^ 2
      ≤ tailM S r₀ D' (Fintype.card n) * geoNorm S c v
        * Real.exp (-(1 / (2 * S ^ 2)) * (r - c₀) ^ 2) := by
  have hl0 := lam_nonneg hS hr₀ (Fintype.card n)
  have hN := geoNorm_nonneg hS c v
  set l : ℝ := lam S r₀ (Fintype.card n) with hl
  set q : ℝ := D' * (D' / 2 - 2 * Real.sqrt 2 * l) with hq
  refine (GG_point_sq_le hS hr₀ c v c₀ hc r).trans ?_
  have hρ : D' < |(r - c₀) / S| := by
    rw [abs_div, abs_of_pos hS, lt_div_iff₀ hS]; exact hr
  have hlo := far_le hl0 hD' hρ
  have hexp : Real.exp (-((r - c₀) / S) ^ 2)
        * Real.exp (l ^ 2 + 2 * |Real.sqrt 2 * ((r - c₀) / S)| * l)
      ≤ Real.exp (l ^ 2 - q) * Real.exp (-(1 / (2 * S ^ 2)) * (r - c₀) ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have e : -(1 / (2 * S ^ 2)) * (r - c₀) ^ 2 = -(((r - c₀) / S) ^ 2 / 2) := by
      field_simp
    rw [e]
    linarith
  have hfN : 0 ≤ ((Fintype.card n).factorial : ℝ) * geoNorm S c v := by positivity
  calc Real.exp (-((r - c₀) / S) ^ 2)
        * (((Fintype.card n).factorial : ℝ)
          * Real.exp (l ^ 2 + 2 * |Real.sqrt 2 * ((r - c₀) / S)| * l) * geoNorm S c v)
      = (((Fintype.card n).factorial : ℝ) * geoNorm S c v)
        * (Real.exp (-((r - c₀) / S) ^ 2)
          * Real.exp (l ^ 2 + 2 * |Real.sqrt 2 * ((r - c₀) / S)| * l)) := by ring
    _ ≤ (((Fintype.card n).factorial : ℝ) * geoNorm S c v)
        * (Real.exp (l ^ 2 - q) * Real.exp (-(1 / (2 * S ^ 2)) * (r - c₀) ^ 2)) :=
        mul_le_mul_of_nonneg_left hexp hfN
    _ = _ := by unfold tailM; ring

/-! ### The whole block -/

lemma GG_sum (S : ℝ) (cx : m → ℝ) (cy : n → ℝ) (a : m → ℝ) (b : n → ℝ) (r : ℝ) :
    GG S (Sum.elim cx cy) (Sum.elim a b) r = GG S cx a r + GG S cy b r := by
  unfold GG
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]

/-- **The archimedean place of the whole block**, all signs: the near region is the half-line
`r ≥ a`, with `a` below the two cut windows. -/
theorem arch_two {S r₀ D' a : ℝ} (hS : 0 < S) (hr₀ : 0 ≤ r₀) (cx : m → ℝ) (cy : n → ℝ)
    (c₀ c₀' : ℝ) (hx : ∀ i, |cx i - c₀| ≤ r₀) (hy : ∀ j, |cy j - c₀'| ≤ r₀)
    (hDx : 4 * Real.sqrt 2 * lam S r₀ (Fintype.card m) ≤ D')
    (hDy : 4 * Real.sqrt 2 * lam S r₀ (Fintype.card n) ≤ D')
    (ha : 2 ≤ a) (hax : a ≤ c₀ - D' * S) (hay : a ≤ c₀' - D' * S) (x : m → ℝ) (y : n → ℝ) :
    1 / (2 * Real.pi)
        * ((Real.log (a / 2) - 1 / a)
            * (S * Real.sqrt Real.pi * geoNorm S (Sum.elim cx cy) (Sum.elim x y))
          - (Real.log (a / 2) - 1 / a + aPsi + 1)
            * ((2 * (tailM S r₀ D' (Fintype.card m) * geoNorm S cx x)
                + 2 * (tailM S r₀ D' (Fintype.card n) * geoNorm S cy y))
              * Real.sqrt (Real.pi / (1 / (2 * S ^ 2)))))
      ≤ ∑ i, ∑ j, Sum.elim x y i * Sum.elim x y j
          * Real.exp (-((Sum.elim cx cy i - Sum.elim cx cy j) / 2) ^ 2 / S ^ 2)
          * archTerm S ((Sum.elim cx cy i + Sum.elim cx cy j) / 2) := by
  set c : m ⊕ n → ℝ := Sum.elim cx cy with hc
  set v : m ⊕ n → ℝ := Sum.elim x y with hv
  have hNx := geoNorm_nonneg hS cx x
  have hNy := geoNorm_nonneg hS cy y
  have htx := tailM_nonneg S r₀ D' (Fintype.card m)
  have hty := tailM_nonneg S r₀ D' (Fintype.card n)
  have hD0 : 0 ≤ D' * S :=
    mul_nonneg (le_trans (mul_nonneg (by positivity) (lam_nonneg hS hr₀ _)) hDx) hS.le
  have h := arch_weight_left (S := S) (a := a) (c₁ := c₀) (c₂ := c₀')
    (M₁ := 2 * (tailM S r₀ D' (Fintype.card m) * geoNorm S cx x))
    (M₂ := 2 * (tailM S r₀ D' (Fintype.card n) * geoNorm S cy y)) hS ha
    (by positivity) (by positivity)
    (fun p : (m ⊕ n) × (m ⊕ n) => v p.1 * v p.2 * Real.exp (-((c p.1 - c p.2) / 2) ^ 2 / S ^ 2))
    (fun p : (m ⊕ n) × (m ⊕ n) => (c p.1 + c p.2) / 2)
    (fun r => by rw [GG_sq hS]; exact sq_nonneg _)
    (fun r hr => by
      rw [GG_sq hS, hc, hv, GG_sum]
      have h1 := GG_far_le hS hr₀ cx x c₀ hx hDx r
        (by rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith)
      have h2 := GG_far_le hS hr₀ cy y c₀' hy hDy r
        (by rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith)
      nlinarith [sq_nonneg (GG S cx x r - GG S cy y r)])
  have hsum : ∑ p : (m ⊕ n) × (m ⊕ n),
      v p.1 * v p.2 * Real.exp (-((c p.1 - c p.2) / 2) ^ 2 / S ^ 2) = geoNorm S c v := by
    unfold geoNorm
    rw [Fintype.sum_prod_type, qf_geo]
  rw [hsum, Fintype.sum_prod_type] at h
  exact h

/-! ### The poles -/

/-- **The rotated combination of a tight packet, at the point `0`**: the inner step of
`SmoothPart.pole_tight`. -/
theorem pole_point_le {S r₀ : ℝ} (hS : 0 < S) (hr₀ : 0 ≤ r₀) (c v : n → ℝ) (c₀ : ℝ)
    (hc : ∀ i, |c i - c₀| ≤ r₀) :
    4 * Real.exp (1 / (4 * S ^ 2)) * GG S c (cosv c v (1 / (2 * S ^ 2))) 0 ^ 2
        ≤ poleCoef S r₀ c₀ (Fintype.card n) * geoNorm S c v
    ∧ 4 * Real.exp (1 / (4 * S ^ 2)) * GG S c (sinv c v (1 / (2 * S ^ 2))) 0 ^ 2
        ≤ poleCoef S r₀ c₀ (Fintype.card n) * geoNorm S c v := by
  set E : ℝ := Real.exp (-((0 - c₀) / S) ^ 2)
      * (((Fintype.card n).factorial : ℝ)
        * Real.exp (lam S r₀ (Fintype.card n) ^ 2
          + 2 * |Real.sqrt 2 * ((0 - c₀) / S)| * lam S r₀ (Fintype.card n))) with hE
  set K : ℝ := ((Fintype.card n).factorial : ℝ)
      * Real.exp (2 * |1 / (2 * S ^ 2) * (S * Real.sqrt 2)| * lam S r₀ (Fintype.card n)
        + lam S r₀ (Fintype.card n) ^ 2) with hK
  have hE0 : 0 ≤ E := by positivity
  have h4 : (0 : ℝ) ≤ 4 * Real.exp (1 / (4 * S ^ 2)) := by positivity
  have hpc : poleCoef S r₀ c₀ (Fintype.card n) * geoNorm S c v
      = 4 * Real.exp (1 / (4 * S ^ 2)) * (E * (K * geoNorm S c v)) := by
    unfold poleCoef; rw [hE, hK]; ring
  have hXs : GG S c (cosv c v (1 / (2 * S ^ 2))) 0 ^ 2 ≤ E * (K * geoNorm S c v) := by
    have h1 := GG_point_sq_le hS hr₀ c (cosv c v (1 / (2 * S ^ 2))) c₀ hc 0
    have h2 : geoNorm S c (cosv c v (1 / (2 * S ^ 2))) ≤ K * geoNorm S c v :=
      tight_charge_le hS hr₀ c v c₀ hc (1 / (2 * S ^ 2))
    calc GG S c (cosv c v (1 / (2 * S ^ 2))) 0 ^ 2
        ≤ E * geoNorm S c (cosv c v (1 / (2 * S ^ 2))) := by rw [hE]; linarith [h1]
      _ ≤ E * (K * geoNorm S c v) := mul_le_mul_of_nonneg_left h2 hE0
  have hYs : GG S c (sinv c v (1 / (2 * S ^ 2))) 0 ^ 2 ≤ E * (K * geoNorm S c v) := by
    have h1 := GG_point_sq_le hS hr₀ c (sinv c v (1 / (2 * S ^ 2))) c₀ hc 0
    have h2 : geoNorm S c (sinv c v (1 / (2 * S ^ 2))) ≤ K * geoNorm S c v :=
      tight_blessed_le hS hr₀ c v c₀ hc (1 / (2 * S ^ 2))
    calc GG S c (sinv c v (1 / (2 * S ^ 2))) 0 ^ 2
        ≤ E * geoNorm S c (sinv c v (1 / (2 * S ^ 2))) := by rw [hE]; linarith [h1]
      _ ≤ E * (K * geoNorm S c v) := mul_le_mul_of_nonneg_left h2 hE0
  rw [hpc]
  exact ⟨mul_le_mul_of_nonneg_left hXs h4, mul_le_mul_of_nonneg_left hYs h4⟩

/-- **The poles of the whole block.** `SmoothPart.pole_form` holds for any block; the rotated
combination of the block is the sum of those of the packets. -/
theorem pole_two {S r₀ : ℝ} (hS : 0 < S) (hr₀ : 0 ≤ r₀) (cx : m → ℝ) (cy : n → ℝ)
    (c₀ c₀' : ℝ) (hx : ∀ i, |cx i - c₀| ≤ r₀) (hy : ∀ j, |cy j - c₀'| ≤ r₀) (x : m → ℝ)
    (y : n → ℝ) :
    |∑ i, ∑ j, Sum.elim x y i * Sum.elim x y j * geo S (Sum.elim cx cy) i j
        * poleTerm S ((Sum.elim cx cy i + Sum.elim cx cy j) / 2)|
      ≤ poleCoef S r₀ c₀ (Fintype.card m) * geoNorm S cx x
        + poleCoef S r₀ c₀' (Fintype.card n) * geoNorm S cy y := by
  rw [pole_form hS, cosv_sum, sinv_sum, GG_sum, GG_sum]
  obtain ⟨hXx, hYx⟩ := pole_point_le hS hr₀ cx x c₀ hx
  obtain ⟨hXy, hYy⟩ := pole_point_le hS hr₀ cy y c₀' hy
  set Xx : ℝ := GG S cx (cosv cx x (1 / (2 * S ^ 2))) 0
  set Xy : ℝ := GG S cy (cosv cy y (1 / (2 * S ^ 2))) 0
  set Yx : ℝ := GG S cx (sinv cx x (1 / (2 * S ^ 2))) 0
  set Yy : ℝ := GG S cy (sinv cy y (1 / (2 * S ^ 2))) 0
  set e : ℝ := Real.exp (1 / (4 * S ^ 2)) with he
  have he0 : 0 < e := Real.exp_pos _
  have hX : 2 * e * (Xx + Xy) ^ 2 ≤ 4 * e * Xx ^ 2 + 4 * e * Xy ^ 2 := by
    nlinarith [mul_nonneg he0.le (sq_nonneg (Xx - Xy))]
  have hY : 2 * e * (Yx + Yy) ^ 2 ≤ 4 * e * Yx ^ 2 + 4 * e * Yy ^ 2 := by
    nlinarith [mul_nonneg he0.le (sq_nonneg (Yx - Yy))]
  have hX0 : 0 ≤ 2 * e * (Xx + Xy) ^ 2 := by positivity
  have hY0 : 0 ≤ 2 * e * (Yx + Yy) ^ 2 := by positivity
  rw [abs_le]
  constructor <;> linarith

/-! ### The smooth part, split -/

/-- The smooth part of an arbitrary block: poles, archimedean place, `log π` term. This is the
inner step of `SmoothPart.smooth_ge`. -/
theorem smooth_split (S : ℝ) (c v : n → ℝ) :
    smoothForm S c v
      = ∑ i, ∑ j, v i * v j * geo S c i j * poleTerm S ((c i + c j) / 2)
        + ∑ i, ∑ j, v i * v j * Real.exp (-((c i - c j) / 2) ^ 2 / S ^ 2)
          * archTerm S ((c i + c j) / 2)
        - S / (2 * Real.sqrt Real.pi) * Real.log Real.pi * geoNorm S c v := by
  unfold smoothForm geoNorm OrderTwo.smoothPart
  rw [qf_expand, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold geo
  ring

end Topimatic.IntermediateBlocks

