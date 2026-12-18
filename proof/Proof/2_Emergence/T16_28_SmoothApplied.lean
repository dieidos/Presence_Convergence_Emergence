/- Principal attachment: T16; location: Proof.
Used by the 33 anchors: none (outside the closure of the 33 anchors).
Role: support of T16, attached to its link of the schema path; not a proved step of the path. -/
import Proof.«2_Emergence».T16_26_ArchHomogeneous
import Proof.«2_Emergence».T16_22_SmoothForm
import Proof.«5_The_P_cycle».«51_Barrier_for_upper_bounds».T04_01_PropositionN

/-! Step (iii′): the smooth-form lemma (`SmoothForm`) applied to the archimedean term, with the
homogeneous bounds of `ArchHomogeneous`. For two centres `m ± h` beyond the window,
  `x² arch(m+h) + y² arch(m−h) + 2xyE arch(m) ≥ (F − loss) · (x² + y² + 2xyE)`,
where `F` bounds `arch` from below at `m − h` and at `m`, and the loss does not depend on `h`. -/

open Topimatic MeasureTheory Filter Topology Topimatic.ClauseC

noncomputable section

namespace Topimatic.SmoothApplied

open ArchHomogeneous

/-- `e^{−t}(1 + t) ≤ 1`. -/
lemma exp_neg_mul_one_add (t : ℝ) : Real.exp (-t) * (1 + t) ≤ 1 := by
  have h := Real.add_one_le_exp t
  have hp := Real.exp_pos (-t)
  have e : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
  nlinarith

/-- Close centres: `h² ≤ 2S²(1 − E)` for `h ≤ S`. -/
lemma near_sq_le {S h : ℝ} (hS : 0 < S) (hh : 0 ≤ h) (hhS : h ≤ S) :
    h ^ 2 ≤ 2 * (S ^ 2 * (1 - Real.exp (-(h ^ 2 / S ^ 2)))) := by
  set t : ℝ := h ^ 2 / S ^ 2 with ht
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := by
    rw [ht, div_le_one (by positivity)]
    exact pow_le_pow_left₀ hh hhS 2
  have hE := exp_neg_mul_one_add t
  have hEp := Real.exp_pos (-t)
  have hkey : t ≤ 2 * (1 - Real.exp (-t)) := by nlinarith
  have hh2 : h ^ 2 = t * S ^ 2 := by rw [ht]; field_simp
  rw [hh2]
  nlinarith [sq_nonneg S]

/-- Distant centres: `E ≤ ½` and `E·h ≤ S(1 − E)` for `h ≥ S`. -/
lemma far_bounds {S h : ℝ} (hS : 0 < S) (hSh : S ≤ h) :
    Real.exp (-(h ^ 2 / S ^ 2)) ≤ 1 / 2
      ∧ Real.exp (-(h ^ 2 / S ^ 2)) * h ≤ S * (1 - Real.exp (-(h ^ 2 / S ^ 2))) := by
  set t : ℝ := h ^ 2 / S ^ 2 with ht
  have hh : 0 < h := lt_of_lt_of_le hS hSh
  have ht1 : 1 ≤ t := by
    rw [ht, le_div_iff₀ (by positivity), one_mul]
    exact pow_le_pow_left₀ hS.le hSh 2
  have hE := exp_neg_mul_one_add t
  have hEp := Real.exp_pos (-t)
  have hh2 : h ^ 2 = t * S ^ 2 := by rw [ht]; field_simp
  constructor
  · nlinarith
  · -- E t ≤ 1 − E, hence E h² ≤ S² (1 − E) ≤ S h (1 − E)
    have h1 : Real.exp (-t) * t ≤ 1 - Real.exp (-t) := by nlinarith
    have hq : 0 ≤ 1 - Real.exp (-t) := by nlinarith
    have h2 : Real.exp (-t) * h * h ≤ S * (1 - Real.exp (-t)) * h := by
      have a : Real.exp (-t) * h * h = Real.exp (-t) * t * S ^ 2 := by
        rw [mul_assoc (Real.exp (-t)) t, ← hh2]; ring
      have b : Real.exp (-t) * t * S ^ 2 ≤ (1 - Real.exp (-t)) * S ^ 2 :=
        mul_le_mul_of_nonneg_right h1 (sq_nonneg S)
      have c : (1 - Real.exp (-t)) * S ^ 2 ≤ (1 - Real.exp (-t)) * (S * h) := by
        apply mul_le_mul_of_nonneg_left _ hq
        nlinarith
      nlinarith
    exact le_of_mul_le_mul_right h2 hh

lemma L1_nonneg {x e : ℝ} (hx : 0 < x) (he : 0 ≤ e) : 0 ≤ L1 x e := by
  unfold L1; positivity

lemma L2_nonneg {x e : ℝ} (hx : 0 < x) (he : 0 ≤ e) : 0 ≤ L2 x e := by
  unfold L2; positivity

/-- The two-translate archimedean loss, independent of `h`. -/
def archLoss (S κ X : ℝ) : ℝ :=
  S / (2 * Real.sqrt Real.pi) * (S ^ 2 * L2 X (erfcR κ))
    + S / (2 * Real.sqrt Real.pi) * (S * L1 X (erfcR κ))
    + 2 * (5 / Real.pi * (S ^ 2 * Real.exp (-κ ^ 2)))

/-- **Two-translate archimedean smooth form.** -/
theorem arch_two_translates {S m h κ : ℝ} (hS : 0 < S) (hh : 0 < h) (hκ : 0 < κ)
    (hx : 0 < m - h - κ * S) (x y F : ℝ)
    (hFb : F ≤ archTerm S (m - h)) (hFm : F ≤ archTerm S m) :
    (F - archLoss S κ (m - h - κ * S)) * (x ^ 2 + y ^ 2 + 2 * x * y * Real.exp (-(h ^ 2 / S ^ 2)))
      ≤ x ^ 2 * archTerm S (m + h) + y ^ 2 * archTerm S (m - h)
        + 2 * x * y * Real.exp (-(h ^ 2 / S ^ 2)) * archTerm S m := by
  set E : ℝ := Real.exp (-(h ^ 2 / S ^ 2)) with hE
  set X : ℝ := m - h - κ * S with hX
  set σ : ℝ := S / (2 * Real.sqrt Real.pi) with hσ
  set l1 : ℝ := L1 X (erfcR κ) with hl1
  set l2 : ℝ := L2 X (erfcR κ) with hl2
  set V : ℝ := 5 / Real.pi * (S ^ 2 * Real.exp (-κ ^ 2)) with hV
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hE1 : E ≤ 1 := by
    rw [hE]; apply Real.exp_le_one_iff.mpr
    have : 0 ≤ h ^ 2 / S ^ 2 := by positivity
    linarith
  have hσ0 : 0 ≤ σ := by rw [hσ]; positivity
  have hl10 : 0 ≤ l1 := L1_nonneg hx (erfcR_nonneg κ)
  have hl20 : 0 ≤ l2 := L2_nonneg hx (erfcR_nonneg κ)
  have hV0 : 0 ≤ V := by rw [hV]; positivity
  have hN0 : 0 ≤ x ^ 2 + y ^ 2 + 2 * x * y * E := SmoothForm.norm_nonneg' x y E hE0 hE1
  have hκS : 0 < κ * S := by positivity
  have hloss : archLoss S κ X = σ * (S ^ 2 * l2) + σ * (S * l1) + 2 * V := rfl
  rw [hloss]
  rcases le_total h S with hhS | hSh
  · -- close centres
    have hnear := near_sq_le hS hh.le hhS
    rw [← hE] at hnear
    have h2 := arch_second_hom hS hh hκ hx
    have h1 := arch_first_hom hS hh hκ hx
    rw [← hX, ← hσ, ← hl2] at h2
    rw [← hX, ← hσ, ← hl1] at h1
    have hq : 0 ≤ 1 - E := by linarith
    have key := SmoothForm.smooth_form_near x y E (archTerm S (m + h)) (archTerm S (m - h))
      (archTerm S m) (σ * (h * l1) / 2) (σ * (h ^ 2 * l2)) (σ * (S * l1)) (σ * (S ^ 2 * l2))
      hE0 hE1 (by positivity) (by positivity) h2 (by linarith)
      (by
        have : σ * (h ^ 2 * l2) ≤ σ * (2 * (S ^ 2 * (1 - E)) * l2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hnear hl20) hσ0
        linarith)
      (by
        have hc : 0 ≤ σ ^ 2 * l1 ^ 2 / 4 := by positivity
        have a := mul_le_mul_of_nonneg_left hnear hc
        have b : 0 ≤ σ ^ 2 * l1 ^ 2 * S ^ 2 * (1 - E) * (1 / 2 + E) := by positivity
        nlinarith)
    have hF' : (F - (σ * (S ^ 2 * l2) + σ * (S * l1) + 2 * V)) * (x ^ 2 + y ^ 2 + 2 * x * y * E)
        ≤ (archTerm S m - σ * (S ^ 2 * l2) - σ * (S * l1)) * (x ^ 2 + y ^ 2 + 2 * x * y * E) :=
      mul_le_mul_of_nonneg_right (by linarith) hN0
    exact hF'.trans key
  · -- distant centres
    obtain ⟨hEh, hEhS⟩ := far_bounds hS hSh
    rw [← hE] at hEh hEhS
    have hmono := arch_mono_hom (S := S) (a := m + h) (b := m - h) (κ := κ) hS hκ
      (by linarith) (by linarith) (by linarith)
    rw [← hV] at hmono
    have hd := arch_first_hom (S := S) (t := h / 2) (c := m - h / 2) (κ := κ) hS (by positivity) hκ
      (by linarith)
    rw [show m - h / 2 + h / 2 = m by ring, show m - h / 2 - h / 2 = m - h by ring,
      ← hX, ← hσ, ← hl1] at hd
    have key := SmoothForm.smooth_form_far x y E (archTerm S (m + h)) (archTerm S (m - h))
      (archTerm S m) V (σ * (h / 2 * l1)) (2 * V + σ * (S * l1) / 2)
      hE0 hE1 (by positivity) hmono hV0 hd
      (by
        have hc : 0 ≤ σ * l1 / 2 := by positivity
        have a := mul_le_mul_of_nonneg_left hEhS hc
        nlinarith)
    have hF' : (F - (σ * (S ^ 2 * l2) + σ * (S * l1) + 2 * V)) * (x ^ 2 + y ^ 2 + 2 * x * y * E)
        ≤ (archTerm S (m - h) - (2 * V + σ * (S * l1) / 2)) * (x ^ 2 + y ^ 2 + 2 * x * y * E) := by
      apply mul_le_mul_of_nonneg_right _ hN0
      have a : 0 ≤ σ * (S ^ 2 * l2) := by positivity
      have b : 0 ≤ σ * (S * l1) := by positivity
      linarith
    exact hF'.trans key

end Topimatic.SmoothApplied

