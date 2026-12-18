/- Principal attachment: T16; location: Proof.
Used by the 33 anchors: none (outside the closure of the 33 anchors).
Role: support of T16, attached to its link of the schema path; not a proved step of the path. -/
import Proof.«2_Emergence».T16_30_ZeroTension
import Proof.«5_The_P_cycle».«53_Returning_readings».T07_06_ConePinchZeta

/-! P, C, E as quadratics of cones (the author: "PCE are not triangles but quadratics
of cones").

Reading adopted, to be confirmed: the cone is that of coefficients of the same sign, and the
quadratic is the form of the arithmetic matrix `W_ij = e^{−((c_i−c_j)/2)²/S²} · k_S((c_i+c_j)/2)`,
computed from the primes (`primeMatrix`, `T07_04_ConePinch`). On this cone, signed positivity is a pinch
between two nonnegative vectors `p`, `q`: `2 pᵀWq ≤ pᵀWp + qᵀWq` (`ConePinch.signed_iff_cone_pinch`).

This file proves the link with the tense hand:
* on two rays of the cone (`p` supported on one centre, `q` on another), the pinch is equivalent
  to the minor `W_ij² ≤ W_ii · W_jj` (`two_rays_iff_minors`);
* for ζ, at every width, this minor on the two centres `m ± h` is the tense hand
  (`taut_zeta_iff_minors`);
* for ζ, at width `Sadm`, the tense hand is therefore the cone pinch restricted to two rays
  (`taut_Sadm_iff_two_rays`).
The pinch on the whole cone, at `Sadm`, is equivalent to RH (`ConePinchZeta.rh_iff_cone_pinch`).
The pinch on two rays is not proved for ζ: it is the hypothesis `hne` of `T16_30_ZeroTension.lean`. -/

noncomputable section

open Matrix Topimatic

namespace Topimatic.ConeTension

open ConePinch RigidityFull EmergenceReturn PCEClosureAudit

/-! ## Two rays of a cone: the pinch is a minor -/

/-- For three nonnegative reals, the pinch on two rays is equivalent to the minor. -/
lemma rays_iff_minor {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → 2 * (s * t * b) ≤ s ^ 2 * a + t ^ 2 * c) ↔ b ^ 2 ≤ a * c := by
  constructor
  · intro h
    rcases eq_or_lt_of_le ha with ha0 | ha'
    · have hb0 : b = 0 := by
        by_contra hne
        have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hne)
        have h1 := h ((c + 1) / b) 1 (div_nonneg (by linarith) hbpos.le) zero_le_one
        have e : (c + 1) / b * 1 * b = c + 1 := by field_simp
        rw [e, ← ha0] at h1
        linarith
      rw [hb0, ← ha0]
      simp
    · have h1 := h b a hb ha
      have h2 : a * b ^ 2 ≤ a * (a * c) := by nlinarith
      exact le_of_mul_le_mul_left h2 ha'
  · intro h s t _ _
    have h1 := ZeroTension.quad_nonneg ha hc h s (-t)
    nlinarith

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The bilinear form on two rays. -/
lemma bf_single (W : Matrix n n ℝ) (i j : n) (s t : ℝ) :
    bf W (Pi.single i s) (Pi.single j t) = s * t * W i j := by
  unfold bf
  simp [dotProduct, mulVec, Pi.single_apply]
  ring

/-- The quadratic form on one ray. -/
lemma qf_single (W : Matrix n n ℝ) (i : n) (s : ℝ) :
    qf W (Pi.single i s) = s ^ 2 * W i i := by
  have h := bf_single W i i s s
  unfold bf at h
  unfold qf
  rw [h]
  ring

/-- **The pinch on two rays is a minor.** For a matrix with nonnegative entries, the cone pinch
restricted to vectors each supported on a single index is equivalent to the 2×2 minors. -/
theorem two_rays_iff_minors (W : Matrix n n ℝ) (hpos : ∀ i j, 0 ≤ W i j) :
    (∀ (i j : n) (s t : ℝ), 0 ≤ s → 0 ≤ t →
        2 * bf W (Pi.single i s) (Pi.single j t)
          ≤ qf W (Pi.single i s) + qf W (Pi.single j t)) ↔
      ∀ i j : n, W i j ^ 2 ≤ W i i * W j j := by
  constructor
  · intro h i j
    refine (rays_iff_minor (hpos i i) (hpos i j) (hpos j j)).mp fun s t hs ht => ?_
    have h1 := h i j s t hs ht
    rw [bf_single, qf_single, qf_single] at h1
    exact h1
  · intro h i j s t hs ht
    rw [bf_single, qf_single, qf_single]
    exact (rays_iff_minor (hpos i i) (hpos i j) (hpos j j)).mpr (h i j) s t hs ht

/-- The pinch on the whole cone gives the pinch on two rays. -/
theorem two_rays_of_cone (W : Matrix n n ℝ)
    (h : ∀ p q : n → ℝ, (∀ i, 0 ≤ p i) → (∀ i, 0 ≤ q i) → 2 * bf W p q ≤ qf W p + qf W q)
    (i j : n) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    2 * bf W (Pi.single i s) (Pi.single j t)
      ≤ qf W (Pi.single i s) + qf W (Pi.single j t) :=
  h _ _
    (fun k => by
      rw [Pi.single_apply]
      split_ifs
      · exact hs
      · exact le_rfl)
    (fun k => by
      rw [Pi.single_apply]
      split_ifs
      · exact ht
      · exact le_rfl)

/-! ## For ζ: the tense hand is the minor of the arithmetic matrix -/

/-- The three entries of the arithmetic matrix on the two centres `m ± h`. -/
lemma entries_zeta {S : ℝ} (hS : 0 < S) (m h : ℝ) :
    primeMatrix S ![m + h, m - h] 0 1
        = Real.exp (-(h ^ 2) / S ^ 2) * k ZetaSpectrum.spectrum.γ S m ∧
      primeMatrix S ![m + h, m - h] 0 0 = k ZetaSpectrum.spectrum.γ S (m + h) ∧
      primeMatrix S ![m + h, m - h] 1 1 = k ZetaSpectrum.spectrum.γ S (m - h) := by
  rw [primeMatrix_eq_Wm S hS]
  refine ⟨?_, ?_, ?_⟩
  · rw [Wm_apply _ S hS.ne']
    change Real.exp (-((m + h - (m - h)) / 2) ^ 2 / S ^ 2)
        * k ZetaSpectrum.spectrum.γ S ((m + h + (m - h)) / 2) = _
    rw [show (m + h - (m - h)) / 2 = h by ring, show (m + h + (m - h)) / 2 = m by ring]
  · rw [Wm_apply _ S hS.ne']
    change Real.exp (-((m + h - (m + h)) / 2) ^ 2 / S ^ 2)
        * k ZetaSpectrum.spectrum.γ S ((m + h + (m + h)) / 2) = _
    rw [show (m + h - (m + h)) / 2 = 0 by ring, show (m + h + (m + h)) / 2 = m + h by ring]
    simp
  · rw [Wm_apply _ S hS.ne']
    change Real.exp (-((m - h - (m - h)) / 2) ^ 2 / S ^ 2)
        * k ZetaSpectrum.spectrum.γ S ((m - h + (m - h)) / 2) = _
    rw [show (m - h - (m - h)) / 2 = 0 by ring, show (m - h + (m - h)) / 2 = m - h by ring]
    simp

/-- **For ζ, the tense hand at width `S` is the minor of the arithmetic matrix** on every pair of
centres `m ± h`. The matrix is computed from the primes (explicit formula, proved for ζ). -/
theorem taut_zeta_iff_minors {S : ℝ} (hS : 0 < S) :
    ZeroTension.Taut ZetaSpectrum.spectrum S ↔
      ∀ m h : ℝ, primeMatrix S ![m + h, m - h] 0 1 ^ 2
        ≤ primeMatrix S ![m + h, m - h] 0 0 * primeMatrix S ![m + h, m - h] 1 1 := by
  constructor
  · intro H m h
    obtain ⟨e1, e2, e3⟩ := entries_zeta hS m h
    rw [e1, e2, e3]
    exact H m h
  · intro H m h
    obtain ⟨e1, e2, e3⟩ := entries_zeta hS m h
    have h1 := H m h
    rw [e1, e2, e3] at h1
    exact h1

/-- **At width `Sadm`, the tense hand of ζ is the cone pinch on two rays.** The entries of the
arithmetic matrix are strictly positive there, with no hypothesis. Neither side is proved for ζ. -/
theorem taut_Sadm_iff_two_rays :
    ZeroTension.Taut ZetaSpectrum.spectrum AdmissibleWidth.Sadm ↔
      ∀ (m h s t : ℝ), 0 ≤ s → 0 ≤ t →
        2 * bf (primeMatrix AdmissibleWidth.Sadm ![m + h, m - h]) (Pi.single 0 s) (Pi.single 1 t)
          ≤ qf (primeMatrix AdmissibleWidth.Sadm ![m + h, m - h]) (Pi.single 0 s)
            + qf (primeMatrix AdmissibleWidth.Sadm ![m + h, m - h]) (Pi.single 1 t) := by
  rw [taut_zeta_iff_minors AdmissibleWidth.Sadm_pos]
  have hpos : ∀ (m h : ℝ) (i j : Fin 2),
      0 ≤ primeMatrix AdmissibleWidth.Sadm ![m + h, m - h] i j :=
    fun m h i j => (emergence_entries_pos _ i j).le
  constructor
  · intro H m h s t hs ht
    rw [bf_single, qf_single, qf_single]
    exact (rays_iff_minor (hpos m h 0 0) (hpos m h 0 1) (hpos m h 1 1)).mpr (H m h) s t hs ht
  · intro H m h
    refine (rays_iff_minor (hpos m h 0 0) (hpos m h 0 1) (hpos m h 1 1)).mp fun s t hs ht => ?_
    have h1 := H m h s t hs ht
    rw [bf_single, qf_single, qf_single] at h1
    exact h1

end Topimatic.ConeTension

