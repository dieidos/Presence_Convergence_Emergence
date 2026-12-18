/- Principal attachment: T1; location: Proof.
Used by the 33 anchors: none; support of T1, imported by its link T01_16_Link (not a proved step of the path). -/
import Proof.«9_Conclusion».A08_02_Signature
import Proof.«4_Entry_before_P».«42_Density_and_rigidity».T03_01_OneWidthDensity

/-!
# The form below the norm: `Q_S(G) ≤ ‖ΦG‖²`

For a `Spectrum` `Z`, a width `S > 0` and a combination `G` of translates, `x = ΦG = (G(γ_i))_i`.

* `form_le_normsq`: `Q_S(G) ≤ ‖ΦG‖²`, with no hypothesis on the zeros.
  Pointwise polarisation: `Re(x²) = ¼|x + x̄|² − ¼|x − x̄|² ≤ ¼|x + x̄|² + ¼|x − x̄|² = |x|²`
  (`re_sq_le_normsq`), then summation.
* `form_eq_iff_RH`: equality for every `G` is the Riemann hypothesis
  (`PresenceAlign.form_eq_iff_pure`, read through `RH_of_pure` and `pure_of_RH`).
* `mirror_le_iff_RH`: `‖x − Mx‖ ≤ ‖x + Mx‖` for every `G`, the form of Theorem M, is the Riemann
  hypothesis (`PresenceAlign.exclusive_zero_iff_RH` is the equality `x = Mx`).

No `sorry`, no `axiom`.
-/

open Complex Topimatic

noncomputable section

namespace Topimatic.FormBound

variable {ι : Type*}

/-- Pointwise polarisation: `Re(x²) ≤ |x|²`, the gap being `½|x − x̄|² = 2 (Im x)²`. -/
lemma re_sq_le_normsq (x : ℂ) : (x ^ 2).re ≤ ‖x‖ ^ 2 := by
  have h1 := PresenceAlign.re_sq_polar x
  have h2 : ‖x‖ ^ 2 = ‖x + (starRingEnd ℂ) x‖ ^ 2 / 4 + ‖x - (starRingEnd ℂ) x‖ ^ 2 / 4 := by
    rw [Complex.add_conj, Complex.sub_conj, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, Complex.sq_norm,
      Complex.normSq_apply]
    ring
  rw [h1, h2]
  have := sq_nonneg ‖x - (starRingEnd ℂ) x‖
  linarith

/-- **The bound.** For every width `S > 0` and every combination `G` of translates,
`Q_S(G) ≤ ‖ΦG‖²`, with no hypothesis on the position of the zeros. -/
theorem form_le_normsq (Z : Spectrum ι) (S : ℝ) (hS : 0 < S) (cs : Finset ℝ) (a : ℝ → ℝ) :
    Q Z.γ (transl S cs a) ≤ ∑' i, ‖transl S cs a (Z.γ i)‖ ^ 2 := by
  unfold Q
  exact (thmQV_summable_transl_sq Z S hS cs a).tsum_le_tsum
    (fun i => re_sq_le_normsq _) (PresenceAlign.summable_normsq Z S hS cs a)


/-- **Equality case.** `Q_S(G) = ‖ΦG‖²` for every combination `G` of translates if and only if the
Riemann hypothesis holds. -/
theorem form_eq_iff_RH (Z : Spectrum ι) (S : ℝ) (hS : 0 < S) :
    (∀ (cs : Finset ℝ) (a : ℝ → ℝ),
      Q Z.γ (transl S cs a) = ∑' i, ‖transl S cs a (Z.γ i)‖ ^ 2) ↔ RiemannHypothesis :=
  (PresenceAlign.form_eq_iff_pure Z S hS).trans ⟨RH_of_pure Z, pure_of_RH Z⟩

/-- **Theorem M as an inequality.** With `e` the permutation `γ ↦ γ̄`, `x = ΦG` and `Mx = x ∘ e`:
`‖x − Mx‖ ≤ ‖x + Mx‖` (that is, `‖P₋ΦG‖ ≤ ‖P₊ΦG‖`) for every combination `G` of translates if and only
if the Riemann hypothesis holds. By polarisation it is `0 ≤ Q_S(G)` for every `G`
(`rh_of_translates_density` and its converse). -/
theorem mirror_le_iff_RH (Z : Spectrum ι) (S : ℝ) (hS : 0 < S)
    (e : ι ≃ ι) (he : ∀ i, Z.γ (e i) = (starRingEnd ℂ) (Z.γ i)) :
    (∀ (cs : Finset ℝ) (a : ℝ → ℝ),
      ∑' i, ‖transl S cs a (Z.γ i) - transl S cs a (Z.γ (e i))‖ ^ 2
        ≤ ∑' i, ‖transl S cs a (Z.γ i) + transl S cs a (Z.γ (e i))‖ ^ 2) ↔ RiemannHypothesis := by
  constructor
  · intro h
    refine rh_of_translates_density Z S hS (fun cs a => ?_)
    rw [(PresenceAlign.mirror_polarisation Z S hS cs a e he).2]
    linarith [h cs a]
  · intro h cs a
    have hq : 0 ≤ Q Z.γ (transl S cs a) := by
      rw [form_eq_of_pure Z.γ (pure_of_RH Z h) S cs a]
      exact tsum_nonneg fun _ => sq_nonneg _
    rw [(PresenceAlign.mirror_polarisation Z S hS cs a e he).2] at hq
    linarith

end Topimatic.FormBound

