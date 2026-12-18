/- Principal attachment: AF; location: Proof.
Used by the 33 anchors: AF (`AF_moment_return` of AF_17_Topimatics.lean).
The finite contract of AF on the double cell (`cell_reading` of the diagram of the article). The full name `Topimatic.AliciaHeart.same_height_recenter_alternative` is unchanged;
only its file moved under the prefix of its object. Imported by the link AF_23_FinalLink.lean (and AF_17_Topimatics.lean). -/
import Proof.«8_AF».AF_15_PairMomentCertificate

/-! AF on the double cell: a receipt below the tolerance, or a negative bound on the discriminant. -/
open Classical Topimatic
noncomputable section
namespace Topimatic.AliciaHeart
open MirrorTate
private abbrev Z := ZetaSpectrum.spectrum

/-- Finite arithmetic precision for the common-height test. If the
enclosure crosses zero its small width suffices. A strictly negative
upper endpoint instead witnesses an off-line zero. -/
theorem same_height_recenter_alternative {i j : ZetaSpectrum.Idx}
    (distinct : i ≠ j)
    (stable : TopimaticsClosure.Stable (mirrorInv Z) {i,j})
    (height : i.1.val.im = j.1.val.im) (a c b w ε : ℚ)
    (ac : a ≤ c) (cb : c ≤ b) (pos : 0 < w)
    (centre : ‖Z.γ i + Z.γ j - 2*((c:ℝ):ℂ)‖ ≤ (w:ℝ))
    (L U : ℝ)
    (lo : L ≤ (2*((Z.γ i)^2+(Z.γ j)^2)-(Z.γ i + Z.γ j)^2).re)
    (hi : (2*((Z.γ i)^2+(Z.γ j)^2)-(Z.γ i + Z.γ j)^2).re ≤ U)
    (width : U-L ≤ (w:ℝ)^2/2) (target : 4*w*(b-a+w) < ε) :
    ({i,j} : Finset ZetaSpectrum.Idx).card = 2 ∧ ((U < 0 ∧ ¬ RiemannHypothesis) ∨ (0 ≤ U ∧
      ReleasedDiskReceipt a b ε {i,j})) := by
  refine ⟨Finset.card_pair distinct, ?_⟩
  have pair : Z.γ j = (starRingEnd ℂ) (Z.γ i) := by
    rcases stable_pair_readings stable with ⟨zi,zj⟩ | eq
    · apply Complex.ext
      · simpa only [Complex.conj_re, EF5.gam_re] using height.symm
      · simp [zi,zj]
    · exact eq
  have disc : 2*((Z.γ i)^2+(Z.γ j)^2)-(Z.γ i + Z.γ j)^2 =
      ((-((2*(Z.γ i).im)^2) : ℝ) : ℂ) := by
    rw [show 2*((Z.γ i)^2+(Z.γ j)^2)-(Z.γ i + Z.γ j)^2 = (Z.γ i-Z.γ j)^2 by ring, pair]
    apply Complex.ext <;> simp [pow_two, Complex.mul_re, Complex.mul_im]
    ring
  rw [disc, Complex.ofReal_re] at lo hi
  by_cases neg : U < 0
  · refine Or.inl ⟨neg,fun rh => ?_⟩
    have mark := rh_iff_all_mand_returns.mp rh i
    have fixed : mirrorInv Z i = i := by
      by_contra moved
      simp [mandDiagonal_eq, moved] at mark
    rw [(mirrorInv_fixed_iff Z i).mp fixed] at hi
    linarith
  · have wr : 0 < (w:ℝ) := by exact_mod_cast pos
    apply Or.inr
    refine ⟨le_of_not_gt neg, heart_of_pair_moment_budget i j a c b w ε ac cb w
      ((w:ℝ)^2/2) centre ?_ (by linarith) ?_ target⟩
    · rw [disc, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (sq_nonneg _)]
      linarith
    · nlinarith [sq_pos_of_pos wr]

end Topimatic.AliciaHeart

