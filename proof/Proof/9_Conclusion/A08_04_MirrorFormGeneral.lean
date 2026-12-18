/- Principal attachment: A8; location: Proof.
Used by the 33 anchors: none (Theorem M, the mirror form, for every G real on ℝ). -/
import Proof.«8_AF».AF_10_Mirror

/-! # Theorem M for every function real on the real line

For every `G` real on `ℝ` (`G(z̄) = conj G(z)`), and the mirror `M` of the zeros
(`γ_{Mρ} = conj γ_ρ`), each term of the smoothed density is the pairing of `x_ρ = G(γ_ρ)` with its mirror
image: `G(γ_ρ)² = x_ρ · conj(x_{Mρ})`. Hence `Q_S(G) = Re Σ_ρ x_ρ conj(x_{Mρ})`, term by term, with no
summability assumption: the two series have the same terms. No `sorry`, no `axiom`. -/

namespace Topimatic.MirrorTate

variable {ι : Type*}

/-- **Theorem M, for every `G` real on `ℝ`.** -/
theorem mirror_form_general (Z : Spectrum ι) (G : ℂ → ℂ)
    (hG : ∀ z, G ((starRingEnd ℂ) z) = (starRingEnd ℂ) (G z)) :
    (∀ i, G (Z.γ i) ^ 2 = G (Z.γ i) * (starRingEnd ℂ) (G (Z.γ (mirrorInv Z i)))) ∧
      Q Z.γ G = ∑' i, (G (Z.γ i) * (starRingEnd ℂ) (G (Z.γ (mirrorInv Z i)))).re := by
  have hterm : ∀ i, G (Z.γ i) ^ 2 = G (Z.γ i) * (starRingEnd ℂ) (G (Z.γ (mirrorInv Z i))) := by
    intro i
    rw [mirrorInv_spec, hG, Complex.conj_conj, sq]
  refine ⟨hterm, ?_⟩
  unfold Q
  exact tsum_congr fun i => by rw [hterm i]


end Topimatic.MirrorTate
