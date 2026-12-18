/- Principal attachment: T12; location: Proof.
Used by the 33 anchors: none (outside the closure of the 33 anchors).
Role: support of T12, attached to its link of the schema path; not a proved step of the path. -/
import Proof.«7_The_E_cycle».«74_Band_squares».T12_04_TauMuBounds
import Proof.«2_Emergence».T16_40_Straddle
import Proof.«2_Emergence».T16_33_TwoRays
import Proof.«2_Emergence».T16_03_CertifiedBounds
import Proof.«1_Framework».T01_10_Equivalences
import Proof.«5_The_P_cycle».«54_Almost_all_centres».A04_01_AnalyticBounds
import Proof.«5_The_P_cycle».«51_Barrier_for_upper_bounds».T04_01_PropositionN

/-! Separated blocks, through the primes: no hypothesis on the zeros.

Blocks fed by verified zeros say nothing beyond the verified
height. Here the prime matrix is bounded by itself:
* the diagonal `k_S(c_i)` is at least `1/√π` for `S ≥ S2adm` (`TwoRays.two_translates_margin`):
  `k_ge_inv_sqrt_pi`; `k_ge_bracket` gives the bracket bound of the signed Theorem W
  (`EmergenceBound.theorem_W_signed`) at the other widths;
* a cross term equals `exp(−((c_i − c_j)/2)²/S²)·k_S((c_i + c_j)/2)` (`Wm_apply`), and `|k_S|` is
  bounded above at every center (`Straddle.abs_k_le`, `ArchUpper.abs_archTerm_le`):
  `abs_k_le_Uupper`;
* diagonal dominance concludes (`separated_block_abstract`, through `TauMuBounds.form_ge_of_dom`).

`separated_block_S2adm`: for every width `S ≥ S2adm` and every block of centers in `[−C, C]`
pairwise separated by at least `d`, all signs:
  `(1/√π − (card − 1)·exp(−(d/2)²/S²)·Uupper S C)·Σ v² ≤ Q(G)`.
Neither Platt–Trudgian nor a zero count.

Scope: separated blocks only. The coefficient is positive only if the gap `d`
is large enough compared with `S` to crush `Uupper S C`, which grows linearly in `C`. -/

noncomputable section

open Matrix Topimatic Topimatic.Fine

namespace Topimatic.SeparatedBlocks

open RigidityFull EmergenceReturn TauMuBounds EmergenceBound Topimatic.EF7 Topimatic.EF8

variable {ι n : Type*} [Fintype n] [DecidableEq n]

/-! ### The abstract theorem -/

/-- **A separated block, by diagonal dominance of the form itself.** -/
theorem separated_block_abstract (Z : Spectrum ι) {S : ℝ} (hS : 0 < S) (c : n → ℝ) {lo up d : ℝ}
    (hup0 : 0 ≤ up) (hd : 0 ≤ d)
    (hlo : ∀ i, lo ≤ k Z.γ S (c i))
    (hup : ∀ i j, i ≠ j → |k Z.γ S ((c i + c j) / 2)| ≤ up)
    (hsep : ∀ i j, i ≠ j → d ≤ |c i - c j|) (v : n → ℝ) :
    (lo - ((Fintype.card n : ℝ) - 1) * (Real.exp (-(d / 2) ^ 2 / S ^ 2) * up)) * ∑ i, v i ^ 2
      ≤ quad (Wm Z S c) v := by
  have hS2 : (0 : ℝ) < S ^ 2 := by positivity
  set b : ℝ := Real.exp (-(d / 2) ^ 2 / S ^ 2) * up with hb
  have hb0 : 0 ≤ b := mul_nonneg (Real.exp_pos _).le hup0
  set M : n → n → ℝ := fun i j => Wm Z S c i j with hM
  have hdiag : ∀ i, M i i = k Z.γ S (c i) := by
    intro i
    simp only [hM]
    rw [Wm_apply Z S hS.ne']
    have e1 : (c i + c i) / 2 = c i := by ring
    rw [e1, sub_self, zero_div]
    simp
  have hoff : ∀ i j : n, i ≠ j → |M i j| ≤ b := by
    intro i j hij
    simp only [hM]
    rw [Wm_apply Z S hS.ne', abs_mul, abs_of_pos (Real.exp_pos _)]
    have hsq : (d / 2) ^ 2 ≤ ((c i - c j) / 2) ^ 2 := by
      have h1 : d ^ 2 ≤ (c i - c j) ^ 2 := by
        rw [← sq_abs (c i - c j)]
        exact pow_le_pow_left₀ hd (hsep i j hij) 2
      nlinarith
    have hexp : Real.exp (-((c i - c j) / 2) ^ 2 / S ^ 2) ≤ Real.exp (-(d / 2) ^ 2 / S ^ 2) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) hS2.le)
    exact mul_le_mul hexp (hup i j hij) (abs_nonneg _) (Real.exp_pos _).le
  have hterm : ∀ i l, |offDiag M i l| + |offDiag M l i| ≤ 2 * b - (if l = i then 2 * b else 0) := by
    intro i l
    unfold offDiag
    by_cases h : l = i
    · subst h; simp
    · have h' : i ≠ l := fun e => h e.symm
      rw [if_neg h, if_neg h', if_neg h]
      linarith [hoff i l h', hoff l i h]
  have hdom : ∀ i, lo - ((Fintype.card n : ℝ) - 1) * b
      ≤ M i i - 1 / 2 * ∑ l, (|offDiag M i l| + |offDiag M l i|) := by
    intro i
    have hsum : ∑ l, (|offDiag M i l| + |offDiag M l i|) ≤ ((Fintype.card n : ℝ) - 1) * (2 * b) := by
      refine (Finset.sum_le_sum fun l _ => hterm i l).trans (le_of_eq ?_)
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_ite_eq' Finset.univ i]
      simp only [Finset.mem_univ, if_true, Finset.card_univ, nsmul_eq_mul]
      ring
    rw [hdiag i]
    linarith [hlo i]
  have h := form_ge_of_dom M hdom v
  simp only [quad, dotProduct, mulVec]
  exact h

/-! ### The two bounds on the smoothed density, through the primes -/

/-- **The lower bound on the smoothed density by the bracket** (signed Theorem W, no finite correction). -/
lemma k_ge_bracket (Z : Spectrum ι) {S c κ : ℝ} (hS : 0 < S) (hκ : 0 < κ) (hc : 2 ≤ c - κ * S) :
    S / (2 * Real.sqrt Real.pi) * (bracket S κ c - 2 * primeB S) ≤ k Z.γ S c := by
  have hW := theorem_W_signed Z (HandChain.explicitFormula_all Z) ClauseC.binetBound hS hκ hc ∅
  simp only [Finset.sum_empty, mul_zero, add_zero] at hW
  have hf := half_factor hS
  unfold bracket
  have e : S / (2 * Real.sqrt Real.pi) * (fine aPsi (erfcB κ) (c - κ * S)
        - 4 * Real.sqrt Real.pi / S * Real.exp ((1 / 4 - c ^ 2) / S ^ 2) - 2 * primeB S)
      = S / (2 * Real.sqrt Real.pi) * (fine aPsi (erfcB κ) (c - κ * S) - 2 * primeB S)
        - (S / (2 * Real.sqrt Real.pi) * (4 * Real.sqrt Real.pi / S))
          * Real.exp ((1 / 4 - c ^ 2) / S ^ 2) := by ring
  rw [e, hf]
  exact hW

/-- The upper bound on `|k_S|` over `|c| ≤ C`. -/
def Uupper (S C : ℝ) : ℝ :=
  2 * Real.exp (1 / (4 * S ^ 2))
    + 1 / (2 * Real.pi) * (((2 + K0) + K0 * C) * Real.sqrt (Real.pi / (1 / S ^ 2))
        + K0 * S * Real.sqrt (Real.pi / (1 / (2 * S ^ 2))))
    + S / (2 * Real.sqrt Real.pi) * |Real.log Real.pi| + S / Real.sqrt Real.pi * primeB S

lemma K0_nonneg : 0 ≤ K0 := tsum_nonneg fun j => by positivity

lemma Uupper_nonneg {S C : ℝ} (hS : 0 < S) (hC : 0 ≤ C) : 0 ≤ Uupper S C := by
  unfold Uupper
  have hK := K0_nonneg
  have hB := Topimatic.primeB_nonneg S
  have hpi := Real.pi_pos
  positivity

/-- **The smoothed density is bounded above at every center of `[−C, C]`.** -/
lemma abs_k_le_Uupper (Z : Spectrum ι) {S c C : ℝ} (hS : 0 < S) (hc : |c| ≤ C) :
    |k Z.γ S c| ≤ Uupper S C := by
  have h1 := Straddle.abs_k_le Z (HandChain.explicitFormula_all Z) hS c
  have h2 := ArchUpper.abs_archTerm_le hS c
  have hK := K0_nonneg
  have hS2 : (0 : ℝ) < S ^ 2 := by positivity
  have hexp : Real.exp ((1 / 4 - c ^ 2) / S ^ 2) ≤ Real.exp (1 / (4 * S ^ 2)) := by
    refine Real.exp_le_exp.mpr ?_
    rw [div_le_div_iff₀ hS2 (by positivity)]
    nlinarith [sq_nonneg c]
  have harch : 1 / (2 * Real.pi) * (((2 + K0) + K0 * |c|) * Real.sqrt (Real.pi / (1 / S ^ 2))
        + K0 * S * Real.sqrt (Real.pi / (1 / (2 * S ^ 2))))
      ≤ 1 / (2 * Real.pi) * (((2 + K0) + K0 * C) * Real.sqrt (Real.pi / (1 / S ^ 2))
        + K0 * S * Real.sqrt (Real.pi / (1 / (2 * S ^ 2)))) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have : K0 * |c| ≤ K0 * C := mul_le_mul_of_nonneg_left hc hK
    have hsq : 0 ≤ Real.sqrt (Real.pi / (1 / S ^ 2)) := Real.sqrt_nonneg _
    nlinarith
  unfold Uupper
  linarith

/-! ### The separated block -/


/-! ### An instance with no open term: large widths -/

/-- At every width `S ≥ S2adm`, the smoothed density is at least `1/√π` at every center
(`TwoRays.two_translates_margin` read on a single translate). -/
lemma k_ge_inv_sqrt_pi (Z : Spectrum ι) {S : ℝ} (hS : TwoRays.S2adm ≤ S) (c : ℝ) :
    1 / Real.sqrt Real.pi ≤ k Z.γ S c := by
  have h := TwoRays.two_translates_margin Z hS c 0 1 0
  simpa using h

/-- **`n` separated rays, at every width `S ≥ S2adm`, with no hypothesis.** Centers in `[−C, C]`,
pairwise separated by at least `d`, all signs. -/
theorem separated_block_S2adm (Z : Spectrum ι) {S C d : ℝ} (hS : TwoRays.S2adm ≤ S) (hC : 0 ≤ C)
    (hd : 0 ≤ d) (c : n → ℝ) (hc : ∀ i, |c i| ≤ C)
    (hsep : ∀ i j, i ≠ j → d ≤ |c i - c j|) (v : n → ℝ) :
    (1 / Real.sqrt Real.pi
        - ((Fintype.card n : ℝ) - 1) * (Real.exp (-(d / 2) ^ 2 / S ^ 2) * Uupper S C))
        * ∑ i, v i ^ 2
      ≤ quad (Wm Z S c) v := by
  have hS0 : 0 < S := lt_of_lt_of_le TwoRays.S2adm_pos hS
  refine separated_block_abstract Z hS0 c (Uupper_nonneg hS0 hC) hd (fun i => k_ge_inv_sqrt_pi Z hS (c i))
    (fun i j _ => ?_) hsep v
  refine abs_k_le_Uupper Z hS0 ?_
  have hi := abs_le.mp (hc i)
  have hj := abs_le.mp (hc j)
  rw [abs_le]
  constructor <;> linarith [hi.1, hi.2, hj.1, hj.2]

/-- **The step with `n` separated rays.** If the gap `d` crushes the cross terms to half of
`1/√π`, the prime form of ζ dominates `(1/(2√π))·Σ v²`. -/
theorem n_separated_rays {S C d : ℝ} (hS : TwoRays.S2adm ≤ S) (hC : 0 ≤ C) (hd : 0 ≤ d)
    (c : n → ℝ) (hc : ∀ i, |c i| ≤ C) (hsep : ∀ i j, i ≠ j → d ≤ |c i - c j|)
    (hpetit : ((Fintype.card n : ℝ) - 1) * (Real.exp (-(d / 2) ^ 2 / S ^ 2) * Uupper S C)
      ≤ 1 / (2 * Real.sqrt Real.pi)) (v : n → ℝ) :
    1 / (2 * Real.sqrt Real.pi) * ∑ i, v i ^ 2 ≤ quad (primeMatrix S c) v := by
  have hS0 : 0 < S := lt_of_lt_of_le TwoRays.S2adm_pos hS
  rw [primeMatrix_eq_Wm S hS0]
  have h := separated_block_S2adm ZetaSpectrum.spectrum hS hC hd c hc hsep v
  have hs : 0 ≤ ∑ i, v i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have e : 1 / Real.sqrt Real.pi = 2 * (1 / (2 * Real.sqrt Real.pi)) := by
    field_simp
  refine le_trans (mul_le_mul_of_nonneg_right ?_ hs) h
  rw [e]
  linarith

end Topimatic.SeparatedBlocks


