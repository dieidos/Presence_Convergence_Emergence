/- Principal attachment: T16; location: Proof.
Used by the 33 anchors: T4. -/
import Proof.«6_The_C_cycle».«61_Alicias_classes».T08_01_Closure
import Proof.«2_Emergence».T16_05_VariableNotch
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_01_TwoReadings
import Proof.«5_The_P_cycle».«51_Barrier_for_upper_bounds».T04_04_ClassicalCounts
import Proof.«5_The_P_cycle».«51_Barrier_for_upper_bounds».T04_01_PropositionN

/-!
# The notch ½: the Hand with an empty palm

What the notch ½ is, and what is left below it.

* `handClosed_mono`: a Hand closed at notch `δ` is closed at every coarser notch `δ' ≥ δ`.
* `rh_iff_notches_le_half`: RH holds iff the Hand is closed at every notch `0 < δ ≤ ½`.
* `rh_iff_below_half`: given the notch ½ at the verified height, RH holds iff the Hand is closed at
  every notch `0 < δ < ½`. Everything open is below ½.
* `empty_palm`: under the explicit formula alone, for every spectrum, with no hypothesis on the position of
  the zeros, the Hand is closed at notch ½ (variable index, above `H(1)`). The notch ½ sees no zero.
* `collapse_is_W`: forgetting the centre collapses the signed prime sum onto `B(S)`, the bound of Theorem W:
  `sup_{c ≥ H} P_S(c) = B(S)`, as a least upper bound (Kronecker, proved).
* `uniform_bound_ge_W`: every bound of `P_S` uniform in the centre is at least `B(S)`.
* `count_blind`: the pair has the same total mass `2S√π` for every deviation `δ`: the count erases `δ`.
* `uniform_bound_floor`: Proposition N, with Kronecker's theorem discharged.
* `hand_iff_tate_full`: the Hand closed at every notch iff `Ĥ⁰` of the mirror has full rank, through RH.
* `palm_empty`: `Ĥ¹` of the mirror is trivial on every finite mirror-stable set of zeros.

The heights matter: `empty_palm` holds above `H(1) ≤ 10¹⁸` (`HeightOne.Hhalf_one_le`, proved in Lean), while
`rh_iff_below_half` needs the notch ½ at the verified height. Between the two lies the gap that
`HalfNotchThreshold` documents. No `sorry`, no `axiom`.
-/

open Topimatic

noncomputable section

namespace Topimatic.HalfNotch

variable {ι : Type*}

/-- **Notches are monotone.** With a nonnegative index, the Hand closed at notch `δ` is closed at every
notch `δ' ≥ δ`: the condition at `δ'` covers fewer widths. -/
theorem handClosed_mono (γ : ι → ℂ) {S₀ : ℝ → ℝ} (hS₀ : ∀ c, 0 ≤ S₀ c) (H : ℝ) {δ δ' : ℝ}
    (hδ : δ ≤ δ') (h : HandClosedAt γ S₀ H δ) : HandClosedAt γ S₀ H δ' := by
  unfold HandClosedAt PincerAt at *
  intro c hc S hS
  refine h c hc S (le_trans ?_ hS)
  exact mul_le_mul_of_nonneg_right (by linarith) (hS₀ |c|)

/-- **RH lives at the notches `≤ ½`.** The notches above ½ follow from the notch ½. -/
theorem rh_iff_notches_le_half (Z : Spectrum ι) (S₀ : ℝ → ℝ) (H : ℝ) (hS₀ : ∀ c, 0 < S₀ c)
    (hbelow : ∀ i, |(Z.γ i).re| < H → (Z.γ i).im = 0) :
    RiemannHypothesis ↔ ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 → HandClosedAt Z.γ S₀ H δ := by
  rw [hand_corollary Z S₀ H hS₀ hbelow]
  constructor
  · intro h δ hδ _
    exact h δ hδ
  · intro h δ hδ
    rcases le_total δ (1 / 2) with hle | hle
    · exact h δ hδ hle
    · exact handClosed_mono Z.γ (fun c => (hS₀ c).le) H hle (h (1 / 2) (by norm_num) le_rfl)

/-- **Everything open is below ½.** If the Hand is closed at notch ½ at the verified height `H`, RH holds
iff it is closed at every notch `0 < δ < ½`. -/
theorem rh_iff_below_half (Z : Spectrum ι) (S₀ : ℝ → ℝ) (H : ℝ) (hS₀ : ∀ c, 0 < S₀ c)
    (hbelow : ∀ i, |(Z.γ i).re| < H → (Z.γ i).im = 0) (hhalf : HandClosedAt Z.γ S₀ H (1 / 2)) :
    RiemannHypothesis ↔ ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → HandClosedAt Z.γ S₀ H δ := by
  rw [rh_iff_notches_le_half Z S₀ H hS₀ hbelow]
  constructor
  · intro h δ hδ hlt
    exact h δ hδ hlt.le
  · intro h δ hδ hle
    rcases hle.lt_or_eq with hlt | heq
    · exact h δ hδ hlt
    · exact heq ▸ hhalf

/-- **The empty palm.** Under the explicit formula alone, for every spectrum, whatever the position of its
zeros, the Hand is closed at notch ½ with the variable index `S0var`, above `H(1)`. -/
theorem empty_palm (Z : Spectrum ι) (hEF : ExplicitFormula Z) :
    HandClosedAt Z.γ HalfNotchThreshold.S0var (HalfNotchBound.Hhalf 1) (1 / 2) :=
  HalfNotchThreshold.half_notch_var Z hEF

/-- **Collapsing the transformation gives W.** Forgetting the centre, the signed prime sum
`P_S(c)` over `c ≥ H` has least upper bound `B(S)`, the absolute sum of Theorem W. -/
theorem collapse_is_W {S : ℝ} (hS : 0 < S) (H : ℝ) :
    IsLUB {x : ℝ | ∃ c, H ≤ c ∧ x = primeSum S c} (primeB S) := by
  constructor
  · rintro x ⟨c, -, rfl⟩
    exact primeSum_le_primeB hS c
  · intro β hβ
    exact primeB_le_of_uniform_bound ClassicalCounts.kronecker_theorem hS H β
      (fun c hc => hβ ⟨c, hc, rfl⟩)

/-- **No uniform bound beats W.** Every bound of `P_S(c)` uniform in `c ≥ H` is at least `B(S)`. -/
theorem uniform_bound_ge_W {S : ℝ} (hS : 0 < S) (H β : ℝ)
    (hβ : ∀ c, H ≤ c → primeSum S c ≤ β) : primeB S ≤ β :=
  (collapse_is_W hS H).2 fun _ ⟨c, hc, hx⟩ => hx ▸ hβ c hc

/-- **The count erases the deviation.** The pair `x₁ ± iδ` has the same total mass over all centres for
every `δ`: no count separates a pair from two zeros on the line. -/
theorem count_blind {S : ℝ} (hS : 0 < S) (δ δ' : ℝ) :
    ∫ t : ℝ, TwoLevels.f S δ t = ∫ t : ℝ, TwoLevels.f S δ' t := by
  rw [TwoLevels.pair_integral S δ hS, TwoLevels.pair_integral S δ' hS]

/-- **Proposition N, Kronecker discharged** (prime number theorem). For `c` large, a criterion of the form of
Theorem W, fed by a bound of the prime sum uniform in the centre, cannot go below `(1 − ε)/(2√(log log c))`. -/
theorem uniform_bound_floor (hP : PrimeNumberTheorem) (ε : ℝ) (hε : 0 < ε) :
    ∃ c₀ : ℝ, ∀ (β : ℝ → ℝ) (H : ℝ), (∀ S : ℝ, 0 < S → ∀ c, H ≤ c → primeSum S c ≤ β S) →
      ∀ c : ℝ, c₀ ≤ c → ∀ S : ℝ, 0 < S → ∀ c' E : ℝ, 0 < c' → c' ≤ c → 0 ≤ E →
        0 ≤ Real.log (c' / (2 * Real.pi)) - 2 * β S - E →
        (1 - ε) / (2 * Real.sqrt (Real.log (Real.log c))) ≤ S :=
  propN hP ClassicalCounts.kronecker_theorem ε hε

open Classical in
/-- **Alicia's Hand.** Above the verified height, the Hand closed at every notch iff `Ĥ⁰` of the mirror has
full rank on every finite mirror-stable set of zeros. An equivalence through RH; it proves neither side. -/
theorem hand_iff_tate_full (Z : Spectrum ι) (S₀ : ℝ → ℝ) (H : ℝ) (hS₀ : ∀ c, 0 < S₀ c)
    (hbelow : ∀ i, |(Z.γ i).re| < H → (Z.γ i).im = 0) :
    (∀ δ : ℝ, 0 < δ → HandClosedAt Z.γ S₀ H δ) ↔
      ∀ (F : Finset ι) (hF : ∀ i ∈ F, MirrorTate.mirrorInv Z i ∈ F),
        Nat.card (MirrorTate.H0 (MirrorTate.mirOn Z F hF)) = 2 ^ Nat.card F :=
  (hand_corollary Z S₀ H hS₀ hbelow).symm.trans (MirrorTate.rh_iff_tate_full Z)

open Classical in
/-- **The lift (H1 = 0).** `Ĥ¹` of the mirror is trivial on every finite mirror-stable set of zeros (not to be confused with the empty palm of `empty_palm`). -/
theorem palm_empty (Z : Spectrum ι) (F : Finset ι) (hF : ∀ i ∈ F, MirrorTate.mirrorInv Z i ∈ F) :
    Subsingleton (MirrorTate.H1 (MirrorTate.mirOn Z F hF)) :=
  MirrorTate.tate_H1_trivial _ (MirrorTate.mirOn_inv Z F hF)

end Topimatic.HalfNotch

