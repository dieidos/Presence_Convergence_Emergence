/- Principal attachment: T1; location: Proof.
Used by the 33 anchors: T1, T4. -/
import Proof.«1_Framework».T01_09_ZetaFormulaTransfer
import Proof.«1_Framework».T01_02_ZetaSpectrum
import Proof.«4_Entry_before_P».«42_Density_and_rigidity».T03_01_OneWidthDensity

/-!
# The chain of the Hand: the void, the Thumb in the gap, the chain to RH, the false world, the transfer

* `void_exists`, `no_void_of_nonpos`, `void_iff`: for `S ≠ 0`, a void `t > 0`
  (`2tδ/S² = π/2 + arctan(δ/t)`) exists iff `δ > 0`; it is then unique (`TwoLevels.void_unique`).
* `thumb_in_gap`: for `d, δ, S > 0`, `πS²/(2δ) < d ↔ S < √(2dδ/π)`.
* `spectrum_tsum_eq`, `k_eq_of_spectrum`, `explicitFormula_transfer`, `explicitFormula_all`: two
  `Spectrum`s are two indexations of the same zeros with the same multiplicities, hence have the same
  smoothed density `k`; the explicit formula, proved for `ZetaSpectrum.spectrum` (`EF8`), holds for every `Spectrum`.
* `empty_palm_all`: the notch ½ for every `Spectrum`, with no hypothesis.
* `chain`: for a `Spectrum` with RH verified up to `H`, RH ⇔ purity ⇔ no void ⇔ `Ĥ⁰` full ⇔ the Hand closed
  at every notch ⇔ (notch ½ given) the Hand closed below ½ ⇔ positivity of the form at one width on all
  combinations of translates. Assembled from existing theorems; it proves none of its sides.
* `falseWorld`: a finite `γ` (a pair `x₁ ± iδ`, `δ > 0`), not pure, for which the product–heat identity, the blindness of the
  count and the monotonicity of the notches hold, while `k_S(c) < 0` at the Thumb, and the Hand is open at
  a notch. Presence, Convergence and Emergence alone do not see the deviation; only the contract `Spectrum`
  (bound to ζ) excludes this world.

No `sorry`, no `axiom`.
-/

open Topimatic Complex MeasureTheory

noncomputable section

namespace Topimatic.HandChain

/-! ## 1. The void exists iff `δ > 0` -/

/-- A void of the pair at width `S` and deviation `δ`: an offset `t > 0` with `2tδ/S² = π/2 + arctan(δ/t)`. -/
def IsVoid (S δ t : ℝ) : Prop := 0 < t ∧ 2 * t * δ / S ^ 2 = Real.pi / 2 + Real.arctan (δ / t)

/-- **The void exists** for `δ > 0` (intermediate values; uniqueness is `TwoLevels.void_unique`). -/
theorem void_exists {S δ : ℝ} (hS : S ≠ 0) (hδ : 0 < δ) : ∃ t, IsVoid S δ t := by
  have hS2 : 0 < S ^ 2 := by positivity
  set a := Real.pi * S ^ 2 / (4 * δ) with ha
  set b := Real.pi * S ^ 2 / δ with hb
  have ha0 : 0 < a := by positivity
  have hab : a ≤ b := by
    rw [ha, hb]
    apply div_le_div_of_nonneg_left (by positivity) hδ (by linarith)
  let φ : ℝ → ℝ := fun t => 2 * t * δ / S ^ 2 - Real.arctan (δ / t)
  have hcont : ContinuousOn φ (Set.Icc a b) := by
    apply ContinuousOn.sub
    · exact (continuous_const.mul continuous_id |>.mul continuous_const |>.div_const _).continuousOn
    · apply Real.continuous_arctan.comp_continuousOn
      apply continuousOn_const.div continuousOn_id
      intro t ht
      exact (lt_of_lt_of_le ha0 ht.1).ne'
  have hφa : φ a ≤ Real.pi / 2 := by
    have h1 : 2 * a * δ / S ^ 2 = Real.pi / 2 := by
      rw [ha]; field_simp; ring
    have h2 : 0 < Real.arctan (δ / a) := Real.arctan_pos.mpr (by positivity)
    simp only [φ]; linarith
  have hφb : Real.pi / 2 ≤ φ b := by
    have h1 : 2 * b * δ / S ^ 2 = 2 * Real.pi := by
      rw [hb]; field_simp
    have h2 := Real.arctan_lt_pi_div_two (δ / b)
    simp only [φ]; linarith [Real.pi_pos]
  obtain ⟨t, ht, hφt⟩ := intermediate_value_Icc hab hcont ⟨hφa, hφb⟩
  refine ⟨t, lt_of_lt_of_le ha0 ht.1, ?_⟩
  simp only [φ] at hφt
  linarith

/-- **No void for `δ ≤ 0`**: the phase `2tδ/S²` is `≤ 0` while `π/2 + arctan(δ/t) > 0`. -/
theorem no_void_of_nonpos {S δ : ℝ} (hδ : δ ≤ 0) (t : ℝ) : ¬ IsVoid S δ t := by
  rintro ⟨ht, hv⟩
  have h1 : 2 * t * δ / S ^ 2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by nlinarith) (sq_nonneg _)
  have h2 := Real.neg_pi_div_two_lt_arctan (δ / t)
  linarith

/-- **The void exists iff `δ > 0`**, for `S ≠ 0`. In particular, for `δ = 0` there is no void. -/
theorem void_iff {S δ : ℝ} (hS : S ≠ 0) : (∃ t, IsVoid S δ t) ↔ 0 < δ := by
  constructor
  · rintro ⟨t, ht⟩
    by_contra h
    exact no_void_of_nonpos (not_lt.mp h) t ht
  · exact void_exists hS

/-- The void is unique (`TwoLevels.void_unique`). -/
theorem void_unique {S δ s t : ℝ} (hS : S ≠ 0) (hδ : 0 < δ) (hs : IsVoid S δ s) (ht : IsVoid S δ t) :
    s = t :=
  TwoLevels.void_unique S δ s t hS hδ hs.1 ht.1 hs.2 ht.2

/-! ## 2. The Thumb in the gap -/

/-- **The Thumb in the gap.** For `d, δ, S > 0`: the Thumb `πS²/(2δ)` lies inside the gap `d` iff
`S < √(2dδ/π)`. -/
theorem thumb_in_gap {d δ S : ℝ} (_hd : 0 < d) (hδ : 0 < δ) (hS : 0 < S) :
    Real.pi * S ^ 2 / (2 * δ) < d ↔ S < Real.sqrt (2 * d * δ / Real.pi) := by
  have hpi := Real.pi_pos
  rw [Real.lt_sqrt hS.le, div_lt_iff₀ (by positivity), lt_div_iff₀ hpi]
  constructor <;> intro h <;> linarith

/-! ## 5. The transfer: every `Spectrum` has the same smoothed density -/

section Transfer

universe u v

variable {ι : Type u} {ι' : Type v}

/-- The fibres of `Z.γ` are finite. -/
lemma fibre_finite (Z : Spectrum ι) (w : ℂ) : Finite {i // Z.γ i = w} := by
  have h : {i | Z.γ i = w}.Finite := (finite_re_le Z |w.re|).subset fun i (hi : Z.γ i = w) => by
    show |(Z.γ i).re| ≤ |w.re|
    rw [hi]
  exact h.to_subtype

/-- The fibre over `w` is the set of indices of the zero `½ + iw`. -/
lemma fibre_card (Z : Spectrum ι) (w : ℂ) :
    Nat.card {i // Z.γ i = w} = Nat.card {i // 1 / 2 + I * Z.γ i = 1 / 2 + I * w} := by
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro i
  constructor
  · intro h; rw [h]
  · intro h
    have h' : I * Z.γ i = I * w := add_left_cancel h
    exact mul_left_cancel₀ I_ne_zero h'

/-- If the fibre of `Z` over `w` is nonempty, `½ + iw` is a nontrivial zero. -/
lemma zero_of_fibre (Z : Spectrum ι) {w : ℂ} (h : Nonempty {i // Z.γ i = w}) :
    riemannZeta (1 / 2 + I * w) = 0 ∧ 0 < (1 / 2 + I * w).re ∧ (1 / 2 + I * w).re < 1 := by
  obtain ⟨i, hi⟩ := h
  have hs := abs_lt.mp (Z.strip i)
  rw [hi] at hs
  refine ⟨hi ▸ Z.zero i, ?_, ?_⟩ <;> rw [re_rho] <;> linarith [hs.1, hs.2]

/-- **Two spectra have fibres of the same size**: each zero is repeated according to its order. -/
lemma fibre_card_eq (Z : Spectrum ι) (Z' : Spectrum ι') (w : ℂ) :
    Nat.card {i // Z.γ i = w} = Nat.card {j // Z'.γ j = w} := by
  haveI := fibre_finite Z w
  haveI := fibre_finite Z' w
  have key : Nonempty {i // Z.γ i = w} ∨ Nonempty {j // Z'.γ j = w} →
      Nat.card {i // Z.γ i = w} = Nat.card {j // Z'.γ j = w} := by
    intro hne
    have hz : riemannZeta (1 / 2 + I * w) = 0 ∧ 0 < (1 / 2 + I * w).re ∧ (1 / 2 + I * w).re < 1 := by
      rcases hne with h | h
      · exact zero_of_fibre Z h
      · exact zero_of_fibre Z' h
    have h1 := Z.mult _ hz.1 hz.2.1 hz.2.2
    have h2 := Z'.mult _ hz.1 hz.2.1 hz.2.2
    rw [fibre_card Z w, fibre_card Z' w]
    exact_mod_cast h1.trans h2.symm
  by_cases h : Nonempty {i // Z.γ i = w} ∨ Nonempty {j // Z'.γ j = w}
  · exact key h
  · rw [not_or, not_nonempty_iff, not_nonempty_iff] at h
    obtain ⟨h1, h2⟩ := h
    rw [Nat.card_of_isEmpty, Nat.card_of_isEmpty]

/-- **The reindexing.** Two spectra are two indexations of the same multiset of zeros:
there is a bijection `e : ι ≃ ι'` with `Z'.γ (e i) = Z.γ i`. -/
theorem exists_reindex (Z : Spectrum ι) (Z' : Spectrum ι') :
    ∃ e : ι ≃ ι', ∀ i, Z'.γ (e i) = Z.γ i := by
  have hfib : ∀ w : ℂ, Nonempty ({i // Z.γ i = w} ≃ {j // Z'.γ j = w}) := fun w => by
    haveI := fibre_finite Z w
    haveI := fibre_finite Z' w
    exact Finite.card_eq.mp (fibre_card_eq Z Z' w)
  let eq : ∀ w : ℂ, {i // Z.γ i = w} ≃ {j // Z'.γ j = w} := fun w => (hfib w).some
  let e : ι ≃ ι' := (Equiv.sigmaFiberEquiv Z.γ).symm.trans
    ((Equiv.sigmaCongrRight eq).trans (Equiv.sigmaFiberEquiv Z'.γ))
  refine ⟨e, fun i => ?_⟩
  simp only [e, Equiv.trans_apply, Equiv.sigmaCongrRight_apply, Equiv.sigmaFiberEquiv_apply,
    Equiv.sigmaFiberEquiv_symm_apply_fst]
  exact ((eq (Z.γ i)) ⟨i, rfl⟩).2

/-- **Sums over the zeros do not depend on the indexation.** -/
theorem spectrum_tsum_eq (Z : Spectrum ι) (Z' : Spectrum ι') (φ : ℂ → ℝ) :
    ∑' i, φ (Z.γ i) = ∑' j, φ (Z'.γ j) := by
  obtain ⟨e, he⟩ := exists_reindex Z Z'
  rw [← e.tsum_eq]
  exact tsum_congr fun i => by rw [he]

/-- **Two spectra have the same smoothed density.** -/
theorem k_eq_of_spectrum (Z : Spectrum ι) (Z' : Spectrum ι') (S c : ℝ) :
    k Z.γ S c = k Z'.γ S c :=
  spectrum_tsum_eq Z Z' (fun z => (Complex.exp (-((z - c) ^ 2) / (S : ℂ) ^ 2)).re)

/-- **The transfer.** The explicit formula holds for one `Spectrum` iff it holds for another. -/
theorem explicitFormula_transfer (Z : Spectrum ι) (Z' : Spectrum ι') :
    ExplicitFormula Z ↔ ExplicitFormula Z' := by
  constructor
  · intro h
    exact ⟨fun S hS c => by rw [← k_eq_of_spectrum Z Z' S c]; exact h.formula S hS c⟩
  · intro h
    exact ⟨fun S hS c => by rw [k_eq_of_spectrum Z Z' S c]; exact h.formula S hS c⟩

/-- **The explicit formula holds for every `Spectrum`** (from `EF8.explicitFormula_zeta`). -/
theorem explicitFormula_all (Z : Spectrum ι) : ExplicitFormula Z :=
  (explicitFormula_transfer ZetaSpectrum.spectrum Z).mp EF8.explicitFormula_zeta

/-- **The empty palm for every `Spectrum`**, with no hypothesis: the Hand closed at notch ½ above `H(1)`. -/
theorem empty_palm_all (Z : Spectrum ι) :
    HandClosedAt Z.γ HalfNotchThreshold.S0var (HalfNotchBound.Hhalf 1) (1 / 2) :=
  HalfNotch.empty_palm Z (explicitFormula_all Z)

end Transfer

/-! ## 3. The chain -/

section Chain

variable {ι : Type*}

/-- No void anywhere: no zero has, at any width, a void for its deviation `|Im γ|`. -/
def NoVoid (γ : ι → ℂ) : Prop := ∀ i, ∀ S : ℝ, S ≠ 0 → ∀ t, ¬ IsVoid S |(γ i).im| t

/-- **No void ⇔ purity** (point 1): a void exists iff the deviation is positive. -/
theorem noVoid_iff_pure (γ : ι → ℂ) : NoVoid γ ↔ Pure γ := by
  constructor
  · intro h i
    by_contra hne
    have hpos : 0 < |(γ i).im| := abs_pos.mpr hne
    obtain ⟨t, ht⟩ := void_exists (S := 1) one_ne_zero hpos
    exact h i 1 one_ne_zero t ht
  · intro h i S _ t
    rw [h i, abs_zero]
    exact no_void_of_nonpos le_rfl t

/-- Positivity of the form on the translates of one Gaussian, under purity (the converse of D′). -/
theorem translates_nonneg_of_pure (γ : ι → ℂ) (h : Pure γ) (S : ℝ) (cs : Finset ℝ) (a : ℝ → ℝ) :
    0 ≤ Q γ (transl S cs a) := by
  rw [form_eq_of_pure γ h S cs a]
  exact tsum_nonneg fun _ => sq_nonneg _

open Classical in
/-- **The chain.** For a `Spectrum` `Z` whose zeros below the height `H` are on the line, each of these is
equivalent to RH:
1. purity: no zero of positive deviation;
2. no void anywhere (point 1);
3. `Ĥ⁰` of the mirror of full rank on every finite mirror-stable set (`MirrorTate.rh_iff_tate_full`);
4. the Hand closed at every notch (`hand_corollary`);
5. given the notch ½ at `H`, the Hand closed at every notch below ½ (`HalfNotch.rh_iff_below_half`);
6. at any one width `S > 0`, the form nonnegative on all combinations of translates (Corollary D′,
   `rh_of_translates_density`, and its converse).
It restates RH; it proves none of its sides. -/
theorem chain (Z : Spectrum ι) (S₀ : ℝ → ℝ) (H : ℝ) (hS₀ : ∀ c, 0 < S₀ c)
    (hbelow : ∀ i, |(Z.γ i).re| < H → (Z.γ i).im = 0) :
    (RiemannHypothesis ↔ Pure Z.γ) ∧
    (RiemannHypothesis ↔ NoVoid Z.γ) ∧
    (RiemannHypothesis ↔ ∀ (F : Finset ι) (hF : ∀ i ∈ F, MirrorTate.mirrorInv Z i ∈ F),
        Nat.card (MirrorTate.H0 (MirrorTate.mirOn Z F hF)) = 2 ^ Nat.card F) ∧
    (RiemannHypothesis ↔ ∀ δ : ℝ, 0 < δ → HandClosedAt Z.γ S₀ H δ) ∧
    (HandClosedAt Z.γ S₀ H (1 / 2) →
      (RiemannHypothesis ↔ ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → HandClosedAt Z.γ S₀ H δ)) ∧
    (∀ S : ℝ, 0 < S →
      (RiemannHypothesis ↔ ∀ (cs : Finset ℝ) (a : ℝ → ℝ), 0 ≤ Q Z.γ (transl S cs a))) := by
  have hpure : RiemannHypothesis ↔ Pure Z.γ := ⟨pure_of_RH Z, RH_of_pure Z⟩
  refine ⟨hpure, hpure.trans (noVoid_iff_pure Z.γ).symm, MirrorTate.rh_iff_tate_full Z,
    hand_corollary Z S₀ H hS₀ hbelow,
    fun hhalf => HalfNotch.rh_iff_below_half Z S₀ H hS₀ hbelow hhalf, fun S hS => ?_⟩
  exact ⟨fun h cs a => translates_nonneg_of_pure Z.γ (pure_of_RH Z h) S cs a,
    rh_of_translates_density Z S hS⟩

end Chain

/-! ## 4. The false world, at the level of `γ` -/

/-- The false world: one pair `x₁ ± iδ`. -/
def falseWorld (x₁ δ : ℝ) : Fin 2 → ℂ := ![(x₁ : ℂ) + (δ : ℂ) * I, (x₁ : ℂ) + ((-δ : ℝ) : ℂ) * I]

/-- The false world is not pure. -/
theorem falseWorld_not_pure {x₁ δ : ℝ} (hδ : δ ≠ 0) : ¬ Pure (falseWorld x₁ δ) := by
  intro h
  have := h 0
  simp [falseWorld] at this
  exact hδ this

/-- Its smoothed density is the weight of the pair: `k_S(c) = f(c − x₁)` (`TwoLevels.f`). -/
theorem falseWorld_k (x₁ δ S c : ℝ) (hS : S ≠ 0) :
    k (falseWorld x₁ δ) S c = TwoLevels.f S δ (c - x₁) := by
  unfold k
  rw [tsum_fintype, Fin.sum_univ_two]
  simp only [falseWorld, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [zero_term S c x₁ δ hS, zero_term S c x₁ (-δ) hS]
  unfold TwoLevels.f
  have e1 : (x₁ - c) ^ 2 = (c - x₁) ^ 2 := by ring
  have e2 : -(2 * (x₁ - c) * δ) / S ^ 2 = 2 * (c - x₁) * δ / S ^ 2 := by ring
  have e3 : -(2 * (x₁ - c) * -δ) / S ^ 2 = -(2 * (c - x₁) * δ / S ^ 2) := by ring
  rw [e1, e2, e3, Real.cos_neg, neg_sq]
  ring

/-- **The count is blind in the false world**: its total smoothed density over the centres is `2S√π`, as for two
zeros on the line. -/
theorem falseWorld_count_blind (x₁ δ : ℝ) {S : ℝ} (hS : 0 < S) :
    ∫ c : ℝ, k (falseWorld x₁ δ) S c = 2 * (S * Real.sqrt Real.pi) := by
  simp_rw [falseWorld_k x₁ δ S _ hS.ne']
  rw [integral_sub_right_eq_self (TwoLevels.f S δ) x₁]
  exact TwoLevels.pair_integral S δ hS

/-- **The Thumb sees the false world**: at `c = x₁ − t`, `S² = 2tδ/π`, `k_S(c) = −2e^{(δ²−t²)/S²} < 0`. -/
theorem falseWorld_thumb {x₁ δ t S : ℝ} (hδ : 0 < δ) (ht : 0 < t) (hS : 0 < S)
    (hst : S ^ 2 = 2 * t * δ / Real.pi) :
    k (falseWorld x₁ δ) S (x₁ - t) < 0 := by
  unfold k
  rw [tsum_fintype, Fin.sum_univ_two]
  simp only [falseWorld, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [quarter_turn_pair x₁ t δ S hS.ne' hst ht hδ]
  have := Real.exp_pos ((δ ^ 2 - t ^ 2) / S ^ 2)
  linarith

/-- **The false world.** There is a finite `γ` of two points (in the proof, the pair `±i`), not pure, for which
the statements proved for every `γ` hold — the product–heat identity on widths, the total mass of the pair independent of
`δ`, the monotonicity of the notches — and which nevertheless has `k_S(c) < 0` at a width `S > 0`, and, for
every index `S₀ > 0`, a notch `δ' > 0` at which the Hand is open. Presence, Convergence and Emergence
alone do not see the deviation. -/
theorem false_world :
    ∃ γ : Fin 2 → ℂ, ¬ Pure γ ∧
      (∀ (S : ℝ) (m : ℕ), 0 < m → (S / Real.sqrt m) ^ 2 + S ^ 2 * (1 - 1 / (m : ℝ)) = S ^ 2) ∧
      (∀ S : ℝ, 0 < S → ∫ c : ℝ, k γ S c = 2 * (S * Real.sqrt Real.pi)) ∧
      (∀ (S₀ : ℝ → ℝ), (∀ c, 0 ≤ S₀ c) → ∀ H δ δ' : ℝ, δ ≤ δ' →
        HandClosedAt γ S₀ H δ → HandClosedAt γ S₀ H δ') ∧
      (∃ S c : ℝ, 0 < S ∧ k γ S c < 0) ∧
      (∀ S₀ : ℝ → ℝ, (∀ c, 0 < S₀ c) → ∀ H : ℝ, ∃ δ' : ℝ, 0 < δ' ∧ ¬ HandClosedAt γ S₀ H δ') := by
  refine ⟨falseWorld 0 1, falseWorld_not_pure one_ne_zero, fun S m hm => productHeat_width S m hm,
    fun S hS => falseWorld_count_blind 0 1 hS,
    fun S₀ hS₀ H δ δ' h hc => HalfNotch.handClosed_mono _ hS₀ H h hc, ?_, ?_⟩
  · refine ⟨Real.sqrt (2 / Real.pi), -1, Real.sqrt_pos.mpr (by positivity), ?_⟩
    have := falseWorld_thumb (x₁ := 0) (t := 1) (S := Real.sqrt (2 / Real.pi)) one_pos one_pos
      (Real.sqrt_pos.mpr (by positivity)) (by rw [Real.sq_sqrt (by positivity)]; ring)
    simpa using this
  · intro S₀ hS₀ H
    set t := max H 1 with ht_def
    have ht : 0 < t := lt_of_lt_of_le one_pos (le_max_right _ _)
    set S := Real.sqrt (2 * t * 1 / Real.pi) with hS_def
    have hS : 0 < S := Real.sqrt_pos.mpr (by positivity)
    have hneg := falseWorld_thumb (x₁ := 0) one_pos ht hS (by rw [hS_def, Real.sq_sqrt (by positivity)])
    have hc : |(0 : ℝ) - t| = t := by rw [zero_sub, abs_neg, abs_of_pos ht]
    have hS₀t := hS₀ t
    refine ⟨S / (2 * S₀ t), by positivity, fun hclosed => ?_⟩
    have hH : H ≤ |(0 : ℝ) - t| := by rw [hc]; exact le_max_left _ _
    have hw : 2 * (S / (2 * S₀ t)) * S₀ |(0 : ℝ) - t| ≤ S := by
      rw [hc]; apply le_of_eq; field_simp
    exact absurd (hclosed _ hH S hw) (not_le.mpr hneg)

end Topimatic.HandChain

