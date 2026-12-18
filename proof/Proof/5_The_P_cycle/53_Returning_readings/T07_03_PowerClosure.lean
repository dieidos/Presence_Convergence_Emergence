/- Principal attachment: T7; location: Proof.
Used by the 33 anchors: none; support of T7, imported by its link T07_25_Link (not a proved step of the path). -/
import Proof.«8_AF».AF_11_AdmissibleWidth
import Proof.«7_The_E_cycle».«71_Presence».T13_01_PlaceValuation
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_12_AllHeights

/-!
# ClosureK: the closure form for every k, and contraction at every rate

No `sorry`, no `axiom`.

* `rh_iff_stable_k`: for every integer `m ≥ 2`, RH holds iff the set of admissible widths is stable
  under `S ↦ S/√m` (the closure form, for every `k`, not only `k = 2`). No hypothesis.
* `nonneg_iff_contraction_all`, `rh_iff_contraction_all`: the gauge of the opens (§ 5.2), the gauge `δ̂`
  contracts at **every** rate `λ ∈ (0, 1)` along some extension, iff the state is positive; RH iff this
  holds for every state at one width (under the explicit formula; for ζ, with no hypothesis).
-/

open Topimatic Filter Topology

noncomputable section

namespace Topimatic.ClosureK

variable {ι : Type*}

/-- **The closure form for every `m ≥ 2`.** -/
theorem rh_iff_stable_k (Z : Spectrum ι) {m : ℕ} (hm : 2 ≤ m) :
    RiemannHypothesis ↔
      ∀ S : ℝ, 0 < S → (∀ c, 0 ≤ k Z.γ S c) → ∀ c, 0 ≤ k Z.γ (S / Real.sqrt m) c := by
  have hm0 : (0 : ℝ) < Real.sqrt m := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < m))
  constructor
  · intro h S hS _ c
    exact (implicationIII_iff_RH Z).mpr h _ (div_pos hS hm0) c
  · intro hstep
    refine (AdmissibleWidth.rh_iff_halving_stable Z).mpr fun S hS hpos => ?_
    have h2 : Real.sqrt 2 ≤ Real.sqrt m := Real.sqrt_le_sqrt (by exact_mod_cast hm)
    have hle : S / Real.sqrt m ≤ S / Real.sqrt 2 :=
      div_le_div_of_nonneg_left hS.le (Real.sqrt_pos.mpr (by norm_num)) h2
    exact EmergenceBound.admissible_upset Z (div_pos hS hm0) hle (hstep S hS hpos)

/-- **The gauge of the opens (§ 5.2), for one state.** Positivity iff contraction at every rate. -/
theorem nonneg_iff_contraction_all (Z : Spectrum ι) (hEF : ExplicitFormula Z) {S : ℝ} (hS : 0 < S)
    (cs : Finset ℝ) (a : ℝ → ℝ) :
    0 ≤ Q Z.γ (transl S cs a) ↔ ∀ lam : ℝ, 0 < lam → lam < 1 →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∀ j, PlaceZariskiSite.gaugeMin S cs a (φ (j + 1)) ≤ lam * PlaceZariskiSite.gaugeMin S cs a (φ j) := by
  have H := PlaceZariskiSite.contraction_iff_of_antitone (PlaceZariskiSite.gaugeMin S cs a)
    (PlaceZariskiSite.gaugeMin_antitone S cs a) (PlaceZariskiSite.gaugeMin_nonneg S cs a)
    (PlaceZariskiSite.gaugeMin_tendsto Z hEF hS cs a)
  constructor
  · intro hQ
    exact H.1 (max_eq_left (by linarith))
  · intro h
    exact (PlaceZariskiSite.nonneg_iff_contraction Z hEF hS cs a).mpr
      ⟨1 / 2, by norm_num, by norm_num, h (1 / 2) (by norm_num) (by norm_num)⟩

/-- **RH iff contraction at every rate, for every state at one width.** -/
theorem rh_iff_contraction_all (Z : Spectrum ι) (hEF : ExplicitFormula Z) {S : ℝ} (hS : 0 < S) :
    RiemannHypothesis ↔ ∀ (cs : Finset ℝ) (a : ℝ → ℝ), ∀ lam : ℝ, 0 < lam → lam < 1 →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∀ j, PlaceZariskiSite.gaugeMin S cs a (φ (j + 1)) ≤ lam * PlaceZariskiSite.gaugeMin S cs a (φ j) := by
  constructor
  · intro h cs a
    have hQ : 0 ≤ Q Z.γ (transl S cs a) := by
      rw [(FormBound.form_eq_iff_RH Z S hS).mpr h cs a]
      exact tsum_nonneg fun i => sq_nonneg _
    exact (nonneg_iff_contraction_all Z hEF hS cs a).mp hQ
  · intro h
    exact (PlaceZariskiSite.rh_iff_contraction Z hEF hS).mpr fun cs a =>
      ⟨1 / 2, by norm_num, by norm_num, h cs a (1 / 2) (by norm_num) (by norm_num)⟩

/-- For ζ, with no hypothesis. -/
theorem rh_iff_contraction_all_zeta {S : ℝ} (hS : 0 < S) :
    RiemannHypothesis ↔ ∀ (cs : Finset ℝ) (a : ℝ → ℝ), ∀ lam : ℝ, 0 < lam → lam < 1 →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∀ j, PlaceZariskiSite.gaugeMin S cs a (φ (j + 1)) ≤ lam * PlaceZariskiSite.gaugeMin S cs a (φ j) :=
  rh_iff_contraction_all _ EF8.explicitFormula_zeta hS


/-- **The notches up to ½, with no hypothesis** (at `H = 0`, the Hand closed at every centre). -/
theorem rh_iff_notches_le_half_free (Z : Spectrum ι) (S₀ : ℝ → ℝ) (hS₀ : ∀ c, 0 < S₀ c) :
    RiemannHypothesis ↔ ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 → HandClosedAt Z.γ S₀ 0 δ :=
  HalfNotch.rh_iff_notches_le_half Z S₀ 0 hS₀ (HbelowFree.hbelow_of_nonpos Z le_rfl)

end Topimatic.ClosureK

