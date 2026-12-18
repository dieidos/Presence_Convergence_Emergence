/- Principal attachment: T15; location: Proof.
Used by the 33 anchors: none; support of T15, imported by its link T15_24_Link (not a proved step of the path). -/
import Proof.«1_Framework».T01_11_EightForms
import Proof.«5_The_P_cycle».«52_Certified_window».T05_02_PublishedInstances
import Proof.«6_The_C_cycle».«61_Alicias_classes».T08_03_Orbits

/-!
# HbelowFree: `eight_forms`, `chain`, `hand_corollary` without the free `hbelow`

`EightForms.eight_forms`, `HandChain.chain`, `hand_corollary` and `rh_of_hand` take
`hbelow : ∀ i, |Re γ i| < H → Im γ i = 0`. Two ways to discharge it.

1. **`H ≤ 0`.** `|Re γ i| < H` is false, so `hbelow` holds vacuously. The statements hold with no
   hypothesis. The price is in form (iii): `HandClosedAt Z.γ S₀ H δ` quantifies over `H ≤ |c|`,
   that is, over every centre `c : ℝ`. The Hand is then closed on the whole line, not only above
   the verified height. The `_free` statements fix `H = 0`; the `_nonpos` ones take any `H ≤ 0`.
2. **The verified height** `Published.H = 3 000 175 332 800`. `hbelow` follows from
   `PlattTrudgian Z Published.H` (strict `<` from `≤`). The Hand is closed for `|c| ≥ Published.H`,
   as in the paper; `PlattTrudgian` is the only hypothesis.

No `sorry`, no `axiom`.
-/

open Topimatic Topimatic.RigidityFull Filter Topology

noncomputable section

namespace Topimatic.HbelowFree

variable {ι : Type*}

/-- For `H ≤ 0`, `hbelow` holds vacuously. -/
lemma hbelow_of_nonpos (Z : Spectrum ι) {H : ℝ} (hH : H ≤ 0) :
    ∀ i, |(Z.γ i).re| < H → (Z.γ i).im = 0 :=
  fun _ h => absurd (lt_of_lt_of_le h hH) (not_lt.mpr (abs_nonneg _))

/-- `PlattTrudgian` at `H` gives `hbelow` at `H`. -/
lemma hbelow_of_plattTrudgian (Z : Spectrum ι) {H : ℝ} (hPT : PlattTrudgian Z H) :
    ∀ i, |(Z.γ i).re| < H → (Z.γ i).im = 0 :=
  fun i h => hPT.real i h.le

/-! ## 1. `H ≤ 0`: no hypothesis; the Hand closed at every centre -/

/-- `hand_corollary` for `H ≤ 0`. -/
theorem hand_corollary_nonpos (Z : Spectrum ι) (S₀ : ℝ → ℝ) (H : ℝ) (hS₀ : ∀ c, 0 < S₀ c)
    (hH : H ≤ 0) :
    RiemannHypothesis ↔ ∀ δ : ℝ, 0 < δ → HandClosedAt Z.γ S₀ H δ :=
  hand_corollary Z S₀ H hS₀ (hbelow_of_nonpos Z hH)

/-- **`hand_corollary` without hypothesis** (`H = 0`: the Hand closed at every centre). -/
theorem hand_corollary_free (Z : Spectrum ι) (S₀ : ℝ → ℝ) (hS₀ : ∀ c, 0 < S₀ c) :
    RiemannHypothesis ↔ ∀ δ : ℝ, 0 < δ → HandClosedAt Z.γ S₀ 0 δ :=
  hand_corollary_nonpos Z S₀ 0 hS₀ le_rfl

open Classical in
/-- `HandChain.chain` for `H ≤ 0`. -/
theorem chain_nonpos (Z : Spectrum ι) (S₀ : ℝ → ℝ) (H : ℝ) (hS₀ : ∀ c, 0 < S₀ c) (hH : H ≤ 0) :
    (RiemannHypothesis ↔ Pure Z.γ) ∧
    (RiemannHypothesis ↔ HandChain.NoVoid Z.γ) ∧
    (RiemannHypothesis ↔ ∀ (F : Finset ι) (hF : ∀ i ∈ F, MirrorTate.mirrorInv Z i ∈ F),
        Nat.card (MirrorTate.H0 (MirrorTate.mirOn Z F hF)) = 2 ^ Nat.card F) ∧
    (RiemannHypothesis ↔ ∀ δ : ℝ, 0 < δ → HandClosedAt Z.γ S₀ H δ) ∧
    (HandClosedAt Z.γ S₀ H (1 / 2) →
      (RiemannHypothesis ↔ ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → HandClosedAt Z.γ S₀ H δ)) ∧
    (∀ S : ℝ, 0 < S →
      (RiemannHypothesis ↔ ∀ (cs : Finset ℝ) (a : ℝ → ℝ), 0 ≤ Q Z.γ (transl S cs a))) :=
  HandChain.chain Z S₀ H hS₀ (hbelow_of_nonpos Z hH)

open Classical in
/-- **`HandChain.chain` without hypothesis** (`H = 0`). -/
theorem chain_free (Z : Spectrum ι) (S₀ : ℝ → ℝ) (hS₀ : ∀ c, 0 < S₀ c) :
    (RiemannHypothesis ↔ Pure Z.γ) ∧
    (RiemannHypothesis ↔ HandChain.NoVoid Z.γ) ∧
    (RiemannHypothesis ↔ ∀ (F : Finset ι) (hF : ∀ i ∈ F, MirrorTate.mirrorInv Z i ∈ F),
        Nat.card (MirrorTate.H0 (MirrorTate.mirOn Z F hF)) = 2 ^ Nat.card F) ∧
    (RiemannHypothesis ↔ ∀ δ : ℝ, 0 < δ → HandClosedAt Z.γ S₀ 0 δ) ∧
    (HandClosedAt Z.γ S₀ 0 (1 / 2) →
      (RiemannHypothesis ↔ ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → HandClosedAt Z.γ S₀ 0 δ)) ∧
    (∀ S : ℝ, 0 < S →
      (RiemannHypothesis ↔ ∀ (cs : Finset ℝ) (a : ℝ → ℝ), 0 ≤ Q Z.γ (transl S cs a))) :=
  chain_nonpos Z S₀ 0 hS₀ le_rfl

/-- `rh_of_hand` for `H ≤ 0`. -/
theorem rh_of_hand_nonpos (Z : Spectrum ι) (S₀ : ℝ → ℝ) (H : ℝ) (hS₀ : ∀ c, 0 < S₀ c) (hH : H ≤ 0)
    (hP : ∀ δ : ℝ, 0 < δ → HandClosedAt Z.γ S₀ H δ) : RiemannHypothesis :=
  rh_of_hand Z S₀ H hS₀ (hbelow_of_nonpos Z hH) hP

/-- **`rh_of_hand` without hypothesis** (`H = 0`: the Hand closed at every centre). -/
theorem rh_of_hand_free (Z : Spectrum ι) (S₀ : ℝ → ℝ) (hS₀ : ∀ c, 0 < S₀ c)
    (hP : ∀ δ : ℝ, 0 < δ → HandClosedAt Z.γ S₀ 0 δ) : RiemannHypothesis :=
  rh_of_hand_nonpos Z S₀ 0 hS₀ le_rfl hP



open Classical in
/-- `EightForms.eight_forms` for `H ≤ 0`. -/
theorem eight_forms_nonpos (Z : Spectrum ι) (S₀ : ℝ → ℝ) (H : ℝ) (hS₀ : ∀ c, 0 < S₀ c)
    (hH : H ≤ 0) (S : ℝ) (hS : 0 < S) :
    ((RiemannHypothesis ↔ HandChain.NoVoid Z.γ) ∧
      (RiemannHypothesis ↔ ∀ (F : Finset ι) (hF : ∀ i ∈ F, MirrorTate.mirrorInv Z i ∈ F),
        Nat.card (MirrorTate.H0 (MirrorTate.mirOn Z F hF)) = 2 ^ Nat.card F)) ∧
    (RiemannHypothesis ↔ ∀ δ : ℝ, 0 < δ → HandClosedAt Z.γ S₀ H δ) ∧
    ((RiemannHypothesis ↔ ∀ (cs : Finset ℝ) (a : ℝ → ℝ), 0 ≤ Q Z.γ (transl S cs a)) ∧
      (RiemannHypothesis ↔ ∀ (cs : Finset ℝ) (a : ℝ → ℝ), 0 ≤ MirrorPrimes.primeSmoothedDensity S cs a) ∧
      (RiemannHypothesis ↔ ∀ (cs : Finset ℝ) (a : ℝ → ℝ), (∃ c ∈ cs, a c ≠ 0) →
        0 < MirrorPrimes.primeSmoothedDensity S cs a) ∧
      ((RiemannHypothesis ↔ ∀ (cs : Finset ℝ) (a : ℝ → ℝ),
          Tendsto (fun N => PlaceZariskiSite.gaugeOn S cs a (PlaceZariskiSite.sieveOpen N)) atTop (𝓝 0)) ∧
        (RiemannHypothesis ↔ ∀ (cs : Finset ℝ) (a : ℝ → ℝ),
          Tendsto (PlaceZariskiSite.gaugeMin S cs a) atTop (𝓝 0)) ∧
        (RiemannHypothesis ↔ ∀ (cs : Finset ℝ) (a : ℝ → ℝ), ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧
          ∃ φ : ℕ → ℕ, StrictMono φ ∧
            ∀ k, PlaceZariskiSite.gaugeMin S cs a (φ (k + 1)) ≤ lam * PlaceZariskiSite.gaugeMin S cs a (φ k)))) ∧
    (RiemannHypothesis ↔ ∀ (cs : Finset ℝ) (a : ℝ → ℝ),
      Q Z.γ (transl S cs a) = ∑' i, ‖transl S cs a (Z.γ i)‖ ^ 2) :=
  EightForms.eight_forms Z S₀ H hS₀ (hbelow_of_nonpos Z hH) S hS

open Classical in
/-- **The eight forms without hypothesis** (`H = 0`: form (iii) is the Hand closed at every centre). -/
theorem eight_forms_free (Z : Spectrum ι) (S₀ : ℝ → ℝ) (hS₀ : ∀ c, 0 < S₀ c) (S : ℝ) (hS : 0 < S) :
    ((RiemannHypothesis ↔ HandChain.NoVoid Z.γ) ∧
      (RiemannHypothesis ↔ ∀ (F : Finset ι) (hF : ∀ i ∈ F, MirrorTate.mirrorInv Z i ∈ F),
        Nat.card (MirrorTate.H0 (MirrorTate.mirOn Z F hF)) = 2 ^ Nat.card F)) ∧
    (RiemannHypothesis ↔ ∀ δ : ℝ, 0 < δ → HandClosedAt Z.γ S₀ 0 δ) ∧
    ((RiemannHypothesis ↔ ∀ (cs : Finset ℝ) (a : ℝ → ℝ), 0 ≤ Q Z.γ (transl S cs a)) ∧
      (RiemannHypothesis ↔ ∀ (cs : Finset ℝ) (a : ℝ → ℝ), 0 ≤ MirrorPrimes.primeSmoothedDensity S cs a) ∧
      (RiemannHypothesis ↔ ∀ (cs : Finset ℝ) (a : ℝ → ℝ), (∃ c ∈ cs, a c ≠ 0) →
        0 < MirrorPrimes.primeSmoothedDensity S cs a) ∧
      ((RiemannHypothesis ↔ ∀ (cs : Finset ℝ) (a : ℝ → ℝ),
          Tendsto (fun N => PlaceZariskiSite.gaugeOn S cs a (PlaceZariskiSite.sieveOpen N)) atTop (𝓝 0)) ∧
        (RiemannHypothesis ↔ ∀ (cs : Finset ℝ) (a : ℝ → ℝ),
          Tendsto (PlaceZariskiSite.gaugeMin S cs a) atTop (𝓝 0)) ∧
        (RiemannHypothesis ↔ ∀ (cs : Finset ℝ) (a : ℝ → ℝ), ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧
          ∃ φ : ℕ → ℕ, StrictMono φ ∧
            ∀ k, PlaceZariskiSite.gaugeMin S cs a (φ (k + 1)) ≤ lam * PlaceZariskiSite.gaugeMin S cs a (φ k)))) ∧
    (RiemannHypothesis ↔ ∀ (cs : Finset ℝ) (a : ℝ → ℝ),
      Q Z.γ (transl S cs a) = ∑' i, ‖transl S cs a (Z.γ i)‖ ^ 2) :=
  eight_forms_nonpos Z S₀ 0 hS₀ le_rfl S hS

/-! ## 2. The verified height: `PlattTrudgian` the only hypothesis -/

/-- **`hand_corollary` at the verified height**, `PlattTrudgian Z Published.H` the only hypothesis. -/
theorem hand_corollary_verified (Z : Spectrum ι) (S₀ : ℝ → ℝ) (hS₀ : ∀ c, 0 < S₀ c)
    (hPT : PlattTrudgian Z Published.H) :
    RiemannHypothesis ↔ ∀ δ : ℝ, 0 < δ → HandClosedAt Z.γ S₀ Published.H δ :=
  hand_corollary Z S₀ Published.H hS₀ (hbelow_of_plattTrudgian Z hPT)

open Classical in
/-- **`HandChain.chain` at the verified height**, `PlattTrudgian Z Published.H` the only hypothesis. -/
theorem chain_verified (Z : Spectrum ι) (S₀ : ℝ → ℝ) (hS₀ : ∀ c, 0 < S₀ c)
    (hPT : PlattTrudgian Z Published.H) :
    (RiemannHypothesis ↔ Pure Z.γ) ∧
    (RiemannHypothesis ↔ HandChain.NoVoid Z.γ) ∧
    (RiemannHypothesis ↔ ∀ (F : Finset ι) (hF : ∀ i ∈ F, MirrorTate.mirrorInv Z i ∈ F),
        Nat.card (MirrorTate.H0 (MirrorTate.mirOn Z F hF)) = 2 ^ Nat.card F) ∧
    (RiemannHypothesis ↔ ∀ δ : ℝ, 0 < δ → HandClosedAt Z.γ S₀ Published.H δ) ∧
    (HandClosedAt Z.γ S₀ Published.H (1 / 2) →
      (RiemannHypothesis ↔ ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → HandClosedAt Z.γ S₀ Published.H δ)) ∧
    (∀ S : ℝ, 0 < S →
      (RiemannHypothesis ↔ ∀ (cs : Finset ℝ) (a : ℝ → ℝ), 0 ≤ Q Z.γ (transl S cs a))) :=
  HandChain.chain Z S₀ Published.H hS₀ (hbelow_of_plattTrudgian Z hPT)

/-- **`rh_of_hand` at the verified height**. -/
theorem rh_of_hand_verified (Z : Spectrum ι) (S₀ : ℝ → ℝ) (hS₀ : ∀ c, 0 < S₀ c)
    (hPT : PlattTrudgian Z Published.H)
    (hP : ∀ δ : ℝ, 0 < δ → HandClosedAt Z.γ S₀ Published.H δ) : RiemannHypothesis :=
  rh_of_hand Z S₀ Published.H hS₀ (hbelow_of_plattTrudgian Z hPT) hP


open Classical in
/-- **The eight forms at the verified height**, `PlattTrudgian Z Published.H` the only hypothesis. -/
theorem eight_forms_verified (Z : Spectrum ι) (S₀ : ℝ → ℝ) (hS₀ : ∀ c, 0 < S₀ c)
    (hPT : PlattTrudgian Z Published.H) (S : ℝ) (hS : 0 < S) :
    ((RiemannHypothesis ↔ HandChain.NoVoid Z.γ) ∧
      (RiemannHypothesis ↔ ∀ (F : Finset ι) (hF : ∀ i ∈ F, MirrorTate.mirrorInv Z i ∈ F),
        Nat.card (MirrorTate.H0 (MirrorTate.mirOn Z F hF)) = 2 ^ Nat.card F)) ∧
    (RiemannHypothesis ↔ ∀ δ : ℝ, 0 < δ → HandClosedAt Z.γ S₀ Published.H δ) ∧
    ((RiemannHypothesis ↔ ∀ (cs : Finset ℝ) (a : ℝ → ℝ), 0 ≤ Q Z.γ (transl S cs a)) ∧
      (RiemannHypothesis ↔ ∀ (cs : Finset ℝ) (a : ℝ → ℝ), 0 ≤ MirrorPrimes.primeSmoothedDensity S cs a) ∧
      (RiemannHypothesis ↔ ∀ (cs : Finset ℝ) (a : ℝ → ℝ), (∃ c ∈ cs, a c ≠ 0) →
        0 < MirrorPrimes.primeSmoothedDensity S cs a) ∧
      ((RiemannHypothesis ↔ ∀ (cs : Finset ℝ) (a : ℝ → ℝ),
          Tendsto (fun N => PlaceZariskiSite.gaugeOn S cs a (PlaceZariskiSite.sieveOpen N)) atTop (𝓝 0)) ∧
        (RiemannHypothesis ↔ ∀ (cs : Finset ℝ) (a : ℝ → ℝ),
          Tendsto (PlaceZariskiSite.gaugeMin S cs a) atTop (𝓝 0)) ∧
        (RiemannHypothesis ↔ ∀ (cs : Finset ℝ) (a : ℝ → ℝ), ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧
          ∃ φ : ℕ → ℕ, StrictMono φ ∧
            ∀ k, PlaceZariskiSite.gaugeMin S cs a (φ (k + 1)) ≤ lam * PlaceZariskiSite.gaugeMin S cs a (φ k)))) ∧
    (RiemannHypothesis ↔ ∀ (cs : Finset ℝ) (a : ℝ → ℝ),
      Q Z.γ (transl S cs a) = ∑' i, ‖transl S cs a (Z.γ i)‖ ^ 2) :=
  EightForms.eight_forms Z S₀ Published.H hS₀ (hbelow_of_plattTrudgian Z hPT) S hS

/-! ## 3. The notch ½ is not needed

`HandChain.chain` (clause 5) and `HalfNotch.rh_iff_below_half` assume `HandClosedAt Z.γ S₀ H (1 / 2)`.
`HandChain.empty_palm_all` gives it only above `HalfNotchBound.Hhalf 1` (`≤ 10¹⁸`, `HeightOne.Hhalf_one_le`),
neither at `H = 0` nor at `Published.H`. The assumption is redundant: closed at every notch `δ < ½`,
the Hand is closed at `¼`, hence at every notch `δ ≥ ¼` (`HalfNotch.handClosed_mono`). -/

/-- **RH lives below ½, without the notch ½.** -/
theorem rh_iff_below_half' (Z : Spectrum ι) (S₀ : ℝ → ℝ) (H : ℝ) (hS₀ : ∀ c, 0 < S₀ c)
    (hbelow : ∀ i, |(Z.γ i).re| < H → (Z.γ i).im = 0) :
    RiemannHypothesis ↔ ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → HandClosedAt Z.γ S₀ H δ := by
  rw [hand_corollary Z S₀ H hS₀ hbelow]
  refine ⟨fun h δ hδ _ => h δ hδ, fun h δ hδ => ?_⟩
  rcases lt_or_ge δ (1 / 2) with hlt | hge
  · exact h δ hδ hlt
  · exact HalfNotch.handClosed_mono Z.γ (fun c => (hS₀ c).le) H (by linarith)
      (h (1 / 4) (by norm_num) (by norm_num))

/-- **Without hypothesis** (`H = 0`: every centre). -/
theorem rh_iff_below_half_free (Z : Spectrum ι) (S₀ : ℝ → ℝ) (hS₀ : ∀ c, 0 < S₀ c) :
    RiemannHypothesis ↔ ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → HandClosedAt Z.γ S₀ 0 δ :=
  rh_iff_below_half' Z S₀ 0 hS₀ (hbelow_of_nonpos Z le_rfl)


end Topimatic.HbelowFree

