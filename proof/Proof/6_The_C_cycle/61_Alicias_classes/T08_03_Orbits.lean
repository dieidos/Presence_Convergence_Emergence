/- Principal attachment: T8; location: Proof.
Used by the 33 anchors: none; support of T8, imported by its link T08_12_Link (not a proved step of the path). -/
import Proof.«1_Framework».T01_10_Equivalences

/-!
# The mirror in act: the discrete category, one point one volume, the norm on a point

The mirror `σ` (an involution of a finite set `X`; on the zeros, `MirrorTate.mirrorInv`) and the Tate complex
`ℤ^X --(D = 1 − σ)--> ℤ^X --(N = 1 + σ)--> ℤ^X` of `MirrorTate`.

1. **The discrete mirror.** `MirrorDiscrete Z`: the mirror fixes every index. `rh_iff_mirrorDiscrete`:
   RH ⇔ the mirror is discrete.
2. **One point, one volume.** `freeOrbits σ`: the number of free orbits (pairs `{x, σx}`), counted by one
   representative each. `fixed_count`: `|X| = #Fix σ + 2r`. `fixed_full_iff`: `#Fix σ = |X| ⇔ r = 0 ⇔ σ = id`.
   On the true zeros: `zeros_fixed_count`, `zeros_fixed_full_iff`.
3. **The cohomology as a category in act.**
   (a) `norm_fixed_eq_two_smul`: on a fixed zero, `N` is multiplication by `2`; on the one-point model,
   `N = 2 • id ≠ id`: an endomorphism of the point that is not the identity; its cokernel on
   the invariants is `ℤ/2`, the point's contribution to `Ĥ⁰`.
   (b) On a free orbit, the two-point model `σ = not`: `N` is onto the invariants and
   `ker N = im D`; its `Ĥ⁰` and `Ĥ¹` vanish (`free_orbit_H0_trivial`,
   `free_orbit_H1_trivial`). The arrow is absorbed.
   (c) `H0_orbit_decomposition`: `Ĥ⁰ ≃ (ℤ/2)^{Fix σ}`, of order `2^{|X| − 2r}`: each fixed point brings one
   `ℤ/2`, each free orbit nothing. `rh_iff_each_zero_brings_Z2`: RH ⇔ on every finite mirror-stable set of
   zeros there is no free orbit, i.e. every zero brings its `ℤ/2` (`MirrorTate.rh_iff_tate_full`, orbit by
   orbit).

This is the cohomological reading of a category in act, not a category of Mathlib; it restates RH and
proves none of its sides. No `sorry`, no `axiom`.
-/

open Topimatic Topimatic.MirrorTate

noncomputable section

namespace Topimatic.MirrorAct

/-! ## 2. One point, one volume, for an involution -/

section Involution

variable {X : Type*} [Fintype X] [DecidableEq X] (σ : X → X)

/-- The number of free orbits of `σ`: one representative `x` with `rk x < rk (σ x)` per pair. -/
def freeOrbits : ℕ := (Finset.univ.filter (fun x : X => rk x < rk (σ x))).card

/-- **`|X| = #Fix σ + 2r`.** -/
theorem fixed_count (hσ : ∀ x, σ (σ x) = x) :
    Fintype.card X = Fintype.card {x // σ x = x} + 2 * freeOrbits σ := by
  have h1 := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun x : X => σ x = x)
  set B := Finset.univ.filter (fun x : X => ¬ σ x = x) with hB
  have h2 := Finset.card_filter_add_card_filter_not (s := B) (fun x : X => rk x < rk (σ x))
  have hu : B.filter (fun x : X => rk x < rk (σ x)) = Finset.univ.filter (fun x : X => rk x < rk (σ x)) := by
    ext x
    simp only [hB, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨fun e => ?_, h⟩
      rw [e] at h
      exact lt_irrefl _ h
  have hl : (B.filter (fun x : X => ¬ rk x < rk (σ x))).card = freeOrbits σ := by
    unfold freeOrbits
    apply Finset.card_nbij' σ σ
    · intro x hx
      simp only [hB, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      obtain ⟨hne, hlt⟩ := hx
      have hne' : rk x ≠ rk (σ x) := fun e => hne (rk_inj e).symm
      rw [hσ]
      omega
    · intro x hx
      simp only [hB, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      refine ⟨fun e => ?_, ?_⟩
      · rw [hσ] at e
        rw [← e] at hx
        exact lt_irrefl _ hx
      · rw [hσ]; omega
    · intro x _; exact hσ x
    · intro x _; exact hσ x
  have hfix : Fintype.card {x // σ x = x} = (Finset.univ.filter (fun x : X => σ x = x)).card :=
    Fintype.card_subtype _
  rw [hu] at h2
  rw [Finset.card_univ] at h1
  unfold freeOrbits at hl ⊢
  omega

/-- **Every point counts for one exactly when no pair is left**: `#Fix σ = |X| ⇔ r = 0 ⇔ σ = id`. -/
theorem fixed_full_iff (hσ : ∀ x, σ (σ x) = x) :
    (Fintype.card {x // σ x = x} = Fintype.card X ↔ freeOrbits σ = 0) ∧
      (freeOrbits σ = 0 ↔ ∀ x, σ x = x) := by
  have hc := fixed_count σ hσ
  have h2 : freeOrbits σ = 0 ↔ ∀ x, σ x = x := by
    constructor
    · intro h0 x
      by_contra hx
      have hlt : Fintype.card {y // σ y = y} < Fintype.card X := Fintype.card_subtype_lt hx
      omega
    · intro h
      unfold freeOrbits
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x _
      rw [h x]
      exact lt_irrefl _
  exact ⟨⟨fun h => by omega, fun h => by omega⟩, h2⟩

/-! ## 3. The cohomology as a category in act -/

omit [Fintype X] [DecidableEq X] in
/-- **(a) On a fixed point, the norm is multiplication by `2`.** -/
theorem norm_fixed_eq_two_smul {x : X} (hx : σ x = x) (f : X → ℤ) : Nrm σ f x = 2 * f x := by
  rw [Nrm_apply, hx]; ring


/-- **(c) `Ĥ⁰` orbit by orbit**: `Ĥ⁰ ≃ (ℤ/2)^{Fix σ}`, of order `2^{|X| − 2r}`: each fixed point brings one
`ℤ/2`, each free orbit nothing. -/
theorem H0_orbit_decomposition (hσ : ∀ x, σ (σ x) = x) :
    Nonempty (H0 σ ≃+ ({x // σ x = x} → ZMod 2)) ∧
      Nat.card (H0 σ) = 2 ^ (Fintype.card X - 2 * freeOrbits σ) := by
  refine ⟨⟨tate_H0_equiv σ hσ⟩, ?_⟩
  rw [tate_H0_card σ hσ, Nat.card_eq_fintype_card]
  congr 1
  have := fixed_count σ hσ
  omega

end Involution






/-- **(b) A free orbit brings nothing to `Ĥ⁰`.** -/
theorem free_orbit_H0_trivial : Nat.card (H0 (fun b : Bool => !b)) = 1 := by
  rw [tate_H0_card _ (fun b => Bool.not_not b)]
  have : Nat.card {x : Bool // (!x) = x} = 0 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff]
    exact ⟨fun ⟨b, hb⟩ => by cases b <;> simp at hb⟩
  rw [this, pow_zero]

/-- **(b) … nor to `Ĥ¹`.** -/
theorem free_orbit_H1_trivial : Subsingleton (H1 (fun b : Bool => !b)) :=
  tate_H1_trivial _ (fun b => Bool.not_not b)

/-! ## 1 and 2 on the zeros -/

section Zeros

variable {ι : Type*}

/-- The mirror is discrete: it fixes every index. -/
def MirrorDiscrete (Z : Spectrum ι) : Prop := ∀ i, mirrorInv Z i = i

/-- **RH ⇔ the mirror is discrete.** -/
theorem rh_iff_mirrorDiscrete (Z : Spectrum ι) : RiemannHypothesis ↔ MirrorDiscrete Z := by
  constructor
  · intro h i
    exact (mirrorInv_fixed_iff Z i).mpr (pure_of_RH Z h i)
  · intro h
    exact RH_of_pure Z fun i => (mirrorInv_fixed_iff Z i).mp (h i)

open Classical in
/-- **One point, one volume, on the true zeros**: on a finite mirror-stable set `F`, the fixed points
number `|F| − 2r`, `r` the free orbits (pairs). -/
theorem zeros_fixed_count (Z : Spectrum ι) (F : Finset ι) (hF : ∀ i ∈ F, mirrorInv Z i ∈ F) :
    Fintype.card {i : F // mirOn Z F hF i = i} = F.card - 2 * freeOrbits (mirOn Z F hF) := by
  have := fixed_count (mirOn Z F hF) (mirOn_inv Z F hF)
  rw [Fintype.card_coe] at this
  omega

open Classical in
/-- **The fixed points fill `F` ⇔ no pair ⇔ the mirror is discrete on `F` ⇔ every zero of `F` is on the
line.** -/
theorem zeros_fixed_full_iff (Z : Spectrum ι) (F : Finset ι) (hF : ∀ i ∈ F, mirrorInv Z i ∈ F) :
    (Fintype.card {i : F // mirOn Z F hF i = i} = F.card ↔ freeOrbits (mirOn Z F hF) = 0) ∧
      (freeOrbits (mirOn Z F hF) = 0 ↔ ∀ i ∈ F, mirrorInv Z i = i) ∧
      ((∀ i ∈ F, mirrorInv Z i = i) ↔ ∀ i ∈ F, (Z.γ i).im = 0) := by
  obtain ⟨h1, h2⟩ := fixed_full_iff (mirOn Z F hF) (mirOn_inv Z F hF)
  rw [Fintype.card_coe] at h1
  refine ⟨h1, h2.trans ⟨fun h i hi => congrArg Subtype.val (h ⟨i, hi⟩),
    fun h i => Subtype.ext (h i.1 i.2)⟩, ⟨fun h i hi => (mirrorInv_fixed_iff Z i).mp (h i hi),
    fun h i hi => (mirrorInv_fixed_iff Z i).mpr (h i hi)⟩⟩

open Classical in
/-- **(c) RH ⇔ every zero brings its `ℤ/2`**: on every finite mirror-stable set of zeros there is no free
orbit, so that `Ĥ⁰ ≃ (ℤ/2)^F` (`MirrorTate.rh_iff_tate_full`, read orbit by orbit). -/
theorem rh_iff_each_zero_brings_Z2 (Z : Spectrum ι) :
    RiemannHypothesis ↔ ∀ (F : Finset ι) (hF : ∀ i ∈ F, mirrorInv Z i ∈ F),
      freeOrbits (mirOn Z F hF) = 0 := by
  rw [rh_iff_tate_full Z]
  refine forall_congr' fun F => forall_congr' fun hF => ?_
  rw [tate_H0_full_iff _ (mirOn_inv Z F hF), (fixed_full_iff _ (mirOn_inv Z F hF)).2]


end Zeros

end Topimatic.MirrorAct

