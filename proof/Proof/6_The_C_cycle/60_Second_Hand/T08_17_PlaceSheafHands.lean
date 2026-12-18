/- Second Hand (cycle C, reception) and third Hand (cycle E, resumption); vertex served: T8.
Principal attachment: T8; location: Proof.
The sheaf of places is the sheaf of Alicia's classes. For a mirror-stable block `E` of
occurrences of ζ and any placement `φ` invariant under the mirror, attach to each open `U`
the block of the occurrences placed in `U`. It is stable, and it grows with `U`. Then:
* a class of that block reads as a section of the sheaf of places over `U`, bijectively;
* the transmission from the block of `V` to the block of a smaller open `U`
  (`AliciaHandTransfer.transmit`) is the restriction of sections;
* the named class of an occurrence reads as its named section.
So the classes form a sheaf on the site of places, whose restriction is the transmission
from hand to hand. The obstacle of `transmit` (it composes only on occurrences present in
the intermediate block) does not arise here, because the blocks are nested like the opens.
The placement is a parameter; no canonical placement is claimed.
It is not an equivalence to the Riemann hypothesis.
Imported by Part 008; not a step of the path. -/
import Proof.«6_The_C_cycle».«60_Second_Hand».T08_16_PlaceSheaf
import Proof.«6_The_C_cycle».«61_Alicias_classes».T08_09_HandTransfer

open CategoryTheory TopologicalSpace Opposite TopCat Classical

noncomputable section

namespace Topimatic.PlaceSheaf
open MirrorTate TopimaticsClosure AliciaHeart

private abbrev Z := ZetaSpectrum.spectrum
local notation "σζ" => mirrorInv ZetaSpectrum.spectrum

variable (E : Finset ZetaSpectrum.Idx) (φ : ZetaSpectrum.Idx → Places)

/-- The block attached to an open: the occurrences of `E` placed in it. -/
def block (U : Opens Places) : Finset ZetaSpectrum.Idx := E.filter (fun i => φ i ∈ U)

theorem mem_block (U : Opens Places) (i : ZetaSpectrum.Idx) :
    i ∈ block E φ U ↔ i ∈ E ∧ φ i ∈ U := Finset.mem_filter

/-- A placement invariant under the mirror attaches a stable block to every open. -/
theorem block_stable (hE : Stable σζ E) (hφ : ∀ i, φ (σζ i) = φ i) (U : Opens Places) :
    Stable σζ (block E φ U) := by
  intro i hi
  obtain ⟨mem, inU⟩ := (mem_block E φ U i).mp hi
  exact (mem_block E φ U _).mpr ⟨hE i mem, by rw [hφ]; exact inU⟩

/-- The blocks are nested like the opens. -/
theorem block_mono {U V : Opens Places} (h : U ≤ V) : block E φ U ⊆ block E φ V := by
  intro i hi
  obtain ⟨mem, inU⟩ := (mem_block E φ U i).mp hi
  exact (mem_block E φ V i).mpr ⟨mem, h inU⟩

variable (hE : Stable σζ E) (hφ : ∀ i, φ (σζ i) = φ i)

/-- A class of the block of `U`, read as a section of the sheaf of places over `U`. -/
def toSection (U : Opens Places)
    (c : H0 (mirOn Z (block E φ U) (block_stable E φ hE hφ U))) :
    (presheaf E σζ φ).obj (op U) :=
  fun i : Placed E σζ φ U =>
    tate_H0_equiv (mirOn Z (block E φ U) (block_stable E φ hE hφ U)) (mirOn_inv Z _ _) c
      ⟨⟨i.1, (mem_block E φ U i.1).mpr ⟨i.2.1, i.2.2.2⟩⟩, Subtype.ext i.2.2.1⟩

/-- **The transmission from hand to hand is the restriction of the sheaf of places.** -/
theorem transmit_eq_restriction {U V : Opens Places} (h : U ≤ V)
    (c : H0 (mirOn Z (block E φ V) (block_stable E φ hE hφ V))) :
    toSection E φ hE hφ U
        (AliciaHandTransfer.transmit (block E φ V) (block E φ U)
          (block_stable E φ hE hφ V) (block_stable E φ hE hφ U) c)
      = (presheaf E σζ φ).map (homOfLE h).op (toSection E φ hE hφ V c) := by
  funext i
  have inV : i.1 ∈ block E φ V :=
    block_mono E φ h ((mem_block E φ U i.1).mpr ⟨i.2.1, i.2.2.2⟩)
  unfold toSection AliciaHandTransfer.transmit
  simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, AddEquiv.apply_symm_apply]
  change (if hj : i.1 ∈ block E φ V then _ else 0) = _
  rw [dif_pos inV]
  rfl

/-- **Classes and sections correspond bijectively.** -/
theorem toSection_bijective (U : Opens Places) :
    Function.Bijective (toSection E φ hE hφ U) := by
  constructor
  · intro c c' same
    apply (tate_H0_equiv (mirOn Z (block E φ U) (block_stable E φ hE hφ U))
      (mirOn_inv Z _ _)).injective
    funext k
    exact congrFun same
      ⟨k.1.1, ((mem_block E φ U k.1.1).mp k.1.2).1, congrArg Subtype.val k.2,
        ((mem_block E φ U k.1.1).mp k.1.2).2⟩
  · intro s
    refine ⟨(tate_H0_equiv (mirOn Z (block E φ U) (block_stable E φ hE hφ U))
      (mirOn_inv Z _ _)).symm (fun k => s ⟨k.1.1, ((mem_block E φ U k.1.1).mp k.1.2).1,
        congrArg Subtype.val k.2, ((mem_block E φ U k.1.1).mp k.1.2).2⟩), ?_⟩
    funext i
    unfold toSection
    rw [AddEquiv.apply_symm_apply]
    rfl

/-- **The named class of an occurrence reads as its named section.** -/
theorem toSection_namedClass (U : Opens Places) (i : ZetaSpectrum.Idx)
    (hi : i ∈ block E φ U) :
    toSection E φ hE hφ U
        (AliciaHandTransfer.namedClass (block E φ U) (block_stable E φ hE hφ U) ⟨i, hi⟩)
      = named E σζ φ i U := by
  funext j
  unfold toSection named
  change red _ (mandOrbitRepresentative _ (mirOn_inv Z _ _) ⟨i, hi⟩) _ = _
  rw [mandOrbit_coordinate]
  by_cases e : j.1 = i
  · rw [if_pos (Subtype.ext e), if_pos e]
  · rw [if_neg (fun q => e (congrArg Subtype.val q)), if_neg e]

end Topimatic.PlaceSheaf

