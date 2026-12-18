/- Second Hand (cycle C, reception) and third Hand (cycle E, resumption); vertex served: T8
(classes), read on the site of places of T7.
Principal attachment: T8; location: Proof.
The sheaf of places, for an arbitrary placement. Take a finite block `E`, a map `σ` on its
index type (the mirror), and any placement `φ` of the occurrences on the space of places.
The sections over an open `U` are the readings, with values in `ZMod 2`, of the fixed
occurrences of `E` placed in `U`; restriction forgets the occurrences placed outside.
This presheaf is a sheaf for the site of places `PlaceZariskiSite.placeZariskiSite`: sections that agree
on the overlaps of an open cover glue into a unique section on the union.
The placement is a parameter. No canonical placement of a zero on a prime is claimed: the
statement holds for every placement, and says nothing in favour of any of them. The file
`T08_17_PlaceSheafHands.lean` identifies these sections with Alicia's classes and the restriction
with the transmission from hand to hand.
It is not an equivalence to the Riemann hypothesis.
Imported by Part 008; not a step of the path. -/
import Proof.«7_The_E_cycle».«71_Presence».T13_01_PlaceValuation
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import Mathlib.Topology.Sheaves.Sheaf

open CategoryTheory TopologicalSpace Opposite TopCat

namespace Topimatic.PlaceSheaf

/-- The space of places as an object of the category of topological spaces. -/
abbrev Places : TopCat := TopCat.of PlaceZariskiSite.PlaceSpace

variable {ι : Type} (E : Finset ι) (σ : ι → ι) (φ : ι → Places)

/-- The fixed occurrences of the block that the placement puts in the open `U`. -/
def Placed (U : Opens Places) : Type := {i : ι // i ∈ E ∧ σ i = i ∧ φ i ∈ U}

/-- The presheaf of places of a block and a placement: over `U`, the readings in `ZMod 2`
of the fixed occurrences placed in `U`; restriction to a smaller open keeps the occurrences
placed there. -/
def presheaf : TopCat.Presheaf Type Places where
  obj U := Placed E σ φ U.unop → ZMod 2
  map {_ V} f s := fun i : Placed E σ φ V.unop => s ⟨i.1, i.2.1, i.2.2.1, f.unop.le i.2.2.2⟩
  map_id U := by
    ext s
    rfl
  map_comp {_ _ _} _ _ := rfl

/-- **The sheaf of places.** For every block and every placement, the presheaf of places is
a sheaf: on any family of opens, sections that agree on the overlaps glue into a unique
section on the union. -/
theorem isSheaf : (presheaf E σ φ).IsSheaf :=
  TopCat.Presheaf.isSheaf_of_isSheafUniqueGluing_types _ fun κ U sf hsf => by
    choose index index_spec using fun x : ↑(iSup U) => Opens.mem_iSup.mp x.2
    let s : Placed E σ φ (iSup U) → ZMod 2 := fun i =>
      sf (index ⟨φ i.1, i.2.2.2⟩) ⟨i.1, i.2.1, i.2.2.1, index_spec ⟨φ i.1, i.2.2.2⟩⟩
    refine ⟨s, ?_, ?_⟩
    · intro a
      funext i
      exact congr_fun (hsf (index ⟨φ i.1, _⟩) a)
        ⟨i.1, i.2.1, i.2.2.1, ⟨index_spec ⟨φ i.1, _⟩, i.2.2.2⟩⟩
    · intro t ht
      funext i
      exact congr_fun (ht (index ⟨φ i.1, i.2.2.2⟩))
        ⟨i.1, i.2.1, i.2.2.1, index_spec ⟨φ i.1, i.2.2.2⟩⟩

/-- The same statement for the site of places declared in `Proof/7_The_E_cycle/71_Presence/T13_01_PlaceValuation`. -/
theorem isSheaf_placeZariskiSite :
    CategoryTheory.Presheaf.IsSheaf PlaceZariskiSite.placeZariskiSite (presheaf E σ φ) :=
  isSheaf E σ φ


open Classical in
/-- The section named by an occurrence: it reads 1 on that occurrence and 0 elsewhere. -/
noncomputable def named (i : ι) (U : Opens Places) : (presheaf E σ φ).obj (op U) :=
  fun j : Placed E σ φ U => if j.1 = i then 1 else 0


end Topimatic.PlaceSheaf

