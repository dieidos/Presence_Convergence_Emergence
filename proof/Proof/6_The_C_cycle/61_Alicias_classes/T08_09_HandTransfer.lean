/- Principal attachment: T8; location: Proof.
Used by the 33 anchors: none; support of T8, imported by its link T08_12_Link (not a proved step of the path).
Transmission of occurrence classes between mirror-stable blocks. Full names in `Topimatic.AliciaHandTransfer` unchanged. -/
import Proof.«8_AF».AF_17_Topimatics
import Proof.«6_The_C_cycle».«61_Alicias_classes».T08_04_Occurrences
import Proof.«8_AF».AF_01_UniversalClosure

/-! Transmission of occurrence classes between mirror-stable blocks. -/
noncomputable section
open Classical Topimatic Topimatic.MirrorTate Topimatic.AliciaHeart
namespace Topimatic.AliciaHandTransfer
abbrev Z := ZetaSpectrum.spectrum
variable (F D : Finset ZetaSpectrum.Idx)
variable (f : TopimaticsClosure.Stable (mirrorInv Z) F) (d : TopimaticsClosure.Stable (mirrorInv Z) D)
abbrev Source := mirOn Z F f
abbrev Target := mirOn Z D d
def commonCoordinates : ({j : F // Source F f j = j} → ZMod 2) →+
    ({j : D // Target D d j = j} → ZMod 2) where
  toFun u j := if hj : j.val.val ∈ F then
    u ⟨⟨j.val.val,hj⟩,Subtype.ext (congrArg (fun z : D => z.val) j.property)⟩ else 0
  map_zero' := by funext j; dsimp; split <;> rfl
  map_add' u v := by funext j; dsimp; split <;> simp

def transmit : H0 (Source F f) →+ H0 (Target D d) :=
  (tate_H0_equiv (Target D d) (mirOn_inv Z D d)).symm.toAddMonoidHom.comp
  ((commonCoordinates F D f d).comp (tate_H0_equiv (Source F f) (mirOn_inv Z F f)).toAddMonoidHom)

abbrev namedClass (i : F) : H0 (Source F f) :=
  QuotientAddGroup.mk (mandOrbitRepresentative (Source F f) (mirOn_inv Z F f) i)

theorem transmit_namedClass (i : ZetaSpectrum.Idx) (hi : i ∈ F) (hi' : i ∈ D) :
    transmit F D f d (namedClass F f ⟨i,hi⟩) = namedClass D d ⟨i,hi'⟩ := by
  apply (tate_H0_equiv (Target D d) (mirOn_inv Z D d)).injective
  simp only [transmit,AddMonoidHom.comp_apply,
    AddEquiv.coe_toAddMonoidHom,AddEquiv.apply_symm_apply]
  funext j
  change (if hj : j.val.val ∈ F then
    red (Source F f) (mandOrbitRepresentative (Source F f) (mirOn_inv Z F f) ⟨i,hi⟩)
      ⟨⟨j.val.val,hj⟩,Subtype.ext (congrArg (fun z : D => z.val) j.property)⟩ else 0) =
    red (Target D d) (mandOrbitRepresentative (Target D d) (mirOn_inv Z D d) ⟨i,hi'⟩) j
  rw [mandOrbit_coordinate]
  split
  · rw [mandOrbit_coordinate]; simp only [Subtype.ext_iff]
  · rename_i miss
    have ne : j.val ≠ ⟨i,hi'⟩ := by
      intro eq; apply miss; rw [eq]; exact hi
    simp [ne]

/-- A round trip recovers the class of the same externally named occurrence
whenever both stable blocks contain it, including its copy index. -/
theorem round_trip_namedClass (i : ZetaSpectrum.Idx) (hi : i ∈ F) (hi' : i ∈ D) :
    transmit D F d f (transmit F D f d (namedClass F f ⟨i,hi⟩)) =
      namedClass F f ⟨i,hi⟩ := by
  rw [transmit_namedClass F D f d i hi hi', transmit_namedClass D F d f i hi' hi]

theorem transmission_keeps_verdict (i : ZetaSpectrum.Idx) (hi : i ∈ F) (hi' : i ∈ D) :
    transmit F D f d (namedClass F f ⟨i,hi⟩) ≠ 0 ↔ namedClass F f ⟨i,hi⟩ ≠ 0 := by
  rw [transmit_namedClass F D f d i hi hi']
  exact (mandClass_on_zeta_block D d ⟨i,hi'⟩).trans (mandClass_on_zeta_block F f ⟨i,hi⟩).symm

variable (E : Finset ZetaSpectrum.Idx)
variable (e : TopimaticsClosure.Stable (mirrorInv Z) E)

theorem three_hands (i : ZetaSpectrum.Idx) (hF : i ∈ F) (hD : i ∈ D) (hE : i ∈ E) :
    transmit D E d e (transmit F D f d (namedClass F f ⟨i,hF⟩)) =
    transmit F E f e (namedClass F f ⟨i,hF⟩) := by
  rw [transmit_namedClass F D f d i hF hD, transmit_namedClass D E d e i hD hE,
      transmit_namedClass F E f e i hF hE]



/-- A stable singleton fixes its sole occurrence and supplies a nonzero precedent class. -/
theorem namedClass_ne_zero_of_singleton (i : ZetaSpectrum.Idx) (hF : i ∈ F) (one : F.card = 1) :
    namedClass F f ⟨i, hF⟩ ≠ 0 := by
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp one
  have hi := f i hF
  have ij : i = j := Finset.mem_singleton.mp (hj ▸ hF)
  rw [hj, Finset.mem_singleton] at hi
  have fixed := hi.trans ij.symm
  exact (mandClass_on_zeta_block F f _).mpr (by simp [mandDiagonal_eq, fixed])

/-- A contact selected by any rule may be used once its stable block is
counted as a singleton containing the requested occurrence. -/
theorem counted_contact_three_hands (i : ZetaSpectrum.Idx) (hF : i ∈ F)
    (one : F.card = 1) (hD : i ∈ D) (hE : i ∈ E) :
    let c := namedClass F f ⟨i,hF⟩
    transmit D E d e (transmit F D f d c) = transmit F E f e c ∧
      transmit D E d e (transmit F D f d c) ≠ 0 := by
  have nz := namedClass_ne_zero_of_singleton F f i hF one
  have paths := three_hands F D f d E e i hF hD hE
  exact ⟨paths, paths.symm ▸ (transmission_keeps_verdict F E f e i
    hF hE).mpr nz⟩

section Relay

variable (hands : ℕ → Finset ZetaSpectrum.Idx)
variable (stable : ∀ n, TopimaticsClosure.Stable (mirrorInv Z) (hands n))

/-- Each hand transmits its received class to the next stable block. -/
def relay (initial : H0 (Source (hands 0) (stable 0))) :
    (n : ℕ) → H0 (Source (hands n) (stable n))
  | 0 => initial
  | n + 1 => transmit (hands n) (hands (n + 1)) (stable n) (stable (n + 1)) (relay initial n)

variable (i : ZetaSpectrum.Idx)

/-- An occurrence kept through stage n has its own named class at the end of the relay. -/
theorem relay_namedClass (n : ℕ) (present : ∀ k ≤ n, i ∈ hands k) :
    relay hands stable (namedClass (hands 0) (stable 0) ⟨i, present 0 (Nat.zero_le n)⟩) n =
      namedClass (hands n) (stable n) ⟨i, present n le_rfl⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [relay, ih (fun k hk => present k (hk.trans (Nat.le_succ n))),
      transmit_namedClass _ _ _ _ i (present n (Nat.le_succ n)) (present (n + 1) le_rfl)]

/-- The received class is nonzero precisely when the precedent’s named class is nonzero. -/
theorem relay_keeps_verdict (n : ℕ) (present : ∀ k ≤ n, i ∈ hands k) :
    relay hands stable (namedClass (hands 0) (stable 0) ⟨i, present 0 (Nat.zero_le n)⟩) n ≠ 0 ↔
      namedClass (hands 0) (stable 0) ⟨i, present 0 (Nat.zero_le n)⟩ ≠ 0 := by
  rw [relay_namedClass hands stable i n present,
    ← transmit_namedClass (hands 0) (hands n) (stable 0) (stable n) i
      (present 0 (Nat.zero_le n)) (present n le_rfl)]
  exact transmission_keeps_verdict _ _ _ _ i (present 0 (Nat.zero_le n)) (present n le_rfl)


end Relay


end Topimatic.AliciaHandTransfer
