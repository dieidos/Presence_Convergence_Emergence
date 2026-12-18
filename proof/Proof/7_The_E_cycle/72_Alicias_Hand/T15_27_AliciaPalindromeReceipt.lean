/- Topimatics T15. The receiving Main checks the archived choice of cut.
The spectral interpretation uses the two explicit analytic count obligations.
Principal attachment: T15; location: Proof. -/
import Proof.«6_The_C_cycle».«61_Alicias_classes».T08_11_Blessing
import Lean.Data.Json

namespace Topimatic.AliciaPalindromeReceipt
open Lean MirrorTate
local notation "Z" => ZetaSpectrum.spectrum

/-- Public projection of the two archived acts; the extractor verifies the hashes. -/
def expected : Json := Json.mkObj [
  ("function", "zeta"), ("requester", "receiving Hand"),
  ("parent", toJson ["20", "26", "1/8"]), ("budget", toJson 128),
  ("parent_count", toJson 2), ("cut", "height"), ("cut_height", "23"),
  ("lower_count", toJson 1), ("local_index", toJson 0),
  ("sha256_transmitted", "49cf92057cbfc579035e4922cafdd587910a301b6d459c863f459a8d1cdb5dee"),
  ("sha256_replayed", "3d0b143ea589b514b37ceffb6b1ef16613945640622d72f35be3d26aff9f8807")]

def readCounts (raw : String) : Option (ℕ × ℕ) := do
  let obj ← (Json.parse raw).toOption
  guard (obj == expected)
  return (2, 1)

/-- Analytic obligations for the two counts: the named rectangle in spectral
coordinates and the strict cut at height 23 (zero-free boundaries in the contour proof). -/
def CountsOnRectangle (C : Finset ZetaSpectrum.Idx) (parent lower : ℕ) : Prop :=
  (∀ i, i ∈ C ↔ 20 < (ZetaSpectrum.spectrum.γ i).re ∧ (ZetaSpectrum.spectrum.γ i).re < 26 ∧
    |(ZetaSpectrum.spectrum.γ i).im| < 1/8) ∧
  C.card = parent ∧ (C.filter (fun i => (ZetaSpectrum.spectrum.γ i).re < 23)).card = lower

/-- Slot zero in the lower half designates its unique occurrence. -/
theorem checked_cut {raw : String} {C : Finset ZetaSpectrum.Idx} {n m : ℕ}
    (accepted : readCounts raw = some (n, m)) (bridge : CountsOnRectangle C n m) :
    TopimaticsClosure.Blessed (mirrorInv Z) C ∧
    ∃! i : ZetaSpectrum.Idx, i ∈ C ∧ (ZetaSpectrum.spectrum.γ i).re < 23 := by
  have counts : n = 2 ∧ m = 1 := by
    unfold readCounts at accepted
    cases h : (Json.parse raw).toOption with
    | none => simp [h] at accepted
    | some obj =>
      by_cases he : (obj == expected) = true <;> simp_all [guard]
  obtain ⟨rfl, rfl⟩ := counts
  obtain ⟨cell, parent, lower⟩ := bridge
  have stable : TopimaticsClosure.Stable (mirrorInv Z) C := by
    intro i hi
    apply (cell _).mpr
    simpa [mirrorInv_spec] using (cell i).mp hi
  have mark := AliciaBlessingAudit.mark_of_singleton_height_cut C stable 23 (by simpa using lower)
  refine ⟨(AliciaBlessingAudit.zeta_two_topimatics C stable parent).mp mark, ?_⟩
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp lower
  refine ⟨a, Finset.mem_filter.mp (ha ▸ Finset.mem_singleton_self a), ?_⟩
  intro j hj
  have mem : j ∈ C.filter (fun k => (ZetaSpectrum.spectrum.γ k).re < 23) := Finset.mem_filter.mpr hj
  rwa [ha, Finset.mem_singleton] at mem


/-- All occurrences of ζ in the open parent of this verification rectangle, with multiplicity. -/
noncomputable def parentCell : Finset ZetaSpectrum.Idx :=
  (RHIntegration.heightBlock Z 26).filter (fun i =>
    20 < (ZetaSpectrum.gam i).re ∧ (ZetaSpectrum.gam i).re < 26 ∧
    |(ZetaSpectrum.gam i).im| < 1/8)

theorem mem_parentCell (i : ZetaSpectrum.Idx) :
    i ∈ parentCell ↔ 20 < (ZetaSpectrum.gam i).re ∧ (ZetaSpectrum.gam i).re < 26 ∧
      |(ZetaSpectrum.gam i).im| < 1/8 := by
  rw [parentCell, Finset.mem_filter]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  rw [RHIntegration.mem_heightBlock]
  change |(ZetaSpectrum.gam i).re| ≤ (26 : ℝ)
  rw [abs_of_pos (lt_trans (by norm_num : (0 : ℝ) < 20) h.1)]
  exact h.2.1.le

/-- On the canonical set of indices only the two analytic counts remain. -/
theorem checked_parent_cut {raw : String} {n m : ℕ}
    (accepted : readCounts raw = some (n, m))
    (parent_count : parentCell.card = n)
    (lower_count : (parentCell.filter (fun i => (ZetaSpectrum.gam i).re < 23)).card = m) :
    TopimaticsClosure.Blessed (mirrorInv Z) parentCell ∧
    ∃! i : ZetaSpectrum.Idx, i ∈ parentCell ∧ (ZetaSpectrum.gam i).re < 23 :=
  checked_cut accepted ⟨mem_parentCell, parent_count, lower_count⟩

end Topimatic.AliciaPalindromeReceipt
