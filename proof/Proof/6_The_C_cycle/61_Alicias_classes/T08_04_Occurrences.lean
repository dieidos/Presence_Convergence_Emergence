/- Principal attachment: T8; location: Proof.
Used by the 33 anchors: AF.
Carries the class and the MAND (`AliciaHeart.mandDiagonal`) of a labelled occurrence; reaches AF through `AF_moment_return`. -/
import Proof.«8_AF».AF_01_UniversalClosure
import Proof.«1_Framework».T01_02_ZetaSpectrum
import Proof.«5_The_P_cycle».«53_Returning_readings».T07_02_PrimePositivityCriterion

/-! The MAND and Tate class of a labelled occurrence. Local counts and jets preserve multiplicity. -/
open Classical Topimatic
noncomputable section
namespace Topimatic.AliciaHeart
open MirrorTate

theorem zeta_closure_iff_RH :
    TopimaticsClosure.HeartEqualsHeart (MirrorTate.mirrorInv ZetaSpectrum.spectrum) ↔
      RiemannHypothesis :=
  TopimaticsClosure.heart_eq_heart_iff_RH ZetaSpectrum.spectrum

/-- The MAND return of one labelled occurrence. The inner product with the
Kronecker vector has singleton support even when the whole spectrum is infinite. -/
def mandDiagonal {X : Type*} (σ : X → X) (i : X) : ℝ :=
  ∑' j : X, (if j = i then (1:ℝ) else 0) * (if σ j = i then 1 else 0)

theorem mandDiagonal_eq {X : Type*} (σ : X → X) (i : X) :
    mandDiagonal σ i = if σ i = i then 1 else 0 := by
  unfold mandDiagonal
  rw [tsum_eq_single i (fun j hj => by simp [hj])]
  simp

/-- The actual class of the orbit of i, represented by one on the orbit.
The representative does not use a prior decision that i is fixed. -/
def mandOrbitRepresentative {X : Type*} (σ : X → X) (hσ : Function.Involutive σ) (i : X) :
    (Dif σ).ker := by
  refine ⟨fun j => if j = i ∨ σ j = i then 1 else 0, ?_⟩
  rw [AddMonoidHom.mem_ker]
  funext j
  simp [Dif_apply, hσ j, or_comm]

/-- Each fixed multiplicity label reads its own coordinate under Tate reduction. -/
theorem mandOrbit_coordinate {X : Type*} [Fintype X] [DecidableEq X] (σ : X → X) (hσ : Function.Involutive σ)
    (i : X) (k : {j // σ j = j}) :
    red σ (mandOrbitRepresentative σ hσ i) k = if k.val = i then 1 else 0 := by
  by_cases h : k.val = i <;> simp [red, mandOrbitRepresentative, k.property, h]

theorem mandOrbitClass_ne_zero_iff {X : Type*} [Fintype X] [DecidableEq X]
    (σ : X → X) (hσ : Function.Involutive σ) (i : X) :
    (QuotientAddGroup.mk (mandOrbitRepresentative σ hσ i) : H0 σ) ≠ 0 ↔
      mandDiagonal σ i ≠ 0 := by
  rw [ne_eq, QuotientAddGroup.eq_zero_iff, ← red_ker σ hσ, AddMonoidHom.mem_ker, mandDiagonal_eq]
  by_cases hi : σ i = i
  · rw [if_pos hi]
    refine ⟨fun _ => one_ne_zero, fun _ hz => ?_⟩
    have at_i := congrFun hz ⟨i,hi⟩
    exact (one_ne_zero : (1 : ZMod 2) ≠ 0)
      (by simpa only [mandOrbit_coordinate, if_pos rfl, Pi.zero_apply] using at_i)
  · simp only [hi, if_false, ne_self_iff_false, iff_false, not_not]
    funext j
    have hji : j.val ≠ i := fun e => hi (e ▸ j.property)
    rw [mandOrbit_coordinate, if_neg hji, Pi.zero_apply]

private abbrev Z := ZetaSpectrum.spectrum

/-- Restriction to the requested block reads the very same global occurrence. -/
theorem mandClass_on_zeta_block (F : Finset ZetaSpectrum.Idx)
    (stable : TopimaticsClosure.Stable (mirrorInv Z) F) (i : F) :
    (QuotientAddGroup.mk (mandOrbitRepresentative (mirOn Z F stable) (mirOn_inv Z F stable) i) :
      H0 (mirOn Z F stable)) ≠ 0 ↔ mandDiagonal (mirrorInv Z) i.val ≠ 0 := by
  rw [mandOrbitClass_ne_zero_iff, mandDiagonal_eq, mandDiagonal_eq]
  have same : mirOn Z F stable i = i ↔ mirrorInv Z i.val = i.val :=
    ⟨congrArg Subtype.val, fun h => Subtype.ext h⟩
  simp [same]

/-- All multiplicity labels above one zero have the same return. -/
theorem mandDiagonal_occurrence (i : ZetaSpectrum.Idx) :
    mandDiagonal (mirrorInv Z) i = if i.1.val.re = 1/2 then 1 else 0 := by
  rw [mandDiagonal_eq, mirrorInv_fixed_iff]
  change (if (ZetaSpectrum.gam i).im = 0 then (1:ℝ) else 0) = _
  rw [ZetaSpectrum.gam_im]
  by_cases h : i.1.val.re = 1/2
  · rw [if_pos (sub_eq_zero.mpr h.symm), if_pos h]
  · rw [if_neg (sub_ne_zero.mpr (Ne.symm h)), if_neg h]

theorem rh_iff_all_mand_returns :
    RiemannHypothesis ↔ ∀ i : ZetaSpectrum.Idx, mandDiagonal (mirrorInv Z) i ≠ 0 := by
  rw [← zeta_closure_iff_RH, TopimaticsClosure.closure_iff_fixed _ (mirrorInv_inv Z)]
  simp_rw [mandDiagonal_eq]
  simp

/-- The explicit formula gives the prime-side criterion at any one fixed width. -/
theorem prime_positivity_iff_all_mand_returns (S : ℝ) (hS : 0 < S) :
    (∀ (cs : Finset ℝ) (a : ℝ → ℝ), 0 ≤ MirrorPrimes.primeSmoothedDensity S cs a) ↔
      ∀ i : ZetaSpectrum.Idx, mandDiagonal (mirrorInv Z) i ≠ 0 :=
  (PrimeConjecture.rh_iff_primeSmoothedDensity_nonneg_zeta S hS).symm.trans rh_iff_all_mand_returns

/-- A strict majority of occurrences at one complex ordinate forces its mirror
to fix every occurrence there. Both counts include multiplicity. -/
theorem mand_return_of_majority {F : Finset ZetaSpectrum.Idx}
    (stable : TopimaticsClosure.Stable (mirrorInv Z) F) (i : ZetaSpectrum.Idx)
    (majority : F.card < 2 * (F.filter (fun j => Z.γ j = Z.γ i)).card) :
    mandDiagonal (mirrorInv Z) i = 1 := by
  rw [mandDiagonal_eq]
  apply if_pos
  apply (mirrorInv_fixed_iff Z i).mpr
  by_contra hi
  let A := F.filter (fun j => Z.γ j = Z.γ i)
  have sub : A ⊆ F := Finset.filter_subset _ _
  have bound : A.card ≤ (F \ A).card := by
    apply Finset.card_le_card_of_injOn (mirrorInv Z) _
      (show Function.Involutive (mirrorInv Z) from mirrorInv_inv Z).injective.injOn
    intro j hj
    obtain ⟨hjF,hγ⟩ := Finset.mem_filter.mp hj
    apply Finset.mem_sdiff.mpr
    refine ⟨stable j hjF, fun hm => hi ?_⟩
    exact Complex.conj_eq_iff_im.mp
      (by simpa only [mirrorInv_spec, hγ] using (Finset.mem_filter.mp hm).2)
  rw [Finset.card_sdiff_of_subset sub] at bound
  change F.card < 2 * A.card at majority
  have := Finset.card_le_card sub
  omega

/-- For a block containing the whole fibre, the local count in the majority
test is exactly the analytic order of the specified zero. -/
theorem mand_return_of_order_count {F : Finset ZetaSpectrum.Idx}
    (stable : TopimaticsClosure.Stable (mirrorInv Z) F) (i : ZetaSpectrum.Idx)
    (containsFibre : ∀ j : ZetaSpectrum.Idx, j.1.val = i.1.val → j ∈ F)
    (count : F.card < 2 * (analyticOrderAt riemannZeta i.1.val).toNat) :
    mandDiagonal (mirrorInv Z) i = 1 := by
  apply mand_return_of_majority stable i
  let A := F.filter (fun j => Z.γ j = Z.γ i)
  have samePoint (j : ZetaSpectrum.Idx) : Z.γ j = Z.γ i ↔ j.1.val = i.1.val := by
    constructor
    · intro he
      change ZetaSpectrum.gam j = ZetaSpectrum.gam i at he
      rw [← ZetaSpectrum.rho_gam j, he, ZetaSpectrum.rho_gam i]
    · intro he
      change -Complex.I * (j.1.val - 1/2) = -Complex.I * (i.1.val - 1/2)
      rw [he]
  have e : ↥A ≃ {j : ZetaSpectrum.Idx // 1/2 + Complex.I * ZetaSpectrum.gam j = i.1.val} :=
    Equiv.subtypeEquivRight fun j => by
      change (j ∈ F.filter _) ↔ _
      rw [Finset.mem_filter, samePoint, ZetaSpectrum.rho_gam]
      exact ⟨And.right, fun h => ⟨containsFibre j h,h⟩⟩
  have size := (Nat.card_congr e).trans (ZetaSpectrum.card_fibre i.1.property)
  rw [Nat.card_eq_fintype_card, Fintype.card_coe] at size
  change F.card < 2 * A.card
  rwa [size]

/-- The first m derivatives, starting at order zero, certify a lower bound
on the multiplicity at the requested point. A strict majority then returns
every slot in that fibre, even if the actual order exceeds m. -/
theorem mand_returns_of_vanishing_jet {F : Finset ZetaSpectrum.Idx}
    (stable : TopimaticsClosure.Stable (mirrorInv Z) F)
    (z : {s : ℂ // ZetaSpectrum.IsNT s}) (m : ℕ)
    (jet : ∀ k < m, iteratedDeriv k riemannZeta z.val = 0)
    (containsFibre : ∀ j : ZetaSpectrum.Idx, j.1.val = z.val → j ∈ F)
    (count : F.card < 2 * m) :
    ∀ i : ZetaSpectrum.Idx, i.1.val = z.val → mandDiagonal (mirrorInv Z) i = 1 := by
  have analytic := ZetaSpectrum.analyticOnNhd_zeta z.val z.property.ne_one
  have order := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero analytic).mpr jet
  have lower : m ≤ (analyticOrderAt riemannZeta z.val).toNat := by
    simpa using ENat.toNat_le_toNat order (ZetaSpectrum.order_ne_top z.property.ne_one)
  intro i hi
  apply mand_return_of_order_count stable i
  · intro j hj
    exact containsFibre j (hj.trans hi)
  · rw [hi]
    omega

/-- A finite block has an isolating radius around any prescribed point,
including a point represented by several occurrences. -/
private theorem isolating_radius {X : Type*} (F : Finset X) (p : X → ℂ) (z : ℂ) :
    ∃ r > (0 : ℝ), ∀ j ∈ F, dist (p j) z < r → p j = z := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | @insert i F _ ih =>
    obtain ⟨r, hr, isolate⟩ := ih
    by_cases he : p i = z
    · refine ⟨r, hr, ?_⟩
      intro j hj hd
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact he
      · exact isolate j hj hd
    · refine ⟨min r (dist (p i) z), lt_min hr (dist_pos.mpr he), ?_⟩
      intro j hj hd
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact ((lt_irrefl _) (lt_min_iff.mp hd).2).elim
      · exact isolate j hj (lt_min_iff.mp hd).1

/-- Counts in arbitrarily small disks certify the fibre at the specified
point without needing an upper bound on its order. All counts refer to
the same stable block, including multiplicities. -/
theorem mand_returns_of_local_counts {F : Finset ZetaSpectrum.Idx}
    (stable : TopimaticsClosure.Stable (mirrorInv Z) F) (z : ℂ) (m : ℕ)
    (count : F.card < 2*m)
    (disks : ∀ r : ℝ, 0 < r → ∃ s : ℝ, 0 < s ∧ s ≤ r ∧
      m ≤ (F.filter (fun j => dist j.1.val z < s)).card) :
    m ≤ (F.filter (fun j => j.1.val = z)).card ∧
    ∀ i : ZetaSpectrum.Idx, i.1.val = z → mandDiagonal (mirrorInv Z) i = 1 := by
  classical
  obtain ⟨r,hr,isolate⟩ := isolating_radius F (fun j => j.1.val) z
  obtain ⟨s,_,hs,hm⟩ := disks r hr
  have inside : F.filter (fun j => dist j.1.val z < s) ⊆ F.filter (fun j => j.1.val = z) := by
    intro j hj
    obtain ⟨mem,hd⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨mem,isolate j mem (hd.trans_le hs)⟩
  have fibre := hm.trans (Finset.card_le_card inside)
  refine ⟨fibre, ?_⟩
  intro i hi
  apply mand_return_of_majority stable i
  have sub : F.filter (fun j => j.1.val = z) ⊆ F.filter (fun j => Z.γ j = Z.γ i) := by
    intro j hj
    obtain ⟨mem,atPoint⟩ := Finset.mem_filter.mp hj
    have same := atPoint.trans hi.symm
    apply Finset.mem_filter.mpr
    refine ⟨mem, ?_⟩
    change -Complex.I * (j.1.val - 1/2) = -Complex.I * (i.1.val - 1/2)
    rw [same]
  have lower := fibre.trans (Finset.card_le_card sub)
  omega

/-- The physical barycentre of a singleton comes directly from its first
ordinate moment. The coordinate of the zero need not be rounded. -/
theorem zeta_at_singleton_first_moment (i : ZetaSpectrum.Idx) :
    riemannZeta (1 / 2 + Complex.I * ∑ k ∈ ({i} : Finset _), ZetaSpectrum.gam k) = 0 := by
  simpa only [Finset.sum_singleton, ZetaSpectrum.rho_gam] using i.1.property.1

/-- In a two-label cell, coverage at the physical barycentre is sufficient.
For a convex exhaustive contour the barycentre lies inside the cell. -/
theorem zeta_at_pair_barycentre_iff (i j : ZetaSpectrum.Idx) (m : ℂ)
    (moment : m + m = i.1.val + j.1.val)
    (covers : ∀ k : ZetaSpectrum.Idx, k.1.val = m → k = i ∨ k = j) :
    riemannZeta m = 0 ↔ i.1.val = j.1.val := by
  constructor
  · intro zero
    have re := congrArg Complex.re moment
    simp only [Complex.add_re] at re
    have nt : ZetaSpectrum.IsNT m := ⟨zero,
      by linarith [i.1.property.2.1, j.1.property.2.1],
      by linarith [i.1.property.2.2, j.1.property.2.2]⟩
    have atMid : (ZetaSpectrum.pt nt).1.val = m := rfl
    rcases covers _ atMid with hi | hj
    · rw [hi] at atMid
      rw [← atMid] at moment
      exact add_left_cancel moment
    · rw [hj] at atMid
      rw [← atMid] at moment
      exact (add_right_cancel moment).symm
  · intro same
    have hm : m = i.1.val := by
      rw [← same] at moment
      linear_combination moment / 2
    exact hm ▸ i.1.property.1

/-- A cofinal family of nonempty disks, all for the same requested point,
supplies exact vanishing from a finite block of zeta occurrences. -/
theorem zeta_zero_of_cofinal_hits (F : Finset ZetaSpectrum.Idx) (m : ℂ)
    (hits : ∀ r : ℝ, 0 < r → ∃ k ∈ F, dist k.1.val m < r) :
    riemannZeta m = 0 := by
  obtain ⟨r, hr, isolate⟩ := isolating_radius F (fun k => k.1.val) m
  obtain ⟨k, hk, hd⟩ := hits r hr
  rw [← isolate k hk hd]
  exact k.1.property.1

/-- Removing a named occurrence from the physical first moment of a pair
designates the other occurrence, even if their positions coincide. -/
theorem zeta_at_remaining_first_moment (i j : ZetaSpectrum.Idx) (m : ℂ)
    (moment : m + m = i.1.val + j.1.val) :
    2 * m - i.1.val = j.1.val ∧ riemannZeta (2 * m - i.1.val) = 0 := by
  have h : 2 * m - i.1.val = j.1.val := by linear_combination moment
  exact ⟨h, h.symm ▸ j.1.property.1⟩


/-- Subtract the first and second powers of a singleton in the same
ordinate coordinate before applying the double-cell discriminant. -/
theorem discriminant_after_singleton (x u v : ℂ) :
    2 * ((x^2 + u^2 + v^2) - x^2) - ((x + u + v) - x)^2 = (u-v)^2 := by
  ring


end Topimatic.AliciaHeart


