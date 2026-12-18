/- Principal attachment: T8; location: Proof.
Used by the 33 anchors: none; support of T8, imported by its link T08_12_Link (not a proved step of the path).
❤ = ♡ read through dyadic widths, the contracting defect of a stable block, and the MAND progress
on odd cells (MAND denotes only `AliciaHeart.mandDiagonal`). T08_08 uses them. -/
import Proof.«8_AF».AF_15_PairMomentCertificate
import Proof.«8_AF».AF_01_UniversalClosure
import Proof.«8_AF».AF_17_Topimatics
import Proof.«8_AF».AF_04_ExternalClosure

open Classical Topimatic
noncomputable section
namespace Topimatic.AliciaHeart

open AdmissibleWidth


private theorem q_gt : 1 < Real.sqrt 2 := by
  have h : Real.sqrt 1 < Real.sqrt 2 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  simpa using h


/-- Here the starting width is fixed before all the depth requests. -/
theorem closure_iff_cofinal_dyadic_widths (S : ℝ) (hS : 0 < S) :
    TopimaticsClosure.HeartEqualsHeart (MirrorTate.mirrorInv ZetaSpectrum.spectrum) ↔
    ∀ N : ℕ, ∃ n ≥ N, ∀ c : ℝ,
      0 ≤ k ZetaSpectrum.spectrum.γ (S / (Real.sqrt 2)^n) c := by
  rw [AliciaHeart.zeta_closure_iff_RH, ← implicationIII_iff_RH ZetaSpectrum.spectrum]
  constructor
  · intro h N
    exact ⟨N,le_rfl,h _ (div_pos hS (pow_pos (zero_lt_one.trans q_gt) N))⟩
  · intro h R hR
    obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (S / R) q_gt
    obtain ⟨n,hn,hgood⟩ := h N
    have h' : S/R ≤ (Real.sqrt 2)^n :=
      hN.le.trans (pow_le_pow_right₀ q_gt.le hn)
    have he : S / (Real.sqrt 2)^n ≤ R := by
      apply (div_le_iff₀ (pow_pos (zero_lt_one.trans q_gt) n)).mpr
      simpa [mul_comm] using (div_le_iff₀ hR).mp h'
    exact EmergenceBound.admissible_upset ZetaSpectrum.spectrum
      (div_pos hS (pow_pos (zero_lt_one.trans q_gt) n)) he hgood

theorem closure_iff_cofinal_Sadm :
    TopimaticsClosure.HeartEqualsHeart (MirrorTate.mirrorInv ZetaSpectrum.spectrum) ↔
      ∀ N : ℕ, ∃ n ≥ N, ∀ c : ℝ, 0 ≤ k ZetaSpectrum.spectrum.γ (dyadicWidth n) c :=
  closure_iff_cofinal_dyadic_widths Sadm Sadm_pos


section ContractingDefect
open TopimaticsClosure
variable {X Y : Type*} [DecidableEq X] [DecidableEq Y]

def movedIndices (σ : X → X) (F : Finset X) : Finset X := F.filter (fun i => σ i ≠ i)



/-- A stable involution cannot move a single index in isolation. -/
theorem blessed_below_two {σ : X → X} (hinv : Function.Involutive σ)
    {F : Finset X} (hF : Stable σ F) (h : (movedIndices σ F).card < 2) : Blessed σ F := by
  apply (blessed_iff_fixed σ hinv F).mpr
  intro i hi
  by_contra hn
  have h1 : i ∈ movedIndices σ F := Finset.mem_filter.mpr ⟨hi,hn⟩
  have h2 : σ i ∈ movedIndices σ F := Finset.mem_filter.mpr ⟨hF i hi, by rw [hinv i]; exact Ne.symm hn⟩
  have hs : ({i,σ i} : Finset X) ⊆ movedIndices σ F := by
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact h1
    · exact (Finset.mem_singleton.mp hj) ▸ h2
  have hh := Finset.card_le_card hs
  rw [Finset.card_pair (Ne.symm hn)] at hh
  omega

/-- A geometric upper estimate for the same prescribed block eventually drops
below two, even with a nonzero error floor strictly below that threshold. -/
theorem finite_crossing {σ : X → X} (hinv : Function.Involutive σ)
    {F : Finset X} (hF : Stable σ F) (U : ℕ → ℝ) {q L : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) (hL : L < 2)
    (hsound : ∀ n, ((movedIndices σ F).card : ℝ) ≤ U n)
    (hstep : ∀ n, U (n+1) - L ≤ q * (U n - L)) :
    ∃ n, U n < 2 ∧ Blessed σ F := by
  have hrate (n : ℕ) : U n - L ≤ (U 0 - L)*q^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        U (n+1) - L ≤ q*(U n - L) := hstep n
        _ ≤ q*((U 0 - L)*q^n) := mul_le_mul_of_nonneg_left ih hq
        _ = (U 0 - L)*q^(n+1) := by rw [pow_succ]; ring
  obtain ⟨n,hn⟩ := ReversibleTransmission.geometric_reserve_success (fun n => 2-U n)
    (2-L) (U 0 - L) q (by linarith) hq hq1 (fun n => by linarith only [hrate n])
  have hu : U n < 2 := by linarith only [hn n le_rfl]
  have hc : ((movedIndices σ F).card : ℝ) < 2 := (hsound n).trans_lt hu
  exact ⟨n,hu,blessed_below_two hinv hF (by exact_mod_cast hc)⟩

/-- The majorants and their rates may depend on the block height. Their
arithmetic construction is the input. No computation of RH is presumed. -/
theorem closure_from_majorants (h : ∀ H : ℕ, ∃ (U : ℕ → ℝ) (q L : ℝ),
      0 ≤ q ∧ q < 1 ∧ L < 2 ∧ (∀ n, ((movedIndices (MirrorTate.mirrorInv ZetaSpectrum.spectrum)
        (RHIntegration.heightBlock ZetaSpectrum.spectrum H)).card : ℝ) ≤ U n) ∧
      ∀ n, U (n+1) - L ≤ q*(U n - L)) :
    HeartEqualsHeart (MirrorTate.mirrorInv ZetaSpectrum.spectrum) := by
  apply (RHIntegration.closure_iff_height_blocks ZetaSpectrum.spectrum).mpr
  intro H
  obtain ⟨U,q,L,hq,hq1,hL,hs,hstep⟩ := h H
  obtain ⟨_,_,hb⟩ := finite_crossing (MirrorTate.mirrorInv_inv _)
    (RHIntegration.heightBlock_stable _ H) U hq hq1 hL hs hstep
  exact hb
end ContractingDefect

section MAND
open MirrorTate

private abbrev Z := ZetaSpectrum.spectrum


/-- The parity argument applies to any stable subcell of F after
removing the previously certified fixed slots. -/
theorem progress_of_odd_cell {F C B : Finset ZetaSpectrum.Idx}
    (sub : C ⊆ F) (stable : TopimaticsClosure.Stable (mirrorInv Z) C)
    (sound : ∀ i ∈ B, mirrorInv Z i = i) (count : Odd (C \ B).card) :
    ∃ i ∈ C \ B, mandDiagonal (mirrorInv Z) i = 1 ∧
      (F \ insert i B).card + 1 = (F \ B).card := by
  classical
  let D := C \ B
  have invariant : TopimaticsClosure.Stable (mirrorInv Z) D := by
    intro i hi
    obtain ⟨mem,hB⟩ := Finset.mem_sdiff.mp hi
    refine Finset.mem_sdiff.mpr ⟨stable _ mem, ?_⟩
    intro hm
    have eq := sound _ hm
    rw [mirrorInv_inv] at eq
    exact hB (eq.symm ▸ hm)
  have sizes := MirrorAct.fixed_count (mirOn Z D invariant) (mirOn_inv Z D invariant)
  rw [Fintype.card_coe] at sizes
  obtain ⟨k,hk⟩ := count
  change D.card = _ at hk
  have pos : 0 < Fintype.card {i : D // mirOn Z D invariant i = i} := by omega
  obtain ⟨⟨i,hi⟩⟩ := Fintype.card_pos_iff.mp pos
  have fixed : mirrorInv Z i.val = i.val := congrArg Subtype.val hi
  obtain ⟨mem,hB⟩ := Finset.mem_sdiff.mp i.property
  have unseen : i.val ∈ F \ B := Finset.mem_sdiff.mpr ⟨sub mem,hB⟩
  exact ⟨i.val,i.property,by simp [mandDiagonal_eq,fixed],
    by rw [Finset.sdiff_insert]; exact Finset.card_erase_add_one unseen⟩


/-- An odd residual disk count gives a fresh fixed occurrence. Inserting
that occurrence reduces the actual number of undecided slots in F by one. -/
theorem progress_of_odd_disk {F B : Finset ZetaSpectrum.Idx}
    (stable : TopimaticsClosure.Stable (mirrorInv Z) F)
    (sound : ∀ i ∈ B, mirrorInv Z i = i) (t r : ℝ)
    (count : Odd ((criticalDisk F t r) \ B).card) :
    ∃ i ∈ (criticalDisk F t r) \ B, mandDiagonal (mirrorInv Z) i = 1 ∧
      (F \ insert i B).card + 1 = (F \ B).card := by
  refine progress_of_odd_cell (Finset.filter_subset _ F) ?_ sound count
  intro i hi
  obtain ⟨mem,hd⟩ := Finset.mem_filter.mp hi
  apply Finset.mem_filter.mpr
  refine ⟨stable _ mem, ?_⟩
  rw [critical_disk_dist] at hd ⊢
  rw [mirrorInv_spec]
  have eq : (starRingEnd ℂ) (Z.γ i) - (t : ℂ) = (starRingEnd ℂ) (Z.γ i - (t : ℂ)) := by simp
  rwa [eq, Complex.norm_conj]


end MAND

end Topimatic.AliciaHeart

