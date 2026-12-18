/- Principal attachment: AF; location: Proof.
Used by the 33 anchors: AF.
Attached to A10 by its prefix: the disk receipts of the double cell. The T15 reading
`heart_transmits_disk_receipt` is in AF_14_CellReceipt.lean. -/
import Proof.«6_The_C_cycle».«61_Alicias_classes».T08_04_Occurrences
import Proof.«6_The_C_cycle».«64_Collective_reception».A12_07_ZeroSumLimit

/-! Two open disks enclose the same labels. Rational receipts, their transmission, and their universal criterion. -/
open Classical Topimatic
noncomputable section
namespace Topimatic.AliciaHeart
open MirrorTate
private abbrev Z := ZetaSpectrum.spectrum

/-- A disk centred on the critical line, restricted to the prescribed block. -/
def criticalDisk (F : Finset ZetaSpectrum.Idx) (t r : ℝ) : Finset ZetaSpectrum.Idx :=
  F.filter (fun i => dist i.1.val (1/2 + Complex.I * (t : ℂ)) < r)

theorem critical_disk_dist (i : ZetaSpectrum.Idx) (t : ℝ) :
    dist i.1.val (1/2 + Complex.I * (t : ℂ)) = ‖Z.γ i - (t : ℂ)‖ := by
  rw [← ZetaSpectrum.rho_gam i, dist_eq_norm]
  change ‖1/2 + Complex.I * ZetaSpectrum.gam i - (1/2 + Complex.I * (t : ℂ))‖ = _
  rw [show 1/2 + Complex.I * ZetaSpectrum.gam i - (1/2 + Complex.I * (t : ℂ)) =
      Complex.I * (ZetaSpectrum.gam i - (t : ℂ)) by ring, norm_mul, Complex.norm_I, one_mul]
  rfl

/-- Squared threshold radius at an arbitrary centre on the critical line. -/
theorem critical_radius_sq (i : ZetaSpectrum.Idx) (t : ℝ) :
    dist i.1.val (1/2 + Complex.I * (t : ℂ)) ^ 2 =
      (i.1.val.im - t)^2 + (i.1.val.re - 1/2)^2 := by
  simp [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply]; ring





/-- Outer radii alone bound the transverse displacement of each shared
occurrence. Reflect one displacement vector so the height coordinate cancels. -/
theorem transverse_bound_of_two_disks {F : Finset ZetaSpectrum.Idx} {i : ZetaSpectrum.Idx}
    {a b r s : ℝ} (left : i ∈ criticalDisk F a r) (right : i ∈ criticalDisk F b s) :
    4*(i.1.val.re-1/2)^2 + (b-a)^2 < (r+s)^2 := by
  let v : ℂ := i.1.val - (1/2 + Complex.I * (a : ℂ))
  let w : ℂ := i.1.val - (1/2 + Complex.I * (b : ℂ))
  have hl : ‖v‖ < r := by
    change ‖i.1.val - (1/2 + Complex.I * (a : ℂ))‖ < r
    rw [← dist_eq_norm]
    exact (Finset.mem_filter.mp left).2
  have hr : ‖(starRingEnd ℂ) w‖ < s := by
    rw [Complex.norm_conj]
    change ‖i.1.val - (1/2 + Complex.I * (b : ℂ))‖ < s
    rw [← dist_eq_norm]
    exact (Finset.mem_filter.mp right).2
  have h := (norm_add_le v ((starRingEnd ℂ) w)).trans_lt (add_lt_add hl hr)
  have sumsq : ‖v + (starRingEnd ℂ) w‖^2 = 4*(i.1.val.re-1/2)^2 + (b-a)^2 := by
    simp [v,w,Complex.sq_norm,Complex.normSq_apply]; ring
  rw [← sumsq]
  exact (sq_lt_sq₀ (norm_nonneg _) ((norm_nonneg _).trans h.le)).mpr h

/-- Both radius bounds are attached to every multiplicity label of the original cell. -/
structure DiskReceipt (a b : ℚ) (F : Finset ZetaSpectrum.Idx) where
  leftRadius : ℚ
  rightRadius : ℚ
  left : ∀ i ∈ F, i ∈ criticalDisk F a leftRadius
  right : ∀ i ∈ F, i ∈ criticalDisk F b rightRadius

def DiskReceipt.excess {a b F} (p : DiskReceipt a b F) : ℚ :=
  (p.leftRadius + p.rightRadius)^2 - (b-a)^2

private theorem move_disk_centre {F : Finset ZetaSpectrum.Idx} {i : ZetaSpectrum.Idx}
    {c w : ℝ} (inside : i ∈ criticalDisk F c w) (a : ℝ) :
    i ∈ criticalDisk F a (w + |c-a|) := by
  obtain ⟨mem, hd⟩ := Finset.mem_filter.mp inside
  apply Finset.mem_filter.mpr
  refine ⟨mem, ?_⟩
  rw [critical_disk_dist] at hd ⊢
  calc
    ‖Z.γ i - (a : ℂ)‖ ≤ ‖Z.γ i - (c : ℂ)‖ + ‖(c : ℂ) - (a : ℂ)‖ := by
      simpa only [dist_eq_norm] using dist_triangle (Z.γ i) (c : ℂ) (a : ℂ)
    _ < w + |c-a| := by
      simpa only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using
        add_lt_add_of_lt_of_le hd (le_refl |c-a|)

/-- One enclosed disk with the full count produces both rational radii.
The anchors stay fixed when the verifier asks for a smaller excess. -/
def receiptFromFullDisk {F : Finset ZetaSpectrum.Idx} (a c b w : ℚ)
    (ac : a ≤ c) (cb : c ≤ b)
    (count : (criticalDisk F c w).card = F.card) : DiskReceipt a b F := by
  have eq : criticalDisk F c w = F :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) count.ge
  have inside (i) (hi : i ∈ F) : i ∈ criticalDisk F c w := by rwa [eq]
  refine ⟨w+(c-a), w+(b-c), ?_, ?_⟩
  · intro i hi
    have h := move_disk_centre (inside i hi) (a : ℝ)
    have ac' : (a : ℝ) ≤ c := by exact_mod_cast ac
    rw [abs_of_nonneg (sub_nonneg.mpr ac')] at h
    simpa only [Rat.cast_add, Rat.cast_sub] using h
  · intro i hi
    have h := move_disk_centre (inside i hi) (b : ℝ)
    have cb' : (c : ℝ) ≤ b := by exact_mod_cast cb
    rw [abs_of_nonpos (sub_nonpos.mpr cb'), neg_sub] at h
    simpa only [Rat.cast_add, Rat.cast_sub] using h

theorem receipt_of_full_disk {F : Finset ZetaSpectrum.Idx} (a c b w : ℚ)
    (ac : a ≤ c) (cb : c ≤ b) (count : (criticalDisk F c w).card = F.card) :
    (receiptFromFullDisk a c b w ac cb count).excess = 4*w*(b-a+w) := by
  change ((w+(c-a))+(w+(b-c)))^2 - (b-a)^2 = _
  ring

/-- A rational radius request adequate for any prescribed positive tolerance. -/
theorem receipt_radius_budget {a b ε : ℚ} (ab : a ≤ b) (pos : 0 < ε) :
    let w := min 1 (ε / (8*(b-a+1)))
    0 < w ∧ 4*w*(b-a+w) < ε := by
  dsimp
  set w := min 1 (ε / (8*(b-a+1))) with hw
  have den : 0 < 8*(b-a+1) := by linarith
  have hwpos : 0 < w := lt_min (by norm_num) (div_pos pos den)
  have one : w ≤ 1 := min_le_left _ _
  have bound := (le_div_iff₀ den).mp (show w ≤ ε / (8*(b-a+1)) from min_le_right _ _)
  exact ⟨hwpos, calc
    4*w*(b-a+w) ≤ 4*w*(b-a+1) := by gcongr
    _ < ε := by nlinarith⟩

theorem DiskReceipt.bounds_label {a b F} (p : DiskReceipt a b F) (i) (hi : i ∈ F) :
    4*(i.1.val.re-1/2)^2 < (p.excess : ℝ) := by
  have h := transverse_bound_of_two_disks (p.left i hi) (p.right i hi)
  unfold DiskReceipt.excess
  push_cast
  linarith

/-- A certified height gap forces a positive floor for any two shared disks. -/
theorem DiskReceipt.height_gap_bound {a b F} (p : DiskReceipt a b F) (ab : a ≤ b)
    (i j) (hi : i ∈ F) (hj : j ∈ F) (order : i.1.val.im ≤ j.1.val.im) :
    let gap := j.1.val.im - i.1.val.im
    gap * (2*((b:ℝ)-a) + gap) < (p.excess : ℝ) := by
  have project {k : ZetaSpectrum.Idx} {t r : ℝ} (mem : k ∈ criticalDisk F t r) :
      |k.1.val.im-t| < r := by
    have h := Complex.abs_im_le_norm (k.1.val - (1/2 + Complex.I * (t:ℂ)))
    have d := (Finset.mem_filter.mp mem).2
    rw [dist_eq_norm] at d
    simpa using h.trans_lt d
  have left := (abs_lt.mp (project (p.left j hj))).2
  have right := (abs_lt.mp (project (p.right i hi))).1
  have sumlt : (b:ℝ)-a + (j.1.val.im-i.1.val.im) <
      (p.leftRadius:ℝ) + p.rightRadius := by linarith
  have nn := add_nonneg (sub_nonneg.mpr (show (a:ℝ) ≤ b by exact_mod_cast ab))
    (sub_nonneg.mpr order)
  have sq := (sq_lt_sq₀ nn (nn.trans sumlt.le)).mpr sumlt
  dsimp [DiskReceipt.excess]
  push_cast
  nlinarith only [sq]


/-- A receipt below the requested excess is still attached to its cell after release. -/
def ReleasedDiskReceipt (a b ε : ℚ) (F : Finset ZetaSpectrum.Idx) : Prop :=
  ∃ p : DiskReceipt a b F, p.excess < ε ∧
      ∀ (s : ReversibleTransmission.GripState _ (Sigma (DiskReceipt a b)))
        (stored : Sigma.mk F p ∈ s.certificates),
        (ReversibleTransmission.heart s F p stored).pending = some ⟨F,p⟩

/-- At a prescribed common height, rational receipts at every precision
exist exactly when every original label lies on the line. Only the trial
centre and radii vary; the two rational anchors remain fixed. -/
theorem small_receipts_iff_on_line {F : Finset ZetaSpectrum.Idx} {a b : ℚ} {x : ℝ}
    (ax : (a : ℝ) < x) (xb : x < (b : ℝ)) (height : ∀ i ∈ F, i.1.val.im = x) :
    (∀ ε : ℝ, 0 < ε → ∃ p : DiskReceipt a b F, (p.excess : ℝ) < ε) ↔
      ∀ i ∈ F, i.1.val.re = 1/2 := by
  constructor
  · intro small i hi
    by_contra off
    have pos : 0 < 4*(i.1.val.re-1/2)^2 :=
      mul_pos (by norm_num) (sq_pos_of_ne_zero (sub_ne_zero.mpr off))
    obtain ⟨p,hp⟩ := small _ pos
    exact (p.bounds_label i hi).asymm hp
  · intro fixed ε pos
    obtain ⟨η,hη,hε⟩ := exists_rat_btwn pos
    have ab : a ≤ b := by exact_mod_cast (ax.trans xb).le
    let w := min 1 (η / (8*(b-a+1)))
    obtain ⟨hw,hbudget⟩ := receipt_radius_budget ab (show 0 < η by exact_mod_cast hη)
    have wr : 0 < (w : ℝ) := by exact_mod_cast hw
    obtain ⟨c,hc,cx⟩ := exists_rat_btwn (max_lt ax (show x-(w:ℝ) < x by linarith))
    have ac : a ≤ c := by exact_mod_cast ((le_max_left _ _).trans hc.le : (a:ℝ) ≤ c)
    have cb : c ≤ b := by exact_mod_cast (cx.trans xb).le
    have near : x - (w:ℝ) < c := (le_max_right _ _).trans_lt hc
    have full : criticalDisk F c w = F := by
      apply Finset.filter_eq_self.mpr
      intro i hi
      have h := critical_radius_sq i (c : ℝ)
      rw [height i hi, fixed i hi, sub_self, zero_pow (by decide : 2 ≠ 0), add_zero] at h
      have hdist := (sq_eq_sq₀ dist_nonneg (sub_nonneg.mpr cx.le)).mp h
      linarith
    have hcCount := congrArg Finset.card full
    have hp := receipt_of_full_disk a c b w ac cb hcCount
    refine ⟨receiptFromFullDisk a c b w ac cb hcCount, lt_trans ?_ hε⟩
    exact_mod_cast (hp.trans_lt hbudget)

/-- A moved orbit alone rules out arbitrarily small sound receipts for that orbit. -/
theorem rh_of_arbitrarily_small_pair_receipts
    (produce : ∀ i : ZetaSpectrum.Idx, mirrorInv Z i ≠ i →
      ∃ a b : ℚ, a < b ∧ ∀ ε : ℝ, 0 < ε →
        ∃ p : DiskReceipt a b {i, mirrorInv Z i}, (p.excess : ℝ) < ε) :
    RiemannHypothesis := by
  apply rh_iff_all_mand_returns.mpr
  intro i
  by_cases fixed : mirrorInv Z i = i
  · simp [mandDiagonal_eq, fixed]
  have off : i.1.val.re ≠ 1/2 := by
    intro onLine
    have h := mandDiagonal_occurrence i
    simp [mandDiagonal_eq, fixed, onLine] at h
  have positive : 0 < 4*(i.1.val.re-1/2)^2 :=
    mul_pos (by norm_num) (sq_pos_of_ne_zero (sub_ne_zero.mpr off))
  obtain ⟨a,b,_,small⟩ := produce i fixed
  obtain ⟨p,hp⟩ := small _ positive
  exact False.elim ((p.bounds_label i (by simp)).asymm hp)

/-- Arbitrary geometric precision for every stable pair at a common height. -/
def DoubleCellReceipts : Prop :=
  ∀ (F : Finset ZetaSpectrum.Idx), F.card = 2 →
      TopimaticsClosure.Stable (mirrorInv Z) F →
      ∀ (x : ℝ) (a b : ℚ), (a : ℝ) < x → x < (b : ℝ) →
      (∀ i ∈ F, i.1.val.im = x) →
      ∀ ε : ℝ, 0 < ε → ∃ p : DiskReceipt a b F, (p.excess : ℝ) < ε

/-- Quantification is over actual stable pairs of labels, including a
two-cycle inside a higher-multiplicity fibre. The equivalence concerns
geometric receipts, separately from finding them by contour evaluation. -/
theorem rh_iff_small_receipts_on_double_cells :
    RiemannHypothesis ↔ DoubleCellReceipts := by
  constructor
  · intro rh F _ _ x a b ax xb height
    apply (small_receipts_iff_on_line ax xb height).2
    intro i _
    by_contra off
    have h := rh_iff_all_mand_returns.mp rh i
    simp only [mandDiagonal_occurrence, if_neg off, ne_self_iff_false] at h
  · intro all
    apply rh_of_arbitrarily_small_pair_receipts
    intro i moved
    let j := mirrorInv Z i
    have same : j.1.val.im = i.1.val.im := by
      simpa only [Complex.conj_re, EF5.gam_re] using congrArg Complex.re (mirrorInv_spec Z i)
    have stable : TopimaticsClosure.Stable (mirrorInv Z) {i,j} := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk ⊢
      rcases hk with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl (mirrorInv_inv Z i)
    obtain ⟨a,ax⟩ := exists_rat_lt i.1.val.im
    obtain ⟨b,xb⟩ := exists_rat_gt i.1.val.im
    refine ⟨a,b,by exact_mod_cast ax.trans xb,
      all {i,j} (Finset.card_pair moved.symm) stable _ a b ax xb ?_⟩
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · rfl
    · exact same

end Topimatic.AliciaHeart

