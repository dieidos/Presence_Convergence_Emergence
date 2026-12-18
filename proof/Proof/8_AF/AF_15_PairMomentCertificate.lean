/- Principal attachment: AF; location: Proof.
Used by the 33 anchors: AF.
The finite contract of AF, `AliciaHeart.same_height_recenter_alternative` (`AF_moment_return`), is in
AF_16_CellReturn.lean; this file keeps the moment budget it uses. -/
import Proof.«7_The_E_cycle».«71_Presence».T13_04_DoubleCellMoments
import Proof.«8_AF».AF_13_DiskReceipts
import Proof.«8_AF».AF_14_CellReceipt

/-! A finite PCE return on the original pair, from moment enclosures to the receipt released by the Hand. -/
open Classical Topimatic
noncomputable section
namespace Topimatic.AliciaHeart
open MirrorTate
private abbrev Z := ZetaSpectrum.spectrum

/-- Form the existing receipt from enclosures of the two original labels.
The geometric centre may be chosen from the first moment at each precision. -/
theorem heart_of_pair_moment_budget (i j : ZetaSpectrum.Idx) (a c b w ε : ℚ)
    (ac : a ≤ c) (cb : c ≤ b) (h k : ℝ)
    (centre : ‖Z.γ i + Z.γ j - 2*((c:ℝ):ℂ)‖ ≤ h)
    (spread : ‖2*((Z.γ i)^2+(Z.γ j)^2)-(Z.γ i + Z.γ j)^2‖ ≤ k)
    (room : h < 2*(w:ℝ)) (budget : k < (2*(w:ℝ)-h)^2)
    (target : 4*w*(b-a+w) < ε) :
    ReleasedDiskReceipt a b ε {i,j} := by
  obtain ⟨left,right⟩ := pair_in_disk_of_prime_moments (Z.γ i) (Z.γ j) c w h k centre spread room budget
  have full : criticalDisk {i,j} c w = {i,j} := by
    apply Finset.filter_eq_self.mpr
    intro l hl
    rw [critical_disk_dist]
    rcases Finset.mem_insert.mp hl with rfl | hj
    · exact left
    · rwa [Finset.mem_singleton.mp hj]
  have count := congrArg Finset.card full
  let p := receiptFromFullDisk a c b w ac cb count
  refine ⟨p, (receipt_of_full_disk a c b w ac cb count).trans_lt target, ?_⟩
  intro s stored
  exact (heart_transmits_disk_receipt p s stored).2.2.1

/-- Public, for AF_16_CellReturn. -/
theorem stable_pair_readings {i j : ZetaSpectrum.Idx}
    (stable : TopimaticsClosure.Stable (mirrorInv Z) {i,j}) :
    ((Z.γ i).im = 0 ∧ (Z.γ j).im = 0) ∨ Z.γ j = (starRingEnd ℂ) (Z.γ i) := by
  by_cases hi : mirrorInv Z i = i
  · by_cases hj : mirrorInv Z j = j
    · exact Or.inl ⟨(mirrorInv_fixed_iff Z i).mp hi, (mirrorInv_fixed_iff Z j).mp hj⟩
    · have mem := stable j (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at mem
      have eq := mirrorInv_spec Z j
      rw [mem.resolve_right hj] at eq
      exact Or.inr (by rw [eq, Complex.conj_conj])
  · have mem := stable i (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at mem
    have eq := mirrorInv_spec Z i
    rw [mem.resolve_left hi] at eq
    exact Or.inr eq

/-- The stable contour can intersect both complex moment enclosures with
the real axis without deciding whether the two roots are distinct. -/
theorem stable_pair_real_moments {i j : ZetaSpectrum.Idx}
    (stable : TopimaticsClosure.Stable (mirrorInv Z) {i,j}) :
    (Z.γ i + Z.γ j).im = 0 ∧
      (2*((Z.γ i)^2+(Z.γ j)^2)-(Z.γ i + Z.γ j)^2).im = 0 := by
  rw [show 2*((Z.γ i)^2+(Z.γ j)^2)-(Z.γ i + Z.γ j)^2 = (Z.γ i-Z.γ j)^2 by ring]
  rcases stable_pair_readings stable with ⟨hi,hj⟩ | pair
  · simp [pow_two, Complex.mul_im, hi, hj]
  · simp [pair, pow_two, Complex.mul_im]

/-- A positive lower bound for the discriminant also bounds the excess
of every receipt at the same two anchors, including other trial centres. -/
theorem DiskReceipt.moment_gap_lower {a b F} (p : DiskReceipt a b F) (ab : a ≤ b)
    (i j : ZetaSpectrum.Idx) (hi : i ∈ F) (hj : j ∈ F) {d : ℝ} (hd : 0 ≤ d)
    (lower : d^2 ≤ (2*((Z.γ i)^2+(Z.γ j)^2)-(Z.γ i+Z.γ j)^2).re) :
    d * (2*((b:ℝ)-a)+d) < (p.excess : ℝ) := by
  rw [show 2*((Z.γ i)^2+(Z.γ j)^2)-(Z.γ i+Z.γ j)^2 = (Z.γ i-Z.γ j)^2 by ring] at lower
  have discr : ((Z.γ i-Z.γ j)^2).re =
      (i.1.val.im-j.1.val.im)^2 - ((Z.γ i).im-(Z.γ j).im)^2 := by
    simp [pow_two, Complex.mul_re, EF5.gam_re]
  rw [discr] at lower
  have sep : d ≤ |j.1.val.im-i.1.val.im| := by
    apply (sq_le_sq₀ hd (abs_nonneg _)).mp
    rw [sq_abs]
    nlinarith [sq_nonneg ((Z.γ i).im-(Z.γ j).im)]
  have finish (x y : ZetaSpectrum.Idx) (hx : x ∈ F) (hy : y ∈ F)
      (order : x.1.val.im ≤ y.1.val.im) (gap : d ≤ y.1.val.im-x.1.val.im) :
      d * (2*((b:ℝ)-a)+d) < (p.excess : ℝ) := by
    have nonneg : 0 ≤ (b:ℝ)-a := sub_nonneg.mpr (by exact_mod_cast ab)
    exact (mul_le_mul gap (by linarith : 2*((b:ℝ)-a)+d ≤ 2*((b:ℝ)-a)+(y.1.val.im-x.1.val.im))
      (by linarith) (by linarith)).trans_lt (p.height_gap_bound ab x y hx hy order)
  rcases le_total i.1.val.im j.1.val.im with ord | ord
  · exact finish i j hi hj ord (by rwa [abs_of_nonneg (sub_nonneg.mpr ord)] at sep)
  · exact finish j i hj hi ord (by rwa [abs_of_nonpos (sub_nonpos.mpr ord), neg_sub] at sep)


end Topimatic.AliciaHeart

