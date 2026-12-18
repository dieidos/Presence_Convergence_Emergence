/- Second Hand (cycle C, reception); edge served: A10 (soundness of a checked reading), with T15 for
the panels of Alicia's Hand.
Principal attachment: A10; location: Proof.
Used by the 33 anchors: none.
Box check, step 7: from one panel in balls to the boxes of the piece. The ball polynomial of a
panel, its error, the remainder of Euler–Maclaurin and the exact image of the quadratic part give
integer bounds of the real and imaginary parts on the whole panel; a Boolean test compares them
with the published boxes at the scale `2^k`. Soundness: the boxes hold `(s-1)ζ(s)` (or its
derivative) and the next derivative at every point of the panel. -/
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_34_BoxSide
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_35_BoxQuadImage
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_27_ReceiptsVisibleSoundness

open Set Filter Topology

namespace Topimatic.BoxCheck

variable {np : ℕ}
open Topimatic.AliciaContourPiece Topimatic.ScaledPieces EulerMaclaurin

/-! ### Cauchy bounds for a function holomorphic near a closed disc -/

theorem closedBall_sub {c w : ℂ} {r r' : ℝ} (hw : ‖w - c‖ ≤ r') :
    Metric.closedBall w (r - r') ⊆ Metric.closedBall c r := by
  intro z hz
  rw [Metric.mem_closedBall, dist_eq_norm] at hz ⊢
  calc ‖z - c‖ = ‖(z - w) + (w - c)‖ := by ring_nf
    _ ≤ ‖z - w‖ + ‖w - c‖ := norm_add_le _ _
    _ ≤ (r - r') + r' := add_le_add hz hw
    _ = r := by ring

theorem norm_deriv_le_local {G : ℂ → ℂ} {U : Set ℂ} (hG : DifferentiableOn ℂ G U)
    {c w : ℂ} {r r' S : ℝ} (hU : Metric.closedBall c r ⊆ U) (hr' : r' < r)
    (hS : ∀ z ∈ Metric.closedBall c r, ‖G z‖ ≤ S) (hw : ‖w - c‖ ≤ r') :
    ‖deriv G w‖ ≤ S / (r - r') := by
  have hδ : 0 < r - r' := by linarith
  have hsub := closedBall_sub (r := r) hw
  have hd : DiffContOnCl ℂ G (Metric.ball w (r - r')) := hG.diffContOnCl_ball (hsub.trans hU)
  exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδ hd fun z hz =>
    hS z (hsub (Metric.sphere_subset_closedBall hz))

theorem norm_deriv2_le_local {G : ℂ → ℂ} {U : Set ℂ} (hG : DifferentiableOn ℂ G U)
    {c w : ℂ} {r r' S : ℝ} (hU : Metric.closedBall c r ⊆ U) (hr' : r' < r)
    (hS : ∀ z ∈ Metric.closedBall c r, ‖G z‖ ≤ S) (hw : ‖w - c‖ ≤ r') :
    ‖deriv (deriv G) w‖ ≤ 2 * S / (r - r') ^ 2 := by
  have hδ : 0 < r - r' := by linarith
  have hsub := closedBall_sub (r := r) hw
  have hd : DiffContOnCl ℂ G (Metric.ball w (r - r')) := hG.diffContOnCl_ball (hsub.trans hU)
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 hδ hd fun z hz =>
    hS z (hsub (Metric.sphere_subset_closedBall hz))
  have e : iteratedDeriv 2 G w = deriv (deriv G) w := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  have f : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num [Nat.factorial]
  rw [e, f] at h
  exact h

/-! ### The remainder, with any integer abscissa `q - 2k ≤ Re c - r` (`q ≥ 2`) -/

/-- The bound of `norm_E_uniform` at `σ₀ = q - 2k`, for any `q ≥ 2` (`q < 2k` allowed). -/
noncomputable def epsReal2 (k N q : ℕ) (A B : ℝ) : ℝ :=
  A * (∏ i ∈ Finset.range (2 * k), ((B + i) * (1 / (2 * Real.pi * N)))) *
    (2 * (Real.pi * Real.pi / ((6 : ℕ) : ℝ))) *
    ((((q - 1 + N) * N ^ (2 * k - q) : ℕ) : ℝ) / ((N ^ (q - 2 * k) * (q - 1) : ℕ) : ℝ))

/-- `epsReal2` in balls, from rational `A = a/2^P` and `B = b/2^P`. -/
def epsBall2 (P np k N q a b : ℕ) : Ball :=
  bmul P (bmul P (bmul P (intervalBall P a (2 ^ P) a (2 ^ P))
      (prodShiftW P (intervalBall P b (2 ^ P) b (2 ^ P)) (wNBall P np N) (2 * k)))
    (bmul P ⟨false, 2 * 2 ^ P, 0⟩ (bdivNat (bmul P (piBall P np) (piBall P np)) 6)))
    (intervalBall P ((q - 1 + N) * N ^ (2 * k - q)) (N ^ (q - 2 * k) * (q - 1))
      ((q - 1 + N) * N ^ (2 * k - q)) (N ^ (q - 2 * k) * (q - 1)))

theorem epsBall2_sound (P k N q a b : ℕ) (hN : 1 ≤ N) (hq : 2 ≤ q) :
    (epsBall2 P np k N q a b).Contains P (epsReal2 k N q ((a : ℝ) / 2 ^ P) ((b : ℝ) / 2 ^ P)) := by
  have hP : 0 < 2 ^ P := by positivity
  have hA := intervalBall_sound P (p₁ := a) (q₁ := 2 ^ P) (p₂ := a) (q₂ := 2 ^ P) hP hP le_rfl
    (x := (a : ℝ) / 2 ^ P) (by push_cast; rfl) (by push_cast; rfl)
  have hB := intervalBall_sound P (p₁ := b) (q₁ := 2 ^ P) (p₂ := b) (q₂ := 2 ^ P) hP hP le_rfl
    (x := (b : ℝ) / 2 ^ P) (by push_cast; rfl) (by push_cast; rfl)
  have hden : 0 < N ^ (q - 2 * k) * (q - 1) := by
    have : 0 < q - 1 := by omega
    positivity
  have hT := intervalBall_sound P (p₁ := (q - 1 + N) * N ^ (2 * k - q))
    (q₁ := N ^ (q - 2 * k) * (q - 1)) (p₂ := (q - 1 + N) * N ^ (2 * k - q))
    (q₂ := N ^ (q - 2 * k) * (q - 1)) hden hden le_rfl
    (x := (((q - 1 + N) * N ^ (2 * k - q) : ℕ) : ℝ) / ((N ^ (q - 2 * k) * (q - 1) : ℕ) : ℝ))
    le_rfl le_rfl
  have h2 : (⟨false, 2 * 2 ^ P, 0⟩ : Ball).Contains P (2 : ℝ) := by simp [Ball.Contains, Ball.mid]
  have hpi2 := bdivNat_sound (k := 6) (by norm_num) (bmul_sound (piBall_sound (np := np) P) (piBall_sound (np := np) P))
  have hall := bmul_sound (bmul_sound (bmul_sound hA (prodShiftW_sound hB (wNBall_sound (np := np) P hN) (2 * k)))
    (bmul_sound h2 hpi2)) hT
  unfold epsBall2 epsReal2
  exact hall

/-- **ε, any abscissa.** On the disc of radius `r` around the centre, with `q − 2k ≤ Re c − r`, the
Euler–Maclaurin remainder is at most `(mag + rad)/2^P` of `epsBall2`. -/
theorem norm_remE_le_eps2 {P k N q a b : ℕ} (hk : k ≠ 0) (hN : 1 ≤ N) (hq : 2 ≤ q)
    {c : ℂ} {r : ℝ} (hA : ‖c - 1‖ + r ≤ (a : ℝ) / 2 ^ P) (hB : ‖c‖ + r ≤ (b : ℝ) / 2 ^ P)
    (hσ : (q : ℝ) - 2 * k ≤ c.re - r) {w : ℂ} (hw : ‖w - c‖ ≤ r) :
    ‖remE (2 * k) N w‖ * 2 ^ P ≤ (epsBall2 P np k N q a b).mag + (epsBall2 P np k N q a b).rad := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hE := norm_E_uniform hk hN hA hB hσ (by linarith) hw
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have e1 : (N : ℝ) ^ (-((q : ℝ) - 2 * k + 2 * k)) = 1 / (N : ℝ) ^ q := by
    rw [show (q : ℝ) - 2 * k + 2 * k = q by ring, Real.rpow_neg hN0.le, Real.rpow_natCast, one_div]
  have e2 : (N : ℝ) ^ (1 - ((q : ℝ) - 2 * k + 2 * k)) / ((q : ℝ) - 2 * k + 2 * k - 1) =
      N / (N : ℝ) ^ q / ((q : ℝ) - 1) := by
    rw [show (q : ℝ) - 2 * k + 2 * k = q by ring, Real.rpow_sub hN0, Real.rpow_one, Real.rpow_natCast]
  rw [e1, e2] at hE
  have hX : ‖remE (2 * k) N w‖ ≤ epsReal2 k N q ((a : ℝ) / 2 ^ P) ((b : ℝ) / 2 ^ P) := by
    unfold remE epsReal2
    refine hE.trans_eq ?_
    have hpi := Real.pi_pos
    have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
    have hprod : ∏ i ∈ Finset.range (2 * k), (((b : ℝ) / 2 ^ P + i) * (1 / (2 * Real.pi * N))) =
        (∏ i ∈ Finset.range (2 * k), ((b : ℝ) / 2 ^ P + i)) * (1 / (2 * Real.pi * N)) ^ (2 * k) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    rw [hprod]
    have hXY : (N : ℝ) ^ q * (N : ℝ) ^ (2 * k - q) = (N : ℝ) ^ (q - 2 * k) * (N : ℝ) ^ (2 * k) := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    have hY0 : (N : ℝ) ^ (2 * k - q) ≠ 0 := by positivity
    have hNq : (N : ℝ) ^ q = (N : ℝ) ^ (q - 2 * k) * (N : ℝ) ^ (2 * k) / (N : ℝ) ^ (2 * k - q) := by
      rw [eq_div_iff hY0]; exact hXY
    set Pr := ∏ i ∈ Finset.range (2 * k), ((b : ℝ) / 2 ^ P + i)
    have hpi0 : Real.pi ≠ 0 := hpi.ne'
    have hN0' : (N : ℝ) ≠ 0 := hN0.ne'
    have hq1' : (q : ℝ) - 1 ≠ 0 := hq1.ne'
    push_cast [Nat.cast_sub (by omega : 1 ≤ q)]
    rw [hNq]
    simp only [mul_pow, div_pow, one_pow]
    field_simp
  have hq0 : (0 : ℝ) < 2 ^ P := by positivity
  have hb := abs_le_of_contains (epsBall2_sound (np := np) P k N q a b hN hq)
  calc ‖remE (2 * k) N w‖ * 2 ^ P ≤ epsReal2 k N q ((a : ℝ) / 2 ^ P) ((b : ℝ) / 2 ^ P) * 2 ^ P :=
        mul_le_mul_of_nonneg_right hX hq0.le
    _ ≤ |epsReal2 k N q ((a : ℝ) / 2 ^ P) ((b : ℝ) / 2 ^ P)| * 2 ^ P :=
        mul_le_mul_of_nonneg_right (le_abs_self _) hq0.le
    _ ≤ _ := by exact_mod_cast hb

/-- Numerator over `2^P` of a bound of the remainder on the disc of radius `ρ/2^P` around the
centre held by `C`. -/
def epsNum (P np ρ kk N q : ℕ) (C : CBall) : ℕ :=
  (epsBall2 P np kk N q (cnormUB (cadd C (cneg (oneC P))) + ρ) (cnormUB C + ρ)).mag +
    (epsBall2 P np kk N q (cnormUB (cadd C (cneg (oneC P))) + ρ) (cnormUB C + ρ)).rad

/-- Lower and upper integer bounds of a ball, as numerators over `2^P`. -/
def Ball.lo (b : Ball) : ℤ := b.mid - b.rad
def Ball.hi (b : Ball) : ℤ := b.mid + b.rad

theorem Ball.lo_le {P : ℕ} {b : Ball} {x : ℝ} (h : b.Contains P x) : (b.lo : ℝ) ≤ x * 2 ^ P := by
  unfold Ball.Contains at h
  unfold Ball.lo
  push_cast
  linarith [(abs_le.mp h).1]

theorem Ball.le_hi {P : ℕ} {b : Ball} {x : ℝ} (h : b.Contains P x) : x * 2 ^ P ≤ (b.hi : ℝ) := by
  unfold Ball.Contains at h
  unfold Ball.hi
  push_cast
  linarith [(abs_le.mp h).2]

theorem epsNum_sound {P ρ kk N q : ℕ} (hk : kk ≠ 0) (hN : 1 ≤ N) (hq : 2 ≤ q) {C : CBall} {c : ℂ}
    (hC : C.Contains P c) (hσ : ((q : ℤ) - 2 * kk) * 2 ^ P ≤ C.re.lo - ρ) {w : ℂ}
    (hw : ‖w - c‖ ≤ (ρ : ℝ) / 2 ^ P) : ‖remE (2 * kk) N w‖ * 2 ^ P ≤ epsNum P np ρ kk N q C := by
  have hq0 : (0 : ℝ) < 2 ^ P := by positivity
  have h1 : (C.re.lo : ℝ) ≤ c.re * 2 ^ P := Ball.lo_le hC.1
  have hσ' : ((q : ℝ) - 2 * kk) * 2 ^ P ≤ (C.re.lo : ℝ) - ρ := by exact_mod_cast hσ
  have hσr : (q : ℝ) - 2 * kk ≤ c.re - (ρ : ℝ) / 2 ^ P := by
    have e : (c.re - (ρ : ℝ) / 2 ^ P) * 2 ^ P = c.re * 2 ^ P - ρ := by
      rw [sub_mul, div_mul_cancel₀ _ hq0.ne']
    have : ((q : ℝ) - 2 * kk) * 2 ^ P ≤ (c.re - (ρ : ℝ) / 2 ^ P) * 2 ^ P := by
      rw [e]; linarith
    exact le_of_mul_le_mul_right this hq0
  have hc1 : (cadd C (cneg (oneC P))).Contains P (c - 1) := by
    have := cadd_sound hC (cneg_sound (oneC_sound P))
    rwa [← sub_eq_add_neg] at this
  have hA : ‖c - 1‖ + (ρ : ℝ) / 2 ^ P ≤
      ((cnormUB (cadd C (cneg (oneC P))) + ρ : ℕ) : ℝ) / 2 ^ P := by
    have := norm_le_of_contains hc1
    push_cast
    rw [add_div, ← le_div_iff₀ hq0] at *
    linarith
  have hB : ‖c‖ + (ρ : ℝ) / 2 ^ P ≤ ((cnormUB C + ρ : ℕ) : ℝ) / 2 ^ P := by
    have := norm_le_of_contains hC
    push_cast
    rw [add_div, ← le_div_iff₀ hq0] at *
    linarith
  have := norm_remE_le_eps2 (np := np) (P := P) hk hN hq hA hB hσr hw
  unfold epsNum
  exact_mod_cast this

/-! ### `(s-1)ζ(s)` and its derivatives on a panel -/

/-- `(s-1)ζ(s)` and its successive derivatives. -/
noncomputable def zrD : ℕ → ℂ → ℂ
  | 0 => zr
  | n + 1 => deriv (zrD n)

theorem zrD_zero : zrD 0 = zr := rfl
theorem zrD_one : zrD 1 = deriv zr := rfl
theorem zrD_two : zrD 2 = deriv (deriv zr) := rfl

/-- The finite part of Euler–Maclaurin holds `(s-1)ζ(s)` and its two derivatives on the panel, up
to the bound `E/2^P` of the remainder on the disc of radius `ρ/2^P` and its Cauchy
consequences. -/
theorem rem_bounds {P kk N q δ ρ E : ℕ} (hk : kk ≠ 0) (hN : 1 ≤ N) (hq : 2 ≤ q) {c : ℂ}
    (hσ : (q : ℝ) - 2 * kk ≤ c.re - (ρ : ℝ) / 2 ^ P) (hδρ : δ < ρ)
    (hE : ∀ w : ℂ, ‖w - c‖ ≤ (ρ : ℝ) / 2 ^ P → ‖remE (2 * kk) N w‖ * 2 ^ P ≤ E)
    {v : ℂ} (hv : ‖v‖ * 2 ^ P ≤ δ) :
    ‖zrD 0 (c + v) - zetaFinite N (qNPoly (2 * kk) N) 0 (c + v)‖ * 2 ^ P ≤ E ∧
    ‖zrD 1 (c + v) - zetaFinite N (qNPoly (2 * kk) N) 1 (c + v)‖ * 2 ^ P ≤
      ((E * 2 ^ P / (ρ - δ) + 1 : ℕ) : ℝ) ∧
    ‖zrD 2 (c + v) - zetaFinite N (qNPoly (2 * kk) N) 2 (c + v)‖ * 2 ^ P ≤
      ((2 * E * 2 ^ (2 * P) / (ρ - δ) ^ 2 + 1 : ℕ) : ℝ) := by
  have hq0 : (0 : ℝ) < 2 ^ P := by positivity
  have hρδ : (δ : ℝ) < ρ := by exact_mod_cast hδρ
  have hd0 : (0 : ℝ) < (ρ : ℝ) - δ := by linarith
  have hvr : ‖(c + v) - c‖ ≤ (δ : ℝ) / 2 ^ P := by
    rw [add_sub_cancel_left, le_div_iff₀ hq0]; exact hv
  have hrr : (δ : ℝ) / 2 ^ P < (ρ : ℝ) / 2 ^ P := div_lt_div_of_pos_right hρδ hq0
  have hm : ((2 * kk : ℕ) : ℝ) = 2 * kk := by push_cast; ring
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hU : Metric.closedBall c ((ρ : ℝ) / 2 ^ P) ⊆ {s : ℂ | 1 - ((2 * kk : ℕ) : ℝ) < s.re} := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have h1 := (abs_le.mp ((Complex.abs_re_le_norm (z - c)).trans hz)).1
    rw [Complex.sub_re] at h1
    simp only [mem_setOf_eq, hm]
    linarith
  have hin : (c + v) ∈ Metric.closedBall c ((ρ : ℝ) / 2 ^ P) := by
    rw [Metric.mem_closedBall, dist_eq_norm]; exact hvr.trans hrr.le
  have hw := hU hin
  have hS : ∀ z ∈ Metric.closedBall c ((ρ : ℝ) / 2 ^ P),
      ‖remE (2 * kk) N z‖ ≤ (E : ℝ) / 2 ^ P := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    rw [le_div_iff₀ hq0]; exact hE z hz
  have hm1 : 1 ≤ 2 * kk := by omega
  have hqN := peval_qNPoly (2 * kk) N
  have e0 := zr_eq_finite (2 * kk) hm1 hN hqN hw
  have e1 := deriv_zr_eq (2 * kk) hm1 hN hqN hw
  have e2 := deriv2_zr_eq (2 * kk) hm1 hN hqN hw
  have hdiff := remE_differentiableOn (2 * kk) hN
  have d1 := norm_deriv_le_local hdiff hU hrr hS hvr
  have d2 := norm_deriv2_le_local hdiff hU hrr hS hvr
  have hrr' : (ρ : ℝ) / 2 ^ P - (δ : ℝ) / 2 ^ P = ((ρ : ℝ) - δ) / 2 ^ P := by ring
  rw [hrr'] at d1 d2
  have hsub : ((ρ - δ : ℕ) : ℝ) = (ρ : ℝ) - δ := by rw [Nat.cast_sub hδρ.le]
  refine ⟨?_, ?_, ?_⟩
  · rw [zrD_zero, e0, sub_sub_cancel_left, norm_neg]
    exact hE _ (hvr.trans hrr.le)
  · rw [zrD_one, e1, sub_sub_cancel_left, norm_neg]
    obtain ⟨_, hi⟩ := natDiv_real (E * 2 ^ P) (ρ - δ) (by omega)
    have h3 : ‖deriv (remE (2 * kk) N) (c + v)‖ * 2 ^ P ≤ (E : ℝ) * 2 ^ P / ((ρ : ℝ) - δ) := by
      calc _ ≤ (E : ℝ) / 2 ^ P / (((ρ : ℝ) - δ) / 2 ^ P) * 2 ^ P :=
            mul_le_mul_of_nonneg_right d1 hq0.le
        _ = _ := by field_simp
    push_cast at hi ⊢
    rw [hsub] at hi
    linarith
  · rw [zrD_two, e2, sub_sub_cancel_left, norm_neg]
    obtain ⟨_, hi⟩ := natDiv_real (2 * E * 2 ^ (2 * P)) ((ρ - δ) ^ 2) (by
      have : 0 < ρ - δ := by omega
      positivity)
    have h2P : (2 : ℝ) ^ (2 * P) = (2 ^ P) ^ 2 := by rw [pow_mul']
    have h3 : ‖deriv (deriv (remE (2 * kk) N)) (c + v)‖ * 2 ^ P ≤
        2 * (E : ℝ) * 2 ^ (2 * P) / ((ρ : ℝ) - δ) ^ 2 := by
      calc _ ≤ 2 * ((E : ℝ) / 2 ^ P) / (((ρ : ℝ) - δ) / 2 ^ P) ^ 2 * 2 ^ P :=
            mul_le_mul_of_nonneg_right d2 hq0.le
        _ = _ := by rw [h2P]; field_simp
    push_cast at hi ⊢
    rw [hsub] at hi
    linarith

/-- The enlargements for the remainder: bounds of its derivatives of order `ord` and `ord + 1` on
the panel, from its bound `E` on the disc. -/
def remBounds (P ρ δ E : ℕ) : ℕ → ℕ × ℕ
  | 0 => (E, E * 2 ^ P / (ρ - δ) + 1)
  | _ => (E * 2 ^ P / (ρ - δ) + 1, 2 * E * 2 ^ (2 * P) / (ρ - δ) ^ 2 + 1)

/-! ### The exact image of the quadratic part, in integers -/

theorem quad_le_two {a₁ b₁ b₂ r₁ r₂ u : ℝ} (h₁ : r₁ ∈ Icc a₁ b₁) (h₂ : r₂ ≤ b₂)
    (hu : u ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    r₁ * u + r₂ * u ^ 2 ≤ max (qmax a₁ b₂) (qmax b₁ b₂) := by
  have hu2 : 0 ≤ u ^ 2 := sq_nonneg u
  have e₂ : r₂ * u ^ 2 ≤ b₂ * u ^ 2 := mul_le_mul_of_nonneg_right h₂ hu2
  have c1 := quad_le_qmax (r₁ := a₁) (r₂ := b₂) hu
  have c2 := quad_le_qmax (r₁ := b₁) (r₂ := b₂) hu
  rcases le_total 0 u with hu0 | hu0
  · have e₁ : r₁ * u ≤ b₁ * u := mul_le_mul_of_nonneg_right h₁.2 hu0
    exact le_max_of_le_right (by linarith)
  · have e₁ : r₁ * u ≤ a₁ * u := mul_le_mul_of_nonpos_right h₁.1 hu0
    exact le_max_of_le_left (by linarith)

/-- An integer upper bound of `qmax`; homogeneous, so the common denominator does not matter. -/
def qmaxZ (x₁ x₂ : ℤ) : ℤ :=
  if 0 ≤ x₂ ∨ x₂.natAbs ≤ x₁.natAbs then (2 * (x₁.natAbs : ℤ) + x₂ + 3) / 4
  else x₁ ^ 2 / (4 * (x₂.natAbs : ℤ)) + 1

theorem natAbs_real (x : ℤ) : ((x.natAbs : ℤ) : ℝ) = |(x : ℝ)| := by
  rw [Int.natCast_natAbs, Int.cast_abs]

theorem qmax_le_qmaxZ {D : ℝ} (hD : 0 < D) (x₁ x₂ : ℤ) :
    qmax ((x₁ : ℝ) / D) ((x₂ : ℝ) / D) * D ≤ ((qmaxZ x₁ x₂ : ℤ) : ℝ) := by
  have a1 : |(x₁ : ℝ) / D| = |(x₁ : ℝ)| / D := by rw [abs_div, abs_of_pos hD]
  have a2 : |(x₂ : ℝ) / D| = |(x₂ : ℝ)| / D := by rw [abs_div, abs_of_pos hD]
  by_cases hc : 0 ≤ x₂ ∨ x₂.natAbs ≤ x₁.natAbs
  · have hr : 0 ≤ (x₂ : ℝ) / D ∨ |(x₂ : ℝ) / D| ≤ |(x₁ : ℝ) / D| := by
      rcases hc with h | h
      · exact Or.inl (div_nonneg (by exact_mod_cast h) hD.le)
      · right
        rw [a1, a2]
        apply div_le_div_of_nonneg_right _ hD.le
        rw [← natAbs_real, ← natAbs_real]
        exact_mod_cast h
    rw [qmax, if_pos hr, qmaxZ, if_pos hc, a1]
    have h4 : 2 * (x₁.natAbs : ℤ) + x₂ ≤ 4 * ((2 * (x₁.natAbs : ℤ) + x₂ + 3) / 4) := by omega
    have h4' : 2 * |(x₁ : ℝ)| + x₂ ≤ 4 * (((2 * (x₁.natAbs : ℤ) + x₂ + 3) / 4 : ℤ) : ℝ) := by
      rw [← natAbs_real]
      exact_mod_cast h4
    have e : (|(x₁ : ℝ)| / D / 2 + (x₂ : ℝ) / D / 4) * D = (2 * |(x₁ : ℝ)| + x₂) / 4 := by
      field_simp
      ring
    rw [e]
    linarith
  · have hc' : x₂ < 0 ∧ x₁.natAbs < x₂.natAbs := by
      constructor
      · by_contra h; exact hc (Or.inl (not_lt.mp h))
      · by_contra h; exact hc (Or.inr (not_lt.mp h))
    have hx2 : (x₂ : ℝ) < 0 := by exact_mod_cast hc'.1
    have habs : |(x₁ : ℝ)| < |(x₂ : ℝ)| := by
      rw [← natAbs_real, ← natAbs_real]
      exact_mod_cast hc'.2
    have hr : ¬ (0 ≤ (x₂ : ℝ) / D ∨ |(x₂ : ℝ) / D| ≤ |(x₁ : ℝ) / D|) := by
      rintro (h | h)
      · exact absurd h (not_le.mpr (div_neg_of_neg_of_pos hx2 hD))
      · rw [a1, a2] at h
        exact absurd ((div_le_div_iff_of_pos_right hD).mp h) (not_le.mpr habs)
    rw [qmax, if_neg hr, qmaxZ, if_neg hc, a2]
    have hpos : (0 : ℝ) < |(x₂ : ℝ)| := lt_of_le_of_lt (abs_nonneg _) habs
    have hb : (0 : ℤ) < 4 * (x₂.natAbs : ℤ) := by
      have : 0 < x₂.natAbs := by omega
      omega
    have hlt := (Int.lt_ediv_add_one_mul_self (x₁ ^ 2) hb).le
    have hlt' : (x₁ : ℝ) ^ 2 ≤ ((x₁ ^ 2 / (4 * (x₂.natAbs : ℤ)) + 1 : ℤ) : ℝ) * (4 * |(x₂ : ℝ)|) := by
      rw [← natAbs_real]
      exact_mod_cast hlt
    have e : ((x₁ : ℝ) / D) ^ 2 / (4 * (|(x₂ : ℝ)| / D)) * D = (x₁ : ℝ) ^ 2 / (4 * |(x₂ : ℝ)|) := by
      field_simp
    rw [e, div_le_iff₀ (by positivity)]
    exact hlt'

theorem quadZ_upper {D : ℝ} (hD : 0 < D) {l₁ h₁ h₂ : ℤ} {r₁ r₂ u : ℝ}
    (hl : (l₁ : ℝ) ≤ r₁ * D) (hh : r₁ * D ≤ h₁) (h2 : r₂ * D ≤ h₂)
    (hu : u ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    (r₁ * u + r₂ * u ^ 2) * D ≤ ((max (qmaxZ l₁ h₂) (qmaxZ h₁ h₂) : ℤ) : ℝ) := by
  have h := quad_le_two (a₁ := l₁ / D) (b₁ := h₁ / D) (b₂ := h₂ / D) (r₁ := r₁) (r₂ := r₂)
    ⟨(div_le_iff₀ hD).mpr hl, (le_div_iff₀ hD).mpr hh⟩ ((le_div_iff₀ hD).mpr h2) hu
  have h' := mul_le_mul_of_nonneg_right h hD.le
  rw [max_mul_of_nonneg _ _ hD.le] at h'
  rw [Int.cast_max]
  exact h'.trans (max_le_max (qmax_le_qmaxZ hD l₁ h₂) (qmax_le_qmaxZ hD h₁ h₂))

theorem quadZ_lower {D : ℝ} (hD : 0 < D) {l₁ h₁ l₂ : ℤ} {r₁ r₂ u : ℝ}
    (hl : (l₁ : ℝ) ≤ r₁ * D) (hh : r₁ * D ≤ h₁) (l2 : (l₂ : ℝ) ≤ r₂ * D)
    (hu : u ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    -((max (qmaxZ (-h₁) (-l₂)) (qmaxZ (-l₁) (-l₂)) : ℤ) : ℝ) ≤ (r₁ * u + r₂ * u ^ 2) * D := by
  have h := quadZ_upper hD (l₁ := -h₁) (h₁ := -l₁) (h₂ := -l₂) (r₁ := -r₁) (r₂ := -r₂)
    (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) hu
  have e : (-r₁ * u + -r₂ * u ^ 2) * D = -((r₁ * u + r₂ * u ^ 2) * D) := by ring
  rw [e] at h
  linarith

/-- Integer bounds of one real component `x₀ + r₁ u + r₂ u² + e`, `u ∈ [-1/2, 1/2]`,
`|e|·2^P ≤ T`, from balls of `x₀`, `r₁`, `r₂`. -/
def compLo (X₀ X₁ X₂ : Ball) (T : ℕ) : ℤ :=
  X₀.lo - max (qmaxZ (-X₁.hi) (-X₂.lo)) (qmaxZ (-X₁.lo) (-X₂.lo)) - T

def compHi (X₀ X₁ X₂ : Ball) (T : ℕ) : ℤ :=
  X₀.hi + max (qmaxZ X₁.lo X₂.hi) (qmaxZ X₁.hi X₂.hi) + T

theorem comp_bounds {P : ℕ} {X₀ X₁ X₂ : Ball} {x₀ r₁ r₂ e u : ℝ} {T : ℕ}
    (h₀ : X₀.Contains P x₀) (h₁ : X₁.Contains P r₁) (h₂ : X₂.Contains P r₂)
    (he : |e| * 2 ^ P ≤ T) (hu : u ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    (compLo X₀ X₁ X₂ T : ℝ) ≤ (x₀ + r₁ * u + r₂ * u ^ 2 + e) * 2 ^ P ∧
    (x₀ + r₁ * u + r₂ * u ^ 2 + e) * 2 ^ P ≤ (compHi X₀ X₁ X₂ T : ℝ) := by
  have hD : (0 : ℝ) < 2 ^ P := by positivity
  have up := quadZ_upper hD (Ball.lo_le h₁) (Ball.le_hi h₁) (Ball.le_hi h₂) hu
  have dn := quadZ_lower hD (Ball.lo_le h₁) (Ball.le_hi h₁) (Ball.lo_le h₂) hu
  have he' : |e * 2 ^ P| ≤ T := by rw [abs_mul, abs_of_pos hD]; exact he
  obtain ⟨e1, e2⟩ := abs_le.mp he'
  have l0 := Ball.lo_le h₀
  have u0 := Ball.le_hi h₀
  have split : (x₀ + r₁ * u + r₂ * u ^ 2 + e) * 2 ^ P =
      x₀ * 2 ^ P + (r₁ * u + r₂ * u ^ 2) * 2 ^ P + e * 2 ^ P := by ring
  rw [split]
  unfold compLo compHi
  push_cast at up dn ⊢
  constructor <;> linarith

/-! ### The image of a ball polynomial on a panel -/

/-- The first three coefficients and the rest, padded with zeros. -/
def split3 : List CBall → CBall × CBall × CBall × List CBall
  | [] => (zeroCB, zeroCB, zeroCB, [])
  | [a] => (a, zeroCB, zeroCB, [])
  | [a, b] => (a, b, zeroCB, [])
  | a :: b :: c :: r => (a, b, c, r)

theorem split3_sound {P : ℕ} {A : List CBall} {a : List ℂ} (h : LContains P A a) :
    ∃ (z₀ z₁ z₂ : ℂ) (rest : List ℂ), (split3 A).1.Contains P z₀ ∧ (split3 A).2.1.Contains P z₁ ∧
      (split3 A).2.2.1.Contains P z₂ ∧ LContains P (split3 A).2.2.2 rest ∧
      ∀ v, peval a v = z₀ + z₁ * v + z₂ * v ^ 2 + v ^ 3 * peval rest v := by
  unfold LContains at h
  rcases A with _ | ⟨A0, _ | ⟨A1, _ | ⟨A2, R⟩⟩⟩
  · obtain rfl := List.forall₂_nil_left_iff.mp h
    exact ⟨0, 0, 0, [], zeroCB_sound P, zeroCB_sound P, zeroCB_sound P, List.Forall₂.nil,
      fun v => by simp [peval]⟩
  · obtain ⟨z0, r0, h0, hr0, rfl⟩ := List.forall₂_cons_left_iff.mp h
    obtain rfl := List.forall₂_nil_left_iff.mp hr0
    exact ⟨z0, 0, 0, [], h0, zeroCB_sound P, zeroCB_sound P, List.Forall₂.nil,
      fun v => by simp [peval]⟩
  · obtain ⟨z0, r0, h0, hr0, rfl⟩ := List.forall₂_cons_left_iff.mp h
    obtain ⟨z1, r1, h1, hr1, rfl⟩ := List.forall₂_cons_left_iff.mp hr0
    obtain rfl := List.forall₂_nil_left_iff.mp hr1
    exact ⟨z0, z1, 0, [], h0, h1, zeroCB_sound P, List.Forall₂.nil,
      fun v => by simp [peval]; ring⟩
  · obtain ⟨z0, r0, h0, hr0, rfl⟩ := List.forall₂_cons_left_iff.mp h
    obtain ⟨z1, r1, h1, hr1, rfl⟩ := List.forall₂_cons_left_iff.mp hr0
    obtain ⟨z2, r2, h2, hr2, rfl⟩ := List.forall₂_cons_left_iff.mp hr1
    exact ⟨z0, z1, z2, r2, h0, h1, h2, hr2, fun v => by simp [peval]; ring⟩

/-- Integer bounds of the real and imaginary parts, as numerators over `2^P`. -/
structure Enc where
  reLo : ℤ
  reHi : ℤ
  imLo : ℤ
  imHi : ℤ

/-- Bound of the terms of degree `≥ 3`, plus the given error. -/
def tailNum (P δ : ℕ) (rest : List CBall) (extra : ℕ) : ℕ :=
  δ ^ 3 * pabsUB P δ rest / 2 ^ (3 * P) + 1 + extra

/-- The image of a ball polynomial on the panel `v = u·dz`, `u ∈ [-1/2, 1/2]`, widened by
`extra`. -/
def polyImage (P δ : ℕ) (A : List CBall) (DZ : CBall) (extra : ℕ) : Enc :=
  ⟨compLo (split3 A).1.re (cmul P (split3 A).2.1 DZ).re (cmul P (split3 A).2.2.1 (cmul P DZ DZ)).re
      (tailNum P δ (split3 A).2.2.2 extra),
    compHi (split3 A).1.re (cmul P (split3 A).2.1 DZ).re (cmul P (split3 A).2.2.1 (cmul P DZ DZ)).re
      (tailNum P δ (split3 A).2.2.2 extra),
    compLo (split3 A).1.im (cmul P (split3 A).2.1 DZ).im (cmul P (split3 A).2.2.1 (cmul P DZ DZ)).im
      (tailNum P δ (split3 A).2.2.2 extra),
    compHi (split3 A).1.im (cmul P (split3 A).2.1 DZ).im (cmul P (split3 A).2.2.1 (cmul P DZ DZ)).im
      (tailNum P δ (split3 A).2.2.2 extra)⟩

theorem polyImage_sound {P δ extra : ℕ} {A : List CBall} {a : List ℂ} {DZ : CBall} {dz y : ℂ}
    {u : ℝ} (hA : LContains P A a) (hDZ : DZ.Contains P dz) (hδ : ‖dz‖ / 2 * 2 ^ P ≤ δ)
    (hu : u ∈ Icc (-1 / 2 : ℝ) (1 / 2)) (hy : ‖y - peval a ((u : ℂ) * dz)‖ * 2 ^ P ≤ extra) :
    ((polyImage P δ A DZ extra).reLo : ℝ) ≤ y.re * 2 ^ P ∧
    y.re * 2 ^ P ≤ ((polyImage P δ A DZ extra).reHi : ℝ) ∧
    ((polyImage P δ A DZ extra).imLo : ℝ) ≤ y.im * 2 ^ P ∧
    y.im * 2 ^ P ≤ ((polyImage P δ A DZ extra).imHi : ℝ) := by
  have hq : (0 : ℝ) < 2 ^ P := by positivity
  obtain ⟨z₀, z₁, z₂, rest, h0, h1, h2, hr, hp⟩ := split3_sound hA
  set v : ℂ := (u : ℂ) * dz with hv
  have hu' : |u| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hu.1], hu.2⟩
  have hvn : ‖v‖ * 2 ^ P ≤ δ := by
    have : ‖v‖ ≤ ‖dz‖ / 2 := by
      rw [hv, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      nlinarith [norm_nonneg dz]
    exact (mul_le_mul_of_nonneg_right this hq.le).trans hδ
  have hB1 := cmul_sound h1 hDZ
  have hB2 := cmul_sound h2 (cmul_sound hDZ hDZ)
  -- the error: beyond the quadratic part
  set e : ℂ := y - (z₀ + z₁ * dz * u + z₂ * (dz * dz) * (u : ℂ) ^ 2) with he
  have hrest := pabsUB_sound hvn hr
  have hv' : ‖v‖ ≤ (δ : ℝ) / 2 ^ P := by rw [le_div_iff₀ hq]; exact hvn
  have hδ0 : (0 : ℝ) ≤ (δ : ℝ) / 2 ^ P := le_trans (norm_nonneg _) hv'
  have htail : ‖v ^ 3 * peval rest v‖ * 2 ^ P ≤
      ((δ ^ 3 * pabsUB P δ (split3 A).2.2.2 / 2 ^ (3 * P) + 1 : ℕ) : ℝ) := by
    obtain ⟨_, hi⟩ := natDiv_real (δ ^ 3 * pabsUB P δ (split3 A).2.2.2) (2 ^ (3 * P)) (by positivity)
    have h3 : ‖v‖ ^ 3 ≤ ((δ : ℝ) / 2 ^ P) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hv' 3
    have h3P : (2 : ℝ) ^ (3 * P) = (2 ^ P) ^ 3 := by rw [pow_mul']
    have : ‖v ^ 3 * peval rest v‖ * 2 ^ P ≤
        ((δ : ℝ) ^ 3 * pabsUB P δ (split3 A).2.2.2) / 2 ^ (3 * P) := by
      calc ‖v ^ 3 * peval rest v‖ * 2 ^ P = ‖v‖ ^ 3 * (‖peval rest v‖ * 2 ^ P) := by
            rw [norm_mul, norm_pow]; ring
        _ ≤ ((δ : ℝ) / 2 ^ P) ^ 3 * (pabsUB P δ (split3 A).2.2.2 : ℝ) :=
            mul_le_mul h3 hrest (by positivity) (by positivity)
        _ = _ := by rw [h3P]; field_simp
    push_cast at hi ⊢
    linarith
  have hen : ‖e‖ * 2 ^ P ≤ (tailNum P δ (split3 A).2.2.2 extra : ℕ) := by
    have e_eq : e = (y - peval a v) + v ^ 3 * peval rest v := by
      rw [he, hp v, hv]; ring
    have : ‖e‖ * 2 ^ P ≤ ‖y - peval a v‖ * 2 ^ P + ‖v ^ 3 * peval rest v‖ * 2 ^ P := by
      rw [e_eq, ← add_mul]
      exact mul_le_mul_of_nonneg_right (norm_add_le _ _) hq.le
    unfold tailNum
    push_cast at htail ⊢
    linarith
  have hre : |e.re| * 2 ^ P ≤ (tailNum P δ (split3 A).2.2.2 extra : ℕ) :=
    (mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm e) hq.le).trans hen
  have him : |e.im| * 2 ^ P ≤ (tailNum P δ (split3 A).2.2.2 extra : ℕ) :=
    (mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm e) hq.le).trans hen
  have hy_eq : y = z₀ + z₁ * dz * u + z₂ * (dz * dz) * (u : ℂ) ^ 2 + e := by rw [he]; ring
  have yre : y.re = z₀.re + (z₁ * dz).re * u + (z₂ * (dz * dz)).re * u ^ 2 + e.re := by
    conv_lhs => rw [hy_eq]
    have hu2 : ((u : ℂ) ^ 2) = ((u ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hu2]
    simp only [Complex.add_re, Complex.re_mul_ofReal]
  have yim : y.im = z₀.im + (z₁ * dz).im * u + (z₂ * (dz * dz)).im * u ^ 2 + e.im := by
    conv_lhs => rw [hy_eq]
    have hu2 : ((u : ℂ) ^ 2) = ((u ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hu2]
    simp only [Complex.add_im, Complex.im_mul_ofReal]
  have R := comp_bounds h0.1 hB1.1 hB2.1 hre hu
  have I := comp_bounds h0.2 hB1.2 hB2.2 him hu
  rw [← yre] at R
  rw [← yim] at I
  exact ⟨R.1, R.2, I.1, I.2⟩

/-! ### The test against a box at the scale `2^k` -/

/-- The enclosure, over `2^P`, lies inside the box, over `2^k`. -/
def boxOk (k P : ℕ) (b : Box) (E : Enc) : Bool :=
  decide (b.reLo * 2 ^ P ≤ 2 ^ k * E.reLo) && decide (2 ^ k * E.reHi ≤ b.reHi * 2 ^ P) &&
    decide (b.imLo * 2 ^ P ≤ 2 ^ k * E.imLo) && decide (2 ^ k * E.imHi ≤ b.imHi * 2 ^ P)

theorem sc_real (k : ℕ) : ((sc k : ℤ) : ℝ) = 2 ^ k := by simp [sc]

theorem lo_of_scaled {k P : ℕ} {lo L : ℤ} {y : ℝ} (h : lo * 2 ^ P ≤ 2 ^ k * L)
    (hL : (L : ℝ) ≤ y * 2 ^ P) : (lo : ℝ) ≤ ((sc k : ℤ) : ℝ) * y := by
  have hq : (0 : ℝ) < 2 ^ P := by positivity
  have hk : (0 : ℝ) ≤ 2 ^ k := by positivity
  have h' : (lo : ℝ) * 2 ^ P ≤ 2 ^ k * (L : ℝ) := by exact_mod_cast h
  rw [sc_real]
  have h2 := mul_le_mul_of_nonneg_left hL hk
  have : (lo : ℝ) * 2 ^ P ≤ (2 ^ k * y) * 2 ^ P := by linarith
  exact le_of_mul_le_mul_right this hq

theorem hi_of_scaled {k P : ℕ} {hi H : ℤ} {y : ℝ} (h : 2 ^ k * H ≤ hi * 2 ^ P)
    (hH : y * 2 ^ P ≤ (H : ℝ)) : ((sc k : ℤ) : ℝ) * y ≤ (hi : ℝ) := by
  have hq : (0 : ℝ) < 2 ^ P := by positivity
  have hk : (0 : ℝ) ≤ 2 ^ k := by positivity
  have h' : 2 ^ k * (H : ℝ) ≤ (hi : ℝ) * 2 ^ P := by exact_mod_cast h
  rw [sc_real]
  have h2 := mul_le_mul_of_nonneg_left hH hk
  have : (2 ^ k * y) * 2 ^ P ≤ (hi : ℝ) * 2 ^ P := by linarith
  exact le_of_mul_le_mul_right this hq

/-- **From a ball polynomial with its error to a box.** -/
theorem box_of_poly {P δ k extra : ℕ} {A : List CBall} {a : List ℂ} {DZ : CBall} {dz c : ℂ}
    {G : ℂ → ℂ} {b : Box} (hA : LContains P A a) (hDZ : DZ.Contains P dz)
    (hδ : ‖dz‖ / 2 * 2 ^ P ≤ δ)
    (hG : ∀ v : ℂ, ‖v‖ * 2 ^ P ≤ δ → ‖G (c + v) - peval a v‖ * 2 ^ P ≤ extra)
    (hok : boxOk k P b (polyImage P δ A DZ extra) = true) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    containsAt k b (G (c + ((t - 1 / 2 : ℝ) : ℂ) * dz)) := by
  have hq : (0 : ℝ) < 2 ^ P := by positivity
  have hu : t - 1 / 2 ∈ Icc (-1 / 2 : ℝ) (1 / 2) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hu' : |t - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hu.1], hu.2⟩
  have hvn : ‖((t - 1 / 2 : ℝ) : ℂ) * dz‖ * 2 ^ P ≤ δ := by
    have : ‖((t - 1 / 2 : ℝ) : ℂ) * dz‖ ≤ ‖dz‖ / 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      nlinarith [norm_nonneg dz]
    exact (mul_le_mul_of_nonneg_right this hq.le).trans hδ
  obtain ⟨r1, r2, i1, i2⟩ := polyImage_sound hA hDZ hδ hu (hG _ hvn)
  simp only [boxOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨o1, o2⟩, o3⟩, o4⟩ := hok
  exact ⟨lo_of_scaled o1 r1, hi_of_scaled o2 r2, lo_of_scaled o3 i1, hi_of_scaled o4 i2⟩

/-! ### The test of one panel -/

theorem tri2 {P : ℕ} {X Z A : ℂ} {e₁ e₂ : ℝ} (h₁ : ‖X - Z‖ * 2 ^ P ≤ e₁)
    (h₂ : ‖Z - A‖ * 2 ^ P ≤ e₂) : ‖X - A‖ * 2 ^ P ≤ e₂ + e₁ := by
  have hq : (0 : ℝ) < 2 ^ P := by positivity
  calc ‖X - A‖ * 2 ^ P = ‖(X - Z) + (Z - A)‖ * 2 ^ P := by ring_nf
    _ ≤ (‖X - Z‖ + ‖Z - A‖) * 2 ^ P := mul_le_mul_of_nonneg_right (norm_add_le _ _) hq.le
    _ ≤ e₂ + e₁ := by rw [add_mul]; linarith

/-- The test of one panel: the value box against the approximant of order `ord`, the derivative
box against the approximant of order `ord + 1` (`ord = 0` for a piece of `(s-1)ζ(s)`, `1` for a
piece of its derivative). `ρ/2^P` is the radius of the disc of the remainder, `δ/2^P` bounds half
the length of the panel, `m = 2·kk` is the order of Euler–Maclaurin. -/
def panelTest (P np K δ ρ M kk N q ord k : ℕ) (C DZ : CBall) (hs : List HeadB) (last : BaseData)
    (p : Panel) : Bool :=
  decide (δ < ρ) && decide (2 ≤ q) && decide (((q : ℤ) - 2 * kk) * 2 ^ P ≤ C.re.lo - ρ) &&
    panelOk P np δ M (2 * kk) ord C hs last && panelOk P np δ M (2 * kk) (ord + 1) C hs last &&
    boxOk k P p.value (polyImage P δ (panelApprox P np K M (2 * kk) ord C hs last) DZ
      (panelErr P np K δ M (2 * kk) ord C hs last + (remBounds P ρ δ (epsNum P np ρ kk N q C) ord).1)) &&
    boxOk k P p.derivative (polyImage P δ (panelApprox P np K M (2 * kk) (ord + 1) C hs last) DZ
      (panelErr P np K δ M (2 * kk) (ord + 1) C hs last +
        (remBounds P ρ δ (epsNum P np ρ kk N q C) ord).2))

/-- **One panel against its boxes.** If the test passes, the value box holds the `ord`-th
derivative of `(s-1)ζ(s)` and the derivative box holds the next one, at every point
`c + (t - 1/2)·dz`, `t ∈ [0, 1]`, of the panel. -/
theorem panelTest_sound {P K δ ρ M kk N q ord k : ℕ} (hK : 0 < K) (hord : ord ≤ 1) (hM : 1 ≤ M)
    (hN : 1 ≤ N) (hkk : kk ≠ 0) {C DZ : CBall} {c dz : ℂ} (hC : C.Contains P c)
    (hDZ : DZ.Contains P dz) (hδ : ‖dz‖ / 2 * 2 ^ P ≤ δ) {hs : List HeadB} {last : BaseData}
    (hns : hs.map HeadB.n = List.range' 1 (N - 1)) (hh : ∀ h ∈ hs, h.Sound P c K)
    (hlast : last.1 = N) (hl : last.Sound P c) {p : Panel}
    (hok : panelTest P np K δ ρ M kk N q ord k C DZ hs last p = true) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    containsAt k p.value (zrD ord (c + ((t - 1 / 2 : ℝ) : ℂ) * dz)) ∧
    containsAt k p.derivative (zrD (ord + 1) (c + ((t - 1 / 2 : ℝ) : ℂ) * dz)) := by
  simp only [panelTest, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨hδρ, hq⟩, hσ⟩, ok0⟩, ok1⟩, bv⟩, bd⟩ := hok
  have hq0 : (0 : ℝ) < 2 ^ P := by positivity
  have hE : ∀ w : ℂ, ‖w - c‖ ≤ (ρ : ℝ) / 2 ^ P →
      ‖remE (2 * kk) N w‖ * 2 ^ P ≤ epsNum P np ρ kk N q C :=
    fun w hw => epsNum_sound hkk hN hq hC hσ hw
  have hσr : (q : ℝ) - 2 * kk ≤ c.re - (ρ : ℝ) / 2 ^ P := by
    have h1 : (C.re.lo : ℝ) ≤ c.re * 2 ^ P := Ball.lo_le hC.1
    have hσ' : ((q : ℝ) - 2 * kk) * 2 ^ P ≤ (C.re.lo : ℝ) - ρ := by exact_mod_cast hσ
    have e : (c.re - (ρ : ℝ) / 2 ^ P) * 2 ^ P = c.re * 2 ^ P - ρ := by
      rw [sub_mul, div_mul_cancel₀ _ hq0.ne']
    have : ((q : ℝ) - 2 * kk) * 2 ^ P ≤ (c.re - (ρ : ℝ) / 2 ^ P) * 2 ^ P := by
      rw [e]; linarith
    exact le_of_mul_le_mul_right this hq0
  obtain ⟨a0, hA0, e0⟩ := panel_sound hK (by omega : ord ≤ 2) hM hN hC hns hh hlast hl ok0
  obtain ⟨a1, hA1, e1⟩ := panel_sound hK (by omega : ord + 1 ≤ 2) hM hN hC hns hh hlast hl ok1
  have hrem : ∀ v : ℂ, ‖v‖ * 2 ^ P ≤ δ →
      ‖zrD ord (c + v) - zetaFinite N (qNPoly (2 * kk) N) ord (c + v)‖ * 2 ^ P ≤
        ((remBounds P ρ δ (epsNum P np ρ kk N q C) ord).1 : ℝ) ∧
      ‖zrD (ord + 1) (c + v) - zetaFinite N (qNPoly (2 * kk) N) (ord + 1) (c + v)‖ * 2 ^ P ≤
        ((remBounds P ρ δ (epsNum P np ρ kk N q C) ord).2 : ℝ) := by
    intro v hv
    obtain ⟨b0, b1, b2⟩ := rem_bounds hkk hN hq hσr hδρ hE hv
    obtain rfl | rfl : ord = 0 ∨ ord = 1 := by omega
    · exact ⟨b0, b1⟩
    · exact ⟨b1, b2⟩
  refine ⟨box_of_poly hA0 hDZ hδ (fun v hv => ?_) bv ht, box_of_poly hA1 hDZ hδ (fun v hv => ?_) bd ht⟩
  · have := tri2 (hrem v hv).1 (e0 v hv)
    push_cast
    exact this
  · have := tri2 (hrem v hv).2 (e1 v hv)
    push_cast
    exact this

end Topimatic.BoxCheck

