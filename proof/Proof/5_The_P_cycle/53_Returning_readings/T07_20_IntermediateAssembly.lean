/- Principal attachment: T7; location: Proof.
Used by the 33 anchors: none (outside the closure of the 33 anchors).
Role: support of T7, attached to its link of the schema path; not a proved step of the path. -/
import Proof.«5_The_P_cycle».«53_Returning_readings».T07_19_IntermediateSmooth
import Proof.«5_The_P_cycle».«53_Returning_readings».T07_18_TightAssembly
import Proof.«5_The_P_cycle».«51_Barrier_for_upper_bounds».T04_01_PropositionN

/-! The intermediate regime with two packets: two tight packets, far from each other, above an
explicit height. The prime form is nonnegative, for arbitrary signs, with no hypothesis on the
zeros.

Attachment: T7 (the smoothed density computed by the primes is nonnegative) and T10 (the pivot of each new
term), extension of the proven domain of the edge AF (T15 → T16); tools T13 (moments) and T16
(Binet bound, prime series). No equivalence: a right-hand side on a domain.

* `Gap`, `Cut`, `Kc2`, `Lstar2`, `Height`: the gap between packets, the cut, the constant
  to dominate, the threshold of the logarithm, the height; all explicit;
* `eps_le_half`: beyond the gap, the cross term weighs at most one half;
* `tail_le`: the archimedean tail of each packet weighs at most `S√π/8`;
* `form_two_ge`: `((S√π/8π)·(L − aPsi − 1) − Kc2)·(N(x) + N(y)) ≤ quad`, `L = log(a/2) − 1/a`;
* `two_packets`: **`XorBlock S (Sum.elim cx cy)`** as soon as `Gap ≤ |c₀ − c₀'|` and
  `Height ≤ c₀, c₀'`.

Limits: `Gap` and `Height` are very large and not optimised; only the charge is bounded
(the blessing is discarded), so the barrier of T4 is not crossed. -/

noncomputable section

open Matrix Topimatic

namespace Topimatic.IntermediateBlocks

open ConePinch ApproxPinchZeta TranslateCombination ClauseC XorTight TightMoments TightCharge ArchTight
open EmergenceReturn RigidityFull SmoothPart

/-! ## The constants -/

/-- The sum of the factorials of the two cardinalities. -/
def Fd (dx dy : ℕ) : ℝ := (dx.factorial : ℝ) + (dy.factorial : ℝ)

/-- **The gap** between the two windows beyond which the cross term weighs at most one half. -/
def Gap (S r : ℝ) (dx dy : ℕ) : ℝ :=
  S * Real.sqrt 2
    * (2 * (lam S r dx + lam S r dy) + (lam S r dx * lam S r dy + 2 * Fd dx dy) + 1)

/-- The near/far cut of the archimedean place, common to both packets. -/
def Cut (S r : ℝ) (dx dy : ℕ) : ℝ :=
  4 * Real.sqrt 2 * (lam S r dx + lam S r dy) + (lam S r dx + lam S r dy) ^ 2
    + 16 * Fd dx dy + 1

/-- The coefficient of the prime charge of a packet of `d` terms. -/
def Cch (S r : ℝ) (d : ℕ) : ℝ :=
  S / Real.sqrt Real.pi
    * ((d.factorial : ℝ) * Real.exp (5 * lam S r d ^ 2) * primeB (S / Real.sqrt 2))

/-- The constant that the archimedean place must dominate. -/
def Kc2 (S r : ℝ) (dx dy : ℕ) : ℝ :=
  Pmax S r dx + Pmax S r dy + 3 / 2 * (S / (2 * Real.sqrt Real.pi) * |Real.log Real.pi|)
    + 3 / 2 * (Cch S r dx + Cch S r dy)

/-- The threshold of the logarithm. -/
def Lstar2 (S r : ℝ) (dx dy : ℕ) : ℝ :=
  aPsi + 1 + 8 * Real.pi * Kc2 S r dx dy / (S * Real.sqrt Real.pi)

/-- **The height** above which two far-apart packets form a nonnegative block. -/
def Height (S r : ℝ) (dx dy : ℕ) : ℝ :=
  Cut S r dx dy * S + 2 * Real.exp (Lstar2 S r dx dy + 1 / 2)

lemma Fd_ge (dx dy : ℕ) : 2 ≤ Fd dx dy := by
  have h1 : (1 : ℝ) ≤ (dx.factorial : ℝ) := by exact_mod_cast dx.factorial_pos
  have h2 : (1 : ℝ) ≤ (dy.factorial : ℝ) := by exact_mod_cast dy.factorial_pos
  unfold Fd; linarith

lemma Cch_nonneg {S : ℝ} (hS : 0 < S) (r : ℝ) (d : ℕ) : 0 ≤ Cch S r d := by
  unfold Cch
  exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (primeB_nonneg _))

lemma Kc2_nonneg {S : ℝ} (hS : 0 < S) (r : ℝ) (dx dy : ℕ) : 0 ≤ Kc2 S r dx dy := by
  unfold Kc2
  have h1 := Pmax_nonneg S r dx
  have h2 := Pmax_nonneg S r dy
  have h3 : 0 ≤ S / (2 * Real.sqrt Real.pi) * |Real.log Real.pi| := by positivity
  have h4 := Cch_nonneg hS r dx
  have h5 := Cch_nonneg hS r dy
  linarith

lemma Lstar2_nonneg {S : ℝ} (hS : 0 < S) (r : ℝ) (dx dy : ℕ) : 0 ≤ Lstar2 S r dx dy := by
  unfold Lstar2
  have h1 := binet_aPsi_nonneg
  have h2 : 0 ≤ 8 * Real.pi * Kc2 S r dx dy / (S * Real.sqrt Real.pi) :=
    div_nonneg (mul_nonneg (by positivity) (Kc2_nonneg hS r dx dy)) (by positivity)
  linarith

/-! ## The two thresholds -/

/-- The quadratic shared by the gap and the cut. -/
lemma quad_gap {g Λ t : ℝ} (hΛ : 0 ≤ Λ) (ht : 0 ≤ t) (hg : 2 * Λ + t + 1 ≤ g) :
    -g ^ 2 / 2 + g * Λ ≤ -t := by
  nlinarith [mul_nonneg hΛ (sub_nonneg.mpr (show 2 * Λ ≤ g by linarith)),
    mul_nonneg (show 0 ≤ g - 2 * Λ - (t + 1) by linarith)
      (show 0 ≤ g - 2 * Λ + (t + 1) by linarith), sq_nonneg t]

lemma exp_neg_le_inv {G : ℝ} (hG : 0 < G) : Real.exp (-G) ≤ 1 / G := by
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le hG (by linarith [Real.add_one_le_exp G])

/-- **Beyond the gap, the cross term weighs at most one half.** -/
theorem eps_le_half {S r : ℝ} (hS : 0 < S) (hr : 0 ≤ r) (dx dy : ℕ) {δ : ℝ}
    (hδ : 2 * (lam S r dx + lam S r dy) + (lam S r dx * lam S r dy + 2 * Fd dx dy) + 1 ≤ |δ|) :
    eps S r dx dy δ ≤ 1 / 2 := by
  have hlx := lam_nonneg hS hr dx
  have hly := lam_nonneg hS hr dy
  have hF := Fd_ge dx dy
  have hq := quad_gap (g := |δ|) (Λ := lam S r dx + lam S r dy)
    (t := lam S r dx * lam S r dy + 2 * Fd dx dy) (by linarith)
    (by nlinarith [mul_nonneg hlx hly]) hδ
  have hexp : gapE S r dx dy δ ≤ Real.exp (-(2 * Fd dx dy)) := by
    unfold gapE
    rw [Real.exp_le_exp, ← sq_abs δ]
    linarith
  have hinv := exp_neg_le_inv (show 0 < 2 * Fd dx dy by linarith)
  unfold eps
  change gapE S r dx dy δ * Fd dx dy ≤ 1 / 2
  calc gapE S r dx dy δ * Fd dx dy ≤ 1 / (2 * Fd dx dy) * Fd dx dy :=
        mul_le_mul_of_nonneg_right (hexp.trans hinv) (by linarith)
    _ = 1 / 2 := by field_simp

/-- **The archimedean tail of a packet weighs at most `S√π/8`.** -/
theorem tail_le {S r : ℝ} (hS : 0 < S) (hr : 0 ≤ r) (d : ℕ) {D G : ℝ}
    (hG : 16 * (d.factorial : ℝ) ≤ G)
    (hD : 4 * Real.sqrt 2 * lam S r d + lam S r d ^ 2 + G + 1 ≤ D) :
    tailM S r D d * Real.sqrt (Real.pi / (1 / (2 * S ^ 2))) ≤ S * Real.sqrt Real.pi / 8 := by
  set l := lam S r d with hl
  have hl0 : 0 ≤ l := lam_nonneg hS hr d
  have hF0 : (0 : ℝ) < (d.factorial : ℝ) := by exact_mod_cast d.factorial_pos
  have hG0 : 0 < G := by linarith
  have hs2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hq := quad_gap (g := D) (Λ := 2 * Real.sqrt 2 * l) (t := l ^ 2 + G) (by positivity)
    (by positivity) (by linarith)
  have hexp : Real.exp (l ^ 2 - D * (D / 2 - 2 * Real.sqrt 2 * l)) ≤ 1 / (16 * (d.factorial : ℝ)) := by
    have h1 : Real.exp (l ^ 2 - D * (D / 2 - 2 * Real.sqrt 2 * l)) ≤ Real.exp (-G) :=
      Real.exp_le_exp.mpr (by linarith)
    exact (h1.trans (exp_neg_le_inv hG0)).trans (one_div_le_one_div_of_le (by positivity) hG)
  have hsqrt : Real.sqrt (Real.pi / (1 / (2 * S ^ 2))) ≤ 2 * S * Real.sqrt Real.pi := by
    rw [show Real.pi / (1 / (2 * S ^ 2)) = 2 * S ^ 2 * Real.pi by field_simp]
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le]
    nlinarith [mul_pos (pow_pos hS 2) Real.pi_pos]
  unfold tailM
  rw [← hl]
  calc (d.factorial : ℝ) * Real.exp (l ^ 2 - D * (D / 2 - 2 * Real.sqrt 2 * l))
        * Real.sqrt (Real.pi / (1 / (2 * S ^ 2)))
      ≤ (d.factorial : ℝ) * (1 / (16 * (d.factorial : ℝ))) * (2 * S * Real.sqrt Real.pi) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hexp hF0.le) hsqrt (Real.sqrt_nonneg _)
          (by positivity)
    _ = S * Real.sqrt Real.pi / 8 := by field_simp; ring

/-! ## The form on two packets -/

variable {m n : Type*} [Fintype m] [Fintype n]

/-- **The prime form on two far-apart tight packets, bounded below by the sum of the norms.**
All signs, no hypothesis on the zeros. -/
theorem form_two_ge {S r D' a : ℝ} (hS : 0 < S) (hr : 0 ≤ r) (cx : m → ℝ) (cy : n → ℝ)
    (c₀ c₀' : ℝ) (hx : ∀ i, |cx i - c₀| ≤ r) (hy : ∀ j, |cy j - c₀'| ≤ r)
    (hDx : 4 * Real.sqrt 2 * lam S r (Fintype.card m) ≤ D')
    (hDy : 4 * Real.sqrt 2 * lam S r (Fintype.card n) ≤ D')
    (ha : 2 ≤ a) (hax : a ≤ c₀ - D' * S) (hay : a ≤ c₀' - D' * S)
    (hL : 0 ≤ Real.log (a / 2) - 1 / a)
    (heps : eps S r (Fintype.card m) (Fintype.card n) ((c₀ - c₀') / (S * Real.sqrt 2)) ≤ 1 / 2)
    (htx : tailM S r D' (Fintype.card m) * Real.sqrt (Real.pi / (1 / (2 * S ^ 2)))
      ≤ S * Real.sqrt Real.pi / 8)
    (hty : tailM S r D' (Fintype.card n) * Real.sqrt (Real.pi / (1 / (2 * S ^ 2)))
      ≤ S * Real.sqrt Real.pi / 8)
    (x : m → ℝ) (y : n → ℝ) :
    (S * Real.sqrt Real.pi / (8 * Real.pi) * (Real.log (a / 2) - 1 / a - aPsi - 1)
        - Kc2 S r (Fintype.card m) (Fintype.card n)) * (geoNorm S cx x + geoNorm S cy y)
      ≤ quad (primeMatrix S (Sum.elim cx cy)) (Sum.elim x y) := by
  have hNx := geoNorm_nonneg hS cx x
  have hNy := geoNorm_nonneg hS cy y
  set ε : ℝ := eps S r (Fintype.card m) (Fintype.card n) ((c₀ - c₀') / (S * Real.sqrt 2))
    with hε
  have hcr : ∀ (a : m → ℝ) (b : n → ℝ),
      2 * |cross S cx cy a b| ≤ ε * (geoNorm S cx a + geoNorm S cy b) :=
    fun a b => cross_eps hS hr cx cy c₀ c₀' hx hy a b
  set Nx : ℝ := geoNorm S cx x with hNxd
  set Ny : ℝ := geoNorm S cy y with hNyd
  set Nt : ℝ := geoNorm S (Sum.elim cx cy) (Sum.elim x y) with hNt
  have hP : 0 ≤ Nx + Ny := by linarith
  -- the norm of the block
  have hNge : (Nx + Ny) / 2 ≤ Nt := by
    have h := norm_ge hcr x y
    nlinarith [mul_nonneg (sub_nonneg.mpr heps) hP]
  have hNle : Nt ≤ 3 / 2 * (Nx + Ny) := by
    have h := norm_le hcr x y
    nlinarith [mul_nonneg (sub_nonneg.mpr heps) hP]
  -- the prime charge
  have hCh : Charge S (Sum.elim cx cy) (Sum.elim x y)
      ≤ 3 / 2 * (Cch S r (Fintype.card m) + Cch S r (Fintype.card n)) * (Nx + Ny) := by
    have h := Charge_two_le hS hcr x y
    have h1 : Charge S cx x ≤ Cch S r (Fintype.card m) * Nx :=
      Charge_tight_le hS hr cx x c₀ hx
    have h2 : Charge S cy y ≤ Cch S r (Fintype.card n) * Ny :=
      Charge_tight_le hS hr cy y c₀' hy
    have h3 := Charge_nonneg hS cx x
    have h4 := Charge_nonneg hS cy y
    have h5 := mul_nonneg (Cch_nonneg hS r (Fintype.card m)) hNy
    have h6 := mul_nonneg (Cch_nonneg hS r (Fintype.card n)) hNx
    nlinarith [mul_nonneg (sub_nonneg.mpr heps) (add_nonneg h3 h4)]
  -- the poles
  have hpole : -((Pmax S r (Fintype.card m) + Pmax S r (Fintype.card n)) * (Nx + Ny))
      ≤ ∑ i, ∑ j, Sum.elim x y i * Sum.elim x y j * geo S (Sum.elim cx cy) i j
        * poleTerm S ((Sum.elim cx cy i + Sum.elim cx cy j) / 2) := by
    have h := (abs_le.mp (pole_two hS hr cx cy c₀ c₀' hx hy x y)).1
    have h1 := mul_le_mul_of_nonneg_right (poleCoef_le hS hr c₀ (Fintype.card m)) hNx
    have h2 := mul_le_mul_of_nonneg_right (poleCoef_le hS hr c₀' (Fintype.card n)) hNy
    have h3 := mul_nonneg (Pmax_nonneg S r (Fintype.card m)) hNy
    have h4 := mul_nonneg (Pmax_nonneg S r (Fintype.card n)) hNx
    linarith
  -- the archimedean place
  set L : ℝ := Real.log (a / 2) - 1 / a with hLd
  set q : ℝ := S * Real.sqrt Real.pi with hq
  have hq0 : 0 < q := by positivity
  have hLb : 0 ≤ L + aPsi + 1 := by linarith [binet_aPsi_nonneg]
  have harch := arch_two hS hr cx cy c₀ c₀' hx hy hDx hDy ha hax hay x y
  rw [← hLd, ← hq, ← hNt, ← hNxd, ← hNyd] at harch
  have hA1 : L * (q * ((Nx + Ny) / 2)) ≤ L * (q * Nt) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hNge hq0.le) hL
  have hT : (2 * (tailM S r D' (Fintype.card m) * Nx) + 2 * (tailM S r D' (Fintype.card n) * Ny))
        * Real.sqrt (Real.pi / (1 / (2 * S ^ 2)))
      ≤ q / 4 * (Nx + Ny) := by
    have h1 := mul_le_mul_of_nonneg_right htx hNx
    have h2 := mul_le_mul_of_nonneg_right hty hNy
    linarith
  have hA2 := mul_le_mul_of_nonneg_left hT hLb
  have hπ : (0 : ℝ) < 1 / (2 * Real.pi) := by positivity
  have harch' : 1 / (2 * Real.pi)
        * (L * (q * ((Nx + Ny) / 2)) - (L + aPsi + 1) * (q / 4 * (Nx + Ny)))
      ≤ ∑ i, ∑ j, Sum.elim x y i * Sum.elim x y j
          * Real.exp (-((Sum.elim cx cy i - Sum.elim cx cy j) / 2) ^ 2 / S ^ 2)
          * archTerm S ((Sum.elim cx cy i + Sum.elim cx cy j) / 2) :=
    le_trans (mul_le_mul_of_nonneg_left (by linarith) hπ.le) harch
  have hcoef : 1 / (2 * Real.pi)
        * (L * (q * ((Nx + Ny) / 2)) - (L + aPsi + 1) * (q / 4 * (Nx + Ny)))
      = q / (8 * Real.pi) * (L - aPsi - 1) * (Nx + Ny) := by
    field_simp
    ring
  rw [hcoef] at harch'
  -- the smooth part and the form
  have hlis := smooth_split S (Sum.elim cx cy) (Sum.elim x y)
  rw [← hNt] at hlis
  have hlog : S / (2 * Real.sqrt Real.pi) * Real.log Real.pi * Nt
      ≤ 3 / 2 * (S / (2 * Real.sqrt Real.pi) * |Real.log Real.pi|) * (Nx + Ny) := by
    have h0 : 0 ≤ S / (2 * Real.sqrt Real.pi) := by positivity
    have hNt0 : 0 ≤ Nt := by linarith
    have h1 : S / (2 * Real.sqrt Real.pi) * Real.log Real.pi * Nt
        ≤ S / (2 * Real.sqrt Real.pi) * |Real.log Real.pi| * Nt :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_abs_self _) h0) hNt0
    have h2 := mul_le_mul_of_nonneg_left hNle
      (show 0 ≤ S / (2 * Real.sqrt Real.pi) * |Real.log Real.pi| by positivity)
    linarith
  have hquad := quad_ge_charge hS (Sum.elim cx cy) (Sum.elim x y)
  unfold Kc2
  linarith

/-! ## The theorem -/

/-- **Two tight packets, far apart, above the height**: the prime form is nonnegative on every
signed demand of the block. No hypothesis on the zeros. -/
theorem two_packets {S r : ℝ} (hS : 0 < S) (hr : 0 ≤ r) (cx : m → ℝ) (cy : n → ℝ)
    (c₀ c₀' : ℝ) (hx : ∀ i, |cx i - c₀| ≤ r) (hy : ∀ j, |cy j - c₀'| ≤ r)
    (hgap : Gap S r (Fintype.card m) (Fintype.card n) ≤ |c₀ - c₀'|)
    (hh : Height S r (Fintype.card m) (Fintype.card n) ≤ c₀)
    (hh' : Height S r (Fintype.card m) (Fintype.card n) ≤ c₀') :
    XorBlock S (Sum.elim cx cy) := by
  intro v
  rw [← Sum.elim_comp_inl_inr v]
  set x : m → ℝ := v ∘ Sum.inl
  set y : n → ℝ := v ∘ Sum.inr
  set dx := Fintype.card m with hdx
  set dy := Fintype.card n with hdy
  have hlx := lam_nonneg hS hr dx
  have hly := lam_nonneg hS hr dy
  have hF := Fd_ge dx dy
  have hs2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hσ : 0 < S * Real.sqrt 2 := by positivity
  -- the gap
  have heps : eps S r dx dy ((c₀ - c₀') / (S * Real.sqrt 2)) ≤ 1 / 2 := by
    refine eps_le_half hS hr dx dy ?_
    rw [abs_div, abs_of_pos hσ, le_div_iff₀ hσ]
    unfold Gap at hgap
    linarith
  -- the cut
  set D' : ℝ := Cut S r dx dy with hD'
  have hFx : 16 * (dx.factorial : ℝ) ≤ 16 * Fd dx dy := by
    have : (0 : ℝ) ≤ (dy.factorial : ℝ) := by positivity
    unfold Fd; linarith
  have hFy : 16 * (dy.factorial : ℝ) ≤ 16 * Fd dx dy := by
    have : (0 : ℝ) ≤ (dx.factorial : ℝ) := by positivity
    unfold Fd; linarith
  have hDx' : 4 * Real.sqrt 2 * lam S r dx + lam S r dx ^ 2 + 16 * Fd dx dy + 1 ≤ D' := by
    rw [hD']; unfold Cut
    nlinarith [mul_nonneg hs2 hly, mul_nonneg hlx hly, sq_nonneg (lam S r dy)]
  have hDy' : 4 * Real.sqrt 2 * lam S r dy + lam S r dy ^ 2 + 16 * Fd dx dy + 1 ≤ D' := by
    rw [hD']; unfold Cut
    nlinarith [mul_nonneg hs2 hlx, mul_nonneg hlx hly, sq_nonneg (lam S r dx)]
  have hDx : 4 * Real.sqrt 2 * lam S r dx ≤ D' := by nlinarith [sq_nonneg (lam S r dx)]
  have hDy : 4 * Real.sqrt 2 * lam S r dy ≤ D' := by nlinarith [sq_nonneg (lam S r dy)]
  have htx := tail_le hS hr dx hFx hDx'
  have hty := tail_le hS hr dy hFy hDy'
  -- the height
  set Ls : ℝ := Lstar2 S r dx dy with hLs
  have hLs0 : 0 ≤ Ls := Lstar2_nonneg hS r dx dy
  set a : ℝ := 2 * Real.exp (Ls + 1 / 2) with ha
  have hE : 1 ≤ Real.exp (Ls + 1 / 2) := Real.one_le_exp (by linarith)
  have ha2 : 2 ≤ a := by rw [ha]; linarith
  have hax : a ≤ c₀ - D' * S := by unfold Height at hh; linarith
  have hay : a ≤ c₀' - D' * S := by unfold Height at hh'; linarith
  have hlog : Real.log (a / 2) = Ls + 1 / 2 := by
    rw [ha, show 2 * Real.exp (Ls + 1 / 2) / 2 = Real.exp (Ls + 1 / 2) by ring, Real.log_exp]
  have hinv : 1 / a ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) ha2
  have hLL : Ls ≤ Real.log (a / 2) - 1 / a := by rw [hlog]; linarith
  have h := form_two_ge hS hr cx cy c₀ c₀' hx hy hDx hDy ha2 hax hay (hLs0.trans hLL) heps
    htx hty x y
  refine le_trans (mul_nonneg ?_ (add_nonneg (geoNorm_nonneg hS cx x) (geoNorm_nonneg hS cy y))) h
  -- the coefficient
  set q : ℝ := S * Real.sqrt Real.pi with hq
  have hq0 : 0 < q := by positivity
  have hK := Kc2_nonneg hS r dx dy
  have h1 : q / (8 * Real.pi) * (Ls - aPsi - 1) = Kc2 S r dx dy := by
    rw [hLs]; unfold Lstar2
    rw [← hq]
    field_simp
    ring
  have h2 : q / (8 * Real.pi) * (Ls - aPsi - 1)
      ≤ q / (8 * Real.pi) * (Real.log (a / 2) - 1 / a - aPsi - 1) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

end Topimatic.IntermediateBlocks

