/- Second Hand (cycle C, reception); edge served: A10 (soundness of a checked reading), with T15 for
the panels of Alicia's Hand.
Principal attachment: A10; location: Proof.
Used by the 33 anchors: none.
Box check, step 8: one piece. The four sides of the contour, each with its data computed once and
its panels reached by progression; the Boolean test of a whole cut against its boxes, and its
soundness: the boxes hold `(s-1)ζ(s)` (or its derivative) and the next derivative on every panel
of the contour, and the declared enclosure holds `1/(2π)`. -/
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_36_BoxSoundnessAssembly
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_37_PiThirtyDigits

open Set Filter Topology

namespace Topimatic.BoxCheck
open Topimatic.AliciaContourPiece Topimatic.ScaledPieces Topimatic.AliciaContourPanels
  Topimatic.AliciaVerificationRectangle EulerMaclaurin

/-- The parameters of the evaluator. None of them is trusted: the test is sound for every value. -/
structure Params where
  /-- bits of the fixed point -/
  P : ℕ
  /-- terms of the exponential around a centre -/
  K : ℕ
  /-- cut of Euler–Maclaurin -/
  N : ℕ
  /-- half the order of Euler–Maclaurin -/
  kk : ℕ
  /-- terms of the partial sums of `ζ(2j)` -/
  M : ℕ
  /-- terms of the exponential series -/
  d : ℕ
  /-- squarings of the exponential at the start of a side -/
  k₀ : ℕ
  /-- squarings of the exponential for the step of a side -/
  k₁ : ℕ
  /-- numerator over `2^P` of the radius of the disc of the remainder -/
  ρ : ℕ
  /-- terms of the series of the logarithm -/
  nl : ℕ
  /-- precision index of `π` (`0`: the ball from 20 decimals) -/
  np : ℕ
  deriving DecidableEq

/-! ### The logarithm of a natural number

`log 2` is taken as `log(4/3) + log(3/2)`: both arguments of `logSmall` stay strictly inside its
domain `|x| ≤ 1/2` (at `x = 1/2` exactly, the test of `logSmall` never passes). -/

/-- `log 2 = -log(1 - 1/4) - log(1 - 1/3)`. -/
def log2B (P n : ℕ) : Ball := badd (logSmall P n (ratBall P 4 3)) (logSmall P n (ratBall P 3 2))

def log2BOk (P : ℕ) : Bool := logSmallOk P (ratBall P 4 3) && logSmallOk P (ratBall P 3 2)

theorem log2B_sound {P n : ℕ} (hok : log2BOk P = true) : (log2B P n).Contains P (Real.log 2) := by
  simp only [log2BOk, Bool.and_eq_true] at hok
  have h1 := logSmall_sound (n := n)
    (ratBall_sound P (a := 4) (b := 3) (by norm_num) (by norm_num)) hok.1
  have h2 := logSmall_sound (n := n)
    (ratBall_sound P (a := 3) (b := 2) (by norm_num) (by norm_num)) hok.2
  have hsum := badd_sound h1 h2
  convert hsum using 1
  have e1 : (1 : ℝ) - (((4 : ℕ) : ℝ) - ((3 : ℕ) : ℝ)) / ((4 : ℕ) : ℝ) = 3 / 4 := by norm_num
  have e2 : (1 : ℝ) - (((3 : ℕ) : ℝ) - ((2 : ℕ) : ℝ)) / ((3 : ℕ) : ℝ) = 2 / 3 := by norm_num
  rw [e1, e2, ← Real.log_inv, ← Real.log_inv, ← Real.log_mul (by norm_num) (by norm_num)]
  norm_num

/-- `log m` for `m ≥ 1`: with `k = log₂ m`, `log m = k log 2 - log(1 - (m - 2^k)/m)`. -/
def logNatB (P n m : ℕ) : Ball :=
  badd (bmul P ⟨false, Nat.log2 m * 2 ^ P, 0⟩ (log2B P n))
    (logSmall P n (ratBall P m (2 ^ Nat.log2 m)))

def logNatBOk (P m : ℕ) : Bool := log2BOk P && logSmallOk P (ratBall P m (2 ^ Nat.log2 m))

theorem logNatB_sound {P n m : ℕ} (hm : 1 ≤ m) (hok : logNatBOk P m = true) :
    (logNatB P n m).Contains P (Real.log m) := by
  simp only [logNatBOk, Bool.and_eq_true] at hok
  have hm0 : 0 < m := hm
  have hk : 2 ^ Nat.log2 m ≤ m := Nat.log2_self_le (by omega)
  have h2 := log2B_sound (n := n) hok.1
  have hm' := logSmall_sound (n := n) (ratBall_sound P hm0 hk) hok.2
  have hk0 : ((⟨false, Nat.log2 m * 2 ^ P, 0⟩ : Ball)).Contains P (Nat.log2 m : ℝ) := by
    simp [Ball.Contains, Ball.mid]
  have hsum := badd_sound (bmul_sound hk0 h2) hm'
  convert hsum using 1
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
  have e2 : (1 : ℝ) - ((m : ℝ) - ((2 ^ Nat.log2 m : ℕ) : ℝ)) / m = (2 : ℝ) ^ Nat.log2 m / m := by
    field_simp
    push_cast
    ring
  rw [e2, Real.log_div (by positivity) hmR.ne', Real.log_pow]
  ring

/-- The data of a base for a whole side, with `nl` terms of the logarithm. -/
def sideBaseB (P K d k₀ k₁ nl : ℕ) (S₀ H : CBall) (n : ℕ) : SideBase :=
  ⟨n, logNatB P nl n, expB P (logNatB P nl n) 0 K ⟨false, 2 ^ P, 0⟩,
    npow P d k₀ (logNatB P nl n) S₀, npow P d k₁ (logNatB P nl n) H⟩

/-- The tests that make the side data sound. -/
def sideBaseBOk (P k₀ k₁ nl : ℕ) (S₀ H : CBall) (n : ℕ) : Bool :=
  logNatBOk P n && npowOk P k₀ (logNatB P nl n) S₀ && npowOk P k₁ (logNatB P nl n) H

theorem sideBaseB_sound {P K d k₀ k₁ nl : ℕ} (hd : 0 < d) {S₀ H : CBall} {s₀ h : ℂ}
    (hS : S₀.Contains P s₀) (hH : H.Contains P h) {n : ℕ} (hn : 1 ≤ n)
    (hok : sideBaseBOk P k₀ k₁ nl S₀ H n = true) :
    (sideBaseB P K d k₀ k₁ nl S₀ H n).Sound P s₀ h K := by
  simp only [sideBaseBOk, Bool.and_eq_true] at hok
  have hL := logNatB_sound (n := nl) hn hok.1.1
  exact ⟨hn, hL, expB_sound0 hL, npow_sound hn hL hS hd hok.1.2, npow_sound hn hL hH hd hok.2⟩

/-! ### Rational numbers as balls -/

/-- A rational as a ball of radius one unit. -/
def qBall (P : ℕ) (x : ℚ) : Ball := ⟨decide (x.num < 0), x.num.natAbs * 2 ^ P / x.den, 1⟩

theorem qBall_sound (P : ℕ) (x : ℚ) : (qBall P x).Contains P (x : ℝ) := by
  have hd : 0 < x.den := x.den_pos
  obtain ⟨lo, hi⟩ := natDiv_real (x.num.natAbs * 2 ^ P) x.den hd
  have hd' : (0 : ℝ) < x.den := by exact_mod_cast hd
  have hx : (x : ℝ) = (x.num : ℝ) / x.den := Rat.cast_def x
  have hna : ((x.num.natAbs : ℕ) : ℝ) = |(x.num : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  have e : ((x.num.natAbs * 2 ^ P : ℕ) : ℝ) / (x.den : ℝ) = |(x : ℝ)| * 2 ^ P := by
    rw [hx, abs_div, abs_of_pos hd', Nat.cast_mul, Nat.cast_pow, hna]
    push_cast
    ring
  rw [e] at lo hi
  have hrad : ((qBall P x).rad : ℝ) = 1 := by
    show (((1 : ℕ) : ℝ)) = 1
    norm_num
  unfold Ball.Contains
  by_cases hn : x.num < 0
  · have hneg : (x : ℝ) < 0 := by
      rw [hx]; exact div_neg_of_neg_of_pos (by exact_mod_cast hn) hd'
    have hm : (qBall P x).mid = -((x.num.natAbs * 2 ^ P / x.den : ℕ) : ℤ) :=
      if_pos (decide_eq_true hn)
    rw [hm, hrad, Int.cast_neg, Int.cast_natCast, abs_le]
    rw [abs_of_neg hneg] at lo hi
    constructor <;> linarith
  · have hpos : (0 : ℝ) ≤ x := by
      rw [hx]; exact div_nonneg (by exact_mod_cast not_lt.mp hn) hd'.le
    have hm : (qBall P x).mid = ((x.num.natAbs * 2 ^ P / x.den : ℕ) : ℤ) :=
      if_neg (fun h => hn (of_decide_eq_true h))
    rw [hm, hrad, Int.cast_natCast, abs_le]
    rw [abs_of_nonneg hpos] at lo hi
    constructor <;> linarith

/-! ### The enclosure of `1/(2π)` at the precision of the test -/

/-- Test of a declared enclosure `[lo, hi]` of `1/(2π)` against the ball of `1/π` of the
evaluator. -/
def piOkP (P np : ℕ) (lo hi : ℚ) : Bool :=
  decide (lo * 2 ^ (P + 1) ≤ ((invPiBall P np).lo : ℚ)) &&
    decide (((invPiBall P np).hi : ℚ) ≤ hi * 2 ^ (P + 1))

theorem piOkP_sound {P np : ℕ} {lo hi : ℚ} (h : piOkP P np lo hi = true) :
    (lo : ℝ) ≤ 1 / (2 * Real.pi) ∧ 1 / (2 * Real.pi) ≤ hi := by
  simp only [piOkP, Bool.and_eq_true, decide_eq_true_eq] at h
  have hq : (0 : ℝ) < 2 ^ P := by positivity
  have hb := invPiBall_sound (np := np) P
  have l := Ball.lo_le hb
  have u := Ball.le_hi hb
  have h1 : (lo : ℝ) * 2 ^ (P + 1) ≤ ((invPiBall P np).lo : ℝ) := by exact_mod_cast h.1
  have h2 : ((invPiBall P np).hi : ℝ) ≤ (hi : ℝ) * 2 ^ (P + 1) := by exact_mod_cast h.2
  have e : 1 / (2 * Real.pi) = 1 / Real.pi / 2 := by
    have := Real.pi_pos
    field_simp
  rw [pow_succ] at h1 h2
  rw [e]
  constructor
  · rw [le_div_iff₀ (by norm_num)]
    have : ((lo : ℝ) * 2) * 2 ^ P ≤ (1 / Real.pi) * 2 ^ P := by linarith
    exact le_of_mul_le_mul_right this hq
  · rw [div_le_iff₀ (by norm_num)]
    have : (1 / Real.pi) * 2 ^ P ≤ ((hi : ℝ) * 2) * 2 ^ P := by linarith
    exact le_of_mul_le_mul_right this hq

/-- The complex number with rational coordinates. -/
def qc (x y : ℚ) : ℂ := ⟨(x : ℝ), (y : ℝ)⟩

def qCBall (P : ℕ) (x y : ℚ) : CBall := ⟨qBall P x, qBall P y⟩

theorem qCBall_sound (P : ℕ) (x y : ℚ) : (qCBall P x y).Contains P (qc x y) :=
  ⟨qBall_sound P x, qBall_sound P y⟩

/-! ### One side: the data of each base follows the panels -/

/-- Advance the data of a base by one panel. -/
def SideBase.next (P : ℕ) (b : SideBase) : SideBase := ⟨b.n, b.L, b.E, cmul P b.Z₀ b.S, b.S⟩

theorem SideBase.next_sound {P K : ℕ} {s₀ h : ℂ} {b : SideBase} (hb : b.Sound P s₀ h K) :
    (b.next P).Sound P (s₀ + h) h K := by
  refine ⟨hb.1, hb.2.1, hb.2.2.1, ?_, hb.2.2.2.2⟩
  have := cmul_sound hb.2.2.2.1 hb.2.2.2.2
  rw [← npow_add b.n hb.1] at this
  exact this

/-- The head data of a base at the current panel. -/
def SideBase.head (b : SideBase) : HeadB := ⟨b.n, b.Z₀, b.L, b.E⟩

theorem SideBase.head_sound {P K : ℕ} {s₀ h : ℂ} {b : SideBase} (hb : b.Sound P s₀ h K) :
    b.head.Sound P s₀ K := ⟨hb.1, hb.2.2.2.1, hb.2.1, hb.2.2.1⟩

/-- The data of the last base at the current panel. -/
def SideBase.base (b : SideBase) : BaseData := (b.n, b.Z₀, b.L)

theorem SideBase.base_sound {P K : ℕ} {s₀ h : ℂ} {b : SideBase} (hb : b.Sound P s₀ h K) :
    BaseData.Sound P s₀ b.base := ⟨hb.1, hb.2.2.2.1, hb.2.1⟩

theorem map_head_n (hs : List SideBase) : (hs.map SideBase.head).map HeadB.n = hs.map SideBase.n := by
  induction hs with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.map_cons, List.map_cons, ih]; rfl

theorem map_next_n (P : ℕ) (hs : List SideBase) :
    (hs.map (SideBase.next P)).map SideBase.n = hs.map SideBase.n := by
  induction hs with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.map_cons, List.map_cons, ih]; rfl

/-- The abscissa index of the remainder at a centre: the largest `q` with
`q - 2·kk ≤ Re c - ρ/2^P`. -/
def qOf (P ρ kk : ℕ) (C : CBall) : ℕ := ((C.re.lo - ρ) / 2 ^ P + 2 * kk).toNat

/-- The panels of one side, in order: test, then advance every base by one step. -/
def sideLoop (pr : Params) (ord k δ : ℕ) (H : CBall) :
    List SideBase → SideBase → CBall → List Panel → Bool
  | _, _, _, [] => true
  | hs, lb, C, p :: ps =>
    panelTest pr.P pr.np pr.K δ pr.ρ pr.M pr.kk pr.N (qOf pr.P pr.ρ pr.kk C) ord k C H
        (hs.map SideBase.head) lb.base p &&
      sideLoop pr ord k δ H (hs.map (SideBase.next pr.P)) (lb.next pr.P) (cadd C H) ps

theorem sideLoop_sound {pr : Params} {ord k δ : ℕ} {H : CBall} {h : ℂ} (hK : 0 < pr.K)
    (hord : ord ≤ 1) (hM : 1 ≤ pr.M) (hN : 1 ≤ pr.N) (hkk : pr.kk ≠ 0) (hH : H.Contains pr.P h)
    (hδ : ‖h‖ / 2 * 2 ^ pr.P ≤ δ) :
    ∀ (ps : List Panel) (hs : List SideBase) (lb : SideBase) (C : CBall) (c : ℂ),
      C.Contains pr.P c → hs.map SideBase.n = List.range' 1 (pr.N - 1) →
      (∀ b ∈ hs, b.Sound pr.P c h pr.K) → lb.n = pr.N → lb.Sound pr.P c h pr.K →
      sideLoop pr ord k δ H hs lb C ps = true →
      ∀ (i : ℕ) (hi : i < ps.length) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
        containsAt k ps[i].value (zrD ord (c + (i : ℂ) * h + ((t - 1 / 2 : ℝ) : ℂ) * h)) ∧
        containsAt k ps[i].derivative
          (zrD (ord + 1) (c + (i : ℂ) * h + ((t - 1 / 2 : ℝ) : ℂ) * h)) := by
  intro ps
  induction ps with
  | nil => intro _ _ _ _ _ _ _ _ _ _ i hi; simp at hi
  | cons p ps ih =>
    intro hs lb C c hC hns hh hln hl hok i hi t ht
    simp only [sideLoop, Bool.and_eq_true] at hok
    cases i with
    | zero =>
      have key := panelTest_sound hK hord hM hN hkk hC hH hδ (hs := hs.map SideBase.head)
        (last := lb.base) ((map_head_n hs).trans hns)
        (fun b hb => by
          obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hb
          exact SideBase.head_sound (hh b' hb'))
        hln (SideBase.base_sound hl) hok.1 ht
      have e : c + ((0 : ℕ) : ℂ) * h = c := by push_cast; ring
      simp only [List.getElem_cons_zero]
      rw [e]
      exact key
    | succ i =>
      have key := ih (hs.map (SideBase.next pr.P)) (lb.next pr.P) (cadd C H) (c + h)
        (cadd_sound hC hH) ((map_next_n pr.P hs).trans hns)
        (fun b hb => by
          obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hb
          exact SideBase.next_sound (hh b' hb'))
        hln (SideBase.next_sound hl) hok.2 i (by simpa using hi) t ht
      have e : c + ((i + 1 : ℕ) : ℂ) * h = c + h + (i : ℂ) * h := by push_cast; ring
      simp only [List.getElem_cons_succ]
      rw [e]
      exact key

theorem map_n_sideBase (P K d k₀ k₁ nl : ℕ) (S₀ H : CBall) (l : List ℕ) :
    (l.map (sideBaseB P K d k₀ k₁ nl S₀ H)).map SideBase.n = l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.map_cons, ih]; rfl

/-- The test of one side, from its start `(sx, sy)` and its step `(hx, hy)`. -/
def sideOk (pr : Params) (ord k : ℕ) (sx sy hx hy : ℚ) (ps : List Panel) : Bool :=
  ((List.range' 1 pr.N).all fun n =>
      sideBaseBOk pr.P pr.k₀ pr.k₁ pr.nl (qCBall pr.P (sx + hx / 2) (sy + hy / 2)) (qCBall pr.P hx hy) n) &&
    sideLoop pr ord k (cnormUB (qCBall pr.P hx hy) / 2 + 1) (qCBall pr.P hx hy)
      ((List.range' 1 (pr.N - 1)).map (sideBaseB pr.P pr.K pr.d pr.k₀ pr.k₁ pr.nl
        (qCBall pr.P (sx + hx / 2) (sy + hy / 2)) (qCBall pr.P hx hy)))
      (sideBaseB pr.P pr.K pr.d pr.k₀ pr.k₁ pr.nl
        (qCBall pr.P (sx + hx / 2) (sy + hy / 2)) (qCBall pr.P hx hy) pr.N)
      (qCBall pr.P (sx + hx / 2) (sy + hy / 2)) ps

theorem sideOk_sound {pr : Params} {ord k : ℕ} (hK : 0 < pr.K) (hord : ord ≤ 1) (hM : 1 ≤ pr.M)
    (hN : 1 ≤ pr.N) (hkk : pr.kk ≠ 0) (hd : 0 < pr.d) {sx sy hx hy : ℚ} {ps : List Panel}
    (hok : sideOk pr ord k sx sy hx hy ps = true) (i : ℕ) (hi : i < ps.length) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    containsAt k ps[i].value (zrD ord (qc sx sy + ((i + t : ℝ) : ℂ) * qc hx hy)) ∧
    containsAt k ps[i].derivative (zrD (ord + 1) (qc sx sy + ((i + t : ℝ) : ℂ) * qc hx hy)) := by
  simp only [sideOk, Bool.and_eq_true, List.all_eq_true] at hok
  obtain ⟨hall, hloop⟩ := hok
  have hq : (0 : ℝ) < 2 ^ pr.P := by positivity
  have hC := qCBall_sound pr.P (sx + hx / 2) (sy + hy / 2)
  have hH := qCBall_sound pr.P hx hy
  have hδ : ‖qc hx hy‖ / 2 * 2 ^ pr.P ≤ ((cnormUB (qCBall pr.P hx hy) / 2 + 1 : ℕ) : ℝ) := by
    have h1 := norm_le_of_contains hH
    obtain ⟨_, h2⟩ := natDiv_real (cnormUB (qCBall pr.P hx hy)) 2 (by norm_num)
    push_cast at h2 ⊢
    linarith
  have hsound : ∀ n, 1 ≤ n → n ≤ pr.N → (sideBaseB pr.P pr.K pr.d pr.k₀ pr.k₁ pr.nl
      (qCBall pr.P (sx + hx / 2) (sy + hy / 2)) (qCBall pr.P hx hy) n).Sound pr.P
        (qc (sx + hx / 2) (sy + hy / 2)) (qc hx hy) pr.K := fun n h1 h2 =>
    sideBaseB_sound hd hC hH h1 (hall n (List.mem_range'_1.mpr ⟨h1, by omega⟩))
  have key := sideLoop_sound hK hord hM hN hkk hH hδ ps _ _ _ _ hC
    (map_n_sideBase _ _ _ _ _ _ _ _ _)
    (fun b hb => by
      obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hb
      obtain ⟨h1, h2⟩ := List.mem_range'_1.mp hn
      exact hsound n h1 (by omega))
    rfl (hsound pr.N hN le_rfl) hloop i hi t ht
  have e : qc (sx + hx / 2) (sy + hy / 2) + (i : ℂ) * qc hx hy + ((t - 1 / 2 : ℝ) : ℂ) * qc hx hy =
      qc sx sy + ((i + t : ℝ) : ℂ) * qc hx hy := by
    apply Complex.ext <;> simp [qc] <;> ring
  rw [e] at key
  exact key

/-! ### From a side to its segments -/

theorem forall₂_ofFn {α β : Type*} {R : α → β → Prop} :
    ∀ {n : ℕ} (l : List α) (f : Fin n → β), l.length = n →
      (∀ (i : ℕ) (hi : i < l.length) (hin : i < n), R l[i] (f ⟨i, hin⟩)) →
      List.Forall₂ R l (List.ofFn f) := by
  intro n l
  induction l generalizing n with
  | nil =>
    intro f hl _
    obtain rfl : n = 0 := hl.symm
    rw [List.ofFn_zero]
    exact List.Forall₂.nil
  | cons a l ih =>
    intro f hl h
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨l.length, by rw [← hl, List.length_cons]⟩
    rw [List.ofFn_succ]
    refine List.Forall₂.cons (h 0 (by simp) (by omega)) ?_
    refine ih (fun i => f i.succ) (by simpa using hl) fun i hi hin => ?_
    exact h (i + 1) (by simpa using hi) (by omega)

theorem forall₂_append' {α β : Type*} {R : α → β → Prop} {l₁ l₂ : List α} {m₁ m₂ : List β}
    (h₁ : List.Forall₂ R l₁ m₁) (h₂ : List.Forall₂ R l₂ m₂) :
    List.Forall₂ R (l₁ ++ l₂) (m₁ ++ m₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons a _ ih => exact List.Forall₂.cons a ih

theorem parts_point {s : Segment} {n : ℕ} (hn : n ≠ 0) (j : ℕ) (t : ℝ) {h : ℂ}
    (hh : (n : ℂ) * h = s.dz) : (s.part n j).point t = s.start + ((j + t : ℝ) : ℂ) * h := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  simp only [Segment.part, Segment.point, grid]
  rw [← hh]
  push_cast
  field_simp
  ring

/-- The boxes of the panels of a side hold the function and its derivative at every point
`start + (i + t)·step` of panel `i`. -/
def SidePts (ord k : ℕ) (sx sy hx hy : ℚ) (ps : List Panel) : Prop :=
  ∀ (i : ℕ) (hi : i < ps.length) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
    containsAt k ps[i].value (zrD ord (qc sx sy + ((i + t : ℝ) : ℂ) * qc hx hy)) ∧
    containsAt k ps[i].derivative (zrD (ord + 1) (qc sx sy + ((i + t : ℝ) : ℂ) * qc hx hy))

theorem sidePts_of_sideOk {pr : Params} {ord k : ℕ} (hK : 0 < pr.K) (hord : ord ≤ 1)
    (hM : 1 ≤ pr.M) (hN : 1 ≤ pr.N) (hkk : pr.kk ≠ 0) (hd : 0 < pr.d) {sx sy hx hy : ℚ}
    {ps : List Panel} (hok : sideOk pr ord k sx sy hx hy ps = true) :
    SidePts ord k sx sy hx hy ps :=
  fun i hi _ ht => sideOk_sound hK hord hM hN hkk hd hok i hi ht

/-- **One side.** Pointwise facts on its panels make them sampled on its segments. -/
theorem side_sampled {ord k : ℕ} {sx sy hx hy : ℚ} {ps : List Panel}
    {s : Segment} {n : ℕ} (hn : 0 < n) (hlen : ps.length = n) (hstart : s.start = qc sx sy)
    (hdz : (n : ℂ) * qc hx hy = s.dz) (h : SidePts ord k sx sy hx hy ps) :
    List.Forall₂ (SampledAt k (zrD ord)) ps (s.parts n) := by
  unfold Segment.parts
  refine forall₂_ofFn ps _ hlen fun i hi hin => ?_
  intro t ht
  show containsAt k ps[i].value (zrD ord ((s.part n i).point t)) ∧
    containsAt k ps[i].derivative (zrD (ord + 1) ((s.part n i).point t))
  rw [parts_point hn.ne' i t hdz, hstart]
  exact h i hi t ht

/-! ### One cut -/

/-- The test of a cut of a verification rectangle: `ord = 0` for a piece of `(s-1)ζ(s)`, `1` for
a piece of its derivative. The four sides are taken counter-clockwise from the lower left
corner, `n` panels each. -/
def cutOk (pr : Params) (ord k : ℕ) (π₀ : Span) (w a top : ℚ) (n : ℕ) (ps : List Panel) : Bool :=
  decide (0 < pr.K) && decide (ord ≤ 1) && decide (1 ≤ pr.M) && decide (1 ≤ pr.N) &&
    decide (pr.kk ≠ 0) && decide (0 < pr.d) &&
    (piOkB π₀.lo π₀.hi || piOkP pr.P pr.np π₀.lo π₀.hi) && decide (0 < n) &&
    decide (ps.length = 4 * n) &&
    sideOk pr ord k (1 / 2 - w) a (2 * w / n) 0 (ps.take n) &&
    sideOk pr ord k (1 / 2 + w) a 0 ((top - a) / n) ((ps.drop n).take n) &&
    sideOk pr ord k (1 / 2 + w) top (-(2 * w) / n) 0 (((ps.drop n).drop n).take n) &&
    sideOk pr ord k (1 / 2 - w) top 0 (-(top - a) / n) (((ps.drop n).drop n).drop n)

/-- **The contour from its four sides.** -/
theorem contour_of_sides {ord k : ℕ} {w a top : ℚ} {n : ℕ} {ps : List Panel} (hn : 0 < n)
    (hlen : ps.length = 4 * n)
    (s1 : SidePts ord k (1 / 2 - w) a (2 * w / n) 0 (ps.take n))
    (s2 : SidePts ord k (1 / 2 + w) a 0 ((top - a) / n) ((ps.drop n).take n))
    (s3 : SidePts ord k (1 / 2 + w) top (-(2 * w) / n) 0 (((ps.drop n).drop n).take n))
    (s4 : SidePts ord k (1 / 2 - w) top 0 (-(top - a) / n) (((ps.drop n).drop n).drop n)) :
    List.Forall₂ (SampledAt k (zrD ord)) ps
      (contourParts (cornerLo w a) (cornerHi w top) n) := by
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have l1 : (ps.take n).length = n := by rw [List.length_take, hlen]; omega
  have l2 : ((ps.drop n).take n).length = n := by
    rw [List.length_take, List.length_drop, hlen]; omega
  have l3 : (((ps.drop n).drop n).take n).length = n := by
    rw [List.length_take, List.length_drop, List.length_drop, hlen]; omega
  have l4 : (((ps.drop n).drop n).drop n).length = n := by
    rw [List.length_drop, List.length_drop, List.length_drop, hlen]; omega
  have F1 := side_sampled hn l1
    (s := horizontal (cornerLo (w : ℝ) (a : ℝ)).re (cornerHi (w : ℝ) (top : ℝ)).re
      (cornerLo (w : ℝ) (a : ℝ)).im)
    (by apply Complex.ext <;> simp [horizontal, cornerLo, cornerHi, qc])
    (by
      apply Complex.ext <;> simp [horizontal, cornerLo, cornerHi, qc]
      field_simp
      ring) s1
  have F2 := side_sampled hn l2
    (s := vertical (cornerLo (w : ℝ) (a : ℝ)).im (cornerHi (w : ℝ) (top : ℝ)).im
      (cornerHi (w : ℝ) (top : ℝ)).re)
    (by apply Complex.ext <;> simp [vertical, cornerLo, cornerHi, qc])
    (by
      apply Complex.ext <;> simp [vertical, cornerLo, cornerHi, qc]
      field_simp) s2
  have F3 := side_sampled hn l3
    (s := horizontal (cornerHi (w : ℝ) (top : ℝ)).re (cornerLo (w : ℝ) (a : ℝ)).re
      (cornerHi (w : ℝ) (top : ℝ)).im)
    (by apply Complex.ext <;> simp [horizontal, cornerLo, cornerHi, qc])
    (by
      apply Complex.ext <;> simp [horizontal, cornerLo, cornerHi, qc]
      field_simp
      ring) s3
  have F4 := side_sampled hn l4
    (s := vertical (cornerHi (w : ℝ) (top : ℝ)).im (cornerLo (w : ℝ) (a : ℝ)).im
      (cornerLo (w : ℝ) (a : ℝ)).re)
    (by apply Complex.ext <;> simp [vertical, cornerLo, cornerHi, qc])
    (by
      apply Complex.ext <;> simp [vertical, cornerLo, cornerHi, qc]
      field_simp) s4
  have hparts : contourParts (cornerLo (w : ℝ) (a : ℝ)) (cornerHi (w : ℝ) (top : ℝ)) n =
      (horizontal (cornerLo (w : ℝ) (a : ℝ)).re (cornerHi (w : ℝ) (top : ℝ)).re
          (cornerLo (w : ℝ) (a : ℝ)).im).parts n ++
        ((vertical (cornerLo (w : ℝ) (a : ℝ)).im (cornerHi (w : ℝ) (top : ℝ)).im
            (cornerHi (w : ℝ) (top : ℝ)).re).parts n ++
          ((horizontal (cornerHi (w : ℝ) (top : ℝ)).re (cornerLo (w : ℝ) (a : ℝ)).re
              (cornerHi (w : ℝ) (top : ℝ)).im).parts n ++
            (vertical (cornerHi (w : ℝ) (top : ℝ)).im (cornerLo (w : ℝ) (a : ℝ)).im
              (cornerLo (w : ℝ) (a : ℝ)).re).parts n)) := by
    simp only [contourParts, sides, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  have hps : ps = ps.take n ++ ((ps.drop n).take n ++
      (((ps.drop n).drop n).take n ++ ((ps.drop n).drop n).drop n)) := by
    rw [List.take_append_drop, List.take_append_drop, List.take_append_drop]
  have all := forall₂_append' F1 (forall₂_append' F2 (forall₂_append' F3 F4))
  rw [← hparts, ← hps] at all
  exact all

/-- **One cut.** If the test passes, the declared enclosure holds `1/(2π)` and every panel is
sampled on its segment of the contour. -/
theorem cutOk_sound {pr : Params} {ord k : ℕ} {π₀ : Span} {w a top : ℚ} {n : ℕ} {ps : List Panel}
    (hok : cutOk pr ord k π₀ w a top n ps = true) :
    π₀.contains (1 / (2 * Real.pi)) ∧
    List.Forall₂ (SampledAt k (zrD ord)) ps
      (contourParts (cornerLo w a) (cornerHi w top) n) := by
  simp only [cutOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hK, hord⟩, hM⟩, hN⟩, hkk⟩, hd⟩, hpi⟩, hn⟩, hlen⟩, s1⟩, s2⟩, s3⟩, s4⟩ := hok
  have hpi' : π₀.contains (1 / (2 * Real.pi)) := by
    rcases Bool.or_eq_true_iff.mp hpi with h | h
    · exact piOkB_sound h
    · exact piOkP_sound h
  exact ⟨hpi', contour_of_sides hn hlen (sidePts_of_sideOk hK hord hM hN hkk hd s1)
    (sidePts_of_sideOk hK hord hM hN hkk hd s2) (sidePts_of_sideOk hK hord hM hN hkk hd s3)
    (sidePts_of_sideOk hK hord hM hN hkk hd s4)⟩

/-- `(s-1)ζ(s)` with its value `1` at `s = 1`, under its two names. -/
theorem zr_eq_entire : zr = entireRegularized := by
  funext s
  unfold zr entireRegularized
  by_cases h : s = 1
  · subst h; simp
  · simp [h, regularized]

end Topimatic.BoxCheck

