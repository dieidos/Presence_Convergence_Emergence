/- Second Hand (cycle C, reception) and the return; edge served: A10 (soundness of a checked reading), with T15 for the panels of Alicia's Hand; part of the convergence of the boxes for the public prover.
Principal attachment: A10; location: Proof.
Used by the 33 anchors: none. -/
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_49_RoundingHeads
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_33_BoxPanel

/-! # The rounding vanishes: the `N`-term and the ball polynomial of a panel

The `N`-term of Euler–Maclaurin is built from `π`, `1/π` and the even values of ζ. Under the
tameness of these three constants (`PiTame`), this file proves that everything built from them
is tame: `scalBall`, `wNBall`, the Horner form `bqNHorner`, the derivatives `derivBN`, the
approximant of a term, and finally the ball polynomial of a whole panel (`panelApprox_tame`):
its coefficients have a vanishing radius.

No `sorry`, no `axiom`. -/

namespace Topimatic.PublicProver
open BoxCheck Filter

variable {ι : Type*} {l : Filter ι} {prec : ι → ℕ}

theorem Tame.of_eq {f g : ι → Ball} (h : Tame l prec f) (e : ∀ i, g i = f i) : Tame l prec g := by
  have : g = f := funext e
  rw [this]
  exact h

/-- An exact rational `p/q`, as an interval ball, is tame. -/
theorem tame_intervalBall (hp : Tendsto prec l atTop) (p q : ℕ) :
    Tame l prec (fun i => intervalBall (prec i) p q p q) :=
  .of_le hp (M := p) (R := 2) (Nat.cast_nonneg p)
    (fun i => by
      have h : p * 2 ^ prec i / q ≤ p * 2 ^ prec i := Nat.div_le_self _ _
      simp only [intervalBall]
      exact_mod_cast h)
    (fun i => by simp [intervalBall])

theorem bpow_tame (hp : Tendsto prec l atTop) {b : ι → Ball} (hb : Tame l prec b) :
    ∀ k : ℕ, Tame l prec (fun i => bpow (prec i) (b i) k)
  | 0 => .of_le hp (M := 1) (R := 0) zero_le_one (fun _ => by simp [bpow])
      (fun _ => by simp [bpow])
  | k + 1 => by simpa only [bpow] using (bpow_tame hp hb k).mul hp hb

theorem beTerms_tame (hp : Tendsto prec l atTop) {W : ι → CBall} (hW : CTame l prec W) :
    ∀ (n j : ℕ) {t : ι → CBall}, CTame l prec t →
      LTame l prec (fun i => beTerms (prec i) (W i) j n (t i))
  | 0, _, _, _ => LTame.nil.congr fun _ => rfl
  | n + 1, j, _, ht =>
    (LTame.cons ht (beTerms_tame hp hW n (j + 1) ((ht.mul hp hW).divNat hp (j + 1)))).congr
      fun _ => rfl

/-! ## A term in balls -/

/-- A family of terms in balls: its polynomial, its ball of `b^(-c)` and its ball of `log b`
are tame. -/
structure TermTame (l : Filter ι) (prec : ι → ℕ) (t : ι → TermB) : Prop where
  poly : LTame l prec (fun i => (t i).poly)
  Z : CTame l prec (fun i => (t i).Z)
  L : Tame l prec (fun i => (t i).L)

theorem TermTame.derivB (hp : Tendsto prec l atTop) {t : ι → TermB} (h : TermTame l prec t) :
    TermTame l prec (fun i => (t i).derivB (prec i)) :=
  ⟨((h.poly.pderiv hp).padd (LTame.pscale hp (CTame.ofReal hp h.L).neg h.poly)).congr
      fun _ => rfl, h.Z, h.L⟩

theorem TermTame.derivBN (hp : Tendsto prec l atTop) {t : ι → TermB} (h : TermTame l prec t) :
    ∀ k : ℕ, TermTame l prec (fun i => derivBN (prec i) k (t i))
  | 0 => by simpa only [derivBN] using h
  | k + 1 => by simpa only [derivBN] using (TermTame.derivBN hp h k).derivB hp

theorem TermTame.approx (hp : Tendsto prec l atTop) {t : ι → TermB} (h : TermTame l prec t)
    (K : ℕ) : LTame l prec (fun i => (t i).approx (prec i) K) :=
  (h.poly.pmul hp (LTame.pscale hp h.Z
    (beTerms_tame hp (CTame.ofReal hp h.L).neg K 0 (ctame_one hp)))).congr fun _ => rfl

/-! ## The Horner form of `q_N` -/

theorem blinF_tame (hp : Tendsto prec l atTop) {C W : ι → CBall} (hC : CTame l prec C)
    (hW : CTame l prec W) (j : ℕ) : LTame l prec (fun i => blinF (prec i) (C i) (W i) j) :=
  (LTame.cons ((hC.add (CTame.ofReal hp (tame_natCast hp j))).mul hp hW).neg
    (LTame.cons hW.neg LTame.nil)).congr fun _ => rfl

theorem bhornerR_tame (hp : Tendsto prec l atTop) {C W : ι → CBall} (hC : CTame l prec C)
    (hW : CTame l prec W) {σ : ι → ℕ → CBall} (hσ : ∀ j, CTame l prec (fun i => σ i j)) :
    ∀ n j : ℕ, LTame l prec (fun i => bhornerR (prec i) (C i) (W i) (σ i) j n)
  | 0, _ => LTame.nil.congr fun _ => rfl
  | n + 1, j =>
    ((LTame.cons (hσ j) LTame.nil).padd
      ((blinF_tame hp hC hW j).pmul hp (bhornerR_tame hp hC hW hσ n (j + 1)))).congr
      fun _ => rfl

/-- The three constants of the `N`-term are tame: `π`, `1/π` and the even values of ζ. -/
structure PiTame (l : Filter ι) (prec : ι → ℕ) (np M : ι → ℕ) : Prop where
  pi : Tame l prec (fun i => piBall (prec i) (np i))
  inv : Tame l prec (fun i => invPiBall (prec i) (np i))
  zeta : ∀ k, 2 ≤ k → Tame l prec (fun i => zetaEvenBall (prec i) k (M i))

variable {np M : ι → ℕ}

theorem scalBall_tame (hp : Tendsto prec l atTop) (h : PiTame l prec np M) (j : ℕ) :
    Tame l prec (fun i => scalBall (prec i) (np i) (M i) j) := by
  have two : Tame l prec (fun i => twoPiBall (prec i) (np i)) :=
    (tame_natCast hp 2).mul hp h.pi
  by_cases h1 : j = 1
  · exact (two.divNat hp 12).neg.of_eq fun i => by simp [scalBall, h1]
  by_cases h3 : j = 3
  · exact ((bpow_tame hp two 3).divNat hp 720).of_eq fun i => by simp [scalBall, h3]
  by_cases he : j % 2 = 0
  · exact (tame_zeroB hp).of_eq fun i => by simp [scalBall, h1, h3, he]
  have hk : 2 ≤ (j + 1) / 2 := by omega
  have b := (h.zeta _ hk).mul hp h.inv
  by_cases hpar : (j + 1) / 2 % 2 = 0
  · exact b.of_eq fun i => by simp [scalBall, h1, h3, he, hpar]
  · exact b.neg.of_eq fun i => by simp [scalBall, h1, h3, he, hpar]

theorem wNBall_tame (hp : Tendsto prec l atTop) (h : PiTame l prec np M) (N : ℕ) :
    Tame l prec (fun i => wNBall (prec i) (np i) N) :=
  ((h.inv.divNat hp 2).divNat hp N).of_eq fun _ => rfl

/-- **The Horner form of `q_N` is tame.** -/
theorem bqNHorner_tame (hp : Tendsto prec l atTop) (h : PiTame l prec np M) {C : ι → CBall}
    (hC : CTame l prec C) (m N : ℕ) :
    LTame l prec (fun i => bqNHorner (prec i) (np i) (M i) m N (C i)) := by
  have W : CTame l prec (fun i => ofRealB (wNBall (prec i) (np i) N)) :=
    CTame.ofReal hp (wNBall_tame hp h N)
  have σ : ∀ j, CTame l prec (fun i => ofRealB (scalBall (prec i) (np i) (M i) j)) :=
    fun j => CTame.ofReal hp (scalBall_tame hp h j)
  have first : LTame l prec (fun i =>
      [cadd (ofRealB (intervalBall (prec i) (2 * N - 1) 2 (2 * N - 1) 2)) (cdivNat (C i) 2),
        ofRealB (intervalBall (prec i) 1 2 1 2)]) :=
    LTame.cons ((CTame.ofReal hp (tame_intervalBall hp _ _)).add (hC.divNat hp 2))
      (LTame.cons (CTame.ofReal hp (tame_intervalBall hp _ _)) LTame.nil)
  exact (first.padd ((sMinusOneAt_tame hp hC).pmul hp
    ((blinF_tame hp hC W 0).pmul hp (bhornerR_tame hp hC W σ (m - 1) 1)))).congr fun _ => rfl

/-- The `N`-term at the centre, differentiated `k` times, is tame. -/
theorem nTermB_tame (hp : Tendsto prec l atTop) (h : PiTame l prec np M) {C : ι → CBall}
    (hC : CTame l prec C) {last : ι → BaseData} {N : ℕ} (hn : ∀ i, (last i).1 = N)
    (hZ : CTame l prec (fun i => (last i).2.1)) (hL : Tame l prec (fun i => (last i).2.2))
    (m k : ℕ) :
    TermTame l prec (fun i => nTermB (prec i) (np i) (M i) m k (C i) (last i)) :=
  TermTame.derivBN hp
    ⟨(bqNHorner_tame hp h hC m N).congr fun i => by
        show bqNHorner (prec i) (np i) (M i) m (last i).1 (C i) = _
        rw [hn i], hZ, hL⟩ k

/-- **The ball polynomial of a panel is tame**: its coefficients have a vanishing radius. -/
theorem panelApprox_tame (hp : Tendsto prec l atTop) (h : PiTame l prec np M) {C : ι → CBall}
    (hC : CTame l prec C) {H : ι → List HeadB} (hH : HsTame l prec H) {last : ι → BaseData}
    {N : ℕ} (hn : ∀ i, (last i).1 = N) (hZ : CTame l prec (fun i => (last i).2.1))
    (hL : Tame l prec (fun i => (last i).2.2)) (K m k : ℕ) :
    LTame l prec
      (fun i => panelApprox (prec i) (np i) K (M i) m k (C i) (H i) (last i)) :=
  ((headApproxB_tame hp hC hH K k).padd
    ((nTermB_tame hp h hC hn hZ hL m k).approx hp K)).congr fun _ => rfl


end Topimatic.PublicProver
