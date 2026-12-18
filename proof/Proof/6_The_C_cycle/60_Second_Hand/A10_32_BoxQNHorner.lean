/- Second Hand (cycle C, reception); edge served: A10 (soundness of a checked reading), with T15 for
the panels of Alicia's Hand.
Principal attachment: A10; location: Proof.
Used by the 33 anchors: none.
Box check, step 3 (continued): `qN(c + v)` by a Horner scheme over the corrections.
`Σ_{1≤j<m} σ_j ∏_{i<j} f_i = f_0 (σ_1 + f_1 (σ_2 + f_2 (…)))`, one product by a linear factor
per correction instead of rebuilding each product. -/
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_30_BoxVerifier

open Set Filter Topology

namespace Topimatic.BoxCheck

variable {np : ℕ}

/-- The linear factor `f_i = (-(c + i) - v) w`, as coefficients in `v`. -/
noncomputable def linF (c w : ℂ) (i : ℕ) : List ℂ := [-(c + i) * w, -w]

theorem peval_linF (c w v : ℂ) (i : ℕ) : peval (linF c w i) v = (-(c + v) - i) * w := by
  simp [linF, peval]; ring

/-- `R_j = σ_j + f_j R_{j+1}`, for `n` steps starting at `j`. -/
noncomputable def hornerR (c w : ℂ) (σ : ℕ → ℂ) : ℕ → ℕ → List ℂ
  | _, 0 => []
  | j, n + 1 => padd [σ j] (pmul (linF c w j) (hornerR c w σ (j + 1) n))

theorem peval_hornerR (c w v : ℂ) (σ : ℕ → ℂ) : ∀ n j,
    peval (hornerR c w σ j n) v =
      ∑ l ∈ Finset.range n, σ (j + l) * ∏ i ∈ Finset.range l, ((-(c + v) - (j + i : ℕ)) * w) := by
  intro n
  induction n with
  | zero => intro j; simp [hornerR, peval]
  | succ n ih =>
    intro j
    rw [hornerR, peval_padd, peval_pmul, ih (j + 1), peval_linF, Finset.sum_range_succ']
    simp only [peval, mul_zero, add_zero, Finset.prod_range_zero, mul_one, Finset.mul_sum]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.prod_range_succ', show j + 1 + l = j + (l + 1) by ring]
    push_cast
    ring_nf

/-- The correction part `Σ_{1≤j<m} σ_j ∏_{i<j} f_i`, by Horner. -/
noncomputable def corrHorner (c w : ℂ) (σ : ℕ → ℂ) (m : ℕ) : List ℂ :=
  pmul (linF c w 0) (hornerR c w σ 1 (m - 1))

theorem peval_corrHorner (c w v : ℂ) (σ : ℕ → ℂ) (m : ℕ) :
    peval (corrHorner c w σ m) v =
      ∑ j ∈ Finset.Ico 1 m, σ j * ∏ i ∈ Finset.range j, ((-(c + v) - i) * w) := by
  unfold corrHorner
  rw [peval_pmul, peval_linF, peval_hornerR, Finset.mul_sum]
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm; simp
  rw [Finset.sum_Ico_eq_sum_range]
  refine Finset.sum_congr (by congr 1) fun l _ => ?_
  rw [show 1 + l = l + 1 by ring, Finset.prod_range_succ']
  push_cast
  ring_nf


/-- `qN(c + v)` in `v`, with the corrections by Horner. -/
noncomputable def qNHorner (m N : ℕ) (c : ℂ) : List ℂ :=
  padd [(N : ℂ) - 1 / 2 + c / 2, 1 / 2] (pmul [c - 1, 1] (corrHorner c (wN N) scalJ m))

theorem peval_qNHorner (m N : ℕ) (hN : 1 ≤ N) (c v : ℂ) :
    peval (qNHorner m N c) v = qNfun m N (c + v) := by
  unfold qNHorner qNfun
  rw [peval_padd, peval_pmul, peval_corrHorner]
  have hbase : peval [(N : ℂ) - 1 / 2 + c / 2, 1 / 2] v = N + (c + v - 1) / 2 := by
    simp [peval]; ring
  have h2 : peval [c - 1, 1] v = c + v - 1 := by simp [peval]; ring
  rw [hbase, h2, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have hprod : ∏ i ∈ Finset.range j, ((-(c + v) - i) * wN N) = wN N ^ j * EulerMaclaurin.pw (c + v) j := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, EulerMaclaurin.pw]
    ring
  have := corr_eq_scal N j hN (c + v)
  unfold corrScalar at this
  rw [hprod]
  linear_combination (-(c + v - 1)) * this

/-- Ball versions. -/
def blinF (P : ℕ) (C W : CBall) (i : ℕ) : List CBall :=
  [cneg (cmul P (cadd C ⟨⟨false, i * 2 ^ P, 0⟩, zeroB⟩) W), cneg W]

theorem blinF_sound {P : ℕ} {C W : CBall} {c w : ℂ} (hC : C.Contains P c) (hW : W.Contains P w)
    (i : ℕ) : LContains P (blinF P C W i) (linF c w i) := by
  have hi : (⟨⟨false, i * 2 ^ P, 0⟩, zeroB⟩ : CBall).Contains P (i : ℂ) :=
    ⟨by simp [Ball.Contains, Ball.mid], by simpa using zeroB_sound P⟩
  refine List.Forall₂.cons ?_ (List.Forall₂.cons (cneg_sound hW) List.Forall₂.nil)
  have := cneg_sound (cmul_sound (cadd_sound hC hi) hW)
  rwa [show -((c + (i : ℂ)) * w) = -(c + i) * w by ring] at this

def bhornerR (P : ℕ) (C W : CBall) (σ : ℕ → CBall) : ℕ → ℕ → List CBall
  | _, 0 => []
  | j, n + 1 => bpadd [σ j] (bpmul P (blinF P C W j) (bhornerR P C W σ (j + 1) n))

theorem bhornerR_sound {P : ℕ} {C W : CBall} {c w : ℂ} (hC : C.Contains P c) (hW : W.Contains P w)
    {σB : ℕ → CBall} {σ : ℕ → ℂ} (hσ : ∀ j, 1 ≤ j → (σB j).Contains P (σ j)) :
    ∀ n j, 1 ≤ j → LContains P (bhornerR P C W σB j n) (hornerR c w σ j n)
  | 0, j, _ => by simp [bhornerR, hornerR, LContains]
  | n + 1, j, hj => by
    simp only [bhornerR, hornerR]
    exact bpadd_sound (List.Forall₂.cons (hσ j hj) List.Forall₂.nil)
      (bpmul_sound (blinF_sound hC hW j) (bhornerR_sound hC hW hσ n (j + 1) (by omega)))

/-- Ball version of `qNHorner`. -/
def bqNHorner (P np M m N : ℕ) (C : CBall) : List CBall :=
  bpadd [cadd (ofRealB (intervalBall P (2 * N - 1) 2 (2 * N - 1) 2)) (cdivNat C 2),
      ofRealB (intervalBall P 1 2 1 2)]
    (bpmul P (sMinusOneAt P C)
      (bpmul P (blinF P C (ofRealB (wNBall P np N)) 0)
        (bhornerR P C (ofRealB (wNBall P np N)) (fun j => ofRealB (scalBall P np M j)) 1 (m - 1))))

theorem bqNHorner_sound {P M m N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) {C : CBall} {c : ℂ}
    (hC : C.Contains P c) : LContains P (bqNHorner P np M m N C) (qNHorner m N c) := by
  have hW : (ofRealB (wNBall P np N)).Contains P (wN N) := by
    have := ofRealB_sound (wNBall_sound (np := np) P hN)
    convert this using 1
    unfold wN; push_cast; ring
  have hσ : ∀ j, 1 ≤ j → (ofRealB (scalBall P np M j)).Contains P (scalJ j) := by
    intro j hj
    have := ofRealB_sound (scalBall_sound (np := np) P hM hj)
    convert this using 1
    unfold scalJ EulerMaclaurin.coef
    push_cast
    ring
  unfold bqNHorner qNHorner corrHorner
  refine bpadd_sound ?_ (bpmul_sound (sMinusOneAt_sound hC)
    (bpmul_sound (blinF_sound hC hW 0) (bhornerR_sound hC hW hσ (m - 1) 1 le_rfl)))
  refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil)
  · have h1 := ofRealB_sound (intervalBall_sound P (p₁ := 2 * N - 1) (q₁ := 2) (p₂ := 2 * N - 1)
      (q₂ := 2) (by norm_num) (by norm_num) le_rfl (x := (N : ℝ) - 1 / 2)
      (by rw [Nat.cast_sub (by omega)]; push_cast; ring_nf; rfl)
      (by rw [Nat.cast_sub (by omega)]; push_cast; ring_nf; rfl))
    have := cadd_sound h1 (cdivNat_sound (k := 2) (by norm_num) hC)
    convert this using 1
    push_cast
    ring
  · have := ofRealB_sound (intervalBall_sound P (p₁ := 1) (q₁ := 2) (p₂ := 1) (q₂ := 2)
      (by norm_num) (by norm_num) le_rfl (x := 1 / 2) (by norm_num) (by norm_num))
    convert this using 1
    push_cast
    ring

end Topimatic.BoxCheck
