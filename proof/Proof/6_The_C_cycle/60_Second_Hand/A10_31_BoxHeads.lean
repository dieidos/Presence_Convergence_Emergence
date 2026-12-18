/- Second Hand (cycle C, reception); edge served: A10 (soundness of a checked reading), with T15 for
the panels of Alicia's Hand.
Principal attachment: A10; location: Proof.
Used by the 33 anchors: none.
Box check, step 3 (continued): the grouped head terms in balls. -/
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_30_BoxVerifier

open Set Filter Topology

namespace Topimatic.BoxCheck

/-! Grouped heads in balls. -/

/-- Ball data of one head base: the base, `n^(-c)`, `log n`, and the coefficients
`(-log n)^j / j!`, `j < K`, which do not depend on the panel. -/
structure HeadB where
  n : ℕ
  Z : CBall
  L : Ball
  E : List Ball

/-- Exact coefficients `(-ℓ)^j/j!`, `j < K`. -/
noncomputable def expCoeffs (ℓ : ℝ) (K : ℕ) : List ℝ := (List.range K).map fun j => (-ℓ) ^ j / j.factorial

def HeadB.Sound (P : ℕ) (c : ℂ) (K : ℕ) (h : HeadB) : Prop :=
  1 ≤ h.n ∧ h.Z.Contains P ((h.n : ℂ) ^ (-c)) ∧ h.L.Contains P (Real.log h.n) ∧
    List.Forall₂ (fun b x => b.Contains P x) h.E (expCoeffs (Real.log h.n) K)

/-- The exact data of the heads: `(n^(-c), log n)`. -/
noncomputable def headData (c : ℂ) (hs : List HeadB) : List (ℂ × ℝ) :=
  hs.map fun h => ((h.n : ℂ) ^ (-c), Real.log h.n)

/-- `ℓ^i z` in balls, `i ≤ 2`. -/
def HeadB.Zi (P : ℕ) (h : HeadB) : ℕ → CBall
  | 0 => h.Z
  | 1 => cscale P h.Z h.L
  | _ => cscale P (cscale P h.Z h.L) h.L

theorem HeadB.Zi_sound {P : ℕ} {c : ℂ} {K : ℕ} {h : HeadB} (hh : h.Sound P c K) :
    ∀ i, i ≤ 2 → (h.Zi P i).Contains P ((Real.log h.n : ℂ) ^ i * (h.n : ℂ) ^ (-c))
  | 0, _ => by simpa [HeadB.Zi] using hh.2.1
  | 1, _ => by simpa [HeadB.Zi, mul_comm] using cscale_sound hh.2.1 hh.2.2.1
  | 2, _ => by
    have := cscale_sound (cscale_sound hh.2.1 hh.2.2.1) hh.2.2.1
    simp only [HeadB.Zi]
    convert this using 1
    push_cast; ring
  | i + 3, h3 => by omega

/-- Sum of a list of complex balls. -/
def csumB : List CBall → CBall
  | [] => zeroCB
  | a :: l => cadd a (csumB l)

theorem csumB_sound {P : ℕ} : ∀ {A : List CBall} {a : List ℂ}, LContains P A a →
    (csumB A).Contains P a.sum
  | [], [], _ => by simpa [csumB] using zeroCB_sound P
  | _ :: _, _ :: _, h => by
    cases h with
    | cons h1 h2 => simpa [csumB] using cadd_sound h1 (csumB_sound h2)
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

theorem getD_sound {P : ℕ} {E : List Ball} {e : List ℝ} (h : List.Forall₂ (fun b x => b.Contains P x) E e)
    {j : ℕ} (hj : j < e.length) : (E.getD j zeroB).Contains P (e.getD j 0) := by
  induction h generalizing j with
  | nil => simp at hj
  | cons h1 _ ih =>
    cases j with
    | zero => simpa using h1
    | succ j => simpa using ih (by simpa using hj)

/-- Ball version of `Ucoef`. -/
def UcoefB (P K i : ℕ) (hs : List HeadB) : List CBall :=
  (List.range K).map fun j => csumB (hs.map fun h => cscale P (h.Zi P i) (h.E.getD j zeroB))

theorem UcoefB_sound {P K i : ℕ} (hi : i ≤ 2) {c : ℂ} {hs : List HeadB}
    (hh : ∀ h ∈ hs, h.Sound P c K) : LContains P (UcoefB P K i hs) (Ucoef (headData c hs) i K) := by
  unfold UcoefB Ucoef LContains
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  refine List.forall₂_same.mpr fun j hj => ?_
  have hjK : j < K := List.mem_range.mp hj
  refine csumB_sound ?_
  unfold headData LContains
  rw [List.map_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  refine List.forall₂_same.mpr fun h hmem => ?_
  have hS := hh h hmem
  have hE := getD_sound hS.2.2.2 (j := j) (by simpa [expCoeffs] using hjK)
  have hv : (expCoeffs (Real.log h.n) K).getD j 0 = (-Real.log h.n) ^ j / j.factorial := by
    simp [expCoeffs, hjK]
  rw [hv] at hE
  have := cscale_sound (HeadB.Zi_sound hS i hi) hE
  simp only [Function.comp]
  convert this using 1
  push_cast
  ring

/-- The ball polynomial in `v` of `headQ ℓ k (c + v)`. -/
def headQB (P : ℕ) (C : CBall) (L : Ball) : ℕ → List CBall
  | 0 => sMinusOneAt P C
  | 1 => [cadd (oneC P) (cneg (cscale P (cadd C (cneg (oneC P))) L)), cneg (ofRealB L)]
  | _ => [cadd (cneg (cscale P (oneC P) (bmul P ⟨false, 2 * 2 ^ P, 0⟩ L)))
            (cscale P (cadd C (cneg (oneC P))) (bmul P L L)), ofRealB (bmul P L L)]

noncomputable def headQv (c : ℂ) (ℓ : ℝ) : ℕ → List ℂ
  | 0 => [c - 1, 1]
  | 1 => [1 - ℓ * (c - 1), -ℓ]
  | _ => [-2 * ℓ + ℓ ^ 2 * (c - 1), ℓ ^ 2]

theorem peval_headQv (c : ℂ) (ℓ : ℝ) (k : ℕ) (hk : k ≤ 2) (v : ℂ) :
    peval (headQv c ℓ k) v = headQ ℓ k (c + v) := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;>
    simp [headQv, headQ, peval] <;> ring

theorem headQB_sound {P : ℕ} {C : CBall} {c : ℂ} (hC : C.Contains P c) {L : Ball} {ℓ : ℝ}
    (hL : L.Contains P ℓ) (k : ℕ) (hk : k ≤ 2) : LContains P (headQB P C L k) (headQv c ℓ k) := by
  have hc1 : (cadd C (cneg (oneC P))).Contains P (c - 1) := by
    simpa [sub_eq_add_neg] using cadd_sound hC (cneg_sound (oneC_sound P))
  have hLc : (ofRealB L).Contains P (ℓ : ℂ) := ofRealB_sound hL
  have h2 : (⟨false, 2 * 2 ^ P, 0⟩ : Ball).Contains P (2 : ℝ) := by simp [Ball.Contains, Ball.mid]
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
  · exact sMinusOneAt_sound hC
  · refine List.Forall₂.cons ?_ (List.Forall₂.cons (cneg_sound hLc) List.Forall₂.nil)
    have := cadd_sound (oneC_sound P) (cneg_sound (cscale_sound hc1 hL))
    convert this using 1; ring
  · refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil)
    · have := cadd_sound (cneg_sound (cscale_sound (oneC_sound P) (bmul_sound h2 hL)))
        (cscale_sound hc1 (bmul_sound hL hL))
      convert this using 1; push_cast; ring
    · have := ofRealB_sound (bmul_sound hL hL)
      convert this using 1; push_cast; ring

/-- Ball version of `headApprox`. -/
def headApproxB (P K : ℕ) (C : CBall) (hs : List HeadB) : ℕ → List CBall
  | 0 => bpmul P (sMinusOneAt P C) (UcoefB P K 0 hs)
  | 1 => bpadd (UcoefB P K 0 hs) (bpscale P (cneg (oneC P)) (bpmul P (sMinusOneAt P C) (UcoefB P K 1 hs)))
  | _ => bpadd (bpscale P (cneg ⟨⟨false, 2 * 2 ^ P, 0⟩, zeroB⟩) (UcoefB P K 1 hs))
          (bpmul P (sMinusOneAt P C) (UcoefB P K 2 hs))

theorem headApproxB_sound {P K : ℕ} {C : CBall} {c : ℂ} (hC : C.Contains P c) {hs : List HeadB}
    (hh : ∀ h ∈ hs, h.Sound P c K) (k : ℕ) (hk : k ≤ 2) :
    LContains P (headApproxB P K C hs k) (headApprox c (headData c hs) K k) := by
  have h2 : (⟨⟨false, 2 * 2 ^ P, 0⟩, zeroB⟩ : CBall).Contains P (2 : ℂ) :=
    ⟨by simp [Ball.Contains, Ball.mid], by simpa using zeroB_sound P⟩
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
  · exact bpmul_sound (sMinusOneAt_sound hC) (UcoefB_sound (by norm_num) hh)
  · exact bpadd_sound (UcoefB_sound (by norm_num) hh)
      (bpscale_sound (by simpa using cneg_sound (oneC_sound P))
        (bpmul_sound (sMinusOneAt_sound hC) (UcoefB_sound (by norm_num) hh)))
  · exact bpadd_sound (bpscale_sound (cneg_sound h2) (UcoefB_sound (by norm_num) hh))
      (bpmul_sound (sMinusOneAt_sound hC) (UcoefB_sound (by norm_num) hh))

/-- Error of the grouped heads: the sum of the per-term bounds. -/
def headErr (P K δ : ℕ) (C : CBall) (k : ℕ) (hs : List HeadB) : ℕ :=
  (hs.map fun h => termErr P K (pabsUB P δ (headQB P C h.L k)) (cnormUB h.Z) δ (h.L.mag + h.L.rad)).sum

def headOk (P δ : ℕ) (hs : List HeadB) : Bool :=
  hs.all fun h => Nat.ble (δ * (h.L.mag + h.L.rad)) (2 ^ (2 * P))



theorem tri_bound {P : ℕ} {X Y A B : ℂ} {e₁ e₂ : ℝ} (h₁ : ‖X - A‖ * 2 ^ P ≤ e₁)
    (h₂ : ‖Y - B‖ * 2 ^ P ≤ e₂) : ‖(X + Y) - (A + B)‖ * 2 ^ P ≤ e₁ + e₂ := by
  calc ‖(X + Y) - (A + B)‖ * 2 ^ P = ‖(X - A) + (Y - B)‖ * 2 ^ P := by ring_nf
    _ ≤ (‖X - A‖ + ‖Y - B‖) * 2 ^ P := by gcongr; exact norm_add_le _ _
    _ ≤ e₁ + e₂ := by rw [add_mul]; exact add_le_add h₁ h₂

/-- `‖v‖ log n ≤ 1`, from the test `headOk`. -/
theorem logv_le_one {P δ : ℕ} {h : HeadB} {c : ℂ} {K : ℕ} (hS : h.Sound P c K)
    (hok : Nat.ble (δ * (h.L.mag + h.L.rad)) (2 ^ (2 * P)) = true) {v : ℂ} (hv : ‖v‖ * 2 ^ P ≤ δ) :
    ‖v‖ * Real.log h.n ≤ 1 := by
  have hq : (0 : ℝ) < 2 ^ P := by positivity
  have hlog : 0 ≤ Real.log h.n := Real.log_nonneg (by exact_mod_cast hS.1)
  have hLU : Real.log h.n * 2 ^ P ≤ (h.L.mag + h.L.rad : ℕ) := by
    have := abs_le_of_contains hS.2.2.1
    rw [abs_of_nonneg hlog] at this
    exact_mod_cast this
  have h1 : (δ : ℝ) * (h.L.mag + h.L.rad : ℕ) ≤ 2 ^ (2 * P) := by exact_mod_cast Nat.ble_eq.mp hok
  have h2 : (‖v‖ * 2 ^ P) * (Real.log h.n * 2 ^ P) ≤ (δ : ℝ) * (h.L.mag + h.L.rad : ℕ) :=
    mul_le_mul hv hLU (by positivity) (by positivity)
  have h3 : (‖v‖ * Real.log h.n) * (2 ^ P * 2 ^ P) ≤ 1 * (2 ^ P * 2 ^ P) := by
    calc (‖v‖ * Real.log h.n) * (2 ^ P * 2 ^ P) = (‖v‖ * 2 ^ P) * (Real.log h.n * 2 ^ P) := by ring
      _ ≤ _ := h2
      _ ≤ 2 ^ (2 * P) := h1
      _ = 1 * (2 ^ P * 2 ^ P) := by rw [mul_comm 2 P, pow_mul, sq]; ring
  exact le_of_mul_le_mul_right h3 (by positivity)

/-- **Grouped heads.** The grouped ball approximant is within `headErr` of the sum of the head
terms, differentiated `k ≤ 2` times. -/
theorem heads_err {P K δ k : ℕ} (hK : 0 < K) (hk : k ≤ 2) {C : CBall} {c : ℂ} (hC : C.Contains P c) :
    ∀ {hs : List HeadB}, (∀ h ∈ hs, h.Sound P c K) → headOk P δ hs = true → ∀ {v : ℂ},
      ‖v‖ * 2 ^ P ≤ δ →
      ‖(hs.map fun h => ((headTerm h.n).derivN k).val (c + v)).sum -
          peval (headApprox c (headData c hs) K k) v‖ * 2 ^ P ≤ headErr P K δ C k hs := by
  intro hs hh hok v hv
  rw [peval_headApprox c _ K k hk]
  have hq : (0 : ℝ) < 2 ^ P := by positivity
  induction hs with
  | nil => simp [headErr, headData]
  | cons h hs ih =>
    have hS := hh h (by simp)
    simp only [headOk, List.all_cons, Bool.and_eq_true] at hok
    have ih' := ih (fun g hg => hh g (by simp [hg])) (by simpa [headOk] using hok.2)
    simp only [headData, List.map_cons, List.sum_cons, headErr] at ih' ⊢
    -- the bound for the first head
    have hlogv := logv_le_one hS hok.1 hv
    have hb : (1 : ℝ) ≤ h.n := by exact_mod_cast hS.1
    have hta := term_approx (q := fun s => headQ (Real.log h.n) k s) (Q := headQv c (Real.log h.n) k)
      (c := c) (fun w => peval_headQv c _ k hk w) hb hK hlogv
    rw [peval_pmul, peval_pscale, peval_eTerms_zero, peval_headQv c _ k hk] at hta
    have hval : ((headTerm h.n).derivN k).val (c + v) =
        headQ (Real.log h.n) k (c + v) * (h.n : ℂ) ^ (-(c + v)) := by
      unfold Term.val
      rw [peval_headTerm_derivN h.n (c + v) k hk, headTerm_derivN_base]
    have e1 : ‖((headTerm h.n).derivN k).val (c + v) - headQ (Real.log h.n) k (c + v) *
        (h.n : ℂ) ^ (-c) * ∑ j ∈ Finset.range K, (-(Real.log h.n : ℂ) * v) ^ j / j.factorial‖ * 2 ^ P ≤
        termErr P K (pabsUB P δ (headQB P C h.L k)) (cnormUB h.Z) δ (h.L.mag + h.L.rad) := by
      rw [hval]
      have hQU := pabsUB_sound hv (headQB_sound hC hS.2.2.1 k hk)
      rw [peval_headQv c _ k hk] at hQU
      have hZU := norm_le_of_contains hS.2.1
      have hlog : 0 ≤ Real.log h.n := Real.log_nonneg hb
      have hLU : Real.log h.n * 2 ^ P ≤ (h.L.mag + h.L.rad : ℕ) := by
        have := abs_le_of_contains hS.2.2.1
        rw [abs_of_nonneg hlog] at this
        exact_mod_cast this
      refine le_trans (mul_le_mul_of_nonneg_right (le_trans (le_of_eq ?_) hta) hq.le)
        (termErr_sound hK (norm_nonneg _) (norm_nonneg _) hlog hQU hZU hv hLU)
      congr 1
      push_cast
      ring
    have tri := tri_bound (P := P) e1 ih'
    exact_mod_cast tri

end Topimatic.BoxCheck

