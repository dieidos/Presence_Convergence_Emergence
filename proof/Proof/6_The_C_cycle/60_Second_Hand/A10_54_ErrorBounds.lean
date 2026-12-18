/- Second Hand (cycle C, reception) and the return; edge served: A10 (soundness of a checked reading), with T15 for the panels of Alicia's Hand; part of the convergence of the boxes for the public prover.
Principal attachment: A10; location: Proof.
Used by the 33 anchors: none. -/
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_53_UpperBound
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_48_RoundingPoly

/-! # Upper limits of the error numerators of the evaluator

* `pabsUB_ub`: the Horner bound `pabsUB` of a tame ball polynomial that holds `a`, on a disc of
  radius `d`, has upper limit the real Horner bound of the `|re| + |im|` of the coefficients;
* `termErr_ub`: the bound `termErr` of the Taylor tail of one term has upper limit the real
  tail `qu·zu·(d·lu)^K·(K+1)/(K!·K)`.

No `sorry`, no `axiom`. -/

namespace Topimatic.PublicProver
open BoxCheck Filter

variable {ι : Type*} {l : Filter ι} {prec : ι → ℕ}

/-- `|re| + |im|`. -/
def absSum (z : ℂ) : ℝ := |z.re| + |z.im|

theorem absSum_nonneg (z : ℂ) : 0 ≤ absSum z := by unfold absSum; positivity

/-- The real Horner bound of a list of magnitudes on a disc of radius `d`. -/
def hornerReal (d : ℝ) : List ℝ → ℝ
  | [] => 0
  | x :: X => x + d * hornerReal d X

theorem hornerReal_nonneg {d : ℝ} (hd : 0 ≤ d) : ∀ {X : List ℝ}, (∀ x ∈ X, 0 ≤ x) →
    0 ≤ hornerReal d X
  | [], _ => le_rfl
  | x :: X, h => by
    have := hornerReal_nonneg hd (X := X) fun y hy => h y (List.mem_cons_of_mem _ hy)
    have := h x List.mem_cons_self
    simp only [hornerReal]
    positivity

/-- A curried filter of two non-trivial filters is non-trivial. -/
theorem neBot_curry {α β : Type*} {f : Filter α} {g : Filter β} [f.NeBot] [g.NeBot] :
    (f.curry g).NeBot := by
  refine ⟨fun h => ?_⟩
  have h2 : ∀ᶠ _ : α × β in f.curry g, False := by rw [h]; exact eventually_bot
  rw [eventually_curry_iff] at h2
  obtain ⟨_, ha⟩ := h2.exists
  obtain ⟨_, hb⟩ := ha.exists
  exact hb

/-- A tame ball polynomial that holds `a` from some index on: its coefficients, one by one. -/
theorem ltame_pair [l.NeBot] {A : ι → List CBall} {a : List ℂ} (hA : LTame l prec A)
    (hc : ∀ᶠ i in l, LContains (prec i) (A i) a) :
    ∃ fs : List (ι → CBall), (∀ i, A i = fs.map (· i)) ∧
      List.Forall₂ (fun f z => CTame l prec f ∧ ∀ᶠ i in l, (f i).Contains (prec i) z) fs a := by
  obtain ⟨fs, eA, hf⟩ := hA
  refine ⟨fs, eA, ?_⟩
  have key : ∀ (fs : List (ι → CBall)) (a : List ℂ), (∀ f ∈ fs, CTame l prec f) →
      (∀ᶠ i in l, LContains (prec i) (fs.map (· i)) a) →
      List.Forall₂ (fun f z => CTame l prec f ∧ ∀ᶠ i in l, (f i).Contains (prec i) z) fs a := by
    intro fs
    induction fs with
    | nil =>
      intro a _ h
      obtain ⟨i, hi⟩ := h.exists
      have : a = [] := by simpa [LContains] using hi
      subst this
      exact List.Forall₂.nil
    | cons f fs ih =>
      intro a hf h
      obtain ⟨i, hi⟩ := h.exists
      cases a with
      | nil => simp [LContains] at hi
      | cons z a =>
        refine List.Forall₂.cons ⟨hf f List.mem_cons_self, h.mono fun j hj => ?_⟩
          (ih a (fun g hg => hf g (List.mem_cons_of_mem _ hg)) (h.mono fun j hj => ?_))
        · simp only [LContains, List.map_cons, List.forall₂_cons] at hj
          exact hj.1
        · simp only [LContains, List.map_cons, List.forall₂_cons] at hj
          exact hj.2
  exact key fs a hf (hc.mono fun i h => by rw [← eA i]; exact h)

/-- **The Horner bound of a tame ball polynomial.** -/
theorem pabsUB_ub (hp : Tendsto prec l atTop) {δ : ι → ℕ} {d : ℝ} (hd : 0 ≤ d) (hδ : UB l prec (fun i => (δ i : ℝ)) d) :
    ∀ {fs : List (ι → CBall)} {a : List ℂ},
      List.Forall₂ (fun f z => CTame l prec f ∧ ∀ᶠ i in l, (f i).Contains (prec i) z) fs a →
      UB l prec (fun i => (pabsUB (prec i) (δ i) (fs.map (· i)) : ℝ))
        (hornerReal d (a.map absSum))
  | [], [], _ => by
    intro η hη
    exact .of_forall fun i => by simp [pabsUB, hornerReal]; positivity
  | f :: fs, z :: a, List.Forall₂.cons ⟨hf, hc⟩ rest => by
    have ih := pabsUB_ub hp hd hδ rest
    have h0 : 0 ≤ hornerReal d (a.map absSum) :=
      hornerReal_nonneg hd fun x hx => by
        obtain ⟨w, _, rfl⟩ := List.mem_map.mp hx
        exact absSum_nonneg w
    have m := (hδ.mul_div ih hd h0 (.of_forall fun _ => Nat.cast_nonneg _))
    have c := hf.cnormUB_ub hc
    have total := (c.add m).add_const hp 1
    refine total.mono (.of_forall fun i => ?_) (by simp [hornerReal, absSum])
    have := Nat.cast_div_le (α := ℝ) (m := δ i * pabsUB (prec i) (δ i) (fs.map (· i)))
      (n := 2 ^ prec i)
    simp only [List.map_cons, pabsUB]
    push_cast at this ⊢
    linarith

/-- **The Taylor tail of one term.** -/
theorem termErr_ub (hp : Tendsto prec l atTop) {K : ℕ} {QU ZU δ LU : ι → ℕ} {qu zu d lu : ℝ}
    (h0 : 0 ≤ qu) (h1 : 0 ≤ zu) (h2 : 0 ≤ d) (h3 : 0 ≤ lu)
    (hQ : UB l prec (fun i => (QU i : ℝ)) qu) (hZ : UB l prec (fun i => (ZU i : ℝ)) zu)
    (hδ : UB l prec (fun i => (δ i : ℝ)) d) (hL : UB l prec (fun i => (LU i : ℝ)) lu) :
    UB l prec (fun i => (termErr (prec i) K (QU i) (ZU i) (δ i) (LU i) : ℝ))
      (qu * zu * (d * lu) ^ K * ((K + 1 : ℝ) / (K.factorial * K))) := by
  have hX := hQ.mul_div hZ h0 h1 (.of_forall fun _ => Nat.cast_nonneg _)
  have hY := hδ.mul_div hL h2 h3 (.of_forall fun _ => Nat.cast_nonneg _)
  -- `X · (Y/2^P)^j`, by induction on `j`
  have pw : ∀ j : ℕ, UB l prec
      (fun i => (QU i : ℝ) * ZU i / 2 ^ prec i *
        (((δ i : ℝ) * LU i / 2 ^ prec i) / 2 ^ prec i) ^ j) (qu * zu * (d * lu) ^ j) := by
    intro j
    induction j with
    | zero => simpa using hX
    | succ j ih =>
      have hm := ih.mul_div hY (by positivity) (by positivity) (.of_forall fun _ => by positivity)
      refine hm.mono (.of_forall fun i => le_of_eq ?_) (le_of_eq (by ring))
      rw [pow_succ]
      ring
  have hc : (0 : ℝ) ≤ (K + 1 : ℝ) / (K.factorial * K) := by positivity
  have total := ((pw K).mul_const hc).add_const hp 1
  refine total.mono (.of_forall fun i => ?_) (by ring_nf; exact le_rfl)
  have q : (0 : ℝ) < 2 ^ prec i := by positivity
  have hd := Nat.cast_div_le (α := ℝ) (m := QU i * ZU i * (δ i * LU i) ^ K * (K + 1))
    (n := 2 ^ (prec i * (1 + 2 * K)) * (K.factorial * K))
  have e : (((QU i * ZU i * (δ i * LU i) ^ K * (K + 1) : ℕ) : ℝ) /
      ((2 ^ (prec i * (1 + 2 * K)) * (K.factorial * K) : ℕ) : ℝ)) =
      (K + 1 : ℝ) / (K.factorial * K) * ((QU i : ℝ) * ZU i / 2 ^ prec i *
        (((δ i : ℝ) * LU i / 2 ^ prec i) / 2 ^ prec i) ^ K) := by
    push_cast
    have e2 : (2 : ℝ) ^ (prec i * (1 + 2 * K)) = 2 ^ prec i * (2 ^ prec i) ^ (2 * K) := by
      rw [← pow_mul, ← pow_add]
      ring_nf
    rw [e2, div_pow, div_pow, mul_pow]
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · simp
    · have : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
      have hq : (2 : ℝ) ^ prec i ≠ 0 := by positivity
      field_simp
      ring
  unfold termErr
  push_cast
  rw [e] at hd
  linarith


end Topimatic.PublicProver
