/- Second Hand (cycle C, reception) and the return; edge served: A10 (soundness of a checked reading), with T15 for the panels of Alicia's Hand; part of the convergence of the boxes for the public prover.
Principal attachment: A10; location: Proof.
Used by the 33 anchors: none. -/
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_64_UniformSmall
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_62_EulerMaclaurinBound
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_63_TestsEventually

/-! # Tools for one panel

* `split3_tame`: the parts of a tame ball polynomial cut by `split3` are tame;
* `absSum_mul_le`, `abs_re_mul_le`, `abs_im_mul_le`: the real and imaginary parts of a product;
* `UB.finset_sum`: upper limits of finite sums;
* `epsNum_ub`: the bound of the remainder at a varying abscissa index `q ∈ [2, Q]` has upper
  limit the sum over these indices of the real bounds.

No `sorry`, no `axiom`. -/

namespace Topimatic.PublicProver
open BoxCheck Filter

variable {ι : Type*} {l : Filter ι} {prec : ι → ℕ}

theorem split3_tame (hp : Tendsto prec l atTop) {A : ι → List CBall} (hA : LTame l prec A) :
    CTame l prec (fun i => (split3 (A i)).1) ∧ CTame l prec (fun i => (split3 (A i)).2.1) ∧
      CTame l prec (fun i => (split3 (A i)).2.2.1) ∧
      LTame l prec (fun i => (split3 (A i)).2.2.2) := by
  obtain ⟨fs, eA, hf⟩ := hA
  have z := ctame_zero (l := l) hp
  have e : ∀ i, split3 (A i) = split3 (fs.map (· i)) := fun i => by rw [eA i]
  simp only [e]
  rcases fs with _ | ⟨f0, _ | ⟨f1, _ | ⟨f2, R⟩⟩⟩
  · exact ⟨by simpa [split3] using z, by simpa [split3] using z, by simpa [split3] using z,
      LTame.nil.congr fun _ => by simp [split3]⟩
  · exact ⟨by simpa [split3] using hf f0 (by simp), by simpa [split3] using z,
      by simpa [split3] using z, LTame.nil.congr fun _ => by simp [split3]⟩
  · exact ⟨by simpa [split3] using hf f0 (by simp), by simpa [split3] using hf f1 (by simp),
      by simpa [split3] using z, LTame.nil.congr fun _ => by simp [split3]⟩
  · refine ⟨by simpa [split3] using hf f0 (by simp), by simpa [split3] using hf f1 (by simp),
      by simpa [split3] using hf f2 (by simp), ?_⟩
    exact (ltame_map R fun g hg => hf g (by simp [hg])).congr fun _ => by simp [split3]

theorem abs_re_mul_le (x y : ℂ) : |(x * y).re| ≤ absSum x * absSum y := by
  rw [Complex.mul_re]
  unfold absSum
  have := abs_sub (x.re * y.re) (x.im * y.im)
  rw [abs_mul, abs_mul] at this
  nlinarith [abs_nonneg x.re, abs_nonneg x.im, abs_nonneg y.re, abs_nonneg y.im]

theorem abs_im_mul_le (x y : ℂ) : |(x * y).im| ≤ absSum x * absSum y := by
  rw [Complex.mul_im]
  unfold absSum
  have := abs_add_le (x.re * y.im) (x.im * y.re)
  rw [abs_mul, abs_mul] at this
  nlinarith [abs_nonneg x.re, abs_nonneg x.im, abs_nonneg y.re, abs_nonneg y.im]

theorem absSum_mul_le (x y : ℂ) : absSum (x * y) ≤ 2 * (absSum x * absSum y) := by
  have := abs_re_mul_le x y
  have := abs_im_mul_le x y
  unfold absSum at *
  linarith

theorem UB.finset_sum {α : Type*} (hp : Tendsto prec l atTop) (S : Finset α)
    {u : α → ι → ℝ} {x : α → ℝ} (h : ∀ a ∈ S, UB l prec (u a) (x a)) :
    UB l prec (fun i => ∑ a ∈ S, u a i) (∑ a ∈ S, x a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using ub_const hp 0
  | insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a S)).add (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

variable {np M : ι → ℕ}

/-- **The bound of the remainder, at a varying abscissa index.** -/
theorem epsNum_ub [l.NeBot] (hp : Tendsto prec l atTop) (hpi : PiTame l prec np M)
    {kk N Q : ℕ} (hN : 1 ≤ N) {ρ : ι → ℕ} {C : ι → CBall} {q : ι → ℕ}
    (hq : ∀ᶠ i in l, 2 ≤ q i ∧ q i ≤ Q) {A B : ℝ} (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (ha : UB l prec (fun i => ((cnormUB (cadd (C i) (cneg (oneC (prec i)))) + ρ i : ℕ) : ℝ)) A)
    (hb : UB l prec (fun i => ((cnormUB (C i) + ρ i : ℕ) : ℝ)) B) :
    UB l prec (fun i => (epsNum (prec i) (np i) (ρ i) kk N (q i) (C i) : ℝ))
      (∑ q' ∈ Finset.Icc 2 Q, epsReal2 kk N q' (A + 1) (B + 1)) := by
  have each : ∀ q' ∈ Finset.Icc 2 Q, UB l prec
      (fun i => (epsNum (prec i) (np i) (ρ i) kk N q' (C i) : ℝ))
      (epsReal2 kk N q' (A + 1) (B + 1)) := by
    intro q' hq'
    have h2 : 2 ≤ q' := (Finset.mem_Icc.mp hq').1
    refine (epsBall2_ub hp hpi (k := kk) hN h2 hA0 hB0 ha hb).mono
      (.of_forall fun i => le_of_eq ?_) le_rfl
    simp [epsNum]
  refine (UB.finset_sum hp _ each).mono ?_ le_rfl
  filter_upwards [hq] with i ⟨h1, h2⟩
  have hm : q i ∈ Finset.Icc 2 Q := Finset.mem_Icc.mpr ⟨h1, h2⟩
  exact Finset.single_le_sum (f := fun q' => (epsNum (prec i) (np i) (ρ i) kk N q' (C i) : ℝ))
    (fun _ _ => Nat.cast_nonneg _) hm


end Topimatic.PublicProver
