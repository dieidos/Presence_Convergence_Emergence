/- Principal attachment: AF; location: Proof.
Used by the 33 anchors: none (outside the closure of the 33 anchors).
Role: support of AF, attached to its link of the schema path; not a proved step of the path. -/
import Proof.«5_The_P_cycle».«53_Returning_readings».T07_22_IntermediateAnyBlock
import Proof.«8_AF».AF_05_CompositionContracts

/-! The replay of the Hand succeeds above the height: `N` terms, all signs, by the primes alone.

The replay (`SiteHandReturn.replay`) is the procedure through the primes. It succeeds on a
request `(c, v)` if and only if the prime form is strictly positive there
(`TopimaticsContracts.replay_success_iff`). `IntermediateBlocks.xor_high_margin` gives
`S√π/(72π)·geoNorm ≤ quad` above `Tcone S N`; it remains to see that the geometric norm of a
nonzero request at distinct centres is strictly positive. This is read on the moments: a block
with distinct nodes whose moments all vanish has zero weights.

* `weights_eq_zero_of_mom`: distinct nodes, all moments zero ⇒ zero weights (Lagrange);
* `form_pos`: the expanded Gaussian kernel is positive definite at distinct nodes;
* `norm_pos`: `0 < geoNorm S c v` for distinct centres and `v ≠ 0`;
* `xor_high_pos`: `0 < quad (primeMatrix S c) v` above `Tcone S N`;
* `replay_high`: **the replay succeeds** on every nonzero signed request with distinct centres
  above `Tcone S N`;
* `replay_translate`: every nonzero request with distinct centres succeeds once translated
  beyond `Tcone S N + Σ|c_i|`.

Attachment: the edge AF (T15 → T16), whose proven domain goes from two terms
(`ReturnAF.AF_two_terms`, width `S ≥ S2adm`) to `N` terms at every width, above a height;
T13 for the strictness (moments), T7 and T10 for the form. No equivalence. No hypothesis on the
zeros. -/

noncomputable section

open Matrix Topimatic Polynomial

namespace Topimatic.IntermediateBlocks

open ConePinch ApproxPinchZeta XorTight TightMoments TightCharge EmergenceReturn RigidityFull
open SiteHandReturn

variable {n : Type*} [Fintype n]

/-! ### Strictness, read on the moments -/

/-- **Distinct nodes: if all the moments vanish, the weights vanish.** -/
theorem weights_eq_zero_of_mom (w α : n → ℝ) (hα : Function.Injective α)
    (h : ∀ m, mom w α m = 0) : w = 0 := by
  classical
  funext i₀
  set P : ℝ[X] := ∏ j ∈ Finset.univ.erase i₀, (X - C (α j)) with hP
  have hsum : ∑ i, w i * P.eval (α i) = 0 := by
    calc ∑ i, w i * P.eval (α i)
        = ∑ i, ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * (w i * α i ^ k) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [eval_eq_sum_range, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * mom w α k := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => by simp only [mom, Finset.mul_sum]
      _ = 0 := by simp [h]
  have hoff : ∀ i, i ≠ i₀ → P.eval (α i) = 0 := by
    intro i hi
    rw [hP, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩) (by simp)
  have hon : P.eval (α i₀) ≠ 0 := by
    rw [hP, eval_prod]
    refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    simp only [eval_sub, eval_X, eval_C]
    exact sub_ne_zero.mpr fun e => (Finset.mem_erase.mp hj).1 (hα e).symm
  rw [Finset.sum_eq_single i₀ (fun i _ hi => by rw [hoff i hi, mul_zero])
    (fun h => absurd (Finset.mem_univ _) h)] at hsum
  exact (mul_eq_zero.mp hsum).resolve_right hon

/-- **The expanded Gaussian kernel is positive definite at distinct nodes.** -/
theorem form_pos (w α : n → ℝ) (hα : Function.Injective α) (hw : w ≠ 0) : 0 < form w α := by
  by_contra hneg
  have hS := hasSum_form w α
  refine hw (weights_eq_zero_of_mom w α hα fun m => ?_)
  by_contra hm
  have hpos : 0 < mom w α m ^ 2 / (m.factorial : ℝ) :=
    div_pos (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hm)))
      (by exact_mod_cast m.factorial_pos)
  have hle := le_hasSum hS m fun j _ => by positivity
  exact hneg (lt_of_lt_of_le hpos hle)

/-- **The geometric norm of a nonzero request at distinct centres is strictly positive.** -/
theorem norm_pos {S : ℝ} (hS : 0 < S) (c : n → ℝ) (hc : Function.Injective c) (v : n → ℝ)
    (hv : v ≠ 0) : 0 < geoNorm S c v := by
  have hσ : 0 < S * Real.sqrt 2 := by positivity
  rw [norm_eq_form hS c v 0]
  refine form_pos _ _ ?_ ?_
  · intro i j hij
    have h1 : c i - 0 = c j - 0 :=
      (div_left_inj' hσ.ne').mp
        (show (c i - 0) / (S * Real.sqrt 2) = (c j - 0) / (S * Real.sqrt 2) from hij)
    exact hc (by linarith)
  · intro h0
    apply hv
    funext i
    have h1 : v i * Real.exp (-((c i - 0) / (S * Real.sqrt 2)) ^ 2 / 2) = 0 := congrFun h0 i
    exact (mul_eq_zero.mp h1).resolve_right (Real.exp_ne_zero _)

/-! ### The replay above the height -/

/-- **Strict positivity above the height.** For distinct centres above `Tcone S N` and a nonzero
signed request, the prime form is strictly positive. No hypothesis on the zeros. -/
theorem xor_high_pos {S : ℝ} (hS : 0 < S) (c : n → ℝ) (hc : Function.Injective c)
    (h : ∀ i, Tcone S (Fintype.card n) ≤ c i) (v : n → ℝ) (hv : v ≠ 0) :
    0 < quad (primeMatrix S c) v :=
  lt_of_lt_of_le (mul_pos (by positivity) (norm_pos hS c hc v hv)) (xor_high_margin hS c h v)

/-- **AF on `N` terms, above the height.** The replay of the Hand, through the primes, succeeds
on every nonzero signed request with distinct centres above `Tcone S N`, at every width
`S > 0`. No hypothesis on the zeros. -/
theorem replay_high [DecidableEq n] {S : ℝ} (hS : 0 < S) (c : n → ℝ) (hc : Function.Injective c)
    (h : ∀ i, Tcone S (Fintype.card n) ≤ c i) (v : n → ℝ) (hv : v ≠ 0) :
    ∃ k, 0 < lower S c v (replay S c v k) :=
  (TopimaticsContracts.replay_success_iff S hS c v).mpr (xor_high_pos hS c hc h v hv)

/-- **Every request succeeds once moved high enough.** For any distinct centres and any nonzero
signed request, at every width `S > 0`, the replay succeeds on the request translated by `t`,
for all `t` beyond an explicit threshold. No hypothesis on the zeros. -/
theorem replay_translate [DecidableEq n] {S : ℝ} (hS : 0 < S) (c : n → ℝ)
    (hc : Function.Injective c) (v : n → ℝ) (hv : v ≠ 0) :
    ∀ t : ℝ, Tcone S (Fintype.card n) + ∑ i, |c i| ≤ t →
      ∃ k, 0 < lower S (fun i => c i + t) v (replay S (fun i => c i + t) v k) := by
  intro t ht
  refine replay_high hS _ (fun i j hij => hc (by simpa using hij)) (fun i => ?_) v hv
  have h1 : |c i| ≤ ∑ j, |c j| :=
    Finset.single_le_sum (f := fun j => |c j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  have h2 := neg_abs_le (c i)
  linarith

end Topimatic.IntermediateBlocks

