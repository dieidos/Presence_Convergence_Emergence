/- Principal attachment: T13; location: Proof.
Used by the 33 anchors: none (outside the closure of the 33 anchors).
Role: support of T13, attached to its link of the schema path; not a proved step of the path. -/
import Proof.«7_The_E_cycle».«71_Presence».T13_05_TightMoments

/-! The cross term between two tight packets, by the moment lemma. No ζ.

Setting of `Proof/7_The_E_cycle/71_Presence/T13_05_TightMoments.lean`: two families of real nodes `α_i` (in `[−R, R]`)
and `β_j` (in `[−R', R']`), arbitrary real weights `w_i`, `w'_j`, and a shift `δ`.

* `mom_exp_le`: the exponential multiplier. If `|mom w α p| ≤ B·λ^p` for all `p`, then
  `|mom (w·e^{sα}) α p| ≤ B·λ^p·e^{|s|λ}`;
* `hasSum_cross`: `Σ_{i,j} u_i u'_j e^{α_i β_j} = Σ_p mom(u, α, p)·mom(u', β, p)/p!` (the
  bilinear version of `TightMoments.hasSum_form`);
* `cross_moments_le`: `2·|Σ_{i,j} (w_i e^{−δα_i})(w'_j e^{δβ_j}) e^{α_i β_j}|
    ≤ exp(|δ|(λ + λ') + λλ')·(d!·form w α + d'!·form w' β)`.

Attachment: T13 (the reading by moments), a tool for T7 and T10 on two packets. No
equivalence. -/

noncomputable section

namespace Topimatic.IntermediateBlocks

open TightMoments

variable {m n : Type*} [Fintype m] [Fintype n]

lemma hasSum_exp_series (x : ℝ) :
    HasSum (fun q : ℕ => x ^ q / (q.factorial : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

/-- **The exponential multiplier.** A geometric growth of the moments passes to the tilted
weights `w_i·e^{s α_i}`, at the cost of the factor `e^{|s|λ}`. -/
theorem mom_exp_le (w α : n → ℝ) {B lam : ℝ} (h : ∀ p, |mom w α p| ≤ B * lam ^ p) (s : ℝ)
    (p : ℕ) :
    |mom (fun i => w i * Real.exp (s * α i)) α p| ≤ B * lam ^ p * Real.exp (|s| * lam) := by
  have hser : HasSum (fun q : ℕ => s ^ q / (q.factorial : ℝ) * mom w α (p + q))
      (mom (fun i => w i * Real.exp (s * α i)) α p) := by
    have h1 : HasSum (fun q : ℕ => ∑ i, w i * α i ^ p * ((s * α i) ^ q / (q.factorial : ℝ)))
        (∑ i, w i * α i ^ p * Real.exp (s * α i)) :=
      hasSum_sum fun i _ => (hasSum_exp_series (s * α i)).mul_left _
    have e1 : (fun q : ℕ => ∑ i, w i * α i ^ p * ((s * α i) ^ q / (q.factorial : ℝ)))
        = fun q : ℕ => s ^ q / (q.factorial : ℝ) * mom w α (p + q) := by
      funext q
      simp only [mom, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_pow, pow_add]; ring
    have e2 : ∑ i, w i * α i ^ p * Real.exp (s * α i)
        = mom (fun i => w i * Real.exp (s * α i)) α p := by
      simp only [mom]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [e1, e2] at h1
    exact h1
  have hmaj : HasSum (fun q : ℕ => B * lam ^ p * ((|s| * lam) ^ q / (q.factorial : ℝ)))
      (B * lam ^ p * Real.exp (|s| * lam)) := (hasSum_exp_series (|s| * lam)).mul_left _
  refine abs_le_of_hasSum hser hmaj fun q => ?_
  have hf : (0 : ℝ) < (q.factorial : ℝ) := by exact_mod_cast q.factorial_pos
  rw [abs_mul, abs_div, abs_pow, abs_of_pos hf]
  calc |s| ^ q / (q.factorial : ℝ) * |mom w α (p + q)|
      ≤ |s| ^ q / (q.factorial : ℝ) * (B * lam ^ (p + q)) :=
        mul_le_mul_of_nonneg_left (h _) (by positivity)
    _ = B * lam ^ p * ((|s| * lam) ^ q / (q.factorial : ℝ)) := by
        rw [mul_pow, pow_add]; ring

/-- **The cross kernel, expanded**: the bilinear version of `hasSum_form`. -/
theorem hasSum_cross (u α : m → ℝ) (u' β : n → ℝ) :
    HasSum (fun p : ℕ => mom u α p * mom u' β p / (p.factorial : ℝ))
      (∑ i, ∑ j, u i * u' j * Real.exp (α i * β j)) := by
  have h : HasSum (fun p : ℕ => ∑ i, ∑ j, u i * u' j * ((α i * β j) ^ p / (p.factorial : ℝ)))
      (∑ i, ∑ j, u i * u' j * Real.exp (α i * β j)) :=
    hasSum_sum fun i _ => hasSum_sum fun j _ => (hasSum_exp_series (α i * β j)).mul_left _
  have e : (fun p : ℕ => ∑ i, ∑ j, u i * u' j * ((α i * β j) ^ p / (p.factorial : ℝ)))
      = fun p : ℕ => mom u α p * mom u' β p / (p.factorial : ℝ) := by
    funext p
    simp only [mom]
    rw [Finset.sum_mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_pow]; ring
  rw [e] at h
  exact h

/-- **The cross term of two tight packets**, all signs. The weights of the first packet are
tilted by `e^{−δα}`, those of the second by `e^{δβ}`; the cross kernel is dominated by the two
forms, at the cost of `exp(|δ|(λ + λ') + λλ')`. -/
theorem cross_moments_le (w α : m → ℝ) (w' β : n → ℝ) {R R' : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ i, |α i| ≤ R) (hR'0 : 0 ≤ R') (hR' : ∀ j, |β j| ≤ R') (δ : ℝ) :
    2 * |∑ i, ∑ j, (w i * Real.exp (-δ * α i)) * (w' j * Real.exp (δ * β j))
          * Real.exp (α i * β j)|
      ≤ Real.exp (|δ| * ((1 + 2 * (Fintype.card m : ℝ) * R)
            + (1 + 2 * (Fintype.card n : ℝ) * R'))
          + (1 + 2 * (Fintype.card m : ℝ) * R)
            * (1 + 2 * (Fintype.card n : ℝ) * R'))
        * (((Fintype.card m).factorial : ℝ) * form w α
          + ((Fintype.card n).factorial : ℝ) * form w' β) := by
  set A : ℝ := ∑ j ∈ Finset.range (Fintype.card m), |mom w α j| with hA
  set A' : ℝ := ∑ j ∈ Finset.range (Fintype.card n), |mom w' β j| with hA'
  set l : ℝ := 1 + 2 * (Fintype.card m : ℝ) * R with hl
  set l' : ℝ := 1 + 2 * (Fintype.card n : ℝ) * R' with hl'
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hA'0 : 0 ≤ A' := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hl0 : 0 ≤ l := by positivity
  have hl'0 : 0 ≤ l' := by positivity
  have hm : ∀ p, |mom (fun i => w i * Real.exp (-δ * α i)) α p|
      ≤ A * l ^ p * Real.exp (|δ| * l) := by
    intro p
    have := mom_exp_le w α (fun q => mom_le w α hR0 hR q) (-δ) p
    rwa [abs_neg] at this
  have hm' : ∀ p, |mom (fun j => w' j * Real.exp (δ * β j)) β p|
      ≤ A' * l' ^ p * Real.exp (|δ| * l') :=
    fun p => mom_exp_le w' β (fun q => mom_le w' β hR'0 hR' q) δ p
  have hS := hasSum_cross (fun i => w i * Real.exp (-δ * α i)) α
    (fun j => w' j * Real.exp (δ * β j)) β
  have hmaj : HasSum (fun p : ℕ => A * Real.exp (|δ| * l) * (A' * Real.exp (|δ| * l'))
      * ((l * l') ^ p / (p.factorial : ℝ)))
      (A * Real.exp (|δ| * l) * (A' * Real.exp (|δ| * l')) * Real.exp (l * l')) :=
    (hasSum_exp_series (l * l')).mul_left _
  have habs := abs_le_of_hasSum hS hmaj fun p => by
    have hf : (0 : ℝ) < (p.factorial : ℝ) := by exact_mod_cast p.factorial_pos
    rw [abs_div, abs_mul, abs_of_pos hf]
    calc |mom (fun i => w i * Real.exp (-δ * α i)) α p|
          * |mom (fun j => w' j * Real.exp (δ * β j)) β p| / (p.factorial : ℝ)
        ≤ (A * l ^ p * Real.exp (|δ| * l)) * (A' * l' ^ p * Real.exp (|δ| * l'))
          / (p.factorial : ℝ) :=
          div_le_div_of_nonneg_right
            (mul_le_mul (hm p) (hm' p) (abs_nonneg _) (by positivity)) hf.le
      _ = A * Real.exp (|δ| * l) * (A' * Real.exp (|δ| * l'))
          * ((l * l') ^ p / (p.factorial : ℝ)) := by
          rw [mul_pow]; ring
  have hE : A * Real.exp (|δ| * l) * (A' * Real.exp (|δ| * l')) * Real.exp (l * l')
      = A * A' * Real.exp (|δ| * (l + l') + l * l') := by
    rw [show |δ| * (l + l') + l * l' = |δ| * l + |δ| * l' + l * l' by ring, Real.exp_add,
      Real.exp_add]
    ring
  rw [hE] at habs
  have hAsq := A_sq_le w α
  have hA'sq := A_sq_le w' β
  have h2 : 2 * (A * A') ≤ ((Fintype.card m).factorial : ℝ) * form w α
      + ((Fintype.card n).factorial : ℝ) * form w' β := by
    unfold form
    nlinarith [sq_nonneg (A - A')]
  have hE0 : 0 ≤ Real.exp (|δ| * (l + l') + l * l') := (Real.exp_pos _).le
  calc 2 * |∑ i, ∑ j, (w i * Real.exp (-δ * α i)) * (w' j * Real.exp (δ * β j))
          * Real.exp (α i * β j)|
      ≤ 2 * (A * A' * Real.exp (|δ| * (l + l') + l * l')) :=
        mul_le_mul_of_nonneg_left habs (by norm_num)
    _ = Real.exp (|δ| * (l + l') + l * l') * (2 * (A * A')) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 hE0

end Topimatic.IntermediateBlocks

