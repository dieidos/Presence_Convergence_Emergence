/- Principal attachment: T13; location: Proof.
Used by the 33 anchors: none (outside the closure of the 33 anchors).
Role: support of T13, attached to its link of the schema path; not a proved step of the path. -/
import Mathlib

/-! The moment lemma: for a tight block, all moments are controlled by the first `d`.

Abstract setting, without ζ. Real nodes `α_i` (`i` in a finite type of cardinality `d`), real
weights `w_i`, and the moments `mom m = Σ_i w_i·α_i^m`.

* `mom_recurrence`: the moments satisfy the recurrence of the nodal polynomial `∏ (X − α_i)`;
* `mom_le`: if `|α_i| ≤ R`, then `|mom m| ≤ A·λ^m` for every `m`, with `A = Σ_{j<d} |mom j|` and
  `λ = 1 + 2·d·R`;
* `hasSum_form`: `Σ_{i,j} w_i w_j exp(α_i α_j) = Σ_m (mom m)²/m!` (the expanded Gaussian kernel);
* `A_sq_le`: `A² ≤ d!·Σ_{i,j} w_i w_j exp(α_i α_j)`;
* `twisted_form_le`, `point_sq_le`: the twisted form and the combination at a real point are
  dominated by the form.

This serves the two Gaussian inequalities: whatever the cancellations between terms, a block of
`d` terms in a window of radius `R` cannot have large high-order moments without having large
ones among the first `d`. -/

noncomputable section

open Polynomial

namespace Topimatic.TightMoments

variable {n : Type*} [Fintype n]

/-- The moment of order `m` of the weights `w` at the nodes `α`. -/
def mom (w α : n → ℝ) (m : ℕ) : ℝ := ∑ i, w i * α i ^ m

/-! ### The coefficients of the nodal polynomial -/



/-- The nodal polynomial. -/
def nodal (α : n → ℝ) : ℝ[X] := ∏ i, (X - C (α i))

lemma nodal_natDegree (α : n → ℝ) : (nodal α).natDegree = Fintype.card n := by
  unfold nodal
  rw [natDegree_finset_prod_X_sub_C_eq_card, Finset.card_univ]

lemma nodal_monic (α : n → ℝ) : (nodal α).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

lemma nodal_eval (α : n → ℝ) (i : n) : (nodal α).eval (α i) = 0 := by
  unfold nodal
  rw [eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)


/-! ### The moment recurrence -/

/-- **The moments satisfy the recurrence of the nodal polynomial.** -/
theorem mom_recurrence (w α : n → ℝ) (m : ℕ) :
    mom w α (m + Fintype.card n)
      = -∑ k ∈ Finset.range (Fintype.card n), (nodal α).coeff k * mom w α (m + k) := by
  set d := Fintype.card n with hd
  have hsum : ∑ k ∈ Finset.range (d + 1), (nodal α).coeff k * mom w α (m + k) = 0 := by
    have h1 : ∀ i, ∑ k ∈ Finset.range (d + 1), (nodal α).coeff k * α i ^ k = 0 := by
      intro i
      have := eval_eq_sum_range (p := nodal α) (α i)
      rw [nodal_natDegree, nodal_eval] at this
      exact this.symm
    calc ∑ k ∈ Finset.range (d + 1), (nodal α).coeff k * mom w α (m + k)
        = ∑ i, w i * α i ^ m * ∑ k ∈ Finset.range (d + 1), (nodal α).coeff k * α i ^ k := by
          simp only [mom, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
          rw [pow_add]; ring
      _ = 0 := by simp [h1]
  rw [Finset.sum_range_succ] at hsum
  have hlead : (nodal α).coeff d = 1 := by
    have := (nodal_monic α).coeff_natDegree
    rwa [nodal_natDegree] at this
  rw [hlead, one_mul] at hsum
  linarith

/-! ### The coefficients of the nodal polynomial, dominated by those of `(X + R)^d` -/

lemma coeff_mul_dom (P Q : ℝ[X]) (hB : ∀ k, |P.coeff k| ≤ Q.coeff k) {y r : ℝ} (hy : |y| ≤ r)
    (k : ℕ) : |(P * (X - C y)).coeff k| ≤ (Q * (X + C r)).coeff k := by
  have hQ : ∀ k, 0 ≤ Q.coeff k := fun k => (abs_nonneg _).trans (hB k)
  have e : (X + C r : ℝ[X]) = X - C (-r) := by simp
  rw [e]
  cases k with
  | zero =>
    rw [mul_coeff_zero, mul_coeff_zero]
    simp only [coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, mul_neg, abs_neg, abs_mul,
      neg_neg]
    exact mul_le_mul (hB 0) hy (abs_nonneg _) (hQ 0)
  | succ k =>
    rw [coeff_mul_X_sub_C, coeff_mul_X_sub_C]
    have h1 := abs_sub (P.coeff k) (P.coeff (k + 1) * y)
    rw [abs_mul] at h1
    have h2 := mul_le_mul (hB (k + 1)) hy (abs_nonneg _) (hQ (k + 1))
    have h3 := hB k
    linarith

omit [Fintype n] in
lemma coeff_prod_dom (t : Finset n) (α : n → ℝ) {R : ℝ} (hR : ∀ i, |α i| ≤ R) (k : ℕ) :
    |(∏ i ∈ t, (X - C (α i))).coeff k| ≤ ((X + C R) ^ t.card).coeff k := by
  classical
  induction t using Finset.induction_on generalizing k with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, pow_zero, coeff_one]
    split_ifs <;> simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ, mul_comm]
    exact coeff_mul_dom _ _ ih (hR a) k

/-- The coefficients of the nodal polynomial, weighed by `ρ^k`. -/
lemma nodal_weighted_le (α : n → ℝ) {R ρ : ℝ} (hρ : 0 ≤ ρ) (hR : ∀ i, |α i| ≤ R) :
    ∑ k ∈ Finset.range (Fintype.card n + 1), |(nodal α).coeff k| * ρ ^ k
      ≤ (ρ + R) ^ Fintype.card n := by
  have hdeg : ((X + C R : ℝ[X]) ^ Fintype.card n).natDegree < Fintype.card n + 1 := by
    refine Nat.lt_succ_of_le (natDegree_pow_le.trans ?_)
    rw [natDegree_X_add_C, mul_one]
  have he := eval_eq_sum_range' hdeg ρ
  rw [eval_pow, eval_add, eval_X, eval_C] at he
  rw [he]
  refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ (pow_nonneg hρ k)
  have := coeff_prod_dom Finset.univ α hR k
  rwa [Finset.card_univ] at this

lemma one_add_pow_le_two {x : ℝ} (d : ℕ) (hdx : (d : ℝ) * x ≤ 1 / 2) (hx : 0 ≤ x) :
    (1 + x) ^ d ≤ 2 := by
  have h2 : Real.exp (1 / 2) ≤ 2 := by
    have h1 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    have h3 := Real.exp_one_lt_d9
    by_contra hc
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  calc (1 + x) ^ d ≤ Real.exp x ^ d :=
        pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp x]) d
    _ = Real.exp ((d : ℝ) * x) := (Real.exp_nat_mul x d).symm
    _ ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr hdx
    _ ≤ 2 := h2

/-! ### The moments, with a linear rate -/

/-- **All moments are controlled by the first `d`**, for nodes in `[−R, R]`, with the rate
`1 + 2·d·R` (linear in the radius; equal to 1 when all nodes are at 0). -/
theorem mom_le (w α : n → ℝ) {R : ℝ} (hR0 : 0 ≤ R) (hR : ∀ i, |α i| ≤ R) (m : ℕ) :
    |mom w α m| ≤ (∑ j ∈ Finset.range (Fintype.card n), |mom w α j|)
      * (1 + 2 * (Fintype.card n : ℝ) * R) ^ m := by
  have hsum0 := nodal_weighted_le α (ρ := 1 + 2 * (Fintype.card n : ℝ) * R) (by positivity) hR
  set d := Fintype.card n with hd
  set A : ℝ := ∑ j ∈ Finset.range d, |mom w α j| with hA
  set ρ : ℝ := 1 + 2 * (d : ℝ) * R with hρ
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hρ1 : 1 ≤ ρ := by
    have : 0 ≤ 2 * (d : ℝ) * R := by positivity
    linarith
  have hρ0 : 0 < ρ := by linarith
  have hsumc : ∑ k ∈ Finset.range d, |(nodal α).coeff k| * ρ ^ k ≤ ρ ^ d := by
    rw [Finset.sum_range_succ] at hsum0
    have hlead : (nodal α).coeff d = 1 := by
      have := (nodal_monic α).coeff_natDegree
      rwa [nodal_natDegree] at this
    rw [hlead, abs_one, one_mul] at hsum0
    have h2 : (ρ + R) ^ d ≤ 2 * ρ ^ d := by
      have hx : 0 ≤ R / ρ := by positivity
      have hdx : (d : ℝ) * (R / ρ) ≤ 1 / 2 := by
        rw [← mul_div_assoc, div_le_iff₀ hρ0]
        linarith
      have h3 := one_add_pow_le_two d hdx hx
      have e : (ρ + R) ^ d = ρ ^ d * (1 + R / ρ) ^ d := by
        rw [← mul_pow]
        congr 1
        field_simp
      rw [e]
      nlinarith [pow_pos hρ0 d]
    linarith
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases hm : m < d
    · have h1 : |mom w α m| ≤ A :=
        Finset.single_le_sum (f := fun j => |mom w α j|) (fun j _ => abs_nonneg _)
          (Finset.mem_range.mpr hm)
      exact h1.trans (le_mul_of_one_le_right hA0 (one_le_pow₀ hρ1))
    · obtain ⟨m', rfl⟩ : ∃ m', m = m' + d := ⟨m - d, by omega⟩
      rw [mom_recurrence, abs_neg]
      calc |∑ k ∈ Finset.range d, (nodal α).coeff k * mom w α (m' + k)|
          ≤ ∑ k ∈ Finset.range d, |(nodal α).coeff k * mom w α (m' + k)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.range d, |(nodal α).coeff k| * ρ ^ k * (A * ρ ^ m') := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hkd : k < d := Finset.mem_range.mp hk
            rw [abs_mul]
            have hmk := ih (m' + k) (by omega)
            calc |(nodal α).coeff k| * |mom w α (m' + k)|
                ≤ |(nodal α).coeff k| * (A * ρ ^ (m' + k)) :=
                  mul_le_mul_of_nonneg_left hmk (abs_nonneg _)
              _ = |(nodal α).coeff k| * ρ ^ k * (A * ρ ^ m') := by rw [pow_add]; ring
        _ = (∑ k ∈ Finset.range d, |(nodal α).coeff k| * ρ ^ k) * (A * ρ ^ m') :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ ρ ^ d * (A * ρ ^ m') := mul_le_mul_of_nonneg_right hsumc (by positivity)
        _ = A * ρ ^ (m' + d) := by rw [pow_add]; ring

/-! ### The expanded Gaussian kernel -/

/-- **The form is the series of the squared moments.** -/
theorem hasSum_form (w α : n → ℝ) :
    HasSum (fun m : ℕ => mom w α m ^ 2 / (m.factorial : ℝ))
      (∑ i, ∑ j, w i * w j * Real.exp (α i * α j)) := by
  have hexp : ∀ x : ℝ, HasSum (fun m : ℕ => x ^ m / (m.factorial : ℝ)) (Real.exp x) := by
    intro x
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp x
  have h : HasSum (fun m : ℕ => ∑ i, ∑ j, w i * w j * ((α i * α j) ^ m / (m.factorial : ℝ)))
      (∑ i, ∑ j, w i * w j * Real.exp (α i * α j)) :=
    hasSum_sum fun i _ => hasSum_sum fun j _ => (hexp (α i * α j)).mul_left _
  have e : (fun m : ℕ => ∑ i, ∑ j, w i * w j * ((α i * α j) ^ m / (m.factorial : ℝ)))
      = fun m : ℕ => mom w α m ^ 2 / (m.factorial : ℝ) := by
    funext m
    simp only [mom]
    rw [sq, Finset.sum_mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_pow]; ring
  rw [e] at h
  exact h

/-- **The first `d` moments are controlled by the form.** -/
theorem A_sq_le (w α : n → ℝ) :
    (∑ j ∈ Finset.range (Fintype.card n), |mom w α j|) ^ 2
      ≤ ((Fintype.card n).factorial : ℝ) * ∑ i, ∑ j, w i * w j * Real.exp (α i * α j) := by
  set d := Fintype.card n with hd
  have hS := hasSum_form w α
  have hpart : ∑ m ∈ Finset.range d, mom w α m ^ 2 / (m.factorial : ℝ)
      ≤ ∑ i, ∑ j, w i * w j * Real.exp (α i * α j) :=
    sum_le_hasSum _ (fun m _ => by positivity) hS
  -- Cauchy–Schwarz with weights √(m!)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range d)
    (fun m => Real.sqrt (m.factorial : ℝ)) (fun m => |mom w α m| / Real.sqrt (m.factorial : ℝ))
  have e1 : ∀ m : ℕ, Real.sqrt (m.factorial : ℝ) * (|mom w α m| / Real.sqrt (m.factorial : ℝ))
      = |mom w α m| := by
    intro m
    have hpos : 0 < Real.sqrt (m.factorial : ℝ) :=
      Real.sqrt_pos.mpr (by exact_mod_cast m.factorial_pos)
    field_simp
  have e2 : ∀ m : ℕ, (|mom w α m| / Real.sqrt (m.factorial : ℝ)) ^ 2
      = mom w α m ^ 2 / (m.factorial : ℝ) := by
    intro m
    rw [div_pow, sq_abs, Real.sq_sqrt (by positivity)]
  have e3 : ∀ m : ℕ, Real.sqrt (m.factorial : ℝ) ^ 2 = (m.factorial : ℝ) := fun m =>
    Real.sq_sqrt (by positivity)
  simp_rw [e1, e2, e3] at hcs
  have hfact : ∑ m ∈ Finset.range d, (m.factorial : ℝ) ≤ (d.factorial : ℝ) := by
    have : ∀ k : ℕ, ∑ m ∈ Finset.range k, (m.factorial : ℝ) ≤ (k.factorial : ℝ) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rcases Nat.eq_zero_or_pos k with h0 | hpos
        · subst h0; simp
        · rw [Finset.sum_range_succ, Nat.factorial_succ]
          push_cast
          have hk : (1 : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast k.factorial_pos
          have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hpos
          nlinarith
    exact this d
  have hT0 : 0 ≤ ∑ m ∈ Finset.range d, mom w α m ^ 2 / (m.factorial : ℝ) :=
    Finset.sum_nonneg fun m _ => by positivity
  calc (∑ j ∈ Finset.range d, |mom w α j|) ^ 2
      ≤ (∑ m ∈ Finset.range d, (m.factorial : ℝ))
          * ∑ m ∈ Finset.range d, mom w α m ^ 2 / (m.factorial : ℝ) := hcs
    _ ≤ (d.factorial : ℝ) * ∑ m ∈ Finset.range d, mom w α m ^ 2 / (m.factorial : ℝ) :=
        mul_le_mul_of_nonneg_right hfact hT0
    _ ≤ _ := mul_le_mul_of_nonneg_left hpart (by positivity)

/-! ### The twisted moments -/

/-- The expanded Gaussian kernel, on weights `w` and nodes `α`. -/
def form (w α : n → ℝ) : ℝ := ∑ i, ∑ j, w i * w j * Real.exp (α i * α j)

lemma abs_le_of_hasSum {f g : ℕ → ℝ} {a b : ℝ} (hf : HasSum f a) (hg : HasSum g b)
    (h : ∀ p, |f p| ≤ g p) : |a| ≤ b := by
  rw [abs_le]
  constructor
  · have := hasSum_le (fun p => neg_le_of_abs_le (h p)) hg.neg hf
    linarith
  · exact hasSum_le (fun p => le_of_abs_le (h p)) hf hg

/-- The moment of the weights `w_i·cos(t α_i)` is a series in the moments of `w`. -/
lemma mom_cos_le (w α : n → ℝ) {R : ℝ} (hR0 : 0 ≤ R) (hR : ∀ i, |α i| ≤ R) (t : ℝ) (m : ℕ) :
    |mom (fun i => w i * Real.cos (t * α i)) α m|
      ≤ (∑ j ∈ Finset.range (Fintype.card n), |mom w α j|)
        * (1 + 2 * (Fintype.card n : ℝ) * R) ^ m
        * Real.cosh (|t| * (1 + 2 * (Fintype.card n : ℝ) * R)) := by
  set A : ℝ := ∑ j ∈ Finset.range (Fintype.card n), |mom w α j| with hA
  set lam : ℝ := 1 + 2 * (Fintype.card n : ℝ) * R with hlam
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hlam0 : 0 ≤ lam := by positivity
  -- the cosine series, node by node
  have hser : HasSum (fun p : ℕ => (-1) ^ p * t ^ (2 * p) / ((2 * p).factorial : ℝ)
      * mom w α (m + 2 * p)) (mom (fun i => w i * Real.cos (t * α i)) α m) := by
    have h1 : HasSum (fun p : ℕ => ∑ i, w i * α i ^ m
        * ((-1) ^ p * (t * α i) ^ (2 * p) / ((2 * p).factorial : ℝ)))
        (∑ i, w i * α i ^ m * Real.cos (t * α i)) :=
      hasSum_sum fun i _ => (Real.hasSum_cos (t * α i)).mul_left _
    have e1 : (fun p : ℕ => ∑ i, w i * α i ^ m
        * ((-1) ^ p * (t * α i) ^ (2 * p) / ((2 * p).factorial : ℝ)))
        = fun p : ℕ => (-1) ^ p * t ^ (2 * p) / ((2 * p).factorial : ℝ)
          * mom w α (m + 2 * p) := by
      funext p
      simp only [mom, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_pow, pow_add]; ring
    have e2 : ∑ i, w i * α i ^ m * Real.cos (t * α i)
        = mom (fun i => w i * Real.cos (t * α i)) α m := by
      simp only [mom]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [e1, e2] at h1
    exact h1
  have hmaj : HasSum (fun p : ℕ => A * lam ^ m
      * ((|t| * lam) ^ (2 * p) / ((2 * p).factorial : ℝ))) (A * lam ^ m * Real.cosh (|t| * lam)) :=
    (Real.hasSum_cosh (|t| * lam)).mul_left _
  refine abs_le_of_hasSum hser hmaj fun p => ?_
  have hm := mom_le w α hR0 hR (m + 2 * p)
  rw [abs_mul, abs_div, abs_mul, abs_pow, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos (show (0 : ℝ) < ((2 * p).factorial : ℝ) by exact_mod_cast Nat.factorial_pos _)]
  calc |t| ^ (2 * p) / ((2 * p).factorial : ℝ) * |mom w α (m + 2 * p)|
      ≤ |t| ^ (2 * p) / ((2 * p).factorial : ℝ) * (A * lam ^ (m + 2 * p)) :=
        mul_le_mul_of_nonneg_left hm (by positivity)
    _ = A * lam ^ m * ((|t| * lam) ^ (2 * p) / ((2 * p).factorial : ℝ)) := by
        rw [mul_pow, pow_add]; ring

/-- Likewise for the weights `w_i·sin(t α_i)`. -/
lemma mom_sin_le (w α : n → ℝ) {R : ℝ} (hR0 : 0 ≤ R) (hR : ∀ i, |α i| ≤ R) (t : ℝ) (m : ℕ) :
    |mom (fun i => w i * Real.sin (t * α i)) α m|
      ≤ (∑ j ∈ Finset.range (Fintype.card n), |mom w α j|)
        * (1 + 2 * (Fintype.card n : ℝ) * R) ^ m
        * Real.sinh (|t| * (1 + 2 * (Fintype.card n : ℝ) * R)) := by
  set A : ℝ := ∑ j ∈ Finset.range (Fintype.card n), |mom w α j| with hA
  set lam : ℝ := 1 + 2 * (Fintype.card n : ℝ) * R with hlam
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hlam0 : 0 ≤ lam := by positivity
  have hser : HasSum (fun p : ℕ => (-1) ^ p * t ^ (2 * p + 1) / ((2 * p + 1).factorial : ℝ)
      * mom w α (m + (2 * p + 1))) (mom (fun i => w i * Real.sin (t * α i)) α m) := by
    have h1 : HasSum (fun p : ℕ => ∑ i, w i * α i ^ m
        * ((-1) ^ p * (t * α i) ^ (2 * p + 1) / ((2 * p + 1).factorial : ℝ)))
        (∑ i, w i * α i ^ m * Real.sin (t * α i)) :=
      hasSum_sum fun i _ => (Real.hasSum_sin (t * α i)).mul_left _
    have e1 : (fun p : ℕ => ∑ i, w i * α i ^ m
        * ((-1) ^ p * (t * α i) ^ (2 * p + 1) / ((2 * p + 1).factorial : ℝ)))
        = fun p : ℕ => (-1) ^ p * t ^ (2 * p + 1) / ((2 * p + 1).factorial : ℝ)
          * mom w α (m + (2 * p + 1)) := by
      funext p
      simp only [mom, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_pow, pow_add]; ring
    have e2 : ∑ i, w i * α i ^ m * Real.sin (t * α i)
        = mom (fun i => w i * Real.sin (t * α i)) α m := by
      simp only [mom]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [e1, e2] at h1
    exact h1
  have hmaj : HasSum (fun p : ℕ => A * lam ^ m
      * ((|t| * lam) ^ (2 * p + 1) / ((2 * p + 1).factorial : ℝ)))
      (A * lam ^ m * Real.sinh (|t| * lam)) :=
    (Real.hasSum_sinh (|t| * lam)).mul_left _
  refine abs_le_of_hasSum hser hmaj fun p => ?_
  have hm := mom_le w α hR0 hR (m + (2 * p + 1))
  rw [abs_mul, abs_div, abs_mul, abs_pow, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos (show (0 : ℝ) < ((2 * p + 1).factorial : ℝ) by
      exact_mod_cast Nat.factorial_pos _)]
  calc |t| ^ (2 * p + 1) / ((2 * p + 1).factorial : ℝ) * |mom w α (m + (2 * p + 1))|
      ≤ |t| ^ (2 * p + 1) / ((2 * p + 1).factorial : ℝ) * (A * lam ^ (m + (2 * p + 1))) :=
        mul_le_mul_of_nonneg_left hm (by positivity)
    _ = A * lam ^ m * ((|t| * lam) ^ (2 * p + 1) / ((2 * p + 1).factorial : ℝ)) := by
        rw [mul_pow, pow_add]; ring

/-- **The twisted form is dominated by the form.** For nodes in `[−R, R]`, arbitrary real weights,
a phase `φ` and an angle `t`: the form of the weights `w_i·cos(φ + t α_i)` is at most
`d!·exp(2|t|λ + λ²)` times the form of `w`, with `λ = 1 + 2·d·R`. -/
theorem twisted_form_le (w α : n → ℝ) {R : ℝ} (hR0 : 0 ≤ R) (hR : ∀ i, |α i| ≤ R) (φ t : ℝ) :
    form (fun i => w i * Real.cos (φ + t * α i)) α
      ≤ ((Fintype.card n).factorial : ℝ)
        * Real.exp (2 * |t| * (1 + 2 * (Fintype.card n : ℝ) * R)
          + (1 + 2 * (Fintype.card n : ℝ) * R) ^ 2)
        * form w α := by
  set A : ℝ := ∑ j ∈ Finset.range (Fintype.card n), |mom w α j| with hA
  set lam : ℝ := 1 + 2 * (Fintype.card n : ℝ) * R with hlam
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hlam0 : 0 ≤ lam := by positivity
  -- the twisted moment
  have hmom : ∀ m, |mom (fun i => w i * Real.cos (φ + t * α i)) α m|
      ≤ A * lam ^ m * Real.exp (|t| * lam) := by
    intro m
    have e : mom (fun i => w i * Real.cos (φ + t * α i)) α m
        = Real.cos φ * mom (fun i => w i * Real.cos (t * α i)) α m
          - Real.sin φ * mom (fun i => w i * Real.sin (t * α i)) α m := by
      simp only [mom, Finset.mul_sum]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Real.cos_add]; ring
    rw [e]
    have hc := mom_cos_le w α hR0 hR t m
    have hs := mom_sin_le w α hR0 hR t m
    have h1 : |Real.cos φ * mom (fun i => w i * Real.cos (t * α i)) α m|
        ≤ A * lam ^ m * Real.cosh (|t| * lam) := by
      rw [abs_mul]
      calc |Real.cos φ| * |mom (fun i => w i * Real.cos (t * α i)) α m|
          ≤ 1 * |mom (fun i => w i * Real.cos (t * α i)) α m| :=
            mul_le_mul_of_nonneg_right (Real.abs_cos_le_one φ) (abs_nonneg _)
        _ ≤ _ := by rw [one_mul]; exact hc
    have h2 : |Real.sin φ * mom (fun i => w i * Real.sin (t * α i)) α m|
        ≤ A * lam ^ m * Real.sinh (|t| * lam) := by
      rw [abs_mul]
      calc |Real.sin φ| * |mom (fun i => w i * Real.sin (t * α i)) α m|
          ≤ 1 * |mom (fun i => w i * Real.sin (t * α i)) α m| :=
            mul_le_mul_of_nonneg_right (Real.abs_sin_le_one φ) (abs_nonneg _)
        _ ≤ _ := by rw [one_mul]; exact hs
    have hcs : Real.cosh (|t| * lam) + Real.sinh (|t| * lam) = Real.exp (|t| * lam) :=
      Real.cosh_add_sinh _
    calc |Real.cos φ * mom (fun i => w i * Real.cos (t * α i)) α m
          - Real.sin φ * mom (fun i => w i * Real.sin (t * α i)) α m|
        ≤ |Real.cos φ * mom (fun i => w i * Real.cos (t * α i)) α m|
          + |Real.sin φ * mom (fun i => w i * Real.sin (t * α i)) α m| := abs_sub _ _
      _ ≤ A * lam ^ m * Real.cosh (|t| * lam) + A * lam ^ m * Real.sinh (|t| * lam) :=
          add_le_add h1 h2
      _ = A * lam ^ m * Real.exp (|t| * lam) := by rw [← hcs]; ring
  -- the series
  have hS := hasSum_form (fun i => w i * Real.cos (φ + t * α i)) α
  have hexp : HasSum (fun m : ℕ => (lam ^ 2) ^ m / (m.factorial : ℝ)) (Real.exp (lam ^ 2)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (lam ^ 2)
  have hmaj : HasSum (fun m : ℕ => (A * Real.exp (|t| * lam)) ^ 2
      * ((lam ^ 2) ^ m / (m.factorial : ℝ))) ((A * Real.exp (|t| * lam)) ^ 2 * Real.exp (lam ^ 2)) :=
    hexp.mul_left _
  have hle : form (fun i => w i * Real.cos (φ + t * α i)) α
      ≤ (A * Real.exp (|t| * lam)) ^ 2 * Real.exp (lam ^ 2) := by
    refine hasSum_le (fun m => ?_) hS hmaj
    have h := hmom m
    have hsq : mom (fun i => w i * Real.cos (φ + t * α i)) α m ^ 2
        ≤ (A * lam ^ m * Real.exp (|t| * lam)) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h 2
    have hf : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast m.factorial_pos
    calc mom (fun i => w i * Real.cos (φ + t * α i)) α m ^ 2 / (m.factorial : ℝ)
        ≤ (A * lam ^ m * Real.exp (|t| * lam)) ^ 2 / (m.factorial : ℝ) :=
          div_le_div_of_nonneg_right hsq hf.le
      _ = (A * Real.exp (|t| * lam)) ^ 2 * ((lam ^ 2) ^ m / (m.factorial : ℝ)) := by
          rw [← pow_mul, mul_comm 2 m, pow_mul]; ring
  have hAsq := A_sq_le w α
  have e : (A * Real.exp (|t| * lam)) ^ 2 * Real.exp (lam ^ 2)
      = A ^ 2 * Real.exp (2 * |t| * lam + lam ^ 2) := by
    rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
    congr 2
    push_cast; ring
  rw [e] at hle
  refine hle.trans ?_
  have hE : 0 ≤ Real.exp (2 * |t| * lam + lam ^ 2) := (Real.exp_pos _).le
  unfold form
  calc A ^ 2 * Real.exp (2 * |t| * lam + lam ^ 2)
      ≤ (((Fintype.card n).factorial : ℝ) * ∑ i, ∑ j, w i * w j * Real.exp (α i * α j))
        * Real.exp (2 * |t| * lam + lam ^ 2) := mul_le_mul_of_nonneg_right hAsq hE
    _ = _ := by ring

/-! ### The combination at a real point -/

/-- The moments of the weights `w_i·exp(−α_i²/2)`. -/
lemma mom_gauss_le (w α : n → ℝ) {R : ℝ} (hR0 : 0 ≤ R) (hR : ∀ i, |α i| ≤ R) (m : ℕ) :
    |mom (fun i => w i * Real.exp (-(α i ^ 2) / 2)) α m|
      ≤ (∑ j ∈ Finset.range (Fintype.card n), |mom w α j|)
        * (1 + 2 * (Fintype.card n : ℝ) * R) ^ m
        * Real.exp ((1 + 2 * (Fintype.card n : ℝ) * R) ^ 2 / 2) := by
  set A : ℝ := ∑ j ∈ Finset.range (Fintype.card n), |mom w α j| with hA
  set lam : ℝ := 1 + 2 * (Fintype.card n : ℝ) * R with hlam
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hlam0 : 0 ≤ lam := by positivity
  have hexp : ∀ x : ℝ, HasSum (fun q : ℕ => x ^ q / (q.factorial : ℝ)) (Real.exp x) := by
    intro x
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp x
  have hser : HasSum (fun q : ℕ => (-1 / 2) ^ q / (q.factorial : ℝ) * mom w α (m + 2 * q))
      (mom (fun i => w i * Real.exp (-(α i ^ 2) / 2)) α m) := by
    have h1 : HasSum (fun q : ℕ => ∑ i, w i * α i ^ m
        * ((-(α i ^ 2) / 2) ^ q / (q.factorial : ℝ)))
        (∑ i, w i * α i ^ m * Real.exp (-(α i ^ 2) / 2)) :=
      hasSum_sum fun i _ => (hexp (-(α i ^ 2) / 2)).mul_left _
    have e1 : (fun q : ℕ => ∑ i, w i * α i ^ m
        * ((-(α i ^ 2) / 2) ^ q / (q.factorial : ℝ)))
        = fun q : ℕ => (-1 / 2) ^ q / (q.factorial : ℝ) * mom w α (m + 2 * q) := by
      funext q
      simp only [mom, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show -(α i ^ 2) / 2 = (-1 / 2) * α i ^ 2 by ring, mul_pow, ← pow_mul, pow_add]
      ring
    have e2 : ∑ i, w i * α i ^ m * Real.exp (-(α i ^ 2) / 2)
        = mom (fun i => w i * Real.exp (-(α i ^ 2) / 2)) α m := by
      simp only [mom]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [e1, e2] at h1
    exact h1
  have hmaj : HasSum (fun q : ℕ => A * lam ^ m * ((lam ^ 2 / 2) ^ q / (q.factorial : ℝ)))
      (A * lam ^ m * Real.exp (lam ^ 2 / 2)) := (hexp (lam ^ 2 / 2)).mul_left _
  refine abs_le_of_hasSum hser hmaj fun q => ?_
  have hm := mom_le w α hR0 hR (m + 2 * q)
  have hf : (0 : ℝ) < (q.factorial : ℝ) := by exact_mod_cast q.factorial_pos
  rw [abs_mul, abs_div, abs_pow, abs_of_pos hf]
  have hhalf : |(-1 / 2 : ℝ)| = 1 / 2 := by norm_num [abs_of_neg]
  rw [hhalf]
  calc (1 / 2 : ℝ) ^ q / (q.factorial : ℝ) * |mom w α (m + 2 * q)|
      ≤ (1 / 2 : ℝ) ^ q / (q.factorial : ℝ) * (A * lam ^ (m + 2 * q)) :=
        mul_le_mul_of_nonneg_left hm (by positivity)
    _ = A * lam ^ m * ((lam ^ 2 / 2) ^ q / (q.factorial : ℝ)) := by
        have e : lam ^ (m + 2 * q) = lam ^ m * (lam ^ 2) ^ q := by rw [pow_add, pow_mul]
        rw [e, div_pow, div_pow, one_pow]
        field_simp

/-- **The combination at a point.** `|Σ_i w_i·exp(−α_i²/2)·exp(s·α_i)| ≤ A·exp(λ²/2)·exp(|s|λ)`. -/
lemma gen_le (w α : n → ℝ) {R : ℝ} (hR0 : 0 ≤ R) (hR : ∀ i, |α i| ≤ R) (s : ℝ) :
    |∑ i, w i * Real.exp (-(α i ^ 2) / 2) * Real.exp (s * α i)|
      ≤ (∑ j ∈ Finset.range (Fintype.card n), |mom w α j|)
        * Real.exp ((1 + 2 * (Fintype.card n : ℝ) * R) ^ 2 / 2)
        * Real.exp (|s| * (1 + 2 * (Fintype.card n : ℝ) * R)) := by
  set A : ℝ := ∑ j ∈ Finset.range (Fintype.card n), |mom w α j| with hA
  set lam : ℝ := 1 + 2 * (Fintype.card n : ℝ) * R with hlam
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hlam0 : 0 ≤ lam := by positivity
  have hexp : ∀ x : ℝ, HasSum (fun q : ℕ => x ^ q / (q.factorial : ℝ)) (Real.exp x) := by
    intro x
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp x
  set w' : n → ℝ := fun i => w i * Real.exp (-(α i ^ 2) / 2) with hw'
  have hser : HasSum (fun p : ℕ => s ^ p / (p.factorial : ℝ) * mom w' α p)
      (∑ i, w i * Real.exp (-(α i ^ 2) / 2) * Real.exp (s * α i)) := by
    have h1 : HasSum (fun p : ℕ => ∑ i, w' i * ((s * α i) ^ p / (p.factorial : ℝ)))
        (∑ i, w' i * Real.exp (s * α i)) :=
      hasSum_sum fun i _ => (hexp (s * α i)).mul_left _
    have e1 : (fun p : ℕ => ∑ i, w' i * ((s * α i) ^ p / (p.factorial : ℝ)))
        = fun p : ℕ => s ^ p / (p.factorial : ℝ) * mom w' α p := by
      funext p
      simp only [mom, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_pow]; ring
    rw [e1] at h1
    exact h1
  have hmaj : HasSum (fun p : ℕ => A * Real.exp (lam ^ 2 / 2)
      * ((|s| * lam) ^ p / (p.factorial : ℝ)))
      (A * Real.exp (lam ^ 2 / 2) * Real.exp (|s| * lam)) := (hexp (|s| * lam)).mul_left _
  refine abs_le_of_hasSum hser hmaj fun p => ?_
  have hm := mom_gauss_le w α hR0 hR p
  have hf : (0 : ℝ) < (p.factorial : ℝ) := by exact_mod_cast p.factorial_pos
  rw [abs_mul, abs_div, abs_pow, abs_of_pos hf]
  calc |s| ^ p / (p.factorial : ℝ) * |mom w' α p|
      ≤ |s| ^ p / (p.factorial : ℝ) * (A * lam ^ p * Real.exp (lam ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_left hm (by positivity)
    _ = A * Real.exp (lam ^ 2 / 2) * ((|s| * lam) ^ p / (p.factorial : ℝ)) := by
        rw [mul_pow]; ring

/-- **The square of the combination at a point, dominated by the form.** -/
theorem point_sq_le (w α : n → ℝ) {R : ℝ} (hR0 : 0 ≤ R) (hR : ∀ i, |α i| ≤ R) (s : ℝ) :
    (∑ i, w i * Real.exp (-(α i ^ 2) / 2) * Real.exp (s * α i)) ^ 2
      ≤ ((Fintype.card n).factorial : ℝ)
        * Real.exp ((1 + 2 * (Fintype.card n : ℝ) * R) ^ 2
          + 2 * |s| * (1 + 2 * (Fintype.card n : ℝ) * R))
        * form w α := by
  set A : ℝ := ∑ j ∈ Finset.range (Fintype.card n), |mom w α j| with hA
  set lam : ℝ := 1 + 2 * (Fintype.card n : ℝ) * R with hlam
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun j _ => abs_nonneg _
  have h := gen_le w α hR0 hR s
  have hsq : (∑ i, w i * Real.exp (-(α i ^ 2) / 2) * Real.exp (s * α i)) ^ 2
      ≤ (A * Real.exp (lam ^ 2 / 2) * Real.exp (|s| * lam)) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have e : (A * Real.exp (lam ^ 2 / 2) * Real.exp (|s| * lam)) ^ 2
      = A ^ 2 * Real.exp (lam ^ 2 + 2 * |s| * lam) := by
    rw [mul_assoc, ← Real.exp_add, mul_pow, ← Real.exp_nat_mul]
    congr 2
    push_cast; ring
  rw [e] at hsq
  refine hsq.trans ?_
  have hAsq := A_sq_le w α
  have hE : 0 ≤ Real.exp (lam ^ 2 + 2 * |s| * lam) := (Real.exp_pos _).le
  unfold form
  calc A ^ 2 * Real.exp (lam ^ 2 + 2 * |s| * lam)
      ≤ (((Fintype.card n).factorial : ℝ) * ∑ i, ∑ j, w i * w j * Real.exp (α i * α j))
        * Real.exp (lam ^ 2 + 2 * |s| * lam) := mul_le_mul_of_nonneg_right hAsq hE
    _ = _ := by ring

end Topimatic.TightMoments

