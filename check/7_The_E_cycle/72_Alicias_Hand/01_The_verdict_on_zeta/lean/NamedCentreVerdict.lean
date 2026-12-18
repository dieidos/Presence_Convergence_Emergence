import Proof.«6_The_C_cycle».«64_Collective_reception».A10_06_ClosedVerdict

open Topimatic.PointOne

namespace VerdictIntegration

/-- A newly named zero coefficient changes neither the centre of the formal ball
nor the mass with which the scalar error estimate is multiplied. -/
theorem unused_center (S x : ℝ) (cs : Finset ℝ) (a : ℝ → ℝ)
    (fresh : x ∉ cs) (unused : a x = 0) (N M : ℕ) (R : ℝ) (n : ℕ) :
    QCalc S (insert x cs) a N M R n = QCalc S cs a N M R n ∧
    massW S (insert x cs) a = massW S cs a := by
  classical
  constructor <;> simp [QCalc, massW, Finset.sum_insert, fresh, unused]

/-- The radius still uses the absolute values of all named centres. -/
theorem unused_center_radius (S x : ℝ) (cs : Finset ℝ) (a : ℝ → ℝ)
    (fresh : x ∉ cs) (unused : a x = 0) (N M : ℕ) (R : ℝ) (n : ℕ) :
    closedQRadius S (insert x cs) a N M R n =
      closedQRadius S cs a N M R n +
      massW S cs a * (1 / (2 * Real.pi)) *
        (|x| * Real.sqrt (Real.pi / (1 / S ^ 2)) / ((M : ℝ) + 1)) := by
  classical
  have mass := (unused_center S x cs a fresh unused N M R n).2
  have c : centreBound (insert x cs) = |x| + centreBound cs := by
    simp [centreBound, Finset.sum_insert, fresh]
  unfold closedQRadius
  rw [mass, c]
  unfold closedRadius archRadius
  ring

#print axioms unused_center
#print axioms unused_center_radius

/-- Exact boundary construction at the *same* rank and width. Negative coordinates
are available for padding. The constructed real centre need not be rational. -/
theorem exact_boundary_formula (S : ℝ) (m : ℕ) (cs : Finset ℝ) (a : ℝ → ℝ)
    (nonnegative : ∀ c ∈ cs, 0 ≤ c) (unused : ∀ x < 0, a x = 0) :
    let R := S * ((m : ℝ) + 1)
    let n := (m + 1)^5
    let A := QCalc S cs a (m+8+1) m R n
    let B := closedQRadius S cs a (m+8) m R n
    let L := massW S cs a * (1/(2*Real.pi)) * (Real.sqrt (Real.pi/(1/S^2))/((m:ℝ)+1))
    0 < L → B < |A| → ∃ x < 0, x = -((|A| - B) / L) ∧ x ∉ cs ∧
      QCalc S (insert x cs) a (m+8+1) m R n = A ∧
      closedQRadius S (insert x cs) a (m+8) m R n = |A| ∧
      verdictC S (insert x cs) a m = .undecided := by
  dsimp only
  intro slope gap
  let R := S * ((m : ℝ) + 1)
  let n := (m+1)^5
  let A := QCalc S cs a (m+8+1) m R n
  let B := closedQRadius S cs a (m+8) m R n
  let L := massW S cs a * (1/(2*Real.pi)) * (Real.sqrt (Real.pi/(1/S^2))/((m:ℝ)+1))
  change 0 < L at slope
  change B < |A| at gap
  let x := -((|A|-B)/L)
  have neg : x < 0 := neg_neg_of_pos (div_pos (sub_pos.mpr gap) slope)
  have fresh : x ∉ cs := fun hx => (not_le_of_gt neg) (nonnegative x hx)
  have centre := (unused_center S x cs a fresh (unused x neg) (m+8+1) m R n).1
  change QCalc S (insert x cs) a (m+8+1) m R n = A at centre
  have radius : closedQRadius S (insert x cs) a (m+8) m R n = |A| := by
    rw [unused_center_radius S x cs a fresh (unused x neg), abs_of_neg neg]
    change B + massW S cs a * _ * (-x * _ / _) = |A|
    calc
      _ = B + (-x)*L := by dsimp [L]; ring
      _ = |A| := by simp [x, div_mul_cancel₀ _ (ne_of_gt slope)]
  refine ⟨x, neg, rfl, fresh, centre, radius, ?_⟩
  change (if 0 < kappaN (m+8) S then
    verdict (QCalc S (insert x cs) a (m+8+1) m R n)
      (closedQRadius S (insert x cs) a (m+8) m R n) else .undecided) = _
  rw [centre, radius]
  simp [verdict, not_lt.mpr (le_abs_self A), not_lt.mpr (neg_abs_le A)]

#print axioms exact_boundary_formula

theorem exact_boundary_from_strict (S : ℝ) (m : ℕ) (cs : Finset ℝ) (a : ℝ → ℝ)
    (nonnegative : ∀ c ∈ cs, 0 ≤ c) (unused : ∀ x < 0, a x = 0) :
    let R := S * ((m : ℝ) + 1)
    let n := (m + 1)^5
    let A := QCalc S cs a (m+8+1) m R n
    let B := closedQRadius S cs a (m+8) m R n
    let L := massW S cs a * (1/(2*Real.pi)) * (Real.sqrt (Real.pi/(1/S^2))/((m:ℝ)+1))
    0 < L → B < |A| → ∃ x < 0, x ∉ cs ∧
      QCalc S (insert x cs) a (m+8+1) m R n = A ∧
      closedQRadius S (insert x cs) a (m+8) m R n = |A| ∧
      verdictC S (insert x cs) a m = .undecided := by
  dsimp only
  intro hL hgap
  obtain ⟨x, hx, _, h⟩ := exact_boundary_formula S m cs a nonnegative unused hL hgap
  exact ⟨x, hx, h⟩

#print axioms exact_boundary_from_strict

/-- An enclosure of the mass by the aggregated rational weights alone. -/
theorem mass_sandwich (S : ℝ) (cs : Finset ℝ) (a : ℝ → ℝ) :
    (∑ c ∈ cs, (a c)^2) ≤ massW S cs a ∧ massW S cs a ≤ (∑ c ∈ cs, |a c|)^2 := by
  classical
  unfold massW
  constructor
  · apply Finset.sum_le_sum
    intro c hc
    let w := fun d : ℝ => |a c * a d| * Real.exp (-((c-d)^2)/(4*S^2))
    have lower := Finset.single_le_sum (f := w) (fun d _ => by dsimp [w]; positivity) hc
    simpa [w, sq, abs_of_nonneg (mul_self_nonneg (a c))] using lower
  · rw [sq (∑ c ∈ cs, |a c|), Finset.sum_mul]
    apply Finset.sum_le_sum
    intro c _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro d _
    rw [abs_mul]
    apply mul_le_of_le_one_right (by positivity)
    apply Real.exp_le_one_iff.mpr
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)

#print axioms mass_sandwich

/-- The shorter expression for the slope in the receipt. -/
theorem contact_slope_formula (W S : ℝ) (m : ℕ) (hS : 0 < S) :
    W * (1/(2*Real.pi)) * (Real.sqrt (Real.pi/(1/S^2))/((m:ℝ)+1)) =
    W*S/(2*Real.sqrt Real.pi*((m:ℝ)+1)) := by
  rw [div_div_eq_mul_div, div_one, Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq hS.le]
  have hm : (m : ℝ) + 1 ≠ 0 := by positivity
  have hp : Real.sqrt Real.pi ≠ 0 := by positivity
  field_simp [hm, hp, Real.pi_ne_zero]
  linear_combination W * Real.sq_sqrt Real.pi_pos.le

#print axioms contact_slope_formula

/-- Naming several fresh coordinates of weight zero only adds their total
absolute length to the scalar that controls the radius. -/
theorem unused_centres_radius (S : ℝ) (cs zs : Finset ℝ) (a : ℝ → ℝ)
    (fresh : ∀ z ∈ zs, z ∉ cs) (unused : ∀ z ∈ zs, a z = 0)
    (N M : ℕ) (R : ℝ) (n : ℕ) :
    QCalc S (cs ∪ zs) a N M R n = QCalc S cs a N M R n ∧
    massW S (cs ∪ zs) a = massW S cs a ∧
    closedQRadius S (cs ∪ zs) a N M R n = closedQRadius S cs a N M R n +
      massW S cs a * (1/(2*Real.pi)) * (Real.sqrt (Real.pi/(1/S^2))/((M:ℝ)+1)) *
      (∑ z ∈ zs, |z|) := by
  classical
  induction zs using Finset.induction_on with
  | empty => simp
  | @insert x zs hx ih =>
    have old := ih (fun z hz => fresh z (Finset.mem_insert_of_mem hz))
      (fun z hz => unused z (Finset.mem_insert_of_mem hz))
    have outside : x ∉ cs ∪ zs := by
      simp [fresh x (Finset.mem_insert_self x zs), hx]
    have zero := unused x (Finset.mem_insert_self x zs)
    have step := unused_center S x (cs ∪ zs) a outside zero N M R n
    have radius := unused_center_radius S x (cs ∪ zs) a outside zero N M R n
    rw [Finset.union_insert, Finset.sum_insert hx]
    refine ⟨step.1.trans old.1, step.2.trans old.2.1, ?_⟩
    rw [radius, old.2.2, old.2.1]
    ring

#print axioms unused_centres_radius

/-- An exact rational denominator obstruction obtained from any two Farey neighbours.
The strict comparisons with u/v are given after clearing positive denominators. -/
theorem farey_denominator (a b c d u v : ℤ) (hb : 0 < b) (hd : 0 < d)
    (neighbours : b*c-a*d = 1) (lo : a*v < b*u) (hi : d*u < c*v) :
    b+d ≤ v := by
  have first : 1 ≤ b*u-a*v := by omega
  have second : 1 ≤ c*v-d*u := by omega
  calc
    b+d = d*1+b*1 := by ring
    _ ≤ d*(b*u-a*v)+b*(c*v-d*u) := add_le_add
      (mul_le_mul_of_nonneg_left first hd.le) (mul_le_mul_of_nonneg_left second hb.le)
    _ = (b*c-a*d)*v := by ring
    _ = v := by rw [neighbours, one_mul]

#print axioms farey_denominator

end VerdictIntegration
