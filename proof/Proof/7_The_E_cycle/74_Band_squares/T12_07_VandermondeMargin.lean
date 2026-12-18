/- Principal attachment: T12; location: Proof.
Used by the 33 anchors: none (outside the closure of the 33 anchors).
Role: support of T12, attached to its link of the schema path; not a proved step of the path. -/
import Proof.«7_The_E_cycle».«74_Band_squares».T12_05_DenseBlocks
import Mathlib.LinearAlgebra.Lagrange

/-! The explicit margin of a regular block: the inverse of a Vandermonde matrix, bounded through
Lagrange interpolation.

The margin `1/Σ(M⁻¹)²` of a regular block has no numerical value there. Here:
* `Lam x i = ∏_{j ≠ i} (1 + |x_j|)/|x_i − x_j|` bounds every coefficient of the Lagrange
  polynomial of node `i` (`coeff_basis_le`);
* `vandermonde_margin`: for distinct nodes, `Σ w_k² ≤ N·(Σ_i Lam_i²)·Σ_i (Σ_k x_i^k w_k)²`;
* `regular_margin`: for the witness table of a regular block, with witnesses at distance at most
  `R` from the first centre, `(α·β)²·Σ v² ≤ N·(Σ Lam²)·Σ (M v)²`, where `α = exp(−R²/(2S²))` and
  `β = exp(−(N h)²/(2S²))`;
* `regular_block_gap`: the same margin made explicit through the gap between the witnesses. -/

noncomputable section

open Matrix Topimatic Polynomial

namespace Topimatic.VandermondeMargin

open RigidityFull Precision TauMuBounds DenseBlocks

/-! ### The coefficients of a Lagrange polynomial -/

/-- Multiplying by a Lagrange divisor multiplies the sup of the coefficients by
`|(x − y)⁻¹|·(1 + |y|)`. -/
lemma coeff_mul_basisDivisor_le (P : ℝ[X]) {B : ℝ} (hB : ∀ k, |P.coeff k| ≤ B) (x y : ℝ) (k : ℕ) :
    |(P * Lagrange.basisDivisor x y).coeff k| ≤ B * (|(x - y)⁻¹| * (1 + |y|)) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hfac : P * Lagrange.basisDivisor x y = C (x - y)⁻¹ * (P * (X - C y)) := by
    unfold Lagrange.basisDivisor; ring
  rw [hfac, coeff_C_mul, abs_mul]
  have hin : |(P * (X - C y)).coeff k| ≤ B * (1 + |y|) := by
    cases k with
    | zero =>
      rw [mul_coeff_zero]
      simp only [coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, mul_neg, abs_neg, abs_mul]
      nlinarith [hB 0, abs_nonneg y, abs_nonneg (P.coeff 0)]
    | succ k =>
      rw [coeff_mul_X_sub_C]
      have h1 := abs_sub (P.coeff k) (P.coeff (k + 1) * y)
      rw [abs_mul] at h1
      nlinarith [hB k, hB (k + 1), abs_nonneg y, abs_nonneg (P.coeff (k + 1))]
  calc |(x - y)⁻¹| * |(P * (X - C y)).coeff k| ≤ |(x - y)⁻¹| * (B * (1 + |y|)) :=
        mul_le_mul_of_nonneg_left hin (abs_nonneg _)
    _ = B * (|(x - y)⁻¹| * (1 + |y|)) := by ring

lemma coeff_prod_basisDivisor_le {ι : Type*} [DecidableEq ι] (t : Finset ι) (v : ι → ℝ) (x : ℝ)
    (k : ℕ) :
    |(∏ j ∈ t, Lagrange.basisDivisor x (v j)).coeff k|
      ≤ ∏ j ∈ t, (|(x - v j)⁻¹| * (1 + |v j|)) := by
  induction t using Finset.induction_on generalizing k with
  | empty =>
    simp only [Finset.prod_empty, coeff_one]
    split_ifs <;> simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, mul_comm, mul_comm (|(x - v a)⁻¹| * _)]
    exact coeff_mul_basisDivisor_le _ ih x (v a) k

variable {N : ℕ}

/-- The Lagrange constant of node `i`. -/
def Lam (x : Fin N → ℝ) (i : Fin N) : ℝ :=
  ∏ j ∈ Finset.univ.erase i, (|(x i - x j)⁻¹| * (1 + |x j|))

lemma Lam_nonneg (x : Fin N → ℝ) (i : Fin N) : 0 ≤ Lam x i :=
  Finset.prod_nonneg fun j _ => by positivity

lemma coeff_basis_le (x : Fin N → ℝ) (i : Fin N) (k : ℕ) :
    |(Lagrange.basis Finset.univ x i).coeff k| ≤ Lam x i := by
  unfold Lagrange.basis Lam
  exact coeff_prod_basisDivisor_le _ x (x i) k

/-! ### The margin of a Vandermonde matrix -/

/-- The polynomial with coefficients `w`. -/
def poly (w : Fin N → ℝ) : ℝ[X] := ∑ k : Fin N, C (w k) * X ^ (k : ℕ)

lemma coeff_poly (w : Fin N → ℝ) (m : ℕ) :
    (poly w).coeff m = if h : m < N then w ⟨m, h⟩ else 0 := by
  unfold poly
  rw [finset_sum_coeff]
  simp only [coeff_C_mul, coeff_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨m, h⟩ : Fin N)]
    · simp
    · intro b _ hb
      rw [if_neg, mul_zero]
      intro e
      exact hb (Fin.ext e.symm)
    · intro hn
      exact absurd (Finset.mem_univ _) hn
  · refine Finset.sum_eq_zero fun k _ => ?_
    rw [if_neg, mul_zero]
    intro e
    exact h (e ▸ k.2)

lemma eval_poly (w : Fin N → ℝ) (t : ℝ) : (poly w).eval t = ∑ k : Fin N, t ^ (k : ℕ) * w k := by
  unfold poly
  rw [eval_finset_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [eval_mul, eval_C, eval_pow, eval_X, mul_comm]

/-- **The margin of a Vandermonde matrix**, for pairwise distinct nodes. -/
theorem vandermonde_margin (x : Fin N → ℝ) (hx : Function.Injective x) (w : Fin N → ℝ) :
    ∑ k, w k ^ 2 ≤ (N : ℝ) * (∑ i, Lam x i ^ 2) * ∑ i, (∑ k : Fin N, x i ^ (k : ℕ) * w k) ^ 2 := by
  have hdeg : (poly w).degree < (Finset.univ : Finset (Fin N)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    refine (degree_lt_iff_coeff_zero _ _).mpr fun m hm => ?_
    rw [coeff_poly, dif_neg (by omega)]
  have hint := Lagrange.eq_interpolate (s := Finset.univ) (v := x) (f := poly w)
    (fun a _ b _ h => hx h) hdeg
  have hk : ∀ k : Fin N, w k ^ 2
      ≤ (∑ i, Lam x i ^ 2) * ∑ i, (∑ l : Fin N, x i ^ (l : ℕ) * w l) ^ 2 := by
    intro k
    have hc : w k = ∑ i, (poly w).eval (x i) * (Lagrange.basis Finset.univ x i).coeff k := by
      have h1 := congrArg (fun p : ℝ[X] => p.coeff (k : ℕ)) hint
      simp only [Lagrange.interpolate_apply, finset_sum_coeff, coeff_C_mul] at h1
      rw [coeff_poly, dif_pos k.2] at h1
      exact h1
    have habs : |w k| ≤ ∑ i, |(poly w).eval (x i)| * Lam x i := by
      rw [hc]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (coeff_basis_le x i k) (abs_nonneg _)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
      (fun i => |(poly w).eval (x i)|) (fun i => Lam x i)
    simp only [sq_abs] at hcs
    have hsq : w k ^ 2 ≤ (∑ i, |(poly w).eval (x i)| * Lam x i) ^ 2 := by
      rw [← sq_abs (w k)]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    simp_rw [eval_poly] at hcs hsq
    calc w k ^ 2 ≤ _ := hsq
      _ ≤ _ := hcs
      _ = _ := by ring
  calc ∑ k, w k ^ 2
      ≤ ∑ _k : Fin N, (∑ i, Lam x i ^ 2) * ∑ i, (∑ l : Fin N, x i ^ (l : ℕ) * w l) ^ 2 :=
        Finset.sum_le_sum fun k _ => hk k
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-! ### The witness table of a regular block -/

variable {ι : Type*}

/-- The Vandermonde nodes of a regular block. -/
def node (Z : Spectrum ι) (S c₀ h : ℝ) (z : Fin N → ι) (j : Fin N) : ℝ :=
  Real.exp (((Z.γ (z j)).re - c₀) * h / S ^ 2)

lemma Mw_regular (Z : Spectrum ι) {S : ℝ} (hS : 0 < S) (c₀ h : ℝ) (z : Fin N → ι) (j k : Fin N) :
    Mw Z S (fun k : Fin N => c₀ + (k : ℕ) * h) z j k
      = Real.exp (-(((Z.γ (z j)).re - c₀) ^ 2) / (2 * S ^ 2)) * node Z S c₀ h z j ^ (k : ℕ)
        * Real.exp (-(((k : ℕ) : ℝ) * h) ^ 2 / (2 * S ^ 2)) := by
  have hS2 : (S ^ 2 : ℝ) ≠ 0 := by positivity
  simp only [Mw, node]
  rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
  congr 1
  field_simp
  ring

/-- **The margin of the witness table of a regular block.** -/
theorem regular_margin (Z : Spectrum ι) {S : ℝ} (hS : 0 < S) (c₀ h R : ℝ) (z : Fin N → ι)
    (hre : Function.Injective fun k => (Z.γ (z k)).re) (hh : h ≠ 0)
    (hR : ∀ j, |(Z.γ (z j)).re - c₀| ≤ R) (v : Fin N → ℝ) :
    (Real.exp (-(R ^ 2) / (2 * S ^ 2)) * Real.exp (-((N : ℝ) * h) ^ 2 / (2 * S ^ 2))) ^ 2
        * ∑ k, v k ^ 2
      ≤ (N : ℝ) * (∑ i, Lam (node Z S c₀ h z) i ^ 2)
        * ∑ j, (∑ l, Mw Z S (fun k : Fin N => c₀ + (k : ℕ) * h) z j l * v l) ^ 2 := by
  have hS2 : (0 : ℝ) < 2 * S ^ 2 := by positivity
  set α : ℝ := Real.exp (-(R ^ 2) / (2 * S ^ 2)) with hα
  set β : ℝ := Real.exp (-((N : ℝ) * h) ^ 2 / (2 * S ^ 2)) with hβ
  set a : Fin N → ℝ := fun j => Real.exp (-(((Z.γ (z j)).re - c₀) ^ 2) / (2 * S ^ 2)) with ha
  set b : Fin N → ℝ := fun k => Real.exp (-(((k : ℕ) : ℝ) * h) ^ 2 / (2 * S ^ 2)) with hb
  set x := node Z S c₀ h z with hx
  have hα0 : 0 < α := Real.exp_pos _
  have hβ0 : 0 < β := Real.exp_pos _
  have haα : ∀ j, α ≤ a j := by
    intro j
    refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ hS2.le)
    have : ((Z.γ (z j)).re - c₀) ^ 2 ≤ R ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hR j) 2
    linarith
  have hbβ : ∀ k : Fin N, β ≤ b k := by
    intro k
    refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ hS2.le)
    have hk : ((k : ℕ) : ℝ) ≤ N := by exact_mod_cast k.2.le
    have hk0 : (0 : ℝ) ≤ ((k : ℕ) : ℝ) := Nat.cast_nonneg _
    have : (((k : ℕ) : ℝ) * h) ^ 2 ≤ ((N : ℝ) * h) ^ 2 := by
      rw [mul_pow, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hk0 hk 2) (sq_nonneg h)
    linarith
  have hxinj : Function.Injective x := by
    intro j k hjk
    simp only [hx, node] at hjk
    have h1 := Real.exp_injective hjk
    have hSne : (S ^ 2 : ℝ) ≠ 0 := by positivity
    field_simp at h1
    have h3 : (Z.γ (z j)).re = (Z.γ (z k)).re := by linarith
    exact hre h3
  -- the polynomial with coefficients w = b·v
  set w : Fin N → ℝ := fun k => b k * v k with hw
  have hV := vandermonde_margin x hxinj w
  have hrow : ∀ j, ∑ l, Mw Z S (fun k : Fin N => c₀ + (k : ℕ) * h) z j l * v l
      = a j * ∑ l : Fin N, x j ^ (l : ℕ) * w l := by
    intro j
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Mw_regular Z hS c₀ h z j l]
    simp only [hw, ha, hb, hx]
    ring
  have hD0 : 0 ≤ (N : ℝ) * ∑ i, Lam x i ^ 2 :=
    mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun i _ => sq_nonneg _)
  -- β² Σ v² ≤ Σ w²
  have h1 : β ^ 2 * ∑ k, v k ^ 2 ≤ ∑ k, w k ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    simp only [hw]
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hβ0.le (hbβ k) 2) (sq_nonneg _)
  -- α² Σ (Σ x^k w)² ≤ Σ (M v)²
  have h2 : α ^ 2 * ∑ j, (∑ l : Fin N, x j ^ (l : ℕ) * w l) ^ 2
      ≤ ∑ j, (∑ l, Mw Z S (fun k : Fin N => c₀ + (k : ℕ) * h) z j l * v l) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [hrow j, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hα0.le (haα j) 2) (sq_nonneg _)
  have hα2 : 0 ≤ α ^ 2 := sq_nonneg _
  calc (α * β) ^ 2 * ∑ k, v k ^ 2 = α ^ 2 * (β ^ 2 * ∑ k, v k ^ 2) := by ring
    _ ≤ α ^ 2 * ∑ k, w k ^ 2 := mul_le_mul_of_nonneg_left h1 hα2
    _ ≤ α ^ 2 * ((N : ℝ) * (∑ i, Lam x i ^ 2)
          * ∑ i, (∑ k : Fin N, x i ^ (k : ℕ) * w k) ^ 2) := mul_le_mul_of_nonneg_left hV hα2
    _ = (N : ℝ) * (∑ i, Lam x i ^ 2)
          * (α ^ 2 * ∑ i, (∑ k : Fin N, x i ^ (k : ℕ) * w k) ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 hD0


/-! ### The margin quantified by the gap between the witnesses -/

/-- If the nodes lie in `[0, X]` and are pairwise at least `d > 0` apart, each Lagrange constant
is at most `((1 + X)/d)^(N − 1)`. -/
lemma Lam_le (x : Fin N → ℝ) {X d : ℝ} (hd : 0 < d) (hx0 : ∀ j, 0 ≤ x j) (hxX : ∀ j, x j ≤ X)
    (hsep : ∀ i j, i ≠ j → d ≤ |x i - x j|) (i : Fin N) :
    Lam x i ≤ ((1 + X) / d) ^ (N - 1) := by
  unfold Lam
  have hfac : ∀ j ∈ Finset.univ.erase i, |(x i - x j)⁻¹| * (1 + |x j|) ≤ (1 + X) / d := by
    intro j hj
    have hji : i ≠ j := fun e => (Finset.mem_erase.mp hj).1 e.symm
    have h1 : |(x i - x j)⁻¹| ≤ d⁻¹ := by
      rw [abs_inv]
      exact inv_anti₀ hd (hsep i j hji)
    have h2 : 1 + |x j| ≤ 1 + X := by rw [abs_of_nonneg (hx0 j)]; linarith [hxX j]
    have h3 : (0 : ℝ) ≤ 1 + |x j| := by positivity
    calc |(x i - x j)⁻¹| * (1 + |x j|) ≤ d⁻¹ * (1 + X) :=
          mul_le_mul h1 h2 h3 (inv_nonneg.mpr hd.le)
      _ = (1 + X) / d := by rw [div_eq_mul_inv, mul_comm]
  calc ∏ j ∈ Finset.univ.erase i, (|(x i - x j)⁻¹| * (1 + |x j|))
      ≤ ∏ _j ∈ Finset.univ.erase i, ((1 + X) / d) :=
        Finset.prod_le_prod (fun j _ => by positivity) hfac
    _ = ((1 + X) / d) ^ (N - 1) := by
        rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
          Fintype.card_fin]

/-- The nodes of a regular block whose witnesses lie in `[c₀, c₀ + R]` and are `g` apart. -/
lemma node_bounds (Z : Spectrum ι) {S h R g : ℝ} (hS : 0 < S) (hh : 0 < h) (c₀ : ℝ)
    (z : Fin N → ι) (hlo : ∀ j, c₀ ≤ (Z.γ (z j)).re) (hhi : ∀ j, (Z.γ (z j)).re ≤ c₀ + R)
    (hgap : ∀ i j, i ≠ j → g ≤ |(Z.γ (z i)).re - (Z.γ (z j)).re|) :
    (∀ j, 1 ≤ node Z S c₀ h z j) ∧ (∀ j, node Z S c₀ h z j ≤ Real.exp (R * h / S ^ 2)) ∧
      ∀ i j, i ≠ j → g * h / S ^ 2 ≤ |node Z S c₀ h z i - node Z S c₀ h z j| := by
  have hS2 : (0 : ℝ) < S ^ 2 := by positivity
  have h1 : ∀ j, 1 ≤ node Z S c₀ h z j := fun j => by
    unfold node
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (div_nonneg (mul_nonneg (by linarith [hlo j]) hh.le) hS2.le)
  refine ⟨h1, fun j => ?_, ?_⟩
  · unfold node
    refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ hS2.le)
    exact mul_le_mul_of_nonneg_right (by linarith [hhi j]) hh.le
  · -- for a ≥ b: x_a − x_b = x_b (e^Δ − 1) ≥ Δ
    have key : ∀ a b : Fin N, (Z.γ (z b)).re ≤ (Z.γ (z a)).re →
        ((Z.γ (z a)).re - (Z.γ (z b)).re) * h / S ^ 2
          ≤ node Z S c₀ h z a - node Z S c₀ h z b := by
      intro a b hab
      set Δ : ℝ := ((Z.γ (z a)).re - (Z.γ (z b)).re) * h / S ^ 2 with hΔ
      have hΔ0 : 0 ≤ Δ := div_nonneg (mul_nonneg (by linarith) hh.le) hS2.le
      have e : node Z S c₀ h z a = node Z S c₀ h z b * Real.exp Δ := by
        unfold node
        rw [← Real.exp_add]
        congr 1
        rw [hΔ]; field_simp; ring
      rw [e]
      have hexp : 1 + Δ ≤ Real.exp Δ := by linarith [Real.add_one_le_exp Δ]
      nlinarith [h1 b, mul_nonneg (sub_nonneg.mpr (h1 b)) hΔ0]
    intro i j hij
    have hg := hgap i j hij
    rcases le_total (Z.γ (z j)).re (Z.γ (z i)).re with hle | hle
    · have hk := key i j hle
      rw [abs_of_nonneg (by linarith)] at hg
      have : g * h / S ^ 2 ≤ ((Z.γ (z i)).re - (Z.γ (z j)).re) * h / S ^ 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hg hh.le) hS2.le
      exact (this.trans hk).trans (le_abs_self _)
    · have hk := key j i hle
      rw [abs_sub_comm, abs_of_nonneg (by linarith)] at hg
      have : g * h / S ^ 2 ≤ ((Z.γ (z j)).re - (Z.γ (z i)).re) * h / S ^ 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hg hh.le) hS2.le
      rw [abs_sub_comm]
      exact (this.trans hk).trans (le_abs_self _)

/-- **The regular block, margin quantified by the gap between the witness zeros.** Witnesses in
`[c₀, c₀ + R]`, pairwise at least `g > 0` apart, step `h > 0`. With
`D = N²·((1 + exp(R h/S²))·S²/(g h))^(2(N−1))`: `((α·β)²/D − ε_S(L)·N)·Σ v² ≤ Q(G)`. -/
theorem regular_block_gap (Z : Spectrum ι) {ν : ℝ → ℝ} {H S L : ℝ}
    (hPT : PlattTrudgian Z H) (hC : TrudgianWindowCount Z ν H) (hS : 0 < S) (hL : 0 ≤ L)
    (hν : ∀ j : ℕ, 0 ≤ ν (H + j))
    (hsum : Summable (fun j : ℕ => ν (H + j) * Real.exp (-(L + j) ^ 2 / S ^ 2)))
    (c₀ : ℝ) {h R g : ℝ} (hh : 0 < h) (hg : 0 < g)
    (hc : ∀ k : Fin N, |c₀ + (k : ℕ) * h| ≤ H - L)
    (z : Fin N → ι) (hzH : ∀ k, |(Z.γ (z k)).re| ≤ H)
    (hlo : ∀ j, c₀ ≤ (Z.γ (z j)).re) (hhi : ∀ j, (Z.γ (z j)).re ≤ c₀ + R)
    (hgap : ∀ i j, i ≠ j → g ≤ |(Z.γ (z i)).re - (Z.γ (z j)).re|) (v : Fin N → ℝ) :
    ((Real.exp (-(R ^ 2) / (2 * S ^ 2)) * Real.exp (-((N : ℝ) * h) ^ 2 / (2 * S ^ 2))) ^ 2
          / ((N : ℝ) ^ 2 * (((1 + Real.exp (R * h / S ^ 2)) / (g * h / S ^ 2)) ^ (N - 1)) ^ 2)
        - thmQV_eps ν H S L * (N : ℝ)) * ∑ k, v k ^ 2
      ≤ quad (Wm Z S (fun k : Fin N => c₀ + (k : ℕ) * h)) v := by
  have hS2 : (0 : ℝ) < S ^ 2 := by positivity
  have hd : 0 < g * h / S ^ 2 := by positivity
  obtain ⟨hx1, hxX, hxsep⟩ := node_bounds Z hS hh c₀ z hlo hhi hgap
  have hre : Function.Injective fun k => (Z.γ (z k)).re := by
    intro i j hij
    by_contra hne
    have := hgap i j hne
    simp only at hij
    rw [hij, sub_self, abs_zero] at this
    linarith
  have hR : ∀ j, |(Z.γ (z j)).re - c₀| ≤ R := fun j => by
    rw [abs_le]; constructor <;> linarith [hlo j, hhi j]
  set Cst : ℝ := ((1 + Real.exp (R * h / S ^ 2)) / (g * h / S ^ 2)) ^ (N - 1) with hCst
  have hCst0 : 0 ≤ Cst := by positivity
  have hLam : ∀ i, Lam (node Z S c₀ h z) i ^ 2 ≤ Cst ^ 2 := fun i =>
    pow_le_pow_left₀ (Lam_nonneg _ i)
      (Lam_le _ hd (fun j => by linarith [hx1 j]) hxX hxsep i) 2
  have hsumLam : ∑ i, Lam (node Z S c₀ h z) i ^ 2 ≤ (N : ℝ) * Cst ^ 2 := by
    calc ∑ i, Lam (node Z S c₀ h z) i ^ 2 ≤ ∑ _i : Fin N, Cst ^ 2 :=
          Finset.sum_le_sum fun i _ => hLam i
      _ = (N : ℝ) * Cst ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hzinj : Function.Injective z := fun a b hab => hre (by simp [hab])
  have := blessed_of_sigma Z hPT hC hS hL hν hsum (fun k : Fin N => c₀ + (k : ℕ) * h) hc z hzinj hzH
    (σ := (Real.exp (-(R ^ 2) / (2 * S ^ 2)) * Real.exp (-((N : ℝ) * h) ^ 2 / (2 * S ^ 2))) ^ 2
          / ((N : ℝ) ^ 2 * Cst ^ 2))
    (fun w => by
      have hm := regular_margin Z hS c₀ h R z hre hh.ne' hR w
      have hT : 0 ≤ ∑ j, (∑ l, Mw Z S (fun k : Fin N => c₀ + (k : ℕ) * h) z j l * w l) ^ 2 :=
        Finset.sum_nonneg fun j _ => sq_nonneg _
      have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
      have hD0 : 0 ≤ (N : ℝ) ^ 2 * Cst ^ 2 := by positivity
      have hm2 : (Real.exp (-(R ^ 2) / (2 * S ^ 2))
            * Real.exp (-((N : ℝ) * h) ^ 2 / (2 * S ^ 2))) ^ 2 * ∑ k, w k ^ 2
          ≤ ((N : ℝ) ^ 2 * Cst ^ 2)
            * ∑ j, (∑ l, Mw Z S (fun k : Fin N => c₀ + (k : ℕ) * h) z j l * w l) ^ 2 := by
        refine hm.trans (mul_le_mul_of_nonneg_right ?_ hT)
        calc (N : ℝ) * ∑ i, Lam (node Z S c₀ h z) i ^ 2 ≤ (N : ℝ) * ((N : ℝ) * Cst ^ 2) :=
              mul_le_mul_of_nonneg_left hsumLam hN0
          _ = (N : ℝ) ^ 2 * Cst ^ 2 := by ring
      rcases hD0.eq_or_lt with h0 | hpos
      · rw [← h0, div_zero, zero_mul]; exact hT
      · rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
        linarith) v
  simpa using this

end Topimatic.VandermondeMargin

