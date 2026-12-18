/- Principal attachment: T7; location: Proof.
Used by the 33 anchors: none (outside the closure of the 33 anchors).
Role: support of T7, attached to its link of the schema path; not a proved step of the path. -/
import Proof.«5_The_P_cycle».«53_Returning_readings».T07_10_TightStatement

/-! Terms coinciding at one centre: moments and the Hankel form.

A combination of `N` translates coinciding at `m` is `P(z − m) · g_S(z − m)`, with `P` a real
polynomial of degree `< N` (`jet`). Its form is the Hankel form of the moments

  `μ_j(m) = Σ_γ Re[(γ − m)^j · e^{−(γ − m)²/S²}]`  (`mu`).

This file proves, for every `Spectrum`:
* `summable_muTerm`: the moment series converges absolutely, at every order;
* `Q_jet`: `Q(P·g) = Σ p_a p_b μ_{a+b}(m)`, the Hankel form (`hank`);

These statements hold for every spectrum: they prove no positivity for ζ. -/

noncomputable section

open Matrix Topimatic

namespace Topimatic.XorTight

open RigidityFull

variable {ι : Type*}

/-! ## The moments -/

/-- The term of the zero `i` in the moment of order `j` at the centre `m`. -/
def muTerm (γ : ι → ℂ) (S m : ℝ) (j : ℕ) (i : ι) : ℂ :=
  (γ i - m) ^ j * Complex.exp (-((γ i - m) ^ 2) / (S : ℂ) ^ 2)

/-- **The moment of order `j`** at the centre `m`, at width `S`. -/
def mu (γ : ι → ℂ) (S m : ℝ) (j : ℕ) : ℝ := ∑' i, (muTerm γ S m j i).re


/-- `e^{a|x|} e^{−x²/S²} ≤ e^{a²S²/2} e^{−x²/(2S²)}`. -/
lemma exp_abs_gauss {S : ℝ} (hS : 0 < S) (a x : ℝ) :
    Real.exp (a * |x|) * Real.exp (-(x ^ 2) * (1 / S ^ 2))
      ≤ Real.exp (a ^ 2 * S ^ 2 / 2) * Real.exp (-(x ^ 2) * (1 / (2 * S ^ 2))) := by
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have hS2 : 0 < S ^ 2 := by positivity
  have hx : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
  have key : a ^ 2 * S ^ 2 / 2 + -(x ^ 2) * (1 / (2 * S ^ 2))
      - (a * |x| + -(x ^ 2) * (1 / S ^ 2)) = (a * S ^ 2 - |x|) ^ 2 / (2 * S ^ 2) := by
    rw [hx]
    field_simp
    ring
  have : 0 ≤ (a * S ^ 2 - |x|) ^ 2 / (2 * S ^ 2) := by positivity
  linarith

/-- The norm of the Gaussian term of a zero. -/
lemma norm_exp_le (Z : Spectrum ι) {S : ℝ} (hS : 0 < S) (m : ℝ) (i : ι) :
    ‖Complex.exp (-((Z.γ i - m) ^ 2) / (S : ℂ) ^ 2)‖
      ≤ Real.exp (1 / (4 * S ^ 2)) * Real.exp (-(((Z.γ i).re - m) ^ 2) * (1 / S ^ 2)) := by
  rw [← g_sq, norm_pow]
  have h := norm_g_sub_le S m hS.ne' (Z.γ i) (Z.strip i)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  refine h2.trans (le_of_eq ?_)
  rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
  congr 2
  · push_cast; field_simp; norm_num
  · push_cast; field_simp

/-- The distance from a zero to the centre. -/
lemma norm_sub_le (Z : Spectrum ι) (m : ℝ) (i : ι) :
    ‖Z.γ i - m‖ ≤ |(Z.γ i).re - m| + 1 / 2 := by
  have h := Complex.norm_le_abs_re_add_abs_im (Z.γ i - m)
  have hre : (Z.γ i - (m : ℂ)).re = (Z.γ i).re - m := by simp
  have him : (Z.γ i - (m : ℂ)).im = (Z.γ i).im := by simp
  rw [hre, him] at h
  linarith [(Z.strip i).le]

/-- The constant in the bound on the moments. -/
def muConst (S : ℝ) (j : ℕ) : ℝ :=
  (j.factorial : ℝ) * Real.exp (1 / 2) * Real.exp (1 / (4 * S ^ 2)) * Real.exp (S ^ 2 / 2)

/-- Bound on the term of a zero in the moment of order `j`. -/
lemma norm_muTerm_le (Z : Spectrum ι) {S : ℝ} (hS : 0 < S) (m : ℝ) (j : ℕ) (i : ι) :
    ‖muTerm Z.γ S m j i‖
      ≤ muConst S j * Real.exp (-(((Z.γ i).re - m) ^ 2) * (1 / (2 * S ^ 2))) := by
  set x := (Z.γ i).re - m with hx
  have h1 : ‖(Z.γ i - m) ^ j‖ ≤ (j.factorial : ℝ) * Real.exp (|x| + 1 / 2) := by
    rw [norm_pow]
    have hy : 0 ≤ |x| + 1 / 2 := by positivity
    have hp := Real.pow_div_factorial_le_exp (|x| + 1 / 2) hy j
    have hf : (0 : ℝ) < j.factorial := by exact_mod_cast j.factorial_pos
    have h3 : (|x| + 1 / 2) ^ j ≤ (j.factorial : ℝ) * Real.exp (|x| + 1 / 2) := by
      rw [div_le_iff₀ hf] at hp
      linarith
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le Z m i) j).trans h3
  have h2 := norm_exp_le Z hS m i
  have h3 := exp_abs_gauss hS 1 x
  rw [one_mul, one_pow, one_mul] at h3
  unfold muTerm
  rw [norm_mul]
  calc ‖(Z.γ i - m) ^ j‖ * ‖Complex.exp (-((Z.γ i - m) ^ 2) / (S : ℂ) ^ 2)‖
      ≤ ((j.factorial : ℝ) * Real.exp (|x| + 1 / 2))
          * (Real.exp (1 / (4 * S ^ 2)) * Real.exp (-(x ^ 2) * (1 / S ^ 2))) :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = (j.factorial : ℝ) * Real.exp (1 / 2) * Real.exp (1 / (4 * S ^ 2))
          * (Real.exp |x| * Real.exp (-(x ^ 2) * (1 / S ^ 2))) := by
        rw [Real.exp_add]; ring
    _ ≤ (j.factorial : ℝ) * Real.exp (1 / 2) * Real.exp (1 / (4 * S ^ 2))
          * (Real.exp (S ^ 2 / 2) * Real.exp (-(x ^ 2) * (1 / (2 * S ^ 2)))) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = muConst S j * Real.exp (-(x ^ 2) * (1 / (2 * S ^ 2))) := by
        unfold muConst; ring

/-- **The moments converge absolutely**, at every order. -/
theorem summable_muTerm (Z : Spectrum ι) {S : ℝ} (hS : 0 < S) (m : ℝ) (j : ℕ) :
    Summable (fun i => ‖muTerm Z.γ S m j i‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_muTerm_le Z hS m j)
    ((summable_gauss Z (1 / (2 * S ^ 2)) m (by positivity)).mul_left _)

lemma summable_muTerm_re (Z : Spectrum ι) {S : ℝ} (hS : 0 < S) (m : ℝ) (j : ℕ) :
    Summable (fun i => (muTerm Z.γ S m j i).re) :=
  Summable.of_norm_bounded (summable_muTerm Z hS m j) fun i => by
    rw [Real.norm_eq_abs]
    exact Complex.abs_re_le_norm _

/-! ## Coincident terms and the Hankel form -/

variable {N : ℕ}

/-- **`N` terms coinciding at `m`**: a real polynomial of degree `< N` in `z − m`, times the
Gaussian. -/
def jet (S m : ℝ) (p : Fin N → ℝ) (z : ℂ) : ℂ :=
  (∑ a : Fin N, (p a : ℂ) * (z - m) ^ (a : ℕ)) * g S (z - m)

/-- **The Hankel matrix of the moments.** -/
def hank (γ : ι → ℂ) (S m : ℝ) (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  fun a b => mu γ S m ((a : ℕ) + (b : ℕ))

/-- The square of the coincident terms, at a point. -/
lemma jet_sq_re (γ : ι → ℂ) (S m : ℝ) (p : Fin N → ℝ) (i : ι) :
    ((jet S m p (γ i)) ^ 2).re
      = ∑ a : Fin N, ∑ b : Fin N, p a * p b * (muTerm γ S m ((a : ℕ) + (b : ℕ)) i).re := by
  have e : (jet S m p (γ i)) ^ 2
      = ∑ a : Fin N, ∑ b : Fin N,
          ((p a * p b : ℝ) : ℂ) * muTerm γ S m ((a : ℕ) + (b : ℕ)) i := by
    unfold jet muTerm
    rw [mul_pow, g_sq, sq, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    push_cast
    ring
  rw [e, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Complex.re_sum]
  exact Finset.sum_congr rfl fun b _ => Complex.re_ofReal_mul _ _

/-- **The form of the coincident terms is the Hankel form of the moments.** -/
theorem Q_jet (Z : Spectrum ι) {S : ℝ} (hS : 0 < S) (m : ℝ) (p : Fin N → ℝ) :
    Q Z.γ (jet S m p) = quad (hank Z.γ S m N) p := by
  unfold Q
  simp_rw [jet_sq_re]
  have hs : ∀ a b : Fin N, Summable (fun i =>
      p a * p b * (muTerm Z.γ S m ((a : ℕ) + (b : ℕ)) i).re) :=
    fun a b => (summable_muTerm_re Z hS m _).mul_left _
  rw [Summable.tsum_finsetSum fun a _ => summable_sum fun b _ => hs a b]
  have hq : quad (hank Z.γ S m N) p = ∑ a, ∑ b, p a * p b * hank Z.γ S m N a b :=
    qf_expand _ p
  rw [hq]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Summable.tsum_finsetSum fun b _ => hs a b]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [tsum_mul_left]
  rfl




end Topimatic.XorTight

