/- Principal attachment: T4; location: Proof.
Used by the 33 anchors: A12, A13, A3, A4, AF, T1, T4, T5, T6.
Role: support of T4, imported by its link T04_10_Link. -/
import Proof.«1_Framework».T01_01_Foundation

/-!
# Proposition N, almost all centres (Proposition 5.4.a), the Binet link and density zero of bad centres, the asymptotic of B(S) and the index S0(c)

These declarations were in `T01_01_Foundation`; no other declaration of T01_01 uses them.
-/

open Complex TopologicalSpace

noncomputable section

namespace Topimatic

variable {ι : Type*}

/-! ## Proposition N (under `PrimeNumberTheorem` and `KroneckerTheorem`) -/

section PropN

open Filter Topology

/-! ### Elementary facts on the prime weights `a_n = Λ(n) n^{-1/2} e^{-S² log² n/4}` -/

lemma primeTerm_zero_eq (S : ℝ) (n : ℕ) : primeTerm S 0 n =
    ArithmeticFunction.vonMangoldt n / Real.sqrt n * Real.exp (-(S ^ 2 * Real.log n ^ 2) / 4) := by
  simp [primeTerm]

lemma primeTerm_zero_nonneg (S : ℝ) (n : ℕ) : 0 ≤ primeTerm S 0 n := by
  rw [primeTerm_zero_eq]
  exact mul_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _))
    (Real.exp_pos _).le

lemma primeTerm_eq_mul_cos (S c : ℝ) (n : ℕ) :
    primeTerm S c n = primeTerm S 0 n * Real.cos (c * Real.log n) := by
  rw [primeTerm_zero_eq]; rfl

lemma abs_primeTerm_le (S c : ℝ) (n : ℕ) : |primeTerm S c n| ≤ primeTerm S 0 n := by
  have h := primeTerm_zero_nonneg S n
  rw [primeTerm_eq_mul_cos, abs_mul, abs_of_nonneg h]
  exact mul_le_of_le_one_right h (Real.abs_cos_le_one _)

lemma primeTerm_zero_le (S : ℝ) (hS : 0 < S) (n : ℕ) :
    primeTerm S 0 n ≤ Real.exp (25 / (4 * S ^ 2)) * ((n : ℝ) ^ 2)⁻¹ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [primeTerm]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [primeTerm_zero_eq]
  have h1 : ArithmeticFunction.vonMangoldt n ≤ Real.log n := ArithmeticFunction.vonMangoldt_le_log
  set L := Real.log n with hL
  have hx : (n : ℝ) = Real.exp L := (Real.exp_log hn').symm
  have hsq : Real.sqrt n = Real.exp (L / 2) := by rw [hx]; exact (Real.exp_half L).symm
  have hn2 : ((n : ℝ)) ^ 2 = Real.exp (2 * L) := by
    rw [hx, ← Real.exp_nat_mul]; norm_num
  have hΛ : ArithmeticFunction.vonMangoldt n ≤ Real.exp L := by
    linarith [Real.add_one_le_exp L]
  rw [hsq, hn2, ← Real.exp_neg]
  have hquad : L / 2 - S ^ 2 * L ^ 2 / 4 ≤ 25 / (4 * S ^ 2) + -(2 * L) := by
    have : 25 / (4 * S ^ 2) + -(2 * L) - (L / 2 - S ^ 2 * L ^ 2 / 4)
        = (S ^ 2 * L - 5) ^ 2 / (4 * S ^ 2) := by field_simp; ring
    have : 0 ≤ (S ^ 2 * L - 5) ^ 2 / (4 * S ^ 2) := by positivity
    linarith
  calc ArithmeticFunction.vonMangoldt n / Real.exp (L / 2) * Real.exp (-(S ^ 2 * L ^ 2) / 4)
      ≤ Real.exp L / Real.exp (L / 2) * Real.exp (-(S ^ 2 * L ^ 2) / 4) := by gcongr
    _ = Real.exp (L / 2 - S ^ 2 * L ^ 2 / 4) := by
        rw [← Real.exp_sub, ← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (25 / (4 * S ^ 2) + -(2 * L)) := Real.exp_le_exp.mpr hquad
    _ = _ := Real.exp_add _ _

lemma summable_primeTerm_zero {S : ℝ} (hS : 0 < S) : Summable (primeTerm S 0) :=
  Summable.of_nonneg_of_le (primeTerm_zero_nonneg S) (primeTerm_zero_le S hS)
    ((Real.summable_nat_pow_inv.mpr one_lt_two).mul_left _)

lemma summable_primeTerm {S : ℝ} (hS : 0 < S) (c : ℝ) : Summable (primeTerm S c) := by
  refine Summable.of_norm ?_
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) (summable_primeTerm_zero hS)
  rw [Real.norm_eq_abs]; exact abs_primeTerm_le S c n

lemma primeB_nonneg (S : ℝ) : 0 ≤ primeB S := tsum_nonneg (primeTerm_zero_nonneg S)

/-- The prime sum `P_S(c) = Σ_n Λ(n) n^{-1/2} e^{-S² log² n/4} cos(c log n)`. -/
def primeSum (S c : ℝ) : ℝ := ∑' n : ℕ, primeTerm S c n

lemma primeSum_le_primeB {S : ℝ} (hS : 0 < S) (c : ℝ) : primeSum S c ≤ primeB S :=
  Summable.tsum_le_tsum (primeTerm_le S c) (summable_primeTerm hS c) (summable_primeTerm_zero hS)

/-! ### Linear independence of the `log p` -/

lemma log_primes_indep (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (m : s → ℤ)
    (h : ∑ j, (m j : ℝ) * Real.log (j : ℕ) = 0) (i : s) : m i = 0 := by
  have hpos : ∀ j : s, 0 < (j : ℕ) := fun j => (hs j j.2).pos
  have key : ∀ e : s → ℕ, (∏ j : s, (j : ℕ) ^ e j).factorization i = e i := by
    intro e
    rw [Nat.factorization_prod (fun j _ => pow_ne_zero _ (hpos j).ne')]
    rw [Finsupp.finset_sum_apply]
    simp only [fun j : s => Nat.Prime.factorization_pow (k := e j) (hs j j.2), Finsupp.single_apply,
      Subtype.coe_inj]
    simp
  have hlogprod : ∀ e : s → ℕ, Real.log ((∏ j : s, (j : ℕ) ^ e j : ℕ) : ℝ)
      = ∑ j : s, (e j : ℝ) * Real.log (j : ℕ) := by
    intro e
    push_cast
    rw [Real.log_prod (fun j _ => pow_ne_zero _ (by exact_mod_cast (hpos j).ne'))]
    simp [Real.log_pow]
  set A : ℕ := ∏ j : s, (j : ℕ) ^ (m j).toNat
  set B : ℕ := ∏ j : s, (j : ℕ) ^ (-m j).toNat
  have hApos : (0 : ℝ) < A := by
    exact_mod_cast Finset.prod_pos (fun j _ => pow_pos (hpos j) _)
  have hBpos : (0 : ℝ) < B := by
    exact_mod_cast Finset.prod_pos (fun j _ => pow_pos (hpos j) _)
  have hlog : Real.log A = Real.log B := by
    rw [hlogprod, hlogprod]
    have hsplit : ∀ j : s, ((m j).toNat : ℝ) = (m j : ℝ) + ((-m j).toNat : ℝ) := by
      intro j
      have := Int.toNat_sub_toNat_neg (m j)
      have h' : ((m j).toNat : ℤ) = m j + ((-m j).toNat : ℤ) := by omega
      exact_mod_cast h'
    simp only [hsplit, add_mul, Finset.sum_add_distrib, h, zero_add]
  have hAB : (A : ℝ) = B := Real.log_injOn_pos hApos hBpos hlog
  have hAB' : A = B := by exact_mod_cast hAB
  have := congrArg (fun n : ℕ => n.factorization i) hAB'
  simp only [A, B, key] at this
  have := Int.toNat_sub_toNat_neg (m i)
  omega

/-! ### Kronecker's theorem (a structure here, proved in `T04_04_ClassicalCounts.lean`) -/

/-- **Kronecker's theorem**, continuous form (Kronecker 1884; Hardy–Wright, *An Introduction to the
Theory of Numbers*, Thm 444): if `α₁, …, α_k` are linearly independent over `ℚ` (no nontrivial
integer relation), `β₁, …, β_k` are arbitrary and `T, ε > 0`, there are `t > T` and integers
`p_j` with `|t α_j − p_j − β_j| < ε` for every `j`. Not in Mathlib; **proved** in the companion file
`T04_04_ClassicalCounts.lean` (`ClassicalCounts.kronecker_theorem`), so the statements that carry it hold without it. -/
structure KroneckerTheorem : Prop where
  approx : ∀ (κ : Type) [Fintype κ] (α : κ → ℝ),
    (∀ m : κ → ℤ, ∑ j, (m j : ℝ) * α j = 0 → ∀ j, m j = 0) →
    ∀ (β : κ → ℝ) (T ε : ℝ), 0 < T → 0 < ε → ∃ t : ℝ, T < t ∧ ∀ j, ∃ p : ℤ, |t * α j - p - β j| < ε

/-- **Proposition N, second claim** (Kronecker): `B(S)` is approached from below. For every `H` and
`ε > 0` there is a centre `c ≥ H` where the prime sum exceeds `B(S) − ε`. -/
theorem primeSum_sup (hK : KroneckerTheorem) {S : ℝ} (hS : 0 < S) (H ε : ℝ) (hε : 0 < ε) :
    ∃ c, H ≤ c ∧ primeB S - ε < primeSum S c := by
  set a := primeTerm S 0 with ha_def
  have ha := summable_primeTerm_zero hS
  have hB0 := primeB_nonneg S
  obtain ⟨N, hN⟩ : ∃ N, primeB S - ∑ n ∈ Finset.range N, a n < ε / 3 := by
    have ht := ha.hasSum.tendsto_sum_nat
    obtain ⟨N, hN⟩ := (ht.eventually (lt_mem_nhds
      (show primeB S - ε / 3 < ∑' n, a n by simp only [primeB, a]; linarith))).exists
    exact ⟨N, by simp only [primeB, a] at hN ⊢; linarith⟩
  set η := ε / (3 * (primeB S + 1)) with hη
  have hηpos : 0 < η := by positivity
  set δ := min 1 η with hδ
  have hδpos : 0 < δ := lt_min one_pos hηpos
  set s := (Finset.range N).filter Nat.Prime with hs_def
  have hsP : ∀ p ∈ s, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  have hπ := Real.pi_pos
  have hind : ∀ m : s → ℤ, ∑ j, (m j : ℝ) * (Real.log (j : ℕ) / (2 * Real.pi)) = 0 →
      ∀ j, m j = 0 := by
    intro m hm j
    refine log_primes_indep s hsP m ?_ j
    have : ∑ j, (m j : ℝ) * (Real.log (j : ℕ) / (2 * Real.pi))
        = (∑ j, (m j : ℝ) * Real.log (j : ℕ)) / (2 * Real.pi) := by
      rw [Finset.sum_div]; congr 1; ext j; ring
    rw [this, div_eq_zero_iff] at hm
    rcases hm with hm | hm
    · exact hm
    · exact absurd hm (by positivity)
  have hε' : 0 < δ / (2 * Real.pi * (N + 1)) := by positivity
  obtain ⟨t, htT, ht⟩ := hK.approx s (fun p => Real.log (p : ℕ) / (2 * Real.pi)) hind
    (fun _ => 0) (max H 1) _ (lt_max_of_lt_right one_pos) hε'
  refine ⟨t, (le_max_left _ _).trans htT.le, ?_⟩
  -- the cosines are close to 1 on the prime powers below `N`
  have hcos : ∀ n ∈ Finset.range N, ArithmeticFunction.vonMangoldt n ≠ 0 →
      1 - η ≤ Real.cos (t * Real.log n) := by
    intro n hn hΛ
    obtain ⟨p, k, hp, hk, rfl⟩ := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hΛ
    have hp' : p.Prime := Nat.prime_iff.mpr hp
    have hnN : p ^ k < N := Finset.mem_range.mp hn
    have hpk : p ≤ p ^ k := Nat.le_self_pow hk.ne' p
    have hkN : k < N := (Nat.lt_pow_self hp'.one_lt).trans hnN
    have hpN : p ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_of_le_of_lt hpk hnN), hp'⟩
    obtain ⟨z, hz⟩ := ht ⟨p, hpN⟩
    simp only [sub_zero] at hz
    set x := t * Real.log ((p ^ k : ℕ) : ℝ) - ((k * z : ℤ) : ℝ) * (2 * Real.pi) with hx
    have hxe : x = (k : ℝ) * (2 * Real.pi) * (t * (Real.log p / (2 * Real.pi)) - z) := by
      rw [hx]; push_cast; rw [Real.log_pow]; field_simp
    have hxa : |x| ≤ δ := by
      rw [hxe, abs_mul, abs_of_nonneg (by positivity)]
      calc (k : ℝ) * (2 * Real.pi) * |t * (Real.log p / (2 * Real.pi)) - z|
          ≤ (k : ℝ) * (2 * Real.pi) * (δ / (2 * Real.pi * (N + 1))) := by gcongr
        _ ≤ (N + 1 : ℝ) * (2 * Real.pi) * (δ / (2 * Real.pi * (N + 1))) := by
            gcongr; exact_mod_cast (hkN.le.trans (Nat.le_succ N))
        _ = δ := by field_simp
    rw [← Real.cos_sub_int_mul_two_pi _ (k * z)]
    have hc := Real.one_sub_sq_div_two_le_cos (x := x)
    have hx2 : x ^ 2 ≤ δ := by
      calc x ^ 2 = |x| ^ 2 := (sq_abs x).symm
        _ ≤ δ ^ 2 := pow_le_pow_left₀ (abs_nonneg x) hxa 2
        _ ≤ δ := by nlinarith [min_le_left 1 η]
    have : δ ≤ η := min_le_right _ _
    linarith
  -- the partial sum
  have hpart : ∑ n ∈ Finset.range N, a n - η * primeB S
      ≤ ∑ n ∈ Finset.range N, primeTerm S t n := by
    have hterm : ∀ n ∈ Finset.range N, a n * (1 - η) ≤ primeTerm S t n := by
      intro n hn
      rw [primeTerm_eq_mul_cos]
      by_cases hΛ : ArithmeticFunction.vonMangoldt n = 0
      · have h0 : primeTerm S 0 n = 0 := by simp [primeTerm, hΛ]
        simp only [a, h0, zero_mul, le_refl]
      · exact mul_le_mul_of_nonneg_left (hcos n hn hΛ) (primeTerm_zero_nonneg S n)
    have hle : ∑ n ∈ Finset.range N, a n ≤ primeB S :=
      ha.sum_le_tsum _ (fun n _ => primeTerm_zero_nonneg S n)
    calc ∑ n ∈ Finset.range N, a n - η * primeB S
        ≤ ∑ n ∈ Finset.range N, a n - η * ∑ n ∈ Finset.range N, a n := by
          nlinarith
      _ = ∑ n ∈ Finset.range N, a n * (1 - η) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; congr 1; ext n; ring
      _ ≤ _ := Finset.sum_le_sum hterm
  -- the tail
  have htailB : primeB S - ∑ n ∈ Finset.range N, a n = ∑' n, a (n + N) := by
    have := ha.sum_add_tsum_nat_add N
    simp only [primeB, a] at this ⊢; linarith
  have hsumt := summable_primeTerm hS t
  have htail : -(∑' n, a (n + N)) ≤ ∑' n, primeTerm S t (n + N) := by
    rw [← tsum_neg]
    refine Summable.tsum_le_tsum (fun n => ?_) ((summable_nat_add_iff N).mpr ha).neg
      ((summable_nat_add_iff N).mpr hsumt)
    have := abs_primeTerm_le S t (n + N)
    have := neg_abs_le (primeTerm S t (n + N))
    simp only [a]; linarith
  have hsplit : primeSum S t = ∑ n ∈ Finset.range N, primeTerm S t n
      + ∑' n, primeTerm S t (n + N) := (hsumt.sum_add_tsum_nat_add N).symm
  have hηB : η * primeB S < ε / 3 := by
    rw [hη, div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  rw [hsplit]
  linarith

/-- **Proposition N, second claim, as a limit on bounds**: no bound of the prime sum uniform in
the centre does better than `B(S)`. -/
theorem primeB_le_of_uniform_bound (hK : KroneckerTheorem) {S : ℝ} (hS : 0 < S) (H β : ℝ)
    (hβ : ∀ c, H ≤ c → primeSum S c ≤ β) : primeB S ≤ β := by
  by_contra hlt
  push Not at hlt
  obtain ⟨c, hc, hP⟩ := primeSum_sup hK hS H (primeB S - β) (by linarith)
  linarith [hβ c hc]

/-! ### The prime number theorem (named hypothesis) and the first claim of Proposition N -/

/-- **The prime number theorem** in the form `ψ(x) ∼ x` (Hadamard, de la Vallée Poussin, 1896),
with Mathlib's Chebyshev function `ψ(x) = Σ_{n ≤ x} Λ(n)`. Classical; not in Mathlib. -/
structure PrimeNumberTheorem : Prop where
  psi_asymp : Tendsto (fun x : ℝ => Chebyshev.psi x / x) atTop (𝓝 1)

lemma psi_bounds (hP : PrimeNumberTheorem) :
    ∃ x₀ : ℝ, 1 ≤ x₀ ∧ ∀ x, x₀ ≤ x → x / 2 ≤ Chebyshev.psi x ∧ Chebyshev.psi x ≤ 3 * x / 2 := by
  have h := hP.psi_asymp.eventually (Ioo_mem_nhds (show (1 : ℝ) / 2 < 1 by norm_num)
    (show (1 : ℝ) < 3 / 2 by norm_num))
  obtain ⟨x₁, hx₁⟩ := eventually_atTop.mp h
  refine ⟨max x₁ 1, le_max_right _ _, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := (le_max_right _ _).trans hx
  have hxpos : 0 < x := by linarith
  obtain ⟨h1, h2⟩ := hx₁ x ((le_max_left _ _).trans hx)
  rw [lt_div_iff₀ hxpos] at h1
  rw [div_lt_iff₀ hxpos] at h2
  constructor <;> linarith

/-- The window `[e^{u−2}, e^{u}]`, `u = 1/S² + 1`, around the saddle `log n = 1/S²` carries
`B(S) ≥ ½ e^{1/(4S²) − S²/4 − 2}` (prime number theorem). -/
lemma primeB_lower (hP : PrimeNumberTheorem) :
    ∃ u₁ : ℝ, 1 ≤ u₁ ∧ ∀ S : ℝ, 0 < S → u₁ ≤ 1 / S ^ 2 →
      Real.exp (1 / (4 * S ^ 2) - 9 / 4) / 2 ≤ primeB S := by
  obtain ⟨x₀, hx₀1, hx₀⟩ := psi_bounds hP
  refine ⟨Real.log x₀ + 1, by linarith [Real.log_nonneg hx₀1], fun S hS hu => ?_⟩
  set u := 1 / S ^ 2 + 1 with hu_def
  set X := Real.exp (u - 2) with hX
  set Y := Real.exp u with hY
  have hS1 : S ^ 2 ≤ 1 := by
    have h1 : 1 ≤ 1 / S ^ 2 := le_trans (by linarith [Real.log_nonneg hx₀1]) hu
    rw [le_div_iff₀ (by positivity)] at h1; linarith
  have hXx₀ : x₀ ≤ X := by
    rw [hX, ← Real.exp_log (by linarith : (0 : ℝ) < x₀)]
    exact Real.exp_le_exp.mpr (by linarith)
  have hXY : X ≤ Y := Real.exp_le_exp.mpr (by linarith)
  have hX0 : 0 ≤ X := (Real.exp_pos _).le
  have hfl : ⌊X⌋₊ ≤ ⌊Y⌋₊ := Nat.floor_le_floor hXY
  -- the Chebyshev mass of the window
  have hwin : ∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊Y⌋₊, ArithmeticFunction.vonMangoldt n
      = Chebyshev.psi Y - Chebyshev.psi X := by
    have := Finset.sum_Ioc_consecutive (fun n => ArithmeticFunction.vonMangoldt n)
      (Nat.zero_le ⌊X⌋₊) hfl
    simp only [Chebyshev.psi] at this ⊢
    linarith
  have hψ : Y / 2 - 3 * X / 2 ≤ Chebyshev.psi Y - Chebyshev.psi X := by
    have h1 := (hx₀ Y (hXx₀.trans hXY)).1
    have h2 := (hx₀ X hXx₀).2
    linarith
  have he2 : 4 ≤ Real.exp 2 := by
    have h := Real.add_one_le_exp 1
    have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [this]; nlinarith
  have hYX : Y = Real.exp 2 * X := by rw [hY, hX, ← Real.exp_add]; congr 1; ring
  have hψ' : X / 2 ≤ Chebyshev.psi Y - Chebyshev.psi X := by
    have : X / 2 ≤ Y / 2 - 3 * X / 2 := by rw [hYX]; nlinarith
    linarith
  -- the weight is at least its value at the right end `Y`
  set fY := Real.exp (-(S ^ 2 * u ^ 2) / 4) / Real.exp (u / 2) with hfY
  have hfY0 : 0 ≤ fY := by positivity
  have hterm : ∀ n ∈ Finset.Ioc ⌊X⌋₊ ⌊Y⌋₊,
      ArithmeticFunction.vonMangoldt n * fY ≤ primeTerm S 0 n := by
    intro n hn
    obtain ⟨hn1, hn2⟩ := Finset.mem_Ioc.mp hn
    have hn1' : (1 : ℝ) ≤ n := by
      exact_mod_cast (Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) hn1))
    have hnY : (n : ℝ) ≤ Y := (Nat.le_floor_iff (by positivity)).mp hn2
    have hnpos : (0 : ℝ) < n := by linarith
    rw [primeTerm_zero_eq, div_mul_eq_mul_div, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ ArithmeticFunction.vonMangoldt_nonneg
    have hlog0 : 0 ≤ Real.log n := Real.log_nonneg hn1'
    have hlogY : Real.log n ≤ u := by
      have := Real.log_le_log hnpos hnY; rwa [hY, Real.log_exp] at this
    have hsq : Real.sqrt n ≤ Real.exp (u / 2) := by
      rw [Real.exp_half]; exact Real.sqrt_le_sqrt hnY
    have hsqpos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnpos
    have hnum : Real.exp (-(S ^ 2 * u ^ 2) / 4) ≤ Real.exp (-(S ^ 2 * Real.log n ^ 2) / 4) := by
      apply Real.exp_le_exp.mpr
      have : Real.log n ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hlog0 hlogY 2
      have : S ^ 2 * Real.log n ^ 2 ≤ S ^ 2 * u ^ 2 := mul_le_mul_of_nonneg_left this (by positivity)
      linarith
    rw [hfY, div_le_div_iff₀ (Real.exp_pos _) hsqpos]
    calc Real.exp (-(S ^ 2 * u ^ 2) / 4) * Real.sqrt n
        ≤ Real.exp (-(S ^ 2 * Real.log n ^ 2) / 4) * Real.exp (u / 2) := by
          gcongr
      _ = _ := by ring
  have hsum : ∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊Y⌋₊, primeTerm S 0 n ≤ primeB S :=
    (summable_primeTerm_zero hS).sum_le_tsum _ (fun n _ => primeTerm_zero_nonneg S n)
  have hmain : fY * (X / 2) ≤ primeB S := by
    calc fY * (X / 2) ≤ fY * (Chebyshev.psi Y - Chebyshev.psi X) :=
          mul_le_mul_of_nonneg_left hψ' hfY0
      _ = ∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊Y⌋₊, ArithmeticFunction.vonMangoldt n * fY := by
          rw [← hwin, Finset.mul_sum]; exact Finset.sum_congr rfl (fun n _ => mul_comm _ _)
      _ ≤ _ := Finset.sum_le_sum hterm
      _ ≤ _ := hsum
  have hval : fY * (X / 2) = Real.exp (1 / (4 * S ^ 2) - S ^ 2 / 4 - 2) / 2 := by
    have : fY * (X / 2) = Real.exp (-(S ^ 2 * u ^ 2) / 4 - u / 2 + (u - 2)) / 2 := by
      rw [hfY, hX, Real.exp_add, Real.exp_sub (-(S ^ 2 * u ^ 2) / 4) (u / 2)]; ring
    rw [this]
    congr 2
    rw [hu_def]; field_simp; ring
  rw [hval] at hmain
  refine le_trans ?_ hmain
  have : 1 / (4 * S ^ 2) - 9 / 4 ≤ 1 / (4 * S ^ 2) - S ^ 2 / 4 - 2 := by linarith
  linarith [Real.exp_le_exp.mpr this]

/-- **Proposition N, first claim** (limit of the index; prime number theorem): every centre `c`
at which the absolute bound can conclude, i.e. `2 B(S) ≤ log(c/2π)`, has
`S ≥ (1 − ε)/(2√(log log c))` once `c` is large. Hence `S₀(c) ≥ (1 − o(1))/(2√(log log c))`. -/
theorem propN_index (hP : PrimeNumberTheorem) (ε : ℝ) (hε : 0 < ε) :
    ∃ c₀ : ℝ, ∀ c : ℝ, c₀ ≤ c → ∀ S : ℝ, 0 < S → 2 * primeB S ≤ Real.log (c / (2 * Real.pi)) →
      (1 - ε) / (2 * Real.sqrt (Real.log (Real.log c))) ≤ S := by
  obtain ⟨u₁, hu₁, hB⟩ := primeB_lower hP
  by_cases hε1 : 1 ≤ ε
  · refine ⟨0, fun c _ S hS _ => le_trans ?_ hS.le⟩
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  push Not at hε1
  set r := (1 - ε) ^ 2 with hr
  have h1e' : 0 < 1 - ε := by linarith
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := by rw [hr]; nlinarith
  set ℓ₀ := max (u₁ / 4) (max 1 (9 / 4 * r / (1 - r))) with hℓ₀
  refine ⟨Real.exp (Real.exp ℓ₀), fun c hc S hS hcrit => ?_⟩
  have hc0 : 0 < c := lt_of_lt_of_le (Real.exp_pos _) hc
  have hlc : Real.exp ℓ₀ ≤ Real.log c := by
    rw [Real.le_log_iff_exp_le hc0]; exact hc
  have hlc0 : 0 < Real.log c := lt_of_lt_of_le (Real.exp_pos _) hlc
  set ℓ := Real.log (Real.log c) with hℓ
  have hℓℓ₀ : ℓ₀ ≤ ℓ := by rw [hℓ, Real.le_log_iff_exp_le hlc0]; exact hlc
  have hℓ1 : 1 ≤ ℓ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hℓℓ₀
  have hℓpos : 0 < ℓ := by linarith
  -- the key inequality `r/(4ℓ) ≤ S²`
  have hkey : r / (4 * ℓ) ≤ S ^ 2 := by
    by_cases hS1 : u₁ ≤ 1 / S ^ 2
    · have hb := hB S hS hS1
      have hlog : Real.log (c / (2 * Real.pi)) ≤ Real.log c :=
        Real.log_le_log (by positivity) (div_le_self hc0.le (by linarith [Real.pi_gt_three]))
      have h1 : Real.exp (1 / (4 * S ^ 2) - 9 / 4) ≤ Real.log c := by linarith
      have h2 : 1 / (4 * S ^ 2) - 9 / 4 ≤ ℓ := by
        rw [hℓ, Real.le_log_iff_exp_le hlc0]; exact h1
      have h3 : 9 / 4 * r / (1 - r) ≤ ℓ :=
        le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hℓℓ₀
      rw [div_le_iff₀ (by linarith)] at h3
      have h4 : 1 / (4 * S ^ 2) * r ≤ ℓ := by nlinarith
      rw [div_le_iff₀ (by positivity)]
      have : 1 / (4 * S ^ 2) * r * (4 * S ^ 2) = r := by field_simp
      nlinarith [sq_nonneg S]
    · push Not at hS1
      have h3 : u₁ / 4 ≤ ℓ := le_trans (le_max_left _ _) hℓℓ₀
      rw [div_lt_iff₀ (by positivity)] at hS1
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right (show u₁ ≤ 4 * ℓ by linarith) (sq_nonneg S)]
  have hsq : ((1 - ε) / (2 * Real.sqrt ℓ)) ^ 2 = r / (4 * ℓ) := by
    rw [div_pow, mul_pow, Real.sq_sqrt hℓpos.le, hr]; norm_num
  rw [← hsq] at hkey
  have h1e : 0 < 1 - ε := by linarith
  exact (pow_le_pow_iff_left₀ (by positivity) hS.le two_ne_zero).mp hkey

/-- **Proposition N** (prime number theorem and Kronecker's theorem). No bound of the prime sum
uniform in the centre leads below `(1 − o(1))/(2√(log log c))`: if `β(S)` bounds `P_S(c)` for
every `c ≥ H`, and a criterion of the form of Theorem W, `log(c'/2π) − 2β(S) − E ≥ 0` with
`c' ≤ c` and `E ≥ 0`, holds at `(S, c)`, then `S ≥ (1 − ε)/(2√(log log c))` for `c ≥ c₀(ε)`. -/
theorem propN (hP : PrimeNumberTheorem) (hK : KroneckerTheorem) (ε : ℝ) (hε : 0 < ε) :
    ∃ c₀ : ℝ, ∀ (β : ℝ → ℝ) (H : ℝ), (∀ S : ℝ, 0 < S → ∀ c, H ≤ c → primeSum S c ≤ β S) →
      ∀ c : ℝ, c₀ ≤ c → ∀ S : ℝ, 0 < S → ∀ c' E : ℝ, 0 < c' → c' ≤ c → 0 ≤ E →
        0 ≤ Real.log (c' / (2 * Real.pi)) - 2 * β S - E →
        (1 - ε) / (2 * Real.sqrt (Real.log (Real.log c))) ≤ S := by
  obtain ⟨c₀, hc₀⟩ := propN_index hP ε hε
  refine ⟨c₀, fun β H hβ c hc S hS c' E hc' hc'c hE hcrit => hc₀ c hc S hS ?_⟩
  have hBβ := primeB_le_of_uniform_bound hK hS H (β S) (hβ S hS)
  have : Real.log (c' / (2 * Real.pi)) ≤ Real.log (c / (2 * Real.pi)) :=
    Real.log_le_log (by positivity) (by gcongr)
  linarith

/-- The bracket of Theorem W itself (the bound `β = B(S)`, `c' = c − κS`,
`E = 2/(c − κS) + ε_κ`) is an instance: its root `S₀(c)` satisfies
`S₀(c) ≥ (1 − o(1))/(2√(log log c))`. -/
theorem propN_thmW_bracket (hP : PrimeNumberTheorem) (ε : ℝ) (hε : 0 < ε) :
    ∃ c₀ : ℝ, ∀ c : ℝ, c₀ ≤ c → ∀ S κ E : ℝ, 0 < S → 0 ≤ κ → 0 < c - κ * S → 0 ≤ E →
      0 ≤ Real.log ((c - κ * S) / (2 * Real.pi)) - 2 * primeB S - E →
      (1 - ε) / (2 * Real.sqrt (Real.log (Real.log c))) ≤ S := by
  obtain ⟨c₀, hc₀⟩ := propN_index hP ε hε
  refine ⟨c₀, fun c hc S κ E hS hκ hcκ hE hcrit => hc₀ c hc S hS ?_⟩
  have : Real.log ((c - κ * S) / (2 * Real.pi)) ≤ Real.log (c / (2 * Real.pi)) :=
    Real.log_le_log (by positivity) (by gcongr; nlinarith)
  linarith

end PropN

/-! ## Almost all centres, Proposition 5.4.a (under `ExplicitFormula`, `WeightedHilbert` and `ArchBound`) -/

section AlmostAll

open Filter Topology

/-! ### Elementary facts on the prime weights `a_n = Λ(n) n^{-1/2} e^{-S² log² n/4}` -/

open MeasureTheory

/-! ### The weighted Hilbert inequality of Montgomery and Vaughan (named hypothesis) -/

/-- **The weighted Hilbert inequality** (Montgomery–Vaughan, *Hilbert's inequality*, J. London
Math. Soc. (2) 8 (1974), Theorem 1, with `C = 3π/2`; Preissmann, Enseign. Math. 30 (1984), with
`C = π √(1 + (2/3)√(6/5))`): for distinct reals `λ_n` with `0 < δ_n ≤ |λ_m − λ_n|` (`m ≠ n`) and
complex `a_n, b_n`,
`|Σ_{m ≠ n} a_m b̄_n /(λ_m − λ_n)| ≤ C (Σ |a_n|²/δ_n)^{1/2} (Σ |b_n|²/δ_n)^{1/2}`.
`C` is an *admissible constant*. Classical; not in Mathlib. -/
structure WeightedHilbert (C : ℝ) : Prop where
  ineq : ∀ (s : Finset ℕ) (lam δ : ℕ → ℝ) (a b : ℕ → ℂ),
    (∀ n ∈ s, 0 < δ n) → (∀ m ∈ s, ∀ n ∈ s, m ≠ n → δ n ≤ |lam m - lam n|) →
    ‖∑ m ∈ s, ∑ n ∈ s.erase m, a m * (starRingEnd ℂ) (b n) / ((lam m - lam n : ℝ) : ℂ)‖
      ≤ C * Real.sqrt (∑ n ∈ s, ‖a n‖ ^ 2 / δ n) * Real.sqrt (∑ n ∈ s, ‖b n‖ ^ 2 / δ n)

/-! ### Separation of the frequencies `log n` -/

lemma log_one_add_inv_ge {a : ℝ} (ha : 0 < a) : 2 / (2 * a + 1) ≤ Real.log (1 + a⁻¹) := by
  have h := Real.hasSum_log_one_add_inv ha
  have h0 := le_hasSum h 0 (fun j _ => by positivity)
  have e : (2 : ℝ) * (1 / (2 * ((0 : ℕ) : ℝ) + 1)) * (1 / (2 * a + 1)) ^ (2 * 0 + 1)
      = 2 / (2 * a + 1) := by simp; ring
  linarith

/-- `δ_n^{-1} ≤ n + ½` for `λ_n = log n`. -/
lemma log_sep (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (hmn : m ≠ n) :
    1 / ((n : ℝ) + 1 / 2) ≤ |Real.log m - Real.log n| := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  rcases lt_or_gt_of_ne hmn with h | h
  · -- m < n, so n ≥ 2 and m ≤ n - 1
    have hmn' : (m : ℝ) ≤ n - 1 := by
      have : m + 1 ≤ n := h
      have : ((m : ℝ) + 1) ≤ n := by exact_mod_cast this
      linarith
    have hn1 : (0 : ℝ) < n - 1 := by linarith
    have hlog : Real.log m ≤ Real.log (n - 1) := Real.log_le_log (by linarith) hmn'
    have hk : Real.log n - Real.log (n - 1) = Real.log (1 + ((n : ℝ) - 1)⁻¹) := by
      rw [← Real.log_div (by linarith) hn1.ne']
      congr 1; field_simp; ring
    have hb := log_one_add_inv_ge hn1
    have : 1 / ((n : ℝ) + 1 / 2) ≤ 2 / (2 * ((n : ℝ) - 1) + 1) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
    rw [abs_sub_comm, abs_of_nonneg (by linarith [Real.log_le_log (by linarith) (show (m:ℝ) ≤ n by linarith)])]
    linarith
  · -- n < m
    have hmn' : (n : ℝ) + 1 ≤ m := by
      have : n + 1 ≤ m := h
      exact_mod_cast this
    have hn0 : (0 : ℝ) < n := by linarith
    have hlog : Real.log (n + 1) ≤ Real.log m := Real.log_le_log (by linarith) hmn'
    have hk : Real.log (n + 1) - Real.log n = Real.log (1 + (n : ℝ)⁻¹) := by
      rw [← Real.log_div (by linarith) hn0.ne']
      congr 1; field_simp
    have hb := log_one_add_inv_ge hn0
    have : 1 / ((n : ℝ) + 1 / 2) = 2 / (2 * (n : ℝ) + 1) := by
      rw [div_eq_div_iff (by positivity) (by positivity)]; ring
    rw [abs_of_nonneg (by linarith [Real.log_le_log hn0 (show (n:ℝ) ≤ m by linarith)])]
    linarith

/-! ### The integral of `cos(cα)` over `[T, 2T]` -/

lemma integral_cos_mul (T α : ℝ) (hα : α ≠ 0) :
    ∫ c in T..2 * T, Real.cos (c * α) = (Real.sin (2 * T * α) - Real.sin (T * α)) / α := by
  rw [intervalIntegral.integral_comp_mul_right (fun x => Real.cos x) hα, integral_cos,
    smul_eq_mul]
  field_simp

lemma abs_integral_cos_mul_le (T α : ℝ) (hα : α ≠ 0) :
    |∫ c in T..2 * T, Real.cos (c * α)| ≤ 2 / |α| := by
  rw [integral_cos_mul T α hα, abs_div]
  gcongr
  calc |Real.sin (2 * T * α) - Real.sin (T * α)|
      ≤ |Real.sin (2 * T * α)| + |Real.sin (T * α)| := abs_sub _ _
    _ ≤ 1 + 1 := add_le_add (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
    _ = 2 := by norm_num

lemma integral_cos_mul_zero (T : ℝ) : ∫ c in T..2 * T, Real.cos (c * 0) = T := by
  simp; ring

/-! ### The off-diagonal sum as the imaginary part of a Hilbert form -/

/-- `y_n(t) = x_n e^{i t log n}`. -/
def yv (x : ℕ → ℝ) (t : ℝ) (n : ℕ) : ℂ := (x n : ℂ) * Complex.exp (((t * Real.log n : ℝ) : ℂ) * I)

lemma norm_yv (x : ℕ → ℝ) (t : ℝ) (n : ℕ) : ‖yv x t n‖ = |x n| := by
  rw [yv, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs, mul_one]

lemma im_yv_term (x : ℕ → ℝ) (t : ℝ) (m n : ℕ) :
    (yv x t m * (starRingEnd ℂ) (yv x t n) / ((Real.log m - Real.log n : ℝ) : ℂ)).im
      = x m * x n * Real.sin (t * (Real.log m - Real.log n)) / (Real.log m - Real.log n) := by
  have h : yv x t m * (starRingEnd ℂ) (yv x t n)
      = ((x m * x n : ℝ) : ℂ) * Complex.exp (((t * (Real.log m - Real.log n) : ℝ) : ℂ) * I) := by
    simp only [yv, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I]
    have : Complex.exp (((t * Real.log m : ℝ) : ℂ) * I)
        * Complex.exp ((((t * Real.log n : ℝ) : ℂ)) * -I)
        = Complex.exp (((t * (Real.log m - Real.log n) : ℝ) : ℂ) * I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [← this]; push_cast; ring
  rw [h, Complex.div_ofReal_im, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

/-- The off-diagonal sine sum `F(t) = Σ_{m ≠ n} x_m x_n sin(tΔ)/Δ`, `Δ = log m − log n`, is bounded
by the weighted Hilbert inequality: `|F(t)| ≤ C Σ x_n² (n + ½)`. -/
lemma offdiag_bound {C : ℝ} (hH : WeightedHilbert C) (s : Finset ℕ) (hs : ∀ n ∈ s, 1 ≤ n)
    (x : ℕ → ℝ) (t : ℝ) :
    |∑ m ∈ s, ∑ n ∈ s.erase m,
        x m * x n * Real.sin (t * (Real.log m - Real.log n)) / (Real.log m - Real.log n)|
      ≤ C * ∑ n ∈ s, x n ^ 2 * ((n : ℝ) + 1 / 2) := by
  have hF : ∑ m ∈ s, ∑ n ∈ s.erase m,
        x m * x n * Real.sin (t * (Real.log m - Real.log n)) / (Real.log m - Real.log n)
      = (∑ m ∈ s, ∑ n ∈ s.erase m,
          yv x t m * (starRingEnd ℂ) (yv x t n) / ((Real.log m - Real.log n : ℝ) : ℂ)).im := by
    rw [Complex.im_sum]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [Complex.im_sum]
    exact Finset.sum_congr rfl (fun n _ => (im_yv_term x t m n).symm)
  have hδ : ∀ n ∈ s, (0 : ℝ) < 1 / ((n : ℝ) + 1 / 2) := fun n _ => by positivity
  have hsep : ∀ m ∈ s, ∀ n ∈ s, m ≠ n →
      1 / ((n : ℝ) + 1 / 2) ≤ |(fun k : ℕ => Real.log k) m - (fun k : ℕ => Real.log k) n| :=
    fun m hm n hn hmn => log_sep m n (hs m hm) (hs n hn) hmn
  have hineq := hH.ineq s (fun k => Real.log k) (fun n => 1 / ((n : ℝ) + 1 / 2))
    (yv x t) (yv x t) hδ hsep
  have hsum : ∑ n ∈ s, ‖yv x t n‖ ^ 2 / (1 / ((n : ℝ) + 1 / 2))
      = ∑ n ∈ s, x n ^ 2 * ((n : ℝ) + 1 / 2) := by
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [norm_yv, sq_abs, div_div_eq_mul_div, div_one]
  rw [hsum] at hineq
  have hnn : 0 ≤ ∑ n ∈ s, x n ^ 2 * ((n : ℝ) + 1 / 2) :=
    Finset.sum_nonneg (fun n _ => by positivity)
  rw [mul_assoc, Real.mul_self_sqrt hnn] at hineq
  rw [hF]
  exact (Complex.abs_im_le_norm _).trans hineq

/-! ### The mean square of a finite prime sum on `[T, 2T]` -/

lemma finite_mean_square {C : ℝ} (hH : WeightedHilbert C) (s : Finset ℕ) (hs : ∀ n ∈ s, 2 ≤ n)
    (x : ℕ → ℝ) (hx : ∀ n, 0 ≤ x n) (T : ℝ) :
    ∫ c in T..2 * T, (∑ n ∈ s, x n * Real.cos (c * Real.log n)) ^ 2
      ≤ T / 2 * ∑ n ∈ s, x n ^ 2 + C * ∑ n ∈ s, x n ^ 2 * ((n : ℝ) + 1 / 2)
        + (∑ n ∈ s, x n) ^ 2 / (2 * Real.log 2) := by
  set J : ℝ → ℝ := fun α => ∫ c in T..2 * T, Real.cos (c * α) with hJ
  -- expand the square
  have hexp : ∀ c : ℝ, (∑ n ∈ s, x n * Real.cos (c * Real.log n)) ^ 2
      = ∑ m ∈ s, ∑ n ∈ s, (x m * x n / 2 * Real.cos (c * (Real.log m - Real.log n))
          + x m * x n / 2 * Real.cos (c * (Real.log m + Real.log n))) := by
    intro c
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun m _ => Finset.sum_congr rfl (fun n _ => ?_))
    rw [mul_sub, mul_add, Real.cos_sub, Real.cos_add]; ring
  have hint : ∫ c in T..2 * T, (∑ n ∈ s, x n * Real.cos (c * Real.log n)) ^ 2
      = ∑ m ∈ s, ∑ n ∈ s, (x m * x n / 2 * J (Real.log m - Real.log n)
          + x m * x n / 2 * J (Real.log m + Real.log n)) := by
    simp_rw [hexp]
    rw [intervalIntegral.integral_finset_sum (fun m _ => by
      exact (Continuous.intervalIntegrable (by fun_prop) _ _))]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [intervalIntegral.integral_finset_sum (fun n _ => by
      exact (Continuous.intervalIntegrable (by fun_prop) _ _))]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [hint]
  simp only [Finset.sum_add_distrib]
  -- the difference part: diagonal + off-diagonal
  have hlogne : ∀ m ∈ s, ∀ n ∈ s, m ≠ n → Real.log m - Real.log n ≠ 0 := by
    intro m hm n hn hmn h0
    have := log_sep m n (by linarith [hs m hm]) (by linarith [hs n hn]) hmn
    rw [h0, abs_zero] at this
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1 / 2) := by positivity
    linarith
  have hdiff : ∑ m ∈ s, ∑ n ∈ s, x m * x n / 2 * J (Real.log m - Real.log n)
      = T / 2 * ∑ n ∈ s, x n ^ 2
        + (∑ m ∈ s, ∑ n ∈ s.erase m, x m * x n
            * Real.sin (2 * T * (Real.log m - Real.log n)) / (Real.log m - Real.log n)) / 2
        - (∑ m ∈ s, ∑ n ∈ s.erase m, x m * x n
            * Real.sin (T * (Real.log m - Real.log n)) / (Real.log m - Real.log n)) / 2 := by
    have hrow : ∀ m ∈ s, ∑ n ∈ s, x m * x n / 2 * J (Real.log m - Real.log n)
        = T / 2 * x m ^ 2
          + (∑ n ∈ s.erase m, x m * x n
              * Real.sin (2 * T * (Real.log m - Real.log n)) / (Real.log m - Real.log n)) / 2
          - (∑ n ∈ s.erase m, x m * x n
              * Real.sin (T * (Real.log m - Real.log n)) / (Real.log m - Real.log n)) / 2 := by
      intro m hm
      rw [← Finset.add_sum_erase s _ hm, sub_self]
      have hd : J 0 = T := integral_cos_mul_zero T
      rw [hd]
      have hoff : ∑ n ∈ s.erase m, x m * x n / 2 * J (Real.log m - Real.log n)
          = (∑ n ∈ s.erase m, x m * x n
              * Real.sin (2 * T * (Real.log m - Real.log n)) / (Real.log m - Real.log n)) / 2
            - (∑ n ∈ s.erase m, x m * x n
              * Real.sin (T * (Real.log m - Real.log n)) / (Real.log m - Real.log n)) / 2 := by
        rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun n hn => ?_)
        have hne := hlogne m hm n (Finset.mem_of_mem_erase hn) (Finset.ne_of_mem_erase hn).symm
        simp only [hJ]
        rw [integral_cos_mul T _ hne]
        field_simp
      rw [hoff]; ring
    rw [Finset.sum_congr rfl hrow, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.sum_div, ← Finset.sum_div]
  have hF1 := offdiag_bound hH s (fun n hn => by linarith [hs n hn]) x (2 * T)
  have hF2 := offdiag_bound hH s (fun n hn => by linarith [hs n hn]) x T
  -- the sum part
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsum_part : ∑ m ∈ s, ∑ n ∈ s, x m * x n / 2 * J (Real.log m + Real.log n)
      ≤ (∑ n ∈ s, x n) ^ 2 / (2 * Real.log 2) := by
    have hterm : ∀ m ∈ s, ∀ n ∈ s, x m * x n / 2 * J (Real.log m + Real.log n)
        ≤ x m * x n / (2 * Real.log 2) := by
      intro m hm n hn
      have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hs m hm
      have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hs n hn
      have hlm : Real.log 2 ≤ Real.log m := Real.log_le_log (by norm_num) hm2
      have hln : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) hn2
      have hpos : 0 < Real.log m + Real.log n := by linarith
      have hJb := abs_integral_cos_mul_le T _ hpos.ne'
      rw [abs_of_pos hpos] at hJb
      have hJb' : J (Real.log m + Real.log n) ≤ 2 / (2 * Real.log 2) :=
        le_trans (le_abs_self _) (hJb.trans (div_le_div_of_nonneg_left (by norm_num)
          (by positivity) (by linarith)))
      have hxx : 0 ≤ x m * x n / 2 := by have := hx m; have := hx n; positivity
      calc x m * x n / 2 * J (Real.log m + Real.log n)
          ≤ x m * x n / 2 * (2 / (2 * Real.log 2)) := mul_le_mul_of_nonneg_left hJb' hxx
        _ = x m * x n / (2 * Real.log 2) := by field_simp
    calc ∑ m ∈ s, ∑ n ∈ s, x m * x n / 2 * J (Real.log m + Real.log n)
        ≤ ∑ m ∈ s, ∑ n ∈ s, x m * x n / (2 * Real.log 2) :=
          Finset.sum_le_sum (fun m hm => Finset.sum_le_sum (fun n hn => hterm m hm n hn))
      _ = (∑ n ∈ s, x n) ^ 2 / (2 * Real.log 2) := by
          rw [sq, Finset.sum_mul_sum, Finset.sum_div]
          refine Finset.sum_congr rfl (fun m _ => ?_)
          rw [Finset.sum_div]
  rw [hdiff]
  have h1 := le_abs_self (∑ m ∈ s, ∑ n ∈ s.erase m, x m * x n
            * Real.sin (2 * T * (Real.log m - Real.log n)) / (Real.log m - Real.log n))
  have h2 := neg_abs_le (∑ m ∈ s, ∑ n ∈ s.erase m, x m * x n
            * Real.sin (T * (Real.log m - Real.log n)) / (Real.log m - Real.log n))
  linarith

/-! ### Passage to the full prime sum -/

/-- `σ²(S) = ½ Σ a_n²`. -/
def sigma2 (S : ℝ) : ℝ := (1 / 2) * ∑' n : ℕ, primeTerm S 0 n ^ 2

/-- `Q(S) = Σ n a_n²`. -/
def Qw (S : ℝ) : ℝ := ∑' n : ℕ, (n : ℝ) * primeTerm S 0 n ^ 2

/-- The bound `M = σ²(S)(T + C₁) + C₁ Q(S) + B(S)²/(2 log 2)` of the paper. -/
def meanSqBound (C S T : ℝ) : ℝ := sigma2 S * (T + C) + C * Qw S + primeB S ^ 2 / (2 * Real.log 2)

lemma primeTerm_zero_le_const {S : ℝ} (hS : 0 < S) (n : ℕ) :
    (n : ℝ) * primeTerm S 0 n ≤ Real.exp (25 / (4 * S ^ 2)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [(Real.exp_pos _).le]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h := primeTerm_zero_le S hS n
  have hK := Real.exp_pos (25 / (4 * S ^ 2))
  calc (n : ℝ) * primeTerm S 0 n ≤ n * (Real.exp (25 / (4 * S ^ 2)) * ((n : ℝ) ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = Real.exp (25 / (4 * S ^ 2)) / n := by field_simp
    _ ≤ Real.exp (25 / (4 * S ^ 2)) := div_le_self hK.le hn1

lemma summable_sq_primeTerm {S : ℝ} (hS : 0 < S) : Summable (fun n : ℕ => primeTerm S 0 n ^ 2) := by
  refine Summable.of_nonneg_of_le (fun n => sq_nonneg _) (fun n => ?_)
    ((summable_primeTerm_zero hS).mul_left (Real.exp (25 / (4 * S ^ 2))))
  have h0 := primeTerm_zero_nonneg S n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [primeTerm]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : primeTerm S 0 n ≤ Real.exp (25 / (4 * S ^ 2)) :=
    le_trans (le_mul_of_one_le_left h0 hn1) (primeTerm_zero_le_const hS n)
  rw [sq]; exact mul_le_mul_of_nonneg_right h1 h0

lemma summable_nsq_primeTerm {S : ℝ} (hS : 0 < S) :
    Summable (fun n : ℕ => (n : ℝ) * primeTerm S 0 n ^ 2) := by
  refine Summable.of_nonneg_of_le (fun n => by have := primeTerm_zero_nonneg S n; positivity)
    (fun n => ?_) ((summable_primeTerm_zero hS).mul_left (Real.exp (25 / (4 * S ^ 2))))
  have h0 := primeTerm_zero_nonneg S n
  rw [sq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (primeTerm_zero_le_const hS n) h0

lemma partial_eq_filter (S c : ℝ) (N : ℕ) :
    ∑ n ∈ Finset.range N, primeTerm S c n
      = ∑ n ∈ (Finset.range N).filter (fun n => 2 ≤ n), primeTerm S 0 n * Real.cos (c * Real.log n) := by
  rw [Finset.sum_filter_of_ne]
  · exact Finset.sum_congr rfl (fun n _ => primeTerm_eq_mul_cos S c n)
  · intro n _ hne
    by_contra h
    push Not at h
    interval_cases n <;> simp [primeTerm] at hne

lemma partial_mean_square {C : ℝ} (hC : 0 ≤ C) (hH : WeightedHilbert C) {S T : ℝ} (hS : 0 < S)
    (hT : 0 < T) (N : ℕ) :
    ∫ c in T..2 * T, (∑ n ∈ Finset.range N, primeTerm S c n) ^ 2 ≤ meanSqBound C S T := by
  set s := (Finset.range N).filter (fun n => 2 ≤ n)
  have hs : ∀ n ∈ s, 2 ≤ n := fun n hn => (Finset.mem_filter.mp hn).2
  simp_rw [partial_eq_filter S _ N]
  refine le_trans (finite_mean_square hH s hs (primeTerm S 0) (primeTerm_zero_nonneg S) T) ?_
  have hx := primeTerm_zero_nonneg S
  have h1 : ∑ n ∈ s, primeTerm S 0 n ^ 2 ≤ ∑' n, primeTerm S 0 n ^ 2 :=
    (summable_sq_primeTerm hS).sum_le_tsum _ (fun n _ => sq_nonneg _)
  have h2 : ∑ n ∈ s, (n : ℝ) * primeTerm S 0 n ^ 2 ≤ Qw S :=
    (summable_nsq_primeTerm hS).sum_le_tsum _ (fun n _ => by have := hx n; positivity)
  have h3 : ∑ n ∈ s, primeTerm S 0 n ≤ primeB S :=
    (summable_primeTerm_zero hS).sum_le_tsum _ (fun n _ => hx n)
  have h30 : 0 ≤ ∑ n ∈ s, primeTerm S 0 n := Finset.sum_nonneg (fun n _ => hx n)
  have h4 : ∑ n ∈ s, primeTerm S 0 n ^ 2 * ((n : ℝ) + 1 / 2)
      = ∑ n ∈ s, (n : ℝ) * primeTerm S 0 n ^ 2 + (1 / 2) * ∑ n ∈ s, primeTerm S 0 n ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun n _ => by ring)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h5 : (∑ n ∈ s, primeTerm S 0 n) ^ 2 / (2 * Real.log 2) ≤ primeB S ^ 2 / (2 * Real.log 2) := by
    gcongr
  rw [h4]
  unfold meanSqBound sigma2
  have h6 : C * (∑ n ∈ s, (n : ℝ) * primeTerm S 0 n ^ 2 + 1 / 2 * ∑ n ∈ s, primeTerm S 0 n ^ 2)
      ≤ C * (Qw S + 1 / 2 * ∑' n, primeTerm S 0 n ^ 2) := by
    gcongr
  nlinarith

/-- The prime sum is continuous in the centre (uniform convergence). -/
lemma continuous_primeSum {S : ℝ} (hS : 0 < S) : Continuous (fun c => primeSum S c) := by
  unfold primeSum
  refine continuous_tsum (fun n => ?_) (summable_primeTerm_zero hS) (fun n c => ?_)
  · unfold primeTerm; fun_prop
  · rw [Real.norm_eq_abs]; exact abs_primeTerm_le S c n

/-- **Mean square of the prime sum** (Montgomery–Vaughan): `∫_T^{2T} P_S(c)² dc ≤ M`. -/
theorem mean_square_primeSum {C : ℝ} (hC : 0 ≤ C) (hH : WeightedHilbert C) {S T : ℝ}
    (hS : 0 < S) (hT : 0 < T) :
    ∫ c in T..2 * T, primeSum S c ^ 2 ≤ meanSqBound C S T := by
  have hlim : Tendsto (fun N : ℕ => ∫ c in T..2 * T, (∑ n ∈ Finset.range N, primeTerm S c n) ^ 2)
      atTop (𝓝 (∫ c in T..2 * T, primeSum S c ^ 2)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => primeB S ^ 2) ?_ ?_ ?_ ?_
    · refine Eventually.of_forall (fun N => ?_)
      have : Continuous (fun c : ℝ => (∑ n ∈ Finset.range N, primeTerm S c n) ^ 2) := by
        unfold primeTerm; fun_prop
      exact this.aestronglyMeasurable
    · refine Eventually.of_forall (fun N => Eventually.of_forall (fun c _ => ?_))
      rw [Real.norm_eq_abs, abs_pow]
      have hb : |∑ n ∈ Finset.range N, primeTerm S c n| ≤ primeB S := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine le_trans (Finset.sum_le_sum (fun n _ => abs_primeTerm_le S c n)) ?_
        exact (summable_primeTerm_zero hS).sum_le_tsum _ (fun n _ => primeTerm_zero_nonneg S n)
      exact pow_le_pow_left₀ (abs_nonneg _) hb 2
    · exact intervalIntegrable_const
    · refine Eventually.of_forall (fun c _ => ?_)
      exact ((summable_primeTerm hS c).hasSum.tendsto_sum_nat).pow 2
  exact le_of_tendsto' hlim (fun N => partial_mean_square hC hH hS hT N)

/-! ### From `k_S(c) ≤ 0` to a large prime sum (the proof of Theorem W) -/

/-- **The archimedean half of Theorem W** (named hypothesis, the content of the proof of
Theorem W apart from the prime side): for `c − κS ≥ 2`,
`(1/2π)∫ e^{−(r−c)²/S²} Re ψ(¼ + ir/2) dr − (S/2√π) log π ≥ (S/2√π) A(S, c)`.
In the paper `A = A_κ(S, c) = log((c − κS)/2π) − 2/(c − κS) − ε_κ(S, c)` (Binet's formula). -/
def ArchBound (A : ℝ → ℝ → ℝ) (κ : ℝ) : Prop :=
  ∀ S c : ℝ, 0 < S → 2 ≤ c - κ * S →
    S / (2 * Real.sqrt Real.pi) * A S c
      ≤ archTerm S c - S / (2 * Real.sqrt Real.pi) * Real.log Real.pi

lemma poleTerm_ge (S c : ℝ) (hS : 0 < S) :
    -(2 * Real.exp ((1 / 4 - c ^ 2) / S ^ 2)) ≤ poleTerm S c := by
  unfold poleTerm
  have hre : (-(((I / 2 : ℂ) - c) / S) ^ 2).re = (1 / 4 - c ^ 2) / S ^ 2 := by
    have hS' : (S : ℂ) ≠ 0 := by exact_mod_cast hS.ne'
    have : (-(((I / 2 : ℂ) - c) / S) ^ 2) = (((1 / 4 - c ^ 2) / S ^ 2 : ℝ) : ℂ)
        + ((c / S ^ 2 : ℝ) : ℂ) * I := by
      push_cast
      field_simp
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [this, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero,
      add_zero]
  have h := Complex.abs_re_le_norm (Complex.exp (-(((I / 2 : ℂ) - c) / S) ^ 2))
  rw [Complex.norm_exp, hre] at h
  have := neg_abs_le (Complex.exp (-(((I / 2 : ℂ) - c) / S) ^ 2)).re
  linarith

/-- **`k_S(c) ≤ 0` forces a large prime sum** (the proof of Theorem W, prime side kept signed):
`P_S(c) ≥ A(S, c)/2 − (2√π/S) e^{(1/4 − c²)/S²}`. -/
lemma primeSum_ge_of_k_nonpos (Z : Spectrum ι) (hEF : ExplicitFormula Z)
    {A : ℝ → ℝ → ℝ} {κ : ℝ} (hA : ArchBound A κ) (S c : ℝ) (hS : 0 < S) (hc : 2 ≤ c - κ * S)
    (hk : k Z.γ S c ≤ 0) :
    A S c / 2 - 2 * Real.sqrt Real.pi / S * Real.exp ((1 / 4 - c ^ 2) / S ^ 2) ≤ primeSum S c := by
  have h1 := smoothedDensity_by_primes Z hEF S hS c
  have h2 := hA S c hS hc
  have h3 := poleTerm_ge S c hS
  have hsp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  set P := ∑' n : ℕ, primeTerm S c n with hP
  have hPs : primeSum S c = P := rfl
  rw [hPs]
  -- `(S/√π) P ≥ (S/2√π) A − 2 e^{…}`
  have key : S / (2 * Real.sqrt Real.pi) * A S c - 2 * Real.exp ((1 / 4 - c ^ 2) / S ^ 2)
      ≤ S / Real.sqrt Real.pi * P := by linarith
  have hfac : 0 < S / Real.sqrt Real.pi := by positivity
  have : A S c / 2 - 2 * Real.sqrt Real.pi / S * Real.exp ((1 / 4 - c ^ 2) / S ^ 2)
      = (S / (2 * Real.sqrt Real.pi) * A S c - 2 * Real.exp ((1 / 4 - c ^ 2) / S ^ 2))
        / (S / Real.sqrt Real.pi) := by
    field_simp
  rw [this, div_le_iff₀ hfac]
  linarith

/-! ### Almost all centres -/

/-- `D_T = A(S, T) − (4√π/S) e^{(1/4 − T²)/S²}`. -/
def Dgap (A : ℝ → ℝ → ℝ) (S T : ℝ) : ℝ :=
  A S T - 4 * Real.sqrt Real.pi / S * Real.exp ((1 / 4 - T ^ 2) / S ^ 2)

/-- **Almost all centres** (Montgomery–Vaughan; the paper's proposition “almost all
centres”). Under the explicit formula, the weighted Hilbert inequality with an admissible
constant `C₁` and the archimedean half of Theorem W with an `A` increasing in `c` on `[T, 2T]`:
if `T − κS ≥ 2` and `D_T > 0`, then
`∫_T^{2T} P_S(c)² dc ≤ M` and `meas{c ∈ [T, 2T] : k_S(c) ≤ 0} ≤ 4M/D_T²`. -/
theorem almost_all_centres (Z : Spectrum ι) (hEF : ExplicitFormula Z)
    {C₁ : ℝ} (hC : 0 ≤ C₁) (hH : WeightedHilbert C₁)
    {A : ℝ → ℝ → ℝ} {κ : ℝ} (hArch : ArchBound A κ)
    {S T : ℝ} (hS : 0 < S) (hT : 0 < T) (hTκ : 2 ≤ T - κ * S)
    (hAmono : ∀ c, T ≤ c → c ≤ 2 * T → A S T ≤ A S c) (hD : 0 < Dgap A S T) :
    (∫ c in T..2 * T, primeSum S c ^ 2 ≤ meanSqBound C₁ S T) ∧
      volume {c : ℝ | c ∈ Set.Icc T (2 * T) ∧ k Z.γ S c ≤ 0}
        ≤ ENNReal.ofReal (4 * meanSqBound C₁ S T / Dgap A S T ^ 2) := by
  have hM := mean_square_primeSum hC hH hS hT
  refine ⟨hM, ?_⟩
  set D := Dgap A S T with hDdef
  set ε := D ^ 2 / 4 with hε
  have hεpos : 0 < ε := by positivity
  have hcont := continuous_primeSum hS
  have hcont2 : Continuous (fun c => primeSum S c ^ 2) := hcont.pow 2
  -- inclusion
  have hsub : {c : ℝ | c ∈ Set.Icc T (2 * T) ∧ k Z.γ S c ≤ 0}
      ⊆ {c : ℝ | ε ≤ primeSum S c ^ 2} := by
    intro c ⟨hc, hk⟩
    obtain ⟨hTc, hc2T⟩ := hc
    have hP := primeSum_ge_of_k_nonpos Z hEF hArch S c hS (by linarith) hk
    have hAc := hAmono c hTc hc2T
    have hexp : Real.exp ((1 / 4 - c ^ 2) / S ^ 2) ≤ Real.exp ((1 / 4 - T ^ 2) / S ^ 2) := by
      apply Real.exp_le_exp.mpr
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith
    have hfac : 0 ≤ 2 * Real.sqrt Real.pi / S := by positivity
    have hP' : D / 2 ≤ primeSum S c := by
      have := mul_le_mul_of_nonneg_left hexp hfac
      simp only [hDdef, Dgap]
      have e : 4 * Real.sqrt Real.pi / S = 2 * (2 * Real.sqrt Real.pi / S) := by ring
      rw [e]
      linarith
    show ε ≤ primeSum S c ^ 2
    rw [hε]
    have hD2 : 0 ≤ D / 2 := by linarith
    have := pow_le_pow_left₀ hD2 hP' 2
    linarith [show (D / 2) ^ 2 = D ^ 2 / 4 by ring]
  -- Chebyshev on `[T, 2T]`
  set μ := volume.restrict (Set.Ioc T (2 * T)) with hμ
  have hint : Integrable (fun c => primeSum S c ^ 2) μ := by
    have := (hcont2.intervalIntegrable (μ := volume) T (2 * T))
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp this
  have hcheb := mul_meas_ge_le_integral_of_nonneg (μ := μ)
    (Eventually.of_forall (fun c => sq_nonneg (primeSum S c))) hint ε
  have hII : ∫ c, primeSum S c ^ 2 ∂μ = ∫ c in T..2 * T, primeSum S c ^ 2 := by
    rw [intervalIntegral.integral_of_le (by linarith)]
  rw [hII] at hcheb
  have hmeasSet : MeasurableSet {c : ℝ | ε ≤ primeSum S c ^ 2} :=
    measurableSet_le measurable_const hcont2.measurable
  have hfin : μ {c : ℝ | ε ≤ primeSum S c ^ 2} ≠ ⊤ := by
    rw [hμ, Measure.restrict_apply hmeasSet]
    exact (measure_mono Set.inter_subset_right).trans_lt (by simp) |>.ne
  have hreal : μ.real {c : ℝ | ε ≤ primeSum S c ^ 2} ≤ meanSqBound C₁ S T / ε := by
    rw [le_div_iff₀ hεpos]; linarith
  -- the set in `[T, 2T]` sits in `{T} ∪ (Ioc ∩ {ε ≤ P²})`
  have hsub2 : {c : ℝ | c ∈ Set.Icc T (2 * T) ∧ k Z.γ S c ≤ 0}
      ⊆ {T} ∪ (Set.Ioc T (2 * T) ∩ {c : ℝ | ε ≤ primeSum S c ^ 2}) := by
    intro c hc
    by_cases hcT : c = T
    · left; exact hcT
    · right
      exact ⟨⟨lt_of_le_of_ne hc.1.1 (Ne.symm hcT), hc.1.2⟩, hsub hc⟩
  calc volume {c : ℝ | c ∈ Set.Icc T (2 * T) ∧ k Z.γ S c ≤ 0}
      ≤ volume ({T} ∪ (Set.Ioc T (2 * T) ∩ {c : ℝ | ε ≤ primeSum S c ^ 2})) := measure_mono hsub2
    _ ≤ volume ({T} : Set ℝ) + volume (Set.Ioc T (2 * T) ∩ {c : ℝ | ε ≤ primeSum S c ^ 2}) :=
        measure_union_le _ _
    _ = μ {c : ℝ | ε ≤ primeSum S c ^ 2} := by
        rw [Real.volume_singleton, zero_add, hμ, Measure.restrict_apply hmeasSet, Set.inter_comm]
    _ = ENNReal.ofReal (μ.real {c : ℝ | ε ≤ primeSum S c ^ 2}) := by
        rw [measureReal_def, ENNReal.ofReal_toReal hfin]
    _ ≤ ENNReal.ofReal (meanSqBound C₁ S T / ε) := ENNReal.ofReal_le_ofReal hreal
    _ = ENNReal.ofReal (4 * meanSqBound C₁ S T / D ^ 2) := by
        congr 1; rw [hε]; field_simp

/-! ### The concrete bracket `A_κ` of Theorem W and its monotonicity in `c` -/

/-- `erfc(κ) = (2/√π) ∫_κ^∞ e^{−t²} dt`. -/
def erfcR (κ : ℝ) : ℝ := 2 / Real.sqrt Real.pi * ∫ t in Set.Ioi κ, Real.exp (-t ^ 2)

/-- `ε_κ(S, c) = erfc(κ)(a_ψ + 3 + 2 log(2 + c + κS)) + S e^{−κ²}/√π`. -/
def epsKappa (aψ κ S c : ℝ) : ℝ :=
  erfcR κ * (aψ + 3 + 2 * Real.log (2 + c + κ * S)) + S * Real.exp (-κ ^ 2) / Real.sqrt Real.pi

/-- The archimedean part of the bracket of Theorem W:
`A_κ(S, c) = log((c − κS)/2π) − 2/(c − κS) − ε_κ(S, c)`. -/
def Akappa (aψ κ : ℝ) (S c : ℝ) : ℝ :=
  Real.log ((c - κ * S) / (2 * Real.pi)) - 2 / (c - κ * S) - epsKappa aψ κ S c

lemma integral_Ioi_mul_exp_neg_sq (κ : ℝ) :
    ∫ t in Set.Ioi κ, t * Real.exp (-t ^ 2) = Real.exp (-κ ^ 2) / 2 := by
  have hderiv : ∀ t ∈ Set.Ioi κ, HasDerivAt (fun t : ℝ => -Real.exp (-t ^ 2) / 2)
      (t * Real.exp (-t ^ 2)) t := by
    intro t _
    have h := (((hasDerivAt_pow 2 t).neg).exp.neg).div_const 2
    convert h using 1
    simp; ring
  have hint : IntegrableOn (fun t : ℝ => t * Real.exp (-t ^ 2)) (Set.Ioi κ) := by
    have := (integrable_mul_exp_neg_mul_sq (b := 1) one_pos).integrableOn (s := Set.Ioi κ)
    simpa using this
  have hlim : Tendsto (fun t : ℝ => -Real.exp (-t ^ 2) / 2) atTop (𝓝 0) := by
    have h : Tendsto (fun t : ℝ => Real.exp (-t ^ 2)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop two_ne_zero))
    simpa using h.neg.div_const 2
  have hcont : ContinuousWithinAt (fun t : ℝ => -Real.exp (-t ^ 2) / 2) (Set.Ici κ) κ :=
    (by fun_prop : Continuous (fun t : ℝ => -Real.exp (-t ^ 2) / 2)).continuousWithinAt
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint hlim]
  ring

lemma erfcR_nonneg (κ : ℝ) : 0 ≤ erfcR κ :=
  mul_nonneg (by positivity)
    (setIntegral_nonneg measurableSet_Ioi (fun t _ => (Real.exp_pos _).le))

lemma erfcR_le_half {κ : ℝ} (hκ : 1 ≤ κ) : erfcR κ ≤ 1 / 2 := by
  have hint1 : IntegrableOn (fun t : ℝ => Real.exp (-t ^ 2)) (Set.Ioi κ) := by
    have := (integrable_exp_neg_mul_sq (b := 1) one_pos).integrableOn (s := Set.Ioi κ)
    simpa using this
  have hint2 : IntegrableOn (fun t : ℝ => t * Real.exp (-t ^ 2)) (Set.Ioi κ) := by
    have := (integrable_mul_exp_neg_mul_sq (b := 1) one_pos).integrableOn (s := Set.Ioi κ)
    simpa using this
  have hmono : ∫ t in Set.Ioi κ, Real.exp (-t ^ 2) ≤ ∫ t in Set.Ioi κ, t * Real.exp (-t ^ 2) :=
    setIntegral_mono_on hint1 hint2 measurableSet_Ioi (fun t ht => by
      have : 1 ≤ t := hκ.trans (le_of_lt ht)
      have := Real.exp_pos (-t ^ 2)
      nlinarith)
  rw [integral_Ioi_mul_exp_neg_sq] at hmono
  have hsp : 1 ≤ Real.sqrt Real.pi := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
  have he : Real.exp (-κ ^ 2) ≤ 1 / 2 := by
    have h1 : Real.exp (-κ ^ 2) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by nlinarith)
    have h2 : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
      linarith [Real.add_one_le_exp 1]
    linarith
  unfold erfcR
  calc 2 / Real.sqrt Real.pi * ∫ t in Set.Ioi κ, Real.exp (-t ^ 2)
      ≤ 2 / Real.sqrt Real.pi * (Real.exp (-κ ^ 2) / 2) := by gcongr
    _ = Real.exp (-κ ^ 2) / Real.sqrt Real.pi := by field_simp
    _ ≤ Real.exp (-κ ^ 2) / 1 := by gcongr
    _ ≤ 1 / 2 := by rw [div_one]; exact he

/-- **The bracket grows with the centre** (Theorem W: “the bracket grows with `c`”), for `κ ≥ 1`. -/
lemma Akappa_mono {aψ κ S : ℝ} (hκ : 1 ≤ κ) (hS : 0 < S) {c₁ c₂ : ℝ} (h12 : c₁ ≤ c₂)
    (h1 : 2 ≤ c₁ - κ * S) : Akappa aψ κ S c₁ ≤ Akappa aψ κ S c₂ := by
  have he0 := erfcR_nonneg κ
  have he1 := erfcR_le_half hκ
  have hκS : 0 ≤ κ * S := by positivity
  have hx1 : 0 < c₁ - κ * S := by linarith
  have hx12 : c₁ - κ * S ≤ c₂ - κ * S := by linarith
  have hx2 : 0 < c₂ - κ * S := by linarith
  have hy1 : 0 < 2 + c₁ + κ * S := by linarith
  have hy2 : 0 < 2 + c₂ + κ * S := by linarith
  have hπ : 0 < 2 * Real.pi := by positivity
  have hlogx : Real.log ((c₂ - κ * S) / (2 * Real.pi)) - Real.log ((c₁ - κ * S) / (2 * Real.pi))
      = Real.log (c₂ - κ * S) - Real.log (c₁ - κ * S) := by
    rw [Real.log_div hx2.ne' hπ.ne', Real.log_div hx1.ne' hπ.ne']; ring
  have hy12 : Real.log (2 + c₁ + κ * S) ≤ Real.log (2 + c₂ + κ * S) :=
    Real.log_le_log hy1 (by linarith)
  have hyx : Real.log (2 + c₂ + κ * S) - Real.log (2 + c₁ + κ * S)
      ≤ Real.log (c₂ - κ * S) - Real.log (c₁ - κ * S) := by
    rw [← Real.log_div hy2.ne' hy1.ne', ← Real.log_div hx2.ne' hx1.ne']
    apply Real.log_le_log (by positivity)
    rw [div_le_div_iff₀ hy1 hx1]
    nlinarith
  have hinv : 2 / (c₂ - κ * S) ≤ 2 / (c₁ - κ * S) :=
    div_le_div_of_nonneg_left (by norm_num) hx1 hx12
  have heps : epsKappa aψ κ S c₂ - epsKappa aψ κ S c₁
      = (2 * erfcR κ) * (Real.log (2 + c₂ + κ * S) - Real.log (2 + c₁ + κ * S)) := by
    unfold epsKappa; ring
  have key : epsKappa aψ κ S c₂ - epsKappa aψ κ S c₁
      ≤ Real.log (c₂ - κ * S) - Real.log (c₁ - κ * S) := by
    rw [heps]
    have hd : 0 ≤ Real.log (2 + c₂ + κ * S) - Real.log (2 + c₁ + κ * S) := by linarith
    calc (2 * erfcR κ) * (Real.log (2 + c₂ + κ * S) - Real.log (2 + c₁ + κ * S))
        ≤ 1 * (Real.log (2 + c₂ + κ * S) - Real.log (2 + c₁ + κ * S)) := by
          gcongr; linarith
      _ ≤ _ := by linarith
  unfold Akappa
  linarith

/-- **Almost all centres, with the bracket of Theorem W.** Under the explicit formula, the weighted
Hilbert inequality (admissible constant `C₁ ≥ 0`) and the archimedean half of Theorem W with the
paper's `A_κ` (`κ ≥ 1`): if `T − κS ≥ 2` and `D_T = A_κ(S, T) − (4√π/S) e^{(1/4 − T²)/S²} > 0`,
`∫_T^{2T} P_S(c)² dc ≤ M` and `meas{c ∈ [T, 2T] : k_S(c) ≤ 0} ≤ 4M/D_T²`,
`M = σ²(S)(T + C₁) + C₁ Q(S) + B(S)²/(2 log 2)`. -/
theorem almost_all_centres_W (Z : Spectrum ι) (hEF : ExplicitFormula Z)
    {C₁ : ℝ} (hC : 0 ≤ C₁) (hH : WeightedHilbert C₁)
    {aψ κ : ℝ} (hκ : 1 ≤ κ) (hW : ArchBound (Akappa aψ κ) κ)
    {S T : ℝ} (hS : 0 < S) (hT : 0 < T) (hTκ : 2 ≤ T - κ * S)
    (hD : 0 < Dgap (Akappa aψ κ) S T) :
    (∫ c in T..2 * T, primeSum S c ^ 2 ≤ meanSqBound C₁ S T) ∧
      volume {c : ℝ | c ∈ Set.Icc T (2 * T) ∧ k Z.γ S c ≤ 0}
        ≤ ENNReal.ofReal (4 * meanSqBound C₁ S T / Dgap (Akappa aψ κ) S T ^ 2) :=
  almost_all_centres Z hEF hC hH hW hS hT hTκ
    (fun _ hc _ => Akappa_mono hκ hS hc hTκ) hD

end AlmostAll

/-! ## Binet link and density zero of bad centres -/

section Final0

section EasyBinet

open Filter Topology MeasureTheory

/-- `erfcR` and `erfcB` are the same function (same defining expression). -/
lemma erfcR_eq_erfcB (κ : ℝ) : erfcR κ = erfcB κ := rfl

/-- **Binet's bound gives the archimedean half of Theorem W** with the paper's bracket
`A_κ = log((c − κS)/2π) − 2/(c − κS) − ε_κ(S, c)`, `a_ψ = aPsi`, for every real `κ > 0`. -/
theorem archBound_of_binet (hB : BinetBound) {κ : ℝ} (hκ : 0 < κ) :
    ArchBound (Akappa aPsi κ) κ := by
  intro S c hS hc
  have h2 := binet_arch_ge hB hS hκ hc
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hq : 0 ≤ S / (2 * Real.sqrt Real.pi) := by positivity
  have hx : 0 < c - κ * S := by linarith
  have hκS : 0 ≤ κ * S := by positivity
  have he := erfcB_nonneg κ
  have hinv : 0 ≤ 1 / (c - κ * S) := by positivity
  have hlog : Real.log ((c - κ * S) / (2 * Real.pi))
      = Real.log ((c - κ * S) / 2) - Real.log Real.pi := by
    rw [← div_div, Real.log_div (by linarith) Real.pi_pos.ne']
  have hlog1 : Real.log ((c - κ * S) / 2) ≤ Real.log (2 + c + κ * S) :=
    Real.log_le_log (by linarith) (by linarith)
  have hlog2 : 0 ≤ Real.log (2 + c + κ * S) := Real.log_nonneg (by linarith)
  have hcoef : Real.log ((c - κ * S) / 2) - 1 / (c - κ * S) + aPsi + 1
      ≤ aPsi + 3 + 2 * Real.log (2 + c + κ * S) := by linarith
  have hm := mul_le_mul_of_nonneg_right hcoef he
  have hrest : 0 ≤ S * Real.exp (-κ ^ 2) / Real.sqrt Real.pi := by positivity
  have h2x : 2 / (c - κ * S) = 2 * (1 / (c - κ * S)) := by ring
  have hbr : Akappa aPsi κ S c + Real.log Real.pi
      ≤ (Real.log ((c - κ * S) / 2) - 1 / (c - κ * S))
        - (Real.log ((c - κ * S) / 2) - 1 / (c - κ * S) + aPsi + 1) * erfcB κ := by
    unfold Akappa epsKappa
    rw [hlog, erfcR_eq_erfcB, h2x]
    nlinarith
  have := mul_le_mul_of_nonneg_left hbr hq
  rw [mul_add] at this
  linarith

/-- **Almost all centres (Proposition 5.4.a) under `ExplicitFormula`, `WeightedHilbert` and
`BinetBound` only.** For `κ ≥ 1`, `T − κS ≥ 2` and `D_T > 0`:
`∫_T^{2T} P_S(c)² dc ≤ M` and `meas{c ∈ [T, 2T] : k_S(c) ≤ 0} ≤ 4M/D_T²`. -/
theorem almost_all_centres_binet (Z : Spectrum ι) (hEF : ExplicitFormula Z)
    {C₁ : ℝ} (hC : 0 ≤ C₁) (hH : WeightedHilbert C₁) (hB : BinetBound)
    {κ : ℝ} (hκ : 1 ≤ κ) {S T : ℝ} (hS : 0 < S) (hT : 0 < T) (hTκ : 2 ≤ T - κ * S)
    (hD : 0 < Dgap (Akappa aPsi κ) S T) :
    (∫ c in T..2 * T, primeSum S c ^ 2 ≤ meanSqBound C₁ S T) ∧
      volume {c : ℝ | c ∈ Set.Icc T (2 * T) ∧ k Z.γ S c ≤ 0}
        ≤ ENNReal.ofReal (4 * meanSqBound C₁ S T / Dgap (Akappa aPsi κ) S T ^ 2) :=
  almost_all_centres_W Z hEF hC hH hκ (archBound_of_binet hB (by linarith)) hS hT hTκ hD

/-! ### Density zero of the bad centres at fixed `S` -/

/-- `erfc κ ≤ e^{−1}` for `κ ≥ 1`. -/
lemma erfcR_le_exp_neg_one {κ : ℝ} (hκ : 1 ≤ κ) : erfcR κ ≤ Real.exp (-1) := by
  have hint1 : IntegrableOn (fun t : ℝ => Real.exp (-t ^ 2)) (Set.Ioi κ) := by
    have := (integrable_exp_neg_mul_sq (b := 1) one_pos).integrableOn (s := Set.Ioi κ)
    simpa using this
  have hint2 : IntegrableOn (fun t : ℝ => t * Real.exp (-t ^ 2)) (Set.Ioi κ) := by
    have := (integrable_mul_exp_neg_mul_sq (b := 1) one_pos).integrableOn (s := Set.Ioi κ)
    simpa using this
  have hmono : ∫ t in Set.Ioi κ, Real.exp (-t ^ 2) ≤ ∫ t in Set.Ioi κ, t * Real.exp (-t ^ 2) :=
    setIntegral_mono_on hint1 hint2 measurableSet_Ioi (fun t ht => by
      have : 1 ≤ t := hκ.trans (le_of_lt ht)
      have := Real.exp_pos (-t ^ 2)
      nlinarith)
  rw [integral_Ioi_mul_exp_neg_sq] at hmono
  have hsp : 1 ≤ Real.sqrt Real.pi := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
  have h1 : Real.exp (-κ ^ 2) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by nlinarith)
  unfold erfcR
  calc 2 / Real.sqrt Real.pi * ∫ t in Set.Ioi κ, Real.exp (-t ^ 2)
      ≤ 2 / Real.sqrt Real.pi * (Real.exp (-κ ^ 2) / 2) := by gcongr
    _ = Real.exp (-κ ^ 2) / Real.sqrt Real.pi := by field_simp
    _ ≤ Real.exp (-κ ^ 2) / 1 := by gcongr
    _ ≤ Real.exp (-1) := by rw [div_one]; exact h1

lemma exp_neg_one_lt_half : Real.exp (-1) < 1 / 2 := by
  have h : 2 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num), one_div, inv_inv]
  exact h

/-- The constant in the lower bound `D_T ≥ (1 − 2 erfc κ) log(T − κS) − K`. -/
def KD (aψ κ S : ℝ) : ℝ :=
  Real.log (2 * Real.pi) + 1 + erfcR κ * (aψ + 3) + 2 * erfcR κ * Real.log 2
    + S * Real.exp (-κ ^ 2) / Real.sqrt Real.pi
    + 4 * Real.sqrt Real.pi / S * Real.exp ((1 / 4) / S ^ 2)

lemma Dgap_ge {aψ κ S T : ℝ} (hκ : 1 ≤ κ) (hS : 0 < S) (hT : 3 * (κ * S) + 2 ≤ T) :
    (1 - 2 * erfcR κ) * Real.log (T - κ * S) - KD aψ κ S ≤ Dgap (Akappa aψ κ) S T := by
  have hκS : 0 ≤ κ * S := mul_nonneg (by linarith) hS.le
  set x := T - κ * S with hxdef
  have hx2 : 2 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hy : 2 + T + κ * S ≤ 2 * x := by linarith
  have hy0 : 0 < 2 + T + κ * S := by linarith
  have hlogy : Real.log (2 + T + κ * S) ≤ Real.log 2 + Real.log x := by
    rw [← Real.log_mul (by norm_num) hx0.ne']
    exact Real.log_le_log hy0 hy
  have hpi : 0 < 2 * Real.pi := by positivity
  have hlogx : Real.log (x / (2 * Real.pi)) = Real.log x - Real.log (2 * Real.pi) :=
    Real.log_div hx0.ne' hpi.ne'
  have hinv : 2 / x ≤ 1 := by rw [div_le_one hx0]; linarith
  have he := erfcR_nonneg κ
  have hm := mul_le_mul_of_nonneg_left hlogy (by linarith : (0:ℝ) ≤ 2 * erfcR κ)
  have hsp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hexp : Real.exp ((1 / 4 - T ^ 2) / S ^ 2) ≤ Real.exp ((1 / 4) / S ^ 2) := by
    apply Real.exp_le_exp.mpr
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith
  have hm2 := mul_le_mul_of_nonneg_left hexp (by positivity : 0 ≤ 4 * Real.sqrt Real.pi / S)
  unfold Dgap Akappa epsKappa KD
  rw [hlogx]
  nlinarith

/-- `D_T → ∞` as `T → ∞` (`S > 0`, `κ ≥ 1` fixed). -/
lemma Dgap_tendsto {aψ κ S : ℝ} (hκ : 1 ≤ κ) (hS : 0 < S) :
    Tendsto (fun T => Dgap (Akappa aψ κ) S T) atTop atTop := by
  have hθ : 0 < 1 - 2 * erfcR κ := by
    linarith [erfcR_le_exp_neg_one hκ, exp_neg_one_lt_half]
  have hlim : Tendsto (fun T : ℝ => (1 - 2 * erfcR κ) * Real.log (T + -(κ * S)) + -KD aψ κ S)
      atTop atTop := by
    refine tendsto_atTop_add_const_right _ _ ?_
    refine Tendsto.const_mul_atTop hθ ?_
    exact Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_id)
  refine tendsto_atTop_mono' atTop ?_ hlim
  filter_upwards [eventually_ge_atTop (3 * (κ * S) + 2)] with T hT
  have := Dgap_ge (aψ := aψ) hκ hS hT
  rw [← sub_eq_add_neg, ← sub_eq_add_neg]
  exact this

/-- **Density zero of the bad centres at fixed `S`** (paper: “at fixed S, M/T is bounded and
`D_T ≥ log T − O(1)`, so the proportion of `[T, 2T]` where `k_S(c) ≤ 0` is at most
`4M/(T·D_T²) = O(1/(log T)²) → 0`”), under `ExplicitFormula`, `WeightedHilbert` and
`BinetBound`. -/
theorem bad_centres_density_zero (Z : Spectrum ι) (hEF : ExplicitFormula Z)
    {C₁ : ℝ} (hC : 0 ≤ C₁) (hH : WeightedHilbert C₁) (hB : BinetBound)
    {κ : ℝ} (hκ : 1 ≤ κ) {S : ℝ} (hS : 0 < S) :
    Tendsto (fun T => (volume {c : ℝ | c ∈ Set.Icc T (2 * T) ∧ k Z.γ S c ≤ 0}).toReal / T)
      atTop (𝓝 0) := by
  have hσ : 0 ≤ sigma2 S := mul_nonneg (by norm_num) (tsum_nonneg fun n => sq_nonneg _)
  have hQ : 0 ≤ Qw S := tsum_nonneg fun n => by
    have := primeTerm_zero_nonneg S n; positivity
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hB2 : 0 ≤ primeB S ^ 2 / (2 * Real.log 2) := by positivity
  set M0 := sigma2 S * (1 + C₁) + C₁ * Qw S + primeB S ^ 2 / (2 * Real.log 2) with hM0
  have hDt := Dgap_tendsto (aψ := aPsi) hκ hS
  have hD2 : Tendsto (fun T => 4 * M0 * (Dgap (Akappa aPsi κ) S T ^ 2)⁻¹) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop (two_ne_zero)).comp hDt
    have h2 := (h.inv_tendsto_atTop).const_mul (4 * M0)
    rw [mul_zero] at h2
    exact h2
  refine squeeze_zero' ?_ ?_ hD2
  · filter_upwards [eventually_gt_atTop 0] with T hT
    exact div_nonneg ENNReal.toReal_nonneg hT.le
  · filter_upwards [eventually_ge_atTop (max 1 (κ * S + 2)), hDt.eventually_ge_atTop 1]
      with T hT hD1
    have hT1 : 1 ≤ T := le_of_max_le_left hT
    have hTκ : 2 ≤ T - κ * S := by linarith [le_of_max_le_right hT]
    have hT0 : 0 < T := by linarith
    set D := Dgap (Akappa aPsi κ) S T with hDdef
    have hD0 : 0 < D := by linarith
    obtain ⟨_, hvol⟩ := almost_all_centres_binet Z hEF hC hH hB hκ hS hT0 hTκ hD0
    have hMnn : 0 ≤ meanSqBound C₁ S T := by
      unfold meanSqBound
      have := mul_nonneg hσ (by linarith : 0 ≤ T + C₁)
      have := mul_nonneg hC hQ
      linarith
    have hv := ENNReal.toReal_le_of_le_ofReal (by positivity) hvol
    have hMT : meanSqBound C₁ S T ≤ M0 * T := by
      unfold meanSqBound
      have a1 := mul_le_mul_of_nonneg_left hT1 (mul_nonneg hσ hC)
      have a2 := mul_le_mul_of_nonneg_left hT1 (mul_nonneg hC hQ)
      have a3 := mul_le_mul_of_nonneg_left hT1 hB2
      rw [hM0]
      nlinarith
    rw [div_le_iff₀ hT0]
    calc _ ≤ 4 * meanSqBound C₁ S T / D ^ 2 := hv
      _ ≤ 4 * (M0 * T) / D ^ 2 := by gcongr
      _ = 4 * M0 * (D ^ 2)⁻¹ * T := by ring

end EasyBinet

end Final0

/-! ## Asymptotic of B(S) and the index S0(c) -/

section Final3

section AsymB

open Filter Topology MeasureTheory

/-- The prime weight as a function of a real variable:
`w_S(t) = t^{−1/2} e^{−S² log² t/4}`, written `exp(−log t/2 − S² log² t/4)`. -/
def asymB_w (S t : ℝ) : ℝ := Real.exp (-(Real.log t) / 2 - S ^ 2 * Real.log t ^ 2 / 4)

/-- `−w_S′(t) = w_S(t)(1 + S² log t)/(2t)`. -/
def asymB_m (S t : ℝ) : ℝ := asymB_w S t * (1 + S ^ 2 * Real.log t) / (2 * t)

/-- The integrand in the variable `u = log t`: `e^{u/2 − S²u²/4}`. -/
def asymB_phi (S u : ℝ) : ℝ := Real.exp (u / 2 - S ^ 2 * u ^ 2 / 4)

/-- The main term `(2√π/S) e^{1/(4S²)}`. -/
def asymB_I (S : ℝ) : ℝ := 2 * Real.sqrt Real.pi / S * Real.exp (1 / (4 * S ^ 2))

lemma asymB_primeTerm_eq (S : ℝ) (n : ℕ) :
    primeTerm S 0 n = asymB_w S n * ArithmeticFunction.vonMangoldt n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [primeTerm]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [primeTerm_zero_eq, asymB_w]
  have hsq : Real.sqrt n = Real.exp (Real.log n / 2) := by
    rw [Real.exp_half, Real.exp_log hn']
  rw [hsq, div_eq_mul_inv, ← Real.exp_neg, mul_comm, ← mul_assoc, mul_right_comm,
    ← Real.exp_add]
  congr 2; ring

lemma asymB_w_pos (S t : ℝ) : 0 < asymB_w S t := Real.exp_pos _

lemma asymB_w_one (S : ℝ) : asymB_w S 1 = 1 := by simp [asymB_w]

lemma asymB_hasDerivAt (S t : ℝ) (ht : 0 < t) :
    HasDerivAt (asymB_w S) (-asymB_m S t) t := by
  have hl := Real.hasDerivAt_log ht.ne'
  have h1 : HasDerivAt (fun x => -(Real.log x) / 2) (-(t⁻¹) / 2) t := hl.neg.div_const 2
  have h2 : HasDerivAt (fun x => S ^ 2 * Real.log x ^ 2 / 4)
      (S ^ 2 * (2 * Real.log t * t⁻¹) / 4) t := by
    have h := ((hl.pow 2).const_mul (S ^ 2)).div_const 4
    convert h using 1
    norm_num
  have key := (h1.sub h2).exp
  refine key.congr_deriv ?_
  simp only [Pi.sub_apply]
  unfold asymB_m asymB_w
  field_simp
  ring

lemma asymB_m_nonneg (S t : ℝ) (ht : 1 ≤ t) : 0 ≤ asymB_m S t := by
  unfold asymB_m
  have h1 := Real.log_nonneg ht
  have h2 := asymB_w_pos S t
  have h3 : 0 ≤ 1 + S ^ 2 * Real.log t := by nlinarith [mul_nonneg (sq_nonneg S) h1]
  exact div_nonneg (mul_nonneg h2.le h3) (by linarith)

lemma asymB_w_contAt (S t : ℝ) (ht : 0 < t) : ContinuousAt (asymB_w S) t := by
  have h := Real.continuousAt_log ht.ne'
  unfold asymB_w
  exact ((h.neg.div_const 2).sub ((continuousAt_const.mul (h.pow 2)).div_const 4)).rexp

lemma asymB_m_contOn (S b : ℝ) : ContinuousOn (asymB_m S) (Set.Icc 1 b) := by
  intro t ht
  have ht0 : 0 < t := by linarith [ht.1]
  have h1 := asymB_w_contAt S t ht0
  have h2 := Real.continuousAt_log ht0.ne'
  have h3 : ContinuousAt (fun t : ℝ => asymB_w S t * (1 + S ^ 2 * Real.log t) / (2 * t)) t :=
    ContinuousAt.div (h1.mul (continuousAt_const.add (continuousAt_const.mul h2)))
      (continuousAt_const.mul continuousAt_id) (mul_ne_zero two_ne_zero ht0.ne')
  exact h3.continuousWithinAt

lemma asymB_w_contOn (S b : ℝ) : ContinuousOn (asymB_w S) (Set.Icc 1 b) :=
  fun t ht => (asymB_w_contAt S t (by linarith [ht.1])).continuousWithinAt

/-- **Abel summation** for the prime weights: for `b ≥ 1`,
`Σ_{1 < n ≤ b} Λ(n) w(n) = w(b) ψ(b) + ∫_1^b (−w′) ψ`. -/
lemma asymB_abel (S b : ℝ) (hb : 1 ≤ b) :
    ∑ k ∈ Finset.Ioc 1 ⌊b⌋₊, primeTerm S 0 k
      = asymB_w S b * Chebyshev.psi b + ∫ t in (1 : ℝ)..b, asymB_m S t * Chebyshev.psi t := by
  have hdiff : ∀ t ∈ Set.Icc (1 : ℝ) b, DifferentiableAt ℝ (asymB_w S) t :=
    fun t ht => (asymB_hasDerivAt S t (by linarith [ht.1])).differentiableAt
  have hderiv : Set.EqOn (deriv (asymB_w S)) (fun t => -asymB_m S t) (Set.Icc 1 b) :=
    fun t ht => (asymB_hasDerivAt S t (by linarith [ht.1])).deriv
  have hint : IntegrableOn (deriv (asymB_w S)) (Set.Icc 1 b) := by
    have : IntegrableOn (fun t => -asymB_m S t) (Set.Icc 1 b) :=
      ((asymB_m_contOn S b).neg).integrableOn_Icc
    exact this.congr_fun hderiv.symm measurableSet_Icc
  have h := sum_mul_eq_sub_sub_integral_mul (fun n => (ArithmeticFunction.vonMangoldt n : ℝ))
    zero_le_one hb hdiff hint
  simp only [Nat.floor_one] at h
  simp_rw [← Chebyshev.psi_eq_sum_Icc] at h
  have hψ1 : Chebyshev.psi 1 = 0 := Chebyshev.psi_eq_zero_of_lt_two (by norm_num)
  have hsum : ∑ k ∈ Finset.Ioc 1 ⌊b⌋₊, primeTerm S 0 k
      = ∑ k ∈ Finset.Ioc 1 ⌊b⌋₊, asymB_w S k * ArithmeticFunction.vonMangoldt k :=
    Finset.sum_congr rfl (fun k _ => asymB_primeTerm_eq S k)
  have h01 : ∑ x ∈ Finset.Icc 0 1, ArithmeticFunction.vonMangoldt x = 0 := by
    have := Chebyshev.psi_eq_sum_Icc 1
    rw [Nat.floor_one] at this
    rw [← this, hψ1]
  rw [hsum, h, h01, mul_zero, sub_zero, intervalIntegral.integral_of_le hb]
  have hcongr : ∫ t in Set.Ioc 1 b, deriv (asymB_w S) t * Chebyshev.psi t
      = ∫ t in Set.Ioc 1 b, -(asymB_m S t * Chebyshev.psi t) :=
    setIntegral_congr_fun measurableSet_Ioc (fun t ht => by
      simp only [hderiv (Set.Ioc_subset_Icc_self ht), neg_mul])
  rw [hcongr, integral_neg]; ring

lemma asymB_int_mpsi (S b : ℝ) (hb : 1 ≤ b) :
    IntervalIntegrable (fun t => asymB_m S t * Chebyshev.psi t) volume 1 b := by
  have h := integrableOn_mul_sum_Icc (fun n => (ArithmeticFunction.vonMangoldt n : ℝ))
    (m := 0) zero_le_one ((asymB_m_contOn S b).integrableOn_Icc)
  simp_rw [← Chebyshev.psi_eq_sum_Icc] at h
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le hb).mpr h

lemma asymB_int_m (S b : ℝ) (hb : 1 ≤ b) :
    ∫ t in (1 : ℝ)..b, asymB_m S t = 1 - asymB_w S b := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => -asymB_w S t)
    (f' := asymB_m S) (a := 1) (b := b)
    (fun t ht => by
      rw [Set.uIcc_of_le hb] at ht
      simpa using (asymB_hasDerivAt S t (by linarith [ht.1])).neg)
    ((asymB_m_contOn S b).intervalIntegrable_of_Icc hb)
  rw [h]; simp only [asymB_w_one]; ring

lemma asymB_int_tm (S b : ℝ) (hb : 1 ≤ b) :
    ∫ t in (1 : ℝ)..b, t * asymB_m S t
      = (∫ t in (1 : ℝ)..b, asymB_w S t) - (b * asymB_w S b - 1) := by
  have hw : IntervalIntegrable (asymB_w S) volume 1 b :=
    (asymB_w_contOn S b).intervalIntegrable_of_Icc hb
  have htm : IntervalIntegrable (fun t => t * asymB_m S t) volume 1 b :=
    ((continuousOn_id.mul (asymB_m_contOn S b))).intervalIntegrable_of_Icc hb
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => t * asymB_w S t)
    (f' := fun t => asymB_w S t - t * asymB_m S t) (a := 1) (b := b)
    (fun t ht => by
      rw [Set.uIcc_of_le hb] at ht
      have := (hasDerivAt_id t).mul (asymB_hasDerivAt S t (by linarith [ht.1]))
      convert this using 1; simp; ring)
    (hw.sub htm)
  rw [intervalIntegral.integral_sub hw htm] at h
  simp only [asymB_w_one, mul_one] at h
  linarith

/-- Upper bound of the partial sums from an upper bound `ψ(t) ≤ M + (1 + ε) t`. -/
lemma asymB_partial_upper (S b M ε : ℝ) (hb : 1 ≤ b) (_hε : 0 ≤ 1 + ε) (_hM : 0 ≤ M)
    (hψ : ∀ t, 0 ≤ t → Chebyshev.psi t ≤ M + (1 + ε) * t) :
    ∑ k ∈ Finset.Ioc 1 ⌊b⌋₊, primeTerm S 0 k
      ≤ M + (1 + ε) * (1 + ∫ t in (1 : ℝ)..b, asymB_w S t) := by
  rw [asymB_abel S b hb]
  have hmono : ∫ t in (1 : ℝ)..b, asymB_m S t * Chebyshev.psi t
      ≤ ∫ t in (1 : ℝ)..b, (M * asymB_m S t + (1 + ε) * (t * asymB_m S t)) := by
    apply intervalIntegral.integral_mono_on hb (asymB_int_mpsi S b hb)
    · exact ((continuousOn_const.mul (asymB_m_contOn S b) : ContinuousOn (fun t => M * asymB_m S t) _).add
        (continuousOn_const.mul (continuousOn_id.mul (asymB_m_contOn S b)) : ContinuousOn (fun t => (1 + ε) * (t * asymB_m S t)) _)).intervalIntegrable_of_Icc hb
    · intro t ht
      have hm := asymB_m_nonneg S t ht.1
      have := mul_le_mul_of_nonneg_left (hψ t (by linarith [ht.1])) hm
      nlinarith
  rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, asymB_int_m S b hb, asymB_int_tm S b hb] at hmono
  · have hwb := asymB_w_pos S b
    have h1 := mul_le_mul_of_nonneg_left (hψ b (by linarith)) hwb.le
    nlinarith
  · exact (continuousOn_const.mul (asymB_m_contOn S b) : ContinuousOn (fun t => M * asymB_m S t) _).intervalIntegrable_of_Icc hb
  · exact (continuousOn_const.mul (continuousOn_id.mul (asymB_m_contOn S b)) : ContinuousOn (fun t => (1 + ε) * (t * asymB_m S t)) _).intervalIntegrable_of_Icc hb

/-- Lower bound of the partial sums from a lower bound `(1 − ε)(t − x₀) ≤ ψ(t)`. -/
lemma asymB_partial_lower (S b x₀ ε : ℝ) (hb : 1 ≤ b) (hε : 0 ≤ 1 - ε) (hx₀ : 0 ≤ x₀)
    (hψ : ∀ t, 0 ≤ t → (1 - ε) * (t - x₀) ≤ Chebyshev.psi t) :
    (1 - ε) * ((∫ t in (1 : ℝ)..b, asymB_w S t) - b * asymB_w S b - x₀)
      ≤ ∑ k ∈ Finset.Ioc 1 ⌊b⌋₊, primeTerm S 0 k := by
  rw [asymB_abel S b hb]
  have hmono : ∫ t in (1 : ℝ)..b, ((1 - ε) * (t * asymB_m S t) - (1 - ε) * x₀ * asymB_m S t)
      ≤ ∫ t in (1 : ℝ)..b, asymB_m S t * Chebyshev.psi t := by
    apply intervalIntegral.integral_mono_on hb
    · exact ((continuousOn_const.mul (continuousOn_id.mul (asymB_m_contOn S b)) : ContinuousOn (fun t => (1 - ε) * (t * asymB_m S t)) _).sub
        (continuousOn_const.mul (asymB_m_contOn S b) : ContinuousOn (fun t => (1 - ε) * x₀ * asymB_m S t) _)).intervalIntegrable_of_Icc hb
    · exact asymB_int_mpsi S b hb
    · intro t ht
      have hm := asymB_m_nonneg S t ht.1
      have := mul_le_mul_of_nonneg_left (hψ t (by linarith [ht.1])) hm
      nlinarith
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, asymB_int_m S b hb, asymB_int_tm S b hb] at hmono
  · have hwb := asymB_w_pos S b
    have h0 : 0 ≤ asymB_w S b * Chebyshev.psi b := mul_nonneg hwb.le (Chebyshev.psi_nonneg b)
    have : 0 ≤ (1 - ε) * (1 + x₀ * asymB_w S b) :=
      mul_nonneg hε (by nlinarith [mul_nonneg hx₀ hwb.le])
    nlinarith
  · exact (continuousOn_const.mul (continuousOn_id.mul (asymB_m_contOn S b)) : ContinuousOn (fun t => (1 - ε) * (t * asymB_m S t)) _).intervalIntegrable_of_Icc hb
  · exact (continuousOn_const.mul (asymB_m_contOn S b) : ContinuousOn (fun t => (1 - ε) * x₀ * asymB_m S t) _).intervalIntegrable_of_Icc hb

/-- Change of variables `t = e^u`: `∫_1^b w_S = ∫_0^{log b} e^{u/2 − S²u²/4} du`. -/
lemma asymB_subst (S b : ℝ) (hb : 1 ≤ b) :
    ∫ t in (1 : ℝ)..b, asymB_w S t = ∫ u in (0 : ℝ)..Real.log b, asymB_phi S u := by
  have hb0 : 0 < b := by linarith
  have h := intervalIntegral.integral_comp_mul_deriv' (a := 0) (b := Real.log b)
    (f := Real.exp) (f' := Real.exp) (g := asymB_w S)
    (fun x _ => Real.hasDerivAt_exp x) Real.continuous_exp.continuousOn
    (fun t ⟨u, _, hu⟩ => (asymB_w_contAt S t (by rw [← hu]; exact Real.exp_pos u)).continuousWithinAt)
  rw [Real.exp_zero, Real.exp_log hb0] at h
  rw [← h]
  apply intervalIntegral.integral_congr
  intro u _
  simp only [Function.comp_apply, asymB_w, asymB_phi, Real.log_exp]
  rw [← Real.exp_add]; congr 1; ring

lemma asymB_phi_eq (S : ℝ) (hS : 0 < S) (u : ℝ) :
    asymB_phi S u = Real.exp (1 / (4 * S ^ 2)) * Real.exp (-(S ^ 2 / 4) * (u - 1 / S ^ 2) ^ 2) := by
  have hS0 : S ≠ 0 := hS.ne'
  rw [asymB_phi, ← Real.exp_add]; congr 1; field_simp; ring

lemma asymB_phi_integrable (S : ℝ) (hS : 0 < S) : Integrable (asymB_phi S) := by
  have hb : 0 < S ^ 2 / 4 := by have := pow_pos hS 2; linarith
  have h := ((integrable_exp_neg_mul_sq hb).comp_sub_right
    (1 / S ^ 2)).const_mul (Real.exp (1 / (4 * S ^ 2)))
  refine h.congr (Eventually.of_forall fun u => ?_)
  simp only [asymB_phi_eq S hS u]

/-- The Gaussian integral: `∫_ℝ e^{u/2 − S²u²/4} du = (2√π/S) e^{1/(4S²)}`. -/
lemma asymB_phi_integral (S : ℝ) (hS : 0 < S) : ∫ u, asymB_phi S u = asymB_I S := by
  have hS0 : S ≠ 0 := hS.ne'
  simp_rw [asymB_phi_eq S hS]
  rw [integral_const_mul]
  have hshift := integral_sub_right_eq_self (μ := volume)
    (fun u : ℝ => Real.exp (-(S ^ 2 / 4) * u ^ 2)) (1 / S ^ 2)
  simp only at hshift
  rw [hshift, integral_gaussian]
  have hsq : Real.sqrt (Real.pi / (S ^ 2 / 4)) = 2 * Real.sqrt Real.pi / S := by
    rw [show Real.pi / (S ^ 2 / 4) = (2 * Real.sqrt Real.pi / S) ^ 2 by
      rw [div_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le]; field_simp; ring]
    exact Real.sqrt_sq (div_nonneg (by positivity) hS.le)
  rw [hsq, asymB_I]; ring

lemma asymB_exp_neg_abs_le (u : ℝ) : Real.exp (-|u| / 2) ≤ 8 * (1 + u ^ 2)⁻¹ := by
  have h := Real.quadratic_le_exp_of_nonneg (x := |u| / 2) (by positivity)
  have hpos : 0 < Real.exp (|u| / 2) := Real.exp_pos _
  have hu2 : (|u| / 2) ^ 2 = u ^ 2 / 4 := by rw [div_pow, sq_abs]; ring
  rw [hu2] at h
  have e : Real.exp (-|u| / 2) = (Real.exp (|u| / 2))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  rw [e, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hpos (by positivity)]
  nlinarith [abs_nonneg u]

/-- The window `(0, L]`, `L ≥ 4/S²`, carries the Gaussian integral up to `8π`. -/
lemma asymB_window (S L : ℝ) (hS : 0 < S) (hL : 4 / S ^ 2 ≤ L) :
    asymB_I S - 8 * Real.pi ≤ ∫ u in (0 : ℝ)..L, asymB_phi S u := by
  have hL0 : 0 ≤ L := le_trans (by positivity) hL
  rw [intervalIntegral.integral_of_le hL0]
  have hint := asymB_phi_integrable S hS
  have hsplit := integral_add_compl (measurableSet_Ioc (a := (0 : ℝ)) (b := L)) hint
  rw [asymB_phi_integral S hS] at hsplit
  have hg : Integrable (fun u : ℝ => 8 * (1 + u ^ 2)⁻¹) := integrable_inv_one_add_sq.const_mul 8
  have h1 : ∫ u in (Set.Ioc 0 L)ᶜ, asymB_phi S u ≤ ∫ u in (Set.Ioc 0 L)ᶜ, 8 * (1 + u ^ 2)⁻¹ := by
    apply setIntegral_mono_on hint.integrableOn hg.integrableOn measurableSet_Ioc.compl
    intro u hu
    refine le_trans ?_ (asymB_exp_neg_abs_le u)
    rw [asymB_phi]
    apply Real.exp_le_exp.mpr
    simp only [Set.mem_compl_iff, Set.mem_Ioc, not_and_or, not_lt, not_le] at hu
    rcases hu with hu | hu
    · rw [abs_of_nonpos hu]; nlinarith [sq_nonneg (S * u)]
    · have hu0 : 0 < u := by linarith
      rw [abs_of_pos hu0]
      have h4 : 4 < u * S ^ 2 := by
        have := lt_of_le_of_lt hL hu
        rwa [div_lt_iff₀ (pow_pos hS 2)] at this
      nlinarith [mul_le_mul_of_nonneg_right h4.le hu0.le]
  have h2 : ∫ u in (Set.Ioc 0 L)ᶜ, 8 * (1 + u ^ 2)⁻¹ ≤ ∫ u, 8 * (1 + u ^ 2)⁻¹ :=
    setIntegral_le_integral hg (Eventually.of_forall fun u => by
      simp only [Pi.zero_apply]; positivity)
  have h3 : ∫ u : ℝ, 8 * (1 + u ^ 2)⁻¹ = 8 * Real.pi := by
    rw [integral_const_mul, integral_univ_inv_one_add_sq]
  linarith

/-! ### The asymptotic `B(S) ∼ (2√π/S) e^{1/(4S²)}` (Proposition N, first sentence) -/

lemma asymB_I_pos (S : ℝ) (hS : 0 < S) : 0 < asymB_I S :=
  mul_pos (div_pos (by positivity) hS) (Real.exp_pos _)

lemma asymB_one_le_SI (S : ℝ) (hS : 0 < S) : 1 ≤ S * asymB_I S := by
  have hS0 : S ≠ 0 := hS.ne'
  have e : S * asymB_I S = 2 * Real.sqrt Real.pi * Real.exp (1 / (4 * S ^ 2)) := by
    unfold asymB_I; field_simp
  rw [e]
  have hsp : 1 ≤ Real.sqrt Real.pi := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
  have he : 1 ≤ Real.exp (1 / (4 * S ^ 2)) := Real.one_le_exp (by positivity)
  nlinarith

/-- Two-sided form of the prime number theorem used below. -/
lemma asymB_psi_two_sided (hP : PrimeNumberTheorem) (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ x₀ : ℝ, 1 ≤ x₀ ∧ ∀ t, 0 ≤ t → (1 - ε) * (t - x₀) ≤ Chebyshev.psi t ∧
      Chebyshev.psi t ≤ Chebyshev.psi x₀ + (1 + ε) * t := by
  have h := hP.psi_asymp.eventually (Ioo_mem_nhds (show 1 - ε < 1 by linarith)
    (show (1 : ℝ) < 1 + ε by linarith))
  obtain ⟨x₁, hx₁⟩ := eventually_atTop.mp h
  refine ⟨max x₁ 1, le_max_right _ _, fun t ht => ?_⟩
  have hx0 : 1 ≤ max x₁ 1 := le_max_right _ _
  by_cases htx : t ≤ max x₁ 1
  · constructor
    · have := Chebyshev.psi_nonneg t
      nlinarith
    · have := Chebyshev.psi_mono htx
      nlinarith
  · have htx' : max x₁ 1 < t := not_le.mp htx
    have hxt : x₁ ≤ t := le_trans (le_max_left _ _) htx'.le
    have htpos : 0 < t := by linarith
    obtain ⟨h1, h2⟩ := hx₁ t hxt
    rw [lt_div_iff₀ htpos] at h1
    rw [div_lt_iff₀ htpos] at h2
    constructor
    · nlinarith
    · nlinarith [Chebyshev.psi_nonneg (max x₁ 1)]

/-- Explicit two-sided bound: `(1 − ε)(I(S) − K₁) ≤ B(S) ≤ K₂ + (1 + ε)(1 + I(S))` for all `S > 0`. -/
lemma asymB_bounds (hP : PrimeNumberTheorem) (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ K₁ K₂ : ℝ, 0 ≤ K₁ ∧ 0 ≤ K₂ ∧ ∀ S, 0 < S →
      (1 - ε) * (asymB_I S - K₁) ≤ primeB S ∧ primeB S ≤ K₂ + (1 + ε) * (1 + asymB_I S) := by
  obtain ⟨x₀, hx₀, hψ⟩ := asymB_psi_two_sided hP ε hε hε1
  refine ⟨8 * Real.pi + 1 + x₀, Chebyshev.psi x₀, by positivity, Chebyshev.psi_nonneg _,
    fun S hS => ⟨?_, ?_⟩⟩
  · obtain ⟨L, hL⟩ : ∃ L : ℝ, L = 4 / S ^ 2 := ⟨_, rfl⟩
    have hL0 : 0 ≤ L := by rw [hL]; positivity
    have hb : 1 ≤ Real.exp L := Real.one_le_exp hL0
    have hlow := asymB_partial_lower S (Real.exp L) x₀ ε hb (by linarith) (by linarith)
      (fun t ht => (hψ t ht).1)
    rw [asymB_subst S _ hb, Real.log_exp] at hlow
    have hwin := asymB_window S L hS hL.symm.le
    have hS0 : S ≠ 0 := hS.ne'
    have hSL : S ^ 2 * L = 4 := by rw [hL]; field_simp
    have hbw : Real.exp L * asymB_w S (Real.exp L) ≤ 1 := by
      rw [asymB_w, Real.log_exp, ← Real.exp_add]
      calc Real.exp (L + (-L / 2 - S ^ 2 * L ^ 2 / 4)) ≤ Real.exp 0 := by
            apply Real.exp_le_exp.mpr
            have : S ^ 2 * L ^ 2 = 4 * L := by
              rw [show S ^ 2 * L ^ 2 = (S ^ 2 * L) * L by ring, hSL]
            nlinarith
        _ = 1 := Real.exp_zero
    have hsum : ∑ k ∈ Finset.Ioc 1 ⌊Real.exp L⌋₊, primeTerm S 0 k ≤ primeB S :=
      (summable_primeTerm_zero hS).sum_le_tsum _ (fun n _ => primeTerm_zero_nonneg S n)
    have hkey := mul_le_mul_of_nonneg_left
      (show asymB_I S - (8 * Real.pi + 1 + x₀)
          ≤ (∫ u in (0 : ℝ)..L, asymB_phi S u) - Real.exp L * asymB_w S (Real.exp L) - x₀ by
        linarith)
      (show 0 ≤ 1 - ε by linarith)
    linarith
  · apply Real.tsum_le_of_sum_range_le (primeTerm_zero_nonneg S)
    intro n
    have hI0 := (asymB_I_pos S hS).le
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [Finset.range_zero, Finset.sum_empty]
      have := Chebyshev.psi_nonneg x₀
      nlinarith
    have h1 : ∑ i ∈ Finset.range n, primeTerm S 0 i ≤ ∑ i ∈ Finset.Icc 0 n, primeTerm S 0 i :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => by simp at hi ⊢; omega)
        (fun i _ _ => primeTerm_zero_nonneg S i)
    have h2 : ∑ i ∈ Finset.Ioc 1 n, primeTerm S 0 i = ∑ i ∈ Finset.Icc 0 n, primeTerm S 0 i := by
      apply Finset.sum_subset (fun i hi => by simp at hi ⊢; omega)
      intro i hi hi'
      have : i ≤ 1 := by simp at hi hi'; omega
      interval_cases i <;> simp [primeTerm]
    have hb : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hup := asymB_partial_upper S n (Chebyshev.psi x₀) ε hb (by linarith)
      (Chebyshev.psi_nonneg _) (fun t ht => (hψ t ht).2)
    rw [Nat.floor_natCast] at hup
    have hint : ∫ t in (1 : ℝ)..n, asymB_w S t ≤ asymB_I S := by
      rw [asymB_subst S n hb, intervalIntegral.integral_of_le (Real.log_nonneg hb),
        ← asymB_phi_integral S hS]
      exact setIntegral_le_integral (asymB_phi_integrable S hS)
        (Eventually.of_forall fun u => by simp only [Pi.zero_apply, asymB_phi]; positivity)
    have := mul_le_mul_of_nonneg_left hint (show 0 ≤ 1 + ε by linarith)
    linarith

/-- **Proposition N, the asymptotic of `B(S)`** (under the prime number theorem):
`B(S) = (2√π/S) e^{1/(4S²)} (1 + o(1))` as `S → 0⁺`. -/
theorem asymB_tendsto (hP : PrimeNumberTheorem) :
    Tendsto (fun S => primeB S / asymB_I S) (𝓝[>] 0) (𝓝 1) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro δ hδ
  have hε0 : 0 < min (δ / 2) (1 / 2) := lt_min (by linarith) (by norm_num)
  have hε1 : min (δ / 2) (1 / 2) < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hεδ : min (δ / 2) (1 / 2) ≤ δ / 2 := min_le_left _ _
  obtain ⟨K₁, K₂, hK₁, hK₂, hK⟩ := asymB_bounds hP _ hε0 hε1
  have hKpos : 0 < K₁ + K₂ + 2 := by linarith
  refine ⟨δ / (2 * (K₁ + K₂ + 2)), by positivity, fun {S} hS hdist => ?_⟩
  have hS0 : 0 < S := hS
  rw [Real.dist_eq, sub_zero, abs_of_pos hS0, lt_div_iff₀ (by positivity)] at hdist
  obtain ⟨hlo, hhi⟩ := hK S hS0
  have hIpos := asymB_I_pos S hS0
  have hSI := asymB_one_le_SI S hS0
  have hbig : K₁ + K₂ + 2 < δ / 2 * asymB_I S := by
    have h1 : (K₁ + K₂ + 2) * S < δ / 2 * asymB_I S * S := by
      have := mul_le_mul_of_nonneg_left hSI (show 0 ≤ δ / 2 by linarith)
      nlinarith
    exact lt_of_mul_lt_mul_right h1 hS0.le
  rw [Real.dist_eq, abs_sub_lt_iff]
  constructor
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hIpos]
    nlinarith
  · rw [sub_lt_comm, lt_div_iff₀ hIpos]
    have : (1 - min (δ / 2) (1 / 2)) * K₁ ≤ K₁ := by nlinarith
    nlinarith

/-! ### The index `S₀(c) ∼ 1/(2√(log log c))` (Proposition N with Theorem W) -/

/-- The bound of Theorem W:
`(S/2√π)[log((c − κS)/2π) − 2B(S) − 2/(c − κS) − ε_κ(S, c)] − 2e^{(1/4 − c²)/S²}`. -/
def asymB_bracket (κ S c : ℝ) : ℝ :=
  S / (2 * Real.sqrt Real.pi) * (Real.log ((c - κ * S) / (2 * Real.pi)) - 2 * primeB S
    - 2 / (c - κ * S) - epsK κ S c) - 2 * Real.exp ((1 / 4 - c ^ 2) / S ^ 2)

/-- The index of Theorem W at the centre `c`, small-width branch: the infimum of the `S₀ > 0`
such that the bound is positive on all of `[S₀, 1]`. -/
def asymB_S0 (κ c : ℝ) : ℝ :=
  sInf {S : ℝ | 0 < S ∧ ∀ S' ∈ Set.Icc S 1, 0 < asymB_bracket κ S' c}

lemma asymB_primeB_anti {S₁ S₂ : ℝ} (h1 : 0 < S₁) (h12 : S₁ ≤ S₂) : primeB S₂ ≤ primeB S₁ := by
  have h2 : 0 < S₂ := lt_of_lt_of_le h1 h12
  refine hasSum_le (fun n => ?_) (summable_primeTerm_zero h2).hasSum
    (summable_primeTerm_zero h1).hasSum
  rw [primeTerm_zero_eq, primeTerm_zero_eq]
  apply mul_le_mul_of_nonneg_left _
    (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _))
  apply Real.exp_le_exp.mpr
  have : S₁ ^ 2 ≤ S₂ ^ 2 := pow_le_pow_left₀ h1.le h12 2
  have := mul_le_mul_of_nonneg_right this (sq_nonneg (Real.log n))
  linarith

lemma asymB_epsK_nonneg {κ S c : ℝ} (hκ : 0 ≤ κ) (hS : 0 ≤ S) (hc : 0 ≤ c) :
    0 ≤ epsK κ S c := by
  unfold epsK
  have h1 := erfcB_nonneg κ
  have h2 := binet_aPsi_nonneg
  have h3 : 0 ≤ Real.log (2 + c + κ * S) := Real.log_nonneg (by nlinarith)
  have h4 : 0 ≤ S * Real.exp (-κ ^ 2) / Real.sqrt Real.pi :=
    div_nonneg (mul_nonneg hS (Real.exp_pos _).le) (Real.sqrt_nonneg _)
  have h5 : 0 ≤ aPsi + 3 + 2 * Real.log (2 + c + κ * S) := by linarith
  have := mul_nonneg h1 h5
  linarith

lemma asymB_epsK_mono {κ S c : ℝ} (hκ : 0 ≤ κ) (hS0 : 0 ≤ S) (hS : S ≤ 1) (hc : 0 ≤ c) :
    epsK κ S c ≤ epsK κ 1 c := by
  unfold epsK
  have h1 := erfcB_nonneg κ
  have hlog : Real.log (2 + c + κ * S) ≤ Real.log (2 + c + κ * 1) :=
    Real.log_le_log (by nlinarith) (by nlinarith)
  have h2 := mul_le_mul_of_nonneg_left hlog h1
  have h3 : S * Real.exp (-κ ^ 2) / Real.sqrt Real.pi ≤ 1 * Real.exp (-κ ^ 2) / Real.sqrt Real.pi :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hS (Real.exp_pos _).le)
      (Real.sqrt_nonneg _)
  nlinarith

lemma asymB_erfcB_lt_half {κ : ℝ} (hκ : 1 ≤ κ) : erfcB κ < 1 / 2 := by
  have hint1 : IntegrableOn (fun t : ℝ => Real.exp (-t ^ 2)) (Set.Ioi κ) := by
    have := (integrable_exp_neg_mul_sq (b := 1) one_pos).integrableOn (s := Set.Ioi κ)
    simpa using this
  have hint2 : IntegrableOn (fun t : ℝ => t * Real.exp (-t ^ 2)) (Set.Ioi κ) := by
    have := (integrable_mul_exp_neg_mul_sq (b := 1) one_pos).integrableOn (s := Set.Ioi κ)
    simpa using this
  have hmono : ∫ t in Set.Ioi κ, Real.exp (-t ^ 2) ≤ ∫ t in Set.Ioi κ, t * Real.exp (-t ^ 2) :=
    setIntegral_mono_on hint1 hint2 measurableSet_Ioi (fun t ht => by
      have : 1 ≤ t := hκ.trans (le_of_lt ht)
      have := Real.exp_pos (-t ^ 2)
      nlinarith)
  rw [integral_Ioi_mul_exp_neg_sq] at hmono
  have hsp : 1 ≤ Real.sqrt Real.pi := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
  have he : Real.exp (-κ ^ 2) < 1 / 2 := by
    have h1 : Real.exp (-κ ^ 2) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by nlinarith)
    have h2 : Real.exp (-1) < 1 / 2 := by
      have h3 := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
      norm_num
      linarith
    linarith
  unfold erfcB
  calc 2 / Real.sqrt Real.pi * ∫ t in Set.Ioi κ, Real.exp (-t ^ 2)
      ≤ 2 / Real.sqrt Real.pi * (Real.exp (-κ ^ 2) / 2) := by gcongr
    _ = Real.exp (-κ ^ 2) / Real.sqrt Real.pi := by field_simp
    _ ≤ Real.exp (-κ ^ 2) := div_le_self (Real.exp_pos _).le hsp
    _ < 1 / 2 := he

lemma asymB_B_le_two_I (hP : PrimeNumberTheorem) :
    ∃ δ₀ > 0, ∀ S, 0 < S → S < δ₀ → primeB S ≤ 2 * asymB_I S := by
  obtain ⟨δ₀, hδ₀, h⟩ := Metric.tendsto_nhdsWithin_nhds.mp (asymB_tendsto hP) 1 one_pos
  refine ⟨δ₀, hδ₀, fun S hS hSδ => ?_⟩
  have hd := h (show S ∈ Set.Ioi (0 : ℝ) from hS)
    (by rw [Real.dist_eq, sub_zero, abs_of_pos hS]; exact hSδ)
  rw [Real.dist_eq, abs_lt] at hd
  have hI := asymB_I_pos S hS
  have : primeB S / asymB_I S < 2 := by linarith [hd.2]
  rw [div_lt_iff₀ hI] at this
  linarith

lemma asymB_I_at (ℓ ε : ℝ) (hℓ : 0 < ℓ) (hε : 0 < ε) :
    asymB_I ((1 + ε) / (2 * Real.sqrt ℓ))
      = 4 * Real.sqrt Real.pi * Real.sqrt ℓ / (1 + ε) * Real.exp (ℓ / (1 + ε) ^ 2) := by
  have hsl : 0 < Real.sqrt ℓ := Real.sqrt_pos.mpr hℓ
  have hsl0 : Real.sqrt ℓ ≠ 0 := hsl.ne'
  have hε0 : 1 + ε ≠ 0 := by linarith
  have hℓ0 : ℓ ≠ 0 := hℓ.ne'
  have hsq : ((1 + ε) / (2 * Real.sqrt ℓ)) ^ 2 = (1 + ε) ^ 2 / (4 * ℓ) := by
    rw [div_pow, mul_pow, Real.sq_sqrt hℓ.le]; ring
  unfold asymB_I
  rw [hsq]
  have e1 : 2 * Real.sqrt Real.pi / ((1 + ε) / (2 * Real.sqrt ℓ))
      = 4 * Real.sqrt Real.pi * Real.sqrt ℓ / (1 + ε) := by
    field_simp; ring
  have e2 : 1 / (4 * ((1 + ε) ^ 2 / (4 * ℓ))) = ℓ / (1 + ε) ^ 2 := by
    field_simp
  rw [e1, e2]

set_option maxHeartbeats 1600000 in
/-- **The index is at most `(1 + ε)/(2√(log log c))`** (prime number theorem): for `c` large,
the bound of Theorem W is positive on the whole range `[(1 + ε)/(2√(log log c)), 1]`. -/
theorem asymB_upper (hP : PrimeNumberTheorem) {κ : ℝ} (hκ : 1 ≤ κ) (ε : ℝ) (hε : 0 < ε) :
    ∃ c₀ : ℝ, ∀ c, c₀ ≤ c →
      0 < (1 + ε) / (2 * Real.sqrt (Real.log (Real.log c))) ∧
      (1 + ε) / (2 * Real.sqrt (Real.log (Real.log c))) ≤ 1 ∧
      ∀ S ∈ Set.Icc ((1 + ε) / (2 * Real.sqrt (Real.log (Real.log c)))) 1,
        0 < asymB_bracket κ S c := by
  obtain ⟨δ₀, hδ₀, hB2⟩ := asymB_B_le_two_I hP
  have he₀ : erfcB κ < 1 / 2 := asymB_erfcB_lt_half hκ
  have he₀0 : 0 ≤ erfcB κ := erfcB_nonneg κ
  have hη : 0 < 1 - 2 * erfcB κ := by linarith
  have hsqπ : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hr1 : 1 / (1 + ε) ^ 2 < 1 := by
    rw [div_lt_one (by positivity)]; nlinarith
  have hθ : 0 < 1 - 1 / (1 + ε) ^ 2 := by linarith
  obtain ⟨Y₁, hY₁⟩ := eventually_atTop.mp ((isLittleO_log_rpow_atTop hθ).bound
    (show 0 < (1 - 2 * erfcB κ) / (64 * Real.sqrt Real.pi) by positivity))
  obtain ⟨ℓ₀, hℓ₀_def⟩ : ∃ ℓ₀ : ℝ, ℓ₀ = 1 + (1 + ε) ^ 2 + ((1 + ε) / (2 * δ₀)) ^ 2 := ⟨_, rfl⟩
  obtain ⟨C₀, hC₀_def⟩ : ∃ C₀ : ℝ, C₀ = Real.log 2 + Real.log (2 * Real.pi) + 1
      + erfcB κ * (aPsi + 3) + 2 * erfcB κ * Real.log 2
      + Real.exp (-κ ^ 2) / Real.sqrt Real.pi := ⟨_, rfl⟩
  refine ⟨max (max (Real.exp (max (max Y₁ (Real.exp ℓ₀)) (4 * C₀ / (1 - 2 * erfcB κ))))
    (2 * κ + 2)) (16 * Real.sqrt Real.pi / (1 - 2 * erfcB κ) + 2), fun c hc => ?_⟩
  have hc1 : Real.exp (max (max Y₁ (Real.exp ℓ₀)) (4 * C₀ / (1 - 2 * erfcB κ))) ≤ c :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc
  have hc2 : 2 * κ + 2 ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have hc3 : 16 * Real.sqrt Real.pi / (1 - 2 * erfcB κ) + 2 ≤ c := le_trans (le_max_right _ _) hc
  have hc0 : 0 < c := by linarith
  obtain ⟨y, hy⟩ : ∃ y, y = Real.log c := ⟨_, rfl⟩
  have hyY : max (max Y₁ (Real.exp ℓ₀)) (4 * C₀ / (1 - 2 * erfcB κ)) ≤ y := by
    rw [hy, Real.le_log_iff_exp_le hc0]; exact hc1
  have hy1 : Y₁ ≤ y := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hyY
  have hyℓ : Real.exp ℓ₀ ≤ y := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hyY
  have hyC : 4 * C₀ / (1 - 2 * erfcB κ) ≤ y := le_trans (le_max_right _ _) hyY
  have hy0 : 0 < y := lt_of_lt_of_le (Real.exp_pos _) hyℓ
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = Real.log y := ⟨_, rfl⟩
  rw [← hy, ← hℓ]
  have hℓℓ₀ : ℓ₀ ≤ ℓ := by rw [hℓ, Real.le_log_iff_exp_le hy0]; exact hyℓ
  have hℓ₀1 : 1 + (1 + ε) ^ 2 ≤ ℓ₀ := by rw [hℓ₀_def]; linarith [sq_nonneg ((1 + ε) / (2 * δ₀))]
  have hℓ1 : 1 ≤ ℓ := by linarith [sq_nonneg (1 + ε)]
  have hℓ0 : 0 < ℓ := by linarith
  have hsl : 0 < Real.sqrt ℓ := Real.sqrt_pos.mpr hℓ0
  have h2sl : 0 < 2 * Real.sqrt ℓ := by linarith
  have hsl_le : Real.sqrt ℓ ≤ ℓ := by
    have h := Real.sqrt_le_sqrt (show ℓ ≤ ℓ ^ 2 by nlinarith)
    rwa [Real.sqrt_sq hℓ0.le] at h
  have hℓy : ℓ ≤ y := by have := Real.log_le_sub_one_of_pos hy0; rw [hℓ]; linarith
  have hlogy0 : 0 ≤ Real.log y := by rw [← hℓ]; linarith
  have hsl_big : 1 + ε ≤ Real.sqrt ℓ := by
    rw [show 1 + ε = Real.sqrt ((1 + ε) ^ 2) from (Real.sqrt_sq (by linarith)).symm]
    exact Real.sqrt_le_sqrt (by linarith)
  have hS₁0 : 0 < (1 + ε) / (2 * Real.sqrt ℓ) := div_pos (by linarith) h2sl
  have hS₁1 : (1 + ε) / (2 * Real.sqrt ℓ) ≤ 1 := by
    rw [div_le_one h2sl]; linarith
  have hS₁δ : (1 + ε) / (2 * Real.sqrt ℓ) < δ₀ := by
    have hq0 : 0 ≤ (1 + ε) / (2 * δ₀) := div_nonneg (by linarith) (by linarith)
    have h1 : (1 + ε) / (2 * δ₀) < Real.sqrt ℓ := by
      rw [show (1 + ε) / (2 * δ₀) = Real.sqrt (((1 + ε) / (2 * δ₀)) ^ 2) from
        (Real.sqrt_sq hq0).symm]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith [sq_nonneg (1 + ε)])
    rw [div_lt_iff₀ (by linarith)] at h1
    rw [div_lt_iff₀ h2sl]
    linarith
  -- the prime constant at the threshold is `o(log c)`
  have hBS₁ := hB2 _ hS₁0 hS₁δ
  have hI := asymB_I_at ℓ ε hℓ0 hε
  have hexp : Real.exp (ℓ / (1 + ε) ^ 2) = y ^ (1 / (1 + ε) ^ 2) := by
    rw [Real.rpow_def_of_pos hy0, ← hℓ]; congr 1; ring
  have hlog : Real.log y ≤ (1 - 2 * erfcB κ) / (64 * Real.sqrt Real.pi)
      * y ^ (1 - 1 / (1 + ε) ^ 2) := by
    have := hY₁ y hy1
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlogy0,
      abs_of_nonneg (Real.rpow_nonneg hy0.le _)] at this
  have hyry : y ^ (1 - 1 / (1 + ε) ^ 2) * y ^ (1 / (1 + ε) ^ 2) = y := by
    rw [← Real.rpow_add hy0, show 1 - 1 / (1 + ε) ^ 2 + 1 / (1 + ε) ^ 2 = 1 by ring,
      Real.rpow_one]
  have hyr : 0 ≤ y ^ (1 / (1 + ε) ^ 2) := Real.rpow_nonneg hy0.le _
  have h4I : 4 * asymB_I ((1 + ε) / (2 * Real.sqrt ℓ)) ≤ (1 - 2 * erfcB κ) * y / 4 := by
    rw [hI, hexp]
    have h1 : 4 * Real.sqrt Real.pi * Real.sqrt ℓ / (1 + ε) ≤ 4 * Real.sqrt Real.pi * Real.sqrt ℓ :=
      div_le_self (by positivity) (by linarith)
    have h2 : Real.sqrt ℓ * y ^ (1 / (1 + ε) ^ 2)
        ≤ (1 - 2 * erfcB κ) / (64 * Real.sqrt Real.pi) * y := by
      calc Real.sqrt ℓ * y ^ (1 / (1 + ε) ^ 2) ≤ ℓ * y ^ (1 / (1 + ε) ^ 2) :=
            mul_le_mul_of_nonneg_right hsl_le hyr
        _ ≤ ((1 - 2 * erfcB κ) / (64 * Real.sqrt Real.pi) * y ^ (1 - 1 / (1 + ε) ^ 2))
              * y ^ (1 / (1 + ε) ^ 2) := by
            rw [hℓ]; exact mul_le_mul_of_nonneg_right hlog hyr
        _ = (1 - 2 * erfcB κ) / (64 * Real.sqrt Real.pi) * y := by rw [mul_assoc, hyry]
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 16 * Real.sqrt Real.pi by positivity)
    have h4 : 16 * Real.sqrt Real.pi * ((1 - 2 * erfcB κ) / (64 * Real.sqrt Real.pi) * y)
        = (1 - 2 * erfcB κ) * y / 4 := by
      field_simp; ring
    have h5 := mul_le_mul_of_nonneg_right h1 hyr
    linarith
  have hCy : C₀ ≤ (1 - 2 * erfcB κ) * y / 4 := by
    rw [div_le_iff₀ hη] at hyC; linarith
  refine ⟨hS₁0, hS₁1, fun S hS => ?_⟩
  obtain ⟨hS1, hS2⟩ := hS
  have hS0 : 0 < S := lt_of_lt_of_le hS₁0 hS1
  unfold asymB_bracket
  have hκS : κ * S ≤ κ := mul_le_of_le_one_right (by linarith) hS2
  have hcκS0 : 0 < c - κ * S := by linarith
  have hlog1 : y - Real.log 2 - Real.log (2 * Real.pi)
      ≤ Real.log ((c - κ * S) / (2 * Real.pi)) := by
    rw [Real.log_div hcκS0.ne' (by positivity)]
    have h1 : Real.log (c / 2) ≤ Real.log (c - κ * S) :=
      Real.log_le_log (by positivity) (by linarith)
    rw [Real.log_div hc0.ne' two_ne_zero, ← hy] at h1
    linarith
  have hB' : primeB S ≤ primeB ((1 + ε) / (2 * Real.sqrt ℓ)) := asymB_primeB_anti hS₁0 hS1
  have hinv : 2 / (c - κ * S) ≤ 1 := by rw [div_le_one hcκS0]; linarith
  have heps : epsK κ S c ≤ erfcB κ * (aPsi + 3) + 2 * erfcB κ * Real.log 2 + 2 * erfcB κ * y
      + Real.exp (-κ ^ 2) / Real.sqrt Real.pi := by
    have h1 := asymB_epsK_mono (κ := κ) (S := S) (c := c) (by linarith) hS0.le hS2 hc0.le
    have h2 : Real.log (2 + c + κ * 1) ≤ Real.log 2 + y := by
      rw [hy, ← Real.log_mul two_ne_zero hc0.ne']
      exact Real.log_le_log (by linarith) (by linarith)
    have h1' : epsK κ 1 c = erfcB κ * (aPsi + 3 + 2 * Real.log (2 + c + κ * 1))
        + 1 * Real.exp (-κ ^ 2) / Real.sqrt Real.pi := rfl
    have h3 := mul_le_mul_of_nonneg_left h2 he₀0
    have h4 : 1 * Real.exp (-κ ^ 2) / Real.sqrt Real.pi = Real.exp (-κ ^ 2) / Real.sqrt Real.pi := by
      ring
    linarith
  have hX : (1 - 2 * erfcB κ) * y / 2 ≤ Real.log ((c - κ * S) / (2 * Real.pi)) - 2 * primeB S
      - 2 / (c - κ * S) - epsK κ S c := by
    rw [hC₀_def] at hCy
    linarith
  have hS₁y : 1 / 2 ≤ (1 + ε) / (2 * Real.sqrt ℓ) * y := by
    rw [div_mul_eq_mul_div, le_div_iff₀ h2sl]
    linarith [mul_pos hε hy0]
  have hηy : 0 ≤ (1 - 2 * erfcB κ) * y / 2 := by positivity
  have hSX : (1 - 2 * erfcB κ) / 4 ≤ S * (Real.log ((c - κ * S) / (2 * Real.pi)) - 2 * primeB S
      - 2 / (c - κ * S) - epsK κ S c) := by
    have h1 := mul_le_mul hS1 hX hηy hS0.le
    have h3 := mul_le_mul_of_nonneg_left hS₁y (show 0 ≤ (1 - 2 * erfcB κ) / 2 by linarith)
    linarith
  have h2π : 0 < 2 * Real.sqrt Real.pi := by linarith
  have hmain : (1 - 2 * erfcB κ) / 4 / (2 * Real.sqrt Real.pi)
      ≤ S / (2 * Real.sqrt Real.pi) * (Real.log ((c - κ * S) / (2 * Real.pi)) - 2 * primeB S
        - 2 / (c - κ * S) - epsK κ S c) := by
    rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hSX h2π.le
  have hpole : 2 * Real.exp ((1 / 4 - c ^ 2) / S ^ 2) ≤ 2 / c := by
    have hS2' : S ^ 2 ≤ 1 := by nlinarith
    have h1 : (1 / 4 - c ^ 2) / S ^ 2 ≤ 1 / 4 - c ^ 2 := by
      rw [div_le_iff₀ (pow_pos hS0 2)]
      linarith [mul_le_mul_of_nonneg_left hS2' (show 0 ≤ c ^ 2 - 1 / 4 by nlinarith)]
    have hcc : c ≤ c ^ 2 - 1 / 4 := by nlinarith
    have h2 : Real.exp ((1 / 4 - c ^ 2) / S ^ 2) ≤ Real.exp (-c) :=
      Real.exp_le_exp.mpr (by linarith)
    have h3 : Real.exp (-c) ≤ 1 / c := by
      rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos c) hc0]
      linarith [Real.add_one_le_exp c]
    have : 2 / c = 2 * (1 / c) := by ring
    linarith
  have hc4 : 16 * Real.sqrt Real.pi < (1 - 2 * erfcB κ) * c := by
    have : 16 * Real.sqrt Real.pi / (1 - 2 * erfcB κ) < c := by linarith
    rw [div_lt_iff₀ hη] at this
    linarith
  have hlt : 2 / c < (1 - 2 * erfcB κ) / 4 / (2 * Real.sqrt Real.pi) := by
    rw [lt_div_iff₀ h2π, div_mul_eq_mul_div, div_lt_iff₀ hc0]
    linarith
  linarith

end AsymB

end Final3

end Topimatic
