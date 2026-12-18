/- Principal attachment: T4; location: Proof.
Used by the 33 anchors: none; support of T4, imported by its link T04_10_Link (not a proved step of the path). -/
import Proof.«1_Framework».T01_01_Foundation
import Proof.«5_The_P_cycle».«51_Barrier_for_upper_bounds».T04_01_PropositionN

/-!
# Proposition N by Dirichlet's simultaneous approximation

The second claim of Proposition N, `sup_{c ≥ H} P_S(c) = B(S)`, proved with Dirichlet's box principle
instead of Kronecker's theorem.

* `close_of_same_cell`: two reals whose fractional parts fall in the same cell of width `1/N`
  have fractional parts at distance `< 1/N`.
* `dirichlet_simultaneous`: Dirichlet's simultaneous approximation (1842). For finitely many reals
  `α_j` and `N ≥ 1` there is an integer `q ≥ 1` with every `q α_j` within `1/N` of an integer.
  No independence assumption.
* `dirichlet_large`: the same with a real multiplier `t ≥ H`, for any `H`.
* `primeSum_sup_dirichlet`: `sup_{c ≥ H} P_S(c) = B(S)`, with no hypothesis. Applied to the
  `log n / 2π`, `n < N`, at once: primes and prime powers alike, without `log_primes_indep`.
* `primeB_le_of_uniform_bound_dirichlet`, `propN_dirichlet`: Proposition N under
  `PrimeNumberTheorem` alone, without `KroneckerTheorem`.

A module of the `Proof` library. No `sorry`, no `axiom`.
-/

open Topimatic

namespace Topimatic.DirichletN

/-- Two reals whose fractional parts lie in the same cell `[k/N, (k+1)/N)` have fractional parts
at distance `< 1/N`. -/
lemma close_of_same_cell {x y : ℝ} {N : ℕ} (hN : 0 < N)
    (h : ⌊(N : ℝ) * Int.fract x⌋₊ = ⌊(N : ℝ) * Int.fract y⌋₊) :
    |Int.fract x - Int.fract y| < 1 / N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hu : 0 ≤ (N : ℝ) * Int.fract x := mul_nonneg hN'.le (Int.fract_nonneg x)
  have hv : 0 ≤ (N : ℝ) * Int.fract y := mul_nonneg hN'.le (Int.fract_nonneg y)
  have h1 := Nat.floor_le hu
  have h2 := Nat.lt_floor_add_one ((N : ℝ) * Int.fract x)
  have h3 := Nat.floor_le hv
  have h4 := Nat.lt_floor_add_one ((N : ℝ) * Int.fract y)
  rw [h] at h1 h2
  have hlt : |(N : ℝ) * Int.fract x - N * Int.fract y| < 1 := by
    rw [abs_lt]; constructor <;> linarith
  rw [← mul_sub, abs_mul, abs_of_pos hN'] at hlt
  rw [lt_div_iff₀ hN', mul_comm]
  exact hlt

/-- **Dirichlet's simultaneous approximation** (Dirichlet 1842), by the box principle: for finitely
many reals `α_j` and `N ≥ 1`, some integer `q ≥ 1` puts every `q α_j` within `1/N` of an integer. -/
theorem dirichlet_simultaneous {κ : Type*} [Fintype κ] (α : κ → ℝ) (N : ℕ) (hN : 0 < N) :
    ∃ q : ℕ, 0 < q ∧ ∀ j, ∃ z : ℤ, |(q : ℝ) * α j - z| < 1 / N := by
  classical
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hcell : ∀ (m : ℕ) (j : κ), ⌊(N : ℝ) * Int.fract ((m : ℝ) * α j)⌋₊ < N := by
    intro m j
    rw [Nat.floor_lt (mul_nonneg hN'.le (Int.fract_nonneg _))]
    calc (N : ℝ) * Int.fract ((m : ℝ) * α j) < N * 1 :=
          mul_lt_mul_of_pos_left (Int.fract_lt_one _) hN'
      _ = N := mul_one _
  let box : Fin (N ^ Fintype.card κ + 1) → (κ → Fin N) := fun m j => ⟨_, hcell m.val j⟩
  have hcard : Fintype.card (κ → Fin N) < Fintype.card (Fin (N ^ Fintype.card κ + 1)) := by
    simp 
  obtain ⟨a, b, hab, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt box hcard
  have hsame : ∀ j, ⌊(N : ℝ) * Int.fract (((a.val : ℕ) : ℝ) * α j)⌋₊
      = ⌊(N : ℝ) * Int.fract (((b.val : ℕ) : ℝ) * α j)⌋₊ := fun j =>
    congrArg (fun f : κ → Fin N => ((f j : Fin N) : ℕ)) heq
  have key : ∀ m₁ m₂ : ℕ, m₁ < m₂ →
      (∀ j, ⌊(N : ℝ) * Int.fract ((m₁ : ℝ) * α j)⌋₊
        = ⌊(N : ℝ) * Int.fract ((m₂ : ℝ) * α j)⌋₊) →
      ∃ q : ℕ, 0 < q ∧ ∀ j, ∃ z : ℤ, |(q : ℝ) * α j - z| < 1 / N := by
    intro m₁ m₂ hlt hs
    refine ⟨m₂ - m₁, Nat.sub_pos_of_lt hlt, fun j => ⟨⌊(m₂ : ℝ) * α j⌋ - ⌊(m₁ : ℝ) * α j⌋, ?_⟩⟩
    have hc := close_of_same_cell hN (hs j)
    have e : ((m₂ - m₁ : ℕ) : ℝ) * α j - ((⌊(m₂ : ℝ) * α j⌋ - ⌊(m₁ : ℝ) * α j⌋ : ℤ) : ℝ)
        = Int.fract ((m₂ : ℝ) * α j) - Int.fract ((m₁ : ℝ) * α j) := by
      rw [Nat.cast_sub hlt.le, Int.cast_sub, ← Int.self_sub_floor, ← Int.self_sub_floor]; ring
    rw [e, abs_sub_comm]
    exact hc
  have hab' : a.val ≠ b.val := fun h' => hab (Fin.ext h')
  rcases hab'.lt_or_gt with h | h
  · exact key _ _ h hsame
  · exact key _ _ h (fun j => (hsame j).symm)

/-- Dirichlet with a large multiplier: for every `H` and `η > 0` there is `t ≥ H` with every
`t α_j` within `η` of an integer. Apply `dirichlet_simultaneous` to the `M α_j`, `M = ⌈H⌉₊`. -/
theorem dirichlet_large {κ : Type*} [Fintype κ] (α : κ → ℝ) (H : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ t : ℝ, H ≤ t ∧ ∀ j, ∃ z : ℤ, |t * α j - z| < η := by
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hη
  obtain ⟨q, hq, hz⟩ :=
    dirichlet_simultaneous (fun j => ((⌈H⌉₊ : ℕ) : ℝ) * α j) (N + 1) N.succ_pos
  refine ⟨(q : ℝ) * ((⌈H⌉₊ : ℕ) : ℝ), ?_, fun j => ?_⟩
  · have hq1 : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr hq
    calc H ≤ ((⌈H⌉₊ : ℕ) : ℝ) := Nat.le_ceil H
      _ = 1 * ((⌈H⌉₊ : ℕ) : ℝ) := (one_mul _).symm
      _ ≤ (q : ℝ) * ((⌈H⌉₊ : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hq1 (Nat.cast_nonneg _)
  · obtain ⟨z, hz⟩ := hz j
    refine ⟨z, ?_⟩
    have hz' : |(q : ℝ) * (((⌈H⌉₊ : ℕ) : ℝ) * α j) - z| < 1 / ((N + 1 : ℕ) : ℝ) := hz
    have e : (q : ℝ) * ((⌈H⌉₊ : ℕ) : ℝ) * α j = q * (((⌈H⌉₊ : ℕ) : ℝ) * α j) := by ring
    have e' : (1 : ℝ) / ((N + 1 : ℕ) : ℝ) = 1 / ((N : ℝ) + 1) := by norm_num
    rw [e]
    linarith

/-- **Proposition N, second claim, by Dirichlet**: `B(S)` is approached from below. For every `H` and
`ε > 0` there is a centre `c ≥ H` where the prime sum exceeds `B(S) − ε`. No hypothesis: one
application of Dirichlet to all the `log n / 2π`, `n < N`, primes and prime powers together. -/
theorem primeSum_sup_dirichlet {S : ℝ} (hS : 0 < S) (H ε : ℝ) (hε : 0 < ε) :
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
  have hπ := Real.pi_pos
  have h2π : (2 * Real.pi) ≠ 0 := by positivity
  -- Dirichlet, once, on all the lengths `log n`, `n < N`
  obtain ⟨t, htH, ht⟩ := dirichlet_large (fun n : Fin N => Real.log (n : ℕ) / (2 * Real.pi)) H
    (show 0 < δ / (2 * Real.pi) by positivity)
  refine ⟨t, htH, ?_⟩
  -- every cosine below `N` is close to 1
  have hcos : ∀ n ∈ Finset.range N, 1 - η ≤ Real.cos (t * Real.log n) := by
    intro n hn
    obtain ⟨z, hz⟩ := ht ⟨n, Finset.mem_range.mp hn⟩
    have hz' : |t * (Real.log n / (2 * Real.pi)) - z| < δ / (2 * Real.pi) := hz
    have hxa : |t * Real.log n - (z : ℝ) * (2 * Real.pi)| ≤ δ := by
      have hxe : t * Real.log n - (z : ℝ) * (2 * Real.pi)
          = (2 * Real.pi) * (t * (Real.log n / (2 * Real.pi)) - z) := by
        field_simp
      rw [hxe, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
      calc 2 * Real.pi * |t * (Real.log n / (2 * Real.pi)) - z|
          ≤ 2 * Real.pi * (δ / (2 * Real.pi)) :=
            mul_le_mul_of_nonneg_left hz'.le (by positivity)
        _ = δ := by field_simp
    rw [← Real.cos_sub_int_mul_two_pi _ z]
    have hc := Real.one_sub_sq_div_two_le_cos (x := t * Real.log n - (z : ℝ) * (2 * Real.pi))
    have hx2 : (t * Real.log n - (z : ℝ) * (2 * Real.pi)) ^ 2 ≤ δ := by
      calc (t * Real.log n - (z : ℝ) * (2 * Real.pi)) ^ 2
          = |t * Real.log n - (z : ℝ) * (2 * Real.pi)| ^ 2 := (sq_abs _).symm
        _ ≤ δ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hxa 2
        _ ≤ δ := by nlinarith [min_le_left 1 η]
    have : δ ≤ η := min_le_right _ _
    linarith
  -- the partial sum
  have hpart : ∑ n ∈ Finset.range N, a n - η * primeB S
      ≤ ∑ n ∈ Finset.range N, primeTerm S t n := by
    have hterm : ∀ n ∈ Finset.range N, a n * (1 - η) ≤ primeTerm S t n := by
      intro n hn
      rw [primeTerm_eq_mul_cos]
      exact mul_le_mul_of_nonneg_left (hcos n hn) (primeTerm_zero_nonneg S n)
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

/-- No bound of the prime sum uniform in the centre does better than `B(S)` (Dirichlet). -/
theorem primeB_le_of_uniform_bound_dirichlet {S : ℝ} (hS : 0 < S) (H β : ℝ)
    (hβ : ∀ c, H ≤ c → primeSum S c ≤ β) : primeB S ≤ β := by
  by_contra hlt
  push Not at hlt
  obtain ⟨c, hc, hP⟩ := primeSum_sup_dirichlet hS H (primeB S - β) (by linarith)
  linarith [hβ c hc]

/-- **Proposition N** under `PrimeNumberTheorem` alone, the same statement as `propN`, with
Dirichlet in place of `KroneckerTheorem`. -/
theorem propN_dirichlet (hP : PrimeNumberTheorem) (ε : ℝ) (hε : 0 < ε) :
    ∃ c₀ : ℝ, ∀ (β : ℝ → ℝ) (H : ℝ), (∀ S : ℝ, 0 < S → ∀ c, H ≤ c → primeSum S c ≤ β S) →
      ∀ c : ℝ, c₀ ≤ c → ∀ S : ℝ, 0 < S → ∀ c' E : ℝ, 0 < c' → c' ≤ c → 0 ≤ E →
        0 ≤ Real.log (c' / (2 * Real.pi)) - 2 * β S - E →
        (1 - ε) / (2 * Real.sqrt (Real.log (Real.log c))) ≤ S := by
  obtain ⟨c₀, hc₀⟩ := propN_index hP ε hε
  refine ⟨c₀, fun β H hβ c hc S hS c' E hc' hc'c hE hcrit => hc₀ c hc S hS ?_⟩
  have hBβ := primeB_le_of_uniform_bound_dirichlet hS H (β S) (hβ S hS)
  have : Real.log (c' / (2 * Real.pi)) ≤ Real.log (c / (2 * Real.pi)) :=
    Real.log_le_log (by positivity) (by gcongr)
  linarith

end Topimatic.DirichletN

