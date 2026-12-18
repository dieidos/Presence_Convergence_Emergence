/- Principal attachment: T8; location: Proof.
Used by the 33 anchors: none. Support of T8, read on the edge T8 -> T10 (from hand to hand).
The chain of hands: unit pivots, a uniform coupling `b`, the Schur recursion `p₀ = 1`,
`p_{n+1} = 1 − b²/p_n`. Every pivot is positive iff `b ≤ 1/2` (`chain_pivots_pos_iff`); below `1/2`
the margin is uniform (`chain_uniform_margin`) and the pivots tend to `(1 + √(1 − 4b²))/2`
(`chain_limit`); above, the chain breaks in a bounded number of steps (`chain_breaks`).
At the golden coupling `b = 1/φ`: the pivots `1/φ, 1/φ², 0` (`golden_chain_pivots`), period 5 on
the projective line (`golden_mobius_period_five`), the powers of `1/φ` (`golden_chain_powers`).
The price `(3 − √5)/2` is the only number of `(0, 1)` equal to the square of its complement
(`golden_perequation`, `golden_pivot_price`). The crossing is forced by the passage from the point
to the circle (`passage_crossing`, AF_25); reading it as the notch of the Hand is the author's reading.
At the critical coupling `b = 1/2`: `p_n = (n + 2)/(2(n + 1))`, never `1/2` at a finite step; the lag to
the root, `Σ (p_n − root b)`, is finite below `1/2` (`subcritical_lag_summable`) and infinite at `1/2`
(`critical_lag_not_summable`). Pure algebra, without ζ. -/
import Mathlib

noncomputable section

namespace Topimatic.ChainPivots

section ChainPivots

open Filter Topology

/-- The pivots of the chain: `p₀ = 1`, `p_{n+1} = 1 − b²/p_n`. -/
def pivot (b : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => 1 - b ^ 2 / pivot b n

/-- The larger root `r = (1 + √(1 − 4b²))/2` of `p² − p + b² = 0`. -/
def root (b : ℝ) : ℝ := (1 + Real.sqrt (1 - 4 * b ^ 2)) / 2

lemma root_facts {b : ℝ} (hb0 : 0 ≤ b) (hb : b ≤ 1 / 2) :
    1 / 2 ≤ root b ∧ root b ≤ 1 ∧ root b ^ 2 - root b + b ^ 2 = 0 := by
  have h0 : 0 ≤ 1 - 4 * b ^ 2 := by nlinarith
  have hd := Real.sq_sqrt h0
  have hd0 := Real.sqrt_nonneg (1 - 4 * b ^ 2)
  have hd1 : Real.sqrt (1 - 4 * b ^ 2) ≤ 1 := by
    rw [Real.sqrt_le_one]; nlinarith
  unfold root
  refine ⟨by linarith, by linarith, by nlinarith⟩

/-- For `0 ≤ b ≤ 1/2`, every pivot is at least `r`. -/
theorem root_le_pivot {b : ℝ} (hb0 : 0 ≤ b) (hb : b ≤ 1 / 2) (n : ℕ) : root b ≤ pivot b n := by
  obtain ⟨hr, hr1, hq⟩ := root_facts hb0 hb
  induction n with
  | zero => simpa [pivot] using hr1
  | succ n ih =>
    have hr0 : 0 < root b := by linarith
    have hp0 : 0 < pivot b n := by linarith
    have h1 : b ^ 2 / pivot b n ≤ b ^ 2 / root b :=
      div_le_div_of_nonneg_left (by positivity) hr0 ih
    have h2 : b ^ 2 / root b = 1 - root b := by
      rw [div_eq_iff hr0.ne']; nlinarith
    show root b ≤ 1 - b ^ 2 / pivot b n
    linarith

/-- **(3) The uniform margin.** For `0 ≤ b < 1/2`, every pivot is at least `r > 1/2`. -/
theorem chain_uniform_margin {b : ℝ} (hb0 : 0 ≤ b) (hb : b < 1 / 2) :
    1 / 2 < root b ∧ ∀ n, root b ≤ pivot b n := by
  refine ⟨?_, root_le_pivot hb0 hb.le⟩
  have h0 : 0 < 1 - 4 * b ^ 2 := by nlinarith
  have := Real.sqrt_pos.mpr h0
  unfold root; linarith

/-- While the pivots stay positive, each step loses at least `κ = b² − 1/4`. -/
theorem pivot_le_of_pos {b : ℝ} (hκ : 1 / 4 < b ^ 2) :
    ∀ n : ℕ, (∀ k < n, 0 < pivot b k) → pivot b n ≤ 1 - n * (b ^ 2 - 1 / 4) := by
  intro n
  induction n with
  | zero => intro _; simp [pivot]
  | succ n ih =>
    intro h
    have hp0 : 0 < pivot b n := h n (Nat.lt_succ_self n)
    have hle := ih (fun k hk => h k (Nat.lt_succ_of_lt hk))
    have hp1 : pivot b n ≤ 1 := by
      have : 0 ≤ (n : ℝ) * (b ^ 2 - 1 / 4) := mul_nonneg (Nat.cast_nonneg n) (by linarith)
      linarith
    have hstep : 1 - b ^ 2 / pivot b n ≤ pivot b n - (b ^ 2 - 1 / 4) := by
      have : 1 - pivot b n + (b ^ 2 - 1 / 4) ≤ b ^ 2 / pivot b n := by
        rw [le_div_iff₀ hp0]
        nlinarith [sq_nonneg (pivot b n - 1 / 2), mul_nonneg (by linarith : (0 : ℝ) ≤ b ^ 2 - 1 / 4)
          (by linarith : (0 : ℝ) ≤ 1 - pivot b n)]
      linarith
    show 1 - b ^ 2 / pivot b n ≤ 1 - ((n + 1 : ℕ) : ℝ) * (b ^ 2 - 1 / 4)
    push_cast
    linarith

/-- **(4) The chain breaks.** For `b² > 1/4`, with `κ = b² − 1/4`, some pivot `p_n ≤ 0` with
`n ≤ ⌊1/κ⌋₊ + 1`. -/
theorem chain_breaks {b : ℝ} (hκ : 1 / 4 < b ^ 2) :
    ∃ n : ℕ, n ≤ ⌊1 / (b ^ 2 - 1 / 4)⌋₊ + 1 ∧ pivot b n ≤ 0 := by
  set κ := b ^ 2 - 1 / 4 with hκdef
  have hκ0 : 0 < κ := by linarith
  set N := ⌊1 / κ⌋₊ + 1 with hN
  by_contra hcon
  push Not at hcon
  have hpos : ∀ k < N, 0 < pivot b k := fun k hk => hcon k hk.le
  have h1 := pivot_le_of_pos hκ N hpos
  rw [← hκdef] at h1
  have hN1 : 1 / κ < (N : ℝ) := by
    rw [hN]; push_cast; exact Nat.lt_floor_add_one _
  have hN2 : 1 < (N : ℝ) * κ := by
    rw [div_lt_iff₀ hκ0] at hN1; linarith
  have := hcon N le_rfl
  linarith

/-- **(1) Every pivot is positive iff `b ≤ 1/2`** (for `b ≥ 0`). -/
theorem chain_pivots_pos_iff {b : ℝ} (hb0 : 0 ≤ b) :
    (∀ n, 0 < pivot b n) ↔ b ≤ 1 / 2 := by
  constructor
  · intro h
    by_contra hb
    push Not at hb
    have hκ : 1 / 4 < b ^ 2 := by nlinarith
    obtain ⟨n, -, hn⟩ := chain_breaks hκ
    exact absurd (h n) (not_lt.mpr hn)
  · intro hb n
    have := root_le_pivot hb0 hb n
    have := (root_facts hb0 hb).1
    linarith

/-- **(2) The limit.** For `0 ≤ b ≤ 1/2`, `p_n → (1 + √(1 − 4b²))/2`. -/
theorem chain_limit {b : ℝ} (hb0 : 0 ≤ b) (hb : b ≤ 1 / 2) :
    Tendsto (pivot b) atTop (𝓝 (root b)) := by
  obtain ⟨hr, hr1, hq⟩ := root_facts hb0 hb
  have hlow := root_le_pivot hb0 hb
  have h0 : 0 ≤ 1 - 4 * b ^ 2 := by nlinarith
  set d := Real.sqrt (1 - 4 * b ^ 2) with hd
  have hd2 : d ^ 2 = 1 - 4 * b ^ 2 := Real.sq_sqrt h0
  have hd0 : 0 ≤ d := Real.sqrt_nonneg _
  set s := (1 - d) / 2 with hs
  have hrs : root b = (1 + d) / 2 := rfl
  have hfac : ∀ p : ℝ, p ^ 2 - p + b ^ 2 = (p - root b) * (p - s) := by
    intro p; rw [hrs, hs]; nlinarith
  have hanti : Antitone (pivot b) := by
    apply antitone_nat_of_succ_le
    intro n
    have hp := hlow n
    have hp0 : 0 < pivot b n := by linarith
    show 1 - b ^ 2 / pivot b n ≤ pivot b n
    have hnn : 0 ≤ pivot b n ^ 2 - pivot b n + b ^ 2 := by
      rw [hfac]; apply mul_nonneg <;> [linarith; (rw [hs]; linarith)]
    have : 1 - pivot b n ≤ b ^ 2 / pivot b n := by
      rw [le_div_iff₀ hp0]; nlinarith
    linarith
  have hbdd : BddBelow (Set.range (pivot b)) := ⟨root b, by rintro _ ⟨n, rfl⟩; exact hlow n⟩
  have hlim := tendsto_atTop_ciInf hanti hbdd
  set L := ⨅ n, pivot b n with hL
  have hLr : root b ≤ L := le_ciInf hlow
  have hL0 : 0 < L := by linarith
  have hshift : Tendsto (fun n => pivot b (n + 1)) atTop (𝓝 L) :=
    hlim.comp (tendsto_add_atTop_nat 1)
  have hrec : Tendsto (fun n => pivot b (n + 1)) atTop (𝓝 (1 - b ^ 2 / L)) := by
    have : (fun n => pivot b (n + 1)) = fun n => 1 - b ^ 2 / pivot b n := rfl
    rw [this]
    exact tendsto_const_nhds.sub (tendsto_const_nhds.div hlim hL0.ne')
  have hfix : L = 1 - b ^ 2 / L := tendsto_nhds_unique hshift hrec
  have hq0 : L ^ 2 - L + b ^ 2 = 0 := by
    field_simp at hfix; nlinarith
  rw [hfac] at hq0
  have hLeq : L = root b := by
    rcases mul_eq_zero.mp hq0 with h | h
    · linarith
    · have : s ≤ root b := by rw [hs, hrs]; linarith
      linarith
  rw [← hLeq]; exact hlim

end ChainPivots

section GoldenChain

open Filter Topology

/-- The principal determinants of the chain. -/
def det (b : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | n + 2 => det b (n + 1) - b ^ 2 * det b n

/-- The golden coupling `b = 1/φ = (√5 − 1)/2`. -/
def bφ : ℝ := (Real.sqrt 5 - 1) / 2

lemma s5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

lemma two_lt_s5 : 2 < Real.sqrt 5 := by
  rw [show (2 : ℝ) = Real.sqrt 4 by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

lemma s5_lt_three : Real.sqrt 5 < 3 := by
  rw [show (3 : ℝ) = Real.sqrt 9 by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

lemma bφ_sq : bφ ^ 2 = (3 - Real.sqrt 5) / 2 := by
  unfold bφ; linear_combination (1 / 4 : ℝ) * s5

lemma bφ_pos : 0 < bφ := by unfold bφ; linarith [two_lt_s5]

/-- **(1) The golden pivots.** `p₁ = 1/φ`, `p₂ = 1/φ²`, `p₃ = 0`. -/
theorem golden_chain_pivots :
    pivot bφ 1 = (Real.sqrt 5 - 1) / 2 ∧ pivot bφ 2 = (3 - Real.sqrt 5) / 2 ∧ pivot bφ 3 = 0 := by
  have h5 := s5
  have h2 := two_lt_s5
  have p1 : pivot bφ 1 = (Real.sqrt 5 - 1) / 2 := by
    show 1 - bφ ^ 2 / pivot bφ 0 = _
    simp only [pivot, div_one, bφ_sq]; ring
  have p2 : pivot bφ 2 = (3 - Real.sqrt 5) / 2 := by
    show 1 - bφ ^ 2 / pivot bφ 1 = _
    rw [p1, bφ_sq]
    have hne : (Real.sqrt 5 - 1) / 2 ≠ 0 := ne_of_gt (by linarith)
    have e : (3 - Real.sqrt 5) / 2 / ((Real.sqrt 5 - 1) / 2) = (Real.sqrt 5 - 1) / 2 := by
      rw [div_eq_iff hne]; linear_combination (-1 / 4 : ℝ) * h5
    rw [e]; ring
  have p3 : pivot bφ 3 = 0 := by
    show 1 - bφ ^ 2 / pivot bφ 2 = _
    rw [p2, bφ_sq, div_self (ne_of_gt (by linarith [s5_lt_three]))]; ring
  exact ⟨p1, p2, p3⟩

/-- In Lean `x/0 = 0`: `p₄ = 1`. -/
theorem golden_chain_p4 : pivot bφ 4 = 1 := by
  show 1 - bφ ^ 2 / pivot bφ 3 = 1
  rw [golden_chain_pivots.2.2, div_zero, sub_zero]

/-- The Möbius map `p ↦ 1 − g/p` in homogeneous coordinates. -/
def T (g : ℝ) (v : ℝ × ℝ) : ℝ × ℝ := (v.1 - g * v.2, v.1)

/-- **(2) Period five on the projective line.** If `g² − 3g + 1 = 0`, then
`T⁵ = κ · id` with `κ = −g(1 − 2g)`. -/
theorem golden_mobius_period_five {g : ℝ} (hg : g ^ 2 - 3 * g + 1 = 0) (u w : ℝ) :
    (T g)^[5] (u, w) = (-g * (1 - 2 * g) * u, -g * (1 - 2 * g) * w) := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, T]
  refine Prod.ext ?_ ?_
  · dsimp only
    linear_combination (u - g * w) * hg
  · dsimp only
    linear_combination u * hg

/-- The orbit of `1 = [1 : 1]`: `[1 : 1], [1/φ : 1], [1/φ² : 1], [0 : 1], [1 : 0] = ∞`, and back. -/
theorem golden_orbit {g : ℝ} (hg : g ^ 2 - 3 * g + 1 = 0) :
    T g (1, 1) = (1 - g, 1) ∧ (T g)^[2] (1, 1) = (g * (1 - g), 1 - g) ∧
      (T g)^[3] (1, 1) = (0, 1 - 2 * g) ∧ (T g)^[4] (1, 1) = (-g * (1 - 2 * g), 0) := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, T]
  refine ⟨Prod.ext ?_ ?_, Prod.ext ?_ ?_, Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩ <;> dsimp only <;>
    first | ring1 | linear_combination hg

/-- **(3) The sine form.** With `b = 1/(2 cos α)`, `p_n sin((n+1)α) = b sin((n+2)α)` as long as
`sin((k+1)α) ≠ 0` for `k ≤ n`. -/
theorem chain_sine_form {α : ℝ} (hc : Real.cos α ≠ 0) :
    ∀ n : ℕ, (∀ k ≤ n, Real.sin ((k + 1) * α) ≠ 0) →
      pivot (1 / (2 * Real.cos α)) n * Real.sin ((n + 1) * α)
        = 1 / (2 * Real.cos α) * Real.sin ((n + 2) * α) := by
  set b := 1 / (2 * Real.cos α) with hb
  have hb2 : b * (2 * Real.cos α) = 1 := by rw [hb]; field_simp
  -- `sin(x + α) + sin(x − α) = 2 sin x cos α`
  have trig : ∀ x : ℝ, Real.sin (x + α) + Real.sin (x - α) = 2 * Real.sin x * Real.cos α := by
    intro x; rw [Real.sin_add, Real.sin_sub]; ring
  intro n
  induction n with
  | zero =>
    intro _
    simp only [pivot, Nat.cast_zero, zero_add, one_mul]
    rw [show (2 : ℝ) * α = α + α by ring, Real.sin_add]
    linear_combination (-(Real.sin α)) * hb2
  | succ n ih =>
    intro h
    have hn := ih (fun k hk => h k (Nat.le_succ_of_le hk))
    have hs1 : Real.sin ((n + 1) * α) ≠ 0 := by
      have := h n (Nat.le_succ n); exact_mod_cast this
    have hs2 : Real.sin ((n + 2) * α) ≠ 0 := by
      have := h (n + 1) le_rfl; push_cast at this; rwa [show (n : ℝ) + 1 + 1 = n + 2 by ring] at this
    have hbne : b ≠ 0 := by intro h0; rw [h0, zero_mul] at hb2; norm_num at hb2
    have hp : pivot b n ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hn
      exact (mul_ne_zero hbne hs2) hn.symm
    show (1 - b ^ 2 / pivot b n) * Real.sin ((((n + 1 : ℕ) : ℝ) + 1) * α)
      = b * Real.sin ((((n + 1 : ℕ) : ℝ) + 2) * α)
    push_cast
    have e1 : ((n : ℝ) + 1 + 1) * α = (n + 2) * α := by ring
    have e2 : ((n : ℝ) + 1 + 2) * α = (n + 2) * α + α := by ring
    have e3 : ((n : ℝ) + 1) * α = (n + 2) * α - α := by ring
    rw [e1, e2]
    have ht := trig ((n + 2) * α)
    rw [← e3] at ht
    have key : b ^ 2 / pivot b n * Real.sin ((n + 2) * α) = b * Real.sin ((n + 1) * α) := by
      have hn' : b * Real.sin ((n + 2) * α) = pivot b n * Real.sin ((n + 1) * α) := hn.symm
      calc b ^ 2 / pivot b n * Real.sin ((n + 2) * α)
          = b * (b * Real.sin ((n + 2) * α)) / pivot b n := by ring
        _ = b * (pivot b n * Real.sin ((n + 1) * α)) / pivot b n := by rw [hn']
        _ = b * Real.sin ((n + 1) * α) := by field_simp
    linear_combination (-1 : ℝ) * key - b * ht - Real.sin ((n + 2) * α) * hb2

/-- At `α = π/5`, `1/(2 cos α) = 1/φ`. -/
theorem golden_angle : 1 / (2 * Real.cos (Real.pi / 5)) = bφ := by
  rw [Real.cos_pi_div_five]
  have h5 := s5
  have h2 := two_lt_s5
  unfold bφ
  rw [div_eq_div_iff (by positivity) (by norm_num)]
  linear_combination (-1 / 2 : ℝ) * h5

/-- **(4) The golden determinants.** `D₂ = 1/φ`, `D₃ = √5 − 2`, `D₄ = 0`. -/
theorem golden_chain_dets :
    det bφ 2 = (Real.sqrt 5 - 1) / 2 ∧ det bφ 3 = Real.sqrt 5 - 2 ∧ det bφ 4 = 0 := by
  have h5 := s5
  have d2 : det bφ 2 = (Real.sqrt 5 - 1) / 2 := by
    show det bφ 1 - bφ ^ 2 * det bφ 0 = _
    simp only [det, bφ_sq]; ring
  have d3 : det bφ 3 = Real.sqrt 5 - 2 := by
    show det bφ 2 - bφ ^ 2 * det bφ 1 = _
    rw [d2, bφ_sq]; simp only [det]; ring
  have d4 : det bφ 4 = 0 := by
    show det bφ 3 - bφ ^ 2 * det bφ 2 = _
    rw [d3, d2, bφ_sq]; linear_combination (1 / 4 : ℝ) * h5
  exact ⟨d2, d3, d4⟩

/-- **(5a) Three hands: positive definite.** The form of the block of three,
`x₀² + x₁² + x₂² + 2b x₀x₁ + 2b x₁x₂`, equals `(x₀ + bx₁)² + b(x₁ + x₂)² + b²x₂²` and is `> 0`
off zero. -/
theorem golden_three_hands_pos (x₀ x₁ x₂ : ℝ) :
    x₀ ^ 2 + x₁ ^ 2 + x₂ ^ 2 + 2 * bφ * x₀ * x₁ + 2 * bφ * x₁ * x₂
        = (x₀ + bφ * x₁) ^ 2 + bφ * (x₁ + x₂) ^ 2 + bφ ^ 2 * x₂ ^ 2 ∧
      ((x₀, x₁, x₂) ≠ (0, 0, 0) →
        0 < x₀ ^ 2 + x₁ ^ 2 + x₂ ^ 2 + 2 * bφ * x₀ * x₁ + 2 * bφ * x₁ * x₂) := by
  have hb : bφ ^ 2 = 1 - bφ := by rw [bφ_sq]; unfold bφ; ring
  have hb0 := bφ_pos
  have hid : x₀ ^ 2 + x₁ ^ 2 + x₂ ^ 2 + 2 * bφ * x₀ * x₁ + 2 * bφ * x₁ * x₂
      = (x₀ + bφ * x₁) ^ 2 + bφ * (x₁ + x₂) ^ 2 + bφ ^ 2 * x₂ ^ 2 := by
    linear_combination (-(x₁ ^ 2 + x₂ ^ 2)) * hb
  refine ⟨hid, fun hx => ?_⟩
  rw [hid]
  by_contra hle
  push Not at hle
  have a := sq_nonneg (x₀ + bφ * x₁)
  have b := mul_nonneg hb0.le (sq_nonneg (x₁ + x₂))
  have c := mul_nonneg (sq_nonneg bφ) (sq_nonneg x₂)
  have hx2 : x₂ = 0 := by
    have : bφ ^ 2 * x₂ ^ 2 = 0 := by linarith
    have hbsq : bφ ^ 2 ≠ 0 := by positivity
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp ((mul_eq_zero.mp this).resolve_left hbsq)
  have hx1 : x₁ = 0 := by
    have : bφ * (x₁ + x₂) ^ 2 = 0 := by linarith
    have := (mul_eq_zero.mp this).resolve_left hb0.ne'
    rw [hx2, add_zero] at this; exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
  have hx0 : x₀ = 0 := by
    have : (x₀ + bφ * x₁) ^ 2 = 0 := by linarith
    rw [hx1, mul_zero, add_zero] at this; exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
  exact hx (by rw [hx0, hx1, hx2])

/-- **(5b) Four hands: singular.** `v = (1, −φ, φ, −1)` with `φ = 1/b` solves the four rows of the
block of four (`v_{k−1} b + v_k + b v_{k+1} = 0`). -/
theorem golden_four_hands_kernel :
    let φ := (1 + Real.sqrt 5) / 2
    1 + bφ * (-φ) = 0 ∧ bφ * 1 + (-φ) + bφ * φ = 0 ∧ bφ * (-φ) + φ + bφ * (-1) = 0 ∧
      bφ * φ + (-1) = 0 := by
  intro φ
  have h5 := s5
  have hbφ : bφ * φ = 1 := by
    show (Real.sqrt 5 - 1) / 2 * ((1 + Real.sqrt 5) / 2) = 1
    linear_combination (1 / 4 : ℝ) * h5
  have hφ : φ - bφ = 1 := by show (1 + Real.sqrt 5) / 2 - (Real.sqrt 5 - 1) / 2 = 1; ring
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- **(6) The powers of 1/φ.** `b² = (3 − √5)/2`, `b³ = √5 − 2 = b − b² = b · b²`. -/
theorem golden_chain_powers :
    bφ ^ 2 = (3 - Real.sqrt 5) / 2 ∧ bφ ^ 3 = Real.sqrt 5 - 2 ∧
      Real.sqrt 5 - 2 = bφ - bφ ^ 2 ∧ Real.sqrt 5 - 2 = bφ * bφ ^ 2 := by
  have h5 := s5
  have h3 : bφ ^ 3 = Real.sqrt 5 - 2 := by
    rw [pow_succ, bφ_sq]; unfold bφ; linear_combination (-1 / 4 : ℝ) * h5
  refine ⟨bφ_sq, h3, ?_, ?_⟩
  · rw [bφ_sq]; unfold bφ; ring
  · rw [show bφ * bφ ^ 2 = bφ ^ 3 by ring, h3]

/-- **(7) The critical chain in closed form.** For `b = 1/2`, `p_n = (n + 2)/(2(n + 1))`. -/
theorem critical_chain_closed_form :
    ∀ n : ℕ, pivot (1 / 2) n = ((n : ℝ) + 2) / (2 * ((n : ℝ) + 1)) := by
  intro n
  induction n with
  | zero => norm_num [pivot]
  | succ n ih =>
    show 1 - (1 / 2 : ℝ) ^ 2 / pivot (1 / 2) n
      = (((n + 1 : ℕ) : ℝ) + 2) / (2 * (((n + 1 : ℕ) : ℝ) + 1))
    rw [ih]
    push_cast
    have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
    field_simp; ring

/-- **(8) Never one half.** `p_n − 1/2 = 1/(2(n + 1))`, so `p_n > 1/2` at every finite step. -/
theorem critical_chain_never_half (n : ℕ) :
    pivot (1 / 2) n - 1 / 2 = 1 / (2 * ((n : ℝ) + 1)) ∧ 1 / 2 < pivot (1 / 2) n := by
  rw [critical_chain_closed_form]
  have h0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  constructor
  · field_simp; ring
  · rw [lt_div_iff₀ (by positivity)]; linarith

/-- The critical pivots tend to `1/2`. -/
theorem critical_chain_limit : Tendsto (pivot (1 / 2)) atTop (𝓝 (1 / 2)) := by
  have h : pivot (1 / 2) = fun n : ℕ => 1 / 2 + 1 / 2 * (1 / ((n : ℝ) + 1)) := by
    funext n
    rw [critical_chain_closed_form]
    have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp; ring
  rw [h]
  have := (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (1 / 2 : ℝ)).const_add (1 / 2 : ℝ)
  convert this using 2
  norm_num

end GoldenChain

section ZenoLag

open Filter Topology

/-- **The exact step of the lag.** For `0 ≤ b ≤ 1/2`, `p_{n+1} − r = (1 − r)(p_n − r)/p_n`. -/
theorem lag_step {b : ℝ} (hb0 : 0 ≤ b) (hb : b ≤ 1 / 2) (n : ℕ) :
    pivot b (n + 1) - root b = (1 - root b) * (pivot b n - root b) / pivot b n := by
  obtain ⟨hr, hr1, hq⟩ := root_facts hb0 hb
  have hp0 : 0 < pivot b n := by linarith [root_le_pivot hb0 hb n]
  show 1 - b ^ 2 / pivot b n - root b = _
  have hb2 : b ^ 2 = root b * (1 - root b) := by linarith
  rw [hb2]
  field_simp; ring

/-- **(1) The lag is geometric.** For `0 ≤ b ≤ 1/2`, `0 ≤ p_n − r ≤ (1 − r)ρⁿ`, `ρ = (1 − r)/r`. -/
theorem subcritical_lag_geometric {b : ℝ} (hb0 : 0 ≤ b) (hb : b ≤ 1 / 2) (n : ℕ) :
    0 ≤ pivot b n - root b ∧
      pivot b n - root b ≤ (1 - root b) * ((1 - root b) / root b) ^ n := by
  obtain ⟨hr, hr1, hq⟩ := root_facts hb0 hb
  have hr0 : 0 < root b := by linarith
  refine ⟨by linarith [root_le_pivot hb0 hb n], ?_⟩
  induction n with
  | zero => simp [pivot]
  | succ n ih =>
    have hp := root_le_pivot hb0 hb n
    have hp0 : 0 < pivot b n := by linarith
    have hl0 : 0 ≤ pivot b n - root b := by linarith
    rw [lag_step hb0 hb n, pow_succ]
    have h1 : (1 - root b) * (pivot b n - root b) / pivot b n
        ≤ (1 - root b) * (pivot b n - root b) / root b :=
      div_le_div_of_nonneg_left (mul_nonneg (by linarith) hl0) hr0 hp
    have h2 : (1 - root b) * (pivot b n - root b) / root b
        ≤ (1 - root b) * ((1 - root b) * ((1 - root b) / root b) ^ n) / root b := by
      apply div_le_div_of_nonneg_right _ hr0.le
      exact mul_le_mul_of_nonneg_left ih (by linarith)
    calc _ ≤ _ := h1
      _ ≤ _ := h2
      _ = (1 - root b) * (((1 - root b) / root b) ^ n * ((1 - root b) / root b)) := by
        ring

/-- `ρ < 1` for `b < 1/2`. -/
lemma rho_lt_one {b : ℝ} (hb0 : 0 ≤ b) (hb : b < 1 / 2) :
    0 ≤ (1 - root b) / root b ∧ (1 - root b) / root b < 1 := by
  obtain ⟨hr, hr1, hq⟩ := root_facts hb0 hb.le
  have h0 : 0 < 1 - 4 * b ^ 2 := by nlinarith
  have hs := Real.sqrt_pos.mpr h0
  have hr' : 1 / 2 < root b := by unfold root; linarith
  have hr0 : 0 < root b := by linarith
  refine ⟨div_nonneg (by linarith) hr0.le, ?_⟩
  rw [div_lt_one hr0]; linarith

/-- **(2) For `b < 1/2`, the total lag is finite.** -/
theorem subcritical_lag_summable {b : ℝ} (hb0 : 0 ≤ b) (hb : b < 1 / 2) :
    Summable (fun n => pivot b n - root b) := by
  obtain ⟨hρ0, hρ1⟩ := rho_lt_one hb0 hb
  refine Summable.of_nonneg_of_le (fun n => (subcritical_lag_geometric hb0 hb.le n).1)
    (fun n => (subcritical_lag_geometric hb0 hb.le n).2) ?_
  exact (summable_geometric_of_lt_one hρ0 hρ1).mul_left _

/-- **(3) At `b = 1/2`, the lag tends to zero but its sum is infinite.** -/
theorem critical_lag_not_summable :
    (∀ n : ℕ, pivot (1 / 2) n - 1 / 2 = 1 / (2 * ((n : ℝ) + 1))) ∧
      ¬ Summable (fun n => pivot (1 / 2) n - 1 / 2) := by
  have hform : ∀ n : ℕ, pivot (1 / 2) n - 1 / 2 = 1 / (2 * ((n : ℝ) + 1)) := by
    intro n
    rw [critical_chain_closed_form]
    have h0 : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp; ring
  refine ⟨hform, fun hs => ?_⟩
  have h1 : Summable (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ)) := by
    have := hs.mul_left 2
    refine this.congr fun n => ?_
    rw [hform n]
    push_cast
    have h0 : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  have h2 : Summable (fun n : ℕ => 1 / (n : ℝ)) :=
    (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ)) 1).mp h1
  exact Real.not_summable_one_div_natCast h2

end ZenoLag

section GoldenNotch

/-- The notch `1/φ² = (3 − √5)/2`. -/
def golden : ℝ := (3 - Real.sqrt 5) / 2

lemma sqrt_five_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

lemma two_lt_sqrt_five : 2 < Real.sqrt 5 := by
  rw [show (2 : ℝ) = Real.sqrt 4 by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

lemma sqrt_five_lt_three : Real.sqrt 5 < 3 := by
  rw [show (3 : ℝ) = Real.sqrt 9 by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- **The perequation.** `(3 − √5)/2` lies in `(0, 1)`, equals the square of its complement, and is
the only such number in `(0, 1)`. -/
theorem golden_perequation :
    0 < golden ∧ golden < 1 ∧ golden = (1 - golden) ^ 2 ∧
      ∀ x : ℝ, 0 < x → x < 1 → x = (1 - x) ^ 2 → x = golden := by
  have h5 := sqrt_five_sq
  have h2 := two_lt_sqrt_five
  have h3 := sqrt_five_lt_three
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold golden; linarith
  · unfold golden; linarith
  · unfold golden; nlinarith
  · intro x hx0 hx1 hx
    have hq : (x - golden) * (x - (3 + Real.sqrt 5) / 2) = 0 := by
      unfold golden; nlinarith
    rcases mul_eq_zero.mp hq with h | h
    · linarith
    · exfalso; linarith

/-- **The golden ratio in the pivot.** Two terms with unit pivots and coupling `b ∈ (0, 1)`: the
price of the overlap is `b²` (`margin_pivot_passes`, `a = c = 1`), the new pivot `1 − b²`. The price
equals the square of the new pivot iff the new pivot equals the coupling; then the price is
`(3 − √5)/2`. -/
theorem golden_pivot_price {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    (b ^ 2 = (1 - b ^ 2) ^ 2 ↔ 1 - b ^ 2 = b) ∧ (1 - b ^ 2 = b → b ^ 2 = golden) := by
  have hpos : 0 < 1 - b ^ 2 := by nlinarith
  refine ⟨⟨fun h => ?_, fun h => by rw [h]⟩, fun h => ?_⟩
  · have h' : (b - (1 - b ^ 2)) * (b + (1 - b ^ 2)) = 0 := by nlinarith
    rcases mul_eq_zero.mp h' with h1 | h1
    · linarith
    · exfalso; linarith
  · obtain ⟨-, -, -, huniq⟩ := golden_perequation
    exact huniq (b ^ 2) (by positivity) (by nlinarith) (by rw [h])

end GoldenNotch

end Topimatic.ChainPivots
