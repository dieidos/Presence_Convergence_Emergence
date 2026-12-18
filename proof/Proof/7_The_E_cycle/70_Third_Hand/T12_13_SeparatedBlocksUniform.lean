/- Third Hand (cycle E); vertex served: T12 (band squares), through its support
`Proof/7_The_E_cycle/74_Band_squares/T12_11_SeparatedBlocksFinal`.
Principal attachment: T12; location: Proof.
A separated block with a loss that does not depend on the number of terms. Around a centre,
the j-th neighbour on each side is at distance at least `j·d`, so the off-diagonal row sum is
at most `2·Σ_{j ≥ 1} q^(j²) ≤ 2q/(1 − q³)` with `q = exp(−(d/2)²/S²)`, whatever the number of
centres. This refines `separated_block_all_widths`, whose loss is `(n − 1)·q`.
It refines one statement of T12; it is not an equivalence to the Riemann hypothesis.
Not imported by the path. -/
import Proof.«7_The_E_cycle».«74_Band_squares».T12_11_SeparatedBlocksFinal

noncomputable section

open Matrix Topimatic

namespace Topimatic.SeparatedBlocksUniform

open RigidityFull EmergenceReturn TauMuBounds EmergenceBound SeparatedBlocks SeparatedBlocksFinal

variable {ι n : Type*} [Fintype n] [DecidableEq n]

/-- The Gaussian factor between two centres at distance `d`. -/
def q (d S : ℝ) : ℝ := Real.exp (-(d / 2) ^ 2 / S ^ 2)

lemma q_pos (d S : ℝ) : 0 < q d S := Real.exp_pos _

lemma q_lt_one {d S : ℝ} (hd : 0 < d) (hS : 0 < S) : q d S < 1 := by
  unfold q
  have neg : -(d / 2) ^ 2 / S ^ 2 < 0 :=
    div_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) (by positivity)
  have h := Real.exp_lt_exp.mpr neg
  rwa [Real.exp_zero] at h

private lemma three_le_sq (m : ℕ) (hm : 1 ≤ m) : 3 * (m - 1) + 1 ≤ m ^ 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  have h : k ≤ k * k := Nat.le_mul_self k
  have e : 1 + k - 1 = k := by omega
  rw [e]
  nlinarith

/-- The neighbours on the right of a centre: their Gaussian factors sum to at most
`q/(1 − q³)`, whatever their number. -/
lemma right_sum_le (c : n → ℝ) {d S : ℝ} (hd : 0 < d) (hS : 0 < S)
    (hsep : ∀ i j, i ≠ j → d ≤ |c i - c j|) (i : n) :
    ∑ l ∈ Finset.univ.filter (fun l => c i < c l), Real.exp (-((c i - c l) / 2) ^ 2 / S ^ 2)
      ≤ q d S / (1 - q d S ^ 3) := by
  have hq0 := q_pos d S
  have hq1 := q_lt_one hd hS
  have hS2 : (0 : ℝ) < S ^ 2 := by positivity
  have hq3 : q d S ^ 3 < 1 := pow_lt_one₀ hq0.le hq1 (by norm_num)
  set F := Finset.univ.filter (fun l => c i < c l) with hF
  let m : n → ℕ := fun l => ⌊(c l - c i) / d⌋₊
  have right : ∀ l ∈ F, d ≤ c l - c i := by
    intro l hl
    have lt : c i < c l := (Finset.mem_filter.mp hl).2
    have h := hsep i l (fun e => by rw [e] at lt; exact lt_irrefl _ lt)
    rw [abs_of_neg (by linarith)] at h
    linarith
  have ratio : ∀ l ∈ F, (1 : ℝ) ≤ (c l - c i) / d := fun l hl =>
    (one_le_div hd).mpr (right l hl)
  have m_pos : ∀ l ∈ F, 1 ≤ m l := fun l hl => Nat.le_floor (by exact_mod_cast ratio l hl)
  have m_le : ∀ l ∈ F, (m l : ℝ) * d ≤ c l - c i := by
    intro l hl
    have h := Nat.floor_le (le_trans zero_le_one (ratio l hl))
    exact (le_div_iff₀ hd).mp h
  have term : ∀ l ∈ F, Real.exp (-((c i - c l) / 2) ^ 2 / S ^ 2)
      ≤ q d S * (q d S ^ 3) ^ (m l - 1) := by
    intro l hl
    have hml := m_le l hl
    have hm0 : (0 : ℝ) ≤ (m l : ℝ) * d := by positivity
    have sq : ((m l : ℝ) * d / 2) ^ 2 ≤ ((c i - c l) / 2) ^ 2 := by nlinarith
    have step : Real.exp (-((c i - c l) / 2) ^ 2 / S ^ 2) ≤ q d S ^ (m l ^ 2) := by
      unfold q
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      have e : ((m l ^ 2 : ℕ) : ℝ) * (-(d / 2) ^ 2 / S ^ 2)
          = -((m l : ℝ) * d / 2) ^ 2 / S ^ 2 := by
        push_cast
        ring
      rw [e]
      exact div_le_div_of_nonneg_right (by linarith) hS2.le
    have down : q d S ^ (m l ^ 2) ≤ q d S ^ (3 * (m l - 1) + 1) :=
      pow_le_pow_of_le_one hq0.le hq1.le (three_le_sq (m l) (m_pos l hl))
    have e : q d S ^ (3 * (m l - 1) + 1) = q d S * (q d S ^ 3) ^ (m l - 1) := by
      rw [pow_succ, pow_mul]
      ring
    exact (step.trans down).trans_eq e
  have inj : Set.InjOn (fun l => m l - 1) (F : Set n) := by
    intro l hl l' hl' same
    have eq : m l = m l' := by
      have a := m_pos l hl
      have b := m_pos l' hl'
      have same' : m l - 1 = m l' - 1 := same
      omega
    by_contra ne
    have far := hsep l l' ne
    have x0 : (0 : ℝ) ≤ (c l - c i) / d := le_trans zero_le_one (ratio l hl)
    have y0 : (0 : ℝ) ≤ (c l' - c i) / d := le_trans zero_le_one (ratio l' hl')
    have xlo := Nat.floor_le x0
    have ylo := Nat.floor_le y0
    have xhi := Nat.lt_floor_add_one ((c l - c i) / d)
    have yhi := Nat.lt_floor_add_one ((c l' - c i) / d)
    have eqR : ((⌊(c l - c i) / d⌋₊ : ℕ) : ℝ) = ((⌊(c l' - c i) / d⌋₊ : ℕ) : ℝ) := by
      exact_mod_cast eq
    have gap : |(c l - c i) / d - (c l' - c i) / d| < 1 := by
      rw [abs_lt]
      constructor <;> linarith
    have big : 1 ≤ |(c l - c i) / d - (c l' - c i) / d| := by
      have e : (c l - c i) / d - (c l' - c i) / d = (c l - c l') / d := by ring
      rw [e, abs_div, abs_of_pos hd]
      exact (one_le_div hd).mpr far
    linarith
  calc
    ∑ l ∈ F, Real.exp (-((c i - c l) / 2) ^ 2 / S ^ 2)
        ≤ ∑ l ∈ F, q d S * (q d S ^ 3) ^ (m l - 1) := Finset.sum_le_sum term
    _ = ∑ k ∈ F.image (fun l => m l - 1), q d S * (q d S ^ 3) ^ k :=
        (Finset.sum_image (f := fun k => q d S * (q d S ^ 3) ^ k) inj).symm
    _ ≤ ∑' k : ℕ, q d S * (q d S ^ 3) ^ k :=
        ((summable_geometric_of_lt_one (by positivity) hq3).mul_left _).sum_le_tsum _
          (fun k _ => by positivity)
    _ = q d S / (1 - q d S ^ 3) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hq3]
        ring

/-- The neighbours on the left: the same bound, by reflecting the centres. -/
lemma left_sum_le (c : n → ℝ) {d S : ℝ} (hd : 0 < d) (hS : 0 < S)
    (hsep : ∀ i j, i ≠ j → d ≤ |c i - c j|) (i : n) :
    ∑ l ∈ Finset.univ.filter (fun l => c l < c i), Real.exp (-((c i - c l) / 2) ^ 2 / S ^ 2)
      ≤ q d S / (1 - q d S ^ 3) := by
  have h := right_sum_le (fun j => -c j) hd hS (fun a b hab => by
    have := hsep a b hab
    rwa [show -c a - -c b = -(c a - c b) by ring, abs_neg]) i
  refine le_trans (le_of_eq ?_) h
  refine Finset.sum_congr (Finset.filter_congr (fun l _ => by simp)) (fun l _ => ?_)
  rw [show (-c i - -c l) / 2 = -((c i - c l) / 2) by ring, neg_sq]

/-- **A separated block, with a loss independent of the number of terms.** -/
theorem separated_block_uniform_abstract (Z : Spectrum ι) {S : ℝ} (hS : 0 < S) (c : n → ℝ)
    {lo up d : ℝ} (hup0 : 0 ≤ up) (hd : 0 < d)
    (hlo : ∀ i, lo ≤ k Z.γ S (c i))
    (hup : ∀ i j, i ≠ j → |k Z.γ S ((c i + c j) / 2)| ≤ up)
    (hsep : ∀ i j, i ≠ j → d ≤ |c i - c j|) (v : n → ℝ) :
    (lo - 2 * (q d S / (1 - q d S ^ 3)) * up) * ∑ i, v i ^ 2 ≤ quad (Wm Z S c) v := by
  set M : n → n → ℝ := fun i j => Wm Z S c i j with hM
  set E : n → n → ℝ := fun i l => Real.exp (-((c i - c l) / 2) ^ 2 / S ^ 2) with hE
  have hdiag : ∀ i, M i i = k Z.γ S (c i) := by
    intro i
    simp only [hM]
    rw [Wm_apply Z S hS.ne']
    have e1 : (c i + c i) / 2 = c i := by ring
    rw [e1, sub_self, zero_div]
    simp
  have symE : ∀ i l, E l i = E i l := by
    intro i l
    simp only [hE]
    rw [show (c l - c i) / 2 = -((c i - c l) / 2) by ring, neg_sq]
  have hoff : ∀ i j : n, i ≠ j → |M i j| ≤ E i j * up := by
    intro i j hij
    simp only [hM, hE]
    rw [Wm_apply Z S hS.ne', abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (hup i j hij) (Real.exp_pos _).le
  have side : ∀ i l, |offDiag M i l| ≤
      ((if c i < c l then E i l else 0) + (if c l < c i then E i l else 0)) * up := by
    intro i l
    have nn : 0 ≤ E i l := (Real.exp_pos _).le
    unfold offDiag
    by_cases h : l = i
    · subst h
      simp
    · rw [if_neg h]
      have ne : i ≠ l := fun e => h e.symm
      have apart : c i ≠ c l := by
        intro e
        have far := hsep i l ne
        rw [e, sub_self, abs_zero] at far
        linarith
      rcases lt_or_gt_of_ne apart with lt | gt
      · rw [if_pos lt, if_neg (not_lt.mpr lt.le), add_zero]
        exact hoff i l ne
      · rw [if_neg (not_lt.mpr gt.le), if_pos gt, zero_add]
        exact hoff i l ne
  have rowE : ∀ i, ∑ l, ((if c i < c l then E i l else 0) + (if c l < c i then E i l else 0))
      ≤ 2 * (q d S / (1 - q d S ^ 3)) := by
    intro i
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
    have a := right_sum_le c hd hS hsep i
    have b := left_sum_le c hd hS hsep i
    simp only [hE]
    linarith
  have row : ∀ i, ∑ l, |offDiag M i l| ≤ 2 * (q d S / (1 - q d S ^ 3)) * up := by
    intro i
    calc ∑ l, |offDiag M i l|
        ≤ ∑ l, ((if c i < c l then E i l else 0) + (if c l < c i then E i l else 0)) * up :=
          Finset.sum_le_sum (fun l _ => side i l)
      _ = (∑ l, ((if c i < c l then E i l else 0) + (if c l < c i then E i l else 0))) * up :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (rowE i) hup0
  have col : ∀ i, ∑ l, |offDiag M l i| ≤ 2 * (q d S / (1 - q d S ^ 3)) * up := by
    intro i
    calc ∑ l, |offDiag M l i|
        ≤ ∑ l, ((if c i < c l then E i l else 0) + (if c l < c i then E i l else 0)) * up := by
          refine Finset.sum_le_sum (fun l _ => ?_)
          have h := side l i
          rw [symE i l] at h
          rw [add_comm]
          exact h
      _ = (∑ l, ((if c i < c l then E i l else 0) + (if c l < c i then E i l else 0))) * up :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (rowE i) hup0
  have hdom : ∀ i, lo - 2 * (q d S / (1 - q d S ^ 3)) * up
      ≤ M i i - 1 / 2 * ∑ l, (|offDiag M i l| + |offDiag M l i|) := by
    intro i
    rw [Finset.sum_add_distrib, hdiag i]
    linarith [hlo i, row i, col i]
  have h := form_ge_of_dom M hdom v
  simp only [quad, dotProduct, mulVec]
  exact h

/-- **The separated block at every width, with a loss independent of the number of terms.**
Same hypotheses as `separated_block_all_widths`, with `d > 0`. -/
theorem separated_block_all_widths_uniform {S C d : ℝ} (hS : 0 < S) (hC : 0 ≤ C) (hd : 0 < d)
    (c : n → ℝ) (hlo : ∀ i, height S ≤ c i) (hhi : ∀ i, c i ≤ C)
    (hsep : ∀ i j, i ≠ j → d ≤ |c i - c j|) (v : n → ℝ) :
    (S / (8 * Real.sqrt Real.pi) - 2 * (q d S / (1 - q d S ^ 3)) * Ulog S C) * ∑ i, v i ^ 2
      ≤ quad (primeMatrix S c) v := by
  rw [primeMatrix_eq_Wm S hS]
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hq : 0 ≤ S / (2 * Real.sqrt Real.pi) := by positivity
  have hh := height_spec hS
  have hgagne := bracket_wins hS
  refine separated_block_uniform_abstract ZetaSpectrum.spectrum hS c (Ulog_nonneg hS hC) hd
    (fun i => ?_) (fun i j _ => ?_) hsep v
  · have hmono := bracket_mono hS (le_refl (1 : ℝ)) hh (hlo i)
    have hk := k_ge_bracket ZetaSpectrum.spectrum (c := c i) (κ := 1) hS one_pos
      (by linarith [hlo i])
    have h1 : S / (2 * Real.sqrt Real.pi) * (1 / 4)
        ≤ S / (2 * Real.sqrt Real.pi) * (bracket S 1 (c i) - 2 * primeB S) :=
      mul_le_mul_of_nonneg_left (by linarith) hq
    have e : S / (8 * Real.sqrt Real.pi) = S / (2 * Real.sqrt Real.pi) * (1 / 4) := by
      field_simp; ring
    rw [e]
    linarith
  · have hhpos : 0 < height S := by nlinarith
    refine abs_k_le_Ulog ZetaSpectrum.spectrum hS ?_
    rw [abs_le]
    constructor <;> linarith [hlo i, hlo j, hhi i, hhi j]


end Topimatic.SeparatedBlocksUniform

