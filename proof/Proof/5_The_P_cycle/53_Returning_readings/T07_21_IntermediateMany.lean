/- Principal attachment: T7; location: Proof.
Used by the 33 anchors: none (outside the closure of the 33 anchors).
Role: support of T7, attached to its link of the schema path; not a proved step of the path. -/
import Proof.«5_The_P_cycle».«53_Returning_readings».T07_20_IntermediateAssembly
import Proof.«5_The_P_cycle».«51_Barrier_for_upper_bounds».T04_01_PropositionN

/-! The intermediate regime with an arbitrary number of packets.

A block `c : n → ℝ`, a label `g : n → ι` (the packet of each term), window centres
`c₀ : ι → ℝ` with `|c i − c₀ (g i)| ≤ r`. The packet `p` is read on the whole type `n`: the
demand `part g v p` (zero outside the packet) and the centres `cpart g c c₀ p` (moved to `c₀ p`
outside the packet). Each packet is thus a tight block of `card n` terms, and the two-packet
lemmas of `T07_14_IntermediatePackets.lean` and `T07_19_IntermediateSmooth.lean` apply as they are to each pair.

* `arch_weight_fam`: `arch_weight_left` (T07_19) with a finite family of Gaussians on the left;
* `norm_packets`: `|geoNorm − Σ_p N_p| ≤ ε·K·Σ_p N_p` under a bound `ε` on the cross terms;
* `Charge_packets_le`, `pole_packets`, `arch_packets`: charge, poles, archimedean place;
* `eps_le_gen`, `tail_le_gen`: the two thresholds, with a free parameter;
* `form_packets_ge`: the form bounded below by `Σ_p N_p`;
* `packets_margin`: `S√π/(72π)·geoNorm ≤ quad` under the same conditions.

Attachment: T7, T10, domain of AF; tools T13, T16, T15. No equivalence. No hypothesis on the
zeros. -/

noncomputable section

open Matrix Topimatic MeasureTheory

namespace Topimatic.IntermediateBlocks

open ConePinch ApproxPinchZeta TranslateCombination ClauseC XorTight TightMoments TightCharge ArchTight
open EmergenceReturn RigidityFull SmoothPart

/-! ### The archimedean place, a family of Gaussians on the left -/

/-- **The archimedean part of a weight dominated, to the left of `a`, by a finite family of
Gaussians.** Same proof as `arch_weight_left`. -/
theorem arch_weight_fam {ι' ι : Type*} [Fintype ι'] [Fintype ι] {S a : ℝ} (hS : 0 < S)
    (ha : 2 ≤ a) (M ν : ι → ℝ) (hM : ∀ p, 0 ≤ M p) (κ μ : ι' → ℝ)
    (h0 : ∀ r : ℝ, 0 ≤ ∑ e, κ e * Real.exp (-((r - μ e) / S) ^ 2))
    (hMaj : ∀ r : ℝ, r < a → ∑ e, κ e * Real.exp (-((r - μ e) / S) ^ 2)
      ≤ ∑ p, M p * Real.exp (-(1 / (2 * S ^ 2)) * (r - ν p) ^ 2)) :
    1 / (2 * Real.pi)
        * ((Real.log (a / 2) - 1 / a) * (S * Real.sqrt Real.pi * ∑ e, κ e)
          - (Real.log (a / 2) - 1 / a + aPsi + 1)
            * ((∑ p, M p) * Real.sqrt (Real.pi / (1 / (2 * S ^ 2)))))
      ≤ ∑ e, κ e * archTerm S (μ e) := by
  have hB := ClauseC.binetBound
  set L : ℝ := Real.log (a / 2) - 1 / a with hL
  have hb2 : (0 : ℝ) < 1 / (2 * S ^ 2) := by positivity
  have hLb : 0 ≤ L + aPsi + 1 := by
    have ha' := binet_aPsi_nonneg
    have h1 : 0 ≤ Real.log (a / 2) := Real.log_nonneg (by linarith)
    have h2 : 1 / a ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) ha
    rw [hL]; linarith
  have hWi : Integrable (fun r : ℝ => ∑ e, κ e * Real.exp (-((r - μ e) / S) ^ 2)) :=
    integrable_finset_sum _ fun e _ => (HalfNotchBound.gauss_integrable' hS (μ e)).const_mul _
  have hWint : ∫ r : ℝ, ∑ e, κ e * Real.exp (-((r - μ e) / S) ^ 2)
      = S * Real.sqrt Real.pi * ∑ e, κ e := by
    rw [integral_finset_sum _ fun e _ => (HalfNotchBound.gauss_integrable' hS (μ e)).const_mul _]
    simp_rw [integral_const_mul, binet_int_h hS]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by ring
  have hMi : Integrable (fun r : ℝ => ∑ p, M p * Real.exp (-(1 / (2 * S ^ 2)) * (r - ν p) ^ 2)) :=
    integrable_finset_sum _ fun p _ => (ArchUpper.gauss_integrable hb2 (ν p)).const_mul _
  have hMint : ∫ r : ℝ, ∑ p, M p * Real.exp (-(1 / (2 * S ^ 2)) * (r - ν p) ^ 2)
      = (∑ p, M p) * Real.sqrt (Real.pi / (1 / (2 * S ^ 2))) := by
    rw [integral_finset_sum _ fun p _ => (ArchUpper.gauss_integrable hb2 (ν p)).const_mul _]
    simp_rw [integral_const_mul, ArchUpper.gauss_integral]
    rw [Finset.sum_mul]
  have eG : (fun r : ℝ => (∑ e, κ e * Real.exp (-((r - μ e) / S) ^ 2)) * binetG (r / 2))
      = fun r : ℝ => ∑ e, κ e * (Real.exp (-((r - μ e) / S) ^ 2) * binetG (r / 2)) := by
    funext r
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun e _ => by ring
  have hAG : Integrable (fun r : ℝ => (∑ e, κ e * Real.exp (-((r - μ e) / S) ^ 2))
      * binetG (r / 2)) := by
    rw [eG]
    exact integrable_finset_sum _ fun e _ => (HalfNotchBound.integrable_hG hB hS (μ e)).const_mul _
  have hcomb : ∑ e, κ e * archTerm S (μ e)
      = 1 / (2 * Real.pi) * ∫ r : ℝ, (∑ e, κ e * Real.exp (-((r - μ e) / S) ^ 2))
        * binetG (r / 2) := by
    rw [eG, integral_finset_sum _ fun e _ =>
      (HalfNotchBound.integrable_hG hB hS (μ e)).const_mul _]
    simp_rw [integral_const_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    unfold archTerm
    simp_rw [binet_integrand]
    ring
  have hlow : ∫ r : ℝ, (L * ∑ e, κ e * Real.exp (-((r - μ e) / S) ^ 2)
        - (L + aPsi + 1) * ∑ p, M p * Real.exp (-(1 / (2 * S ^ 2)) * (r - ν p) ^ 2))
      ≤ ∫ r : ℝ, (∑ e, κ e * Real.exp (-((r - μ e) / S) ^ 2)) * binetG (r / 2) := by
    refine integral_mono ((hWi.const_mul _).sub (hMi.const_mul _)) hAG fun r => ?_
    have hW0 := h0 r
    have hE0 : 0 ≤ ∑ p, M p * Real.exp (-(1 / (2 * S ^ 2)) * (r - ν p) ^ 2) :=
      Finset.sum_nonneg fun p _ => mul_nonneg (hM p) (Real.exp_pos _).le
    simp only
    rcases le_or_gt a r with hr | hr
    · have hn := binetG_halfline ha hr
      rw [← hL] at hn
      nlinarith [mul_le_mul_of_nonneg_left hn hW0, mul_nonneg hLb hE0]
    · have hf := binetG_ge hB (r / 2)
      have hm := hMaj r hr
      nlinarith [mul_le_mul_of_nonneg_left hf hW0, mul_le_mul_of_nonneg_left hm hLb]
  rw [integral_sub (hWi.const_mul _) (hMi.const_mul _), integral_const_mul,
    integral_const_mul, hWint, hMint] at hlow
  rw [hcomb]
  exact mul_le_mul_of_nonneg_left hlow (by positivity)

/-! ### The packets, read on the whole block -/

variable {n ι : Type*} [Fintype n] [Fintype ι] [DecidableEq ι]

/-- The demand of packet `p`, zero outside the packet. -/
def part (g : n → ι) (v : n → ℝ) (p : ι) : n → ℝ := fun i => if g i = p then v i else 0

/-- The centres of packet `p`, moved to the window centre outside the packet. -/
def cpart (g : n → ι) (c : n → ℝ) (c₀ : ι → ℝ) (p : ι) : n → ℝ :=
  fun i => if g i = p then c i else c₀ p

omit [Fintype n] [Fintype ι] in
lemma cpart_window {r : ℝ} (hr : 0 ≤ r) (c : n → ℝ) (g : n → ι) (c₀ : ι → ℝ)
    (hc : ∀ i, |c i - c₀ (g i)| ≤ r) (p : ι) (i : n) : |cpart g c c₀ p i - c₀ p| ≤ r := by
  unfold cpart
  by_cases h : g i = p
  · rw [if_pos h, ← h]; exact hc i
  · rw [if_neg h, sub_self, abs_zero]; exact hr

/-- The bilinear form of the geometric Gram matrix. -/
def bil (S : ℝ) (c a b : n → ℝ) : ℝ := ∑ i, ∑ j, a i * b j * geo S c i j

lemma norm_eq_bil (S : ℝ) (c v : n → ℝ) : geoNorm S c v = bil S c v v := by
  unfold geoNorm bil
  rw [qf_expand]

omit [Fintype ι] in
lemma bil_part (S : ℝ) (c : n → ℝ) (g : n → ι) (c₀ : ι → ℝ) (a b : n → ℝ) (p q : ι) :
    bil S c (part g a p) (part g b q)
      = cross S (cpart g c c₀ p) (cpart g c c₀ q) (part g a p) (part g b q) := by
  unfold bil cross
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hp : g i = p
  · by_cases hq : g j = q
    · simp [part, cpart, geo, hp, hq]
    · simp [part, hq]
  · simp [part, hp]

omit [Fintype ι] in
lemma norm_part (S : ℝ) (c : n → ℝ) (g : n → ι) (c₀ : ι → ℝ) (v : n → ℝ) (p : ι) :
    geoNorm S (cpart g c c₀ p) (part g v p) = bil S c (part g v p) (part g v p) := by
  rw [norm_eq_bil]
  unfold bil
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hp : g i = p
  · by_cases hq : g j = p
    · simp [part, cpart, geo, hp, hq]
    · simp [part, hq]
  · simp [part, hp]

omit [Fintype n] in
lemma sum_part (g : n → ι) (v : n → ℝ) : (fun i => ∑ p, part g v p i) = v := by
  funext i
  simp [part]

omit [DecidableEq ι] in
lemma bil_sum_left (S : ℝ) (c : n → ℝ) (a : ι → n → ℝ) (b : n → ℝ) :
    bil S c (fun i => ∑ p, a p i) b = ∑ p, bil S c (a p) b := by
  unfold bil
  calc ∑ i, ∑ j, (∑ p, a p i) * b j * geo S c i j
      = ∑ i, ∑ j, ∑ p, a p i * b j * geo S c i j := by simp only [Finset.sum_mul]
    _ = ∑ i, ∑ p, ∑ j, a p i * b j * geo S c i j :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ p, ∑ i, ∑ j, a p i * b j * geo S c i j := Finset.sum_comm

omit [DecidableEq ι] in
lemma bil_sum_right (S : ℝ) (c : n → ℝ) (a : n → ℝ) (b : ι → n → ℝ) :
    bil S c a (fun j => ∑ q, b q j) = ∑ q, bil S c a (b q) := by
  unfold bil
  calc ∑ i, ∑ j, a i * (∑ q, b q j) * geo S c i j
      = ∑ i, ∑ j, ∑ q, a i * b q j * geo S c i j := by
        simp only [Finset.mul_sum, Finset.sum_mul]
    _ = ∑ i, ∑ q, ∑ j, a i * b q j * geo S c i j :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ q, ∑ i, ∑ j, a i * b q j * geo S c i j := Finset.sum_comm

lemma norm_decomp (S : ℝ) (c : n → ℝ) (g : n → ι) (v : n → ℝ) :
    geoNorm S c v = ∑ p, ∑ q, bil S c (part g v p) (part g v q) := by
  have h1 : bil S c v v
      = bil S c (fun i => ∑ p, part g v p i) (fun j => ∑ q, part g v q j) := by
    rw [sum_part]
  rw [norm_eq_bil, h1, bil_sum_left S c (part g v)]
  exact Finset.sum_congr rfl fun p _ => bil_sum_right S c (part g v p) (part g v)

/-- The sum of the norms of the packets. -/
def NP (S : ℝ) (c : n → ℝ) (g : n → ι) (c₀ : ι → ℝ) (w : n → ℝ) : ℝ :=
  ∑ p, geoNorm S (cpart g c c₀ p) (part g w p)

lemma NP_nonneg {S : ℝ} (hS : 0 < S) (c : n → ℝ) (g : n → ι) (c₀ : ι → ℝ) (w : n → ℝ) :
    0 ≤ NP S c g c₀ w :=
  Finset.sum_nonneg fun _ _ => geoNorm_nonneg hS _ _

/-- **The norm of the block and the sum of the norms of the packets**, under a bound `ε` on
the cross terms. -/
theorem norm_packets {S ε : ℝ} (hS : 0 < S) (hε : 0 ≤ ε) (c : n → ℝ) (g : n → ι)
    (c₀ : ι → ℝ)
    (hcr : ∀ p q, p ≠ q → ∀ a b : n → ℝ,
      2 * |cross S (cpart g c c₀ p) (cpart g c c₀ q) a b|
        ≤ ε * (geoNorm S (cpart g c c₀ p) a + geoNorm S (cpart g c c₀ q) b)) (w : n → ℝ) :
    |geoNorm S c w - NP S c g c₀ w| ≤ ε * (Fintype.card ι : ℝ) * NP S c g c₀ w := by
  set N : ι → ℝ := fun p => geoNorm S (cpart g c c₀ p) (part g w p) with hN
  have hN0 : ∀ p, 0 ≤ N p := fun p => geoNorm_nonneg hS _ _
  have hpq : ∀ p q, |bil S c (part g w p) (part g w q) - (if p = q then N p else 0)|
      ≤ ε / 2 * (N p + N q) := by
    intro p q
    by_cases h : p = q
    · subst h
      rw [if_pos rfl, hN]
      simp only
      rw [norm_part, sub_self, abs_zero]
      have := mul_nonneg hε (hN0 p)
      have e : geoNorm S (cpart g c c₀ p) (part g w p) = N p := rfl
      rw [← norm_part S c g c₀, e]
      linarith
    · rw [if_neg h, sub_zero, bil_part S c g c₀]
      have := hcr p q h (part g w p) (part g w q)
      have e1 : geoNorm S (cpart g c c₀ p) (part g w p) = N p := rfl
      have e2 : geoNorm S (cpart g c c₀ q) (part g w q) = N q := rfl
      rw [e1, e2] at this
      linarith
  have hNP : NP S c g c₀ w = ∑ p, N p := rfl
  have hdiff : geoNorm S c w - NP S c g c₀ w
      = ∑ p, ∑ q, (bil S c (part g w p) (part g w q) - (if p = q then N p else 0)) := by
    rw [norm_decomp S c g w, hNP, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_sub_distrib]
    simp
  rw [hdiff, hNP]
  calc |∑ p, ∑ q, (bil S c (part g w p) (part g w q) - (if p = q then N p else 0))|
      ≤ ∑ p, |∑ q, (bil S c (part g w p) (part g w q) - (if p = q then N p else 0))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p, ∑ q, |bil S c (part g w p) (part g w q) - (if p = q then N p else 0)| :=
        Finset.sum_le_sum fun p _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p, ∑ q, ε / 2 * (N p + N q) :=
        Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => hpq p q
    _ = ε * (Fintype.card ι : ℝ) * ∑ p, N p := by
        have h1 : ∀ p, ∑ q, ε / 2 * (N p + N q)
            = ε / 2 * ((Fintype.card ι : ℝ) * N p + ∑ q, N q) := by
          intro p
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul]
        simp_rw [h1]
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul]
        ring

omit [Fintype n] [Fintype ι] in
lemma part_cosv (g : n → ι) (c : n → ℝ) (c₀ : ι → ℝ) (v : n → ℝ) (θ : ℝ) (p : ι) :
    part g (cosv c v θ) p = cosv (cpart g c c₀ p) (part g v p) θ := by
  funext i
  by_cases h : g i = p <;> simp [part, cosv, cpart, h]

omit [Fintype n] [Fintype ι] in
lemma part_sinv (g : n → ι) (c : n → ℝ) (c₀ : ι → ℝ) (v : n → ℝ) (θ : ℝ) (p : ι) :
    part g (sinv c v θ) p = sinv (cpart g c c₀ p) (part g v p) θ := by
  funext i
  by_cases h : g i = p <;> simp [part, sinv, cpart, h]

lemma GG_part (S : ℝ) (c : n → ℝ) (g : n → ι) (c₀ : ι → ℝ) (v : n → ℝ) (r : ℝ) :
    GG S c v r = ∑ p, GG S (cpart g c c₀ p) (part g v p) r := by
  unfold GG
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single (g i)]
  · simp [part, cpart]
  · intro p _ hp
    simp [part, Ne.symm hp]
  · simp

/-! ### The prime charge -/

/-- **The prime charge of the block**, at most `(1 + ε·K)` times the sum of the charges of the
packets. -/
theorem Charge_packets_le {S ε : ℝ} (hS : 0 < S) (hε : 0 ≤ ε) (c : n → ℝ) (g : n → ι)
    (c₀ : ι → ℝ)
    (hcr : ∀ p q, p ≠ q → ∀ a b : n → ℝ,
      2 * |cross S (cpart g c c₀ p) (cpart g c c₀ q) a b|
        ≤ ε * (geoNorm S (cpart g c c₀ p) a + geoNorm S (cpart g c c₀ q) b)) (v : n → ℝ) :
    Charge S c v
      ≤ (1 + ε * (Fintype.card ι : ℝ)) * ∑ p, Charge S (cpart g c c₀ p) (part g v p) := by
  have hσ : 0 ≤ S / Real.sqrt Real.pi := by positivity
  have hch : ∀ θ : ℝ, charge S c v θ
      ≤ (1 + ε * (Fintype.card ι : ℝ)) * ∑ p, charge S (cpart g c c₀ p) (part g v p) θ := by
    intro θ
    have h := (abs_le.mp (norm_packets hS hε c g c₀ hcr (cosv c v θ))).2
    have e : NP S c g c₀ (cosv c v θ) = ∑ p, charge S (cpart g c c₀ p) (part g v p) θ := by
      unfold NP
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [part_cosv g c c₀]
      rfl
    rw [e] at h
    have e2 : charge S c v θ = geoNorm S c (cosv c v θ) := rfl
    rw [e2]
    linarith
  have hs : Summable (fun k : ℕ => ∑ p, primeTerm S 0 k
      * charge S (cpart g c c₀ p) (part g v p) (Real.log k / 2)) :=
    summable_sum fun p _ => summable_charge hS _ _
  have hle : ∑' k : ℕ, primeTerm S 0 k * charge S c v (Real.log k / 2)
      ≤ ∑' k : ℕ, (1 + ε * (Fintype.card ι : ℝ)) * ∑ p, primeTerm S 0 k
          * charge S (cpart g c c₀ p) (part g v p) (Real.log k / 2) :=
    Summable.tsum_le_tsum
      (fun k => by
        have := mul_le_mul_of_nonneg_left (hch (Real.log k / 2)) (primeTerm_zero_nonneg S k)
        rw [← Finset.mul_sum]
        linarith)
      (summable_charge hS _ _) (hs.mul_left _)
  rw [tsum_mul_left, Summable.tsum_finsetSum fun p _ => summable_charge hS _ _] at hle
  have := mul_le_mul_of_nonneg_left hle hσ
  unfold Charge
  rw [Finset.mul_sum] at this
  simp_rw [← Finset.mul_sum] at this ⊢
  linarith

/-! ### The poles and the archimedean place -/

/-- **The poles of the block**, by `X = Σ_p X_p` and `X² ≤ K·Σ_p X_p²`. -/
theorem pole_packets {S r : ℝ} (hS : 0 < S) (hr : 0 ≤ r) (c : n → ℝ) (g : n → ι) (c₀ : ι → ℝ)
    (hc : ∀ i, |c i - c₀ (g i)| ≤ r) (v : n → ℝ) :
    |∑ i, ∑ j, v i * v j * geo S c i j * poleTerm S ((c i + c j) / 2)|
      ≤ (Fintype.card ι : ℝ) / 2 * (Pmax S r (Fintype.card n) * NP S c g c₀ v) := by
  rw [pole_form hS, GG_part S c g c₀, GG_part S c g c₀]
  simp_rw [part_cosv g c c₀, part_sinv g c c₀]
  set e : ℝ := Real.exp (1 / (4 * S ^ 2)) with he
  have he0 : 0 < e := Real.exp_pos _
  have hK0 : (0 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
  have hpt : ∀ p, 4 * e * GG S (cpart g c c₀ p)
        (cosv (cpart g c c₀ p) (part g v p) (1 / (2 * S ^ 2))) 0 ^ 2
        ≤ Pmax S r (Fintype.card n) * geoNorm S (cpart g c c₀ p) (part g v p)
      ∧ 4 * e * GG S (cpart g c c₀ p)
        (sinv (cpart g c c₀ p) (part g v p) (1 / (2 * S ^ 2))) 0 ^ 2
        ≤ Pmax S r (Fintype.card n) * geoNorm S (cpart g c c₀ p) (part g v p) := by
    intro p
    obtain ⟨h1, h2⟩ := pole_point_le hS hr (cpart g c c₀ p) (part g v p) (c₀ p)
      (cpart_window hr c g c₀ hc p)
    have h3 := mul_le_mul_of_nonneg_right (poleCoef_le hS hr (c₀ p) (Fintype.card n))
      (geoNorm_nonneg hS (cpart g c c₀ p) (part g v p))
    exact ⟨h1.trans h3, h2.trans h3⟩
  have hsq : ∀ f : ι → ℝ, (∀ p, 4 * e * f p ^ 2
        ≤ Pmax S r (Fintype.card n) * geoNorm S (cpart g c c₀ p) (part g v p)) →
      4 * e * (∑ p, f p) ^ 2
        ≤ (Fintype.card ι : ℝ) * (Pmax S r (Fintype.card n) * NP S c g c₀ v) := by
    intro f hf
    have h1 : (∑ p, f p) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ p, f p ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset ι)) (f := f)
      rwa [Finset.card_univ] at this
    have h2 : ∑ p, 4 * e * f p ^ 2
        ≤ ∑ p, Pmax S r (Fintype.card n) * geoNorm S (cpart g c c₀ p) (part g v p) :=
      Finset.sum_le_sum fun p _ => hf p
    rw [← Finset.mul_sum, ← Finset.mul_sum] at h2
    have h3 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 4 * e by positivity)
    have h4 := mul_le_mul_of_nonneg_left h2 hK0
    unfold NP
    linarith
  have hX := hsq _ fun p => (hpt p).1
  have hY := hsq _ fun p => (hpt p).2
  have hX0 : 0 ≤ 4 * e * (∑ p, GG S (cpart g c c₀ p)
      (cosv (cpart g c c₀ p) (part g v p) (1 / (2 * S ^ 2))) 0) ^ 2 := by positivity
  have hY0 : 0 ≤ 4 * e * (∑ p, GG S (cpart g c c₀ p)
      (sinv (cpart g c c₀ p) (part g v p) (1 / (2 * S ^ 2))) 0) ^ 2 := by positivity
  rw [abs_le]
  constructor <;> linarith

/-- **The archimedean place of the block**, by `G = Σ_p G_p` and `G² ≤ K·Σ_p G_p²`. -/
theorem arch_packets {S r D' a : ℝ} (hS : 0 < S) (hr : 0 ≤ r) (c : n → ℝ) (g : n → ι)
    (c₀ : ι → ℝ) (hc : ∀ i, |c i - c₀ (g i)| ≤ r)
    (hD : 4 * Real.sqrt 2 * lam S r (Fintype.card n) ≤ D') (ha : 2 ≤ a)
    (hah : ∀ p, a ≤ c₀ p - D' * S) (v : n → ℝ) :
    1 / (2 * Real.pi)
        * ((Real.log (a / 2) - 1 / a) * (S * Real.sqrt Real.pi * geoNorm S c v)
          - (Real.log (a / 2) - 1 / a + aPsi + 1)
            * ((Fintype.card ι : ℝ) * (tailM S r D' (Fintype.card n) * NP S c g c₀ v)
              * Real.sqrt (Real.pi / (1 / (2 * S ^ 2)))))
      ≤ ∑ i, ∑ j, v i * v j * Real.exp (-((c i - c j) / 2) ^ 2 / S ^ 2)
          * archTerm S ((c i + c j) / 2) := by
  have hK0 : (0 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
  have ht := tailM_nonneg S r D' (Fintype.card n)
  have hD0 : 0 ≤ D' * S :=
    mul_nonneg (le_trans (mul_nonneg (by positivity) (lam_nonneg hS hr _)) hD) hS.le
  have h := arch_weight_fam (S := S) (a := a) hS ha
    (fun p : ι => (Fintype.card ι : ℝ)
      * (tailM S r D' (Fintype.card n) * geoNorm S (cpart g c c₀ p) (part g v p))) c₀
    (fun p => mul_nonneg hK0 (mul_nonneg ht (geoNorm_nonneg hS _ _)))
    (fun p : n × n => v p.1 * v p.2 * Real.exp (-((c p.1 - c p.2) / 2) ^ 2 / S ^ 2))
    (fun p : n × n => (c p.1 + c p.2) / 2)
    (fun r => by rw [GG_sq hS]; exact sq_nonneg _)
    (fun ρ hρ => by
      rw [GG_sq hS, GG_part S c g c₀]
      have h1 : (∑ p, GG S (cpart g c c₀ p) (part g v p) ρ) ^ 2
          ≤ (Fintype.card ι : ℝ) * ∑ p, GG S (cpart g c c₀ p) (part g v p) ρ ^ 2 := by
        have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset ι))
          (f := fun p => GG S (cpart g c c₀ p) (part g v p) ρ)
        rwa [Finset.card_univ] at this
      refine h1.trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p _ => ?_
      have h2 := GG_far_le hS hr (cpart g c c₀ p) (part g v p) (c₀ p)
        (cpart_window hr c g c₀ hc p) hD ρ
        (by have := hah p; rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith)
      calc (Fintype.card ι : ℝ) * GG S (cpart g c c₀ p) (part g v p) ρ ^ 2
          ≤ (Fintype.card ι : ℝ) * (tailM S r D' (Fintype.card n)
              * geoNorm S (cpart g c c₀ p) (part g v p)
              * Real.exp (-(1 / (2 * S ^ 2)) * (ρ - c₀ p) ^ 2)) :=
            mul_le_mul_of_nonneg_left h2 hK0
        _ = _ := by ring)
  have hsum : ∑ p : n × n, v p.1 * v p.2 * Real.exp (-((c p.1 - c p.2) / 2) ^ 2 / S ^ 2)
      = geoNorm S c v := by
    unfold geoNorm
    rw [Fintype.sum_prod_type, qf_geo]
  have hM : ∑ p : ι, (Fintype.card ι : ℝ)
        * (tailM S r D' (Fintype.card n) * geoNorm S (cpart g c c₀ p) (part g v p))
      = (Fintype.card ι : ℝ) * (tailM S r D' (Fintype.card n) * NP S c g c₀ v) := by
    unfold NP
    rw [← Finset.mul_sum, ← Finset.mul_sum]
  rw [hsum, hM, Fintype.sum_prod_type] at h
  exact h

/-! ### The two thresholds, with a free parameter -/

/-- Beyond a gap tuned by `G`, the weight of the cross term is at most `(dx! + dy!)/G`. -/
theorem eps_le_gen {S r : ℝ} (hS : 0 < S) (hr : 0 ≤ r) (dx dy : ℕ) {δ G : ℝ} (hG : 0 < G)
    (hδ : 2 * (lam S r dx + lam S r dy) + (lam S r dx * lam S r dy + G) + 1 ≤ |δ|) :
    eps S r dx dy δ ≤ Fd dx dy / G := by
  have hlx := lam_nonneg hS hr dx
  have hly := lam_nonneg hS hr dy
  have hF := Fd_ge dx dy
  have hq := quad_gap (g := |δ|) (Λ := lam S r dx + lam S r dy)
    (t := lam S r dx * lam S r dy + G) (by linarith)
    (by nlinarith [mul_nonneg hlx hly]) hδ
  have hexp : gapE S r dx dy δ ≤ Real.exp (-G) := by
    unfold gapE
    rw [Real.exp_le_exp, ← sq_abs δ]
    linarith
  have hinv := exp_neg_le_inv hG
  change gapE S r dx dy δ * Fd dx dy ≤ Fd dx dy / G
  calc gapE S r dx dy δ * Fd dx dy ≤ 1 / G * Fd dx dy :=
        mul_le_mul_of_nonneg_right (hexp.trans hinv) (by linarith)
    _ = Fd dx dy / G := by ring

/-- The archimedean tail of a packet, with a cut tuned by `G`. -/
theorem tail_le_gen {S r : ℝ} (hS : 0 < S) (hr : 0 ≤ r) (d : ℕ) {D G : ℝ} (hG : 0 < G)
    (hD : 4 * Real.sqrt 2 * lam S r d + lam S r d ^ 2 + G + 1 ≤ D) :
    tailM S r D d * Real.sqrt (Real.pi / (1 / (2 * S ^ 2)))
      ≤ (d.factorial : ℝ) / G * (2 * S * Real.sqrt Real.pi) := by
  set l := lam S r d with hl
  have hl0 : 0 ≤ l := lam_nonneg hS hr d
  have hF0 : (0 : ℝ) < (d.factorial : ℝ) := by exact_mod_cast d.factorial_pos
  have hq := quad_gap (g := D) (Λ := 2 * Real.sqrt 2 * l) (t := l ^ 2 + G) (by positivity)
    (by positivity) (by linarith)
  have hexp : Real.exp (l ^ 2 - D * (D / 2 - 2 * Real.sqrt 2 * l)) ≤ 1 / G := by
    have h1 : Real.exp (l ^ 2 - D * (D / 2 - 2 * Real.sqrt 2 * l)) ≤ Real.exp (-G) :=
      Real.exp_le_exp.mpr (by linarith)
    exact h1.trans (exp_neg_le_inv hG)
  have hsqrt : Real.sqrt (Real.pi / (1 / (2 * S ^ 2))) ≤ 2 * S * Real.sqrt Real.pi := by
    rw [show Real.pi / (1 / (2 * S ^ 2)) = 2 * S ^ 2 * Real.pi by field_simp]
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le]
    nlinarith [mul_pos (pow_pos hS 2) Real.pi_pos]
  unfold tailM
  rw [← hl]
  calc (d.factorial : ℝ) * Real.exp (l ^ 2 - D * (D / 2 - 2 * Real.sqrt 2 * l))
        * Real.sqrt (Real.pi / (1 / (2 * S ^ 2)))
      ≤ (d.factorial : ℝ) * (1 / G) * (2 * S * Real.sqrt Real.pi) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hexp hF0.le) hsqrt (Real.sqrt_nonneg _)
          (by positivity)
    _ = (d.factorial : ℝ) / G * (2 * S * Real.sqrt Real.pi) := by ring

/-! ### The constants for `K` packets -/

/-- **The gap** between two windows, for at most `Kb` packets in a block of `N` terms. -/
def GapP (S r : ℝ) (N : ℕ) (Kb : ℝ) : ℝ :=
  S * Real.sqrt 2
    * (2 * (lam S r N + lam S r N)
      + (lam S r N * lam S r N + (4 * Kb * (N.factorial : ℝ) + 1)) + 1)

/-- The near/far cut. -/
def CutP (S r : ℝ) (N : ℕ) (Kb : ℝ) : ℝ :=
  4 * Real.sqrt 2 * lam S r N + lam S r N ^ 2 + (8 * Kb * (N.factorial : ℝ) + 1) + 1

/-- The constant that the archimedean place must dominate. -/
def KcP (S r : ℝ) (N : ℕ) (Kb : ℝ) : ℝ :=
  Kb / 2 * Pmax S r N + 3 / 2 * (S / (2 * Real.sqrt Real.pi) * |Real.log Real.pi|)
    + 3 / 2 * Cch S r N

/-- The threshold of the logarithm. -/
def LstarP (S r : ℝ) (N : ℕ) (Kb : ℝ) : ℝ :=
  aPsi + 1 + 8 * Real.pi * KcP S r N Kb / (S * Real.sqrt Real.pi)

/-- **The height** for at most `Kb` packets of radius `r` in a block of `N` terms. -/
def HeightP (S r : ℝ) (N : ℕ) (Kb : ℝ) : ℝ :=
  CutP S r N Kb * S + 2 * Real.exp (LstarP S r N Kb + 1 / 2)

lemma KcP_nonneg {S : ℝ} (hS : 0 < S) (r : ℝ) (N : ℕ) {Kb : ℝ} (hKb : 0 ≤ Kb) :
    0 ≤ KcP S r N Kb := by
  unfold KcP
  have h1 := mul_nonneg (div_nonneg hKb (by norm_num : (0 : ℝ) ≤ 2)) (Pmax_nonneg S r N)
  have h3 : 0 ≤ S / (2 * Real.sqrt Real.pi) * |Real.log Real.pi| := by positivity
  have h4 := Cch_nonneg hS r N
  linarith

lemma LstarP_nonneg {S : ℝ} (hS : 0 < S) (r : ℝ) (N : ℕ) {Kb : ℝ} (hKb : 0 ≤ Kb) :
    0 ≤ LstarP S r N Kb := by
  unfold LstarP
  have h1 := binet_aPsi_nonneg
  have h2 : 0 ≤ 8 * Real.pi * KcP S r N Kb / (S * Real.sqrt Real.pi) :=
    div_nonneg (mul_nonneg (by positivity) (KcP_nonneg hS r N hKb)) (by positivity)
  linarith

/-! ### The form on `K` packets -/

/-- **The prime form on a block made of far-apart tight packets**, bounded below by the sum of
the norms of the packets. All signs, no hypothesis on the zeros. -/
theorem form_packets_ge {S r D' a ε Kb : ℝ} (hS : 0 < S) (hr : 0 ≤ r) (c : n → ℝ)
    (g : n → ι) (c₀ : ι → ℝ) (hc : ∀ i, |c i - c₀ (g i)| ≤ r)
    (hK : (Fintype.card ι : ℝ) ≤ Kb) (hε : 0 ≤ ε) (hεK : ε * Kb ≤ 1 / 2)
    (hcr : ∀ p q, p ≠ q → ∀ a b : n → ℝ,
      2 * |cross S (cpart g c c₀ p) (cpart g c c₀ q) a b|
        ≤ ε * (geoNorm S (cpart g c c₀ p) a + geoNorm S (cpart g c c₀ q) b))
    (hD : 4 * Real.sqrt 2 * lam S r (Fintype.card n) ≤ D') (ha : 2 ≤ a)
    (hah : ∀ p, a ≤ c₀ p - D' * S) (hL : 0 ≤ Real.log (a / 2) - 1 / a)
    (htail : Kb * (tailM S r D' (Fintype.card n) * Real.sqrt (Real.pi / (1 / (2 * S ^ 2))))
      ≤ S * Real.sqrt Real.pi / 4) (v : n → ℝ) :
    (S * Real.sqrt Real.pi / (8 * Real.pi) * (Real.log (a / 2) - 1 / a - aPsi - 1)
        - KcP S r (Fintype.card n) Kb) * NP S c g c₀ v
      ≤ quad (primeMatrix S c) v := by
  set P : ℝ := NP S c g c₀ v with hP
  have hP0 : 0 ≤ P := NP_nonneg hS c g c₀ v
  have hK0 : (0 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
  have hKb0 : 0 ≤ Kb := hK0.trans hK
  set Nt : ℝ := geoNorm S c v with hNt
  have hεc : ε * (Fintype.card ι : ℝ) ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left hK hε).trans hεK
  -- the norm of the block
  have hnp := abs_le.mp (norm_packets hS hε c g c₀ hcr v)
  rw [← hP, ← hNt] at hnp
  have hmul : ε * (Fintype.card ι : ℝ) * P ≤ 1 / 2 * P := mul_le_mul_of_nonneg_right hεc hP0
  have hNge : P / 2 ≤ Nt := by linarith [hnp.1]
  have hNle : Nt ≤ 3 / 2 * P := by linarith [hnp.2]
  -- the prime charge
  have hCh : Charge S c v ≤ 3 / 2 * (Cch S r (Fintype.card n) * P) := by
    have h := Charge_packets_le hS hε c g c₀ hcr v
    have h1 : ∑ p, Charge S (cpart g c c₀ p) (part g v p)
        ≤ ∑ p, Cch S r (Fintype.card n) * geoNorm S (cpart g c c₀ p) (part g v p) :=
      Finset.sum_le_sum fun p _ =>
        Charge_tight_le hS hr (cpart g c c₀ p) (part g v p) (c₀ p)
          (cpart_window hr c g c₀ hc p)
    rw [← Finset.mul_sum] at h1
    have h1' : ∑ p, Charge S (cpart g c c₀ p) (part g v p) ≤ Cch S r (Fintype.card n) * P := h1
    have h2 : 0 ≤ ∑ p, Charge S (cpart g c c₀ p) (part g v p) :=
      Finset.sum_nonneg fun p _ => Charge_nonneg hS _ _
    nlinarith [mul_nonneg (sub_nonneg.mpr hεc) h2]
  -- the poles
  have hpole : -(Kb / 2 * (Pmax S r (Fintype.card n) * P))
      ≤ ∑ i, ∑ j, v i * v j * geo S c i j * poleTerm S ((c i + c j) / 2) := by
    have h := (abs_le.mp (pole_packets hS hr c g c₀ hc v)).1
    rw [← hP] at h
    have h1 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hK (by norm_num : (0 : ℝ) ≤ 2))
      (mul_nonneg (Pmax_nonneg S r (Fintype.card n)) hP0)
    linarith
  -- the archimedean place
  set L : ℝ := Real.log (a / 2) - 1 / a with hLd
  set q : ℝ := S * Real.sqrt Real.pi with hq
  have hq0 : 0 < q := by positivity
  have hLb : 0 ≤ L + aPsi + 1 := by linarith [binet_aPsi_nonneg]
  have harch := arch_packets hS hr c g c₀ hc hD ha hah v
  rw [← hLd, ← hq, ← hNt, ← hP] at harch
  have hA1 : L * (q * (P / 2)) ≤ L * (q * Nt) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hNge hq0.le) hL
  have hts : 0 ≤ tailM S r D' (Fintype.card n) * Real.sqrt (Real.pi / (1 / (2 * S ^ 2))) :=
    mul_nonneg (tailM_nonneg _ _ _ _) (Real.sqrt_nonneg _)
  have hT : (Fintype.card ι : ℝ) * (tailM S r D' (Fintype.card n) * P)
        * Real.sqrt (Real.pi / (1 / (2 * S ^ 2)))
      ≤ q / 4 * P := by
    have h1 := mul_le_mul_of_nonneg_right hK hts
    have h2 := mul_le_mul_of_nonneg_right (h1.trans htail) hP0
    linarith
  have hA2 := mul_le_mul_of_nonneg_left hT hLb
  have hπ : (0 : ℝ) < 1 / (2 * Real.pi) := by positivity
  have harch' : 1 / (2 * Real.pi) * (L * (q * (P / 2)) - (L + aPsi + 1) * (q / 4 * P))
      ≤ ∑ i, ∑ j, v i * v j * Real.exp (-((c i - c j) / 2) ^ 2 / S ^ 2)
          * archTerm S ((c i + c j) / 2) :=
    le_trans (mul_le_mul_of_nonneg_left (by linarith) hπ.le) harch
  have hcoef : 1 / (2 * Real.pi) * (L * (q * (P / 2)) - (L + aPsi + 1) * (q / 4 * P))
      = q / (8 * Real.pi) * (L - aPsi - 1) * P := by
    field_simp
    ring
  rw [hcoef] at harch'
  -- the smooth part and the form
  have hlis := smooth_split S c v
  rw [← hNt] at hlis
  have hlog : S / (2 * Real.sqrt Real.pi) * Real.log Real.pi * Nt
      ≤ 3 / 2 * (S / (2 * Real.sqrt Real.pi) * |Real.log Real.pi|) * P := by
    have h0 : 0 ≤ S / (2 * Real.sqrt Real.pi) := by positivity
    have hNt0 : 0 ≤ Nt := by linarith
    have h1 : S / (2 * Real.sqrt Real.pi) * Real.log Real.pi * Nt
        ≤ S / (2 * Real.sqrt Real.pi) * |Real.log Real.pi| * Nt :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_abs_self _) h0) hNt0
    have h2 := mul_le_mul_of_nonneg_left hNle
      (show 0 ≤ S / (2 * Real.sqrt Real.pi) * |Real.log Real.pi| by positivity)
    linarith
  have hquad := quad_ge_charge hS c v
  unfold KcP
  linarith

/-- **Any number of tight packets, pairwise far apart, above the height, with an explicit
margin**: the prime form dominates `S√π/(72π)` times the geometric norm, on every signed demand
of the block. No hypothesis on the zeros. -/
theorem packets_margin {S r Kb : ℝ} (hS : 0 < S) (hr : 0 ≤ r) (c : n → ℝ) (g : n → ι)
    (c₀ : ι → ℝ) (hc : ∀ i, |c i - c₀ (g i)| ≤ r) (hK : (Fintype.card ι : ℝ) ≤ Kb)
    (hgap : ∀ p q, p ≠ q → GapP S r (Fintype.card n) Kb ≤ |c₀ p - c₀ q|)
    (hh : ∀ p, HeightP S r (Fintype.card n) Kb ≤ c₀ p) (v : n → ℝ) :
    S * Real.sqrt Real.pi / (72 * Real.pi) * geoNorm S c v ≤ quad (primeMatrix S c) v := by
  set N := Fintype.card n with hN
  have hKb0 : 0 ≤ Kb := (Nat.cast_nonneg (Fintype.card ι)).trans hK
  have hl := lam_nonneg hS hr N
  have hF0 : (0 : ℝ) < (N.factorial : ℝ) := by exact_mod_cast N.factorial_pos
  have hσ : 0 < S * Real.sqrt 2 := by positivity
  have hA0 : 0 ≤ Kb * (N.factorial : ℝ) := mul_nonneg hKb0 hF0.le
  have hG1 : 0 < 4 * Kb * (N.factorial : ℝ) + 1 := by nlinarith
  have hG2 : 0 < 8 * Kb * (N.factorial : ℝ) + 1 := by nlinarith
  -- the gap
  set ε : ℝ := Fd N N / (4 * Kb * (N.factorial : ℝ) + 1) with hε
  have hε0 : 0 ≤ ε := div_nonneg (by linarith [Fd_ge N N]) hG1.le
  have hεK : ε * Kb ≤ 1 / 2 := by
    rw [hε, div_mul_eq_mul_div, div_le_iff₀ hG1]
    unfold Fd
    linarith
  have hcr : ∀ p q, p ≠ q → ∀ a b : n → ℝ,
      2 * |cross S (cpart g c c₀ p) (cpart g c c₀ q) a b|
        ≤ ε * (geoNorm S (cpart g c c₀ p) a + geoNorm S (cpart g c c₀ q) b) := by
    intro p q hpq a b
    have h1 := cross_eps hS hr (cpart g c c₀ p) (cpart g c c₀ q) (c₀ p) (c₀ q)
      (cpart_window hr c g c₀ hc p) (cpart_window hr c g c₀ hc q) a b
    have h2 : eps S r N N ((c₀ p - c₀ q) / (S * Real.sqrt 2)) ≤ ε := by
      refine eps_le_gen hS hr N N hG1 ?_
      rw [abs_div, abs_of_pos hσ, le_div_iff₀ hσ]
      have := hgap p q hpq
      unfold GapP at this
      linarith
    have h3 := mul_le_mul_of_nonneg_right h2
      (add_nonneg (geoNorm_nonneg hS (cpart g c c₀ p) a) (geoNorm_nonneg hS (cpart g c c₀ q) b))
    exact h1.trans h3
  -- the cut
  set D' : ℝ := CutP S r N Kb with hD'
  have hDfull : 4 * Real.sqrt 2 * lam S r N + lam S r N ^ 2
      + (8 * Kb * (N.factorial : ℝ) + 1) + 1 ≤ D' := le_of_eq rfl
  have hD : 4 * Real.sqrt 2 * lam S r N ≤ D' := by nlinarith [sq_nonneg (lam S r N)]
  set q : ℝ := S * Real.sqrt Real.pi with hq
  have hq0 : 0 < q := by positivity
  have htail : Kb * (tailM S r D' N * Real.sqrt (Real.pi / (1 / (2 * S ^ 2)))) ≤ q / 4 := by
    have h1 := tail_le_gen hS hr N hG2 hDfull
    have h2 := mul_le_mul_of_nonneg_left h1 hKb0
    refine h2.trans ?_
    rw [show Kb * ((N.factorial : ℝ) / (8 * Kb * (N.factorial : ℝ) + 1)
        * (2 * S * Real.sqrt Real.pi))
      = Kb * (N.factorial : ℝ) * (2 * q) / (8 * Kb * (N.factorial : ℝ) + 1) by rw [hq]; ring,
      div_le_iff₀ hG2]
    nlinarith [mul_nonneg hA0 hq0.le]
  -- the height
  set Ls : ℝ := LstarP S r N Kb with hLs
  have hLs0 : 0 ≤ Ls := LstarP_nonneg hS r N hKb0
  set a : ℝ := 2 * Real.exp (Ls + 1 / 2) with ha
  have hE : 1 ≤ Real.exp (Ls + 1 / 2) := Real.one_le_exp (by linarith)
  have ha2 : 2 ≤ a := by rw [ha]; linarith
  have hah : ∀ p, a ≤ c₀ p - D' * S := by
    intro p
    have := hh p
    unfold HeightP at this
    linarith
  have hlog : Real.log (a / 2) = Ls + 1 / 2 := by
    rw [ha, show 2 * Real.exp (Ls + 1 / 2) / 2 = Real.exp (Ls + 1 / 2) by ring, Real.log_exp]
  have hinv : 1 / a ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) ha2
  have hLL : Ls ≤ Real.log (a / 2) - 1 / a := by rw [hlog]; linarith
  have h := form_packets_ge hS hr c g c₀ hc hK hε0 hεK hcr hD ha2 hah (hLs0.trans hLL)
    htail v
  have h1 : q / (8 * Real.pi) * (Ls - aPsi - 1) = KcP S r N Kb := by
    rw [hLs]; unfold LstarP
    rw [← hq]
    field_simp
    ring
  -- the gain of the logarithm over its threshold
  have ha3 : 3 ≤ a := by rw [ha]; linarith [Real.add_one_le_exp (Ls + 1 / 2)]
  have hinv3 : 1 / a ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) ha3
  have hgain : Ls + 1 / 6 ≤ Real.log (a / 2) - 1 / a := by rw [hlog]; linarith
  have hc8 : (0 : ℝ) < q / (8 * Real.pi) := by positivity
  have hcoef : q / (48 * Real.pi)
      ≤ q / (8 * Real.pi) * (Real.log (a / 2) - 1 / a - aPsi - 1) - KcP S r N Kb := by
    have h2 := mul_le_mul_of_nonneg_left hgain hc8.le
    have e : q / (48 * Real.pi) = q / (8 * Real.pi) * (1 / 6) := by ring
    rw [e]
    linarith
  -- the sum of the packet norms against the norm of the block
  have hP0 := NP_nonneg hS c g c₀ v
  have hεc : ε * (Fintype.card ι : ℝ) ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left hK hε0).trans hεK
  have hnp := (abs_le.mp (norm_packets hS hε0 c g c₀ hcr v)).2
  have hmul := mul_le_mul_of_nonneg_right hεc hP0
  have hNP : 2 / 3 * geoNorm S c v ≤ NP S c g c₀ v := by linarith
  calc q / (72 * Real.pi) * geoNorm S c v
      = q / (48 * Real.pi) * (2 / 3 * geoNorm S c v) := by ring
    _ ≤ q / (48 * Real.pi) * NP S c g c₀ v := mul_le_mul_of_nonneg_left hNP (by positivity)
    _ ≤ (q / (8 * Real.pi) * (Real.log (a / 2) - 1 / a - aPsi - 1) - KcP S r N Kb)
        * NP S c g c₀ v := mul_le_mul_of_nonneg_right hcoef hP0
    _ ≤ _ := h


end Topimatic.IntermediateBlocks

