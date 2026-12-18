/- Second Hand (cycle C, reception) and the return; edge served: A10 (soundness of a checked reading), with T15 for the panels of Alicia's Hand; read at AF through T1 (❤ = ♡ ⇔ RH).
Principal attachment: A10; location: Proof.
Used by the 33 anchors: none. -/
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_72_ShrinksCode

/-! # The boxes of the evaluator of the kernel shrink, and the converse without hypothesis

* `kernel_shrinks`: `kernelEvaluator.Shrinks`;
* **`publicProver_kernel_covers_iff_RH`**: the public prover of the kernel covers every
  occurrence if and only if the Riemann hypothesis holds. No hypothesis is left.

What it does not say: it does not prove the Riemann hypothesis; it gives no bound on the rank at
which an occurrence is covered; it does not say that the engine, as written, terminates on every
occurrence. No `sorry`, no `axiom`. -/

namespace Topimatic.PublicProver
open BoxCheck Filter Topology ScaledPieces

theorem absSum_step_le {w a t : ℚ} (hw : 0 < w) (hat : a ≤ t) {n : ℕ} (hn : 0 < n) {s : ℕ}
    (hs : s < 4) :
    absSum (qc (sideData w a t n s).2.2.1 (sideData w a t n s).2.2.2) ≤
      (2 * (w : ℝ) + (t - a)) / n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hwR : (0 : ℝ) < w := by exact_mod_cast hw
  have hat' : (a : ℝ) ≤ t := by exact_mod_cast hat
  have hatR : (0 : ℝ) ≤ (t : ℝ) - a := by linarith
  have b1 : (2 * (w : ℝ)) / n ≤ (2 * (w : ℝ) + (t - a)) / n :=
    div_le_div_of_nonneg_right (by linarith) hnR.le
  have b2 : ((t : ℝ) - a) / n ≤ (2 * (w : ℝ) + (t - a)) / n :=
    div_le_div_of_nonneg_right (by linarith) hnR.le
  interval_cases s <;> simp only [sideData, absSum, qc] <;> push_cast <;>
    simp only [abs_zero, add_zero, zero_add, abs_div, abs_neg, Nat.abs_cast] <;>
    first
    | (rw [abs_of_pos (by positivity : (0 : ℝ) < 2 * w)]; exact b1)
    | (rw [abs_of_nonneg hatR]; exact b2)

/-- The magnitudes of a point of the rectangle. -/
theorem absC_aux {w a t : ℚ} {z : ℂ} (h1 : (1 / 2 - w : ℝ) ≤ z.re)
    (h2 : z.re ≤ 1 / 2 + w) (h3 : (a : ℝ) ≤ z.im) (h4 : z.im ≤ t) (ha : (0 : ℝ) ≤ a) :
    absSum z ≤ 1 / 2 + w + t ∧ absSum (z - 1) ≤ 1 / 2 + w + t := by
  have him : |z.im| ≤ t := by rw [abs_of_nonneg (by linarith)]; exact h4
  refine ⟨?_, ?_⟩
  · unfold absSum
    have : |z.re| ≤ 1 / 2 + w := abs_le.mpr ⟨by linarith, h2⟩
    linarith
  · unfold absSum
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
    have : |z.re - 1| ≤ 1 / 2 + w := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith

/-- The argument of an exponential stays below its squaring bound. -/
theorem exp_arg_lt {z : ℂ} {A : ℝ} {b N k : ℕ} (hz : absSum z ≤ A) (hb1 : 1 ≤ b) (hbN : b ≤ N)
    (hk : 2 * A * Real.log N < 2 ^ k) :
    |(-z * (Real.log b : ℂ)).re| + |(-z * (Real.log b : ℂ)).im| < 2 ^ k := by
  have hlb : Real.log b ≤ Real.log N :=
    Real.log_le_log (by exact_mod_cast hb1) (by exact_mod_cast hbN)
  have hlb0 : 0 ≤ Real.log b := Real.log_nonneg (by exact_mod_cast hb1)
  have e1 := abs_re_mul_le (-z) (Real.log b : ℂ)
  have e2 := abs_im_mul_le (-z) (Real.log b : ℂ)
  have eL : absSum (Real.log b : ℂ) = Real.log b := by
    simp only [absSum, Complex.ofReal_re, Complex.ofReal_im, abs_zero, add_zero,
      abs_of_nonneg hlb0]
  have eN : absSum (-z) = absSum z := by
    simp only [absSum, Complex.neg_re, Complex.neg_im, abs_neg]
  rw [eL, eN] at e1 e2
  have hz0 := absSum_nonneg z
  have h1 : absSum z * Real.log b ≤ A * Real.log N := mul_le_mul hz hlb hlb0 (hz0.trans hz)
  have h2 : 2 * A * Real.log N = 2 * (A * Real.log N) := by ring
  rw [h2] at hk
  linarith

/-- **One slice of a cut**, under the choices of the parameters of `kernel_shrinks`. -/
theorem slice_of_bounds {w a t ε : ℚ} {kk Q N m k k₀ k₁ s c : ℕ} {τ d0 d1 : ℝ}
    (hw : 0 < w) (hat : a ≤ t) (haR : (0 : ℝ) ≤ a) (hm0 : 0 < m) (hs : s < 4) (hc : c < m)
    (hN : 1 ≤ N) (hεR : (0 : ℝ) < ε)
    (hLm : (2 * (w : ℝ) + (t - a)) / ((m * sliceLen : ℕ) : ℝ) ≤ τ)
    (hτd : τ ≤ 2 * min d0 d1) (hτ16 : τ ≤ 1 / 16) (hτN : τ ≤ 1 / (Real.log N + 1))
    (hk₀ : 2 * (1 / 2 + w + t) * Real.log N < 2 ^ k₀)
    (hk₁ : 2 * (2 * (w : ℝ) + (t - a)) * Real.log N < 2 ^ k₁)
    (hkkR : (w : ℝ) + 2 ≤ kk) (hQ : Q = ⌈(1 / 2 + w : ℝ)⌉₊ + 2 * kk)
    (hER : ∑ q' ∈ Finset.Icc 2 Q, epsReal2 kk N q' (1 / 2 + w + t + 5 / 4)
      (1 / 2 + w + t + 5 / 4) ≤ ε / 128)
    (hd0 : ∀ d, 0 ≤ d → d ≤ d0 → ∀ z ∈ (Set.Icc (1 / 2 - (w : ℝ)) (1 / 2 + w)) ×ℂ
      (Set.Icc (a : ℝ) t), smallPart (List.range' 1 (N - 1)) (2 * kk) N 0 d z ≤ ε / 8)
    (hd1 : ∀ d, 0 ≤ d → d ≤ d1 → ∀ z ∈ (Set.Icc (1 / 2 - (w : ℝ)) (1 / 2 + w)) ×ℂ
      (Set.Icc (a : ℝ) t), smallPart (List.range' 1 (N - 1)) (2 * kk) N 1 d z ≤ ε / 8) :
    ∀ᶠ p in idxF,
      sideTests (prAt N kk k₀ k₁ p) sliceLen
        ((sideData w a t (m * sliceLen) s).1 +
          ((c * sliceLen : ℕ) : ℚ) * (sideData w a t (m * sliceLen) s).2.2.1)
        ((sideData w a t (m * sliceLen) s).2.1 +
          ((c * sliceLen : ℕ) : ℚ) * (sideData w a t (m * sliceLen) s).2.2.2)
        (sideData w a t (m * sliceLen) s).2.2.1 (sideData w a t (m * sliceLen) s).2.2.2 = true ∧
      ∀ q ∈ sidePanels (prAt N kk k₀ k₁ p) k sliceLen
        ((sideData w a t (m * sliceLen) s).1 +
          ((c * sliceLen : ℕ) : ℚ) * (sideData w a t (m * sliceLen) s).2.2.1)
        ((sideData w a t (m * sliceLen) s).2.1 +
          ((c * sliceLen : ℕ) : ℚ) * (sideData w a t (m * sliceLen) s).2.2.2)
        (sideData w a t (m * sliceLen) s).2.2.1 (sideData w a t (m * sliceLen) s).2.2.2,
        PanelNarrow k ((ε : ℝ) / 4 + ε / 8 + 2 / 2 ^ k) q := by
  have hwR : (0 : ℝ) < w := by exact_mod_cast hw
  have hatR : (a : ℝ) ≤ t := by exact_mod_cast hat
  have hnpos : 0 < m * sliceLen := Nat.mul_pos hm0 (by decide)
  have hstep0 := absSum_step_le hw hat hnpos hs
  set sd := sideData w a t (m * sliceLen) s with hsd
  set h : ℂ := qc sd.2.2.1 sd.2.2.2 with hh
  have hstep : absSum h ≤ τ := hstep0.trans hLm
  have hhL : absSum h ≤ 2 * (w : ℝ) + (t - a) :=
    hstep0.trans (div_le_self (by linarith) (Nat.one_le_cast.mpr hnpos))
  have hcen : ∀ j : ℕ, j < 16 → (1 / 2 - w : ℝ) ≤ (qc (sd.1 + ((c * sliceLen : ℕ) : ℚ) * sd.2.2.1 + sd.2.2.1 / 2)
      (sd.2.1 + ((c * sliceLen : ℕ) : ℚ) * sd.2.2.2 + sd.2.2.2 / 2) + (j : ℂ) * h).re ∧
      (qc (sd.1 + ((c * sliceLen : ℕ) : ℚ) * sd.2.2.1 + sd.2.2.1 / 2)
        (sd.2.1 + ((c * sliceLen : ℕ) : ℚ) * sd.2.2.2 + sd.2.2.2 / 2) + (j : ℂ) * h).re ≤ 1 / 2 + w ∧
      (a : ℝ) ≤ (qc (sd.1 + ((c * sliceLen : ℕ) : ℚ) * sd.2.2.1 + sd.2.2.1 / 2)
        (sd.2.1 + ((c * sliceLen : ℕ) : ℚ) * sd.2.2.2 + sd.2.2.2 / 2) + (j : ℂ) * h).im ∧
      (qc (sd.1 + ((c * sliceLen : ℕ) : ℚ) * sd.2.2.1 + sd.2.2.1 / 2)
        (sd.2.1 + ((c * sliceLen : ℕ) : ℚ) * sd.2.2.2 + sd.2.2.2 / 2) + (j : ℂ) * h).im ≤ t :=
    fun j hj => centre_bounds (j := j) hw hat hm0 hs hc hj
  have hd : absSum h / 2 ≤ min d0 d1 := by linarith
  have hh0 := absSum_nonneg h
  refine slice_eventually (Q := Q) hN ?_ ?_ ?_ ?_ ?_ ?_ (show (0 : ℝ) < ε / 8 by positivity) ?_
  all_goals try simp only [← hh]
  · intro b hb1 hbN
    have hc0 := hcen 0 (by norm_num)
    simp only [Nat.cast_zero, zero_mul, add_zero] at hc0
    obtain ⟨a1, -⟩ := absC_aux hc0.1 hc0.2.1 hc0.2.2.1 hc0.2.2.2 haR
    exact exp_arg_lt a1 hb1 hbN hk₀
  · intro b hb1 hbN
    exact exp_arg_lt hhL hb1 hbN hk₁
  · linarith
  · have hpos : (0 : ℝ) < Real.log N + 1 := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ N by exact_mod_cast hN)
      linarith
    have h1 : absSum h * (Real.log N + 1) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right (hstep.trans hτN) hpos.le
      rwa [div_mul_cancel₀ _ hpos.ne'] at this
    have e : absSum h / 2 * Real.log N = (absSum h * Real.log N) / 2 := by ring
    rw [e]
    rw [mul_add, mul_one] at h1
    linarith
  · intro j hj
    have := hcen j hj
    linarith [this.1]
  · intro j hj
    have := Nat.le_ceil (1 / 2 + w : ℝ)
    have hQR : (Q : ℝ) = (⌈(1 / 2 + w : ℝ)⌉₊ : ℝ) + 2 * kk := by rw [hQ]; push_cast; ring
    rw [hQR]
    linarith [(hcen j hj).2.1]
  · intro j hj
    obtain ⟨r1, r2, i1, i2⟩ := hcen j hj
    have hzK : (qc (sd.1 + ((c * sliceLen : ℕ) : ℚ) * sd.2.2.1 + sd.2.2.1 / 2)
        (sd.2.1 + ((c * sliceLen : ℕ) : ℚ) * sd.2.2.2 + sd.2.2.2 / 2) + (j : ℂ) * h) ∈
        (Set.Icc (1 / 2 - (w : ℝ)) (1 / 2 + w)) ×ℂ (Set.Icc (a : ℝ) t) :=
      ⟨⟨r1, r2⟩, ⟨i1, i2⟩⟩
    obtain ⟨z1, z2⟩ := absC_aux r1 r2 i1 i2 haR
    have hERz := ER_le kk N Q (A := 1 / 2 + w + t + 5 / 4)
      (c := qc (sd.1 + ((c * sliceLen : ℕ) : ℚ) * sd.2.2.1 + sd.2.2.1 / 2)
        (sd.2.1 + ((c * sliceLen : ℕ) : ℚ) * sd.2.2.2 + sd.2.2.2 / 2) + (j : ℂ) * h)
      (by linarith) (by linarith)
    have hd0' := hd0 (absSum h / 2) (by linarith) (hd.trans (min_le_left _ _)) _ hzK
    have hd1' := hd1 (absSum h / 2) (by linarith) (hd.trans (min_le_right _ _)) _ hzK
    have eq2 : absSum h = 2 * (absSum h / 2) := by ring
    refine ⟨?_, ?_⟩
    · unfold boxReal0
      rw [encReal_eq _ _ _ _ _ _ _ _ eq2]
      linarith
    · unfold boxReal1
      rw [encReal_eq _ _ _ _ _ _ _ _ eq2]
      linarith


/-- **The boxes of the evaluator of the kernel shrink.** -/
theorem kernel_shrinks : kernelEvaluator.Shrinks := by
  intro w a t hw ha hat _ ε hε
  have hεR : (0 : ℝ) < ε := by exact_mod_cast hε
  have hwR : (0 : ℝ) < w := by exact_mod_cast hw
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hatR : (a : ℝ) ≤ t := by exact_mod_cast hat
  -- the order of Euler–Maclaurin and the bound of the abscissa index
  set kk : ℕ := ⌈(w : ℝ)⌉₊ + 2 with hkk
  have hkkR : (w : ℝ) + 2 ≤ kk := by
    rw [hkk]; push_cast; linarith [Nat.le_ceil (w : ℝ)]
  set Q : ℕ := ⌈(1 / 2 + w : ℝ)⌉₊ + 2 * kk with hQ
  -- the cut
  set Am : ℝ := 1 / 2 + w + t + 5 / 4 with hAm
  have hAm0 : 0 ≤ Am := by rw [hAm]; linarith
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    ((ER_tendsto kk Q hAm0).eventually (Iic_mem_nhds (show (0 : ℝ) < ε / 128 by positivity)))
  set N : ℕ := max N₀ 2 with hNdef
  have hN : 1 ≤ N := le_trans (by norm_num) (le_max_right _ _)
  have hER : ∑ q' ∈ Finset.Icc 2 Q, epsReal2 kk N q' Am Am ≤ ε / 128 := hN₀ N (le_max_left _ _)
  set bs : List ℕ := List.range' 1 (N - 1) with hbs
  have hbs1 : ∀ b ∈ bs, 1 ≤ b := fun b hb => (List.mem_range'_1.mp hb).1
  -- the rectangle
  set K : Set ℂ := (Set.Icc (1 / 2 - (w : ℝ)) (1 / 2 + w)) ×ℂ (Set.Icc (a : ℝ) t) with hK
  have hKc : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨d0, d0p, hd0⟩ := smallPart_uniform hKc hbs1 (2 * kk) N 0 hN (show 0 < (ε : ℝ) / 8 by positivity)
  obtain ⟨d1, d1p, hd1⟩ := smallPart_uniform hKc hbs1 (2 * kk) N 1 hN (show 0 < (ε : ℝ) / 8 by positivity)
  -- the number of panels
  set L : ℝ := 2 * w + (t - a) with hL
  have hL0 : 0 < L := by rw [hL]; linarith
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  set τ : ℝ := min (min (2 * min d0 d1) (1 / 16)) (1 / (Real.log N + 1)) with hτ
  have τp : 0 < τ := lt_min (lt_min (by positivity) (by norm_num)) (by positivity)
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (L / (16 * τ))
  set m : ℕ := m₀ + 1 with hm
  have hm0 : 0 < m := Nat.succ_pos _
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
  have hLm : L / ((m * sliceLen : ℕ) : ℝ) ≤ τ := by
    have : ((m * sliceLen : ℕ) : ℝ) = 16 * m := by
      show ((m * 16 : ℕ) : ℝ) = _; push_cast; ring
    rw [this, div_le_iff₀ (by positivity)]
    have h1 : L / (16 * τ) < m := by
      have : (m₀ : ℝ) < m := by exact_mod_cast Nat.lt_succ_self m₀
      linarith
    rw [div_lt_iff₀ (by positivity)] at h1
    nlinarith
  have hnpos : 0 < m * sliceLen := Nat.mul_pos hm0 (by decide)
  refine ⟨m * sliceLen, hnpos, fun kmin => ?_⟩
  -- the squarings of the exponentials
  obtain ⟨k₀, hk₀⟩ := pow_unbounded_of_one_lt (2 * (1 / 2 + w + t) * Real.log N) (by norm_num : (1 : ℝ) < 2)
  obtain ⟨k₁, hk₁⟩ := pow_unbounded_of_one_lt (2 * L * Real.log N) (by norm_num : (1 : ℝ) < 2)
  -- the scale
  obtain ⟨kε, hkε⟩ := pow_unbounded_of_one_lt (16 / (ε : ℝ)) (by norm_num : (1 : ℝ) < 2)
  set k : ℕ := max kmin kε with hk
  have hscale : (2 : ℝ) / 2 ^ k ≤ ε / 8 := by
    have h1 : (2 : ℝ) ^ kε ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) (le_max_right _ _)
    rw [div_le_iff₀ (by positivity)]
    have := (div_lt_iff₀ hεR).mp hkε
    nlinarith
  -- the slices
  have slices := fun s (hs : s < 4) c (hc : c < m) =>
    slice_of_bounds (ε := ε) (k := k) (k₀ := k₀) (k₁ := k₁) (Q := Q) hw hat haR.le hm0 hs hc
      hN hεR hLm ((min_le_left _ _).trans (min_le_left _ _))
      ((min_le_left _ _).trans (min_le_right _ _)) (min_le_right _ _) hk₀ hk₁ hkkR hQ hER hd0 hd1
  -- the extraction of one index
  have allS : ∀ᶠ p in idxF, ∀ s ∈ List.range 4, ∀ c ∈ List.range m,
      sideTests (prAt N kk k₀ k₁ p) sliceLen
        ((sideData w a t (m * sliceLen) s).1 +
          ((c * sliceLen : ℕ) : ℚ) * (sideData w a t (m * sliceLen) s).2.2.1)
        ((sideData w a t (m * sliceLen) s).2.1 +
          ((c * sliceLen : ℕ) : ℚ) * (sideData w a t (m * sliceLen) s).2.2.2)
        (sideData w a t (m * sliceLen) s).2.2.1 (sideData w a t (m * sliceLen) s).2.2.2 = true ∧
      ∀ q ∈ sidePanels (prAt N kk k₀ k₁ p) k sliceLen
        ((sideData w a t (m * sliceLen) s).1 +
          ((c * sliceLen : ℕ) : ℚ) * (sideData w a t (m * sliceLen) s).2.2.1)
        ((sideData w a t (m * sliceLen) s).2.1 +
          ((c * sliceLen : ℕ) : ℚ) * (sideData w a t (m * sliceLen) s).2.2.2)
        (sideData w a t (m * sliceLen) s).2.2.1 (sideData w a t (m * sliceLen) s).2.2.2,
        PanelNarrow k ((ε : ℝ) / 4 + ε / 8 + 2 / 2 ^ k) q :=
    eventually_forall_list _ fun s hs => eventually_forall_list _ fun c hc =>
      slices s (List.mem_range.mp hs) c (List.mem_range.mp hc)
  obtain ⟨p, hS, hpi, hd, hM⟩ :=
    (allS.and ((pi_eventually hε).and (d_pos_eventually.and M_pos_eventually))).exists
  have bound : (ε : ℝ) / 4 + ε / 8 + 2 / 2 ^ k ≤ ε := by linarith
  refine ⟨codeAt w a t (m * sliceLen) k N kk k₀ k₁ p, ?_, rfl, rfl, rfl, rfl, le_max_left _ _,
    hpi.2, hpi.1, ?_⟩
  · show cutOkSliced (codeAt w a t (m * sliceLen) k N kk k₀ k₁ p).params 0 k
      ⟨piLoAt p, piHiAt p⟩ w a t (m * sliceLen)
      (cutPanels (codeAt w a t (m * sliceLen) k N kk k₀ k₁ p).params k (m * sliceLen) w a t)
      sliceLen = true
    rw [codeAt_params]
    exact cutOkSliced_cutPanels hm0 (show 0 < 1 from Nat.one_pos) hM hN
      (show ⌈(w : ℝ)⌉₊ + 2 ≠ 0 by omega) hd
      (by simp [prAt, piOkP_at p]) fun s hs c hc =>
        (hS s (List.mem_range.mpr hs) c (List.mem_range.mpr hc)).1
  · intro b hb
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hb
    have hq' : q ∈ cutPanels (prAt N kk k₀ k₁ p) k (m * sliceLen) w a t := hq
    have hside : ∃ s < 4, q ∈ cutSide (prAt N kk k₀ k₁ p) k (m * sliceLen) w a t s := by
      simp only [cutPanels, List.mem_append] at hq'
      rcases hq' with h0 | h1 | h2 | h3
      · exact ⟨0, by norm_num, h0⟩
      · exact ⟨1, by norm_num, h1⟩
      · exact ⟨2, by norm_num, h2⟩
      · exact ⟨3, by norm_num, h3⟩
    obtain ⟨s, hs, hqs⟩ := hside
    unfold cutSide sidePanelsSliced at hqs
    rw [slices_of_mul] at hqs
    obtain ⟨c, hc, hqc⟩ := List.mem_flatMap.mp hqs
    have hN' := (hS s (List.mem_range.mpr hs) c hc).2 q hqc
    obtain ⟨n1, n2, n3, n4⟩ := hN'
    have toQ : ∀ x : ℚ, (x : ℝ) ≤ (ε : ℝ) / 4 + ε / 8 + 2 / 2 ^ k → x ≤ ε := fun x hx => by
      have : (x : ℝ) ≤ ε := hx.trans bound
      exact_mod_cast this
    exact ⟨toQ _ n1, toQ _ n2, toQ _ n3, toQ _ n4⟩

open Topimatic.AliciaVerificationRectangle in
/-- **Coverage by the public prover of the kernel is equivalent to the Riemann hypothesis.** No
hypothesis is left: a fixed, computable public prover covers every occurrence if and only if the
Riemann hypothesis holds. -/
theorem publicProver_kernel_covers_iff_RH :
    (∀ i, ∃ n b, kernelPublicProver n = some b ∧ acceptFull i b = true) ↔ RiemannHypothesis :=
  kernelPublicProver_covers_iff_RH kernel_shrinks


end Topimatic.PublicProver
