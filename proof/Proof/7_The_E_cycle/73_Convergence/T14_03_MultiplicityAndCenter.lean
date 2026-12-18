/- Principal attachment: T14; location: Proof.
Used by the 33 anchors: none; support of T14, imported by its link T14_07_Link (not a proved step of the path). -/
import Proof.«7_The_E_cycle».«73_Convergence».T14_02_NegativeWitness
import Proof.«7_The_E_cycle».«71_Presence».A07_03_ZeroCount

/-!
# Theorem C: aligning Lean with the paper

No `sorry`, no `axiom`.

* The multiplicity `m` as the true count of indices: `thumb_pair_fibres`, `quadruplet_fibres`.
* The sums are real, and the complex series converge: `k_tsum_complex`, `Q_tsum_transl`,
  `Q_tsum_comb`, `Q_tsum_D`.
* The fixed centre: `dominant_any`, `k_neg_frequently_at`, `k_pos_of_phase`, `no_uniform_centre`.
-/

open Complex Topimatic Filter Topology

noncomputable section

namespace Topimatic.ConvergenceAlign

variable {ι : Type*}

/-! ## The multiplicity as a count of indices -/

lemma fib_finset (Z : Spectrum ι) (w : ℂ) :
    ∃ F : Finset ι, (∀ i, i ∈ F ↔ Z.γ i = w) ∧ F.card = Nat.card {i // Z.γ i = w} := by
  have hfin : {i | Z.γ i = w}.Finite := by
    refine (finite_re_le Z |w.re|).subset fun i hi => ?_
    simp only [Set.mem_setOf_eq] at hi ⊢
    rw [hi]
  refine ⟨hfin.toFinset, fun i => by simp, ?_⟩
  have h : Nat.card ↑{i | Z.γ i = w} = hfin.toFinset.card := by
    rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ hfin]
  exact h.symm

lemma isNT_of_index (Z : Spectrum ι) (i₀ : ι) (w : ℂ) (h : Z.γ i₀ = w) :
    ZetaSpectrum.IsNT (1 / 2 + I * w) := by
  have hre : (1 / 2 + I * Z.γ i₀).re = 1 / 2 - (Z.γ i₀).im := re_rho _
  have hb := abs_lt.mp (Z.strip i₀)
  rw [← h]
  exact ⟨Z.zero i₀, by rw [hre]; linarith, by rw [hre]; linarith⟩

lemma isNT_conj (w : ℂ) (h : ZetaSpectrum.IsNT (1 / 2 + I * w)) :
    ZetaSpectrum.IsNT (1 / 2 + I * (starRingEnd ℂ) w) := by
  have e : (1 : ℂ) / 2 + I * (starRingEnd ℂ) w = 1 - (starRingEnd ℂ) (1 / 2 + I * w) := by
    simp only [map_add, map_mul, Complex.conj_I, map_div₀, map_one, map_ofNat]
    ring
  rw [e]
  exact h.conj.one_sub

lemma disjoint_fib (Z : Spectrum ι) (a b : ℂ) (hab : a ≠ b) (A B : Finset ι)
    (hA : ∀ i, i ∈ A ↔ Z.γ i = a) (hB : ∀ i, i ∈ B ↔ Z.γ i = b) : Disjoint A B := by
  rw [Finset.disjoint_left]
  intro i h1 h2
  exact hab (((hA i).mp h1).symm.trans ((hB i).mp h2))

/-- **Theorem C (iii), assembled.** The indices of the pair number `2m`, with `m` the multiplicity,
and they contribute exactly `−2m e^{(δ²−t²)/S²}` at the centre `x + t`. -/
theorem thumb_pair_fibres (Z : Spectrum ι) (i₀ : ι) (x t δ S : ℝ) (hS : S ≠ 0)
    (hst : S ^ 2 = 2 * t * δ / Real.pi) (ht : 0 < t) (hδ : 0 < δ)
    (hi : Z.γ i₀ = (x : ℂ) - (δ : ℂ) * I) :
    ∃ P : Finset ι,
      (∀ i, i ∈ P ↔ (Z.γ i = (x : ℂ) - (δ : ℂ) * I ∨ Z.γ i = (x : ℂ) + (δ : ℂ) * I)) ∧
      P.card = 2 * Nat.card {i // Z.γ i = (x : ℂ) - (δ : ℂ) * I} ∧
      (∀ i ∈ P, kterm Z.γ S (x + t) i = -Real.exp ((δ ^ 2 - t ^ 2) / S ^ 2)) ∧
      ∑ i ∈ P, kterm Z.γ S (x + t) i
        = -2 * (Nat.card {i // Z.γ i = (x : ℂ) - (δ : ℂ) * I} : ℝ)
          * Real.exp ((δ ^ 2 - t ^ 2) / S ^ 2) := by
  classical
  set w : ℂ := (x : ℂ) - (δ : ℂ) * I with hw
  have hc : (starRingEnd ℂ) w = (x : ℂ) + (δ : ℂ) * I := by
    rw [hw]; simp [map_sub, map_mul, Complex.conj_I, Complex.conj_ofReal]
  have hNT := isNT_of_index Z i₀ w hi
  obtain ⟨F₁, h₁, c₁⟩ := fib_finset Z w
  obtain ⟨F₂, h₂, c₂⟩ := fib_finset Z ((x : ℂ) + (δ : ℂ) * I)
  have cc : Nat.card {i // Z.γ i = (x : ℂ) + (δ : ℂ) * I} = Nat.card {i // Z.γ i = w} := by
    rw [← hc]; exact ConvergenceFull.card_fib_conj Z w hNT
  have hne : w ≠ (x : ℂ) + (δ : ℂ) * I := by
    intro h
    have him := congrArg Complex.im h
    rw [hw] at him
    simp at him
    linarith
  have hdis := disjoint_fib Z _ _ hne F₁ F₂ h₁ h₂
  have hcard : (F₁ ∪ F₂).card = 2 * Nat.card {i // Z.γ i = w} := by
    rw [Finset.card_union_of_disjoint hdis, c₁, c₂, cc]; ring
  have hmem : ∀ i, i ∈ F₁ ∪ F₂ ↔ (Z.γ i = w ∨ Z.γ i = (x : ℂ) + (δ : ℂ) * I) := by
    intro i; rw [Finset.mem_union, h₁, h₂]
  have hterm : ∀ i ∈ F₁ ∪ F₂, kterm Z.γ S (x + t) i = -Real.exp ((δ ^ 2 - t ^ 2) / S ^ 2) := by
    intro i hi'
    rcases (hmem i).mp hi' with h | h
    · refine ConvergenceFull.kterm_thumb Z.γ i x t δ S hS hst ht hδ ?_ ?_
      · rw [h, hw]; simp
      · rw [h, hw]; simp
    · refine ConvergenceFull.kterm_thumb Z.γ i x t δ S hS hst ht hδ ?_ ?_
      · rw [h]; simp
      · rw [h]; simp
  refine ⟨F₁ ∪ F₂, hmem, hcard, hterm, ?_⟩
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hcard]
  push_cast
  ring

/-- **T.1, point 2, on the zeros.** The indices of `±γ₀ ± iδ` number `4m`, with `m` the multiplicity,
and they contribute `−16 m M_S (1 + O(ε₁))`. -/
theorem quadruplet_fibres (Z : Spectrum ι) (i₀ : ι) (S δ γ₀ : ℝ) (hS : S ≠ 0) (hδ : 0 < δ)
    (hγ₀ : 0 < γ₀) (hη : Real.pi * S ^ 2 / (2 * δ) ≤ 2 * γ₀)
    (hi : Z.γ i₀ = (γ₀ : ℂ) - (δ : ℂ) * I) :
    let η : ℝ := Real.pi * S ^ 2 / (2 * δ)
    let M : ℝ := Real.exp ((δ ^ 2 - η ^ 2) / S ^ 2)
    let ε : ℝ := Real.exp (-(2 * γ₀ * (γ₀ - η)) / S ^ 2)
    let w : ℂ := (γ₀ : ℂ) - (δ : ℂ) * I
    let m : ℕ := Nat.card {i // Z.γ i = w}
    ∃ P : Finset ι,
      (∀ i, i ∈ P ↔ (Z.γ i = w ∨ Z.γ i = (starRingEnd ℂ) w ∨ Z.γ i = -w
        ∨ Z.γ i = -(starRingEnd ℂ) w)) ∧
      P.card = 4 * m ∧
      |∑ i ∈ P, (D S γ₀ η (Z.γ i) ^ 2).re + 16 * m * M| ≤ 16 * m * M * (2 * ε + ε ^ 2) := by
  intro η M ε w m
  classical
  have hNT := isNT_of_index Z i₀ w hi
  have hNTc := isNT_conj w hNT
  have r1 : w.re = γ₀ := by simp [w]
  have i1 : w.im = -δ := by simp [w]
  have r2 : ((starRingEnd ℂ) w).re = γ₀ := by rw [Complex.conj_re, r1]
  have i2 : ((starRingEnd ℂ) w).im = δ := by rw [Complex.conj_im, i1, neg_neg]
  have r3 : (-w).re = -γ₀ := by rw [Complex.neg_re, r1]
  have i3 : (-w).im = δ := by rw [Complex.neg_im, i1, neg_neg]
  have r4 : (-(starRingEnd ℂ) w).re = -γ₀ := by rw [Complex.neg_re, r2]
  have i4 : (-(starRingEnd ℂ) w).im = -δ := by rw [Complex.neg_im, i2]
  have n12 : w ≠ (starRingEnd ℂ) w := fun h => by
    have := congrArg Complex.im h; rw [i1, i2] at this; linarith
  have n13 : w ≠ -w := fun h => by
    have := congrArg Complex.re h; rw [r1, r3] at this; linarith
  have n14 : w ≠ -(starRingEnd ℂ) w := fun h => by
    have := congrArg Complex.re h; rw [r1, r4] at this; linarith
  have n23 : (starRingEnd ℂ) w ≠ -w := fun h => by
    have := congrArg Complex.re h; rw [r2, r3] at this; linarith
  have n24 : (starRingEnd ℂ) w ≠ -(starRingEnd ℂ) w := fun h => by
    have := congrArg Complex.re h; rw [r2, r4] at this; linarith
  have n34 : -w ≠ -(starRingEnd ℂ) w := fun h => by
    have := congrArg Complex.im h; rw [i3, i4] at this; linarith
  obtain ⟨F₁, h₁, c₁⟩ := fib_finset Z w
  obtain ⟨F₂, h₂, c₂⟩ := fib_finset Z ((starRingEnd ℂ) w)
  obtain ⟨F₃, h₃, c₃⟩ := fib_finset Z (-w)
  obtain ⟨F₄, h₄, c₄⟩ := fib_finset Z (-(starRingEnd ℂ) w)
  have m₁ : F₁.card = m := c₁
  have m₂ : F₂.card = m := by rw [c₂]; exact ConvergenceFull.card_fib_conj Z w hNT
  have m₃ : F₃.card = m := by rw [c₃]; exact ConvergenceFull.card_fib_neg Z w hNT
  have m₄ : F₄.card = m := by
    rw [c₄, ConvergenceFull.card_fib_neg Z _ hNTc]; exact ConvergenceFull.card_fib_conj Z w hNT
  have d₁₂ := disjoint_fib Z _ _ n12 F₁ F₂ h₁ h₂
  have d₁₃ := disjoint_fib Z _ _ n13 F₁ F₃ h₁ h₃
  have d₁₄ := disjoint_fib Z _ _ n14 F₁ F₄ h₁ h₄
  have d₂₃ := disjoint_fib Z _ _ n23 F₂ F₃ h₂ h₃
  have d₂₄ := disjoint_fib Z _ _ n24 F₂ F₄ h₂ h₄
  have d₃₄ := disjoint_fib Z _ _ n34 F₃ F₄ h₃ h₄
  have dA : Disjoint (F₁ ∪ F₂) F₃ := Finset.disjoint_union_left.mpr ⟨d₁₃, d₂₃⟩
  have dB : Disjoint (F₁ ∪ F₂ ∪ F₃) F₄ :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨d₁₄, d₂₄⟩, d₃₄⟩
  refine ⟨F₁ ∪ F₂ ∪ F₃ ∪ F₄, ?_, ?_, ?_⟩
  · intro i
    simp only [Finset.mem_union, h₁, h₂, h₃, h₄, or_assoc]
  · rw [Finset.card_union_of_disjoint dB, Finset.card_union_of_disjoint dA,
      Finset.card_union_of_disjoint d₁₂, m₁, m₂, m₃, m₄]
    ring
  · have hb : |(m : ℝ) * ((D S γ₀ η w ^ 2).re + (D S γ₀ η ((starRingEnd ℂ) w) ^ 2).re
        + (D S γ₀ η (-w) ^ 2).re + (D S γ₀ η (-(starRingEnd ℂ) w) ^ 2).re) + 16 * m * M|
        ≤ 16 * m * M * (2 * ε + ε ^ 2) :=
      ConvergenceFull.quadruplet_sum S δ γ₀ m hS hδ hγ₀ hη
    have hf : ∀ (u : ℂ) (F : Finset ι), (∀ i, i ∈ F ↔ Z.γ i = u) → F.card = m →
        ∑ i ∈ F, (D S γ₀ η (Z.γ i) ^ 2).re = (m : ℝ) * (D S γ₀ η u ^ 2).re := by
      intro u F hF hc
      rw [Finset.sum_congr rfl fun i hi => by rw [(hF i).mp hi], Finset.sum_const, nsmul_eq_mul, hc]
    rw [Finset.sum_union dB, Finset.sum_union dA, Finset.sum_union d₁₂, hf _ F₁ h₁ m₁,
      hf _ F₂ h₂ m₂, hf _ F₃ h₃ m₃, hf _ F₄ h₄ m₄]
    have e : (m : ℝ) * (D S γ₀ η w ^ 2).re + (m : ℝ) * (D S γ₀ η ((starRingEnd ℂ) w) ^ 2).re
        + (m : ℝ) * (D S γ₀ η (-w) ^ 2).re + (m : ℝ) * (D S γ₀ η (-(starRingEnd ℂ) w) ^ 2).re
        = (m : ℝ) * ((D S γ₀ η w ^ 2).re + (D S γ₀ η ((starRingEnd ℂ) w) ^ 2).re
        + (D S γ₀ η (-w) ^ 2).re + (D S γ₀ η (-(starRingEnd ℂ) w) ^ 2).re) := by ring
    rw [e]
    exact hb

/-! ## The sums are real -/

/-- The imaginary parts cancel for any function real on the real line. -/
theorem tsum_im_zero_of_conj (Z : Spectrum ι) (H : ℂ → ℂ)
    (hH : ∀ z, H ((starRingEnd ℂ) z) = (starRingEnd ℂ) (H z)) : ∑' i, (H (Z.γ i)).im = 0 := by
  obtain ⟨e, he⟩ := PresenceCount.spectrum_conj_symmetric Z
  have hpt : ∀ i, (H (Z.γ (e i))).im = -(H (Z.γ i)).im := by
    intro i
    rw [he i, hH, Complex.conj_im]
  have h1 := e.tsum_eq (fun i => (H (Z.γ i)).im)
  rw [tsum_congr hpt, tsum_neg] at h1
  linarith

/-- **The form is the paper's.** If the complex series converges, it is the real number `Q`. -/
theorem Q_tsum_complex (Z : Spectrum ι) (G : ℂ → ℂ)
    (hG : ∀ z, G ((starRingEnd ℂ) z) = (starRingEnd ℂ) (G z))
    (hs : Summable fun i => G (Z.γ i) ^ 2) :
    ∑' i, G (Z.γ i) ^ 2 = ((Q Z.γ G : ℝ) : ℂ) := by
  apply Complex.ext
  · rw [Complex.re_tsum hs, Complex.ofReal_re]; rfl
  · rw [Complex.im_tsum hs, Complex.ofReal_im]
    exact tsum_im_zero_of_conj Z (fun z => G z ^ 2) fun z => by simp only; rw [hG, map_pow]

/-- **The smoothed density is the paper's.** The complex sum `Σ_ρ e^{−(γ_ρ−c)²/S²}` (`tsum`) is the real `k_S(c)`. -/
theorem k_tsum_complex (Z : Spectrum ι) (S c : ℝ) (hS : 0 < S) :
    ∑' i, Complex.exp (-((Z.γ i - c) ^ 2) / (S : ℂ) ^ 2) = ((k Z.γ S c : ℝ) : ℂ) := by
  have hs : Summable fun i => Complex.exp (-((Z.γ i - c) ^ 2) / (S : ℂ) ^ 2) := by
    refine Summable.of_norm_bounded (ConvergenceFull.summable_exp_ex Z S c hS) fun i => ?_
    have e : -((Z.γ i - c) ^ 2) / (S : ℂ) ^ 2 = ((-(1 / S ^ 2) : ℝ) : ℂ) * (Z.γ i - c) ^ 2 := by
      push_cast; ring
    have hre : ((Z.γ i - c) ^ 2).re = ((Z.γ i).re - c) ^ 2 - (Z.γ i).im ^ 2 := by
      simp [sq, Complex.mul_re]
    rw [Complex.norm_exp, e, Complex.re_ofReal_mul, hre]
    apply le_of_eq
    unfold ex
    congr 1
    ring
  apply Complex.ext
  · rw [Complex.re_tsum hs, Complex.ofReal_re]; rfl
  · rw [Complex.im_tsum hs, Complex.ofReal_im]
    refine tsum_im_zero_of_conj Z (fun z => Complex.exp (-((z - c) ^ 2) / (S : ℂ) ^ 2)) fun z => ?_
    simp only
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_div₀, map_pow, map_neg, map_sub, Complex.conj_ofReal]

/-! ## Convergence of the complex series, without hypothesis -/

lemma summable_sq_of_norm (f : ι → ℂ) (hf : Summable fun i => ‖f i‖) :
    Summable fun i => f i ^ 2 := by
  refine Summable.of_norm_bounded (hf.mul_left (∑' i, ‖f i‖)) fun i => ?_
  rw [norm_pow, sq]
  exact mul_le_mul_of_nonneg_right (hf.le_tsum i fun j _ => norm_nonneg _) (norm_nonneg _)

lemma summable_norm_single (Z : Spectrum ι) (S p : ℝ) (hS : 0 < S) :
    Summable fun i => ‖g S (Z.γ i - p)‖ := by
  have hu : 0 < 1 / (2 * S ^ 2) := by positivity
  refine ((summable_gauss Z (1 / (2 * S ^ 2)) p hu).mul_left
    (Real.exp (1 / (8 * S ^ 2)))).of_nonneg_of_le (fun _ => norm_nonneg _) fun i => ?_
  exact norm_g_sub_le S p hS.ne' (Z.γ i) (Z.strip i)

lemma summable_norm_transl (Z : Spectrum ι) (S : ℝ) (hS : 0 < S) (cs : Finset ℝ) (a : ℝ → ℝ) :
    Summable fun i => ‖transl S cs a (Z.γ i)‖ := by
  have h : Summable fun i => ∑ c ∈ cs, |a c| * ‖g S (Z.γ i - c)‖ :=
    summable_sum fun c _ => (summable_norm_single Z S c hS).mul_left _
  refine h.of_nonneg_of_le (fun _ => norm_nonneg _) fun i => ?_
  simp only [transl]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]

lemma summable_norm_F (Z : Spectrum ι) (S c : ℝ) (hS : 0 < S) :
    Summable fun i => ‖F S c (Z.γ i)‖ := by
  have h := (summable_norm_single Z S c hS).add (summable_norm_single Z S (-c) hS)
  refine h.of_nonneg_of_le (fun _ => norm_nonneg _) fun i => ?_
  have e : F S c (Z.γ i) = g S (Z.γ i - c) + g S (Z.γ i - ((-c : ℝ) : ℂ)) := by
    unfold F; push_cast; ring_nf
  rw [e]
  exact norm_add_le _ _

lemma summable_norm_comb (Z : Spectrum ι) (S : ℝ) (hS : 0 < S) (cs : Finset ℝ) (a : ℝ → ℝ) :
    Summable fun i => ‖comb S cs a (Z.γ i)‖ := by
  have h : Summable fun i => ∑ c ∈ cs, |a c| * ‖F S c (Z.γ i)‖ :=
    summable_sum fun c _ => (summable_norm_F Z S c hS).mul_left _
  refine h.of_nonneg_of_le (fun _ => norm_nonneg _) fun i => ?_
  simp only [comb]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]

lemma summable_norm_D (Z : Spectrum ι) (S γ₀ η : ℝ) (hS : 0 < S) :
    Summable fun i => ‖D S γ₀ η (Z.γ i)‖ := by
  have h := (summable_norm_F Z S (γ₀ + η) hS).add (summable_norm_F Z S (γ₀ - η) hS)
  refine h.of_nonneg_of_le (fun _ => norm_nonneg _) fun i => ?_
  simp only [D]
  exact norm_sub_le _ _

lemma transl_conj (S : ℝ) (cs : Finset ℝ) (a : ℝ → ℝ) (z : ℂ) :
    transl S cs a ((starRingEnd ℂ) z) = (starRingEnd ℂ) (transl S cs a z) := by
  simp only [transl, map_sum, map_mul, map_sub, Complex.conj_ofReal, ← ConvergenceFull.g_conj]

lemma F_conj' (S c : ℝ) (z : ℂ) : F S c ((starRingEnd ℂ) z) = (starRingEnd ℂ) (F S c z) := by
  simp only [F, map_add, map_sub, Complex.conj_ofReal, ← ConvergenceFull.g_conj]

lemma comb_conj (S : ℝ) (cs : Finset ℝ) (a : ℝ → ℝ) (z : ℂ) :
    comb S cs a ((starRingEnd ℂ) z) = (starRingEnd ℂ) (comb S cs a z) := by
  simp only [comb, map_sum, map_mul, Complex.conj_ofReal, F_conj']

/-- **The form is the paper's, for a combination of translates, without hypothesis.** -/
theorem Q_tsum_transl (Z : Spectrum ι) (S : ℝ) (hS : 0 < S) (cs : Finset ℝ) (a : ℝ → ℝ) :
    ∑' i, transl S cs a (Z.γ i) ^ 2 = ((Q Z.γ (transl S cs a) : ℝ) : ℂ) :=
  Q_tsum_complex Z _ (transl_conj S cs a)
    (summable_sq_of_norm _ (summable_norm_transl Z S hS cs a))

/-- **The form is the paper's, for a combination of wheels, without hypothesis.** -/
theorem Q_tsum_comb (Z : Spectrum ι) (S : ℝ) (hS : 0 < S) (cs : Finset ℝ) (a : ℝ → ℝ) :
    ∑' i, comb S cs a (Z.γ i) ^ 2 = ((Q Z.γ (comb S cs a) : ℝ) : ℂ) :=
  Q_tsum_complex Z _ (comb_conj S cs a)
    (summable_sq_of_norm _ (summable_norm_comb Z S hS cs a))

/-- **The form is the paper's, for the two-wheel witness, without hypothesis.** -/
theorem Q_tsum_D (Z : Spectrum ι) (S γ₀ η : ℝ) (hS : 0 < S) :
    ∑' i, D S γ₀ η (Z.γ i) ^ 2 = ((Q Z.γ (D S γ₀ η) : ℝ) : ℂ) :=
  Q_tsum_complex Z _ (ConvergenceFull.D_conj S γ₀ η)
    (summable_sq_of_norm _ (summable_norm_D Z S γ₀ η hS))

/-! ## The fixed centre -/

lemma width_of_u (S : ℝ) (hS : 0 < S) (x : ℝ) (hx : 0 ≤ x) :
    (Real.sqrt (x / S ^ 2))⁻¹ = S / Real.sqrt x := by
  rw [Real.sqrt_div hx, Real.sqrt_sq hS.le, inv_div]

lemma finite_ex_ge (Z : Spectrum ι) (c A : ℝ) : {i | A ≤ ex Z.γ c i}.Finite := by
  refine (finite_re_le Z (|c| + Real.sqrt (1 / 4 - A))).subset fun i hi => ?_
  simp only [Set.mem_setOf_eq] at hi ⊢
  have h1 := abs_lt.mp (Z.strip i)
  have him : (Z.γ i).im ^ 2 ≤ 1 / 4 := by nlinarith
  have h2 : ((Z.γ i).re - c) ^ 2 ≤ 1 / 4 - A := by
    unfold ex at hi; linarith
  have h3 := Real.abs_le_sqrt h2
  have h4 := abs_sub_abs_le_abs_sub (Z.γ i).re c
  linarith

/-- The largest exponent is attained at every centre, positive or not. -/
lemma exists_max_any (Z : Spectrum ι) (c : ℝ) (i₀ : ι) :
    ∃ m, ∀ i, ex Z.γ c i ≤ ex Z.γ c m := by
  obtain ⟨m, hm, hmax⟩ := (finite_ex_ge Z c (ex Z.γ c i₀)).toFinset.exists_max_image (ex Z.γ c)
    ⟨i₀, by simp⟩
  refine ⟨m, fun i => ?_⟩
  by_cases hi : ex Z.γ c i₀ ≤ ex Z.γ c i
  · exact hmax i (by simpa using hi)
  · push Not at hi
    have h : ex Z.γ c i₀ ≤ ex Z.γ c m := by simpa using hm
    linarith

/-- **Dominant term, at any centre.** As `ConvergenceFull.dominant_tendsto`, without `0 < ex m`. -/
theorem dominant_any (Z : Spectrum ι) (c : ℝ) (m : ι)
    (hmax : ∀ i, ex Z.γ c i ≤ ex Z.γ c m)
    (hJ : ∀ i, ex Z.γ c i = ex Z.γ c m →
      (Z.γ i).re = (Z.γ m).re ∧ (Z.γ i).im ^ 2 = (Z.γ m).im ^ 2) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ (u : ℕ → ℝ) (u₀ : ℝ), 0 < u₀ → (∀ n, u₀ ≤ u n) → Tendsto u atTop atTop →
      Tendsto (fun n => Real.exp (-ex Z.γ c m * u n) * k Z.γ (Real.sqrt (u n))⁻¹ c
        - N * Real.cos (2 * ((Z.γ m).re - c) * (Z.γ m).im * u n)) atTop (𝓝 0) := by
  classical
  set M := ex Z.γ c m with hM
  set J : Finset ι := (finite_ex_ge Z c M).toFinset.filter (fun i => ex Z.γ c i = M) with hJdef
  have hmemJ : ∀ i, i ∈ J ↔ ex Z.γ c i = M := by
    intro i
    simp only [hJdef, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
    exact ⟨fun h => h.2, fun h => ⟨h.ge, h⟩⟩
  have hmJ : m ∈ J := (hmemJ m).mpr rfl
  refine ⟨J.card, Finset.card_pos.mpr ⟨m, hmJ⟩, fun u u₀ hu₀ hu_ge hutop => ?_⟩
  have hupos : ∀ n, 0 < u n := fun n => lt_of_lt_of_le hu₀ (hu_ge n)
  set φ := 2 * ((Z.γ m).re - c) * (Z.γ m).im with hφ
  set S : ℕ → ℝ := fun n => (Real.sqrt (u n))⁻¹ with hSdef
  have hSpos : ∀ n, 0 < S n := fun n => inv_pos.mpr (Real.sqrt_pos.mpr (hupos n))
  have hdiv : ∀ n (X : ℝ), X / S n ^ 2 = X * u n := by
    intro n X
    simp only [hSdef]
    rw [inv_pow, Real.sq_sqrt (hupos n).le, div_inv_eq_mul]
  set f : ℕ → ι → ℝ := fun n i => Real.exp (-M * u n) * kterm Z.γ (S n) c i with hfdef
  have hf : ∀ n i, f n i = Real.exp ((ex Z.γ c i - M) * u n)
      * Real.cos (2 * ((Z.γ i).re - c) * (Z.γ i).im * u n) := by
    intro n i
    simp only [hfdef]
    rw [kterm_eq _ _ _ (hSpos n).ne', hdiv, hdiv, ← mul_assoc, ← Real.exp_add]
    congr 2; ring
  have hfJ : ∀ n i, i ∈ J → f n i = Real.cos (φ * u n) := by
    intro n i hi
    have hi' := (hmemJ i).mp hi
    obtain ⟨hx, hy⟩ := hJ i hi'
    rw [hf, hi', sub_self, zero_mul, Real.exp_zero, one_mul, hx]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy with h | h
    · rw [h]
    · rw [h, hφ, show 2 * ((Z.γ m).re - c) * -(Z.γ m).im * u n
        = -(2 * ((Z.γ m).re - c) * (Z.γ m).im * u n) by ring, Real.cos_neg]
  have hle : ∀ i, ex Z.γ c i - M ≤ 0 := fun i => sub_nonpos.mpr (hmax i)
  have hbound : ∀ n i,
      ‖f n i‖ ≤ Real.exp ((1 / 4 - M) * u₀) * Real.exp (-(((Z.γ i).re - c) ^ 2) * u₀) := by
    intro n i
    rw [hf, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
    have hc1 := Real.abs_cos_le_one (2 * ((Z.γ i).re - c) * (Z.γ i).im * u n)
    have he : Real.exp ((ex Z.γ c i - M) * u n)
        ≤ Real.exp ((1 / 4 - M) * u₀ + -(((Z.γ i).re - c) ^ 2) * u₀) := by
      rw [Real.exp_le_exp]
      have h1 := abs_lt.mp (Z.strip i)
      have h2 : (ex Z.γ c i - M) * u n ≤ (ex Z.γ c i - M) * u₀ :=
        mul_le_mul_of_nonpos_left (hu_ge n) (hle i)
      have h3 : ex Z.γ c i - M ≤ 1 / 4 - M - ((Z.γ i).re - c) ^ 2 := by
        have him : (Z.γ i).im ^ 2 ≤ 1 / 4 := by nlinarith
        have : ex Z.γ c i = (Z.γ i).im ^ 2 - ((Z.γ i).re - c) ^ 2 := rfl
        linarith
      have h4 := mul_le_mul_of_nonneg_right h3 hu₀.le
      nlinarith
    calc Real.exp ((ex Z.γ c i - M) * u n) * |Real.cos _|
        ≤ Real.exp ((ex Z.γ c i - M) * u n) := mul_le_of_le_one_right (Real.exp_pos _).le hc1
      _ ≤ _ := he
  set B : ι → ℝ := fun i => Real.exp ((1 / 4 - M) * u₀)
    * Real.exp (-(((Z.γ i).re - c) ^ 2) * u₀) with hB
  have hBsum : Summable B := (summable_gauss Z u₀ c hu₀).mul_left _
  set p : ℕ → ι → ℝ := fun n i => f n i - if i ∈ J then Real.cos (φ * u n) else 0 with hp
  have hplim : ∀ i, Tendsto (fun n => p n i) atTop (𝓝 0) := by
    intro i
    by_cases hi : i ∈ J
    · have : (fun n => p n i) = fun _ => (0 : ℝ) := by
        funext n; simp only [hp, if_pos hi]; rw [hfJ n i hi, sub_self]
      rw [this]; exact tendsto_const_nhds
    · simp only [hp, if_neg hi, sub_zero]
      have hlt : ex Z.γ c i - M < 0 :=
        sub_neg.mpr (lt_of_le_of_ne (hmax i) fun h => hi ((hmemJ i).mpr h))
      apply squeeze_zero_norm (a := fun n => Real.exp ((ex Z.γ c i - M) * u n))
      · intro n
        rw [hf, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
      · exact Real.tendsto_exp_atBot.comp (hutop.const_mul_atTop_of_neg hlt)
  have hpbound : ∀ n i, ‖p n i‖ ≤ B i := by
    intro n i
    by_cases hi : i ∈ J
    · simp only [hp, if_pos hi]
      rw [hfJ n i hi, sub_self, norm_zero]
      exact (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
    · simp only [hp, if_neg hi, sub_zero]
      exact hbound n i
  have hT := tendsto_tsum_of_dominated_convergence hBsum hplim (Eventually.of_forall (hpbound ·))
  rw [tsum_zero] at hT
  refine hT.congr fun n => ?_
  have hfs : Summable (f n) := Summable.of_norm_bounded hBsum (hbound n)
  have hfin : HasSum (fun i => if i ∈ J then Real.cos (φ * u n) else 0)
      (∑ i ∈ J, if i ∈ J then Real.cos (φ * u n) else 0) :=
    hasSum_sum_of_ne_finset_zero fun i hi => if_neg hi
  have hsumJ : (∑ i ∈ J, if i ∈ J then Real.cos (φ * u n) else 0) = J.card * Real.cos (φ * u n) := by
    rw [Finset.sum_congr rfl fun i hi => if_pos hi, Finset.sum_const, nsmul_eq_mul]
  have htf : ∑' i, f n i = Real.exp (-M * u n) * k Z.γ (S n) c := by
    simp only [hfdef]; rw [tsum_mul_left, k_eq_tsum_kterm]
  simp only [hp]
  rw [(hfs.hasSum.sub hfin).tsum_eq, htf, hsumJ]

/-- **Theorem R at a fixed centre.** If the largest exponent is attained on one pair only, and its
phase at the width `S` is not in `2πℤ`, then `k_{S/√n}(c) < 0` for infinitely many `n`. -/
theorem k_neg_frequently_at (Z : Spectrum ι) (c : ℝ) (m : ι)
    (hmax : ∀ i, ex Z.γ c i ≤ ex Z.γ c m)
    (hJ : ∀ i, ex Z.γ c i = ex Z.γ c m →
      (Z.γ i).re = (Z.γ m).re ∧ (Z.γ i).im ^ 2 = (Z.γ m).im ^ 2)
    (S : ℝ) (hS : 0 < S)
    (hψ : ∀ n : ℤ, 2 * ((Z.γ m).re - c) * (Z.γ m).im / S ^ 2 ≠ 2 * Real.pi * n) :
    ∃ᶠ n : ℕ in atTop, k Z.γ (S / Real.sqrt n) c < 0 := by
  obtain ⟨N, hN, hlim⟩ := dominant_any Z c m hmax hJ
  have hS2 : 0 < S ^ 2 := by positivity
  set u : ℕ → ℝ := fun n => ((n : ℝ) + 1) / S ^ 2 with hu
  have hu_ge : ∀ n, 1 / S ^ 2 ≤ u n := fun n => by
    simp only [hu]
    exact div_le_div_of_nonneg_right (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) hS2.le
  have hutop : Tendsto u atTop atTop := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    simp only [hu, div_eq_mul_inv]
    exact h1.atTop_mul_const (by positivity)
  have hT := hlim u (1 / S ^ 2) (by positivity) hu_ge hutop
  set ψ := 2 * ((Z.γ m).re - c) * (Z.γ m).im / S ^ 2 with hψdef
  have hev := hT.eventually (Metric.ball_mem_nhds 0 (show (0 : ℝ) < 1 / 4 by norm_num))
  obtain ⟨A, hA⟩ := eventually_atTop.mp hev
  rw [frequently_atTop]
  intro K
  obtain ⟨n, hn1, hn2, hn3⟩ := ConvergenceFull.cos_frequently ψ hψ (max K (A + 1))
  have hnK : K ≤ n := le_trans (le_max_left _ _) hn1
  have hnA : A + 1 ≤ n := le_trans (le_max_right _ _) hn1
  refine ⟨n, hnK, ?_⟩
  obtain ⟨q, rfl⟩ : ∃ q, n = q + 1 := ⟨n - 1, by omega⟩
  have hq := hA q (by omega)
  simp only [Real.dist_eq, sub_zero] at hq
  rw [abs_lt] at hq
  have eS : (Real.sqrt (u q))⁻¹ = S / Real.sqrt ((q + 1 : ℕ) : ℝ) := by
    simp only [hu]
    rw [width_of_u S hS _ (by positivity)]
    push_cast
    rfl
  have ecos : 2 * ((Z.γ m).re - c) * (Z.γ m).im * u q = ((q + 1 : ℕ) : ℝ) * ψ := by
    simp only [hu, hψdef]; push_cast; ring
  rw [eS, ecos] at hq
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hval : (N : ℝ) * Real.cos (((q + 1 : ℕ) : ℝ) * ψ) ≤ -1 / 2 := by nlinarith
  by_contra hcon
  push Not at hcon
  have := mul_nonneg (Real.exp_pos (-ex Z.γ c m * u q)).le hcon
  linarith [hq.2]

/-- **The centre depends on the width.** If the phase is in `2πℤ`, the smoothed density is eventually positive
along `S/√(n+1)`. -/
theorem k_pos_of_phase (Z : Spectrum ι) (c : ℝ) (m : ι)
    (hmax : ∀ i, ex Z.γ c i ≤ ex Z.γ c m)
    (hJ : ∀ i, ex Z.γ c i = ex Z.γ c m →
      (Z.γ i).re = (Z.γ m).re ∧ (Z.γ i).im ^ 2 = (Z.γ m).im ^ 2)
    (S : ℝ) (hS : 0 < S) (r : ℤ)
    (hψ : 2 * ((Z.γ m).re - c) * (Z.γ m).im / S ^ 2 = 2 * Real.pi * r) :
    ∀ᶠ n : ℕ in atTop, 0 < k Z.γ (S / Real.sqrt ((n + 1 : ℕ) : ℝ)) c := by
  obtain ⟨N, hN, hlim⟩ := dominant_any Z c m hmax hJ
  have hS2 : 0 < S ^ 2 := by positivity
  set u : ℕ → ℝ := fun n => ((n : ℝ) + 1) / S ^ 2 with hu
  have hu_ge : ∀ n, 1 / S ^ 2 ≤ u n := fun n => by
    simp only [hu]
    exact div_le_div_of_nonneg_right (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) hS2.le
  have hutop : Tendsto u atTop atTop := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    simp only [hu, div_eq_mul_inv]
    exact h1.atTop_mul_const (by positivity)
  have hT := hlim u (1 / S ^ 2) (by positivity) hu_ge hutop
  have hev := hT.eventually (Metric.ball_mem_nhds 0 (show (0 : ℝ) < 1 / 4 by norm_num))
  filter_upwards [hev] with q hq
  simp only [Real.dist_eq, sub_zero] at hq
  rw [abs_lt] at hq
  have eS : (Real.sqrt (u q))⁻¹ = S / Real.sqrt ((q + 1 : ℕ) : ℝ) := by
    simp only [hu]
    rw [width_of_u S hS _ (by positivity)]
    push_cast
    rfl
  have ecos : Real.cos (2 * ((Z.γ m).re - c) * (Z.γ m).im * u q) = 1 := by
    have e : 2 * ((Z.γ m).re - c) * (Z.γ m).im * u q
        = (((q + 1 : ℕ) * r : ℤ) : ℝ) * (2 * Real.pi) := by
      have h : 2 * ((Z.γ m).re - c) * (Z.γ m).im * u q
          = ((q : ℝ) + 1) * (2 * ((Z.γ m).re - c) * (Z.γ m).im / S ^ 2) := by
        simp only [hu]; ring
      rw [h, hψ]
      push_cast
      ring
    rw [e, Real.cos_int_mul_two_pi]
  rw [eS, ecos, mul_one] at hq
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hp : 0 < Real.exp (-ex Z.γ c m * u q) * k Z.γ (S / Real.sqrt ((q + 1 : ℕ) : ℝ)) c := by
    linarith [hq.1]
  exact (pos_iff_pos_of_mul_pos hp).mp (Real.exp_pos _)

/-- **No generic centre works at every width.** Outside a countable set of centres, some width
keeps the smoothed density non-negative along `S/√(n+1)` from some rank on. The maximum need not be positive,
nor attained off the line. At a centre where several heights tie, this argument gives nothing. -/
theorem no_uniform_centre (Z : Spectrum ι) :
    ∃ B : Set ℝ, B.Countable ∧ ∀ c, c ∉ B →
      ∃ S > 0, ∀ᶠ n : ℕ in atTop, 0 ≤ k Z.γ (S / Real.sqrt ((n + 1 : ℕ) : ℝ)) c := by
  haveI := countable_index Z
  set tie : ι × ι → ℝ := fun p =>
    ((Z.γ p.2).im ^ 2 - (Z.γ p.2).re ^ 2 - (Z.γ p.1).im ^ 2 + (Z.γ p.1).re ^ 2)
      / (2 * ((Z.γ p.1).re - (Z.γ p.2).re)) with htie
  refine ⟨Set.range tie ∪ Set.range (fun i => (Z.γ i).re),
    (Set.countable_range _).union (Set.countable_range _), fun c hc => ?_⟩
  have hgen : ∀ i j, (Z.γ i).re ≠ (Z.γ j).re → ex Z.γ c i ≠ ex Z.γ c j := by
    intro i j hij h
    apply hc
    refine Or.inl ⟨(i, j), ?_⟩
    have hd : (Z.γ i).re - (Z.γ j).re ≠ 0 := sub_ne_zero.mpr hij
    simp only [htie]
    unfold ex at h
    rw [div_eq_iff (mul_ne_zero two_ne_zero hd)]
    ring_nf at h ⊢
    linarith
  have hx : ∀ i, (Z.γ i).re ≠ c := fun i h => hc (Or.inr ⟨i, h⟩)
  by_cases hι : Nonempty ι
  · obtain ⟨i₀⟩ := hι
    obtain ⟨m, hmax⟩ := exists_max_any Z c i₀
    have hJ : ∀ i, ex Z.γ c i = ex Z.γ c m →
        (Z.γ i).re = (Z.γ m).re ∧ (Z.γ i).im ^ 2 = (Z.γ m).im ^ 2 := by
      intro i hie
      have hre : (Z.γ i).re = (Z.γ m).re := by
        by_contra hne; exact hgen i m hne hie
      refine ⟨hre, ?_⟩
      have := hie; simp only [ex, hre] at this; linarith
    by_cases hy : (Z.γ m).im = 0
    · refine ⟨1, one_pos, ?_⟩
      have h := k_pos_of_phase Z c m hmax hJ 1 one_pos 0 (by rw [hy]; simp)
      filter_upwards [h] with n hn using hn.le
    · set φ : ℝ := ((Z.γ m).re - c) * (Z.γ m).im with hφ
      have hφ0 : φ ≠ 0 := mul_ne_zero (sub_ne_zero.mpr (hx m)) hy
      have hφa : 0 < |φ| := abs_pos.mpr hφ0
      have hπ := Real.pi_pos
      set S : ℝ := Real.sqrt (|φ| / Real.pi) with hSdef
      have hS : 0 < S := Real.sqrt_pos.mpr (div_pos hφa hπ)
      have hS2 : S ^ 2 = |φ| / Real.pi := Real.sq_sqrt (div_pos hφa hπ).le
      refine ⟨S, hS, ?_⟩
      have e : 2 * ((Z.γ m).re - c) * (Z.γ m).im = 2 * φ := by rw [hφ]; ring
      rcases abs_cases φ with ⟨h, -⟩ | ⟨h, -⟩
      · have hk := k_pos_of_phase Z c m hmax hJ S hS 1 (by
          rw [e, hS2, h]
          push_cast
          field_simp)
        filter_upwards [hk] with n hn using hn.le
      · have hk := k_pos_of_phase Z c m hmax hJ S hS (-1) (by
          rw [e, hS2, h]
          push_cast
          field_simp)
        filter_upwards [hk] with n hn using hn.le
  · haveI : IsEmpty ι := not_nonempty_iff.mp hι
    refine ⟨1, one_pos, Eventually.of_forall fun n => ?_⟩
    simp [k]

end Topimatic.ConvergenceAlign

