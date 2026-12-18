/- Principal attachment: A8; location: Proof.
Used by the 33 anchors: A7, A8, T1, T7. -/
import Proof.«7_The_E_cycle».«71_Presence».A07_03_ZeroCount
import Proof.«4_Entry_before_P».«42_Density_and_rigidity».T03_01_OneWidthDensity
import Proof.«7_The_E_cycle».«71_Presence».A07_02_GlobalCount
import Proof.«9_Conclusion».A08_01_TheoremS

/-!
# Theorem P: what still separated Lean from the paper

Written for T13 (Presence); a module of the `Proof` library of `lakefile.toml` (the default target is `Proof`). No `sorry`, no `axiom`.

* (i) for every combination of translates, under `ExplicitFormula`: `Q_transl_expand`,
  `smoothedDensity_by_primes_transl`.
* (iii) and Theorem M, Proposition ♡ on the zeros themselves, not on an abstract finite vector:
  `mirror_polarisation`, `exclusive_zero_iff_pure`, `exclusive_zero_iff_RH`, `form_eq_iff_pure`.
* (iv) the signature pulled back along any map onto `Fix J`: `theoremS_surj`.
* Theorem S as stated: `linearIndependent_iff_surjective`, `independent_iff_onto_fix`,
  `indices_eq_eigenvalues`, `theoremS_translates`.
-/

open Complex Topimatic Topimatic.PresenceLattice Topimatic.PresenceCount Topimatic.ZetaSpectrum
open scoped Matrix

noncomputable section

namespace Topimatic.PresenceAlign

variable {ι : Type*}

/-! ## The step -/



/-! ## (v): configurations with multiplicity -/


/-! ## (i): every combination of translates -/

lemma g_mul_g (S c c' : ℝ) (hS : S ≠ 0) (z : ℂ) :
    g S (z - c) * g S (z - c')
      = ((Real.exp (-((c - c') ^ 2) / (4 * S ^ 2)) : ℝ) : ℂ)
        * Complex.exp (-((z - (((c + c') / 2 : ℝ) : ℂ)) ^ 2) / (S : ℂ) ^ 2) := by
  have hS' : (S : ℂ) ≠ 0 := by exact_mod_cast hS
  unfold g
  rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  ring

/-- `Q_S` on a combination of translates is a finite sum of smoothed densities. -/
theorem Q_transl_expand (Z : Spectrum ι) (S : ℝ) (hS : 0 < S) (cs : Finset ℝ) (a : ℝ → ℝ) :
    Q Z.γ (transl S cs a) = ∑ c ∈ cs, ∑ c' ∈ cs, a c * a c'
      * Real.exp (-((c - c') ^ 2) / (4 * S ^ 2)) * k Z.γ S ((c + c') / 2) := by
  have hsum : ∀ m : ℝ, Summable (fun i => (Complex.exp (-((Z.γ i - m) ^ 2) / (S : ℂ) ^ 2)).re) :=
    fun m => thmA_re_summable (thmA_summable_G Z S hS m)
  have hpt : ∀ i, ((transl S cs a (Z.γ i)) ^ 2).re = ∑ c ∈ cs, ∑ c' ∈ cs, a c * a c'
      * Real.exp (-((c - c') ^ 2) / (4 * S ^ 2))
      * (Complex.exp (-((Z.γ i - (((c + c') / 2 : ℝ) : ℂ)) ^ 2) / (S : ℂ) ^ 2)).re := by
    intro i
    unfold transl
    rw [sq, Finset.sum_mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl (fun c' _ => ?_)
    have e : (a c : ℂ) * g S (Z.γ i - c) * ((a c' : ℂ) * g S (Z.γ i - c'))
        = ((a c * a c' * Real.exp (-((c - c') ^ 2) / (4 * S ^ 2)) : ℝ) : ℂ)
          * Complex.exp (-((Z.γ i - (((c + c') / 2 : ℝ) : ℂ)) ^ 2) / (S : ℂ) ^ 2) := by
      have h := g_mul_g S c c' hS.ne' (Z.γ i)
      push_cast at h ⊢
      linear_combination ((a c : ℂ) * (a c' : ℂ)) * h
    rw [e, Complex.re_ofReal_mul]
  unfold Q
  rw [tsum_congr hpt, Summable.tsum_finsetSum (fun c _ => summable_sum
    (fun c' _ => (hsum ((c + c') / 2)).mul_left _))]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [Summable.tsum_finsetSum (fun c' _ => (hsum ((c + c') / 2)).mul_left _)]
  refine Finset.sum_congr rfl (fun c' _ => ?_)
  rw [tsum_mul_left]
  rfl

/-- **Theorem P (i), for every combination of translates,** under the named hypothesis
`ExplicitFormula` (Weil's formula; classical, absent from Mathlib). -/
theorem smoothedDensity_by_primes_transl (Z : Spectrum ι) (hEF : ExplicitFormula Z) (S : ℝ) (hS : 0 < S)
    (cs : Finset ℝ) (a : ℝ → ℝ) :
    Q Z.γ (transl S cs a) = ∑ c ∈ cs, ∑ c' ∈ cs, a c * a c'
      * Real.exp (-((c - c') ^ 2) / (4 * S ^ 2))
      * (poleTerm S ((c + c') / 2) + archTerm S ((c + c') / 2)
        - S / (2 * Real.sqrt Real.pi) * Real.log Real.pi
        - S / Real.sqrt Real.pi * ∑' n : ℕ, primeTerm S ((c + c') / 2) n) := by
  rw [Q_transl_expand Z S hS]
  refine Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun c' _ => ?_))
  rw [smoothedDensity_by_primes Z hEF S hS]

/-! ## (iii): Theorem M and Proposition ♡ on the zeros -/

lemma g_conj (S c : ℝ) (z : ℂ) :
    g S ((starRingEnd ℂ) z - c) = (starRingEnd ℂ) (g S (z - c)) := by
  unfold g
  rw [← Complex.exp_conj]
  congr 1
  simp [map_div₀, map_neg, map_pow, map_sub, map_mul, map_ofNat, Complex.conj_ofReal]

lemma transl_conj (S : ℝ) (cs : Finset ℝ) (a : ℝ → ℝ) (z : ℂ) :
    transl S cs a ((starRingEnd ℂ) z) = (starRingEnd ℂ) (transl S cs a z) := by
  unfold transl
  rw [map_sum]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [map_mul, Complex.conj_ofReal, g_conj]

lemma normsq_g (S : ℝ) (w : ℂ) : ‖g S w‖ ^ 2 = ‖thmA_G S w‖ := by
  rw [← norm_pow]
  congr 1
  unfold g thmA_G
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- `ΦG` is square-summable on the combinations of translates. -/
theorem summable_normsq (Z : Spectrum ι) (S : ℝ) (hS : 0 < S) (cs : Finset ℝ) (a : ℝ → ℝ) :
    Summable (fun i => ‖transl S cs a (Z.γ i)‖ ^ 2) := by
  have hb : Summable (fun i => (cs.card : ℝ) * ∑ c ∈ cs, (a c) ^ 2 * (Real.exp (1 / (4 * S ^ 2))
      * Real.exp (-(((Z.γ i).re - c) ^ 2) / S ^ 2))) :=
    (summable_sum (fun c _ => ((thmA_sg Z S hS c).mul_left _).mul_left _)).mul_left _
  refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_) hb
  have h1 : ‖transl S cs a (Z.γ i)‖ ≤ ∑ c ∈ cs, ‖(a c : ℂ) * g S (Z.γ i - c)‖ := by
    unfold transl
    exact norm_sum_le _ _
  calc ‖transl S cs a (Z.γ i)‖ ^ 2
      ≤ (∑ c ∈ cs, ‖(a c : ℂ) * g S (Z.γ i - c)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ (cs.card : ℝ) * ∑ c ∈ cs, ‖(a c : ℂ) * g S (Z.γ i - c)‖ ^ 2 :=
        sq_sum_le_card_mul_sum_sq
    _ ≤ _ := by
        gcongr with c hc
        rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, normsq_g]
        gcongr
        exact thmA_norm_Gz_le Z S c i

lemma re_sq_polar (x : ℂ) :
    (x ^ 2).re = ‖x + (starRingEnd ℂ) x‖ ^ 2 / 4 - ‖x - (starRingEnd ℂ) x‖ ^ 2 / 4 := by
  rw [Complex.add_conj, Complex.sub_conj, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, sq, Complex.mul_re]
  ring

/-- **Theorem M and Proposition ♡ on the zeros.** With `x = ΦG`, `G` a combination of translates,
and `e` the permutation `γ ↦ γ̄`: `Q_S(G) = Re ⟨x, Mx⟩ = ¼‖x + Mx‖² − ¼‖x − Mx‖²`. -/
theorem mirror_polarisation (Z : Spectrum ι) (S : ℝ) (hS : 0 < S) (cs : Finset ℝ) (a : ℝ → ℝ)
    (e : ι ≃ ι) (he : ∀ i, Z.γ (e i) = (starRingEnd ℂ) (Z.γ i)) :
    Q Z.γ (transl S cs a)
        = (∑' i, transl S cs a (Z.γ i) * star (transl S cs a (Z.γ (e i)))).re ∧
    Q Z.γ (transl S cs a)
        = (∑' i, ‖transl S cs a (Z.γ i) + transl S cs a (Z.γ (e i))‖ ^ 2) / 4
          - (∑' i, ‖transl S cs a (Z.γ i) - transl S cs a (Z.γ (e i))‖ ^ 2) / 4 := by
  have hx : ∀ i, transl S cs a (Z.γ (e i)) = (starRingEnd ℂ) (transl S cs a (Z.γ i)) := fun i => by
    rw [he i, transl_conj]
  have hN := summable_normsq Z S hS cs a
  have hsq : Summable (fun i => (transl S cs a (Z.γ i)) ^ 2) :=
    Summable.of_norm (hN.congr (fun i => by rw [norm_pow]))
  have hnconj : ∀ w : ℂ, ‖(starRingEnd ℂ) w‖ = ‖w‖ := fun w => by
    simp
  refine ⟨?_, ?_⟩
  · have hc : ∀ i, transl S cs a (Z.γ i) * star (transl S cs a (Z.γ (e i)))
        = (transl S cs a (Z.γ i)) ^ 2 := fun i => by
      rw [hx i, Complex.star_def, Complex.conj_conj, sq]
    rw [tsum_congr hc, Complex.re_tsum hsq]
    rfl
  · have hA : Summable (fun i => ‖transl S cs a (Z.γ i) + transl S cs a (Z.γ (e i))‖ ^ 2) := by
      refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_) (hN.mul_left 4)
      rw [hx i]
      have h1 := norm_add_le (transl S cs a (Z.γ i)) ((starRingEnd ℂ) (transl S cs a (Z.γ i)))
      rw [hnconj] at h1
      have h0 := norm_nonneg (transl S cs a (Z.γ i) + (starRingEnd ℂ) (transl S cs a (Z.γ i)))
      nlinarith
    have hB : Summable (fun i => ‖transl S cs a (Z.γ i) - transl S cs a (Z.γ (e i))‖ ^ 2) := by
      refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_) (hN.mul_left 4)
      rw [hx i]
      have h1 := norm_sub_le (transl S cs a (Z.γ i)) ((starRingEnd ℂ) (transl S cs a (Z.γ i)))
      rw [hnconj] at h1
      have h0 := norm_nonneg (transl S cs a (Z.γ i) - (starRingEnd ℂ) (transl S cs a (Z.γ i)))
      nlinarith
    have hpt : ∀ i, ((transl S cs a (Z.γ i)) ^ 2).re
        = ‖transl S cs a (Z.γ i) + transl S cs a (Z.γ (e i))‖ ^ 2 / 4
          - ‖transl S cs a (Z.γ i) - transl S cs a (Z.γ (e i))‖ ^ 2 / 4 := fun i => by
      rw [hx i, re_sq_polar]
    unfold Q
    rw [tsum_congr hpt, (hA.div_const 4).tsum_sub (hB.div_const 4), tsum_div_const, tsum_div_const]

/-- A point off the real axis is seen by the imaginary part of a translate. -/
lemma exists_im_ne (S : ℝ) (hS : 0 < S) (z : ℂ) (hy : z.im ≠ 0) :
    ∃ c : ℝ, (g S (z - c)).im ≠ 0 := by
  have hπ := Real.pi_pos
  set y := z.im with hyd
  set d : ℝ := Real.pi * S ^ 2 / (2 * y) with hd
  have hdy : d * y / S ^ 2 = Real.pi / 2 := by
    rw [hd]; field_simp
  refine ⟨z.re - d, ?_⟩
  have hw : z - ((z.re - d : ℝ) : ℂ) = (d : ℂ) + (y : ℂ) * I := by
    apply Complex.ext <;> simp [hyd]
  have e : -((z - ((z.re - d : ℝ) : ℂ)) ^ 2) / (2 * (S : ℂ) ^ 2)
      = (((y ^ 2 - d ^ 2) / (2 * S ^ 2) : ℝ) : ℂ) + ((-(d * y / S ^ 2) : ℝ) : ℂ) * I := by
    rw [hw]
    push_cast
    linear_combination (-((y : ℂ) ^ 2) / (2 * (S : ℂ) ^ 2)) * Complex.I_sq
  unfold g
  rw [e, hdy, Complex.exp_im]
  have him : (((((y ^ 2 - d ^ 2) / (2 * S ^ 2) : ℝ) : ℂ) + ((-(Real.pi / 2) : ℝ) : ℂ) * I)).im
      = -(Real.pi / 2) := by
    rw [Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one, zero_add]
  rw [him, Real.sin_neg, Real.sin_pi_div_two]
  have := Real.exp_pos ((((y ^ 2 - d ^ 2) / (2 * S ^ 2) : ℝ) : ℂ)
    + ((-(Real.pi / 2) : ℝ) : ℂ) * I).re
  nlinarith

lemma transl_single (S c : ℝ) (z : ℂ) : transl S {c} (fun _ => 1) z = g S (z - c) := by
  simp [transl]

/-- **Theorem P (iii), second half.** The exclusive part vanishes for every `G` if and only if all
the zeros are on the line. -/
theorem exclusive_zero_iff_pure (Z : Spectrum ι) (S : ℝ) (hS : 0 < S)
    (e : ι ≃ ι) (he : ∀ i, Z.γ (e i) = (starRingEnd ℂ) (Z.γ i)) :
    (∀ (cs : Finset ℝ) (a : ℝ → ℝ) (i : ι),
      transl S cs a (Z.γ i) - transl S cs a (Z.γ (e i)) = 0) ↔ Pure Z.γ := by
  constructor
  · intro h i
    by_contra hy
    obtain ⟨c, hc⟩ := exists_im_ne S hS (Z.γ i) hy
    have h1 := h {c} (fun _ => 1) i
    rw [he i, transl_conj, transl_single, sub_eq_zero] at h1
    exact hc (Complex.conj_eq_iff_im.mp h1.symm)
  · intro h cs a i
    rw [he i, Complex.conj_eq_iff_im.mpr (h i), sub_self]

/-- Proposition ♡: the Riemann hypothesis is the vanishing of the exclusive part. -/
theorem exclusive_zero_iff_RH (Z : Spectrum ι) (S : ℝ) (hS : 0 < S)
    (e : ι ≃ ι) (he : ∀ i, Z.γ (e i) = (starRingEnd ℂ) (Z.γ i)) :
    (∀ (cs : Finset ℝ) (a : ℝ → ℝ) (i : ι),
      transl S cs a (Z.γ i) - transl S cs a (Z.γ (e i)) = 0) ↔ RiemannHypothesis :=
  (exclusive_zero_iff_pure Z S hS e he).trans ⟨RH_of_pure Z, pure_of_RH Z⟩

/-- Proposition ♡: the Riemann hypothesis is `Q_S(G) = ‖ΦG‖²` for every `G`. -/
theorem form_eq_iff_pure (Z : Spectrum ι) (S : ℝ) (hS : 0 < S) :
    (∀ (cs : Finset ℝ) (a : ℝ → ℝ),
      Q Z.γ (transl S cs a) = ∑' i, ‖transl S cs a (Z.γ i)‖ ^ 2) ↔ Pure Z.γ := by
  constructor
  · intro h i
    by_contra hy
    obtain ⟨c, hc⟩ := exists_im_ne S hS (Z.γ i) hy
    have h1 := h {c} (fun _ => 1)
    have hN := summable_normsq Z S hS {c} (fun _ => 1)
    have hR := thmQV_summable_transl_sq Z S hS {c} (fun _ => 1)
    have hD := hN.sub hR
    have h0 : ∑' j, (‖transl S {c} (fun _ => 1) (Z.γ j)‖ ^ 2
        - ((transl S {c} (fun _ => 1) (Z.γ j)) ^ 2).re) = 0 := by
      rw [hN.tsum_sub hR]
      unfold Q at h1
      linarith
    have hpt : ∀ w : ℂ, ‖w‖ ^ 2 - (w ^ 2).re = 2 * w.im ^ 2 := fun w => by
      rw [Complex.sq_norm, Complex.normSq_apply, sq, Complex.mul_re]
      ring
    have hle := hD.le_tsum i (fun j _ => by rw [hpt]; positivity)
    rw [h0, hpt, transl_single] at hle
    have : 0 < (g S (Z.γ i - c)).im ^ 2 := by positivity
    linarith
  · intro h cs a
    exact form_eq_of_pure Z.γ h S cs a

/-! ## (iv): the signature along any map onto `Fix J` -/

section Signature

variable {R P : Type*} [Fintype R] [Fintype P] [DecidableEq R] [DecidableEq P]
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

omit [Fintype R] [Fintype P] [DecidableEq R] [DecidableEq P] in
lemma lift_subspace (A : E →ₗ[ℝ] (R ⊕ (P × Bool) → ℂ))
    (hsurj : ∀ y ∈ sFix R P, ∃ v, A v = y)
    (V₀ : Submodule ℝ (R ⊕ (P × Bool) → ℂ)) (hV₀ : V₀ ≤ sFix R P) :
    ∃ V : Submodule ℝ E, Module.finrank ℝ V = Module.finrank ℝ V₀ ∧
      ∀ v ∈ V, v ≠ 0 → A v ∈ V₀ ∧ A v ≠ 0 := by
  obtain ⟨U', hU⟩ := Submodule.exists_isCompl (LinearMap.ker A)
  obtain ⟨V, hVU, hdim, hV⟩ := exists_section A U' hU.symm V₀.subtype V₀.injective_subtype
    (fun d => hsurj _ (hV₀ d.2))
  refine ⟨V, hdim, fun v hv hne => ?_⟩
  obtain ⟨d, hd⟩ := hV v hv
  refine ⟨by rw [hd]; exact d.2, fun h0 => hne ?_⟩
  have hmem : v ∈ LinearMap.ker A ⊓ U' := ⟨h0, hVU hv⟩
  rw [hU.inf_eq_bot] at hmem
  exact (Submodule.mem_bot ℝ).mp hmem

/-- **Theorem S along a map onto `Fix J`.** If `A` maps the coefficients onto `Fix J`, the negative
index of `v ↦ Re⟨Av, MAv⟩` is exactly `r`, and its positive index exactly `p + r`. -/
theorem theoremS_surj (A : E →ₗ[ℝ] (R ⊕ (P × Bool) → ℂ)) (hA : ∀ v, A v ∈ sFix R P)
    (hsurj : ∀ y ∈ sFix R P, ∃ v, A v = y) :
    IsGreatest {d | ∃ V : Submodule ℝ E, (∀ v ∈ V, v ≠ 0 → sForm (A v) < 0)
      ∧ Module.finrank ℝ V = d} (Fintype.card P) ∧
    IsGreatest {d | ∃ V : Submodule ℝ E, (∀ v ∈ V, v ≠ 0 → 0 < sForm (A v))
      ∧ Module.finrank ℝ V = d} (Fintype.card R + Fintype.card P) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · obtain ⟨V₀, hV₀, hneg, hd⟩ := (theoremS_neg (R := R) (P := P)).1
    obtain ⟨V, hdim, hV⟩ := lift_subspace A hsurj V₀ hV₀
    exact ⟨V, fun v hv hne => hneg _ (hV v hv hne).1 (hV v hv hne).2, hdim.trans hd⟩
  · rintro d ⟨V, hneg, rfl⟩
    exact sNeg_finrank_le A V (fun v _ => hA v) hneg
  · obtain ⟨V₀, hV₀, hpos, hd⟩ := (theoremS_pos (R := R) (P := P)).1
    obtain ⟨V, hdim, hV⟩ := lift_subspace A hsurj V₀ hV₀
    exact ⟨V, fun v hv hne => hpos _ (hV v hv hne).1 (hV v hv hne).2, hdim.trans hd⟩
  · rintro d ⟨V, hpos, rfl⟩
    exact sPos_finrank_le A V (fun v _ => hA v) hpos

end Signature

/-! ## The law of the step, from below -/




/-! ## Theorem S: independence, eigenvalues, translates -/

section TheoremSConcrete

/-- **Independence is surjectivity.** The rows of a matrix are independent if and only if the map
`w ↦ (f_i · w)_i` is onto. -/
theorem linearIndependent_iff_surjective {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (f : m → n → ℝ) :
    LinearIndependent ℝ f ↔ Function.Surjective (Matrix.of f).mulVecLin := by
  have hrow : (Matrix.of f).row = f := by
    funext i j; rfl
  constructor
  · intro h
    have hr : (Matrix.of f).rank = Fintype.card m :=
      LinearIndependent.rank_matrix (M := Matrix.of f) (by rw [hrow]; exact h)
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fintype_fun_eq_card]
    exact hr
  · intro h
    have hr : (Matrix.of f).rank = Fintype.card m := by
      unfold Matrix.rank
      rw [LinearMap.range_eq_top.mpr h, finrank_top, Module.finrank_fintype_fun_eq_card]
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, ← hr,
      Matrix.rank_eq_finrank_span_row, hrow]

open Classical in
/-- **From indices to eigenvalues: a diagonalised form.** The largest dimension of a subspace on
which `w ↦ w·Aw` is positive definite is the number of positive diagonal entries. -/
theorem pos_index_of_diag {κ : Type*} [Fintype κ] [DecidableEq κ] (A U : Matrix κ κ ℝ) (lam : κ → ℝ)
    (hU : U.transpose * U = 1) (hU' : U * U.transpose = 1)
    (hA : A = U * Matrix.diagonal lam * U.transpose) :
    IsGreatest {d | ∃ V : Submodule ℝ (κ → ℝ), (∀ w ∈ V, w ≠ 0 → 0 < w ⬝ᵥ (A.mulVec w))
      ∧ Module.finrank ℝ V = d} (Fintype.card {j // 0 < lam j}) := by
  have hq : ∀ w : κ → ℝ, w ⬝ᵥ (A.mulVec w)
      = ∑ j, lam j * ((U.transpose.mulVec w) j) ^ 2 := by
    intro w
    rw [hA, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  have hinv : ∀ w : κ → ℝ, U.mulVec (U.transpose.mulVec w) = w := fun w => by
    rw [Matrix.mulVec_mulVec, hU', Matrix.one_mulVec]
  have hinv' : ∀ y : κ → ℝ, U.transpose.mulVec (U.mulVec y) = y := fun y => by
    rw [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
  refine ⟨?_, ?_⟩
  · -- attained: the vectors supported on the positive entries
    let ext : ({j // 0 < lam j} → ℝ) →ₗ[ℝ] (κ → ℝ) :=
      { toFun := fun y j => if h : 0 < lam j then y ⟨j, h⟩ else 0
        map_add' := by
          intro x y; funext j
          by_cases h : 0 < lam j <;> simp [h]
        map_smul' := by
          intro r y; funext j
          by_cases h : 0 < lam j <;> simp [h] }
    have hext : ∀ y (j : {j // 0 < lam j}), ext y j.1 = y j := fun y j => by
      show (if h : 0 < lam j.1 then y ⟨j.1, h⟩ else 0) = y j
      rw [dif_pos j.2]
    have hext0 : ∀ y (j : κ), ¬ 0 < lam j → ext y j = 0 := fun y j h => by
      show (if h : 0 < lam j then y ⟨j, h⟩ else 0) = 0
      rw [dif_neg h]
    let T : ({j // 0 < lam j} → ℝ) →ₗ[ℝ] (κ → ℝ) := U.mulVecLin ∘ₗ ext
    have hT : ∀ y, U.transpose.mulVec (T y) = ext y := fun y => hinv' _
    have hinj : Function.Injective T := by
      rw [injective_iff_map_eq_zero]
      intro y hy
      funext j
      have h0 := hT y
      rw [hy, Matrix.mulVec_zero] at h0
      have := congrFun h0 j.1
      rw [hext] at this
      simpa using this.symm
    refine ⟨LinearMap.range T, ?_, ?_⟩
    · rintro _ ⟨y, rfl⟩ hne
      rw [hq, hT]
      have hy : y ≠ 0 := by
        rintro rfl
        exact hne (map_zero T)
      obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hy
      have hsum : ∑ j, lam j * (ext y j) ^ 2 = ∑ j : {j // 0 < lam j}, lam j.1 * (y j) ^ 2 := by
        rw [← Fintype.sum_subtype_add_sum_subtype (fun j => 0 < lam j)
          (fun j => lam j * (ext y j) ^ 2)]
        have h2 : ∑ i : {x // ¬ 0 < lam x}, lam i.1 * (ext y i.1) ^ 2 = 0 :=
          Finset.sum_eq_zero (fun i _ => by rw [hext0 y i.1 i.2]; ring)
        rw [h2, add_zero]
        exact Finset.sum_congr rfl (fun j _ => by rw [hext])
      rw [hsum]
      have hj₀' : y j₀ ≠ 0 := hj₀
      refine Finset.sum_pos' (fun j _ => mul_nonneg j.2.le (sq_nonneg _)) ⟨j₀, Finset.mem_univ _, ?_⟩
      exact mul_pos j₀.2 (by positivity)
    · rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card]
  · -- upper bound: restriction to the positive entries is injective on `V`
    rintro d ⟨V, hpos, rfl⟩
    let res : (κ → ℝ) →ₗ[ℝ] ({j // 0 < lam j} → ℝ) :=
      { toFun := fun w j => (U.transpose.mulVec w) j.1
        map_add' := by
          intro x y; funext j
          simp [Matrix.mulVec_add]
        map_smul' := by
          intro r y; funext j
          simp [Matrix.mulVec_smul] }
    have hinj : Function.Injective (res ∘ₗ V.subtype) := by
      rw [injective_iff_map_eq_zero]
      rintro ⟨w, hw⟩ h0
      by_contra hne
      have hwne : w ≠ 0 := fun h => hne (Subtype.ext h)
      have hp := hpos w hw hwne
      rw [hq] at hp
      have hnonpos : ∑ j, lam j * ((U.transpose.mulVec w) j) ^ 2 ≤ 0 := by
        refine Finset.sum_nonpos (fun j _ => ?_)
        by_cases hj : 0 < lam j
        · have := congrFun h0 ⟨j, hj⟩
          have h2 : (U.transpose.mulVec w) j = 0 := this
          rw [h2]; simp
        · exact mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hj) (sq_nonneg _)
      linarith
    have := LinearMap.finrank_le_finrank_of_injective hinj
    rwa [Module.finrank_fintype_fun_eq_card] at this

open Classical in
/-- **The spectral count.** For a real symmetric matrix, the positive and negative indices of the
form are the numbers of positive and negative eigenvalues. -/
theorem indices_eq_eigenvalues {κ : Type*} [Fintype κ] [DecidableEq κ] (A : Matrix κ κ ℝ)
    (hA : A.IsHermitian) :
    IsGreatest {d | ∃ V : Submodule ℝ (κ → ℝ), (∀ w ∈ V, w ≠ 0 → 0 < w ⬝ᵥ (A.mulVec w))
      ∧ Module.finrank ℝ V = d} (Fintype.card {j // 0 < hA.eigenvalues j}) ∧
    IsGreatest {d | ∃ V : Submodule ℝ (κ → ℝ), (∀ w ∈ V, w ≠ 0 → w ⬝ᵥ (A.mulVec w) < 0)
      ∧ Module.finrank ℝ V = d} (Fintype.card {j // hA.eigenvalues j < 0}) := by
  set U : Matrix κ κ ℝ := (hA.eigenvectorUnitary : Matrix κ κ ℝ) with hUdef
  have hstar : star U = U.transpose := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hU : U.transpose * U = 1 := by
    have := Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.2
    rwa [hstar] at this
  have hU' : U * U.transpose = 1 := by
    have := Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.2
    rwa [hstar] at this
  have hspec : A = U * Matrix.diagonal hA.eigenvalues * U.transpose := by
    have h := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    rw [← hstar]
    simpa [RCLike.ofReal_real_eq_id] using h
  have hspecN : -A = U * Matrix.diagonal (fun j => -hA.eigenvalues j) * U.transpose := by
    have : Matrix.diagonal (fun j => -hA.eigenvalues j) = -Matrix.diagonal hA.eigenvalues := by
      ext i j
      by_cases h : i = j <;> simp [Matrix.diagonal, h]
    rw [this, Matrix.mul_neg, Matrix.neg_mul, ← hspec]
  have hP := pos_index_of_diag A U hA.eigenvalues hU hU' hspec
  have hN := pos_index_of_diag (-A) U (fun j => -hA.eigenvalues j) hU hU' hspecN
  have hneg : ∀ w : κ → ℝ, 0 < w ⬝ᵥ ((-A).mulVec w) ↔ w ⬝ᵥ (A.mulVec w) < 0 := fun w => by
    rw [Matrix.neg_mulVec, dotProduct_neg]
    exact neg_pos
  have hc : Fintype.card {j // 0 < -hA.eigenvalues j} = Fintype.card {j // hA.eigenvalues j < 0} :=
    Fintype.card_congr (Equiv.subtypeEquivRight (fun j => neg_pos))
  refine ⟨hP, ?_⟩
  rw [← hc]
  simpa only [hneg] using hN

variable {R P κ : Type*} [Fintype R] [Fintype P] [DecidableEq R] [DecidableEq P]
  [Fintype κ] [DecidableEq κ]

/-- The points of the finite model: real zeros `γ_a`, pairs `γ_j ± iδ_j`. -/
def zPt (x : R → ℝ) (y δ : P → ℝ) : R ⊕ (P × Bool) → ℂ
  | Sum.inl a => (x a : ℂ)
  | Sum.inr (j, true) => (y j : ℂ) + (δ j : ℂ) * I
  | Sum.inr (j, false) => (y j : ℂ) - (δ j : ℂ) * I

omit [Fintype R] [Fintype P] [DecidableEq R] [DecidableEq P] in
lemma zPt_conj (x : R → ℝ) (y δ : P → ℝ) (i : R ⊕ (P × Bool)) :
    zPt x y δ (sCj i) = (starRingEnd ℂ) (zPt x y δ i) := by
  rcases i with a | ⟨j, b⟩
  · simp [sCj, zPt]
  · cases b <;> simp [sCj, zPt, sub_eq_add_neg]

/-- `a(γ)_k = g_S(γ − c_k)`. -/
def aVec (S : ℝ) (c : κ → ℝ) (x : R → ℝ) (y δ : P → ℝ) (i : R ⊕ (P × Bool)) (k : κ) : ℂ :=
  g S (zPt x y δ i - c k)

/-- `W = Σ_ρ Re(a(γ_ρ) a(γ_ρ)ᵀ)`. -/
def WMat (S : ℝ) (c : κ → ℝ) (x : R → ℝ) (y δ : P → ℝ) : Matrix κ κ ℝ :=
  fun k l => ∑ i, (aVec S c x y δ i k * aVec S c x y δ i l).re


/-- The vector `(w ↦ Σ_k w_k a(γ_ρ)_k)_ρ`. -/
def AMap (S : ℝ) (c : κ → ℝ) (x : R → ℝ) (y δ : P → ℝ) :
    (κ → ℝ) →ₗ[ℝ] (R ⊕ (P × Bool) → ℂ) where
  toFun w i := ∑ k, (w k : ℂ) * aVec S c x y δ i k
  map_add' := by
    intro u v; funext i
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' := by
    intro r u; funext i
    simp [Finset.smul_sum, mul_assoc]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    first
      | exact (Complex.real_smul).symm

omit [DecidableEq κ] [Fintype R] [Fintype P] [DecidableEq R] [DecidableEq P] in
lemma AMap_mem (S : ℝ) (c : κ → ℝ) (x : R → ℝ) (y δ : P → ℝ) (w : κ → ℝ) :
    AMap S c x y δ w ∈ sFix R P := by
  intro i
  show ∑ k, (w k : ℂ) * aVec S c x y δ (sCj i) k = star (∑ k, (w k : ℂ) * aVec S c x y δ i k)
  rw [Complex.star_def, map_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [map_mul, Complex.conj_ofReal]
  unfold aVec
  rw [zPt_conj, g_conj]

lemma sum_comm3 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] (F : α → β → γ → ℝ) :
    ∑ a, ∑ b, ∑ c, F a b c = ∑ b, ∑ c, ∑ a, F a b c := by
  calc ∑ a, ∑ b, ∑ c, F a b c = ∑ b, ∑ a, ∑ c, F a b c := Finset.sum_comm
    _ = ∑ b, ∑ c, ∑ a, F a b c := Finset.sum_congr rfl (fun b _ => Finset.sum_comm)

omit [DecidableEq κ] [DecidableEq R] [DecidableEq P] in
/-- The form of `W` is the form on `Fix J`. -/
lemma form_WMat (S : ℝ) (c : κ → ℝ) (x : R → ℝ) (y δ : P → ℝ) (w : κ → ℝ) :
    w ⬝ᵥ ((WMat S c x y δ).mulVec w) = sForm (AMap S c x y δ w) := by
  have hmem := AMap_mem S c x y δ w
  have h1 : sForm (AMap S c x y δ w) = ∑ i, ((AMap S c x y δ w i) ^ 2).re := by
    unfold sForm
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hi : sMirror (AMap S c x y δ w) i = star (AMap S c x y δ w i) := hmem i
    rw [hi, Complex.star_def, sq, ← map_mul, Complex.conj_re]
  have h2 : ∀ i, ((AMap S c x y δ w i) ^ 2).re
      = ∑ k, ∑ l, w k * w l * (aVec S c x y δ i k * aVec S c x y δ i l).re := by
    intro i
    show ((∑ k, (w k : ℂ) * aVec S c x y δ i k) ^ 2).re = _
    rw [sq, Finset.sum_mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    have e : (w k : ℂ) * aVec S c x y δ i k * ((w l : ℂ) * aVec S c x y δ i l)
        = ((w k * w l : ℝ) : ℂ) * (aVec S c x y δ i k * aVec S c x y δ i l) := by
      push_cast; ring
    rw [e, Complex.re_ofReal_mul]
  rw [h1, Finset.sum_congr rfl (fun i _ => h2 i)]
  have hL : w ⬝ᵥ ((WMat S c x y δ).mulVec w) = ∑ k, ∑ l, ∑ i,
      w k * w l * (aVec S c x y δ i k * aVec S c x y δ i l).re := by
    simp only [dotProduct, Matrix.mulVec, WMat, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ =>
      Finset.sum_congr rfl (fun i _ => by ring)))
  rw [hL]
  exact (sum_comm3 (fun i k l => w k * w l * (aVec S c x y δ i k * aVec S c x y δ i l).re)).symm

/-- The rows of the theorem: `a(γ_a)`, `u_j`, `v_j`, with `a(γ_j + iδ_j) = u_j + i v_j`. -/
def rowsS (S : ℝ) (c : κ → ℝ) (x : R → ℝ) (y δ : P → ℝ) : R ⊕ (P ⊕ P) → κ → ℝ
  | Sum.inl a => fun k => (aVec S c x y δ (Sum.inl a) k).re
  | Sum.inr (Sum.inl j) => fun k => (aVec S c x y δ (Sum.inr (j, true)) k).re
  | Sum.inr (Sum.inr j) => fun k => (aVec S c x y δ (Sum.inr (j, true)) k).im

omit [Fintype R] [Fintype P] [DecidableEq R] [DecidableEq P] [DecidableEq κ] in
lemma AMap_re (S : ℝ) (c : κ → ℝ) (x : R → ℝ) (y δ : P → ℝ) (w : κ → ℝ) (i) :
    (AMap S c x y δ w i).re = ∑ k, w k * (aVec S c x y δ i k).re := by
  show (∑ k, (w k : ℂ) * aVec S c x y δ i k).re = _
  rw [Complex.re_sum]
  exact Finset.sum_congr rfl (fun k _ => Complex.re_ofReal_mul _ _)

omit [Fintype R] [Fintype P] [DecidableEq R] [DecidableEq P] [DecidableEq κ] in
lemma AMap_im (S : ℝ) (c : κ → ℝ) (x : R → ℝ) (y δ : P → ℝ) (w : κ → ℝ) (i) :
    (AMap S c x y δ w i).im = ∑ k, w k * (aVec S c x y δ i k).im := by
  show (∑ k, (w k : ℂ) * aVec S c x y δ i k).im = _
  rw [Complex.im_sum]
  exact Finset.sum_congr rfl (fun k _ => Complex.im_ofReal_mul _ _)

omit [Fintype R] [Fintype P] [DecidableEq R] [DecidableEq P] [DecidableEq κ] in
lemma rows_mulVec (S : ℝ) (c : κ → ℝ) (x : R → ℝ) (y δ : P → ℝ) (w : κ → ℝ) :
    (Matrix.of (rowsS S c x y δ)).mulVecLin w = fun t => match t with
      | Sum.inl a => (AMap S c x y δ w (Sum.inl a)).re
      | Sum.inr (Sum.inl j) => (AMap S c x y δ w (Sum.inr (j, true))).re
      | Sum.inr (Sum.inr j) => (AMap S c x y δ w (Sum.inr (j, true))).im := by
  funext t
  rcases t with a | j | j
  · show (Matrix.of (rowsS S c x y δ)).mulVecLin w (Sum.inl a) = (AMap S c x y δ w (Sum.inl a)).re
    rw [AMap_re]
    simp [Matrix.mulVec, dotProduct, rowsS, mul_comm]
  · show (Matrix.of (rowsS S c x y δ)).mulVecLin w (Sum.inr (Sum.inl j))
      = (AMap S c x y δ w (Sum.inr (j, true))).re
    rw [AMap_re]
    simp [Matrix.mulVec, dotProduct, rowsS, mul_comm]
  · show (Matrix.of (rowsS S c x y δ)).mulVecLin w (Sum.inr (Sum.inr j))
      = (AMap S c x y δ w (Sum.inr (j, true))).im
    rw [AMap_im]
    simp [Matrix.mulVec, dotProduct, rowsS, mul_comm]

/-- **Independence is surjectivity onto `Fix J`.** -/
theorem independent_iff_onto_fix (S : ℝ) (c : κ → ℝ) (x : R → ℝ) (y δ : P → ℝ) :
    LinearIndependent ℝ (rowsS S c x y δ)
      ↔ ∀ v ∈ sFix R P, ∃ w, AMap S c x y δ w = v := by
  rw [linearIndependent_iff_surjective]
  constructor
  · intro hs v hv
    obtain ⟨w, hw⟩ := hs (fun t => match t with
      | Sum.inl a => (v (Sum.inl a)).re
      | Sum.inr (Sum.inl j) => (v (Sum.inr (j, true))).re
      | Sum.inr (Sum.inr j) => (v (Sum.inr (j, true))).im)
    rw [rows_mulVec] at hw
    refine ⟨w, ?_⟩
    have hA := AMap_mem S c x y δ w
    have htrue : ∀ j, AMap S c x y δ w (Sum.inr (j, true)) = v (Sum.inr (j, true)) := fun j =>
      Complex.ext (congrFun hw (Sum.inr (Sum.inl j))) (congrFun hw (Sum.inr (Sum.inr j)))
    funext i
    rcases i with a | ⟨j, b⟩
    · exact Complex.ext (congrFun hw (Sum.inl a)) (by rw [sFix_inl hA, sFix_inl hv])
    · cases b
      · have h1 := hA (Sum.inr (j, true))
        have h2 := hv (Sum.inr (j, true))
        simp only [sCj, Bool.not_true] at h1 h2
        rw [h1, h2, htrue]
      · exact htrue j
  · intro hs t
    let v : R ⊕ (P × Bool) → ℂ := fun i => match i with
      | Sum.inl a => (t (Sum.inl a) : ℂ)
      | Sum.inr (j, true) => (t (Sum.inr (Sum.inl j)) : ℂ) + (t (Sum.inr (Sum.inr j)) : ℂ) * I
      | Sum.inr (j, false) => (t (Sum.inr (Sum.inl j)) : ℂ) - (t (Sum.inr (Sum.inr j)) : ℂ) * I
    have hv : v ∈ sFix R P := by
      intro i
      rcases i with a | ⟨j, b⟩
      · simp [v, sCj]
      · cases b <;> simp [v, sCj, sub_eq_add_neg]
    obtain ⟨w, hw⟩ := hs v hv
    refine ⟨w, ?_⟩
    rw [rows_mulVec, hw]
    funext s
    rcases s with a | j | j <;> simp [v]

open Classical in
/-- **Theorem S, as stated in the paper.** Under the independence of `a(γ_a)`, `u_j`, `v_j`, the
matrix `W = Σ_ρ Re(a(γ_ρ) a(γ_ρ)ᵀ)` of the translates `g_S(z − c_k)` has exactly `p + r` positive and
`r` negative eigenvalues. -/
theorem theoremS_translates (S : ℝ) (c : κ → ℝ) (x : R → ℝ) (y δ : P → ℝ)
    (hind : LinearIndependent ℝ (rowsS S c x y δ))
    (hW : (WMat S c x y δ).IsHermitian) :
    Fintype.card {j // 0 < hW.eigenvalues j} = Fintype.card R + Fintype.card P ∧
    Fintype.card {j // hW.eigenvalues j < 0} = Fintype.card P := by
  obtain ⟨hN, hP⟩ := theoremS_surj (AMap S c x y δ) (AMap_mem S c x y δ)
    ((independent_iff_onto_fix S c x y δ).mp hind)
  obtain ⟨hP', hN'⟩ := indices_eq_eigenvalues (WMat S c x y δ) hW
  simp only [form_WMat] at hP' hN'
  exact ⟨hP'.unique hP, hN'.unique hN⟩

end TheoremSConcrete

end Topimatic.PresenceAlign

