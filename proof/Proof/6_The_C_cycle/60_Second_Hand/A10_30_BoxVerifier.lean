/- Second Hand (cycle C, reception); edge served: A10 (soundness of a checked reading), with T15 for
the panels of Alicia's Hand.
Principal attachment: A10; location: Proof.
Used by the 33 anchors: none.
Box check, step 3: the verifier.
Part 1: `(s-1)ζ(s)` as a finite sum of terms `q(s)·b^(-s)` plus the Euler–Maclaurin remainder,
and the derivative of such a term, which has the same form.
Architecture: as in the `HasLogBound` mechanism of the condensed version github.com/lsernau/grh-lean
(module `New/Reduction/Data/Magnitudes`), derived from Levent Alpöge's formal proof of the
(Generalized) Riemann Hypothesis in Lean 4, 2026 (sources: alpo.ge/lean.tar.gz),
bounds are composed along the structure of the expression, and each constructor is proved sound
once. Here the bounds are numerical enclosures (balls) evaluated by the kernel, whereas
`HasLogBound` tracks asymptotic exponents; no code is shared. -/
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_28_BoxBallSound
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_29_BoxPiBall
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_37_EulerMaclaurin

open Set Filter Topology

namespace Topimatic.BoxCheck

variable {np : ℕ}

/-- A term `q(s)·b^(-s)`: the coefficients of `q` in `s`, and the base `b ≥ 1`. -/
structure Term where
  poly : List ℂ
  base : ℕ

noncomputable def Term.val (t : Term) (s : ℂ) : ℂ := peval t.poly s * (t.base : ℂ) ^ (-s)

/-- The derivative of a term: `(q' - (log b) q)(s)·b^(-s)`. -/
noncomputable def Term.deriv (t : Term) : Term :=
  ⟨padd (pderiv t.poly) (pscale (-(Real.log t.base : ℂ)) t.poly), t.base⟩

theorem Term.hasDerivAt (t : Term) (hb : 1 ≤ t.base) (s : ℂ) :
    HasDerivAt t.val (t.deriv.val s) s := by
  have hb0 : (t.base : ℂ) ≠ 0 := by exact_mod_cast (by omega : t.base ≠ 0)
  have hq := peval_hasDerivAt t.poly s
  have hc : HasDerivAt (fun x : ℂ => (t.base : ℂ) ^ (-x))
      ((t.base : ℂ) ^ (-s) * Complex.log t.base * (-1)) s :=
    (hasDerivAt_id s).neg.const_cpow (Or.inl hb0)
  have h := hq.mul hc
  have hlog : Complex.log (t.base : ℂ) = ((Real.log t.base : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_log (by positivity)]
  unfold Term.val Term.deriv
  convert h using 1
  simp only [peval_padd, peval_pscale, hlog]
  ring

/-- Apply the derivative `k` times. -/
noncomputable def Term.derivN (t : Term) : ℕ → Term
  | 0 => t
  | k + 1 => (t.derivN k).deriv

theorem Term.derivN_base (t : Term) : ∀ k, (t.derivN k).base = t.base
  | 0 => rfl
  | k + 1 => by simp [Term.derivN, Term.deriv, Term.derivN_base t k]

/-! The terms of `(s-1)ζ(s)` at order `m` and cut `N`. -/

/-- The head term `(s-1)·n^(-s)`. -/
noncomputable def headTerm (n : ℕ) : Term := ⟨[-1, 1], n⟩

open EulerMaclaurin in
/-- The polynomial factor of the `N`-term, as a function of `s`. -/
noncomputable def qNfun (m N : ℕ) (s : ℂ) : ℂ :=
  N + (s - 1) / 2 +
    ∑ j ∈ Finset.Ico 1 m, (-1 : ℂ) ^ j * coef j 0 * (s - 1) * pw s j * ((N : ℂ) ^ j)⁻¹

/-- The finite part, `k` times differentiated: head terms and the `N`-term. -/
noncomputable def zetaFinite (N : ℕ) (qN : List ℂ) (k : ℕ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.Ico 1 N, ((headTerm n).derivN k).val s + ((⟨qN, N⟩ : Term).derivN k).val s

theorem zetaFinite_hasDerivAt {N : ℕ} (hN : 1 ≤ N) (qN : List ℂ) (k : ℕ) (s : ℂ) :
    HasDerivAt (zetaFinite N qN k) (zetaFinite N qN (k + 1) s) s := by
  unfold zetaFinite
  refine (HasDerivAt.fun_sum fun n hn => ?_).add ?_
  · have hn1 : 1 ≤ n := (Finset.mem_Ico.mp hn).1
    exact ((headTerm n).derivN k).hasDerivAt (by rw [Term.derivN_base]; exact hn1) s
  · exact ((⟨qN, N⟩ : Term).derivN k).hasDerivAt (by rw [Term.derivN_base]; exact hN) s

open EulerMaclaurin in
/-- The finite part is the regularized Euler–Maclaurin expression plus `(s-1)` times the
remainder. -/
theorem zetaFinite_zero (m : ℕ) {N : ℕ} (hN : 1 ≤ N) {qN : List ℂ}
    (hq : ∀ s, peval qN s = qNfun m N s) (s : ℂ) :
    zetaFinite N qN 0 s = emReg m N s + (s - 1) * emRem m N s := by
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hfam : ∀ j : ℕ, fam s j N = pw s j * (N : ℂ) ^ (-s) * ((N : ℂ) ^ j)⁻¹ := by
    intro j
    unfold fam
    push_cast
    rw [show -s - (j : ℂ) = -s + -(j : ℂ) by ring, Complex.cpow_add _ _ hN0,
      show (N : ℂ) ^ (-(j : ℂ)) = ((N : ℂ) ^ j)⁻¹ by rw [Complex.cpow_neg, Complex.cpow_natCast]]
    ring
  have hone : (N : ℂ) ^ (1 - s) = (N : ℂ) * (N : ℂ) ^ (-s) := by
    rw [show (1 : ℂ) - s = 1 + -s by ring, Complex.cpow_add _ _ hN0, Complex.cpow_one]
  have hp : peval [-1, 1] s = s - 1 := by simp [peval]; ring
  have h0 : fam s 0 N = (N : ℂ) ^ (-s) := by rw [hfam]; simp [pw]
  have h2 : (∑ j ∈ Finset.Ico 1 m, (-1 : ℂ) ^ j * coef j 0 * (s - 1) * pw s j * ((N : ℂ) ^ j)⁻¹) *
      (N : ℂ) ^ (-s) = (s - 1) * ∑ j ∈ Finset.Ico 1 m, (-1 : ℂ) ^ j * coef j 0 * fam s j N := by
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [hfam]; ring
  unfold zetaFinite emReg
  simp only [Term.derivN, headTerm, Term.val, hq, hp]
  rw [← Finset.mul_sum, show qNfun m N s * (N : ℂ) ^ (-s) = N * (N : ℂ) ^ (-s) +
      (s - 1) / 2 * (N : ℂ) ^ (-s) + (∑ j ∈ Finset.Ico 1 m, (-1 : ℂ) ^ j * coef j 0 * (s - 1) *
        pw s j * ((N : ℂ) ^ j)⁻¹) * (N : ℂ) ^ (-s) by unfold qNfun; ring, h2, h0, hone]
  ring

/-! The remainder `E = (s-1)·emRem`, bounded uniformly on a disc. -/

open EulerMaclaurin in
theorem norm_E_uniform {k : ℕ} (hk : k ≠ 0) {N : ℕ} (hN : 1 ≤ N) {c : ℂ} {r A B σ₀ : ℝ}
    (hA : ‖c - 1‖ + r ≤ A) (hB : ‖c‖ + r ≤ B) (hσ : σ₀ ≤ c.re - r) (hp : 1 < σ₀ + 2 * k)
    {w : ℂ} (hw : ‖w - c‖ ≤ r) :
    ‖(w - 1) * emRem (2 * k) N w‖ ≤
      A * (∏ i ∈ Finset.range (2 * k), (B + i)) *
        (2 / (2 * Real.pi) ^ (2 * k) * (Real.pi ^ 2 / 6)) *
        ((N : ℝ) ^ (-(σ₀ + 2 * k)) + (N : ℝ) ^ (1 - (σ₀ + 2 * k)) / (σ₀ + 2 * k - 1)) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hre : σ₀ ≤ w.re := by
    have := Complex.abs_re_le_norm (w - c)
    rw [Complex.sub_re] at this
    linarith [(abs_le.mp (this.trans hw)).1]
  have hpw : 1 < w.re + 2 * k := by linarith
  have hE := norm_emRem_le hk hN hpw
  have h1 : ‖w - 1‖ ≤ A := by
    calc ‖w - 1‖ = ‖(w - c) + (c - 1)‖ := by ring_nf
      _ ≤ ‖w - c‖ + ‖c - 1‖ := norm_add_le _ _
      _ ≤ A := by linarith
  have hwn : ‖w‖ ≤ B := by
    calc ‖w‖ = ‖(w - c) + c‖ := by ring_nf
      _ ≤ ‖w - c‖ + ‖c‖ := norm_add_le _ _
      _ ≤ B := by linarith
  have h2 : ‖pw w (2 * k)‖ ≤ ∏ i ∈ Finset.range (2 * k), (B + i) :=
    (norm_pw_le w (2 * k)).trans (prod_mono (norm_nonneg _) hwn _)
  have h3 : (N : ℝ) ^ (-(w.re + 2 * k)) ≤ (N : ℝ) ^ (-(σ₀ + 2 * k)) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have h4 : (N : ℝ) ^ (1 - (w.re + 2 * k)) / (w.re + 2 * k - 1) ≤
      (N : ℝ) ^ (1 - (σ₀ + 2 * k)) / (σ₀ + 2 * k - 1) := by
    apply div_le_div₀ (by positivity) (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith))
      (by linarith) (by linarith)
  have hC : 0 ≤ 2 / (2 * Real.pi) ^ (2 * k) * (Real.pi ^ 2 / 6) := by positivity
  rw [norm_mul]
  calc ‖w - 1‖ * ‖emRem (2 * k) N w‖
      ≤ A * (‖pw w (2 * k)‖ * (2 / (2 * Real.pi) ^ (2 * k) * (Real.pi ^ 2 / 6)) *
          ((N : ℝ) ^ (-(w.re + 2 * k)) + (N : ℝ) ^ (1 - (w.re + 2 * k)) / (w.re + 2 * k - 1))) := by
        gcongr
        exact le_trans (norm_nonneg _) h1
    _ ≤ A * ((∏ i ∈ Finset.range (2 * k), (B + i)) * (2 / (2 * Real.pi) ^ (2 * k) * (Real.pi ^ 2 / 6)) *
          ((N : ℝ) ^ (-(σ₀ + 2 * k)) + (N : ℝ) ^ (1 - (σ₀ + 2 * k)) / (σ₀ + 2 * k - 1))) := by
        have hr0 : 0 ≤ r := le_trans (norm_nonneg _) hw
        have hA0 : 0 ≤ A := le_trans (by positivity) hA
        have hB0 : 0 ≤ B := le_trans (by positivity) hB
        have hS0 : 0 ≤ (N : ℝ) ^ (-(w.re + 2 * k)) + (N : ℝ) ^ (1 - (w.re + 2 * k)) / (w.re + 2 * k - 1) :=
          add_nonneg (by positivity) (div_nonneg (by positivity) (by linarith))
        have hP0 : 0 ≤ (∏ i ∈ Finset.range (2 * k), (B + i)) * (2 / (2 * Real.pi) ^ (2 * k) * (Real.pi ^ 2 / 6)) :=
          mul_nonneg (Finset.prod_nonneg fun i _ => by positivity) hC
        exact mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_right h2 hC)
          (add_le_add h3 h4) hS0 hP0) hA0
    _ = _ := by ring

/-! A term in balls, its approximant at a centre, and its error. -/

/-- Ball data of a term: coefficients of `q` in `s`, the base `b`, a ball `Z` of `b^(-c)`,
a ball `L` of `log b`, and an upper bound `LU` of `log b · 2^P`. -/
structure TermB where
  poly : List CBall
  base : ℕ
  Z : CBall
  L : Ball
  LU : ℕ

/-- The real ball `L` as a complex ball. -/
def ofRealB (L : Ball) : CBall := ⟨L, zeroB⟩

theorem ofRealB_sound {P : ℕ} {L : Ball} {x : ℝ} (h : L.Contains P x) :
    (ofRealB L).Contains P (x : ℂ) :=
  ⟨by simpa using h, by simpa using zeroB_sound P⟩

/-- The derivative of a shifted polynomial is the shifted derivative. -/
theorem pderiv_shift {p pv : List ℂ} {c : ℂ} (h : ∀ v, peval pv v = peval p (c + v)) (v : ℂ) :
    peval (pderiv pv) v = peval (pderiv p) (c + v) := by
  have h1 := peval_hasDerivAt pv v
  have h2 : HasDerivAt (fun w => peval p (c + w)) (peval (pderiv p) (c + v)) v :=
    (peval_hasDerivAt p (c + v)).comp_const_add c v
  have hf : (fun w => peval pv w) = fun w => peval p (c + w) := funext h
  rw [hf] at h1
  exact h1.unique h2

/-- The term data is sound for the term `T` at the centre `c`: its ball polynomial holds the
coefficients, in `v`, of `v ↦ q(c + v)`. -/
structure TermB.Sound (P : ℕ) (c : ℂ) (t : TermB) (T : Term) : Prop where
  polyAt : ∃ pv : List ℂ, LContains P t.poly pv ∧ ∀ v, peval pv v = peval T.poly (c + v)
  base : t.base = T.base
  one_le : 1 ≤ T.base
  Z : t.Z.Contains P ((T.base : ℂ) ^ (-c))
  L : t.L.Contains P (Real.log T.base)
  LU : Real.log T.base * 2 ^ P ≤ t.LU

def TermB.derivB (P : ℕ) (t : TermB) : TermB :=
  { t with poly := bpadd (bpderiv t.poly) (bpscale P (cneg (ofRealB t.L)) t.poly) }

theorem TermB.derivB_sound {P : ℕ} {c : ℂ} {t : TermB} {T : Term} (h : t.Sound P c T) :
    (t.derivB P).Sound P c T.deriv where
  polyAt := by
    obtain ⟨pv, hpv, he⟩ := h.polyAt
    refine ⟨padd (pderiv pv) (pscale (-(Real.log T.base : ℂ)) pv),
      bpadd_sound (bpderiv_sound hpv) (bpscale_sound (cneg_sound (ofRealB_sound h.L)) hpv),
      fun v => ?_⟩
    simp only [Term.deriv, peval_padd, peval_pscale, pderiv_shift he v, he v]
  base := h.base
  one_le := h.one_le
  Z := h.Z
  L := h.L
  LU := h.LU

/-- The approximant of the term near the centre, by `K` Taylor terms of the exponential. -/
def TermB.approx (P K : ℕ) (t : TermB) : List CBall :=
  bpmul P t.poly (bpscale P t.Z (beTerms P (cneg (ofRealB t.L)) 0 K (oneC P)))

def TermB.err (P K δ : ℕ) (t : TermB) : ℕ :=
  termErr P K (pabsUB P δ t.poly) (cnormUB t.Z) δ t.LU

/-- The test that makes the bound of `term_approx` applicable: `‖v‖ log b ≤ 1`. -/
def TermB.ok (P δ : ℕ) (t : TermB) : Bool := Nat.ble (δ * t.LU) (2 ^ (2 * P))

/-- **One term**: its ball approximant holds a polynomial within `err` of the term. -/
theorem TermB.approx_err {P K δ : ℕ} (hK : 0 < K) {c : ℂ} {t : TermB} {T : Term}
    (h : t.Sound P c T) (hok : t.ok P δ = true) :
    ∃ a : List ℂ, LContains P (t.approx P K) a ∧
      ∀ v : ℂ, ‖v‖ * 2 ^ P ≤ δ → ‖T.val (c + v) - peval a v‖ * 2 ^ P ≤ t.err P K δ := by
  obtain ⟨pv, hpv, he⟩ := h.polyAt
  have hL : t.L.Contains P (Real.log T.base) := h.L
  refine ⟨pmul pv (pscale ((T.base : ℂ) ^ (-c)) (eTerms (-(Real.log T.base : ℂ)) 0 K)),
    bpmul_sound hpv (bpscale_sound h.Z (beTerms_sound (cneg_sound (ofRealB_sound hL)) K 0 (oneC P)
      (by simpa using oneC_sound P))), fun v hv => ?_⟩
  have hq : (0 : ℝ) < 2 ^ P := by positivity
  have hb : (1 : ℝ) ≤ T.base := by exact_mod_cast h.one_le
  have hlog : 0 ≤ Real.log T.base := Real.log_nonneg hb
  have hlogv : ‖v‖ * Real.log T.base ≤ 1 := by
    have h1 : (δ : ℝ) * t.LU ≤ 2 ^ (2 * P) := by exact_mod_cast Nat.ble_eq.mp hok
    have h2 : (‖v‖ * 2 ^ P) * (Real.log T.base * 2 ^ P) ≤ (δ : ℝ) * t.LU :=
      mul_le_mul hv h.LU (by positivity) (by positivity)
    have h3 : (‖v‖ * Real.log T.base) * (2 ^ P * 2 ^ P) ≤ 1 * (2 ^ P * 2 ^ P) := by
      calc (‖v‖ * Real.log T.base) * (2 ^ P * 2 ^ P) = (‖v‖ * 2 ^ P) * (Real.log T.base * 2 ^ P) := by ring
        _ ≤ (δ : ℝ) * t.LU := h2
        _ ≤ 2 ^ (2 * P) := h1
        _ = 1 * (2 ^ P * 2 ^ P) := by rw [mul_comm 2 P, pow_mul, sq]; ring
    exact le_of_mul_le_mul_right h3 (by positivity)
  have hK' := term_approx (q := fun s => peval T.poly s) (Q := pv) (c := c) he hb hK hlogv
  unfold Term.val
  refine le_trans (mul_le_mul_of_nonneg_right hK' hq.le) ?_
  have hQU := pabsUB_sound hv hpv
  rw [he] at hQU
  have hZU := norm_le_of_contains h.Z
  exact termErr_sound hK (norm_nonneg _) (norm_nonneg _) hlog hQU hZU hv h.LU

/-! The finite part as a list of terms. -/

theorem sum_Ico_eq_list (f : ℕ → ℂ) : ∀ N : ℕ,
    ∑ n ∈ Finset.Ico 1 (N + 1), f n = ((List.range' 1 N).map f).sum
  | 0 => by simp
  | N + 1 => by
    rw [Finset.sum_Ico_succ_top (by omega), sum_Ico_eq_list f N, List.range'_concat,
      List.map_append, List.sum_append]
    simp [add_comm]

/-! The declared enclosure of `1/(2π)`. -/

/-! `(s-1)ζ(s)` and its derivatives, from the finite part and the remainder. -/

open EulerMaclaurin

/-- The remainder part `E(s) = (s-1)·emRem(s)`. -/
noncomputable def remE (m N : ℕ) (s : ℂ) : ℂ := (s - 1) * emRem m N s

theorem remE_differentiableOn (m : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    DifferentiableOn ℂ (remE m N) {s | 1 - (m : ℝ) < s.re} := by
  have h : DifferentiableOn ℂ (emRem m N) {s | 1 - (m : ℝ) < s.re} :=
    (differentiableOn_remainder m hN).const_mul _
  exact (differentiableOn_id.sub_const 1).mul h

theorem halfPlane_open (m : ℕ) : IsOpen {s : ℂ | 1 - (m : ℝ) < s.re} :=
  isOpen_lt continuous_const Complex.continuous_re

theorem zr_eq_finite (m : ℕ) (hm : 1 ≤ m) {N : ℕ} (hN : 1 ≤ N) {qN : List ℂ}
    (hq : ∀ s, peval qN s = qNfun m N s) {s : ℂ} (hs : 1 - (m : ℝ) < s.re) :
    zr s = zetaFinite N qN 0 s - remE m N s := by
  rw [zr_eq_emReg m hm hN hs, zetaFinite_zero m hN hq, remE]
  ring

/-- Near any point of the half-plane, `zr` is the finite part minus the remainder. -/
theorem zr_eventuallyEq (m : ℕ) (hm : 1 ≤ m) {N : ℕ} (hN : 1 ≤ N) {qN : List ℂ}
    (hq : ∀ s, peval qN s = qNfun m N s) {s : ℂ} (hs : 1 - (m : ℝ) < s.re) :
    zr =ᶠ[𝓝 s] fun w => zetaFinite N qN 0 w - remE m N w := by
  filter_upwards [(halfPlane_open m).mem_nhds hs] with w hw using zr_eq_finite m hm hN hq hw

theorem deriv_zr_eq (m : ℕ) (hm : 1 ≤ m) {N : ℕ} (hN : 1 ≤ N) {qN : List ℂ}
    (hq : ∀ s, peval qN s = qNfun m N s) {s : ℂ} (hs : 1 - (m : ℝ) < s.re) :
    deriv zr s = zetaFinite N qN 1 s - deriv (remE m N) s := by
  rw [(zr_eventuallyEq m hm hN hq hs).deriv_eq]
  have hE : DifferentiableAt ℂ (remE m N) s :=
    (remE_differentiableOn m hN).differentiableAt ((halfPlane_open m).mem_nhds hs)
  exact ((zetaFinite_hasDerivAt hN qN 0 s).sub hE.hasDerivAt).deriv

theorem deriv_zr_eventuallyEq (m : ℕ) (hm : 1 ≤ m) {N : ℕ} (hN : 1 ≤ N) {qN : List ℂ}
    (hq : ∀ s, peval qN s = qNfun m N s) {s : ℂ} (hs : 1 - (m : ℝ) < s.re) :
    deriv zr =ᶠ[𝓝 s] fun w => zetaFinite N qN 1 w - deriv (remE m N) w := by
  filter_upwards [(halfPlane_open m).mem_nhds hs] with w hw using deriv_zr_eq m hm hN hq hw

theorem deriv2_zr_eq (m : ℕ) (hm : 1 ≤ m) {N : ℕ} (hN : 1 ≤ N) {qN : List ℂ}
    (hq : ∀ s, peval qN s = qNfun m N s) {s : ℂ} (hs : 1 - (m : ℝ) < s.re) :
    deriv (deriv zr) s = zetaFinite N qN 2 s - deriv (deriv (remE m N)) s := by
  rw [(deriv_zr_eventuallyEq m hm hN hq hs).deriv_eq]
  have hE : DifferentiableOn ℂ (remE m N) {s | 1 - (m : ℝ) < s.re} := remE_differentiableOn m hN
  have hE' : DifferentiableAt ℂ (deriv (remE m N)) s :=
    ((hE.analyticOnNhd (halfPlane_open m)).deriv s hs).differentiableAt
  exact ((zetaFinite_hasDerivAt hN qN 1 s).sub hE'.hasDerivAt).deriv

/-! Balls of the Euler–Maclaurin coefficients `coef j 0 = B_{j+1}/(j+1)!`. -/

/-- A ball holding every real of `[p₁/q₁, p₂/q₂]`. -/
def intervalBall (P p₁ q₁ p₂ q₂ : ℕ) : Ball :=
  ⟨false, p₁ * 2 ^ P / q₁, (p₂ * q₁ - p₁ * q₂) * 2 ^ P / (q₁ * q₂) + 2⟩

theorem intervalBall_sound (P : ℕ) {p₁ q₁ p₂ q₂ : ℕ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (hle : p₁ * q₂ ≤ p₂ * q₁) {x : ℝ} (h₁ : (p₁ : ℝ) / q₁ ≤ x) (h₂ : x ≤ (p₂ : ℝ) / q₂) :
    (intervalBall P p₁ q₁ p₂ q₂).Contains P x := by
  have hq : (0 : ℝ) < 2 ^ P := by positivity
  have hq₁' : (0 : ℝ) < q₁ := by exact_mod_cast hq₁
  have hq₂' : (0 : ℝ) < q₂ := by exact_mod_cast hq₂
  obtain ⟨lo, hi⟩ := natDiv_real (p₁ * 2 ^ P) q₁ hq₁
  obtain ⟨lo', hi'⟩ := natDiv_real ((p₂ * q₁ - p₁ * q₂) * 2 ^ P) (q₁ * q₂) (by positivity)
  have hmid : ((intervalBall P p₁ q₁ p₂ q₂).mid : ℝ) = ((p₁ * 2 ^ P / q₁ : ℕ) : ℝ) := by
    simp only [intervalBall, Ball.mid, Bool.false_eq_true, if_false, Int.cast_natCast]
  have hrad : ((intervalBall P p₁ q₁ p₂ q₂).rad : ℝ) =
      (((p₂ * q₁ - p₁ * q₂) * 2 ^ P / (q₁ * q₂) : ℕ) : ℝ) + 2 := by
    simp [intervalBall]
  unfold Ball.Contains
  rw [hmid, hrad]
  push_cast [Nat.cast_sub hle] at lo hi lo' hi'
  have e : (((p₂ : ℝ) * q₁ - p₁ * q₂) * 2 ^ P) / (q₁ * q₂) = ((p₂ : ℝ) / q₂ - p₁ / q₁) * 2 ^ P := by
    field_simp
  rw [e] at lo' hi'
  have e1 : (p₁ : ℝ) * 2 ^ P / q₁ = (p₁ : ℝ) / q₁ * 2 ^ P := by ring
  rw [e1] at lo hi
  have hx1 : (p₁ : ℝ) / q₁ * 2 ^ P ≤ x * 2 ^ P := mul_le_mul_of_nonneg_right h₁ hq.le
  have hx2 : x * 2 ^ P ≤ (p₂ : ℝ) / q₂ * 2 ^ P := mul_le_mul_of_nonneg_right h₂ hq.le
  rw [abs_le]
  constructor <;> nlinarith

/-- `1/π`, from `3.14159265358979323846 < π < 3.14159265358979323847`. -/
def invPiBall20 (P : ℕ) : Ball :=
  intervalBall P (10 ^ 20) 314159265358979323847 (10 ^ 20) 314159265358979323846

theorem invPiBall20_sound (P : ℕ) : (invPiBall20 P).Contains P (1 / Real.pi) := by
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  have hpi := Real.pi_pos
  refine intervalBall_sound P (by norm_num) (by norm_num) (by norm_num) ?_ ?_
  · rw [div_le_div_iff₀ (by norm_num) hpi]
    norm_num at h2 ⊢
    linarith
  · rw [div_le_div_iff₀ hpi (by norm_num)]
    norm_num at h1 ⊢
    linarith

/-- `1/π` at the precision index `np`: `np = 0` is the ball from 20 decimals, `np > 0` the ball of
Machin's formula with `np` terms. -/
def invPiBall (P np : ℕ) : Ball := if np = 0 then invPiBall20 P else invPiBallN P np

theorem invPiBall_sound (P : ℕ) : (invPiBall P np).Contains P (1 / Real.pi) := by
  unfold invPiBall
  split_ifs
  · exact invPiBall20_sound P
  · exact invPiBallN_sound P np

/-- `ζ(2k)` lies in `[S, S + M^(-2k) + M^(1-2k)/(2k-1)]`, `S` the sum over `1 ≤ n < M`. -/
theorem zeta_even_bounds {k : ℕ} (hk : 2 ≤ k) {M : ℕ} (hM : 1 ≤ M) :
    let S := ∑ n ∈ Finset.range M, 1 / (n : ℝ) ^ (2 * k)
    let Z := ∑' n : ℕ, 1 / (n : ℝ) ^ (2 * k)
    S ≤ Z ∧ Z ≤ S + (M : ℝ) ^ (-((2 * k : ℕ) : ℝ)) +
      (M : ℝ) ^ (1 - ((2 * k : ℕ) : ℝ)) / (((2 * k : ℕ) : ℝ) - 1) := by
  intro S Z
  have hk0 : k ≠ 0 := by omega
  have hsum := hasSum_zeta_nat hk0
  have hsumm := hsum.summable
  have hnn : ∀ n : ℕ, 0 ≤ 1 / (n : ℝ) ^ (2 * k) := fun n => by positivity
  have hsplit := hsumm.sum_add_tsum_nat_add M
  constructor
  · exact hsumm.sum_le_tsum (Finset.range M) (fun n _ => hnn n)
  · have hZS : Z = S + ∑' i : ℕ, 1 / ((i + M : ℕ) : ℝ) ^ (2 * k) := hsplit.symm
    rw [hZS]
    have htail : ∑' i : ℕ, 1 / ((i + M : ℕ) : ℝ) ^ (2 * k) =
        ∑' i : ℕ, ((M : ℝ) + i) ^ (-((2 * k : ℕ) : ℝ)) := by
      congr 1
      funext i
      rw [Real.rpow_neg (by positivity), Real.rpow_natCast, one_div]
      push_cast
      ring_nf
    have hp : (1 : ℝ) < ((2 * k : ℕ) : ℝ) := by push_cast; norm_cast; omega
    have := EulerMaclaurin.tsum_shift_le hp hM
    rw [htail]
    linarith

/-- `k`-th power of a real ball. -/
def bpow (P : ℕ) (b : Ball) : ℕ → Ball
  | 0 => ⟨false, 2 ^ P, 0⟩
  | k + 1 => bmul P (bpow P b k) b

theorem bpow_sound {P : ℕ} {b : Ball} {x : ℝ} (h : b.Contains P x) : ∀ k, (bpow P b k).Contains P (x ^ k)
  | 0 => by simp [bpow, Ball.Contains, Ball.mid]
  | k + 1 => by simpa [bpow, pow_succ] using bmul_sound (bpow_sound h k) h

/-- `Σ_{1 ≤ n < M} 1/n^p`, with balls of radius one per term. -/
def invPowSum (P p : ℕ) : ℕ → Ball
  | 0 => zeroB
  | n + 1 => badd (invPowSum P p n) (if n = 0 then zeroB else intervalBall P 1 (n ^ p) 1 (n ^ p))

theorem invPowTerm_sound (P p n : ℕ) (hn : n ≠ 0) :
    (intervalBall P 1 (n ^ p) 1 (n ^ p)).Contains P (1 / (n : ℝ) ^ p) := by
  have hnp : 0 < n ^ p := by positivity
  exact intervalBall_sound P hnp hnp le_rfl (by push_cast; rfl) (by push_cast; rfl)

theorem invPowSum_sound (P : ℕ) {p : ℕ} (hp : 1 ≤ p) : ∀ M, (invPowSum P p M).Contains P
    (∑ n ∈ Finset.range M, 1 / (n : ℝ) ^ p)
  | 0 => by simpa [invPowSum] using zeroB_sound P
  | n + 1 => by
    rw [Finset.sum_range_succ]
    by_cases hn : n = 0
    · subst hn
      have h0 : (1 : ℝ) / ((0 : ℕ) : ℝ) ^ p = 0 := by simp [zero_pow (by omega : p ≠ 0)]
      simp only [invPowSum, if_true, h0, add_zero]
      simpa using badd_sound (invPowSum_sound P hp 0) (zeroB_sound P)
    · simp only [invPowSum, if_neg hn]
      exact badd_sound (invPowSum_sound P hp n) (invPowTerm_sound P p n hn)

/-- Numerator over `2^P` bounding the tail `M^(-p) + M^(1-p)/(p-1)`. -/
def zetaTail (P p M : ℕ) : ℕ := 2 ^ P / M ^ p + 1 + 2 ^ P * M / (M ^ p * (p - 1)) + 1

theorem zetaTail_sound (P : ℕ) {p M : ℕ} (hM : 1 ≤ M) (hp : 2 ≤ p) :
    ((M : ℝ) ^ (-(p : ℝ)) + (M : ℝ) ^ (1 - (p : ℝ)) / ((p : ℝ) - 1)) * 2 ^ P ≤ zetaTail P p M := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hMp : (0 : ℝ) < (M : ℝ) ^ p := by positivity
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  obtain ⟨_, hi1⟩ := natDiv_real (2 ^ P) (M ^ p) (by positivity)
  obtain ⟨_, hi2⟩ := natDiv_real (2 ^ P * M) (M ^ p * (p - 1)) (by
    have : 1 ≤ p - 1 := by omega
    positivity)
  have e1 : (M : ℝ) ^ (-(p : ℝ)) = 1 / (M : ℝ) ^ p := by
    rw [Real.rpow_neg hM0.le, Real.rpow_natCast, one_div]
  have e2 : (M : ℝ) ^ (1 - (p : ℝ)) = M / (M : ℝ) ^ p := by
    rw [Real.rpow_sub hM0, Real.rpow_one, Real.rpow_natCast]
  rw [e1, e2]
  unfold zetaTail
  push_cast [Nat.cast_sub (by omega : 1 ≤ p)] at hi1 hi2 ⊢
  have : (1 / (M : ℝ) ^ p + M / (M : ℝ) ^ p / ((p : ℝ) - 1)) * 2 ^ P =
      2 ^ P / (M : ℝ) ^ p + 2 ^ P * M / ((M : ℝ) ^ p * ((p : ℝ) - 1)) := by
    field_simp
  rw [this]
  linarith

/-- A ball of `ζ(2k) = Σ 1/n^(2k)`, from the terms `n < M` and the tail. -/
def zetaEvenBall (P k M : ℕ) : Ball := bwiden (invPowSum P (2 * k) M) (zetaTail P (2 * k) M)

theorem zetaEvenBall_sound (P : ℕ) {k M : ℕ} (hk : 2 ≤ k) (hM : 1 ≤ M) :
    (zetaEvenBall P k M).Contains P (∑' n : ℕ, 1 / (n : ℝ) ^ (2 * k)) := by
  obtain ⟨h1, h2⟩ := zeta_even_bounds hk hM
  have hS := invPowSum_sound P (p := 2 * k) (by omega) M
  have hT := zetaTail_sound P (p := 2 * k) hM (by omega)
  refine widen_sound hS ?_
  have hq : (0 : ℝ) < 2 ^ P := by positivity
  rw [abs_of_nonneg (by linarith)]
  push_cast at hT h2 ⊢
  nlinarith

/-- A ball of `B_{2k}/(2k)!` for `k ≥ 2`, from `ζ(2k) = (-1)^(k+1) 2^(2k-1) π^(2k) B_{2k}/(2k)!`. -/
def bernEvenBall (P np k M : ℕ) : Ball :=
  let b := bdivNat (bmul P (zetaEvenBall P k M) (bpow P (invPiBall P np) (2 * k))) (2 ^ (2 * k - 1))
  if k % 2 = 1 then b else bneg b

theorem bernEvenBall_sound (P : ℕ) {k M : ℕ} (hk : 2 ≤ k) (hM : 1 ≤ M) :
    (bernEvenBall P np k M).Contains P ((bernoulli (2 * k) : ℝ) / (2 * k).factorial) := by
  have hk0 : k ≠ 0 := by omega
  have hZ := (hasSum_zeta_nat hk0).tsum_eq
  set Z := ∑' n : ℕ, 1 / (n : ℝ) ^ (2 * k)
  have hpi := Real.pi_pos
  have hb := bdivNat_sound (k := 2 ^ (2 * k - 1)) (by positivity)
    (bmul_sound (zetaEvenBall_sound P hk hM) (bpow_sound (invPiBall_sound (np := np) P) (2 * k)))
  have key : Z * (1 / Real.pi) ^ (2 * k) / ((2 ^ (2 * k - 1) : ℕ) : ℝ) =
      (-1 : ℝ) ^ (k + 1) * ((bernoulli (2 * k) : ℝ) / (2 * k).factorial) := by
    rw [hZ]
    have h2 : ((2 ^ (2 * k - 1) : ℕ) : ℝ) ≠ 0 := by positivity
    have hpk : Real.pi ^ (2 * k) ≠ 0 := by positivity
    have hsq : (-1 : ℝ) ^ (k + 1) * (-1 : ℝ) ^ (k + 1) = 1 := by
      rw [← mul_pow]; norm_num
    push_cast
    field_simp
    have hpp : Real.pi ^ (k * 2) * Real.pi⁻¹ ^ (k * 2) = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hpi.ne', one_pow]
    linear_combination ((bernoulli (2 * k) : ℚ) : ℝ) * hpp
  dsimp only [bernEvenBall]
  rw [key] at hb
  split_ifs with hodd
  · have hs : (-1 : ℝ) ^ (k + 1) = 1 := by
      rw [pow_succ, (Nat.odd_iff.mpr hodd).neg_one_pow]; norm_num
    rw [hs, one_mul] at hb
    exact hb
  · have hs : (-1 : ℝ) ^ (k + 1) = -1 := by
      rw [pow_succ, (Nat.even_iff.mpr (by omega)).neg_one_pow]; norm_num
    rw [hs, neg_one_mul] at hb
    simpa using bneg_sound hb

/-- Ball of `coef j 0 = B_{j+1}/(j+1)!` for `j ≥ 1`. -/
def coefBall (P np M j : ℕ) : Ball :=
  if j = 1 then intervalBall P 1 12 1 12
  else if j = 3 then bneg (intervalBall P 1 720 1 720)
  else if j % 2 = 0 then zeroB
  else bernEvenBall P np ((j + 1) / 2) M

open EulerMaclaurin in
theorem coefBall_sound (P : ℕ) {M j : ℕ} (hM : 1 ≤ M) (hj : 1 ≤ j) :
    (coefBall P np M j).Contains P (bernoulliFun (j + 1) 0 / (j + 1).factorial) := by
  rw [bernoulliFun_eval_zero]
  unfold coefBall
  split_ifs with h1 h3 h2
  · subst h1
    have e : ((bernoulli 2 : ℚ) : ℝ) / (2 : ℕ).factorial = 1 / 12 := by
      rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_two]; norm_num
    rw [show (1 + 1 : ℕ) = 2 from rfl, e]
    exact intervalBall_sound P (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num)
  · subst h3
    have e : ((bernoulli 4 : ℚ) : ℝ) / (4 : ℕ).factorial = -(1 / 720) := by
      rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_four]; norm_num [Nat.factorial]
    rw [show (3 + 1 : ℕ) = 4 from rfl, e]
    exact bneg_sound (intervalBall_sound P (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num))
  · have hodd : Odd (j + 1) := by rw [Nat.odd_iff]; omega
    rw [bernoulli_eq_zero_of_odd hodd (by omega)]
    simpa using zeroB_sound P
  · have hk : 2 ≤ (j + 1) / 2 := by omega
    have e : 2 * ((j + 1) / 2) = j + 1 := by omega
    have := bernEvenBall_sound (np := np) P hk hM
    rw [e] at this
    exact this

/-! The polynomial `qN(s)` of the `N`-term, exactly and in balls. -/

/-- Coefficients of `pw s j = ∏_{i<j} (-s - i)`. -/
noncomputable def pwPoly : ℕ → List ℂ
  | 0 => [1]
  | j + 1 => pmul (pwPoly j) [-(j : ℂ), -1]

theorem peval_pwPoly (s : ℂ) : ∀ j, peval (pwPoly j) s = EulerMaclaurin.pw s j
  | 0 => by simp [pwPoly, peval, EulerMaclaurin.pw]
  | j + 1 => by
    rw [pwPoly, peval_pmul, peval_pwPoly s j]
    simp only [EulerMaclaurin.pw, Finset.prod_range_succ, peval]
    ring

/-- The scalar of the `j`-th correction: `(-1)^j coef_j N^(-j)`. -/
noncomputable def corrScalar (N j : ℕ) : ℂ :=
  (-1 : ℂ) ^ j * EulerMaclaurin.coef j 0 * ((N : ℂ) ^ j)⁻¹

/-- Coefficients of `qN`. -/
noncomputable def qNPoly (m N : ℕ) : List ℂ :=
  padd [(N : ℂ) - 1 / 2, 1 / 2]
    (((List.range' 1 (m - 1)).map fun j => pscale (corrScalar N j) (pmul [-1, 1] (pwPoly j))).foldr
      padd [])

theorem peval_foldr_padd (v : ℂ) : ∀ (L : List (List ℂ)),
    peval (L.foldr padd []) v = (L.map fun p => peval p v).sum
  | [] => by simp [peval]
  | p :: L => by simp [List.foldr, peval_padd, peval_foldr_padd v L]

theorem peval_qNPoly (m N : ℕ) (s : ℂ) : peval (qNPoly m N) s = qNfun m N s := by
  unfold qNPoly qNfun
  rw [peval_padd, peval_foldr_padd, List.map_map]
  have hbase : peval [(N : ℂ) - 1 / 2, 1 / 2] s = N + (s - 1) / 2 := by simp [peval]; ring
  rw [hbase]
  congr 1
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm; simp
  obtain ⟨M, rfl⟩ : ∃ M, m = M + 1 := ⟨m - 1, by omega⟩
  rw [Nat.add_sub_cancel, ← sum_Ico_eq_list]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Function.comp, peval_pscale, peval_pmul, peval_pwPoly, corrScalar]
  simp [peval]
  ring

/-! The terms of one panel, in balls. -/

theorem npow_add (n : ℕ) (hn : 1 ≤ n) (c h : ℂ) :
    (n : ℂ) ^ (-(c + h)) = (n : ℂ) ^ (-c) * (n : ℂ) ^ (-h) := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [neg_add, Complex.cpow_add _ _ hn0]

/-- `n^(-(c₀ + j h))` along a side, by one product per step. -/
def sideZ (P : ℕ) (Z₀ S : CBall) : ℕ → CBall
  | 0 => Z₀
  | j + 1 => cmul P (sideZ P Z₀ S j) S

/-- `k` derivatives of a term, in balls. -/
def derivBN (P : ℕ) : ℕ → TermB → TermB
  | 0, t => t
  | k + 1, t => (derivBN P k t).derivB P

theorem derivBN_sound {P : ℕ} {c : ℂ} {t : TermB} {T : Term} (h : t.Sound P c T) :
    ∀ k, (derivBN P k t).Sound P c (T.derivN k)
  | 0 => h
  | k + 1 => TermB.derivB_sound (derivBN_sound h k)

/-- Ball data of one base `n`: the base, a ball of `n^(-c)`, a ball of `log n`. -/
abbrev BaseData := ℕ × CBall × Ball

/-- The term with polynomial `poly` at a base, from its ball data. -/
def baseTB (poly : List CBall) (d : BaseData) : TermB :=
  ⟨poly, d.1, d.2.1, d.2.2, d.2.2.mag + d.2.2.rad⟩

/-- The data of base `n` is sound at the centre `c`. -/
def BaseData.Sound (P : ℕ) (c : ℂ) (d : BaseData) : Prop :=
  1 ≤ d.1 ∧ d.2.1.Contains P ((d.1 : ℂ) ^ (-c)) ∧ d.2.2.Contains P (Real.log d.1)

theorem baseTB_sound {P : ℕ} {c : ℂ} {d : BaseData} (hd : d.Sound P c) {poly : List CBall}
    {p pv : List ℂ} (hp : LContains P poly pv) (he : ∀ v, peval pv v = peval p (c + v)) :
    (baseTB poly d).Sound P c ⟨p, d.1⟩ where
  polyAt := ⟨pv, hp, he⟩
  base := rfl
  one_le := hd.1
  Z := hd.2.1
  L := hd.2.2
  LU := by
    have h := abs_le_of_contains hd.2.2
    have hlog : 0 ≤ Real.log d.1 := Real.log_nonneg (by exact_mod_cast hd.1)
    rw [abs_of_nonneg hlog] at h
    simpa [baseTB] using h

/-- The coefficients in `v` of `(c + v) - 1`, in balls. -/
def sMinusOneAt (P : ℕ) (C : CBall) : List CBall := [cadd C (cneg (oneC P)), oneC P]

theorem sMinusOneAt_sound {P : ℕ} {C : CBall} {c : ℂ} (hC : C.Contains P c) :
    LContains P (sMinusOneAt P C) [c - 1, 1] :=
  List.Forall₂.cons (by simpa [sub_eq_add_neg] using cadd_sound hC (cneg_sound (oneC_sound P)))
    (List.Forall₂.cons (oneC_sound P) List.Forall₂.nil)

/-- A ball of `π`, from 20 decimals. -/
def piBall20 (P : ℕ) : Ball :=
  intervalBall P 314159265358979323846 (10 ^ 20) 314159265358979323847 (10 ^ 20)

theorem piBall20_sound (P : ℕ) : (piBall20 P).Contains P Real.pi := by
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  refine intervalBall_sound P (by norm_num) (by norm_num) (by norm_num) ?_ ?_
  · norm_num at h1 ⊢; linarith
  · norm_num at h2 ⊢; linarith

/-- `π` at the precision index `np`: `np = 0` is the ball from 20 decimals, `np > 0` the ball of
Machin's formula with `np` terms. -/
def piBall (P np : ℕ) : Ball := if np = 0 then piBall20 P else piBallN P np

theorem piBall_sound (P : ℕ) : (piBall P np).Contains P Real.pi := by
  unfold piBall
  split_ifs
  · exact piBall20_sound P
  · exact piBallN_sound P np

/-! `qN(c + v)` built directly in `v`, by well-scaled linear factors `(-(c+i) - v)/(2πN)`:
no expansion at `0`, and no tiny fixed-point numbers. -/

/-- The well-scaled scalar `(-1)^j coef_j (2π)^j`. -/
noncomputable def scalJ (j : ℕ) : ℂ := (-1 : ℂ) ^ j * EulerMaclaurin.coef j 0 * (2 * Real.pi : ℂ) ^ j

/-- The weight `1/(2πN)`. -/
noncomputable def wN (N : ℕ) : ℂ := 1 / (2 * Real.pi * N)

theorem corr_eq_scal (N j : ℕ) (hN : 1 ≤ N) (s : ℂ) :
    corrScalar N j * EulerMaclaurin.pw s j = scalJ j * (wN N ^ j * EulerMaclaurin.pw s j) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  unfold corrScalar scalJ wN
  rw [div_pow, one_pow, mul_pow, mul_pow]
  field_simp
  ring

/-- Ball of `2π`. -/
def twoPiBall (P np : ℕ) : Ball := bmul P ⟨false, 2 * 2 ^ P, 0⟩ (piBall P np)

theorem twoPiBall_sound (P : ℕ) : (twoPiBall P np).Contains P (2 * Real.pi) :=
  bmul_sound (by simp [Ball.Contains, Ball.mid]) (piBall_sound (np := np) P)

/-- Ball of `scalJ j`, for `j ≥ 1`. -/
def scalBall (P np M j : ℕ) : Ball :=
  if j = 1 then bneg (bdivNat (twoPiBall P np) 12)
  else if j = 3 then bdivNat (bpow P (twoPiBall P np) 3) 720
  else if j % 2 = 0 then zeroB
  else
    let b := bmul P (zetaEvenBall P ((j + 1) / 2) M) (invPiBall P np)
    if ((j + 1) / 2) % 2 = 0 then b else bneg b

theorem scalBall_sound (P : ℕ) {M j : ℕ} (hM : 1 ≤ M) (hj : 1 ≤ j) :
    (scalBall P np M j).Contains P
      ((-1 : ℝ) ^ j * (bernoulliFun (j + 1) 0 / (j + 1).factorial) * (2 * Real.pi) ^ j) := by
  rw [bernoulliFun_eval_zero]
  have hpi := Real.pi_pos
  unfold scalBall
  split_ifs with h1 h3 h2 hpar
  · subst h1
    have e : (-1 : ℝ) ^ 1 * ((bernoulli 2 : ℚ) / (2 : ℕ).factorial) * (2 * Real.pi) ^ 1 =
        -(2 * Real.pi / (12 : ℕ)) := by
      rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_two]; norm_num; ring
    rw [show (1 + 1 : ℕ) = 2 from rfl, e]
    exact bneg_sound (bdivNat_sound (by norm_num) (twoPiBall_sound (np := np) P))
  · subst h3
    have e : (-1 : ℝ) ^ 3 * ((bernoulli 4 : ℚ) / (4 : ℕ).factorial) * (2 * Real.pi) ^ 3 =
        (2 * Real.pi) ^ 3 / (720 : ℕ) := by
      rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_four]
      norm_num [Nat.factorial]; ring
    rw [show (3 + 1 : ℕ) = 4 from rfl, e]
    exact bdivNat_sound (by norm_num) (bpow_sound (twoPiBall_sound (np := np) P) 3)
  · have hodd : Odd (j + 1) := by rw [Nat.odd_iff]; omega
    rw [bernoulli_eq_zero_of_odd hodd (by omega)]
    simpa using zeroB_sound P
  all_goals
    set k := (j + 1) / 2 with hk
    have hk2 : 2 ≤ k := by omega
    have hjk : j + 1 = 2 * k := by omega
    have hk0 : k ≠ 0 := by omega
    have hZ := (hasSum_zeta_nat hk0).tsum_eq
    have hb := bmul_sound (zetaEvenBall_sound P hk2 hM) (invPiBall_sound (np := np) P)
    have hjodd : (-1 : ℝ) ^ j = -1 := (Nat.odd_iff.mpr (by omega)).neg_one_pow
    have key : (-1 : ℝ) ^ j * ((bernoulli (j + 1) : ℚ) / (j + 1).factorial) * (2 * Real.pi) ^ j =
        (-1 : ℝ) ^ k * ((∑' n : ℕ, 1 / (n : ℝ) ^ (2 * k)) * (1 / Real.pi)) := by
      rw [hZ, hjk, hjodd, show j = 2 * k - 1 by omega]
      have hsq : (-1 : ℝ) ^ k * (-1 : ℝ) ^ (k + 1) = -1 := by rw [← pow_add, show k + (k + 1) = 2 * k + 1 by ring, pow_succ, pow_mul]; norm_num
      have h2k : (2 : ℝ) ^ (2 * k - 1) * 2 = 2 ^ (2 * k) := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      have hpk : Real.pi ^ (2 * k - 1) * Real.pi = Real.pi ^ (2 * k) := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      have hfac : ((2 * k).factorial : ℝ) ≠ 0 := by exact_mod_cast (2 * k).factorial_ne_zero
      rw [← hpk]
      have e : (-1 : ℝ) ^ k * ((-1) ^ (k + 1) * 2 ^ (2 * k - 1) * (Real.pi ^ (2 * k - 1) * Real.pi) *
          ((bernoulli (2 * k) : ℚ) : ℝ) / ((2 * k).factorial : ℝ) * (1 / Real.pi)) =
          ((-1 : ℝ) ^ k * (-1) ^ (k + 1)) * (2 ^ (2 * k - 1) * Real.pi ^ (2 * k - 1) *
            ((bernoulli (2 * k) : ℚ) : ℝ) / ((2 * k).factorial : ℝ)) := by
        field_simp
      rw [e, hsq]
      ring
  · rw [key, (Nat.even_iff.mpr hpar).neg_one_pow, one_mul]
    exact hb
  · rw [key, (Nat.odd_iff.mpr (by omega)).neg_one_pow, neg_one_mul]
    exact bneg_sound hb

/-- Ball of `1/(2πN)`. -/
def wNBall (P np N : ℕ) : Ball := bdivNat (bdivNat (invPiBall P np) 2) N

theorem wNBall_sound (P : ℕ) {N : ℕ} (hN : 1 ≤ N) : (wNBall P np N).Contains P (1 / (2 * Real.pi * N)) := by
  have h := bdivNat_sound (k := N) (by omega) (bdivNat_sound (k := 2) (by norm_num) (invPiBall_sound (np := np) P))
  convert h using 1
  have hpi := Real.pi_pos
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  push_cast
  field_simp

/-- `∏_{i<n} (B + i)·W` in balls: well-scaled factors. -/
def prodShiftW (P : ℕ) (B W : Ball) : ℕ → Ball
  | 0 => ⟨false, 2 ^ P, 0⟩
  | n + 1 => bmul P (prodShiftW P B W n) (bmul P (badd B ⟨false, n * 2 ^ P, 0⟩) W)

theorem prodShiftW_sound {P : ℕ} {B W : Ball} {b w : ℝ} (h : B.Contains P b) (hW : W.Contains P w) :
    ∀ n, (prodShiftW P B W n).Contains P (∏ i ∈ Finset.range n, ((b + i) * w))
  | 0 => by simp [prodShiftW, Ball.Contains, Ball.mid]
  | n + 1 => by
    rw [Finset.prod_range_succ]
    have hn : (⟨false, n * 2 ^ P, 0⟩ : Ball).Contains P (n : ℝ) := by
      simp [Ball.Contains, Ball.mid]
    exact bmul_sound (prodShiftW_sound h hW n) (bmul_sound (badd_sound h hn) hW)

/-! Grouped head terms: one pass over `n` serves the value and both derivatives. -/

/-- The polynomial of the head term `(s-1) n^(-s)` after `k ≤ 2` derivatives, explicitly. -/
noncomputable def headQ (ℓ : ℝ) : ℕ → ℂ → ℂ
  | 0, s => s - 1
  | 1, s => 1 - ℓ * (s - 1)
  | _, s => -2 * ℓ + ℓ ^ 2 * (s - 1)

theorem peval_headTerm_derivN (n : ℕ) (s : ℂ) :
    ∀ k, k ≤ 2 → peval ((headTerm n).derivN k).poly s = headQ (Real.log n) k s
  | 0, _ => by simp [Term.derivN, headTerm, headQ, peval]; ring
  | 1, _ => by
    simp [Term.derivN, headTerm, headQ, Term.deriv, peval, pderiv, padd, pscale]; ring
  | 2, _ => by
    simp [Term.derivN, headTerm, headQ, Term.deriv, peval, pderiv, padd, pscale]; ring
  | k + 3, h => by omega

theorem headTerm_derivN_base (n k : ℕ) : ((headTerm n).derivN k).base = n := by
  rw [Term.derivN_base]; rfl

/-- `U_i`: the coefficients `j < K` of `Σ_n ℓ_n^i z_n exp(-ℓ_n v)`, truncated. -/
noncomputable def Ucoef (zs : List (ℂ × ℝ)) (i K : ℕ) : List ℂ :=
  (List.range K).map fun j =>
    (zs.map fun p => (p.2 : ℂ) ^ i * p.1 * (-(p.2 : ℂ)) ^ j / j.factorial).sum

theorem peval_range_map (f : ℕ → ℂ) (v : ℂ) : ∀ K,
    peval ((List.range K).map f) v = ∑ j ∈ Finset.range K, f j * v ^ j := by
  -- Horner on a list given by its coefficients
  intro K
  induction K with
  | zero => simp [peval]
  | succ K ih =>
    rw [List.range_succ, List.map_append, Finset.sum_range_succ]
    have : ∀ (l : List ℂ) (a : ℂ), peval (l ++ [a]) v = peval l v + a * v ^ l.length := by
      intro l a
      induction l with
      | nil => simp [peval]
      | cons b l ihl => simp [peval, ihl, pow_succ]; ring
    rw [List.map_singleton, this, ih, List.length_map, List.length_range]

theorem peval_Ucoef (zs : List (ℂ × ℝ)) (i K : ℕ) (v : ℂ) :
    peval (Ucoef zs i K) v = (zs.map fun p => (p.2 : ℂ) ^ i * p.1 *
      ∑ j ∈ Finset.range K, (-(p.2 : ℂ) * v) ^ j / j.factorial).sum := by
  unfold Ucoef
  rw [peval_range_map]
  induction zs with
  | nil => simp
  | cons p zs ih =>
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    simp only [add_mul, Finset.sum_add_distrib, ih, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_pow]
    ring

/-- The grouped approximant of the heads, for `k ≤ 2` derivatives. -/
noncomputable def headApprox (c : ℂ) (zs : List (ℂ × ℝ)) (K : ℕ) : ℕ → List ℂ
  | 0 => pmul [c - 1, 1] (Ucoef zs 0 K)
  | 1 => padd (Ucoef zs 0 K) (pscale (-1) (pmul [c - 1, 1] (Ucoef zs 1 K)))
  | _ => padd (pscale (-2) (Ucoef zs 1 K)) (pmul [c - 1, 1] (Ucoef zs 2 K))

theorem lsum_mul_left {α : Type*} (zs : List α) (f : α → ℂ) (a : ℂ) :
    a * (zs.map f).sum = (zs.map fun p => a * f p).sum := by
  induction zs with
  | nil => simp
  | cons p zs ih => simp [mul_add, ih]

theorem lsum_add {α : Type*} (zs : List α) (f g : α → ℂ) :
    (zs.map f).sum + (zs.map g).sum = (zs.map fun p => f p + g p).sum := by
  induction zs with
  | nil => simp
  | cons p zs ih => simp only [List.map_cons, List.sum_cons]; rw [← ih]; ring

theorem peval_headApprox (c : ℂ) (zs : List (ℂ × ℝ)) (K k : ℕ) (hk : k ≤ 2) (v : ℂ) :
    peval (headApprox c zs K k) v = (zs.map fun p => headQ p.2 k (c + v) * p.1 *
      ∑ j ∈ Finset.range K, (-(p.2 : ℂ) * v) ^ j / j.factorial).sum := by
  have h2 : peval [c - 1, 1] v = c + v - 1 := by simp [peval]; ring
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
  · simp only [headApprox, peval_pmul, h2, peval_Ucoef]
    rw [lsum_mul_left]
    congr 1; apply List.map_congr_left; intro p _
    simp only [headQ]; ring
  · simp only [headApprox, peval_padd, peval_pscale, peval_pmul, h2, peval_Ucoef]
    rw [lsum_mul_left, lsum_mul_left, lsum_add]
    congr 1; apply List.map_congr_left; intro p _
    simp only [headQ]; ring
  · simp only [headApprox, peval_padd, peval_pscale, peval_pmul, h2, peval_Ucoef]
    rw [lsum_mul_left, lsum_mul_left, lsum_add]
    congr 1; apply List.map_congr_left; intro p _
    simp only [headQ]; ring

end Topimatic.BoxCheck

