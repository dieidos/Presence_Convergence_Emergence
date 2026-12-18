/- Principal attachment: A10; location: Proof.
Used by the 33 anchors: none (outside the closure of the 33 anchors).
Role: support of A10, attached to its link of the schema path; not a proved step of the path. -/
import Proof.«6_The_C_cycle».«64_Collective_reception».A10_05_Combination
import Proof.«6_The_C_cycle».«64_Collective_reception».A10_04_ClosedRadius
import Proof.«5_The_P_cycle».«54_Almost_all_centres».T06_02_KContinuity

/-! Point (i) of the proposition of practice: the verdict read on a fully closed-form ball.

In `A10_05_Combination`, the radius contains `tailB S N`, a series. Here the radius is `closedRadius`
(`A10_04_ClosedRadius`): finite sums, `exp`, `log`, `√`, `π`, Chebyshev's `ψ(N)`.

  * `primeRadiusClosed_tendsto`: the closed prime radius tends to 0 as `N → ∞`.
  * `Q_ball_closed`: `|Q_S(G) − QCalc (N+1)| ≤ W(G) · closedRadius`, for `N ≥ 8`, `κ_N > 0`.
  * `closedQRadius_tendsto`: along the schedule `N = m + 8`, `M = m`, `R = S(m+1)`,
    `n = (m+1)⁵`, the radius tends to 0.
  * `verdictC`: Undecided while `κ_N ≤ 0`, then the verdict of the closed ball;
    `positiveVerdictC_sound`, `negativeVerdictC_sound`, `undecidedC_resolves`,
    `zeroC_stays_undecided`, `no_negativeVerdictC_of_RH`.
  * At one fixed positive width, `rh_iff_no_negativeVerdict` ranges over real requests.
    `rh_iff_no_scheduled_negativeVerdict` visits all finite rational requests and ranks.
    The verdict here uses exact real functions and real comparisons. -/

noncomputable section

open Filter Topology

namespace Topimatic.PointOne

variable {ι : Type*}

/-! ## The closed prime radius tends to 0 -/

lemma tendsto_logN : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma N_fX_eq {N : ℕ} (hN : 1 ≤ N) (S : ℝ) :
    (N : ℝ) * EmergenceAlign.fX N S
      = Real.exp (Real.log N / 2 - S ^ 2 * Real.log N ^ 2 / 4) := by
  unfold EmergenceAlign.fX
  have h0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hs : Real.sqrt N = Real.exp (Real.log N / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos h0]; ring_nf
  rw [← mul_assoc, ← div_eq_mul_inv, Real.div_sqrt, hs, ← Real.exp_add]
  congr 1; ring

lemma thetaXe_le {N : ℕ} (hN : 1 ≤ N) :
    EmergenceAlign.thetaXe N ≤ Real.log 4 * (1 + 2 / Real.log 2) := by
  unfold EmergenceAlign.thetaXe
  have h0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hs0 : 0 < Real.sqrt N := Real.sqrt_pos.mpr h0
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog : Real.log N ≤ 2 * Real.sqrt N := by
    have h1 := Real.log_le_sub_one_of_pos hs0
    rw [Real.log_sqrt h0.le] at h1
    linarith
  have hb : Real.logb 2 N / Real.sqrt N ≤ 2 / Real.log 2 := by
    rw [Real.logb, div_div, div_le_div_iff₀ (by positivity) hl2]
    nlinarith
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  exact mul_le_mul_of_nonneg_left (by linarith) h4

lemma eventually_kappa_ge (S : ℝ) (hS : 0 < S) (K : ℝ) :
    ∀ᶠ N : ℕ in atTop, K ≤ kappaN N S := by
  filter_upwards [tendsto_logN.eventually_ge_atTop (2 * (K + 1 / 2) / S ^ 2)] with N hN
  unfold kappaN
  have hS2 : 0 < S ^ 2 := by positivity
  rw [div_le_iff₀ hS2] at hN
  nlinarith

lemma exponent_le {S L : ℝ} (hS : 0 < S) (hL : 4 / S ^ 2 ≤ L) :
    L / 2 - S ^ 2 * L ^ 2 / 4 ≤ -(L / 2) := by
  have hS2 : 0 < S ^ 2 := by positivity
  have h1 : 4 ≤ S ^ 2 * L := by rw [div_le_iff₀ hS2] at hL; linarith
  have hL0 : 0 ≤ L := le_trans (by positivity) hL
  nlinarith

/-- **The closed prime radius tends to 0.** -/
theorem primeRadiusClosed_tendsto {S : ℝ} (hS : 0 < S) :
    Tendsto (fun N : ℕ => primeRadiusClosed S N) atTop (𝓝 0) := by
  set Θ := Real.log 4 * (1 + 2 / Real.log 2)
  -- the upper bound `2 Θ e^{−log N/2}`
  have hup : Tendsto (fun N : ℕ => 2 * Θ * Real.exp (-(Real.log N / 2))) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_logN.atTop_div_const (show (0 : ℝ) < 2 by norm_num))
    have := h.const_mul (2 * Θ)
    rw [mul_zero] at this
    exact this
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
  · filter_upwards [eventually_ge_atTop 8, eventually_kappa_ge S hS 1] with N hN hκ
    have ht := PrimeTruncation.tailB_le_explicit hS hN
    have hI := tailI_le_closed hS (by linarith)
    have hθ := thetaXe_nonneg (show 1 ≤ N by omega)
    have h0 := PrimeTruncation.tailB_nonneg S (N + 1)
    unfold primeRadiusClosed
    have := mul_le_mul_of_nonneg_left (add_le_add_left hI (N * EmergenceAlign.fX N S)) hθ
    linarith
  · filter_upwards [eventually_ge_atTop 1, eventually_kappa_ge S hS 1,
      tendsto_logN.eventually_ge_atTop (4 / S ^ 2)] with N hN hκ hL
    unfold primeRadiusClosed tailIClosed
    rw [← N_fX_eq hN]
    have hfx : 0 ≤ EmergenceAlign.fX N S := by unfold EmergenceAlign.fX; positivity
    have hψ := Chebyshev.psi_nonneg (N : ℝ)
    have hθ := thetaXe_nonneg hN
    have hθ' := thetaXe_le hN
    have hNfx : (N : ℝ) * EmergenceAlign.fX N S ≤ Real.exp (-(Real.log N / 2)) := by
      rw [N_fX_eq hN]; exact Real.exp_le_exp.mpr (exponent_le hS hL)
    have hNfx0 : 0 ≤ (N : ℝ) * EmergenceAlign.fX N S := by positivity
    have hdiv : (N : ℝ) * EmergenceAlign.fX N S / kappaN N S
        ≤ (N : ℝ) * EmergenceAlign.fX N S := div_le_self hNfx0 hκ
    have hsum : (N : ℝ) * EmergenceAlign.fX N S + (N : ℝ) * EmergenceAlign.fX N S / kappaN N S
        ≤ 2 * Real.exp (-(Real.log N / 2)) := by linarith
    have hpos : 0 ≤ (N : ℝ) * EmergenceAlign.fX N S
        + (N : ℝ) * EmergenceAlign.fX N S / kappaN N S := by
      have : 0 ≤ (N : ℝ) * EmergenceAlign.fX N S / kappaN N S := div_nonneg hNfx0 (by linarith)
      linarith
    have h1 := mul_le_mul hθ' hsum hpos (le_trans hθ hθ')
    have h2 : 0 ≤ Chebyshev.psi N * EmergenceAlign.fX N S := mul_nonneg hψ hfx
    nlinarith

/-! ## The closed ball of `Q_S(G)` -/

lemma totalRadius_le_closed {S C : ℝ} (hS : 0 < S) {N : ℕ} (hN : 8 ≤ N) (hκ : 0 < kappaN N S)
    (M : ℕ) (R : ℝ) (n : ℕ) : totalRadius S C (N + 1) M R n ≤ closedRadius S C N M R n := by
  have ht := PrimeTruncation.tailB_le_explicit hS hN
  have hI := tailI_le_closed hS hκ
  have hθ := thetaXe_nonneg (show 1 ≤ N by omega)
  have hP : PrimeTruncation.tailB S (N + 1) ≤ primeRadiusClosed S N := by
    unfold primeRadiusClosed
    have := mul_le_mul_of_nonneg_left (add_le_add_left hI (N * EmergenceAlign.fX N S)) hθ
    linarith
  unfold totalRadius closedRadius
  have := mul_le_mul_of_nonneg_left hP (show 0 ≤ S / Real.sqrt Real.pi by positivity)
  linarith

/-- The closed radius of `Q_S(G)`. -/
def closedQRadius (S : ℝ) (cs : Finset ℝ) (a : ℝ → ℝ) (N M : ℕ) (R : ℝ) (n : ℕ) : ℝ :=
  massW S cs a * closedRadius S (centreBound cs) N M R n

/-- **`Q_S(G)` in a fully closed-form ball.** -/
theorem Q_ball_closed (Z : Spectrum ι) {S : ℝ} (hS : 0 < S) (cs : Finset ℝ) (a : ℝ → ℝ)
    {N : ℕ} (hN : 8 ≤ N) (hκ : 0 < kappaN N S) (M : ℕ) {R : ℝ} (hR : 0 < R) {n : ℕ}
    (hn : 0 < n) :
    |Q Z.γ (transl S cs a) - QCalc S cs a (N + 1) M R n| ≤ closedQRadius S cs a N M R n :=
  (Q_ball Z hS cs a (N + 1) M hR hn).trans
    (mul_le_mul_of_nonneg_left (totalRadius_le_closed hS hN hκ M R n) (massW_nonneg S cs a))

/-- **The closed radius of `Q_S(G)` tends to 0.** -/
theorem closedQRadius_tendsto {S : ℝ} (hS : 0 < S) (cs : Finset ℝ) (a : ℝ → ℝ) :
    Tendsto (fun m : ℕ => closedQRadius S cs a (m + 8) m (S * ((m : ℝ) + 1)) ((m + 1) ^ 5))
      atTop (𝓝 0) := by
  have hp := ((primeRadiusClosed_tendsto hS).comp (tendsto_add_atTop_nat 8)).const_mul
    (S / Real.sqrt Real.pi)
  rw [mul_zero] at hp
  have h := (hp.add (archRadius_tendsto hS (centreBound_nonneg cs))).const_mul (massW S cs a)
  rw [add_zero, mul_zero] at h
  exact h

/-! ## The verdict on the closed ball -/

open Classical in
/-- The verdict at rank `m`: Undecided while `κ_{m+8} ≤ 0`, then that of the closed ball. -/
def verdictC (S : ℝ) (cs : Finset ℝ) (a : ℝ → ℝ) (m : ℕ) : Verdict :=
  if 0 < kappaN (m + 8) S then
    verdict (QCalc S cs a (m + 8 + 1) m (S * ((m : ℝ) + 1)) ((m + 1) ^ 5))
      (closedQRadius S cs a (m + 8) m (S * ((m : ℝ) + 1)) ((m + 1) ^ 5))
  else .undecided

lemma ball_closed_sched (Z : Spectrum ι) {S : ℝ} (hS : 0 < S) (cs : Finset ℝ) (a : ℝ → ℝ)
    {m : ℕ} (hκ : 0 < kappaN (m + 8) S) :
    |Q Z.γ (transl S cs a) - QCalc S cs a (m + 8 + 1) m (S * ((m : ℝ) + 1)) ((m + 1) ^ 5)|
      ≤ closedQRadius S cs a (m + 8) m (S * ((m : ℝ) + 1)) ((m + 1) ^ 5) :=
  Q_ball_closed Z hS cs a (by omega) hκ m (by positivity) (by positivity)

/-- An independently certified enclosure of the same smoothed density can force the verdict at the
specified rank without reproducing the centre of the closed ball. -/
theorem verdictC_of_external_bounds (Z : Spectrum ι) {S : ℝ} (hS : 0 < S)
    (cs : Finset ℝ) (a : ℝ → ℝ) (m : ℕ) (hκ : 0 < kappaN (m + 8) S)
    (L U : ℝ) (bounds : Q Z.γ (transl S cs a) ∈ Set.Icc L U) :
    let R := closedQRadius S cs a (m + 8) m (S * ((m : ℝ) + 1)) ((m + 1) ^ 5)
    (2 * R < L → verdictC S cs a m = .positive) ∧
    (U < -(2 * R) → verdictC S cs a m = .negative) := by
  dsimp only
  unfold verdictC
  rw [if_pos hκ]
  have ball := ball_closed_sched Z hS cs a hκ
  exact ⟨fun below => verdict_of_pos ball (below.trans_le bounds.1),
         fun above => verdict_of_neg ball (bounds.2.trans_lt above)⟩

/-- **Positive (closed ball) is sound.** -/
theorem positiveVerdictC_sound (Z : Spectrum ι) {S : ℝ} (hS : 0 < S) (cs : Finset ℝ) (a : ℝ → ℝ)
    (m : ℕ) (hv : verdictC S cs a m = .positive) : 0 < Q Z.γ (transl S cs a) := by
  unfold verdictC at hv
  split_ifs at hv with hκ
  exact pos_of_verdict (ball_closed_sched Z hS cs a hκ) hv

/-- **Negative (closed ball) is sound**: `Q_S(G) < 0` and the Riemann hypothesis is false. -/
theorem negativeVerdictC_sound (Z : Spectrum ι) {S : ℝ} (hS : 0 < S) (cs : Finset ℝ) (a : ℝ → ℝ)
    (m : ℕ) (hv : verdictC S cs a m = .negative) :
    Q Z.γ (transl S cs a) < 0 ∧ MirrorPrimes.primeSmoothedDensity S cs a < 0 ∧ ¬ RiemannHypothesis := by
  unfold verdictC at hv
  split_ifs at hv with hκ
  have hQ := neg_of_verdict (ball_closed_sched Z hS cs a hκ) hv
  have hEF := HandChain.explicitFormula_all Z
  have hP : Q Z.γ (transl S cs a) = MirrorPrimes.primeSmoothedDensity S cs a :=
    PresenceAlign.smoothedDensity_by_primes_transl Z hEF S hS cs a
  have hneg : MirrorPrimes.primeSmoothedDensity S cs a < 0 := hP ▸ hQ
  exact ⟨hQ, hneg, MirrorPrimes.not_RH_of_negative_by_primes Z hEF S hS cs a hneg⟩


/-- **Undecided (closed ball) resolves as soon as `Q_S(G) ≠ 0`**, in the right direction. -/
theorem undecidedC_resolves (Z : Spectrum ι) {S : ℝ} (hS : 0 < S) (cs : Finset ℝ) (a : ℝ → ℝ) :
    (0 < Q Z.γ (transl S cs a) → ∀ᶠ m in atTop, verdictC S cs a m = .positive) ∧
    (Q Z.γ (transl S cs a) < 0 → ∀ᶠ m in atTop, verdictC S cs a m = .negative) := by
  set V := Q Z.γ (transl S cs a)
  have hlim := closedQRadius_tendsto hS cs a
  have hκ : ∀ᶠ m : ℕ in atTop, 0 < kappaN (m + 8) S :=
    (tendsto_add_atTop_nat 8).eventually (eventually_kappa_ge S hS 1) |>.mono fun m h => by linarith
  constructor
  · intro hV
    filter_upwards [hκ, hlim.eventually (gt_mem_nhds (show (0 : ℝ) < V / 2 by linarith))]
      with m hk hm
    unfold verdictC
    rw [if_pos hk]
    exact verdict_of_pos (ball_closed_sched Z hS cs a hk) (by linarith)
  · intro hV
    filter_upwards [hκ, hlim.eventually (gt_mem_nhds (show (0 : ℝ) < -V / 2 by linarith))]
      with m hk hm
    unfold verdictC
    rw [if_pos hk]
    exact verdict_of_neg (ball_closed_sched Z hS cs a hk) (by linarith)

/-- For a fixed request, a policy may choose its ranks from previous observations.
Only divergence of the ranks along the actual trajectory is needed for resolution. -/
theorem verdictC_resolves_along (Z : Spectrum ι) {S : ℝ} (hS : 0 < S)
    (cs : Finset ℝ) (a : ℝ → ℝ) (rank : ℕ → ℕ) (progress : Tendsto rank atTop atTop) :
    (0 < Q Z.γ (transl S cs a) → ∀ᶠ t in atTop, verdictC S cs a (rank t) = .positive) ∧
    (Q Z.γ (transl S cs a) < 0 → ∀ᶠ t in atTop, verdictC S cs a (rank t) = .negative) := by
  obtain ⟨positive, negative⟩ := undecidedC_resolves Z hS cs a
  exact ⟨fun h => progress.eventually (positive h), fun h => progress.eventually (negative h)⟩


/-- **An exactly zero smoothed density stays Undecided** (closed ball), at every rank. -/
theorem zeroC_stays_undecided (Z : Spectrum ι) {S : ℝ} (hS : 0 < S) (cs : Finset ℝ) (a : ℝ → ℝ)
    (hV : Q Z.γ (transl S cs a) = 0) (m : ℕ) : verdictC S cs a m = .undecided := by
  unfold verdictC
  split_ifs with hκ
  · have h := ball_closed_sched Z hS cs a hκ
    rw [hV] at h
    exact verdict_of_zero h
  · rfl

/-- **Under the Riemann hypothesis, never Negative** (closed ball). -/
theorem no_negativeVerdictC_of_RH (Z : Spectrum ι) {S : ℝ} (hS : 0 < S) (cs : Finset ℝ) (a : ℝ → ℝ)
    (hRH : RiemannHypothesis) (m : ℕ) : verdictC S cs a m ≠ .negative :=
  fun hv => (negativeVerdictC_sound Z hS cs a m hv).2.2 hRH

/-- For zeta, absence of a Negative verdict at every stage of every finite request at one width characterizes RH. -/
theorem rh_iff_no_negativeVerdict (S : ℝ) (hS : 0 < S) :
    RiemannHypothesis ↔
      ∀ (cs : Finset ℝ) (a : ℝ → ℝ) (m : ℕ), verdictC S cs a m ≠ .negative := by
  constructor
  · intro rh cs a m
    exact no_negativeVerdictC_of_RH ZetaSpectrum.spectrum hS cs a rh m
  · intro never
    apply rh_of_translates_density ZetaSpectrum.spectrum S hS
    intro cs a
    by_contra! neg
    obtain ⟨m, hm⟩ := ((undecidedC_resolves ZetaSpectrum.spectrum hS cs a).2 neg).exists
    exact never cs a m hm

/-! ## Rational requests and fair refinement -/

open RigidityFull

/-- Finite rational centres and coefficients. Repeated centres are combined. -/
abbrev RationalRequest := (n : ℕ) × ((Fin n → ℚ) × (Fin n → ℚ))

namespace RationalRequest
def centres (r : RationalRequest) : Finset ℝ :=
  Finset.univ.image (fun j : Fin r.1 => (r.2.1 j : ℝ))

def coeff (r : RationalRequest) (c : ℝ) : ℝ :=
  ∑ j : Fin r.1, if (r.2.1 j : ℝ) = c then (r.2.2 j : ℝ) else 0

private theorem transl_eq (r : RationalRequest) (S : ℝ) :
    transl S r.centres r.coeff =
      Gv S (fun j => (r.2.1 j : ℝ)) (fun j => (r.2.2 j : ℝ)) := by
  classical
  funext z
  unfold transl Gv coeff
  push_cast
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : (r.2.1 j : ℝ) ∈ r.centres := Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
  rw [Finset.sum_eq_single_of_mem _ hj]
  · simp
  · intro c _ hc
    simp [Ne.symm hc]

end RationalRequest

private theorem continuous_family_smoothedDensity {n : ℕ} (S : ℝ) (hS : 0 < S) :
    Continuous (fun x : (Fin n → ℝ) × (Fin n → ℝ) =>
      Q ZetaSpectrum.spectrum.γ (Gv S x.1 x.2)) := by
  simp_rw [← quad_Wm ZetaSpectrum.spectrum S hS, quad, dotProduct, Matrix.mulVec,
    Wm_apply ZetaSpectrum.spectrum S hS.ne']
  have hk := KContinuity.continuous_k ZetaSpectrum.spectrum hS
  fun_prop (disch := assumption)

private theorem rational_negative_of_not_RH (S : ℝ) (hS : 0 < S) (h : ¬ RiemannHypothesis) :
    ∃ r : RationalRequest, Q ZetaSpectrum.spectrum.γ (transl S r.centres r.coeff) < 0 := by
  classical
  have hn : ¬ ∀ (cs : Finset ℝ) (a : ℝ → ℝ), 0 ≤ Q ZetaSpectrum.spectrum.γ (transl S cs a) :=
    fun hp => h (rh_of_translates_density _ S hS hp)
  push Not at hn
  obtain ⟨cs, a, hneg⟩ := hn
  let e := (Fintype.equivFin cs).symm
  let x : (Fin (Fintype.card cs) → ℝ) × (Fin (Fintype.card cs) → ℝ) :=
    ⟨fun j => (e j : ℝ), fun j => a (e j)⟩
  have he : Gv S x.1 x.2 = transl S cs a := by
    funext z
    exact (e.sum_comp (fun c : cs => (a c : ℂ) * g S (z - (c : ℝ)))).trans
      (Finset.sum_coe_sort cs (fun c => (a c : ℂ) * g S (z - c)))
  let U := {y : (Fin (Fintype.card cs) → ℝ) × (Fin (Fintype.card cs) → ℝ) |
    Q ZetaSpectrum.spectrum.γ (Gv S y.1 y.2) < 0}
  have hU : IsOpen U := isOpen_lt (continuous_family_smoothedDensity S hS) continuous_const
  have hx : x ∈ U := by simpa only [U, Set.mem_setOf_eq, he] using hneg
  have dense : DenseRange (fun v : Fin (Fintype.card cs) → ℚ => fun j => (v j : ℝ)) :=
    DenseRange.piMap fun _ => Rat.denseRange_cast
  obtain ⟨q, hq⟩ := (dense.prodMap dense).exists_mem_open hU ⟨x,hx⟩
  let r : RationalRequest := ⟨_, q⟩
  exact ⟨r, by rw [RationalRequest.transl_eq]; exact hq⟩

/-- At one positive width a negative direction has a finite rational witness and resolves at finite precision. -/
theorem rh_iff_no_rational_negativeVerdict (S : ℝ) (hS : 0 < S) :
    RiemannHypothesis ↔ ∀ (r : RationalRequest) (m : ℕ),
      verdictC S r.centres r.coeff m ≠ .negative := by
  constructor
  · intro rh r m
    exact no_negativeVerdictC_of_RH ZetaSpectrum.spectrum hS r.centres r.coeff rh m
  · intro never
    by_contra hn
    obtain ⟨r, neg⟩ := rational_negative_of_not_RH S hS hn
    obtain ⟨m, hm⟩ := ((undecidedC_resolves ZetaSpectrum.spectrum hS r.centres r.coeff).2 neg).exists
    exact never r m hm

/-- Enumerate the finite rational request and its precision together. Codes outside the range
of the encoding have no associated request. -/
def requestAt (s : ℕ) : Option (RationalRequest × ℕ) := Encodable.decode s

/-- A search may use a different order, provided it evaluates every request at unbounded ranks. -/
theorem rh_iff_no_fair_negativeVerdict (S : ℝ) (hS : 0 < S)
    (schedule : ℕ → Option (RationalRequest × ℕ))
    (fair : ∀ (r : RationalRequest) (M : ℕ),
      ∃ (s m : ℕ), M ≤ m ∧ schedule s = some (r, m)) :
    RiemannHypothesis ↔ ∀ (s : ℕ) (r : RationalRequest) (m : ℕ),
      schedule s = some (r, m) → verdictC S r.centres r.coeff m ≠ .negative := by
  constructor
  · intro rh s r m _
    exact (rh_iff_no_rational_negativeVerdict S hS).mp rh r m
  · intro never
    by_contra hn
    obtain ⟨r, neg⟩ := rational_negative_of_not_RH S hS hn
    obtain ⟨M, tail⟩ := eventually_atTop.1
      ((undecidedC_resolves ZetaSpectrum.spectrum hS r.centres r.coeff).2 neg)
    obtain ⟨s, m, hm, visit⟩ := fair r M
    exact never s r m visit (tail m hm)

/-- **Proposition 7.2.a.** At a width `S > 0`, RH holds iff no request scheduled by `requestAt` (which visits every finite rational request at every rank) receives a Negative verdict. -/
theorem rh_iff_no_scheduled_negativeVerdict (S : ℝ) (hS : 0 < S) :
    RiemannHypothesis ↔ ∀ (s : ℕ) (r : RationalRequest) (m : ℕ),
      requestAt s = some (r, m) → verdictC S r.centres r.coeff m ≠ .negative :=
  rh_iff_no_fair_negativeVerdict S hS requestAt fun r M =>
    ⟨Encodable.encode (r, M), M, le_rfl, Encodable.encodek _⟩

end Topimatic.PointOne

