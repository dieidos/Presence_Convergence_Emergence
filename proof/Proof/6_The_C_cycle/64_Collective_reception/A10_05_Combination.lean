/- Principal attachment: A10; location: Proof.
Used by the 33 anchors: none (outside the closure of the 33 anchors).
Role: support of A10, attached to its link of the schema path; not a proved step of the path. -/
import Proof.«6_The_C_cycle».«64_Collective_reception».A10_03_ArchBall
import Proof.«5_The_P_cycle».«53_Returning_readings».T07_01_PrimeZeroIdentity

/-! Point (i) of the proposition of practice, (b): a finite combination of translates.

For `G = Σ_{c ∈ cs} a_c g_S(· − c)`:

  * `QCalc S cs a N M R n`: `Q_S(G)` fully computed, by the expanded explicit formula
    (`PresenceAlign.Q_transl_expand`): for each pair `(c, c')`, the weight
    `a_c a_{c'} e^{−(c−c')²/4S²}` times the computed smoothed density `truncCalc` at the midpoint
    `(c + c')/2` (poles, archimedean Riemann sum, `log π`, primes `n < N`).
  * `Q_ball`: `|Q_S(G) − QCalc| ≤ QRadius = W(G) · totalRadius`, where
    `W(G) = Σ |a_c a_{c'}| e^{…}` and `totalRadius` is the radius of a translate, uniform for
    centres `|c| ≤ C`, `C = Σ_{c ∈ cs} |c|`.
  * `QRadius_tendsto`: along the schedule `N = M = m`, `R = S(m+1)`, `n = (m+1)⁵`, the radius
    tends to 0.
  * The verdict read on the ball (`verdictG`): Positive if `QCalc > ρ`, Negative if
    `QCalc < −ρ`, Undecided otherwise.
      - `positiveVerdict_sound`: Positive ⇒ `Q_S(G) > 0`;
      - `negativeVerdict_sound`: Negative ⇒ `Q_S(G) < 0`, the prime smoothed density (`primeSmoothedDensity`) is
        negative, and the Riemann hypothesis is false (`not_RH_of_negative_by_primes`);
      - `undecided_resolves`: if `Q_S(G) ≠ 0`, the verdict is decided from some rank on, and it is
        the right one (Positive if `Q > 0`, Negative if `Q < 0`);
      - `zero_stays_undecided`: if `Q_S(G) = 0`, the verdict stays Undecided at every rank;

Nothing here proves the Riemann hypothesis: the verdict is sound in both worlds, and only
decides the cases of nonzero smoothed density. -/

noncomputable section

open Filter Topology

namespace Topimatic.PointOne

variable {ι : Type*}

/-- `Q_S(G)` fully computed. -/
def QCalc (S : ℝ) (cs : Finset ℝ) (a : ℝ → ℝ) (N M : ℕ) (R : ℝ) (n : ℕ) : ℝ :=
  ∑ c ∈ cs, ∑ c' ∈ cs, a c * a c' * Real.exp (-((c - c') ^ 2) / (4 * S ^ 2))
    * truncCalc S ((c + c') / 2) N M R n

/-- The mass of the weights, `W(G) = Σ |a_c a_{c'}| e^{−(c−c')²/4S²}`. -/
def massW (S : ℝ) (cs : Finset ℝ) (a : ℝ → ℝ) : ℝ :=
  ∑ c ∈ cs, ∑ c' ∈ cs, |a c * a c'| * Real.exp (-((c - c') ^ 2) / (4 * S ^ 2))

/-- The bound on the centres. -/
def centreBound (cs : Finset ℝ) : ℝ := ∑ c ∈ cs, |c|

lemma centreBound_nonneg (cs : Finset ℝ) : 0 ≤ centreBound cs :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma abs_le_centreBound {cs : Finset ℝ} {c : ℝ} (hc : c ∈ cs) : |c| ≤ centreBound cs :=
  Finset.single_le_sum (f := fun c => |c|) (fun _ _ => abs_nonneg _) hc

lemma massW_nonneg (S : ℝ) (cs : Finset ℝ) (a : ℝ → ℝ) : 0 ≤ massW S cs a :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity

/-- The radius of `Q_S(G)`. -/
def QRadius (S : ℝ) (cs : Finset ℝ) (a : ℝ → ℝ) (N M : ℕ) (R : ℝ) (n : ℕ) : ℝ :=
  massW S cs a * totalRadius S (centreBound cs) N M R n

/-- **`Q_S(G)` as a ball, fully computed, uniform radius.** -/
theorem Q_ball (Z : Spectrum ι) {S : ℝ} (hS : 0 < S) (cs : Finset ℝ) (a : ℝ → ℝ) (N M : ℕ)
    {R : ℝ} (hR : 0 < R) {n : ℕ} (hn : 0 < n) :
    |Q Z.γ (transl S cs a) - QCalc S cs a N M R n| ≤ QRadius S cs a N M R n := by
  rw [PresenceAlign.Q_transl_expand Z S hS]
  unfold QCalc QRadius massW
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c hc => ?_)
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c' hc' => ?_)
  have hmid : |(c + c') / 2| ≤ centreBound cs := by
    rw [abs_div, abs_two, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have := abs_add_le c c'
    linarith [abs_le_centreBound hc, abs_le_centreBound hc']
  have h := truncCalc_error Z hS hmid N M hR hn
  rw [← mul_sub, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-- **The radius of `Q_S(G)` tends to 0.** -/
theorem QRadius_tendsto {S : ℝ} (hS : 0 < S) (cs : Finset ℝ) (a : ℝ → ℝ) :
    Tendsto (fun m : ℕ => QRadius S cs a m m (S * ((m : ℝ) + 1)) ((m + 1) ^ 5)) atTop (𝓝 0) := by
  have h := (totalRadius_tendsto hS (centreBound_nonneg cs)).const_mul (massW S cs a)
  rw [mul_zero] at h
  exact h

/-! ## The verdict on the ball -/

/-- The three verdicts of practice. -/
inductive Verdict
  | positive
  | negative
  | undecided
  deriving DecidableEq

open Classical in
/-- The verdict of a ball with centre `q` and radius `ρ`. -/
def verdict (q ρ : ℝ) : Verdict :=
  if ρ < q then .positive else if q < -ρ then .negative else .undecided

lemma pos_of_verdict {V q ρ : ℝ} (h : |V - q| ≤ ρ) (hv : verdict q ρ = .positive) : 0 < V := by
  unfold verdict at hv
  split_ifs at hv with h1
  have := (abs_le.mp h).1
  linarith

lemma neg_of_verdict {V q ρ : ℝ} (h : |V - q| ≤ ρ) (hv : verdict q ρ = .negative) : V < 0 := by
  unfold verdict at hv
  split_ifs at hv with h1 h2
  have := (abs_le.mp h).2
  linarith

lemma verdict_of_zero {q ρ : ℝ} (h : |0 - q| ≤ ρ) : verdict q ρ = .undecided := by
  rw [zero_sub, abs_neg] at h
  have h' := abs_le.mp h
  unfold verdict
  rw [if_neg (by linarith), if_neg (by linarith)]

lemma verdict_of_pos {V q ρ : ℝ} (h : |V - q| ≤ ρ) (hV : 2 * ρ < V) :
    verdict q ρ = .positive := by
  have := (abs_le.mp h).2
  unfold verdict
  rw [if_pos (by linarith)]

lemma verdict_of_neg {V q ρ : ℝ} (h : |V - q| ≤ ρ) (hV : V < -(2 * ρ)) :
    verdict q ρ = .negative := by
  have := (abs_le.mp h).1
  have h0 : 0 ≤ ρ := (abs_nonneg _).trans h
  unfold verdict
  rw [if_neg (by linarith), if_pos (by linarith)]

/-- The verdict on `G` at rank `m` of the schedule. -/
def verdictG (S : ℝ) (cs : Finset ℝ) (a : ℝ → ℝ) (m : ℕ) : Verdict :=
  verdict (QCalc S cs a m m (S * ((m : ℝ) + 1)) ((m + 1) ^ 5))
    (QRadius S cs a m m (S * ((m : ℝ) + 1)) ((m + 1) ^ 5))

lemma Q_ball_sched (Z : Spectrum ι) {S : ℝ} (hS : 0 < S) (cs : Finset ℝ) (a : ℝ → ℝ) (m : ℕ) :
    |Q Z.γ (transl S cs a) - QCalc S cs a m m (S * ((m : ℝ) + 1)) ((m + 1) ^ 5)|
      ≤ QRadius S cs a m m (S * ((m : ℝ) + 1)) ((m + 1) ^ 5) :=
  Q_ball Z hS cs a m m (by positivity) (by positivity)

/-- **Positive is sound**: `Q_S(G) > 0`. -/
theorem positiveVerdict_sound (Z : Spectrum ι) {S : ℝ} (hS : 0 < S) (cs : Finset ℝ) (a : ℝ → ℝ)
    (m : ℕ) (hv : verdictG S cs a m = .positive) : 0 < Q Z.γ (transl S cs a) :=
  pos_of_verdict (Q_ball_sched Z hS cs a m) hv

/-- **Negative is sound**: `Q_S(G) < 0`, the prime smoothed density is negative, and the Riemann
hypothesis is false. -/
theorem negativeVerdict_sound (Z : Spectrum ι) {S : ℝ} (hS : 0 < S) (cs : Finset ℝ) (a : ℝ → ℝ)
    (m : ℕ) (hv : verdictG S cs a m = .negative) :
    Q Z.γ (transl S cs a) < 0 ∧ MirrorPrimes.primeSmoothedDensity S cs a < 0 ∧ ¬ RiemannHypothesis := by
  have hQ := neg_of_verdict (Q_ball_sched Z hS cs a m) hv
  have hEF := HandChain.explicitFormula_all Z
  have hP : Q Z.γ (transl S cs a) = MirrorPrimes.primeSmoothedDensity S cs a :=
    PresenceAlign.smoothedDensity_by_primes_transl Z hEF S hS cs a
  have hneg : MirrorPrimes.primeSmoothedDensity S cs a < 0 := hP ▸ hQ
  exact ⟨hQ, hneg, MirrorPrimes.not_RH_of_negative_by_primes Z hEF S hS cs a hneg⟩

/-- **Undecided resolves as soon as `Q_S(G) ≠ 0`**, in the right direction. -/
theorem undecided_resolves (Z : Spectrum ι) {S : ℝ} (hS : 0 < S) (cs : Finset ℝ) (a : ℝ → ℝ) :
    (0 < Q Z.γ (transl S cs a) → ∀ᶠ m in atTop, verdictG S cs a m = .positive) ∧
    (Q Z.γ (transl S cs a) < 0 → ∀ᶠ m in atTop, verdictG S cs a m = .negative) := by
  set V := Q Z.γ (transl S cs a)
  have hlim := QRadius_tendsto hS cs a
  constructor
  · intro hV
    filter_upwards [hlim.eventually (gt_mem_nhds (show (0 : ℝ) < V / 2 by linarith))] with m hm
    exact verdict_of_pos (Q_ball_sched Z hS cs a m) (by linarith)
  · intro hV
    filter_upwards [hlim.eventually (gt_mem_nhds (show (0 : ℝ) < -V / 2 by linarith))] with m hm
    exact verdict_of_neg (Q_ball_sched Z hS cs a m) (by linarith)

/-- `Q_S(G) ≠ 0`: the verdict is decided from some rank on. -/
theorem decided_of_ne_zero (Z : Spectrum ι) {S : ℝ} (hS : 0 < S) (cs : Finset ℝ) (a : ℝ → ℝ)
    (hV : Q Z.γ (transl S cs a) ≠ 0) : ∀ᶠ m in atTop, verdictG S cs a m ≠ .undecided := by
  obtain ⟨hp, hn⟩ := undecided_resolves Z hS cs a
  rcases lt_or_gt_of_ne hV with h | h
  · filter_upwards [hn h] with m hm; rw [hm]; decide
  · filter_upwards [hp h] with m hm; rw [hm]; decide

/-- **An exactly zero smoothed density stays Undecided**, at every rank. -/
theorem zero_stays_undecided (Z : Spectrum ι) {S : ℝ} (hS : 0 < S) (cs : Finset ℝ) (a : ℝ → ℝ)
    (hV : Q Z.γ (transl S cs a) = 0) (m : ℕ) : verdictG S cs a m = .undecided := by
  have h := Q_ball_sched Z hS cs a m
  rw [hV] at h
  exact verdict_of_zero h


end Topimatic.PointOne

