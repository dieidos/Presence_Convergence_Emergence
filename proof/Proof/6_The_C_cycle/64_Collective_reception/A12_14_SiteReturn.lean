/- Principal attachment: A12; location: Proof.
Used by the 33 anchors: A12, AF. -/
import Proof.«4_Entry_before_P».«41_Resuming_the_return».A02_01_SiteUpdate

/-!
The touching/touched return read on the existing Grothendieck site's opens.
Refinement changes which places have been read; it does not change zeta's
target form. Tail-corrected readings give finite positivity certificates.
No RH, universal positivity, or successful prover is assumed.
-/
noncomputable section
open Matrix Filter Topology TopologicalSpace
namespace Topimatic.SiteHandReturn
open PlaceZariskiSite RigidityFull EmergenceReturn
open Classical

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]


/-- Indexed finite-family reading; repeated centres are allowed. -/
def read (S : ℝ) (c v : n → ℝ) (U : Opens PlaceSpace) : ℝ :=
  ∑ i, ∑ j, (v i*v j*Real.exp (-((c i-c j)/2)^2/S^2)) *
    smoothedDensityOn S ((c i+c j)/2) U

def weight (S : ℝ) (c v : n → ℝ) : ℝ :=
  ∑ i, ∑ j, |v i*v j*Real.exp (-((c i-c j)/2)^2/S^2)|

def lower (S : ℝ) (c v : n → ℝ) (N : ℕ) : ℝ :=
  read S c v (sieveOpen N) - S/Real.sqrt Real.pi * massOn S N * weight S c v

omit [DecidableEq n] in
/-- The full site reading is exactly the arithmetic/spectral form. -/
theorem read_bot (S : ℝ) (hS : 0 < S) (c v : n → ℝ) :
    read S c v ⊥ = quad (primeMatrix S c) v := by
  rw [primeMatrix_eq_Wm S hS]
  simp only [read, quad, dotProduct, mulVec, Finset.mul_sum, Wm_apply _ _ hS.ne',
    smoothedDensityOn_bot_zeta hS]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

omit [DecidableEq n] in
theorem read_tendsto (S : ℝ) (hS : 0 < S) (c v : n → ℝ) :
    Tendsto (fun N => read S c v (sieveOpen N)) atTop (𝓝 (read S c v ⊥)) := by
  unfold read
  apply tendsto_finset_sum
  intro i _
  apply tendsto_finset_sum
  intro j _
  have hv := smoothedDensityOn_sieve_tendsto ZetaSpectrum.spectrum EF8.explicitFormula_zeta hS
    ((c i+c j)/2)
  rw [← smoothedDensityOn_bot_zeta hS] at hv
  exact hv.const_mul _

omit [DecidableEq n] in
/-- Tail control is derived from the already proved place-wise estimate. -/
theorem lower_le_full (S : ℝ) (hS : 0 < S) (c v : n → ℝ) (N : ℕ) :
    lower S c v N ≤ read S c v ⊥ := by
  have hb : |read S c v ⊥ - read S c v (sieveOpen N)| ≤
      S/Real.sqrt Real.pi * massOn S N * weight S c v := by
    unfold read weight
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [← mul_sub, abs_mul, mul_comm (S/Real.sqrt Real.pi * massOn S N)]
    exact mul_le_mul_of_nonneg_left (abs_smoothedDensityOn_bot_sub_sieve hS _ N) (abs_nonneg _)
  have hn := neg_abs_le (read S c v ⊥ - read S c v (sieveOpen N))
  unfold lower
  linarith

omit [DecidableEq n] in
theorem lower_tendsto (S : ℝ) (hS : 0 < S) (c v : n → ℝ) :
    Tendsto (lower S c v) atTop (𝓝 (read S c v ⊥)) := by
  have ht := ((massOn_tendsto_zero hS).const_mul (S/Real.sqrt Real.pi)).mul_const
    (weight S c v)
  simpa only [mul_zero, zero_mul, sub_zero] using (read_tendsto S hS c v).sub ht

omit [DecidableEq n] in
/-- A finite site certificate exists exactly for a strictly positive reading.
This constructs the finite-stage existence from convergence; it does not assume RH. -/
theorem finite_certificate_iff (S : ℝ) (hS : 0 < S) (c v : n → ℝ) :
    (∃ N, 0 < lower S c v N) ↔ 0 < quad (primeMatrix S c) v := by
  rw [← read_bot S hS c v]
  constructor
  · rintro ⟨N, hN⟩
    exact hN.trans_le (lower_le_full S hS c v N)
  · intro hp
    have he := (lower_tendsto S hS c v).eventually (Ioi_mem_nhds hp)
    obtain ⟨N, hN⟩ := eventually_atTop.mp he
    exact ⟨N, hN N le_rfl⟩


omit [DecidableEq n] in
/-- A genuine unconditional success case on zeta: Emergence supplies a strictly
positive reading for every nonzero same-sign family, and site refinement
eventually supplies a finite lower certificate. This is a cone, not a subspace. -/
theorem emergence_supplies_certificate (c v : n → ℝ)
    (hv : ∀ i j, 0 ≤ v i*v j) (hne : v ≠ 0) :
    ∃ N, 0 < lower AdmissibleWidth.Sadm c v N := by
  apply (finite_certificate_iff _ AdmissibleWidth.Sadm_pos c v).mpr
  rw [← read_bot _ AdmissibleWidth.Sadm_pos c v]
  have hp : ∀ i j, 0 < smoothedDensityOn AdmissibleWidth.Sadm ((c i+c j)/2) ⊥ := by
    intro i j
    rw [smoothedDensityOn_bot_zeta AdmissibleWidth.Sadm_pos]
    exact PCEClosureAudit.emergence_pointwise _
  have hterm : ∀ i j, 0 ≤
      (v i*v j*Real.exp (-((c i-c j)/2)^2/AdmissibleWidth.Sadm^2)) *
        smoothedDensityOn AdmissibleWidth.Sadm ((c i+c j)/2) ⊥ := by
    intro i j
    exact mul_nonneg (mul_nonneg (hv i j) (Real.exp_pos _).le) (hp i j).le
  have hex : ∃ i, v i ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (funext h)
  obtain ⟨i, hi⟩ := hex
  unfold read
  refine Finset.sum_pos' (fun j _ => Finset.sum_nonneg (fun k _ => hterm j k)) ?_
  refine ⟨i, Finset.mem_univ i, Finset.sum_pos' (fun j _ => hterm i j) ?_⟩
  exact ⟨i, Finset.mem_univ i,
    mul_pos (mul_pos (mul_self_pos.mpr hi) (Real.exp_pos _)) (hp i i)⟩

/-- The site's own returned lower reading triggers the next request.
This exact-real controller is not an executable interval implementation. -/
def nextRead (S : ℝ) (c v : n → ℝ) (N : ℕ) : ℕ :=
  if 0 < lower S c v N then N else N+1

def replay (S : ℝ) (c v : n → ℝ) : ℕ → ℕ
  | 0 => 0
  | k+1 => nextRead S c v (replay S c v k)

omit [DecidableEq n] in
/-- Before acceptance no stage is skipped; after acceptance its witness is kept. -/
theorem replay_progress_or_positive (S : ℝ) (c v : n → ℝ) (k : ℕ) :
    replay S c v k = k ∨ 0 < lower S c v (replay S c v k) := by
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
    rcases ih with he | hp
    · by_cases hp : 0 < lower S c v k
      · right
        simpa only [replay, nextRead, he, if_pos hp] using hp
      · left
        simp only [replay, nextRead, he, if_neg hp]
    · right
      simpa only [replay, nextRead, if_pos hp] using hp

omit [DecidableEq n] in
theorem replay_finds_certificate (S : ℝ) (c v : n → ℝ) (N : ℕ)
    (hN : 0 < lower S c v N) : 0 < lower S c v (replay S c v N) := by
  rcases replay_progress_or_positive S c v N with he | hp
  · rwa [he]
  · exact hp


omit [DecidableEq n] in
/-- The adaptive return succeeds on the actual unconditional Emergence cone.
No positive result or positive limit is supplied as an input. -/
theorem adaptive_emergence_success (c v : n → ℝ)
    (hv : ∀ i j, 0 ≤ v i*v j) (hne : v ≠ 0) :
    ∃ k, 0 < lower AdmissibleWidth.Sadm c v (replay AdmissibleWidth.Sadm c v k) := by
  obtain ⟨N, hN⟩ := emergence_supplies_certificate c v hv hne
  exact ⟨N, replay_finds_certificate _ c v N hN⟩


omit [DecidableEq n] in
/-- Site positivity for a residual direction has an exact finite certificate
criterion. The remaining sign is not a premise of this equivalence. -/
theorem residual_certificate_iff (S : ℝ) (hS : 0 < S) (c : m ⊕ n → ℝ)
    [Invertible (old S c)] (y : n → ℝ) :
    (∃ N, 0 < lower S c (residualLift (old S c) (cross S c) y) N) ↔
      0 < quad (added S c-(cross S c)ᴴ*(old S c)⁻¹*cross S c) y := by
  rw [finite_certificate_iff S hS, primeMatrix_eq_Wm S hS, quad_Wm _ S hS,
    prime_schur_return S hS c y]

omit [DecidableEq n] in
/-- A positive certificate cannot be manufactured by refinement when the
full target is negative. This is a soundness statement, not a claim about RH's truth. -/
theorem negative_persists (S : ℝ) (hS : 0 < S) (c v : n → ℝ)
    (hneg : quad (primeMatrix S c) v < 0) (N : ℕ) : lower S c v N < 0 := by
  have hb := lower_le_full S hS c v N
  rw [read_bot S hS c v] at hb
  exact hb.trans_lt hneg


/-! Extending an old request by zeros preserves its measurement on every open,
its certified lower bound at every cutoff, and the entire adaptive replay. -/


end Topimatic.SiteHandReturn
