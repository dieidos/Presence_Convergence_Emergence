/- Principal attachment: T15; location: Proof.
Used by the 33 anchors: none (connection retained for the entries of Proof).
Connection file: the Hand's sum/difference reading on a collective Schur return. -/
import Proof.«8_AF».AF_05_CompositionContracts
import Proof.«5_The_P_cycle».«51_Barrier_for_upper_bounds».T04_01_PropositionN

/-! The Hand's sum/difference reading on a collective Schur return.
The bodies of the existing sources are unchanged. This connection builds a finite
prime-side lower reading for each residual direction; it never assumes RH
or universal positivity. Bounds are exact-real bounds, not an Arb oracle.
-/
noncomputable section
open Matrix Filter Topology
namespace Topimatic.AliciaHandPivot
open RigidityFull EmergenceReturn SiteHandReturn
open Classical

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

def fitted (A : Matrix m m ℝ) (B : Matrix m n ℝ) (y : n → ℝ) : m → ℝ :=
  (A⁻¹ * B) *ᵥ y

def sumLift (A : Matrix m m ℝ) (B : Matrix m n ℝ) (y : n → ℝ) : m ⊕ n → ℝ :=
  Sum.elim (fitted A B y) y

def memoryLift (A : Matrix m m ℝ) (B : Matrix m n ℝ) (y : n → ℝ) : m ⊕ n → ℝ :=
  Sum.elim (fitted A B y) 0

omit [DecidableEq m] in
theorem quad_double (A : Matrix m m ℝ) (x : m → ℝ) :
    quad A (x+x) = 4 * quad A x := by
  simp only [quad, mulVec_add, add_dotProduct, dotProduct_add]
  ring

omit [DecidableEq n] in
/-- Completing the square identifies the Hand's difference reading with Schur.
No sign is needed: the statement works for every invertible Hermitian old block. -/
theorem sum_memory_residual (A : Matrix m m ℝ) (B : Matrix m n ℝ)
    (D : Matrix n n ℝ) [Invertible A] (hA : A.IsHermitian) (y : n → ℝ) :
    quad (Matrix.fromBlocks A B Bᴴ D) (sumLift A B y) -
      4 * quad (Matrix.fromBlocks A B Bᴴ D) (memoryLift A B y) =
      quad (D-Bᴴ*A⁻¹*B) y := by
  have hs := Matrix.schur_complement_eq₁₁ B D (fitted A B y) y hA
  have hm := Matrix.schur_complement_eq₁₁ B D (fitted A B y) (0 : n → ℝ) hA
  simp only [star_trivial, ← dotProduct_mulVec] at hs hm
  change quad (Matrix.fromBlocks A B Bᴴ D) (sumLift A B y) =
    quad A (fitted A B y + fitted A B y) + quad (D-Bᴴ*A⁻¹*B) y at hs
  simp only [mulVec_zero, add_zero, zero_dotProduct] at hm
  change quad (Matrix.fromBlocks A B Bᴴ D) (memoryLift A B y) = quad A (fitted A B y) at hm
  rw [hs, hm, quad_double]
  ring

omit [DecidableEq n] in
/-- The collective version of the major finger's difference of squares,
on the actual arithmetic matrix of zeta. -/
theorem prime_hand_residual (S : ℝ) (hS : 0 < S) (c : m ⊕ n → ℝ)
    [Invertible (old S c)] (y : n → ℝ) :
    quad (primeMatrix S c) (sumLift (old S c) (cross S c) y) -
      4 * quad (primeMatrix S c) (memoryLift (old S c) (cross S c) y) =
      quad (added S c-(cross S c)ᴴ*(old S c)⁻¹*cross S c) y := by
  rw [← prime_blocks S hS c]
  exact sum_memory_residual _ _ _ (old_hermitian S hS c) y

omit [DecidableEq n] in
/-- Keep both signs of the existing prime-tail estimate. -/
theorem read_error_le (S : ℝ) (hS : 0 < S) (c v : n → ℝ) (N : ℕ) :
    |read S c v ⊥ - read S c v (PlaceZariskiSite.sieveOpen N)| ≤
      S/Real.sqrt Real.pi * PlaceZariskiSite.massOn S N * weight S c v := by
  unfold SiteHandReturn.read weight
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [← mul_sub, abs_mul, mul_comm (S/Real.sqrt Real.pi * PlaceZariskiSite.massOn S N)]
  exact mul_le_mul_of_nonneg_left (PlaceZariskiSite.abs_smoothedDensityOn_bot_sub_sieve hS _ N) (abs_nonneg _)

def upperRead (S : ℝ) (c v : n → ℝ) (N : ℕ) : ℝ :=
  2 * read S c v (PlaceZariskiSite.sieveOpen N) - lower S c v N

omit [DecidableEq n] in
theorem full_le_upper (S : ℝ) (hS : 0 < S) (c v : n → ℝ) (N : ℕ) :
    quad (primeMatrix S c) v ≤ upperRead S c v N := by
  have h := (abs_le.mp (read_error_le S hS c v N)).2
  rw [read_bot S hS] at h
  unfold upperRead SiteHandReturn.lower
  linarith

omit [DecidableEq n] in
theorem upper_tendsto (S : ℝ) (hS : 0 < S) (c v : n → ℝ) :
    Tendsto (upperRead S c v) atTop (𝓝 (quad (primeMatrix S c) v)) := by
  have h := ((read_tendsto S hS c v).const_mul 2).sub (lower_tendsto S hS c v)
  simpa [upperRead, read_bot S hS, show ∀ x : ℝ, 2*x-x=x by intro x; ring] using h

/-- Read the sum from below and the remembered part from above. The factor 4
comes from polarization, not from a guessed positive Schur budget. -/
def fingerLower (S : ℝ) (c : m ⊕ n → ℝ) (y : n → ℝ) (N : ℕ) : ℝ :=
  lower S c (sumLift (old S c) (cross S c) y) N -
    4 * upperRead S c (memoryLift (old S c) (cross S c) y) N

omit [DecidableEq n] in
theorem finger_lower_le_residual (S : ℝ) (hS : 0 < S) (c : m ⊕ n → ℝ)
    [Invertible (old S c)] (y : n → ℝ) (N : ℕ) :
    fingerLower S c y N ≤ quad (added S c-(cross S c)ᴴ*(old S c)⁻¹*cross S c) y := by
  have hp := lower_le_full S hS c (sumLift (old S c) (cross S c) y) N
  rw [read_bot S hS] at hp
  have hm := full_le_upper S hS c (memoryLift (old S c) (cross S c) y) N
  have hid := prime_hand_residual S hS c y
  unfold fingerLower
  linarith

omit [DecidableEq n] in
theorem finger_tendsto (S : ℝ) (hS : 0 < S) (c : m ⊕ n → ℝ)
    [Invertible (old S c)] (y : n → ℝ) :
    Tendsto (fingerLower S c y) atTop
      (𝓝 (quad (added S c-(cross S c)ᴴ*(old S c)⁻¹*cross S c) y)) := by
  have hp := lower_tendsto S hS c (sumLift (old S c) (cross S c) y)
  rw [read_bot S hS] at hp
  have hm := (upper_tendsto S hS c (memoryLift (old S c) (cross S c) y)).const_mul 4
  simpa only [fingerLower, prime_hand_residual S hS c y] using hp.sub hm

omit [DecidableEq n] in
/-- The finger protocol is complete for a positive residual direction.
The existential on the left is not asserted for every zeta block. -/
theorem finger_certificate_iff (S : ℝ) (hS : 0 < S) (c : m ⊕ n → ℝ)
    [Invertible (old S c)] (y : n → ℝ) :
    (∃ N, 0 < fingerLower S c y N) ↔
      0 < quad (added S c-(cross S c)ᴴ*(old S c)⁻¹*cross S c) y := by
  constructor
  · rintro ⟨N,hN⟩
    exact hN.trans_le (finger_lower_le_residual S hS c y N)
  · intro hp
    obtain ⟨N,hN⟩ := eventually_atTop.mp ((finger_tendsto S hS c y).eventually (Ioi_mem_nhds hp))
    exact ⟨N,hN N le_rfl⟩

omit [DecidableEq n] in
/-- A finite successful finger reading supplies the existing adaptive return;
its conclusion needs no independently assumed hbudget or residual positivity. -/
theorem finger_certificate_returns (S : ℝ) (hS : 0 < S) (c : m ⊕ n → ℝ)
    [Invertible (old S c)] (y : n → ℝ) (N : ℕ) (hcheck : 0 < fingerLower S c y N) :
    ∃ k, 0 < lower S c (residualLift (old S c) (cross S c) y)
      (replay S c (residualLift (old S c) (cross S c) y) k) := by
  apply (TopimaticsContracts.residual_replay_iff S hS c y).mpr
  exact hcheck.trans_le (finger_lower_le_residual S hS c y N)

/-- Exact rational interface for the same two readings. -/
def fingerBounds (p q : PracticeBridge.Bounds) : PracticeBridge.Bounds :=
  ⟨p.lo-4*q.hi, p.hi-4*q.lo⟩

theorem finger_bounds_enclose (p q : PracticeBridge.Bounds) (u v : ℝ)
    (hp : PracticeBridge.Encloses p u) (hq : PracticeBridge.Encloses q v) :
    PracticeBridge.Encloses (fingerBounds p q) (u-4*v) := by
  rcases hp with ⟨hp0,hp1⟩
  rcases hq with ⟨hq0,hq1⟩
  unfold PracticeBridge.Encloses fingerBounds
  push_cast
  constructor <;> linarith

omit [DecidableEq n] in
/-- A rational verdict triggers transmission once both input enclosures have
been proved. This does not assert that external Arb data prove those premises. -/
theorem checked_fingers_return (S : ℝ) (hS : 0 < S) (c : m ⊕ n → ℝ)
    [Invertible (old S c)] (y : n → ℝ) (p q : PracticeBridge.Bounds)
    (hp : PracticeBridge.Encloses p
      (quad (primeMatrix S c) (sumLift (old S c) (cross S c) y)))
    (hq : PracticeBridge.Encloses q
      (quad (primeMatrix S c) (memoryLift (old S c) (cross S c) y)))
    (hcheck : PracticeBridge.positiveCheck (fingerBounds p q) = true) :
    ∃ k, 0 < lower S c (residualLift (old S c) (cross S c) y)
      (replay S c (residualLift (old S c) (cross S c) y) k) := by
  apply (TopimaticsContracts.residual_replay_iff S hS c y).mpr
  have h := PracticeBridge.positive_sound _ _ (finger_bounds_enclose p q _ _ hp hq) hcheck
  rwa [prime_hand_residual S hS c y] at h


/-! ## Finite prime-power production, uniformly in signed directions

Unlike the prime-place sieve, this truncates the coefficients at p^k <= N,
as in the numerical prover. The archimedean term is still an exact real integral;
these are analytic certificates, not a certified rational evaluator.
No positivity is assumed in the prover or its error estimate. -/
open SignedGluingCases

def primeCutKernel (S t : ℝ) (N : ℕ) : ℝ :=
  poleTerm S t + archTerm S t - S/(2*Real.sqrt Real.pi)*Real.log Real.pi -
    S/Real.sqrt Real.pi*primeCut S t N

def primeCutMatrix (S : ℝ) (c : n → ℝ) (N : ℕ) : Matrix n n ℝ :=
  fun i j => Real.exp (-((c i-c j)/2)^2/S^2)*primeCutKernel S ((c i+c j)/2) N

def primeCutRadius (S : ℝ) (N : ℕ) : ℝ := S/Real.sqrt Real.pi*primeTail S N

lemma primeCutRadius_nonneg {S : ℝ} (hS : 0 < S) (N : ℕ) :
    0 ≤ primeCutRadius S N := by
  unfold primeCutRadius primeTail
  exact mul_nonneg (by positivity) (tsum_nonneg fun k => primeTerm_zero_nonneg S _)

lemma primeCutRadius_tendsto (S : ℝ) :
    Tendsto (primeCutRadius S) atTop (𝓝 0) := by
  have ht := (tendsto_sum_nat_add (fun k => primeTerm S 0 k)).comp
    (tendsto_add_atTop_nat 1)
  simpa [primeCutRadius, primeTail] using ht.const_mul (S/Real.sqrt Real.pi)

omit [Fintype n] [DecidableEq n] in
lemma primeCutMatrix_hermitian (S : ℝ) (c : n → ℝ) (N : ℕ) :
    (primeCutMatrix S c N).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  ext i j
  simp only [Matrix.transpose_apply, primeCutMatrix]
  congr 2 <;> ring

omit [Fintype n] [DecidableEq n] in
/-- The entry error is independent of the centres, including their height. -/
theorem primeCutMatrix_error (S : ℝ) (hS : 0 < S) (c : n → ℝ) (N : ℕ) (i j : n) :
    |primeMatrix S c i j-primeCutMatrix S c N i j| ≤ primeCutRadius S N := by
  have hk : |primeSmoothedDensity S ((c i+c j)/2)-primeCutKernel S ((c i+c j)/2) N| ≤
      primeCutRadius S N := by
    have he : primeSmoothedDensity S ((c i+c j)/2)-primeCutKernel S ((c i+c j)/2) N =
        -(S/Real.sqrt Real.pi)*(primeSum S ((c i+c j)/2)-primeCut S ((c i+c j)/2) N) := by
      unfold primeSmoothedDensity primeCutKernel primeSum
      ring
    rw [he, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < S/Real.sqrt Real.pi)]
    exact mul_le_mul_of_nonneg_left (prime_cut_error hS _ N) (by positivity)
  have hw : Real.exp (-((c i-c j)/2)^2/S^2) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (sq_nonneg _)
  unfold primeMatrix primeCutMatrix
  rw [← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact (mul_le_mul_of_nonneg_left hk (Real.exp_pos _).le).trans
    (mul_le_of_le_one_left (primeCutRadius_nonneg hS N) hw)

omit [DecidableEq n] in
/-- All signed coefficients at once: entry errors control the whole quadratic
form, not merely the positive cone or a collection of coordinate directions. -/
theorem quad_error_of_entries (A B : Matrix n n ℝ) (r : ℝ) (hr : 0 ≤ r)
    (hAB : ∀ i j, |A i j-B i j| ≤ r) (v : n → ℝ) :
    |quad A v-quad B v| ≤ (Fintype.card n : ℝ)*r*(v ⬝ᵥ v) := by
  have he : quad A v-quad B v = ∑ i, ∑ j, (A i j-B i j)*v i*v j := by
    simp only [quad, dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have hb : |quad A v-quad B v| ≤ r*(∑ i, |v i|)^2 := by
    rw [he]
    calc
      _ ≤ ∑ i, ∑ j, |(A i j-B i j)*v i*v j| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
          Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ i, ∑ j, r*|v i| *|v j| := by
        apply Finset.sum_le_sum
        intro i hi
        apply Finset.sum_le_sum
        intro j hj
        simp only [abs_mul]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hAB i j) (abs_nonneg _)) (abs_nonneg _)
      _ = r*(∑ i, |v i|)^2 := by
        simp only [← Finset.mul_sum, ← Finset.sum_mul, sq]
        ring
  have hcs : (∑ i, |v i|)^2 ≤ (Fintype.card n : ℝ)*(v ⬝ᵥ v) := by
    simpa [sq_abs, Finset.card_univ, dotProduct, sq] using
      (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => |v i|))
  have := hb.trans (mul_le_mul_of_nonneg_left hcs hr)
  nlinarith

def primeCutBudget (S : ℝ) (c v : n → ℝ) (N : ℕ) : ℝ :=
  quad (primeCutMatrix S c N) v - (Fintype.card n : ℝ)*primeCutRadius S N*(v ⬝ᵥ v)

omit [DecidableEq n] in
theorem primeCut_uniform_error (S : ℝ) (hS : 0 < S) (N : ℕ) (c v : n → ℝ) :
    |quad (primeMatrix S c) v-quad (primeCutMatrix S c N) v| ≤
      (Fintype.card n : ℝ)*primeCutRadius S N*(v ⬝ᵥ v) :=
  quad_error_of_entries _ _ _ (primeCutRadius_nonneg hS N)
    (primeCutMatrix_error S hS c N) v

omit [DecidableEq n] in
theorem primeCutBudget_le (S : ℝ) (hS : 0 < S) (c v : n → ℝ) (N : ℕ) :
    primeCutBudget S c v N ≤ quad (primeMatrix S c) v := by
  have h := (abs_le.mp (primeCut_uniform_error S hS N c v)).1
  unfold primeCutBudget
  linarith

omit [DecidableEq n] in
theorem primeCutBudget_tendsto (S : ℝ) (hS : 0 < S) (c v : n → ℝ) :
    Tendsto (primeCutBudget S c v) atTop (𝓝 (quad (primeMatrix S c) v)) := by
  have ht : Tendsto (fun N => (Fintype.card n : ℝ)*primeCutRadius S N*(v ⬝ᵥ v))
      atTop (𝓝 0) := by
    simpa using ((primeCutRadius_tendsto S).const_mul (Fintype.card n : ℝ)).mul_const (v ⬝ᵥ v)
  have hq : Tendsto (fun N => quad (primeCutMatrix S c N) v)
      atTop (𝓝 (quad (primeMatrix S c) v)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero (fun N => norm_nonneg _) (fun N => ?_) ht
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact primeCut_uniform_error S hS N c v
  simpa [primeCutBudget] using hq.sub ht

omit [DecidableEq n] in
/-- Completeness of this particular prime-power prover, not an assertion
that every signed direction has a positive limit. -/
theorem primeCut_success_iff (S : ℝ) (hS : 0 < S) (c v : n → ℝ) :
    (∃ N, 0 < primeCutBudget S c v N) ↔ 0 < quad (primeMatrix S c) v := by
  constructor
  · rintro ⟨N,hN⟩
    exact hN.trans_le (primeCutBudget_le S hS c v N)
  · intro hp
    obtain ⟨N,hN⟩ := eventually_atTop.mp
      ((primeCutBudget_tendsto S hS c v).eventually (Ioi_mem_nhds hp))
    exact ⟨N,hN N le_rfl⟩

omit [DecidableEq n] in
/-- An unconditional success domain, at arbitrary centres. It is deliberately
restricted to Emergence's same-sign cone; Schur residuals need mixed signs. -/
theorem primeCut_emergence_success (c v : n → ℝ)
    (hv : ∀ i j, 0 ≤ v i*v j) (hne : v ≠ 0) :
    ∃ N, 0 < primeCutBudget AdmissibleWidth.Sadm c v N := by
  apply (primeCut_success_iff _ AdmissibleWidth.Sadm_pos c v).mpr
  exact (finite_certificate_iff _ AdmissibleWidth.Sadm_pos c v).mp
    (emergence_supplies_certificate c v hv hne)

omit [DecidableEq n] in
/-- The finite prime-power certificate triggers the existing Hand/site return
for the actual signed Schur direction, without assuming its positivity. -/
theorem primeCut_returns (S : ℝ) (hS : 0 < S) (c : m ⊕ n → ℝ)
    [Invertible (old S c)] (y : n → ℝ) (N : ℕ)
    (hcheck : 0 < primeCutBudget S c (residualLift (old S c) (cross S c) y) N) :
    ∃ k, 0 < lower S c (residualLift (old S c) (cross S c) y)
      (replay S c (residualLift (old S c) (cross S c) y) k) := by
  have hp := hcheck.trans_le (primeCutBudget_le S hS c _ N)
  rw [← read_bot S hS] at hp
  obtain ⟨K,hK⟩ := (finite_certificate_iff S hS c _).mpr (by rwa [read_bot S hS] at hp)
  exact ⟨K,replay_finds_certificate S c _ K hK⟩


omit [DecidableEq n] in
/-- One coefficient cutoff works for every height and every signed vector of
this fixed dimension. This controls approximation error, not the sign of Q. -/
theorem primeCut_uniform_accuracy (S : ℝ) (hS : 0 < S) (ε : ℝ) (hε : 0 < ε) :
    ∃ N, ∀ M ≥ N, ∀ c v : n → ℝ,
      |quad (primeMatrix S c) v-quad (primeCutMatrix S c M) v| ≤ ε*(v ⬝ᵥ v) := by
  have ht : Tendsto (fun N => (Fintype.card n : ℝ)*primeCutRadius S N) atTop (𝓝 0) := by
    simpa using (primeCutRadius_tendsto S).const_mul (Fintype.card n : ℝ)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.eventually (Iio_mem_nhds hε))
  refine ⟨N,fun M hM c v => (primeCut_uniform_error S hS M c v).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (hN M hM).le
    (Finset.sum_nonneg fun i _ => mul_self_nonneg (v i))

section SpectralMargin
variable {k : ℕ} [NeZero k]

/-- An exact-real candidate produced without any assumed positive reserve.
The finite prime-power matrix retains the full archimedean integral. -/
def primeCutMargin (S : ℝ) (c : Fin k → ℝ) (N : ℕ) : ℝ :=
  BandSchur.lamMin (primeCutMatrix S c N) (primeCutMatrix_hermitian S c N) -
    (k : ℝ)*primeCutRadius S N

omit [NeZero k] in
/-- A successful candidate simultaneously certifies every signed direction. -/
theorem primeCutMargin_valid (S : ℝ) (hS : 0 < S) (c v : Fin k → ℝ) (N : ℕ) :
    primeCutMargin S c N*(v ⬝ᵥ v) ≤ quad (primeMatrix S c) v := by
  have hr := BandSchur.rayleigh_lower (primeCutMatrix S c N) (primeCutMatrix_hermitian S c N) v
  have he := primeCutBudget_le S hS c v N
  change _ ≤ quad (primeCutMatrix S c N) v at hr
  simp only [primeCutBudget, Fintype.card_fin] at he
  unfold primeCutMargin
  nlinarith

/-- Rayleigh's variational characterization propagates a uniform signed
quadratic error to the minimum eigenvalue. -/
lemma lamMin_error_of_quad (A B : Matrix (Fin k) (Fin k) ℝ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (r : ℝ)
    (he : ∀ v, |quad A v-quad B v| ≤ r*(v ⬝ᵥ v)) :
    |BandSchur.lamMin A hA-BandSchur.lamMin B hB| ≤ r := by
  obtain ⟨v,hv,hvA⟩ := BandSchur.rayleigh_attained A hA
  obtain ⟨w,hw,hwB⟩ := BandSchur.rayleigh_attained B hB
  have hBv := BandSchur.rayleigh_lower B hB v
  have hAw := BandSchur.rayleigh_lower A hA w
  have hev := abs_le.mp (he v)
  have hew := abs_le.mp (he w)
  simp only [quad, hv, hw, mul_one, hvA, hwB] at hev hew hBv hAw
  rw [abs_le]
  constructor <;> linarith

theorem primeCutMargin_tendsto (S : ℝ) (hS : 0 < S) (c : Fin k → ℝ) :
    Tendsto (primeCutMargin S c) atTop
      (𝓝 (BandSchur.lamMin (primeMatrix S c) (primeMatrix_hermitian S hS c))) := by
  have ht : Tendsto (fun N => (k : ℝ)*primeCutRadius S N) atTop (𝓝 0) := by
    simpa using (primeCutRadius_tendsto S).const_mul (k : ℝ)
  have he (N : ℕ) := lamMin_error_of_quad (primeMatrix S c) (primeCutMatrix S c N)
    (primeMatrix_hermitian S hS c) (primeCutMatrix_hermitian S c N)
    ((k : ℝ)*primeCutRadius S N)
    (fun v => by simpa using primeCut_uniform_error S hS N c v)
  have hlam : Tendsto (fun N => BandSchur.lamMin (primeCutMatrix S c N)
      (primeCutMatrix_hermitian S c N)) atTop
      (𝓝 (BandSchur.lamMin (primeMatrix S c) (primeMatrix_hermitian S hS c))) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero (fun N => norm_nonneg _) (fun N => ?_) ht
    simpa [Real.norm_eq_abs, abs_sub_comm] using he N
  simpa [primeCutMargin] using hlam.sub ht

/-- The prover cannot turn a nonpositive limit into a positive certificate. -/
theorem primeCutMargin_success_iff (S : ℝ) (hS : 0 < S) (c : Fin k → ℝ) :
    (∃ N, 0 < primeCutMargin S c N) ↔
      0 < BandSchur.lamMin (primeMatrix S c) (primeMatrix_hermitian S hS c) := by
  constructor
  · rintro ⟨N,hN⟩
    obtain ⟨v,hv,hq⟩ := BandSchur.rayleigh_attained (primeMatrix S c)
      (primeMatrix_hermitian S hS c)
    have hb := primeCutMargin_valid S hS c v N
    simp only [quad, hv, hq, mul_one] at hb
    exact hN.trans_le hb
  · intro hp
    obtain ⟨N,hN⟩ := eventually_atTop.mp
      ((primeCutMargin_tendsto S hS c).eventually (Ioi_mem_nhds hp))
    exact ⟨N,hN N le_rfl⟩

/-- The version facing the numerical prover uses the already proved closed Bbar remainder,
so it contains no infinite prime sum. Its archimedean integral and eigenvalue
still require certified numerical evaluation for an executable certificate. -/
def primeCutClosedMargin (S : ℝ) (c : Fin k → ℝ) (N : ℕ) : ℝ :=
  BandSchur.lamMin (primeCutMatrix S c N) (primeCutMatrix_hermitian S c N) -
    (k : ℝ)*(S/Real.sqrt Real.pi*primeTailBound S N)

omit [NeZero k] in
theorem primeCutClosedMargin_valid (S : ℝ) (hS : 0 < S) (c v : Fin k → ℝ)
    {N : ℕ} (hN : 8 ≤ N) :
    primeCutClosedMargin S c N*(v ⬝ᵥ v) ≤ quad (primeMatrix S c) v := by
  have he : primeCutClosedMargin S c N ≤ primeCutMargin S c N := by
    have hb := mul_le_mul_of_nonneg_left (prime_tail_le_bound hS hN)
      (show 0 ≤ S/Real.sqrt Real.pi by positivity)
    have hk := mul_le_mul_of_nonneg_left hb (show 0 ≤ (k : ℝ) by positivity)
    unfold primeCutClosedMargin primeCutMargin primeCutRadius
    linarith
  exact (mul_le_mul_of_nonneg_right he
    (Finset.sum_nonneg fun i _ => mul_self_nonneg (v i))).trans
    (primeCutMargin_valid S hS c v N)

end SpectralMargin

/-- Unconditional success at every height for a single centre. This does NOT
certify the exhaustive spectral height blocks used by the closure theorem. -/
theorem primeCut_singleton_success (t : ℝ) :
    ∃ N, 0 < primeCutMargin AdmissibleWidth.Sadm (fun _ : Fin 1 => t) N := by
  apply (primeCutMargin_success_iff _ AdmissibleWidth.Sadm_pos _).mpr
  obtain ⟨v,hv,hq⟩ := BandSchur.rayleigh_attained
    (primeMatrix AdmissibleWidth.Sadm (fun _ : Fin 1 => t))
    (primeMatrix_hermitian _ AdmissibleWidth.Sadm_pos _)
  have hv0 : v ≠ 0 := by
    intro he
    simp [he] at hv
  have hsign : ∀ i j : Fin 1, 0 ≤ v i*v j := by
    intro i j
    have hij : i = j := Subsingleton.elim _ _
    rw [hij]
    exact mul_self_nonneg _
  have hp := (primeCut_success_iff _ AdmissibleWidth.Sadm_pos _ v).mp
    (primeCut_emergence_success (fun _ : Fin 1 => t) v hsign hv0)
  simpa only [quad, hq] using hp

theorem primeCut_arbitrary_singleton_height (H : ℝ) :
    ∃ t : ℝ, H < t ∧ ∃ N, 0 < primeCutMargin AdmissibleWidth.Sadm (fun _ : Fin 1 => t) N :=
  ⟨H+1, by linarith, primeCut_singleton_success (H+1)⟩

end Topimatic.AliciaHandPivot



