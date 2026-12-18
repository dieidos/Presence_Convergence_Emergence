/- Principal attachment: T2; location: Proof.
Used by the 33 anchors: AF, T1, T10, T11, T2. -/
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_11_PositiveTransmission
import Proof.«5_The_P_cycle».«53_Returning_readings».T07_24_VerdictSoundness

/-! Mathematical contract of an externally resumed computation.
This is not a verification of Python/JS runtimes or of a prime-side prover.
6.4.a: receive a faithful proposal; 6.3.a: convex transport with memory;
4.1.a: emergence of an accepted certificate under explicit convergence/progress.
-/
noncomputable section
open Filter Matrix
open scoped Topology
namespace Topimatic.ReversibleTransmission
open CohomologyTransmission HandTransmission PracticeBridge

/-! Holding an object and retaining its certificate are different state components. -/
structure GripState (Object Certificate : Type*) where
  held : Finset Object
  certificates : List Certificate

def release {O C : Type*} [DecidableEq O] (s : GripState O C) (x : O) : GripState O C :=
  { s with held := s.held.erase x }

def grasp {O C : Type*} [DecidableEq O] (s : GripState O C) (x : O) : GripState O C :=
  { s with held := insert x s.held }

theorem release_preserves_certificates {O C : Type*} [DecidableEq O]
    (s : GripState O C) (x : O) : (release s x).certificates = s.certificates := rfl

theorem release_no_longer_held {O C : Type*} [DecidableEq O]
    (s : GripState O C) (x : O) : x ∉ (release s x).held := by
  simp [release]

/-- Reversibility uses the same identified object, while its certificates stay archived. -/
theorem regrasp_after_release {O C : Type*} [DecidableEq O]
    (s : GripState O C) (x : O) (hx : x ∈ s.held) : grasp (release s x) x = s := by
  cases s with
  | mk held certs => simp_all [release, grasp]

/-! The signal is separate from the remembered result. Receiving consumes it. -/
structure ReplayState (State Result Request : Type*) where
  current : State
  history : List (State × Result)
  pending : Option Request

def receive {S O R : Type*} (s : ReplayState S O R)
    (external : S → List (S × O) → R → S) : ReplayState S O R :=
  match s.pending with
  | none => s
  | some r => { current := external s.current s.history r,
                history := s.history, pending := none }

/-- Consumption prevents duplicate delivery without a new request; it does not
assert idempotence of the business function, which can issue a new request. -/
theorem receive_idempotent {S O R : Type*} (s : ReplayState S O R)
    (external : S → List (S × O) → R → S) :
    receive (receive s external) external = receive s external := by
  cases h : s.pending <;> simp [receive, h]

/-- ❤: release the local grip and emit the same object's typed certificate.
The certificate family can be instantiated by checked mathematical evidence.
This creates a request; external execution and validation are separate steps. -/
def heart {O : Type*} [DecidableEq O] {Cert : O → Type*}
    (s : GripState O (Sigma Cert)) (x : O) (c : Cert x)
    (_hstored : Sigma.mk x c ∈ s.certificates) :
    ReplayState (GripState O (Sigma Cert)) Unit (Sigma Cert) :=
  { current := release s x, history := [(s, ())], pending := some ⟨x,c⟩ }

theorem heart_releases_and_retains {O : Type*} [DecidableEq O] {Cert : O → Type*}
    (s : GripState O (Sigma Cert)) (x : O) (c : Cert x)
    (hs : Sigma.mk x c ∈ s.certificates) :
    x ∉ (heart s x c hs).current.held ∧
      (heart s x c hs).current.certificates = s.certificates ∧
      (heart s x c hs).pending = some ⟨x,c⟩ := by
  exact ⟨release_no_longer_held s x, rfl, rfl⟩

/-- The request passes the released state, recorded history and typed evidence
to the external verifier. It makes no claim that its answer is positive. -/
theorem heart_calls_external {O : Type*} [DecidableEq O] {Cert : O → Type*}
    (s : GripState O (Sigma Cert)) (x : O) (c : Cert x)
    (hs : Sigma.mk x c ∈ s.certificates)
    (external : GripState O (Sigma Cert) →
      List (GripState O (Sigma Cert) × Unit) → Sigma Cert → GripState O (Sigma Cert)) :
    (receive (heart s x c hs) external).current = external (release s x) [(s,())] ⟨x,c⟩ := rfl

/-- Blessing as irreversible certification: coherent refinements retain acceptance.
The initial real sign additionally requires an Encloses proof, as in received_transmits. -/
theorem irreversible_positive (b : ℕ → Bounds)
    (hvalid : ∀ n, (b n).lo ≤ (b n).hi)
    (hrefine : ∀ n, Refines (b (n+1)) (b n))
    (hfirst : positiveCheck (b 0) = true) :
    ∀ n, positiveCheck (b n) = true := by
  intro n
  induction n with
  | zero => exact hfirst
  | succ n ih => exact positive_survives_refinement _ _ (hrefine n) (hvalid (n+1)) ih

/-- The positive acquired on old directions survives an exact extension.
No sign of the new directions is asserted without a Schur certificate. -/
theorem blessing_survives_extension {U V : Type*} (q : U → ℝ) (q' : V → ℝ)
    (embed : U → V) (hpreserve : ∀ x, q' (embed x)=q x) :
    ∀ x, 0 < q x → 0 < q' (embed x) := by
  intro x hx
  simpa only [hpreserve] using hx

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Two exact semantic branches of the mirror: positive transmission, or an
antisymmetric obstruction. This classical dichotomy is not a terminating numerical algorithm. -/
theorem transmission_or_obstruction (σ : X → X) (hinv : Function.Involutive σ) :
    TransmitsMirror σ ∨ ∃ v : X → ℝ, mirrorEnergy σ v = -2 ∧ v ⬝ᵥ v = 2 := by
  classical
  by_cases h : ∀ i, σ i=i
  · exact Or.inl ((transmitsMirror_iff_fixed σ hinv).mpr h)
  · push Not at h
    obtain ⟨i, hi⟩ := h
    exact Or.inr (exchanged_probe σ hinv i hi)

/-- An exact preserving extension keeps a negative direction once one is witnessed (the statement gives its existence). -/
theorem obstruction_survives_extension {U V : Type*} (q : U → ℝ) (q' : V → ℝ)
    (embed : U → V) (hpreserve : ∀ x, q' (embed x)=q x)
    (hnegative : ∃ x, q x < 0) : ∃ y, q' y < 0 := by
  obtain ⟨x, hx⟩ := hnegative
  exact ⟨embed x, by rw [hpreserve]; exact hx⟩

/-- A proposal carries proof of its target and bounds, but no success hypothesis.
The fixed sigma prevents reusing a certificate for an unrelated target. -/
structure MirrorProposal (σ : X → X) where
  model : (X → ℝ) → ℝ
  lower : ℝ
  error : ℝ
  lower_valid : ∀ v, lower*(v ⬝ᵥ v) ≤ model v
  error_valid : ∀ v, |model v-mirrorEnergy σ v| ≤ error*(v ⬝ᵥ v)

def MirrorProposal.margin {σ : X → X} (p : MirrorProposal σ) : ℝ :=
  1+p.lower-p.error

/-- Existing place valuation: lower local readings on U and V and an upper bound on the union
give the lower bound `a + b − d` on the overlap U ⊓ V. -/
theorem place_gluing_lower (S c a b d : ℝ) (hS : 0 < S)
    (U V : TopologicalSpace.Opens PlaceZariskiSite.PlaceSpace)
    (hU : a ≤ PlaceZariskiSite.smoothedDensityOn S c U) (hV : b ≤ PlaceZariskiSite.smoothedDensityOn S c V)
    (hOverlap : PlaceZariskiSite.smoothedDensityOn S c (U ⊔ V) ≤ d) :
    a+b-d ≤ PlaceZariskiSite.smoothedDensityOn S c (U ⊓ V) := by
  have hid := PlaceZariskiSite.smoothedDensityOn_valuation hS c U V
  linarith

/-- Build a collective proposal using the existing overlapping-localisation
theorem. The interaction loss r and identification error tau are retained. -/
def proposal_of_localisation {P : Type*} [Fintype P]
    (σ : X → X) (W : X → X → ℝ) (χ : P → X → ℝ) (lam r tau : ℝ)
    (hpartition : ∀ i, ∑ w, χ w i ^ 2 = 1)
    (hloc : ∀ w (y : X → ℝ), (∀ i, χ w i = 0 → y i = 0) →
      lam * ∑ i, y i ^ 2 ≤ ∑ i, ∑ j, W i j * y i * y j)
    (hInteraction : ∀ x : X → ℝ,
      |∑ i, ∑ j, (1/2 * ∑ w, (χ w i-χ w j)^2)*W i j*x i*x j|
      ≤ r * ∑ i, x i ^ 2)
    (hidentify : ∀ x : X → ℝ,
      |(∑ i, ∑ j, W i j*x i*x j)-mirrorEnergy σ x| ≤ tau*(x ⬝ᵥ x)) :
    MirrorProposal σ where
  model x := ∑ i, ∑ j, W i j*x i*x j
  lower := lam-r
  error := tau
  lower_valid x := by
    simpa only [dotProduct, pow_two] using
      localisation_lower W χ x lam r hpartition hloc (hInteraction x)
  error_valid := hidentify

/-- 6.4.a: accepting a proved bound on a received proposal transmits the mirror. -/
theorem received_transmits {σ : X → X} (hinv : Function.Involutive σ)
    (p : MirrorProposal σ) (b : Bounds)
    (hencloses : Encloses b p.margin) (hcheck : positiveCheck b = true) :
    TransmitsMirror σ := by
  have hm := positive_sound b p.margin hencloses hcheck
  apply (transmitsMirror_iff_fixed σ hinv).mpr
  apply fixed_of_approximation σ hinv p.model p.lower p.error
  · unfold MirrorProposal.margin at hm
    linarith
  · exact p.lower_valid
  · exact p.error_valid

/-- A received certificate adds every expected class, on new distinct values. -/
theorem received_maximal_growth (F F' : Finset ℂ) (hsub : F ⊆ F')
    (hE : ∀ z ∈ F' \ F, (starRingEnd ℂ) z ∈ F' \ F)
    (p : MirrorProposal (MirrorTate.conjOn (F' \ F) hE)) (b : Bounds)
    (he : Encloses b p.margin) (hc : positiveCheck b = true) :
    h0dim F'-h0dim F = (F' \ F).card := by
  apply (maximal_increment_iff_positive_transmission F F' hsub hE).mpr
  exact received_transmits (MirrorTate.conjOn_inv _ hE) p b he hc

/-! Convexity acts on compatible forms, not on unrelated spectral targets. -/
def MirrorProposal.blend {σ : X → X} (p q : MirrorProposal σ)
    (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : MirrorProposal σ where
  model v := (1-t)*p.model v+t*q.model v
  lower := (1-t)*p.lower+t*q.lower
  error := (1-t)*p.error+t*q.error
  lower_valid v := by
    have hp := mul_le_mul_of_nonneg_left (p.lower_valid v) (sub_nonneg.mpr h1)
    have hq := mul_le_mul_of_nonneg_left (q.lower_valid v) h0
    nlinarith
  error_valid v := by
    have he : (1-t)*p.model v+t*q.model v-mirrorEnergy σ v =
        (1-t)*(p.model v-mirrorEnergy σ v)+t*(q.model v-mirrorEnergy σ v) := by ring
    rw [he]
    calc
      _ ≤ |(1-t)*(p.model v-mirrorEnergy σ v)|+|t*(q.model v-mirrorEnergy σ v)| := abs_add_le _ _
      _ = (1-t)*|p.model v-mirrorEnergy σ v|+t*|q.model v-mirrorEnergy σ v| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg h0]
      _ ≤ (1-t)*(p.error*(v ⬝ᵥ v))+t*(q.error*(v ⬝ᵥ v)) :=
        add_le_add (mul_le_mul_of_nonneg_left (p.error_valid v) (sub_nonneg.mpr h1))
          (mul_le_mul_of_nonneg_left (q.error_valid v) h0)
      _ = _ := by ring

omit [DecidableEq X] in
/-- 6.3.a: the certified margin follows the same convex combination. -/
theorem blend_margin {σ : X → X} (p q : MirrorProposal σ)
    (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    (p.blend q t h0 h1).margin = (1-t)*p.margin+t*q.margin := by
  unfold MirrorProposal.margin MirrorProposal.blend
  ring

/-- Old realization is preserved, for every `t`, when both proposed forms restrict to it. -/
theorem blend_preserves_old {U V : Type*} (old : U → ℝ) (embed : U → V)
    (p q : V → ℝ) (t : ℝ)
    (hp : ∀ x, p (embed x)=old x) (hq : ∀ x, q (embed x)=old x) :
    ∀ x, (1-t)*p (embed x)+t*q (embed x)=old x := by
  intro x
  rw [hp, hq]
  ring

/-- 4.1.a: strict positive limit gives a finite, eventually permanent crossing. -/
theorem eventually_positive_margin (m : ℕ → ℝ) (L : ℝ)
    (hlim : Tendsto m atTop (𝓝 L)) (hL : 0<L) :
    ∃ N, ∀ n, N ≤ n → 0 < m n := by
  exact eventually_atTop.mp (hlim.eventually (Ioi_mem_nhds hL))

/-- An explicit geometric error estimate is one sufficient convergence mechanism.
The positive reserve d and the contraction bound must be established by the prover. -/
theorem geometric_reserve_success (m : ℕ → ℝ) (d e r : ℝ)
    (hd : 0 < d) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hbound : ∀ n, d-e*r^n ≤ m n) :
    ∃ N, ∀ n, N ≤ n → 0 < m n := by
  have hpow : Tendsto (fun n : ℕ => r^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
  have hlim : Tendsto (fun n : ℕ => d-e*r^n) atTop (𝓝 d) := by
    simpa using tendsto_const_nhds.sub (hpow.const_mul e)
  obtain ⟨N, hN⟩ := eventually_positive_margin _ d hlim hd
  exact ⟨N, fun n hn => (hN n hn).trans_le (hbound n)⟩

/-- The numerical prover must enclose the margin AND drive its lower error to zero. -/
theorem eventually_positive_check (m : ℕ → ℝ) (b : ℕ → Bounds) (L : ℝ)
    (he : ∀ n, Encloses (b n) (m n)) (hlim : Tendsto m atTop (𝓝 L))
    (hprecision : Tendsto (fun n => m n-(b n).lo) atTop (𝓝 0)) (hL : 0<L) :
    ∃ N, ∀ n, N ≤ n → positiveCheck (b n) = true := by
  have hlo : Tendsto (fun n => ((b n).lo : ℝ)) atTop (𝓝 L) := by
    convert hlim.sub hprecision using 1 <;> simp
  obtain ⟨N, hN⟩ := eventually_positive_margin _ L hlo hL
  refine ⟨N, fun n hn => ?_⟩
  apply decide_eq_true
  have hvalid : ((b n).lo : ℝ) ≤ ((b n).hi : ℝ) := (he n).1.trans (he n).2
  exact ⟨by exact_mod_cast hvalid, by exact_mod_cast hN n hn⟩

/-- Progress of the external scheduler is explicit, not a property of callbacks alone. -/
theorem scheduled_success (b : ℕ → Bounds) (schedule : ℕ → ℕ)
    (hevent : ∃ N, ∀ n, N ≤ n → positiveCheck (b n) = true)
    (hprogress : ∀ N, ∃ k, N ≤ schedule k) :
    ∃ k, positiveCheck (b (schedule k)) = true := by
  obtain ⟨N, hN⟩ := hevent
  obtain ⟨k, hk⟩ := hprogress N
  exact ⟨k, hN _ hk⟩

/-- Emergence by resumption combines soundness, strict convergence, numerical precision and progress. -/
theorem resumption_success {σ : X → X} (hinv : Function.Involutive σ)
    (p : ℕ → MirrorProposal σ) (b : ℕ → Bounds) (L : ℝ) (schedule : ℕ → ℕ)
    (he : ∀ n, Encloses (b n) (p n).margin)
    (hlim : Tendsto (fun n => (p n).margin) atTop (𝓝 L))
    (hprecision : Tendsto (fun n => (p n).margin-(b n).lo) atTop (𝓝 0))
    (hL : 0<L) (hprogress : ∀ N, ∃ k, N ≤ schedule k) :
    ∃ k, positiveCheck (b (schedule k)) = true ∧ TransmitsMirror σ := by
  obtain ⟨k, hk⟩ := scheduled_success b schedule
    (eventually_positive_check _ b L he hlim hprecision hL) hprogress
  exact ⟨k, hk, received_transmits hinv (p _) (b _) (he _) hk⟩

/-- A zero limit alone does not imply any strictly positive certificate. -/
theorem zero_limit_no_success :
    Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0) ∧ ¬ ∃ n : ℕ, 0<(fun _ : ℕ => (0 : ℝ)) n := by
  exact ⟨tendsto_const_nhds, by simp⟩

/-- Universal conclusion. Existence of the convergent faithful proposals remains
an input; no arithmetic prover or positive limiting margin is manufactured here. -/
theorem rh_of_external_convergence {ι : Type*} (Z : Spectrum ι)
    (hproducer : ∀ (F : Finset ι) (hF : ∀ i ∈ F, MirrorTate.mirrorInv Z i ∈ F),
      ∃ (p : ℕ → MirrorProposal (MirrorTate.mirOn Z F hF)) (L : ℝ),
        0<L ∧ Tendsto (fun n => (p n).margin) atTop (𝓝 L)) :
    RiemannHypothesis := by
  classical
  apply rh_of_finite_approximate_certificates Z
  intro F hF
  obtain ⟨p, L, hL, hlim⟩ := hproducer F hF
  obtain ⟨N, hN⟩ := eventually_positive_margin _ L hlim hL
  refine ⟨(p N).model, (p N).lower, (p N).error, ?_, (p N).lower_valid, (p N).error_valid⟩
  have hm := hN N le_rfl
  unfold MirrorProposal.margin at hm
  linarith

end Topimatic.ReversibleTransmission
-- Original meaning of Alicia's grasp/blessing, and the unchanged register.
#check @Topimatic.PresenceAlign.form_eq_iff_pure
#check @Topimatic.PresenceAlign.exclusive_zero_iff_RH
