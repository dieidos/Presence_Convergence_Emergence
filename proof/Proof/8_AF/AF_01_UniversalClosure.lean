/- Principal attachment: AF; location: Proof.
Used by the 33 anchors: AF, T1. -/
import Proof.«4_Entry_before_P».«41_Resuming_the_return».T02_01_ExternalReception

/-! ❤ = ♡ as total response to arbitrary finite requests.
We prove the closure equivalence, its explicit local construction, and the
obstruction to manufacturing a positive margin by mere refinement/gluing.
No unproved universal prover is introduced as an axiom. -/
noncomputable section
open Matrix
namespace Topimatic.TopimaticsClosure
open CohomologyTransmission HandTransmission ReversibleTransmission

variable {ι : Type*} [DecidableEq ι]

def Stable (σ : ι → ι) (F : Finset ι) : Prop := ∀ i ∈ F, σ i ∈ F

def onBlock (σ : ι → ι) (F : Finset ι) (hF : Stable σ F) (i : F) : F :=
  ⟨σ i, hF i i.property⟩

omit [DecidableEq ι] in
theorem onBlock_involutive (σ : ι → ι) (hinv : Function.Involutive σ)
    (F : Finset ι) (hF : Stable σ F) : Function.Involutive (onBlock σ F hF) := by
  intro i
  exact Subtype.ext (hinv i)

/-- A positive realization of the actual restricted mirror, not an arbitrary Gram. -/
def Blessed (σ : ι → ι) (F : Finset ι) : Prop :=
  ∃ hF : Stable σ F, TransmitsMirror (onBlock σ F hF)

theorem blessed_iff_fixed (σ : ι → ι) (hinv : Function.Involutive σ) (F : Finset ι) :
    Blessed σ F ↔ ∀ i ∈ F, σ i=i := by
  constructor
  · rintro ⟨hF, hp⟩ i hi
    have hf := (transmitsMirror_iff_fixed _ (onBlock_involutive σ hinv F hF)).mp hp
    exact congrArg Subtype.val (hf ⟨i,hi⟩)
  · intro hf
    have hs : Stable σ F := by intro i hi; rw [hf i hi]; exact hi
    refine ⟨hs, (transmitsMirror_iff_fixed _ (onBlock_involutive σ hinv F hs)).mpr ?_⟩
    intro i
    exact Subtype.ext (hf i i.property)

theorem empty_blessed (σ : ι → ι) (hinv : Function.Involutive σ) : Blessed σ ∅ := by
  rw [blessed_iff_fixed σ hinv]
  simp

theorem blessed_restrict (σ : ι → ι) (hinv : Function.Involutive σ)
    {F G : Finset ι} (hsub : F ⊆ G) (hg : Blessed σ G) : Blessed σ F := by
  rw [blessed_iff_fixed σ hinv] at hg ⊢
  exact fun i hi => hg i (hsub hi)

/-- No request can be postponed forever by only choosing easy extensions. -/
def HeartEqualsHeart (σ : ι → ι) : Prop :=
  ∀ F : Finset ι, Blessed σ F → ∀ K : Finset ι,
    ∃ G : Finset ι, F ⊆ G ∧ K ⊆ G ∧ Blessed σ G

/-- Explicit response when the requested new points are fixed: simply take the union. -/
theorem respond_union (σ : ι → ι) (hinv : Function.Involutive σ)
    (F K : Finset ι) (hF : Blessed σ F) (hK : ∀ i ∈ K, σ i=i) :
    F ⊆ F ∪ K ∧ K ⊆ F ∪ K ∧ Blessed σ (F ∪ K) := by
  refine ⟨Finset.subset_union_left, Finset.subset_union_right, ?_⟩
  rw [blessed_iff_fixed σ hinv] at hF ⊢
  intro i hi
  rcases Finset.mem_union.mp hi with hi | hi
  · exact hF i hi
  · exact hK i hi

/-- The existential response is solved exactly for each finite request.
Adding still more terms cannot repair a nonfixed point already requested. -/
theorem response_exists_iff (σ : ι → ι) (hinv : Function.Involutive σ)
    (F K : Finset ι) (hF : Blessed σ F) :
    (∃ G : Finset ι, F ⊆ G ∧ K ⊆ G ∧ Blessed σ G) ↔ ∀ i ∈ K, σ i=i := by
  constructor
  · rintro ⟨G, _, hK, hG⟩ i hi
    exact (blessed_iff_fixed σ hinv G).mp hG i (hK hi)
  · intro hK
    exact ⟨F ∪ K, respond_union σ hinv F K hF hK⟩

/-- Exhaustive closure is exactly fixedness, not a new unconditional positivity principle. -/
theorem closure_iff_fixed (σ : ι → ι) (hinv : Function.Involutive σ) :
    HeartEqualsHeart σ ↔ ∀ i, σ i=i := by
  constructor
  · intro h i
    obtain ⟨G, _, hK, hG⟩ := h ∅ (empty_blessed σ hinv) {i}
    exact (blessed_iff_fixed σ hinv G).mp hG i (hK (Finset.mem_singleton_self i))
  · intro h F hF K
    exact ⟨F ∪ K, respond_union σ hinv F K hF (fun i _ => h i)⟩

/-- A nonfixed requested point blocks every positive preserving extension. -/
theorem obstruction_blocks_request (σ : ι → ι) (hinv : Function.Involutive σ)
    (i : ι) (hi : σ i ≠ i) :
    ¬ ∃ G : Finset ι, i ∈ G ∧ Blessed σ G := by
  rintro ⟨G, hg, hp⟩
  exact hi ((blessed_iff_fixed σ hinv G).mp hp i hg)

omit [DecidableEq ι] in
/-- Exact preservation of the mirror form on old supported vectors. -/
theorem preserve_old_energy (σ : ι → ι) (F G : Finset ι) (hsub : F ⊆ G)
    (x : ι → ℝ) (hsupport : ∀ i, i ∉ F → x i=0) :
    (∑ i ∈ G, x i*x (σ i)) = ∑ i ∈ F, x i*x (σ i) := by
  symm
  apply Finset.sum_subset hsub
  intro i _ hi
  rw [hsupport i hi, zero_mul]

/-- The total closure theorem of Topimatics, for the genuine zeta spectrum. -/
theorem heart_eq_heart_iff_RH (Z : Spectrum ι) :
    HeartEqualsHeart (MirrorTate.mirrorInv Z) ↔ RiemannHypothesis := by
  rw [closure_iff_fixed _ (MirrorTate.mirrorInv_inv Z)]
  constructor
  · intro h
    exact RH_of_pure Z (fun i => (MirrorTate.mirrorInv_fixed_iff Z i).mp (h i))
  · intro h i
    exact (MirrorTate.mirrorInv_fixed_iff Z i).mpr (pure_of_RH Z h i)

theorem closure_iff_full_cohomology (Z : Spectrum ι) :
    HeartEqualsHeart (MirrorTate.mirrorInv Z) ↔
      ∀ (F : Finset ι) (hF : ∀ i ∈ F, MirrorTate.mirrorInv Z i ∈ F),
        Nat.card (MirrorTate.H0 (MirrorTate.mirOn Z F hF)) = 2^Nat.card F :=
  (heart_eq_heart_iff_RH Z).trans (MirrorTate.rh_iff_tate_full Z)

theorem closure_iff_hand_no_void (Z : Spectrum ι) :
    HeartEqualsHeart (MirrorTate.mirrorInv Z) ↔ HandChain.NoVoid Z.γ := by
  rw [closure_iff_fixed _ (MirrorTate.mirrorInv_inv Z), HandChain.noVoid_iff_pure]
  exact forall_congr' (fun i => MirrorTate.mirrorInv_fixed_iff Z i)

/-- The original ♡ reading: what the primes render equals the spectral grasp.
This is an equivalence, not an unconditional assertion of either side. -/
theorem closure_iff_grasp_equals_bless (Z : Spectrum ι) (S : ℝ) (hS : 0 < S) :
    HeartEqualsHeart (MirrorTate.mirrorInv Z) ↔
      ∀ (cs : Finset ℝ) (a : ℝ → ℝ),
        Q Z.γ (transl S cs a) = ∑' i, ‖transl S cs a (Z.γ i)‖^2 := by
  rw [heart_eq_heart_iff_RH, PresenceAlign.form_eq_iff_pure Z S hS]
  exact ⟨pure_of_RH Z, RH_of_pure Z⟩

section Finite
variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Positive exact proposal is constructed explicitly when the finite mirror is fixed. -/
def canonicalProposal (σ : X → X) (hf : ∀ i, σ i=i) : MirrorProposal σ where
  model v := v ⬝ᵥ v
  lower := 1
  error := 0
  lower_valid v := by simp
  error_valid v := by simp [mirrorEnergy, hf, dotProduct]


/-- Attempt to discharge universal success: an actual exchanged pair forces
EVERY faithful proposal's margin to be nonpositive, regardless of its origin. -/
theorem margin_nonpos_of_obstruction (σ : X → X) (hinv : Function.Involutive σ)
    (i : X) (hi : σ i ≠ i) (p : MirrorProposal σ) : p.margin ≤ 0 := by
  obtain ⟨v, hv, hn⟩ := exchanged_probe σ hinv i hi
  have hl := p.lower_valid v
  have he := (abs_le.mp (p.error_valid v)).2
  rw [hn] at hl he
  rw [hv] at he
  unfold MirrorProposal.margin
  linarith


/-- The local gluing strategy has a necessary budget, not just a sufficient one:
if the target contains a free orbit, its loss cannot be beaten by local bounds. -/
theorem gluing_loss_necessary (σ : X → X) (hinv : Function.Involutive σ)
    (i : X) (hi : σ i ≠ i) (p : MirrorProposal σ) (ell r tau : ℝ)
    (hlower : p.lower = ell-r) (herror : p.error = tau) : ell+1 ≤ r+tau := by
  have h := margin_nonpos_of_obstruction σ hinv i hi p
  unfold MirrorProposal.margin at h
  rw [hlower, herror] at h
  linarith
end Finite
end Topimatic.TopimaticsClosure

