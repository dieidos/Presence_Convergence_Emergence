/- Principal attachment: A2; location: Proof.
Used by the 33 anchors: A2. -/
import Proof.«1_Framework».T01_14_EmptyPalm

/-!
A finite block realization of the touching/touched Hand.
The same observation is returned as input to a change of block LDLᵀ elimination, then read
again. This is a concrete specialization of external replay, not a definition
of the author's entire Force of the Void or a formal Grothendieck site action.
The target form remains fixed while its block presentation changes.
No RH or universal positivity premise is used.
-/
noncomputable section
open Matrix
namespace Topimatic.TouchingTouched
open CollectiveTransmission ReversibleTransmission EmergenceReturn

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- A contact reports both the remaining interaction and the new-block reading.
Keeping both prevents a zero interaction from being mistaken for positivity. -/
structure Contact (m n : Type*) where
  interaction : Matrix m n ℝ
  remaining : Matrix n n ℝ

def observe (A : Matrix m m ℝ) (B C : Matrix m n ℝ) (D : Matrix n n ℝ) : Contact m n :=
  ⟨error A B C, remainder A B C D⟩

/-- The return acts on the existing block LDLᵀ elimination using its own previous observation. -/
def respond (C : Matrix m n ℝ) (R : Matrix m m ℝ) (contact : Contact m n) : Matrix m n ℝ :=
  C + R * contact.interaction

def step (A : Matrix m m ℝ) (B C : Matrix m n ℝ) (D : Matrix n n ℝ)
    (R : Matrix m m ℝ) : Matrix m n ℝ :=
  respond C R (observe A B C D)


omit [Fintype n] [DecidableEq n] in
/-- The old interpretation is preserved: every proposed contact has the same
Schur reading after its interaction cost is included. -/
theorem contact_preserves_residual (A : Matrix m m ℝ) [Invertible A]
    (hA : A.IsHermitian) (B C : Matrix m n ℝ) (D : Matrix n n ℝ) :
    (observe A B C D).remaining - (observe A B C D).interactionᴴ * A⁻¹ *
      (observe A B C D).interaction = D-Bᴴ*A⁻¹*B :=
  (residual_identity A B C D hA).symm

/-- Instantiate the existing external verifier: it receives the observation
made by this Hand, updates the block LDLᵀ elimination, and consumes the request. -/
def request (A : Matrix m m ℝ) (B C : Matrix m n ℝ) (D : Matrix n n ℝ) :
    ReplayState (Matrix m n ℝ) Unit (Contact m n) :=
  { current := C, history := [(C, ())], pending := some (observe A B C D) }

end Topimatic.TouchingTouched
