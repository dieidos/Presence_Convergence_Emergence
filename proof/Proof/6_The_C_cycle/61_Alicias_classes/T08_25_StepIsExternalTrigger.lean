/- Principal attachment: T8; location: Proof.
Used by the 33 anchors: none. Support of T8 (`HandToHandGeneric`), read with T2
(`T02_01_ExternalReception`).
The step "from hand to hand" is a reception triggered from outside: the state of the block `N`
carries one pending request, the slice `N`; the next hand answers it by blessing that slice, and
`receive` consumes the request. The result is the blessing of the block `N + 1` (`step_iff`).
The identification is by definition: the step is written as a `ReplayState` and its `receive`;
the only content is `step_iff`. A rereading; no new equivalence to RH. -/
import Proof.«4_Entry_before_P».«41_Resuming_the_return».T02_01_ExternalReception
import Proof.«6_The_C_cycle».«61_Alicias_classes».T08_19_HandToHandGeneric

noncomputable section

open Classical

namespace Topimatic.HandToHandGeneric

open TopimaticsClosure ReversibleTransmission

variable {ι : Type*} [DecidableEq ι] {σ : ι → ι}

/-- The state of the block `N`: its verdict, an empty history, and one pending request, the
slice `N`. -/
def stepRequest (B : Ladder σ) (N : ℕ) : ReplayState Prop Unit ℕ :=
  { current := Blessed σ (B.block N), history := [], pending := some N }

/-- The blessing by the next hand: to the verdict it receives, it adds the blessing of the slice
it is asked for. It does not read the history. -/
def blessNext (B : Ladder σ) : Prop → List (Prop × Unit) → ℕ → Prop :=
  fun v _ k => v ∧ Blessed σ (B.slice k)

/-- **The step is an external trigger.** Receiving the request of the block `N` through the
blessing of the next hand gives the blessing of the block `N + 1`; the request is consumed, and a
second reception changes nothing (`receive_idempotent`). By definition of `stepRequest` and
`blessNext`, the content is `step_iff`. -/
theorem step_is_external_trigger (hinv : Function.Involutive σ) (B : Ladder σ) (N : ℕ) :
    ((receive (stepRequest B N) (blessNext B)).current ↔ Blessed σ (B.block (N + 1))) ∧
      (receive (stepRequest B N) (blessNext B)).pending = none ∧
      receive (receive (stepRequest B N) (blessNext B)) (blessNext B) =
        receive (stepRequest B N) (blessNext B) :=
  ⟨(step_iff hinv B N).symm, rfl, receive_idempotent _ _⟩

/-- Without a request, nothing happens: the step is taken only when it is triggered. -/
theorem no_trigger_no_step (B : Ladder σ) (N : ℕ) :
    receive { stepRequest B N with pending := none } (blessNext B) =
      { stepRequest B N with pending := none } :=
  rfl

end Topimatic.HandToHandGeneric
