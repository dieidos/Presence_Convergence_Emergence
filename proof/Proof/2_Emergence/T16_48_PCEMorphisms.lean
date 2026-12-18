/- Emergence (T16), with Presence (T13) and Convergence (T14).
Principal attachment: T16; location: Proof.
The states of a Presence–Convergence–Emergence system and the morphisms DANS between them.
A system has a Presence `P`, idempotent, and a Convergence `C` contracting a continuous
defect `D` (`D (C s) ≤ λ D s`, with real displacement at most `K D s`); on a complete space
every state then has an emergent, the limit of its convergence, of defect zero
(`emergence_of_contraction`). A morphism DANS is a continuous map commuting with `P` and `C`;
it carries the emergent of a state to the emergent of its image (`Dans.map_emergent`) and the
classes TOPI- (states with the same emergent) into classes TOPI- (`Dans.map_topi`). Morphisms
compose and the identity is one. Generic: no statement here is about ζ.
What is NOT formalized: an adjunction (direct image ⊣ inverse image) between sheaves of
places and of heights identified with Presence and Convergence. Mathlib provides the
adjunction for any continuous map, but that its direct image is the count of Presence and its
unit the echo `E∘C = id` is not established here; it would be a reading, not a theorem.
Not imported by the path. -/
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_18_Leads

noncomputable section
open Filter Topology

namespace Topimatic.PCEMorphisms

/-- A Presence–Convergence–Emergence system on a complete metric space. -/
structure System (X : Type*) [MetricSpace X] [CompleteSpace X] where
  P : X → X
  C : X → X
  D : X → ℝ
  lam : ℝ
  K : ℝ
  presence_idem : ∀ s, P (P s) = P s
  defect_cont : Continuous D
  defect_nonneg : ∀ s, 0 ≤ D s
  lam_nonneg : 0 ≤ lam
  lam_lt_one : lam < 1
  K_nonneg : 0 ≤ K
  contracts : ∀ s, D (C s) ≤ lam * D s
  moves : ∀ s, dist s (C s) ≤ K * D s

variable {X Y Z : Type*} [MetricSpace X] [CompleteSpace X] [MetricSpace Y] [CompleteSpace Y]
  [MetricSpace Z] [CompleteSpace Z]

/-- Every state has an emergent: the limit of its convergence, of defect zero. -/
theorem System.exists_emergent (S : System X) (s : X) :
    ∃ x, Tendsto (fun n => S.C^[n] s) atTop (𝓝 x) ∧ S.D x = 0 := by
  obtain ⟨x, hx, hD, _⟩ := Topimatic.Leads.emergence_of_contraction (fun n => S.C^[n] s) S.D
    S.defect_cont S.defect_nonneg S.lam_nonneg S.lam_lt_one S.K_nonneg
    (fun n => by show S.D (S.C^[n+1] s) ≤ _; rw [Function.iterate_succ_apply']; exact S.contracts _)
    (fun n => by show dist _ (S.C^[n+1] s) ≤ _; rw [Function.iterate_succ_apply']; exact S.moves _)
  exact ⟨x, hx, hD⟩

/-- The emergent of a state. -/
def System.emergent (S : System X) (s : X) : X := (S.exists_emergent s).choose

theorem System.tendsto_emergent (S : System X) (s : X) :
    Tendsto (fun n => S.C^[n] s) atTop (𝓝 (S.emergent s)) :=
  (S.exists_emergent s).choose_spec.1

/-- The relation TOPI-: two states with the same emergent. -/
def System.Topi (S : System X) (s s' : X) : Prop := S.emergent s = S.emergent s'

/-- A morphism DANS: continuous, commuting with Presence and Convergence. -/
structure Dans (S : System X) (T : System Y) where
  f : X → Y
  cont : Continuous f
  comm_P : ∀ s, f (S.P s) = T.P (f s)
  comm_C : ∀ s, f (S.C s) = T.C (f s)

theorem Dans.iterate {S : System X} {T : System Y} (m : Dans S T) (n : ℕ) (s : X) :
    m.f (S.C^[n] s) = T.C^[n] (m.f s) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', m.comm_C, ih]

/-- **A morphism DANS carries emergents to emergents.** -/
theorem Dans.map_emergent {S : System X} {T : System Y} (m : Dans S T) (s : X) :
    m.f (S.emergent s) = T.emergent (m.f s) := by
  have h1 : Tendsto (fun n => T.C^[n] (m.f s)) atTop (𝓝 (m.f (S.emergent s))) := by
    have := (m.cont.tendsto _).comp (S.tendsto_emergent s)
    simpa [Function.comp_def, m.iterate] using this
  exact tendsto_nhds_unique h1 (T.tendsto_emergent (m.f s))

/-- **A morphism DANS carries classes TOPI- into classes TOPI-.** -/
theorem Dans.map_topi {S : System X} {T : System Y} (m : Dans S T) {s s' : X}
    (h : S.Topi s s') : T.Topi (m.f s) (m.f s') := by
  unfold System.Topi at h ⊢
  rw [← m.map_emergent, ← m.map_emergent, h]

def Dans.id (S : System X) : Dans S S := ⟨fun s => s, continuous_id, fun _ => rfl, fun _ => rfl⟩

def Dans.comp {S : System X} {T : System Y} {U : System Z} (n : Dans T U) (m : Dans S T) :
    Dans S U :=
  ⟨n.f ∘ m.f, n.cont.comp m.cont, fun s => by simp [m.comm_P, n.comm_P],
    fun s => by simp [m.comm_C, n.comm_C]⟩

end Topimatic.PCEMorphisms
