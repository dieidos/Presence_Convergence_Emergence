/- Second Hand (cycle C, reception); edge served: A10 (soundness of a checked reading), with T15 for
the panels of Alicia's Hand.
Principal attachment: A10; location: Proof.
Used by the 33 anchors: none.
Box check, step 4: one panel. The grouped heads and the `N`-term (Horner form) give, for the
value and for derivatives of order `≤ 2`, a ball polynomial in `v = s - c` and its error. -/
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_31_BoxHeads
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_32_BoxQNHorner

open Set Filter Topology

namespace Topimatic.BoxCheck

variable {np : ℕ}

/-- The `N`-term at the centre `C`, `k` times differentiated, in balls. -/
def nTermB (P np M m k : ℕ) (C : CBall) (last : BaseData) : TermB :=
  derivBN P k (baseTB (bqNHorner P np M m last.1 C) last)

/-- The ball polynomial of one panel. -/
def panelApprox (P np K M m k : ℕ) (C : CBall) (hs : List HeadB) (last : BaseData) : List CBall :=
  bpadd (headApproxB P K C hs k) ((nTermB P np M m k C last).approx P K)

/-- Its error, as a numerator over `2^P`. -/
def panelErr (P np K δ M m k : ℕ) (C : CBall) (hs : List HeadB) (last : BaseData) : ℕ :=
  headErr P K δ C k hs + (nTermB P np M m k C last).err P K δ

/-- The tests that make the error bounds applicable. -/
def panelOk (P np δ M m k : ℕ) (C : CBall) (hs : List HeadB) (last : BaseData) : Bool :=
  headOk P δ hs && (nTermB P np M m k C last).ok P δ

/-- **One panel.** For `k ≤ 2`, the ball polynomial of the panel holds a polynomial within
`panelErr / 2^P` of the `k`-th derivative of the finite part of Euler–Maclaurin. -/
theorem panel_sound {P K δ M m k N : ℕ} (hK : 0 < K) (hk : k ≤ 2) (hM : 1 ≤ M) (hN : 1 ≤ N)
    {C : CBall} {c : ℂ} (hC : C.Contains P c) {hs : List HeadB} {last : BaseData}
    (hns : hs.map HeadB.n = List.range' 1 (N - 1)) (hh : ∀ h ∈ hs, h.Sound P c K)
    (hlast : last.1 = N) (hl : last.Sound P c)
    (hok : panelOk P np δ M m k C hs last = true) :
    ∃ a : List ℂ, LContains P (panelApprox P np K M m k C hs last) a ∧
      ∀ v : ℂ, ‖v‖ * 2 ^ P ≤ δ →
        ‖zetaFinite N (qNPoly m N) k (c + v) - peval a v‖ * 2 ^ P ≤
          panelErr P np K δ M m k C hs last := by
  simp only [panelOk, Bool.and_eq_true] at hok
  -- the `N`-term
  have he : ∀ v, peval (qNHorner m N c) v = peval (qNPoly m N) (c + v) := fun v => by
    rw [peval_qNHorner m N hN, peval_qNPoly]
  have hT : (nTermB P np M m k C last).Sound P c ((⟨qNPoly m N, N⟩ : Term).derivN k) := by
    unfold nTermB
    rw [hlast]
    have := derivBN_sound (baseTB_sound (d := last) hl (bqNHorner_sound (np := np) hM hN hC) he) k
    rw [hlast] at this
    exact this
  obtain ⟨a₂, ha₂, e₂⟩ := TermB.approx_err (K := K) hK hT hok.2
  refine ⟨padd (headApprox c (headData c hs) K k) a₂,
    bpadd_sound (headApproxB_sound hC hh k hk) ha₂, fun v hv => ?_⟩
  have e₁ := heads_err hK hk hC hh hok.1 hv
  have E₂ := e₂ v hv
  -- the finite part splits into the heads and the `N`-term
  have hsplit : zetaFinite N (qNPoly m N) k (c + v) =
      (hs.map fun h => ((headTerm h.n).derivN k).val (c + v)).sum +
        ((⟨qNPoly m N, N⟩ : Term).derivN k).val (c + v) := by
    unfold zetaFinite
    congr 1
    obtain ⟨L, rfl⟩ : ∃ L, N = L + 1 := ⟨N - 1, by omega⟩
    rw [sum_Ico_eq_list (fun n => ((headTerm n).derivN k).val (c + v)) L]
    rw [Nat.add_sub_cancel] at hns
    rw [← hns, List.map_map]
    rfl
  rw [hsplit, peval_padd]
  unfold panelErr
  push_cast
  exact tri_bound e₁ E₂

end Topimatic.BoxCheck

