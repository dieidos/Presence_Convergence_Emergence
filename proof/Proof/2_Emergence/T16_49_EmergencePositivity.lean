/- Principal attachment: T16; location: Proof.
Used by the 33 anchors: none (Theorem T (i) for every combination of translates; Corollary 4.2.d
without hypothesis and in terms of RH). -/
import Proof.«4_Entry_before_P».«42_Density_and_rigidity».T03_02_Density
import Proof.«2_Emergence».T16_10_CollectiveDichotomy
import Proof.«8_AF».AF_11_AdmissibleWidth

/-! # Emergence: positivity for every combination, and the all-or-nothing corollary

* `emergence_transl`: if all zeros are on the critical line, then for every width `S > 0` and every
  finite real combination `G` of translates of `g_S`, the smoothed density `Q_S(G)` converges absolutely and
  is nonnegative (Theorem T (i)).
* `all_or_nothing_RH`: Corollary 4.2.d with `RiemannHypothesis` in place of `Pure`, and the
  description of `Λ_R` with no hypothesis. No `sorry`, no `axiom`. -/

namespace Topimatic.EmergencePositivity

variable {ι : Type*}

/-- **Theorem T (i), under RH, for every combination of translates.** -/
theorem emergence_transl (Z : Spectrum ι) (h : RiemannHypothesis) (S : ℝ) (hS : 0 < S)
    (cs : Finset ℝ) (a : ℝ → ℝ) :
    Summable (fun i => ‖transl S cs a (Z.γ i)‖ ^ 2) ∧ 0 ≤ Q Z.γ (transl S cs a) := by
  refine ⟨RigidityFull.summable_norm_transl Z S hS cs a, ?_⟩
  rw [form_eq_of_pure Z.γ (pure_of_RH Z h) S cs a]
  exact tsum_nonneg fun i => by positivity

/-- **Corollary 4.2.d (all or nothing), in terms of RH and with no hypothesis.** -/
theorem all_or_nothing_RH (Z : Spectrum ι) :
    (∀ n, AllOrNothing.bad Z n ⊆ AllOrNothing.bad Z (n + 1)) ∧
    (RiemannHypothesis → ∀ n, AllOrNothing.bad Z n = ∅) ∧
    (¬ RiemannHypothesis → ∀ S > 0, ∃ n, S ∈ AllOrNothing.bad Z n) ∧
    IsLUB (insert 0 (AllOrNothing.bad Z 1)) (LambdaR Z.γ) := by
  obtain ⟨hmono, hpure, hnot, hlub⟩ := AllOrNothing.all_or_nothing Z
  refine ⟨hmono, fun h => hpure (pure_of_RH Z h), fun h S hS => hnot (fun hp => h (RH_of_pure Z hp)) S hS, ?_⟩
  obtain ⟨S, hS, hk⟩ := AdmissibleWidth.exists_admissible_width Z
  exact hlub ⟨S, hS, hk⟩


end Topimatic.EmergencePositivity
