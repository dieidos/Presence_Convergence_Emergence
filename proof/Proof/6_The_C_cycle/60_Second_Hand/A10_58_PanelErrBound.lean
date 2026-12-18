/- Second Hand (cycle C, reception) and the return; edge served: A10 (soundness of a checked reading), with T15 for the panels of Alicia's Hand; part of the convergence of the boxes for the public prover.
Principal attachment: A10; location: Proof.
Used by the 33 anchors: none. -/
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_55_HeadErrBound
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_50_RoundingNTerm
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_56_ExactPanel

/-! # Upper limit of the error of a panel

`panelErr_ub`: the error numerator `panelErr` of a panel has upper limit the real error of the
grouped heads plus the real Taylor tail of the `N`-term (`panelErrReal`).

No `sorry`, no `axiom`. -/

namespace Topimatic.PublicProver
open BoxCheck Filter

variable {ι : Type*} {l : Filter ι} {prec : ι → ℕ}

/-- The real Taylor tail of the `N`-term, on a disc of radius `d`. -/
noncomputable def nTermErrReal (c : ℂ) (m N k K : ℕ) (d : ℝ) : ℝ :=
  termReal K (hornerReal d ((derivExact (Real.log N) k (qNHorner m N c)).map absSum))
    (absSum ((N : ℂ) ^ (-c))) d (Real.log N)

/-- The real error of a panel. -/
noncomputable def panelErrReal (c : ℂ) (bs : List ℕ) (m N k K : ℕ) (d : ℝ) : ℝ :=
  headErrReal c K k d bs + nTermErrReal c m N k K d

theorem derivBN_LU (P : ℕ) (t : TermB) : ∀ k, (derivBN P k t).LU = t.LU
  | 0 => rfl
  | k + 1 => derivBN_LU P t k

theorem derivBN_Z (P : ℕ) (t : TermB) : ∀ k, (derivBN P k t).Z = t.Z
  | 0 => rfl
  | k + 1 => derivBN_Z P t k

variable {np M : ι → ℕ}

/-- **The error of the `N`-term.** -/
theorem nTermErr_ub [l.NeBot] (hp : Tendsto prec l atTop) (hpi : PiTame l prec np M)
    (hM : ∀ᶠ i in l, 1 ≤ M i) {K m k N : ℕ} (hN : 1 ≤ N)
    {C : ι → CBall} {c : ℂ} (hC : CTame l prec C) (cC : ∀ᶠ i in l, (C i).Contains (prec i) c)
    {last : ι → BaseData} (hn : ∀ i, (last i).1 = N) (hZ : CTame l prec (fun i => (last i).2.1))
    (hL : Tame l prec (fun i => (last i).2.2)) (hl : ∀ᶠ i in l, (last i).Sound (prec i) c)
    {δ : ι → ℕ} {d : ℝ} (hd : 0 ≤ d) (hδ : UB l prec (fun i => (δ i : ℝ)) d) :
    UB l prec (fun i => ((nTermB (prec i) (np i) (M i) m k (C i) (last i)).err (prec i) K (δ i) : ℝ))
      (nTermErrReal c m N k K d) := by
  have T := nTermB_tame hp hpi hC hn hZ hL m k
  have cL : ∀ᶠ i in l, (last i).2.2.Contains (prec i) (Real.log N) :=
    hl.mono fun i s => by rw [← hn i]; exact s.2.2
  have cZ : ∀ᶠ i in l, (last i).2.1.Contains (prec i) ((N : ℂ) ^ (-c)) :=
    hl.mono fun i s => by rw [← hn i]; exact s.2.1
  have hlog : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have cpoly : ∀ᶠ i in l, LContains (prec i) (nTermB (prec i) (np i) (M i) m k (C i) (last i)).poly
      (derivExact (Real.log N) k (qNHorner m N c)) := by
    filter_upwards [cC, cL, hM] with i h1 h2 h3
    have hq : LContains (prec i) (baseTB (bqNHorner (prec i) (np i) (M i) m (last i).1 (C i))
        (last i)).poly (qNHorner m N c) := by
      rw [hn i]
      exact bqNHorner_sound h3 hN h1
    exact (derivBN_poly_contains (c := c) (by simpa [baseTB] using h2) hq k).1
  obtain ⟨fs, eA, pair⟩ := ltame_pair T.poly cpoly
  have hQ := pabsUB_ub hp hd hδ pair
  have hQ' : UB l prec (fun i => (pabsUB (prec i) (δ i)
      (nTermB (prec i) (np i) (M i) m k (C i) (last i)).poly : ℝ))
      (hornerReal d ((derivExact (Real.log N) k (qNHorner m N c)).map absSum)) := by
    simpa only [← eA] using hQ
  have cZt : ∀ᶠ i in l, (nTermB (prec i) (np i) (M i) m k (C i) (last i)).Z.Contains (prec i)
      ((N : ℂ) ^ (-c)) := cZ.mono fun i h => by simpa [nTermB, derivBN_Z, baseTB] using h
  have hZ' := T.Z.cnormUB_ub cZt
  have hLU : UB l prec (fun i => ((nTermB (prec i) (np i) (M i) m k (C i) (last i)).LU : ℝ))
      (Real.log N) := by
    have := hL.magRad_ub cL
    rw [abs_of_nonneg hlog] at this
    refine this.mono (.of_forall fun i => le_of_eq ?_) le_rfl
    simp [nTermB, derivBN_LU, baseTB]
  have h0 : 0 ≤ hornerReal d ((derivExact (Real.log N) k (qNHorner m N c)).map absSum) :=
    hornerReal_nonneg hd fun x hx => by
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hx
      exact absSum_nonneg w
  have hT := termErr_ub (K := K) hp h0 (absSum_nonneg _) hd hlog hQ' hZ' hδ hLU
  refine hT.mono (.of_forall fun i => le_of_eq ?_) (le_of_eq ?_)
  · simp [TermB.err]
  · simp [nTermErrReal, termReal]

/-- **The error of a panel.** -/
theorem panelErr_ub [l.NeBot] (hp : Tendsto prec l atTop) (hpi : PiTame l prec np M)
    (hM : ∀ᶠ i in l, 1 ≤ M i) {K m k N : ℕ} (hk : k ≤ 2) (hN : 1 ≤ N)
    {C : ι → CBall} {c : ℂ} (hC : CTame l prec C) (cC : ∀ᶠ i in l, (C i).Contains (prec i) c)
    {hsF : List (ι → HeadB)} {bs : List ℕ}
    (hhs : List.Forall₂ (fun h b => HeadTame l prec h ∧ (∀ i, (h i).n = b) ∧
        ∀ᶠ i in l, (h i).Sound (prec i) c K) hsF bs)
    {last : ι → BaseData} (hn : ∀ i, (last i).1 = N) (hZ : CTame l prec (fun i => (last i).2.1))
    (hL : Tame l prec (fun i => (last i).2.2)) (hl : ∀ᶠ i in l, (last i).Sound (prec i) c)
    {δ : ι → ℕ} {d : ℝ} (hd : 0 ≤ d) (hδ : UB l prec (fun i => (δ i : ℝ)) d) :
    UB l prec (fun i => (panelErr (prec i) (np i) K (δ i) (M i) m k (C i) (hsF.map (· i))
      (last i) : ℝ)) (panelErrReal c bs m N k K d) := by
  have a := headErr_ub hp hk hC cC hd hδ hhs
  have b := nTermErr_ub (K := K) (m := m) (k := k) hp hpi hM hN hC cC hn hZ hL hl hd hδ
  refine (a.add b).mono (.of_forall fun i => le_of_eq ?_) le_rfl
  simp [panelErr]


end Topimatic.PublicProver
