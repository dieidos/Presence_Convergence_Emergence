/- Second Hand (cycle C, reception) and the return; edge served: A10 (soundness of a checked reading), with T15 for the panels of Alicia's Hand; part of the convergence of the boxes for the public prover.
Principal attachment: A10; location: Proof.
Used by the 33 anchors: none. -/
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_54_ErrorBounds
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_49_RoundingHeads

/-! # Upper limit of the error of the grouped heads

`headErr_ub`: the error numerator `headErr` of the grouped heads of a panel has upper limit the
real sum, over the bases `b` of the heads, of the Taylor tail of `headQ(c+v)·b^(-(c+v))` on a
disc of radius `d`.

No `sorry`, no `axiom`. -/

namespace Topimatic.PublicProver
open BoxCheck Filter

variable {ι : Type*} {l : Filter ι} {prec : ι → ℕ}

/-- The real Taylor tail of one term. -/
noncomputable def termReal (K : ℕ) (qu zu d lu : ℝ) : ℝ :=
  qu * zu * (d * lu) ^ K * ((K + 1 : ℝ) / (K.factorial * K))

/-- The polynomial factor of the head of base `b`, on a disc of radius `d`. -/
noncomputable def headQReal (c : ℂ) (k : ℕ) (d : ℝ) (b : ℕ) : ℝ :=
  hornerReal d ((headQv c (Real.log b) k).map absSum)

/-- The real error of the grouped heads, on a disc of radius `d`. -/
noncomputable def headErrReal (c : ℂ) (K k : ℕ) (d : ℝ) (bs : List ℕ) : ℝ :=
  (bs.map fun b => termReal K (headQReal c k d b) (absSum ((b : ℂ) ^ (-c))) d (Real.log b)).sum

theorem headQB_ltame (hp : Tendsto prec l atTop) {C : ι → CBall} {L : ι → Ball}
    (hC : CTame l prec C) (hL : Tame l prec L) (k : ℕ) :
    LTame l prec (fun i => headQB (prec i) (C i) (L i) k) := by
  have c1 := hC.add (ctame_one hp).neg
  have two : Tame l prec (fun i => (⟨false, 2 * 2 ^ prec i, 0⟩ : Ball)) := tame_natCast hp 2
  rcases k with _ | _ | k
  · exact (sMinusOneAt_tame hp hC).congr fun _ => rfl
  · exact (LTame.cons ((ctame_one hp).add (c1.scale hp hL).neg)
      (LTame.cons (CTame.ofReal hp hL).neg LTame.nil)).congr fun _ => rfl
  · exact (LTame.cons (((ctame_one hp).scale hp (two.mul hp hL)).neg.add
        (c1.scale hp (hL.mul hp hL)))
      (LTame.cons (CTame.ofReal hp (hL.mul hp hL)) LTame.nil)).congr fun _ => rfl

/-- **The error of the grouped heads.** -/
theorem headErr_ub [l.NeBot] (hp : Tendsto prec l atTop) {K k : ℕ} (hk : k ≤ 2)
    {C : ι → CBall} {c : ℂ} (hC : CTame l prec C) (cC : ∀ᶠ i in l, (C i).Contains (prec i) c)
    {δ : ι → ℕ} {d : ℝ} (hd : 0 ≤ d) (hδ : UB l prec (fun i => (δ i : ℝ)) d) :
    ∀ {hsF : List (ι → HeadB)} {bs : List ℕ},
      List.Forall₂ (fun h b => HeadTame l prec h ∧ (∀ i, (h i).n = b) ∧
        ∀ᶠ i in l, (h i).Sound (prec i) c K) hsF bs →
      UB l prec (fun i => (headErr (prec i) K (δ i) (C i) k (hsF.map (· i)) : ℝ))
        (headErrReal c K k d bs)
  | [], [], _ => by
    intro η hη
    exact .of_forall fun i => by simp [headErr, headErrReal]; positivity
  | h :: hsF, b :: bs, List.Forall₂.cons ⟨hh, hn, hS⟩ rest => by
    have ih := headErr_ub hp hk hC cC hd hδ rest
    have cL : ∀ᶠ i in l, (h i).L.Contains (prec i) (Real.log b) :=
      hS.mono fun i s => by rw [← hn i]; exact s.2.2.1
    have cZ : ∀ᶠ i in l, (h i).Z.Contains (prec i) ((b : ℂ) ^ (-c)) :=
      hS.mono fun i s => by rw [← hn i]; exact s.2.1
    have hb : 1 ≤ b := by
      obtain ⟨i, s⟩ := hS.exists
      rw [← hn i]; exact s.1
    have hlog : 0 ≤ Real.log b := Real.log_nonneg (by exact_mod_cast hb)
    obtain ⟨fs, eA, pair⟩ := ltame_pair (headQB_ltame hp hC hh.L k)
      ((cC.and cL).mono fun i hc => headQB_sound hc.1 hc.2 k hk)
    have hQ := pabsUB_ub hp hd hδ pair
    have hQ' : UB l prec (fun i => (pabsUB (prec i) (δ i) (headQB (prec i) (C i) (h i).L k) : ℝ))
        (headQReal c k d b) := by
      unfold headQReal
      simpa only [← eA] using hQ
    have hZ := hh.Z.cnormUB_ub cZ
    have hL := hh.L.magRad_ub cL
    rw [abs_of_nonneg hlog] at hL
    have h0 : 0 ≤ headQReal c k d b :=
      hornerReal_nonneg hd fun x hx => by
        obtain ⟨w, _, rfl⟩ := List.mem_map.mp hx
        exact absSum_nonneg w
    have hT := termErr_ub (K := K) hp h0 (absSum_nonneg _) hd hlog hQ' hZ hδ hL
    refine (hT.add ih).mono (.of_forall fun i => ?_) (le_of_eq ?_)
    · simp [headErr]
    · simp [headErrReal, termReal, absSum]


end Topimatic.PublicProver
