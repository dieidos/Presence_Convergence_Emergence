/- Second Hand (cycle C, reception) and the return; edge served: A10 (soundness of a checked reading), with T15 for the panels of Alicia's Hand; part of the convergence of the boxes for the public prover.
Principal attachment: A10; location: Proof.
Used by the 33 anchors: none. -/
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_58_PanelErrBound
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_57_ExactCont
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_36_BoxSoundnessAssembly

/-! # The part of a box that shrinks with the panels, uniformly on the contour

The width of a produced box, read over `2^P`, has an upper limit made of the remainder of
Euler–Maclaurin, which does not depend on the number of panels, and of a part `smallPart d c`
that depends on the centre `c` and on the radius `d` of the panel, and vanishes at `d = 0`. This
file proves:

* `split3_exact`: the three first coefficients and the rest of a ball polynomial hold those of
  its exact twin, read with `getD` and `drop`;
* `smallPart_cont`: `smallPart` is continuous in `(d, c)`;
* `uniform_small`: a function continuous in `(d, c)` that vanishes at `d = 0` is small, for `d`
  small, uniformly on a compact set of centres;
* `smallPart_uniform`: hence one number of panels makes this part as small as wished on the
  whole contour.

No `sorry`, no `axiom`. -/

namespace Topimatic.PublicProver
open BoxCheck Filter Topology

/-! ## The split of the first three coefficients -/

theorem split3_exact {P : ℕ} {A : List CBall} {a : List ℂ} (h : LContains P A a) :
    (split3 A).1.Contains P (a.getD 0 0) ∧ (split3 A).2.1.Contains P (a.getD 1 0) ∧
      (split3 A).2.2.1.Contains P (a.getD 2 0) ∧ LContains P (split3 A).2.2.2 (a.drop 3) := by
  unfold LContains at h
  rcases A with _ | ⟨A0, _ | ⟨A1, _ | ⟨A2, R⟩⟩⟩
  · obtain rfl := List.forall₂_nil_left_iff.mp h
    exact ⟨zeroCB_sound P, zeroCB_sound P, zeroCB_sound P, List.Forall₂.nil⟩
  · obtain ⟨z0, r0, h0, hr0, rfl⟩ := List.forall₂_cons_left_iff.mp h
    obtain rfl := List.forall₂_nil_left_iff.mp hr0
    exact ⟨h0, zeroCB_sound P, zeroCB_sound P, List.Forall₂.nil⟩
  · obtain ⟨z0, r0, h0, hr0, rfl⟩ := List.forall₂_cons_left_iff.mp h
    obtain ⟨z1, r1, h1, hr1, rfl⟩ := List.forall₂_cons_left_iff.mp hr0
    obtain rfl := List.forall₂_nil_left_iff.mp hr1
    exact ⟨h0, h1, zeroCB_sound P, List.Forall₂.nil⟩
  · obtain ⟨z0, r0, h0, hr0, rfl⟩ := List.forall₂_cons_left_iff.mp h
    obtain ⟨z1, r1, h1, hr1, rfl⟩ := List.forall₂_cons_left_iff.mp hr0
    obtain ⟨z2, r2, h2, hr2, rfl⟩ := List.forall₂_cons_left_iff.mp hr1
    exact ⟨h0, h1, h2, hr2⟩

/-! ## Continuity -/

theorem continuous_absSum : Continuous absSum :=
  (continuous_abs.comp Complex.continuous_re).add (continuous_abs.comp Complex.continuous_im)

theorem continuous_hornerReal {X : Type*} [TopologicalSpace X] {d : X → ℝ} (hd : Continuous d) :
    ∀ (fs : List (X → ℝ)), (∀ f ∈ fs, Continuous f) →
      Continuous fun x => hornerReal (d x) (fs.map (· x))
  | [], _ => by simpa [hornerReal] using continuous_const
  | f :: fs, hf => by
    simp only [List.map_cons, hornerReal]
    exact (hf f List.mem_cons_self).add
      (hd.mul (continuous_hornerReal hd fs fun g hg => hf g (List.mem_cons_of_mem _ hg)))

/-- The absolute sums of the coefficients of a continuous family, as continuous functions of
`(d, c)`. -/
theorem PCont.hornerReal_cont {F : ℂ → List ℂ} (hF : PCont F) :
    Continuous fun p : ℝ × ℂ => hornerReal p.1 ((F p.2).map absSum) := by
  obtain ⟨fs, eF, hf⟩ := hF
  have e : (fun p : ℝ × ℂ => hornerReal p.1 ((F p.2).map absSum)) =
      fun p => hornerReal p.1 ((fs.map fun f (q : ℝ × ℂ) => absSum (f q.2)).map (· p)) := by
    funext p
    simp [eF p.2, List.map_map, Function.comp_def]
  rw [e]
  exact continuous_hornerReal continuous_fst _ fun g hg => by
    obtain ⟨f, hfm, rfl⟩ := List.mem_map.mp hg
    exact continuous_absSum.comp ((hf f hfm).comp continuous_snd)

theorem PCont.getD_cont {F : ℂ → List ℂ} (hF : PCont F) (j : ℕ) :
    Continuous fun c => (F c).getD j 0 := by
  obtain ⟨fs, eF, hf⟩ := hF
  have e : (fun c => (F c).getD j 0) = fs.getD j (fun _ => 0) := by
    funext c
    rw [eF c]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases fs[j]? <;> rfl
  rw [e]
  rcases h : fs[j]? with _ | f
  · simp [List.getD_eq_getElem?_getD, h]; exact continuous_const
  · simp only [List.getD_eq_getElem?_getD, h, Option.getD_some]
    exact hf f (List.mem_of_getElem? h)

theorem PCont.drop {F : ℂ → List ℂ} (hF : PCont F) (j : ℕ) : PCont fun c => (F c).drop j := by
  obtain ⟨fs, eF, hf⟩ := hF
  exact ⟨fs.drop j, fun c => by simp only [eF c, List.map_drop], fun f hf' => hf f (List.mem_of_mem_drop hf')⟩

theorem PCont.headQv (ℓ : ℝ) (k : ℕ) : PCont fun c => headQv c ℓ k := by
  rcases k with _ | _ | k
  · exact (PCont.cons (continuous_id.sub continuous_const)
      (PCont.cons continuous_const PCont.nil)).congr fun _ => rfl
  · exact (PCont.cons (continuous_const.sub (continuous_const.mul (continuous_id.sub continuous_const)))
      (PCont.cons continuous_const PCont.nil)).congr fun _ => rfl
  · exact (PCont.cons (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const)))
      (PCont.cons continuous_const PCont.nil)).congr fun _ => rfl

theorem continuous_termReal1 {f g : ℝ × ℂ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (lu : ℝ) : Continuous fun p => termReal 1 (f p) (g p) p.1 lu := by
  unfold termReal
  exact ((hf.mul hg).mul ((continuous_fst.mul continuous_const).pow 1)).mul continuous_const

theorem headErrReal_cont {bs : List ℕ} (hbs : ∀ n ∈ bs, 1 ≤ n) (k : ℕ) :
    Continuous fun p : ℝ × ℂ => headErrReal p.2 1 k p.1 bs := by
  unfold headErrReal
  have : ∀ (bs : List ℕ), (∀ n ∈ bs, 1 ≤ n) → Continuous fun p : ℝ × ℂ =>
      (bs.map fun b => termReal 1 (headQReal p.2 k p.1 b) (absSum ((b : ℂ) ^ (-p.2))) p.1
        (Real.log b)).sum := by
    intro bs
    induction bs with
    | nil => intro _; simpa using continuous_const
    | cons b bs ih =>
      intro hb
      simp only [List.map_cons, List.sum_cons]
      refine Continuous.add ?_ (ih fun n hn => hb n (List.mem_cons_of_mem _ hn))
      refine continuous_termReal1 ?_ ?_ _
      · exact (PCont.headQv (Real.log b) k).hornerReal_cont
      · exact continuous_absSum.comp ((continuous_npow_neg (hb b List.mem_cons_self)).comp
          continuous_snd)
  exact this bs hbs

theorem nTermErrReal_cont (m N k : ℕ) (hN : 1 ≤ N) :
    Continuous fun p : ℝ × ℂ => nTermErrReal p.2 m N k 1 p.1 := by
  unfold nTermErrReal
  refine continuous_termReal1 ?_ ?_ _
  · exact ((PCont.qNHornerFn m N).derivExactFn (Real.log N) k).hornerReal_cont
  · exact continuous_absSum.comp ((continuous_npow_neg hN).comp continuous_snd)

/-- The part of the width of a box that shrinks with the panels: the linear and quadratic parts
of the image of the panel, the tail of degree `≥ 3` and the error of the approximant. -/
noncomputable def smallPart (bs : List ℕ) (m N k : ℕ) (d : ℝ) (c : ℂ) : ℝ :=
  2 * (absSum ((panelExact bs m N k 1 c).getD 1 0) * (2 * d) +
      2 * absSum ((panelExact bs m N k 1 c).getD 2 0) * (2 * d) ^ 2) +
    2 * (d ^ 3 * hornerReal d (((panelExact bs m N k 1 c).drop 3).map absSum) +
      panelErrReal c bs m N k 1 d)

theorem smallPart_cont {bs : List ℕ} (hbs : ∀ n ∈ bs, 1 ≤ n) (m N k : ℕ) (hN : 1 ≤ N) :
    Continuous fun p : ℝ × ℂ => smallPart bs m N k p.1 p.2 := by
  have P := panelExact_cont hbs m N k 1 hN
  unfold smallPart panelErrReal
  have g1 := continuous_absSum.comp ((P.getD_cont 1).comp (continuous_snd : Continuous fun p : ℝ × ℂ => p.2))
  have g2 := continuous_absSum.comp ((P.getD_cont 2).comp (continuous_snd : Continuous fun p : ℝ × ℂ => p.2))
  have hr := (P.drop 3).hornerReal_cont
  have hd : Continuous fun p : ℝ × ℂ => (2 : ℝ) * p.1 := continuous_const.mul continuous_fst
  have hd3 : Continuous fun p : ℝ × ℂ => p.1 ^ 3 := continuous_fst.pow 3
  have a1 : Continuous fun p : ℝ × ℂ =>
      absSum ((panelExact bs m N k 1 p.2).getD 1 0) * (2 * p.1) := g1.mul hd
  have a2 : Continuous fun p : ℝ × ℂ =>
      2 * absSum ((panelExact bs m N k 1 p.2).getD 2 0) * (2 * p.1) ^ 2 :=
    (continuous_const.mul g2).mul (hd.pow 2)
  have a3 : Continuous fun p : ℝ × ℂ =>
      p.1 ^ 3 * hornerReal p.1 (((panelExact bs m N k 1 p.2).drop 3).map absSum) := hd3.mul hr
  have a4 := (headErrReal_cont hbs k).add (nTermErrReal_cont m N k hN)
  exact ((a1.add a2).const_smul (2 : ℝ)).add ((a3.add a4).const_smul (2 : ℝ))

theorem smallPart_zero (bs : List ℕ) (m N k : ℕ) (c : ℂ) : smallPart bs m N k 0 c = 0 := by
  unfold smallPart panelErrReal headErrReal nTermErrReal termReal
  simp

/-! ## Uniformly small on a compact set -/

/-- **A function continuous in `(d, c)` and zero at `d = 0` is uniformly small for small `d`.** -/
theorem uniform_small {K : Set ℂ} (hK : IsCompact K) {f : ℝ → ℂ → ℝ}
    (hf : Continuous fun p : ℝ × ℂ => f p.1 p.2) (h0 : ∀ c ∈ K, f 0 c = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ d, 0 ≤ d → d ≤ d₀ → ∀ c ∈ K, f d c ≤ ε := by
  have hP : ∀ c ∈ K, ∀ᶠ z : ℝ × ℂ in 𝓝 ((0 : ℝ), c), f z.1 z.2 < ε := by
    intro c hc
    have := (hf.tendsto ((0 : ℝ), c)).eventually (gt_mem_nhds (show f 0 c < ε by rw [h0 c hc]; exact hε))
    exact this
  have ev := hK.eventually_forall_of_forall_eventually (P := fun d c => f d c < ε) hP
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp ev
  refine ⟨δ / 2, half_pos hδ, fun d hd0 hd c hc => (hball ?_ c hc).le⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hd0]
  linarith

/-- **One radius of panels makes the shrinking part small on the whole contour.** -/
theorem smallPart_uniform {K : Set ℂ} (hK : IsCompact K) {bs : List ℕ} (hbs : ∀ n ∈ bs, 1 ≤ n)
    (m N k : ℕ) (hN : 1 ≤ N) {ε : ℝ} (hε : 0 < ε) :
    ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ d, 0 ≤ d → d ≤ d₀ → ∀ c ∈ K, smallPart bs m N k d c ≤ ε :=
  uniform_small hK (smallPart_cont hbs m N k hN) (fun c _ => smallPart_zero bs m N k c) hε


end Topimatic.PublicProver
