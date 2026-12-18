/- Second Hand (cycle C, reception) and the return; edge served: A10 (soundness of a checked reading), with T15 for the panels of Alicia's Hand; part of the convergence of the boxes for the public prover.
Principal attachment: A10; location: Proof.
Used by the 33 anchors: none. -/
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_56_ExactPanel
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_52_ContinuousPoly

/-! # The exact twin of a panel depends continuously on the centre

The coefficients of `panelExact` are continuous functions of the centre `c` (`panelExact_cont`).
Hence, on the contour, which is compact, they are bounded uniformly (`PCont.bounded`): this is
what lets the number of panels be chosen once for the whole contour.

No `sorry`, no `axiom`. -/

namespace Topimatic.PublicProver
open BoxCheck

theorem PCont.const (p : List ℂ) : PCont (fun _ => p) :=
  ⟨p.map fun a _ => a, fun _ => by simp [List.map_map, Function.comp_def],
    fun f hf => by
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hf
      exact continuous_const⟩

private theorem pderiv_aux : ∀ (fs : List (ℂ → ℂ)), (∀ f ∈ fs, Continuous f) →
    PCont (fun c => pderiv (fs.map (· c)))
  | [], _ => PCont.nil.congr fun c => by simp [pderiv]
  | a :: fs, hf => by
    have hfs : ∀ f ∈ fs, Continuous f := fun f m => hf f (List.mem_cons_of_mem _ m)
    exact ((pcont_map fs hfs).padd (PCont.cons (continuous_const : Continuous fun _ : ℂ => (0 : ℂ)) (pderiv_aux fs hfs))).congr
      fun c => by simp [pderiv]

theorem PCont.pderivFn {A : ℂ → List ℂ} (hA : PCont A) : PCont (fun c => pderiv (A c)) := by
  obtain ⟨fs, eA, hf⟩ := hA
  exact (pderiv_aux fs hf).congr fun c => by rw [eA c]

theorem PCont.derivExactFn (ℓ : ℝ) {A : ℂ → List ℂ} (hA : PCont A) :
    ∀ k, PCont (fun c => derivExact ℓ k (A c))
  | 0 => hA.congr fun _ => rfl
  | k + 1 => by
    have ih := PCont.derivExactFn ℓ hA k
    exact (ih.pderivFn.padd (ih.pscale continuous_const)).congr fun _ => rfl

theorem continuous_list_sum' {α : Type*} (l : List α) (f : α → ℂ → ℂ)
    (h : ∀ a ∈ l, Continuous (f a)) : Continuous fun c => (l.map fun a => f a c).sum := by
  induction l with
  | nil => simpa using continuous_const
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h a List.mem_cons_self).add (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem continuous_npow_neg {n : ℕ} (hn : 1 ≤ n) : Continuous fun c : ℂ => (n : ℂ) ^ (-c) :=
  continuous_neg.const_cpow (Or.inl (by exact_mod_cast (show n ≠ 0 by omega)))

theorem PCont.ucoefFn {bs : List ℕ} (hbs : ∀ n ∈ bs, 1 ≤ n) (i K : ℕ) :
    PCont (fun c => Ucoef (bs.map fun n : ℕ => ((n : ℂ) ^ (-c), Real.log n)) i K) := by
  refine ⟨(List.range K).map fun j c =>
      ((bs.map fun n : ℕ => ((n : ℂ) ^ (-c), Real.log n)).map fun p =>
        (p.2 : ℂ) ^ i * p.1 * (-(p.2 : ℂ)) ^ j / j.factorial).sum,
    fun c => by simp [BoxCheck.Ucoef, List.map_map, Function.comp_def], fun f hf => ?_⟩
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hf
  have e : (fun c : ℂ => ((bs.map fun n : ℕ => ((n : ℂ) ^ (-c), Real.log n)).map fun p =>
      (p.2 : ℂ) ^ i * p.1 * (-(p.2 : ℂ)) ^ j / j.factorial).sum) =
      fun c => (bs.map fun n => (fun (n : ℕ) (c : ℂ) => ((Real.log n : ℝ) : ℂ) ^ i *
        (n : ℂ) ^ (-c) * (-((Real.log n : ℝ) : ℂ)) ^ j / j.factorial) n c).sum := by
    funext c
    simp [List.map_map, Function.comp_def]
  rw [e]
  refine continuous_list_sum' bs _ fun n hn => ?_
  exact ((continuous_const.mul (continuous_npow_neg (hbs n hn))).mul continuous_const).div_const _

theorem PCont.headApproxFn {bs : List ℕ} (hbs : ∀ n ∈ bs, 1 ≤ n) (K k : ℕ) :
    PCont (fun c => headApprox c (bs.map fun n : ℕ => ((n : ℂ) ^ (-c), Real.log n)) K k) := by
  have s : PCont (fun c : ℂ => [c - 1, 1]) :=
    PCont.cons (continuous_id.sub continuous_const) (PCont.cons continuous_const PCont.nil)
  rcases k with _ | _ | k
  · exact (s.pmul (PCont.ucoefFn hbs 0 K)).congr fun _ => rfl
  · exact ((PCont.ucoefFn hbs 0 K).padd ((s.pmul (PCont.ucoefFn hbs 1 K)).pscale continuous_const)).congr
      fun _ => rfl
  · exact (((PCont.ucoefFn hbs 1 K).pscale continuous_const).padd (s.pmul (PCont.ucoefFn hbs 2 K))).congr
      fun _ => rfl

theorem PCont.linFFn (w : ℂ) (i : ℕ) : PCont (fun c => linF c w i) :=
  PCont.cons (((continuous_id.add continuous_const).neg).mul continuous_const)
    (PCont.cons continuous_const PCont.nil)

theorem PCont.hornerRFn (w : ℂ) (σ : ℕ → ℂ) : ∀ n j : ℕ, PCont (fun c => hornerR c w σ j n)
  | 0, _ => PCont.nil.congr fun _ => rfl
  | n + 1, j => ((PCont.const [σ j]).padd ((PCont.linFFn w j).pmul (PCont.hornerRFn w σ n (j + 1)))).congr
      fun _ => rfl

theorem PCont.qNHornerFn (m N : ℕ) : PCont (fun c => qNHorner m N c) := by
  have first : PCont (fun c : ℂ => [(N : ℂ) - 1 / 2 + c / 2, 1 / 2]) :=
    PCont.cons (continuous_const.add (continuous_id.div_const _)) (PCont.cons continuous_const PCont.nil)
  have s : PCont (fun c : ℂ => [c - 1, 1]) :=
    PCont.cons (continuous_id.sub continuous_const) (PCont.cons continuous_const PCont.nil)
  exact (first.padd (s.pmul ((PCont.linFFn (wN N) 0).pmul (PCont.hornerRFn (wN N) scalJ (m - 1) 1)))).congr
    fun _ => rfl

/-- **The exact twin of a panel is continuous in the centre.** -/
theorem panelExact_cont {bs : List ℕ} (hbs : ∀ n ∈ bs, 1 ≤ n) (m N k K : ℕ) (hN : 1 ≤ N) :
    PCont (fun c => panelExact bs m N k K c) :=
  ((PCont.headApproxFn hbs K k).padd
    (((PCont.qNHornerFn m N).derivExactFn (Real.log N) k).pmul
      ((PCont.const (eTerms (-(Real.log N : ℂ)) 0 K)).pscale (continuous_npow_neg hN)))).congr
    fun _ => rfl


end Topimatic.PublicProver
