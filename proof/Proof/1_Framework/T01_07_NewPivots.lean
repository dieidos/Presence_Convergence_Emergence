/- Principal attachment: T1; location: Proof.
Used by the 33 anchors: T1. -/
import Proof.«9_Conclusion».A15_01_Certificates
import Proof.«1_Framework».T01_04_UnboundedZeros
import Proof.«4_Entry_before_P».«42_Density_and_rigidity».T03_01_OneWidthDensity

/-!
# T12, the closure clause by added terms (Lemma 7.2.c)

At one width `S > 0`: the Riemann hypothesis holds iff, for every finite sequence of distinct
centres, every new pivot of the Weil form is positive. The new pivot of the term `k` is the pivot met
when it is eliminated after the terms `0, …, k − 1`.

* `qf_Bw`: the form on the first `n` terms is `quad (Wm Z S c)`.
* `rh_iff_new_pivots`: the equivalence.

Ingredients: `pd_iff_pivots` (BandAlign), `quad_Wm`, `quad_Gam` (RigidityFull),
`Gam_posDef_free` (ZeroHeights, no named hypothesis), `pure_of_RH`, and Corollary D′
(`rh_of_translates_density`). No `sorry`, no `axiom`.
-/

noncomputable section

open Complex Finset Matrix
open Topimatic Topimatic.RigidityFull Topimatic.BandSchur Topimatic.BandAlign

namespace Topimatic.NewPivots

variable {ι : Type*}

/-- The Weil form on terms indexed by `ℕ`, centres `c`. -/
def Bw (Z : Spectrum ι) (S : ℝ) (c : ℕ → ℝ) (i j : ℕ) : ℝ :=
  ∑' i', (g S (Z.γ i' - c i) * g S (Z.γ i' - c j)).re

lemma Bw_symm (Z : Spectrum ι) (S : ℝ) (c : ℕ → ℝ) (i j : ℕ) : Bw Z S c i j = Bw Z S c j i := by
  unfold Bw
  exact tsum_congr fun i' => by rw [mul_comm]

/-- The form on the first `n` terms is the quadratic form of `Wm`. -/
lemma qf_Bw (Z : Spectrum ι) (S : ℝ) (c : ℕ → ℝ) (n : ℕ) (x : ℕ → ℝ) :
    qf (range n) (Bw Z S c) x
      = quad (Wm Z S (fun k : Fin n => c k)) (fun k : Fin n => x k) := by
  unfold qf quad
  simp only [dotProduct, mulVec, Finset.mul_sum]
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Wm, Matrix.of_apply, Bw]
  ring

/-- On the line, a real combination takes real values: its square has the real part of its norm. -/
lemma sq_re_eq_norm_sq (w : ℂ) (hw : (starRingEnd ℂ) w = w) : (w ^ 2).re = ‖w‖ ^ 2 := by
  have him : w.im = 0 := Complex.conj_eq_iff_im.mp hw
  rw [Complex.sq_norm, Complex.normSq_apply, sq, Complex.mul_re, him]
  ring

/-- Under purity, the form is the squared norm. -/
lemma quad_Wm_eq_Gam (Z : Spectrum ι) (hP : Pure Z.γ) (S : ℝ) (hS : 0 < S) {n : Type*} [Fintype n]
    [DecidableEq n] (c v : n → ℝ) : quad (Wm Z S c) v = quad (Gam Z S c) v := by
  rw [quad_Wm Z S hS, quad_Gam Z S hS, Q]
  refine tsum_congr fun i => ?_
  apply sq_re_eq_norm_sq
  have hγ : (starRingEnd ℂ) (Z.γ i) = Z.γ i := Complex.conj_eq_iff_im.mpr (hP i)
  rw [← Gv_conj, hγ]

/-- **The closure clause by added terms (Lemma 7.2.c).** At one width `S > 0`, the Riemann hypothesis
holds iff, for every `n` and every centres `c` distinct on the first `n` terms, every pivot met along
the elimination of the terms `0, 1, …, n − 1` (each new term eliminated after the previous ones)
is positive. -/
theorem rh_iff_new_pivots (Z : Spectrum ι) (S : ℝ) (hS : 0 < S) :
    RiemannHypothesis ↔
      ∀ (n : ℕ) (c : ℕ → ℝ), Set.InjOn c (Set.Iio n) → PivotsPos (Bw Z S c) (List.range n) := by
  constructor
  · intro hRH n c hc
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [PivotsPos]
    refine (pd_iff_pivots n hn (Bw Z S c) (Bw_symm Z S c) (List.range n) (List.nodup_range)
      (List.toFinset_range n)).mp fun x ⟨i, hi, hx⟩ => ?_
    have hP := pure_of_RH Z hRH
    have hinj : Function.Injective (fun k : Fin n => c k) := fun a b h =>
      Fin.ext (hc (Set.mem_Iio.mpr a.2) (Set.mem_Iio.mpr b.2) h)
    have hv : (fun k : Fin n => x k) ≠ 0 := by
      intro h0
      have := congr_fun h0 ⟨i, Finset.mem_range.mp hi⟩
      exact hx this
    rw [qf_Bw, quad_Wm_eq_Gam Z hP S hS]
    have hpd := ZeroHeights.Gam_posDef_free Z S hS (fun k : Fin n => c k) hinj
    have := hpd.dotProduct_mulVec_pos hv
    simpa [quad, star_trivial] using this
  · intro h
    apply rh_of_translates_density Z S hS
    intro cs a
    set n := cs.card with hn
    set e := cs.equivFin with he
    set c : ℕ → ℝ := fun i => if hi : i < n then ((e.symm ⟨i, hi⟩ : cs) : ℝ) else 0 with hcdef
    set x : ℕ → ℝ := fun i => if hi : i < n then a ((e.symm ⟨i, hi⟩ : cs) : ℝ) else 0 with hxdef
    have hcinj : Set.InjOn c (Set.Iio n) := by
      intro i hi j hj hij
      have hi' : i < n := hi
      have hj' : j < n := hj
      simp only [hcdef, dif_pos hi', dif_pos hj'] at hij
      have := e.symm.injective (Subtype.ext hij)
      exact congrArg Fin.val this
    have htr : ∀ z, transl S cs a z = Gv S (fun k : Fin n => c k) (fun k : Fin n => x k) z := by
      intro z
      unfold transl Gv
      rw [← Finset.sum_coe_sort cs (fun c' => (a c' : ℂ) * g S (z - c'))]
      rw [← e.symm.sum_comp]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk : (k : ℕ) < n := k.2
      simp only [hcdef, hxdef, dif_pos hk, Fin.eta]
    have hQ : Q Z.γ (transl S cs a) = qf (range n) (Bw Z S c) x := by
      rw [qf_Bw, quad_Wm Z S hS]
      exact tsum_congr fun i => by rw [htr]
    rw [hQ]
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · rw [h0]; simp [qf]
    · have hpd := (pd_iff_pivots n hpos (Bw Z S c) (Bw_symm Z S c) (List.range n)
        (List.nodup_range) (List.toFinset_range n)).mpr (h n c hcinj)
      by_cases hx : ∃ i ∈ range n, x i ≠ 0
      · exact (hpd x hx).le
      · push Not at hx
        have : qf (range n) (Bw Z S c) x = 0 := by
          unfold qf
          refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j _ => ?_
          rw [hx i hi]; ring
        rw [this]

end Topimatic.NewPivots

