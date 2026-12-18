/- Principal attachment: T3; location: Proof.
Used by the 33 anchors: none; support of T3, imported by its link T03_04_Link (not a proved step of the path). -/
import Proof.«4_Entry_before_P».«42_Density_and_rigidity».T03_02_Density
import Proof.«1_Framework».T01_04_UnboundedZeros
import Proof.«9_Conclusion».A08_02_Signature
import Proof.«5_The_P_cycle».«53_Returning_readings».T07_01_PrimeZeroIdentity
import Proof.«1_Framework».T01_10_Equivalences

/-!
# The Weil form on translates of one width is non-degenerate

No `sorry`, no `axiom`, no hypothesis on the zeros.

* `weilBil Z G H = (Q(G + H) − Q(G − H))/4`, the polarised Weil form; on combinations of translates
  it is `Re Σ_i G(γ_i) H(γ_i)` (`weilBil_eq_tsum`).
* `weil_form_nondegenerate`: if `weilBil Z G H = 0` for every combination `H` of width `S`, then every
  coefficient of `G` is `0`. Proof: `y = conj ∘ ΦG` lies in `Fix J` and is square-summable, hence is
  approached by `ΦH` (`density_fixJ`); this forces `Σ‖G(γ_i)‖² = 0`, i.e. `vᵀΓv = 0`, and `Γ ≻ 0`
  (`Gam_posDef_free`) gives `v = 0`.
* `primeBil`, `primeBil_eq_weilBil`, `prime_form_nondegenerate`: the same statement for the form
  computed by the primes (`MirrorPrimes.primeSmoothedDensity`), with the explicit formula proved for every
  spectrum (`HandChain.explicitFormula_all`).
-/

open Complex Topimatic Topimatic.RigidityFull

noncomputable section

namespace Topimatic.NonDegenerate

variable {ι : Type*}

/-- The Weil form, polarised: `B(G, H) = (Q(G + H) − Q(G − H))/4`. -/
def weilBil (Z : Spectrum ι) (G H : ℂ → ℂ) : ℝ := (Q Z.γ (G + H) - Q Z.γ (G - H)) / 4

lemma summable_re_sq_of {x : ι → ℂ} (hx : Summable (fun i => ‖x i‖ ^ 2)) :
    Summable (fun i => ((x i) ^ 2).re) :=
  Summable.of_norm_bounded hx fun i => by
    rw [Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans (by rw [norm_pow])

lemma summable_normsq_add {x y : ι → ℂ} (hx : Summable (fun i => ‖x i‖ ^ 2))
    (hy : Summable (fun i => ‖y i‖ ^ 2)) : Summable (fun i => ‖x i + y i‖ ^ 2) :=
  Summable.of_nonneg_of_le (fun _ => by positivity) (fun i => norm_add_sq_le (x i) (y i))
    ((hx.mul_left 2).add (hy.mul_left 2))

lemma summable_re_mul {x y : ι → ℂ} (hx : Summable (fun i => ‖x i‖ ^ 2))
    (hy : Summable (fun i => ‖y i‖ ^ 2)) : Summable (fun i => (x i * y i).re) := by
  refine Summable.of_norm_bounded ((hx.add hy).div_const 2) fun i => ?_
  rw [Real.norm_eq_abs]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul]
  nlinarith [sq_nonneg (‖x i‖ - ‖y i‖)]

/-- **The form, as a sum over the zeros:** `B(G, H) = Σ_i Re G(γ_i) H(γ_i)`. -/
theorem weilBil_eq_tsum (Z : Spectrum ι) (S : ℝ) (hS : 0 < S) (cs ds : Finset ℝ) (a b : ℝ → ℝ) :
    weilBil Z (transl S cs a) (transl S ds b)
      = ∑' i, (transl S cs a (Z.γ i) * transl S ds b (Z.γ i)).re := by
  set x : ι → ℂ := fun i => transl S cs a (Z.γ i) with hxd
  set y : ι → ℂ := fun i => transl S ds b (Z.γ i) with hyd
  have hx : Summable (fun i => ‖x i‖ ^ 2) := PresenceAlign.summable_normsq Z S hS cs a
  have hy : Summable (fun i => ‖y i‖ ^ 2) := PresenceAlign.summable_normsq Z S hS ds b
  have hy' : Summable (fun i => ‖-y i‖ ^ 2) := by simpa only [norm_neg] using hy
  have h1 := summable_re_sq_of (summable_normsq_add hx hy)
  have h2 := summable_re_sq_of (summable_normsq_add hx hy')
  unfold weilBil Q
  simp only [Pi.add_apply, Pi.sub_apply]
  have e1 : (fun i => ((transl S cs a (Z.γ i) + transl S ds b (Z.γ i)) ^ 2).re)
      = fun i => ((x i + y i) ^ 2).re := rfl
  have e2 : (fun i => ((transl S cs a (Z.γ i) - transl S ds b (Z.γ i)) ^ 2).re)
      = fun i => ((x i + -y i) ^ 2).re := by
    funext i; simp only [hxd, hyd, sub_eq_add_neg]
  rw [e1, e2, ← h1.tsum_sub h2, ← tsum_div_const]
  refine tsum_congr fun i => ?_
  show (((x i + y i) ^ 2).re - ((x i + -y i) ^ 2).re) / 4 = (x i * y i).re
  have : (x i + y i) ^ 2 - (x i + -y i) ^ 2 = 4 * (x i * y i) := by ring
  rw [← Complex.sub_re, this, show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
  ring

lemma transl_eq_Gv (S : ℝ) (cs : Finset ℝ) (a : ℝ → ℝ) (z : ℂ) :
    transl S cs a z = Gv S (fun c : cs => (c : ℝ)) (fun c => a c) z := by
  unfold transl Gv
  exact (Finset.sum_coe_sort cs (fun c => (a c : ℂ) * g S (z - c))).symm

/-- **The Weil form on translates of width `S` is non-degenerate.** If `B(G, H) = 0` for every finite
real combination `H` of translates `g_S(· − d)`, then `G = Σ_{c ∈ cs} a_c g_S(· − c)` has all its
coefficients zero. No hypothesis on the zeros. -/
theorem weil_form_nondegenerate (Z : Spectrum ι) (S : ℝ) (hS : 0 < S) (cs : Finset ℝ) (a : ℝ → ℝ)
    (h : ∀ (ds : Finset ℝ) (b : ℝ → ℝ), weilBil Z (transl S cs a) (transl S ds b) = 0) :
    ∀ c ∈ cs, a c = 0 := by
  set x : ι → ℂ := fun i => transl S cs a (Z.γ i) with hxd
  have hx : Summable (fun i => ‖x i‖ ^ 2) := PresenceAlign.summable_normsq Z S hS cs a
  set N := ∑' i, ‖x i‖ ^ 2 with hN
  have hN0 : 0 ≤ N := tsum_nonneg fun _ => by positivity
  -- `y = conj ∘ ΦG` is in `Fix J` and square-summable
  set y : ι → ℂ := fun i => (starRingEnd ℂ) (x i) with hyd
  have hfx := fixLike_comb Z S cs a
  have hfix : FixLike Z y := by
    refine ⟨fun i j hij => ?_, fun i j hij => ?_⟩
    · exact congrArg (starRingEnd ℂ) (hfx.same i j hij)
    · exact congrArg (starRingEnd ℂ) (hfx.cj i j hij)
  have hys : Summable (fun i => ‖y i‖ ^ 2) := by
    simpa only [hyd, Complex.norm_conj] using hx
  have hA := density_fixJ Z S hS y hfix hys
  -- `N < ε` for every `ε > 0`
  have hlt : ∀ ε > 0, N < ε := by
    intro ε hε
    obtain ⟨H, ⟨ds, b, rfl⟩, hs, hl⟩ := hA ε hε
    set hv : ι → ℂ := fun i => transl S ds b (Z.γ i) with hvd
    have hhs : Summable (fun i => ‖hv i‖ ^ 2) := PresenceAlign.summable_normsq Z S hS ds b
    have h0 := h ds b
    rw [weilBil_eq_tsum Z S hS] at h0
    have hpt : ∀ i, ‖x i‖ ^ 2 / 2 - ‖hv i - y i‖ ^ 2 / 2 ≤ (x i * hv i).re := by
      intro i
      simp only [hyd]
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply,
        Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im]
      nlinarith [sq_nonneg (hv i).re, sq_nonneg (hv i).im]
    have hsl : Summable (fun i => ‖x i‖ ^ 2 / 2 - ‖hv i - y i‖ ^ 2 / 2) :=
      (hx.div_const 2).sub (hs.div_const 2)
    have hle := hsl.tsum_le_tsum hpt (summable_re_mul hx hhs)
    rw [(hx.div_const 2).tsum_sub (hs.div_const 2), tsum_div_const, tsum_div_const] at hle
    have h0' : ∑' i, (x i * hv i).re = 0 := h0
    rw [h0'] at hle
    linarith
  have hNz : N = 0 := le_antisymm (le_of_forall_pos_lt_add fun ε hε => by simpa using hlt ε hε) hN0
  -- `vᵀΓv = N = 0`, and `Γ ≻ 0`
  intro c hc
  by_contra hac
  set v : cs → ℝ := fun c => a c with hvdef
  have hv0 : v ≠ 0 := fun e => hac (by simpa [hvdef] using congrFun e ⟨c, hc⟩)
  have hP := ZeroHeights.Gam_posDef_free Z S hS (fun c : cs => (c : ℝ)) Subtype.val_injective
  have hpos := hP.dotProduct_mulVec_pos hv0
  have hq : quad (Gam Z S (fun c : cs => (c : ℝ))) v
      = dotProduct (star v) ((Gam Z S (fun c : cs => (c : ℝ))).mulVec v) := by
    simp [quad, star_trivial]
  rw [← hq, quad_Gam Z S hS] at hpos
  have : ∑' i, ‖Gv S (fun c : cs => (c : ℝ)) v (Z.γ i)‖ ^ 2 = N := by
    simp only [hN, hxd, transl_eq_Gv, hvdef]
  linarith

/-! ## The form computed by the primes -/

/-- The coefficients of `G + H` on `cs ∪ ds`. -/
def addCoef (cs ds : Finset ℝ) (a b : ℝ → ℝ) (c : ℝ) : ℝ :=
  (if c ∈ cs then a c else 0) + (if c ∈ ds then b c else 0)

/-- The coefficients of `G − H` on `cs ∪ ds`. -/
def subCoef (cs ds : Finset ℝ) (a b : ℝ → ℝ) (c : ℝ) : ℝ :=
  (if c ∈ cs then a c else 0) - (if c ∈ ds then b c else 0)

lemma transl_union_left (S : ℝ) (cs ds : Finset ℝ) (a : ℝ → ℝ) (z : ℂ) :
    transl S cs a z = ∑ c ∈ cs ∪ ds, ((if c ∈ cs then a c else 0 : ℝ) : ℂ) * g S (z - c) :=
  Finset.sum_subset_zero_on_sdiff Finset.subset_union_left
    (fun c hc => by simp [(Finset.mem_sdiff.mp hc).2])
    (fun c hc => by simp [hc])

lemma transl_union_right (S : ℝ) (cs ds : Finset ℝ) (b : ℝ → ℝ) (z : ℂ) :
    transl S ds b z = ∑ c ∈ cs ∪ ds, ((if c ∈ ds then b c else 0 : ℝ) : ℂ) * g S (z - c) :=
  Finset.sum_subset_zero_on_sdiff Finset.subset_union_right
    (fun c hc => by simp [(Finset.mem_sdiff.mp hc).2])
    (fun c hc => by simp [hc])

lemma transl_addCoef (S : ℝ) (cs ds : Finset ℝ) (a b : ℝ → ℝ) :
    transl S (cs ∪ ds) (addCoef cs ds a b) = transl S cs a + transl S ds b := by
  funext z
  rw [Pi.add_apply, transl_union_left S cs ds a z, transl_union_right S cs ds b z,
    ← Finset.sum_add_distrib]
  unfold transl addCoef
  refine Finset.sum_congr rfl fun c _ => ?_
  push_cast
  ring

lemma transl_subCoef (S : ℝ) (cs ds : Finset ℝ) (a b : ℝ → ℝ) :
    transl S (cs ∪ ds) (subCoef cs ds a b) = transl S cs a - transl S ds b := by
  funext z
  rw [Pi.sub_apply, transl_union_left S cs ds a z, transl_union_right S cs ds b z,
    ← Finset.sum_sub_distrib]
  unfold transl subCoef
  refine Finset.sum_congr rfl fun c _ => ?_
  push_cast
  ring

/-- The polarised form computed by the poles, the archimedean place and the primes alone. -/
def primeBil (S : ℝ) (cs : Finset ℝ) (a : ℝ → ℝ) (ds : Finset ℝ) (b : ℝ → ℝ) : ℝ :=
  (MirrorPrimes.primeSmoothedDensity S (cs ∪ ds) (addCoef cs ds a b)
    - MirrorPrimes.primeSmoothedDensity S (cs ∪ ds) (subCoef cs ds a b)) / 4

/-- **The two sides agree:** the form computed by the primes is the Weil form on the zeros. -/
theorem primeBil_eq_weilBil (Z : Spectrum ι) (S : ℝ) (hS : 0 < S) (cs ds : Finset ℝ) (a b : ℝ → ℝ) :
    primeBil S cs a ds b = weilBil Z (transl S cs a) (transl S ds b) := by
  have hEF := HandChain.explicitFormula_all Z
  have hQ : ∀ (es : Finset ℝ) (e : ℝ → ℝ),
      Q Z.γ (transl S es e) = MirrorPrimes.primeSmoothedDensity S es e :=
    fun es e => PresenceAlign.smoothedDensity_by_primes_transl Z hEF S hS es e
  unfold primeBil weilBil
  rw [← hQ, ← hQ, transl_addCoef, transl_subCoef]

/-- **The form computed by the primes is non-degenerate.** If `primeBil S cs a ds b = 0` for every
combination `(ds, b)`, then every coefficient `a_c`, `c ∈ cs`, is zero. -/
theorem prime_form_nondegenerate (S : ℝ) (hS : 0 < S) (cs : Finset ℝ) (a : ℝ → ℝ)
    (h : ∀ (ds : Finset ℝ) (b : ℝ → ℝ), primeBil S cs a ds b = 0) :
    ∀ c ∈ cs, a c = 0 :=
  weil_form_nondegenerate ZetaSpectrum.spectrum S hS cs a fun ds b => by
    rw [← primeBil_eq_weilBil ZetaSpectrum.spectrum S hS]
    exact h ds b

end Topimatic.NonDegenerate

