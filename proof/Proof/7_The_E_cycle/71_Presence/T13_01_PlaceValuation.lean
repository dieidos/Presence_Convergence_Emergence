/- Principal attachment: T13; location: Proof.
Used by the 33 anchors: A12, AF. -/
import Proof.«9_Conclusion».A08_02_Signature
import Proof.«6_The_C_cycle».«64_Collective_reception».A12_11_ZetaExplicitFormula
import Proof.«1_Framework».T01_05_NormBound
import Proof.«4_Entry_before_P».«42_Density_and_rigidity».T03_01_OneWidthDensity
import Proof.«5_The_P_cycle».«51_Barrier_for_upper_bounds».T04_01_PropositionN

/-!
# The site of places: the smoothed density attached place by place

The wheel site `wheelZariskiSite` is `Spec ℤ` with its Zariski topology. It has no archimedean place,
where the mirror lives (functional equation and conjugation). Here:

* `PlaceSpace := PrimeSpectrum ℤ ⊕ Unit`: the primes `(p)` and one more point `∞`
  (`infty`). The sum topology makes `∞` isolated; this is enough for the smoothed density, not an
  Arakelov topology.
* `placeZariskiSite`: the Grothendieck topology of open covers on `PlaceSpace`.
* `smoothedDensityOn S c U`: the smoothed density read on the open `U`. Each place outside `U` brings its term
  of the explicit formula: a prime `p` its terms `n = p^k`, `∞` the archimedean term and the
  `log π` term; the pole term is global.
* `smoothedDensityOn_valuation`: `V(U ⊓ W) + V(U ⊔ W) = V(U) + V(W)`. Unconditional.
* `smoothedDensityOn_bot`: on the empty open, all places are read, and `V(∅) = k_S(c)`, under
  `ExplicitFormula` (proved for ζ).
* `sieveOpen N`: the open off `∞` and off the wheels `p ≤ N` (the sieve `D(N!)`).
  `smoothedDensityOn_sieve_tendsto`: along the sieve, `V → k_S(c)`, under `ExplicitFormula`.
  `formOn_sieve_tendsto`: the same for the form on every combination of translates.

What is not here, and why: the mirror. `smoothedDensityOn S c U` depends on `(S, c, U)` only, not on the
spectrum; the zeros, hence `M` and the gauge `¼‖x − Mx‖²`, appear only at the limit, through
`ExplicitFormula`. A contraction of that gauge along the sieve, step by step, is not stated; in the limit it is RH
(below).

The gauge read on the opens, `gaugeOn = max 0 (−formOn)`: `gaugeOn_sieve_tendsto`,
`gauge_limit_le_defect` (the limit is at most `¼ Σ ‖x − Mx‖²`), `rh_iff_gauge_tendsto_zero`
(filling in the limit, at one width, for every state, is RH). Filling step by step is not claimed:
it fails, certified in balls outside Lean (state
`(1/2, g(· − 20))`).

A gauge that fills step by step: `gaugeMin`, the running minimum of `gaugeOn` corrected by the mass
`massOn` of the wheels not yet read. `gaugeMin_antitone` (no hypothesis), `gaugeOn_bot_le_gaugeMin`
(no hypothesis), `gaugeMin_tendsto`, `nonneg_of_gaugeMin_eq_zero` (a finite certificate),
`rh_iff_gaugeMin_tendsto_zero`.

For ζ, with no hypothesis (`EF8.explicitFormula_zeta`): `smoothedDensityOn_bot_zeta`,
`formOn_sieve_tendsto_zeta`, `rh_iff_gauge_tendsto_zero_zeta`, `rh_iff_gaugeMin_tendsto_zero_zeta`.

No `sorry`, no `axiom`.
-/

open Topimatic Filter Topology CategoryTheory TopologicalSpace

noncomputable section

namespace Topimatic.PlaceZariskiSite

/-! ## The space of places -/

/-- The places of `ℚ`: the points of `Spec ℤ`, and `∞`. -/
abbrev PlaceSpace := PrimeSpectrum ℤ ⊕ Unit

/-- The archimedean place. -/
def infty : PlaceSpace := Sum.inr ()

/-- The site of places: open sets of `PlaceSpace`, topology of open covers. -/
def placeZariskiSite : CategoryTheory.GrothendieckTopology (TopologicalSpace.Opens PlaceSpace) :=
  Opens.grothendieckTopology PlaceSpace

/-- The closed point `(p)` of `Spec ℤ`. -/
def wheelPoint (p : Nat.Primes) : PrimeSpectrum ℤ :=
  ⟨Ideal.span {((p : ℕ) : ℤ)},
    (Ideal.span_singleton_prime (by exact_mod_cast p.prop.ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp p.prop)⟩

/-- The prime wheel `p` as a place. -/
def wheel (p : Nat.Primes) : PlaceSpace := Sum.inl (wheelPoint p)

/-! ## The smoothed density read on an open -/

/-- The integers `n` whose prime `minFac n` is a place outside `U`. -/
def seen (U : TopologicalSpace.Opens PlaceSpace) : Set ℕ :=
  {n | ∃ p : Nat.Primes, (p : ℕ) = n.minFac ∧ wheel p ∉ U}

/-- The archimedean contribution: the term of `∞`. -/
def archLocal (S c : ℝ) : ℝ :=
  archTerm S c - S / (2 * Real.sqrt Real.pi) * Real.log Real.pi

open Classical in
/-- **The smoothed density read on `U`:** the pole term, plus the term of every place outside `U`. -/
def smoothedDensityOn (S c : ℝ) (U : TopologicalSpace.Opens PlaceSpace) : ℝ :=
  poleTerm S c + (if infty ∈ U then 0 else archLocal S c)
    - S / Real.sqrt Real.pi * ∑' n : ℕ, (seen U).indicator (primeTerm S c) n

/-! ## The smoothed density is a valuation on the opens -/

lemma seen_inf (U W : TopologicalSpace.Opens PlaceSpace) : seen (U ⊓ W) = seen U ∪ seen W := by
  ext n
  simp only [seen, Set.mem_setOf_eq, Set.mem_union, TopologicalSpace.Opens.mem_inf, not_and]
  constructor
  · rintro ⟨p, hp, h⟩
    by_cases ha : wheel p ∈ U
    · exact Or.inr ⟨p, hp, h ha⟩
    · exact Or.inl ⟨p, hp, ha⟩
  · rintro (⟨p, hp, ha⟩ | ⟨p, hp, hb⟩)
    · exact ⟨p, hp, fun h => absurd h ha⟩
    · exact ⟨p, hp, fun _ => hb⟩

lemma seen_sup (U W : TopologicalSpace.Opens PlaceSpace) : seen (U ⊔ W) = seen U ∩ seen W := by
  ext n
  simp only [seen, Set.mem_setOf_eq, Set.mem_inter_iff, TopologicalSpace.Opens.mem_sup, not_or]
  constructor
  · rintro ⟨p, hp, ha, hb⟩
    exact ⟨⟨p, hp, ha⟩, ⟨p, hp, hb⟩⟩
  · rintro ⟨⟨p, hp, ha⟩, ⟨q, hq, hb⟩⟩
    have hqp : q = p := Subtype.ext (hq.trans hp.symm)
    subst hqp
    exact ⟨q, hq, ha, hb⟩

lemma indicator_union_add_inter' (A B : Set ℕ) (f : ℕ → ℝ) :
    (A ∪ B).indicator f + (A ∩ B).indicator f = A.indicator f + B.indicator f := by
  funext n
  by_cases ha : n ∈ A <;> by_cases hb : n ∈ B <;>
    simp [ha, hb]

/-- **The smoothed density is a valuation:** `V(U ⊓ W) + V(U ⊔ W) = V(U) + V(W)`. -/
theorem smoothedDensityOn_valuation {S : ℝ} (hS : 0 < S) (c : ℝ) (U W : TopologicalSpace.Opens PlaceSpace) :
    smoothedDensityOn S c (U ⊓ W) + smoothedDensityOn S c (U ⊔ W) = smoothedDensityOn S c U + smoothedDensityOn S c W := by
  have hsum : ∀ A : Set ℕ, Summable (A.indicator (primeTerm S c)) :=
    fun A => (summable_primeTerm hS c).indicator A
  have hprimes : ∑' n, (seen (U ⊓ W)).indicator (primeTerm S c) n
      + ∑' n, (seen (U ⊔ W)).indicator (primeTerm S c) n
      = ∑' n, (seen U).indicator (primeTerm S c) n
        + ∑' n, (seen W).indicator (primeTerm S c) n := by
    rw [seen_inf, seen_sup, ← (hsum _).tsum_add (hsum _), ← (hsum _).tsum_add (hsum _)]
    exact congrArg tsum (indicator_union_add_inter' _ _ _)
  unfold smoothedDensityOn
  by_cases hU : infty ∈ U <;> by_cases hW : infty ∈ W <;>
    simp only [TopologicalSpace.Opens.mem_inf, TopologicalSpace.Opens.mem_sup, hU, hW,
      and_true, and_false, or_true, or_false, if_true, if_false] <;>
    linear_combination (-(S / Real.sqrt Real.pi)) * hprimes

/-! ## All places read: the smoothed density of the zeros -/

lemma seen_bot_indicator (S c : ℝ) :
    (seen ⊥).indicator (primeTerm S c) = primeTerm S c := by
  rw [Set.indicator_eq_self]
  intro n hn
  have h1 : n ≠ 1 := by
    rintro rfl
    exact hn (by simp [primeTerm, ArithmeticFunction.vonMangoldt_apply_one])
  exact ⟨⟨n.minFac, Nat.minFac_prime h1⟩, rfl, fun h => h⟩

/-- **On the empty open, the smoothed density is that of the zeros** (under the explicit formula). -/
theorem smoothedDensityOn_bot {ι : Type*} (Z : Spectrum ι) (hEF : ExplicitFormula Z) {S : ℝ} (hS : 0 < S)
    (c : ℝ) : smoothedDensityOn S c ⊥ = k Z.γ S c := by
  rw [smoothedDensity_by_primes Z hEF S hS c]
  unfold smoothedDensityOn archLocal
  have hinf : infty ∉ (⊥ : TopologicalSpace.Opens PlaceSpace) := fun h => h
  rw [if_neg hinf, seen_bot_indicator]
  ring

/-! ## The sieve: one step of the procedure per wheel -/

/-- The open off `∞` and off the wheels `p ≤ N`: the image of `D(N!)`. -/
def sieveOpen (N : ℕ) : TopologicalSpace.Opens PlaceSpace :=
  ⟨Sum.inl '' (offWheel N.factorial : Set (PrimeSpectrum ℤ)),
    isOpenMap_inl _ (offWheel N.factorial).isOpen⟩

lemma infty_not_mem_sieve (N : ℕ) : infty ∉ sieveOpen N := by
  rintro ⟨x, -, hx⟩
  exact Sum.inl_ne_inr hx

lemma wheel_mem_sieve_iff (N : ℕ) (p : Nat.Primes) : wheel p ∈ sieveOpen N ↔ N < (p : ℕ) := by
  change Sum.inl (wheelPoint p) ∈ Sum.inl '' (offWheel N.factorial : Set (PrimeSpectrum ℤ)) ↔ _
  rw [Sum.inl_injective.mem_set_image]
  change wheelPoint p ∈ PrimeSpectrum.basicOpen ((N.factorial : ℕ) : ℤ) ↔ _
  rw [PrimeSpectrum.mem_basicOpen]
  change ((N.factorial : ℕ) : ℤ) ∉ Ideal.span {((p : ℕ) : ℤ)} ↔ _
  rw [Ideal.mem_span_singleton, Int.natCast_dvd_natCast, Nat.Prime.dvd_factorial p.prop, not_le]

lemma seen_sieve_eventually (n : ℕ) (hn : n ≠ 1) : ∀ᶠ N in atTop, n ∈ seen (sieveOpen N) := by
  refine eventually_atTop.mpr ⟨n.minFac, fun N hN => ?_⟩
  refine ⟨⟨n.minFac, Nat.minFac_prime hn⟩, rfl, ?_⟩
  rw [wheel_mem_sieve_iff, not_lt]
  exact hN

/-- **Along the sieve, the smoothed density read tends to the smoothed density of the zeros**
(under the explicit formula). -/
theorem smoothedDensityOn_sieve_tendsto {ι : Type*} (Z : Spectrum ι) (hEF : ExplicitFormula Z) {S : ℝ}
    (hS : 0 < S) (c : ℝ) :
    Tendsto (fun N => smoothedDensityOn S c (sieveOpen N)) atTop (𝓝 (k Z.γ S c)) := by
  have hprimes : Tendsto (fun N => ∑' n, (seen (sieveOpen N)).indicator (primeTerm S c) n)
      atTop (𝓝 (∑' n, primeTerm S c n)) := by
    refine tendsto_tsum_of_dominated_convergence (bound := primeTerm S 0)
      (summable_primeTerm_zero hS) (fun n => ?_) (Eventually.of_forall fun N n => ?_)
    · by_cases hn : n = 1
      · subst hn
        have h0 : primeTerm S c 1 = 0 := by simp [primeTerm, ArithmeticFunction.vonMangoldt_apply_one]
        refine tendsto_const_nhds.congr (fun N => ?_)
        rw [h0]
        exact (Set.indicator_apply_eq_zero.mpr fun _ => h0).symm
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [seen_sieve_eventually n hn] with N hN
        rw [Set.indicator_of_mem hN]
    · rw [Real.norm_eq_abs]
      by_cases h : n ∈ seen (sieveOpen N)
      · rw [Set.indicator_of_mem h]; exact abs_primeTerm_le S c n
      · rw [Set.indicator_of_notMem h, abs_zero]; exact primeTerm_zero_nonneg S n
  rw [smoothedDensity_by_primes Z hEF S hS c]
  have e : ∀ N, smoothedDensityOn S c (sieveOpen N) = poleTerm S c + archLocal S c
      - S / Real.sqrt Real.pi * ∑' n, (seen (sieveOpen N)).indicator (primeTerm S c) n := by
    intro N; unfold smoothedDensityOn; rw [if_neg (infty_not_mem_sieve N)]
  simp only [e, archLocal]
  have := (tendsto_const_nhds (x := poleTerm S c + (archTerm S c
    - S / (2 * Real.sqrt Real.pi) * Real.log Real.pi))).sub
    (hprimes.const_mul (S / Real.sqrt Real.pi))
  convert this using 2; ring

/-- The form read on `U`, on a combination of translates. -/
def formOn (S : ℝ) (cs : Finset ℝ) (a : ℝ → ℝ) (U : TopologicalSpace.Opens PlaceSpace) : ℝ :=
  ∑ c ∈ cs, ∑ c' ∈ cs, a c * a c' * Real.exp (-((c - c') ^ 2) / (4 * S ^ 2))
    * smoothedDensityOn S ((c + c') / 2) U

/-- **Along the sieve, the form read tends to the Weil form, for every combination**
(under the explicit formula). This is Emergence as a limit: the procedure converges. -/
theorem formOn_sieve_tendsto {ι : Type*} (Z : Spectrum ι) (hEF : ExplicitFormula Z) {S : ℝ}
    (hS : 0 < S) (cs : Finset ℝ) (a : ℝ → ℝ) :
    Tendsto (fun N => formOn S cs a (sieveOpen N)) atTop (𝓝 (Q Z.γ (transl S cs a))) := by
  rw [PresenceAlign.Q_transl_expand Z S hS]
  unfold formOn
  refine tendsto_finset_sum _ fun c _ => tendsto_finset_sum _ fun c' _ => ?_
  exact (smoothedDensityOn_sieve_tendsto Z hEF hS _).const_mul _

/-! ## For ζ, with no hypothesis -/

/-- **For ζ:** on the empty open, the smoothed density is that of the zeros. -/
theorem smoothedDensityOn_bot_zeta {S : ℝ} (hS : 0 < S) (c : ℝ) :
    smoothedDensityOn S c ⊥ = k ZetaSpectrum.spectrum.γ S c :=
  smoothedDensityOn_bot _ EF8.explicitFormula_zeta hS c

/-- **For ζ:** along the sieve, the form read tends to the Weil form, for every combination. -/
theorem formOn_sieve_tendsto_zeta {S : ℝ} (hS : 0 < S) (cs : Finset ℝ) (a : ℝ → ℝ) :
    Tendsto (fun N => formOn S cs a (sieveOpen N)) atTop
      (𝓝 (Q ZetaSpectrum.spectrum.γ (transl S cs a))) :=
  formOn_sieve_tendsto _ EF8.explicitFormula_zeta hS cs a

/-! ## The gauge read on the opens

`gaugeOn S cs a U = max 0 (− formOn S cs a U)`: the negative part of the form read on `U`. It is
read on the opens (no zero enters). Along the sieve it tends to `max 0 (−Q_S(G))`, which is at
most the gauge of the defect `¼ Σ ‖x − Mx‖²` (`gauge_limit_le_defect`). Filling in the limit,
for every state at one width, is the Riemann hypothesis (`rh_iff_gauge_tendsto_zero`). Filling
step by step (the gauge decreasing along the sieve) is not claimed: it fails numerically for the
state `(S, G) = (1/2, g(· − 20))`. -/

/-- **The gauge read on `U`:** the negative part of the form read on `U`. -/
def gaugeOn (S : ℝ) (cs : Finset ℝ) (a : ℝ → ℝ) (U : TopologicalSpace.Opens PlaceSpace) : ℝ :=
  max 0 (-formOn S cs a U)

/-- **Along the sieve, the gauge read tends to the negative part of the Weil form**
(under the explicit formula). -/
theorem gaugeOn_sieve_tendsto {ι : Type*} (Z : Spectrum ι) (hEF : ExplicitFormula Z) {S : ℝ}
    (hS : 0 < S) (cs : Finset ℝ) (a : ℝ → ℝ) :
    Tendsto (fun N => gaugeOn S cs a (sieveOpen N)) atTop
      (𝓝 (max 0 (-Q Z.γ (transl S cs a)))) :=
  tendsto_const_nhds.max (formOn_sieve_tendsto Z hEF hS cs a).neg

/-- **The limit gauge is at most the gauge of the defect:** with `x = ΦG` and `Mx = x ∘ e`,
`max 0 (−Q_S(G)) ≤ ¼ Σ ‖x − Mx‖²`. The opens see only the excess of the defect over the
presence. -/
theorem gauge_limit_le_defect {ι : Type*} (Z : Spectrum ι) {S : ℝ} (hS : 0 < S)
    (cs : Finset ℝ) (a : ℝ → ℝ) (e : ι ≃ ι) (he : ∀ i, Z.γ (e i) = (starRingEnd ℂ) (Z.γ i)) :
    max 0 (-Q Z.γ (transl S cs a))
      ≤ (∑' i, ‖transl S cs a (Z.γ i) - transl S cs a (Z.γ (e i))‖ ^ 2) / 4 := by
  have hpol := (PresenceAlign.mirror_polarisation Z S hS cs a e he).2
  have hA : 0 ≤ ∑' i, ‖transl S cs a (Z.γ i) + transl S cs a (Z.γ (e i))‖ ^ 2 :=
    tsum_nonneg fun i => sq_nonneg _
  have hB : 0 ≤ ∑' i, ‖transl S cs a (Z.γ i) - transl S cs a (Z.γ (e i))‖ ^ 2 :=
    tsum_nonneg fun i => sq_nonneg _
  refine max_le (by linarith) ?_
  rw [hpol]
  linarith

/-- **Filling in the limit is the Riemann hypothesis:** at one width `S > 0`, RH holds if and
only if, for every combination `G` of translates, the gauge read along the sieve tends to `0`
(under the explicit formula). -/
theorem rh_iff_gauge_tendsto_zero {ι : Type*} (Z : Spectrum ι) (hEF : ExplicitFormula Z) {S : ℝ}
    (hS : 0 < S) :
    RiemannHypothesis ↔ ∀ (cs : Finset ℝ) (a : ℝ → ℝ),
      Tendsto (fun N => gaugeOn S cs a (sieveOpen N)) atTop (𝓝 0) := by
  constructor
  · intro h cs a
    have hQ : 0 ≤ Q Z.γ (transl S cs a) := by
      rw [(FormBound.form_eq_iff_RH Z S hS).mpr h cs a]
      exact tsum_nonneg fun i => sq_nonneg _
    have h0 : max 0 (-Q Z.γ (transl S cs a)) = 0 := max_eq_left (by linarith)
    simpa [h0] using gaugeOn_sieve_tendsto Z hEF hS cs a
  · intro h
    refine rh_of_translates_density Z S hS fun cs a => ?_
    have hlim := tendsto_nhds_unique (gaugeOn_sieve_tendsto Z hEF hS cs a) (h cs a)
    have := le_max_right 0 (-Q Z.γ (transl S cs a))
    linarith

/-- **For ζ, with no hypothesis:** RH holds if and only if, at one width, the gauge read along the
sieve tends to `0` for every combination of translates. -/
theorem rh_iff_gauge_tendsto_zero_zeta {S : ℝ} (hS : 0 < S) :
    RiemannHypothesis ↔ ∀ (cs : Finset ℝ) (a : ℝ → ℝ),
      Tendsto (fun N => gaugeOn S cs a (sieveOpen N)) atTop (𝓝 0) :=
  rh_iff_gauge_tendsto_zero _ EF8.explicitFormula_zeta hS

/-! ## A gauge read on the opens that decreases step by step

`gaugeOn` does not decrease along the sieve. Adding to it the mass of the wheels not yet read,
`massOn S N = Σ_{minFac n > N} primeTerm S 0 n` (a majorant, uniform in the centre), gives
`gaugeMaj`, which bounds the limit gauge from above; its running minimum `gaugeMin` decreases at
every step (in the wide sense), stays above the limit gauge, and tends to it. -/

/-- The mass of the wheels not yet read at step `N`. -/
def massOn (S : ℝ) (N : ℕ) : ℝ :=
  ∑' n : ℕ, (seen (sieveOpen N))ᶜ.indicator (primeTerm S 0) n

/-- The weight of a combination: `Σ Σ |a_c a_c'| e^{−(c−c')²/4S²}`. -/
def weightAbs (S : ℝ) (cs : Finset ℝ) (a : ℝ → ℝ) : ℝ :=
  ∑ c ∈ cs, ∑ c' ∈ cs, |a c * a c' * Real.exp (-((c - c') ^ 2) / (4 * S ^ 2))|

/-- The smoothed density on the empty open minus the smoothed density read at step `N`: the wheels not yet read. -/
lemma smoothedDensityOn_bot_sub_sieve {S : ℝ} (hS : 0 < S) (c : ℝ) (N : ℕ) :
    smoothedDensityOn S c ⊥ - smoothedDensityOn S c (sieveOpen N)
      = -(S / Real.sqrt Real.pi) * ∑' n, (seen (sieveOpen N))ᶜ.indicator (primeTerm S c) n := by
  have hinf : infty ∉ (⊥ : TopologicalSpace.Opens PlaceSpace) := fun h => h
  have hsplit : ∑' n, primeTerm S c n = ∑' n, (seen (sieveOpen N)).indicator (primeTerm S c) n
      + ∑' n, (seen (sieveOpen N))ᶜ.indicator (primeTerm S c) n := by
    rw [← ((summable_primeTerm hS c).indicator _).tsum_add ((summable_primeTerm hS c).indicator _)]
    exact congrArg tsum (Set.indicator_self_add_compl _ _).symm
  unfold smoothedDensityOn
  rw [if_neg hinf, if_neg (infty_not_mem_sieve N), seen_bot_indicator, hsplit]
  ring

lemma abs_smoothedDensityOn_bot_sub_sieve {S : ℝ} (hS : 0 < S) (c : ℝ) (N : ℕ) :
    |smoothedDensityOn S c ⊥ - smoothedDensityOn S c (sieveOpen N)| ≤ S / Real.sqrt Real.pi * massOn S N := by
  rw [smoothedDensityOn_bot_sub_sieve hS, abs_mul, abs_neg, abs_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hb : Summable ((seen (sieveOpen N))ᶜ.indicator (primeTerm S 0)) :=
    (summable_primeTerm_zero hS).indicator _
  have hle : ∀ n, ‖(seen (sieveOpen N))ᶜ.indicator (primeTerm S c) n‖
      ≤ (seen (sieveOpen N))ᶜ.indicator (primeTerm S 0) n := by
    intro n
    rw [Real.norm_eq_abs]
    by_cases h : n ∈ (seen (sieveOpen N))ᶜ
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]; exact abs_primeTerm_le S c n
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, abs_zero]
  rw [← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm (hb.of_nonneg_of_le (fun n => norm_nonneg _) hle)).trans
    (Summable.tsum_le_tsum hle (hb.of_nonneg_of_le (fun n => norm_nonneg _) hle) hb)

/-- **The form on the empty open is at least the form read at step `N` minus the mass not yet
read.** No hypothesis. -/
lemma formOn_bot_ge {S : ℝ} (hS : 0 < S) (cs : Finset ℝ) (a : ℝ → ℝ) (N : ℕ) :
    formOn S cs a (sieveOpen N) - S / Real.sqrt Real.pi * massOn S N * weightAbs S cs a
      ≤ formOn S cs a ⊥ := by
  have key : |formOn S cs a ⊥ - formOn S cs a (sieveOpen N)|
      ≤ S / Real.sqrt Real.pi * massOn S N * weightAbs S cs a := by
    unfold formOn weightAbs
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => ?_)
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c' _ => ?_)
    rw [← mul_sub, abs_mul, mul_comm (S / Real.sqrt Real.pi * massOn S N)]
    exact mul_le_mul_of_nonneg_left (abs_smoothedDensityOn_bot_sub_sieve hS _ N) (abs_nonneg _)
  have := neg_abs_le (formOn S cs a ⊥ - formOn S cs a (sieveOpen N))
  linarith

/-- The majorant gauge at step `N`. -/
def gaugeMaj (S : ℝ) (cs : Finset ℝ) (a : ℝ → ℝ) (N : ℕ) : ℝ :=
  max 0 (-formOn S cs a (sieveOpen N) + S / Real.sqrt Real.pi * massOn S N * weightAbs S cs a)

/-- **The gauge that fills step by step:** the running minimum of the majorant gauge. -/
def gaugeMin (S : ℝ) (cs : Finset ℝ) (a : ℝ → ℝ) (N : ℕ) : ℝ :=
  (Finset.range (N + 1)).inf' ⟨N, Finset.self_mem_range_succ N⟩ (gaugeMaj S cs a)

/-- **`gaugeMin` decreases at every step** (in the wide sense). No hypothesis. -/
theorem gaugeMin_antitone (S : ℝ) (cs : Finset ℝ) (a : ℝ → ℝ) : Antitone (gaugeMin S cs a) := by
  intro N M hNM
  exact Finset.inf'_mono _ (Finset.range_subset_range.mpr (by omega)) _

lemma gaugeMin_le_maj (S : ℝ) (cs : Finset ℝ) (a : ℝ → ℝ) (N : ℕ) :
    gaugeMin S cs a N ≤ gaugeMaj S cs a N :=
  Finset.inf'_le _ (Finset.self_mem_range_succ N)

/-- **`gaugeMin` stays above the gauge on the empty open.** No hypothesis. -/
theorem gaugeOn_bot_le_gaugeMin {S : ℝ} (hS : 0 < S) (cs : Finset ℝ) (a : ℝ → ℝ) (N : ℕ) :
    max 0 (-formOn S cs a ⊥) ≤ gaugeMin S cs a N := by
  refine Finset.le_inf' _ _ fun M _ => max_le_max le_rfl ?_
  have := formOn_bot_ge hS cs a M
  linarith

lemma formOn_bot {ι : Type*} (Z : Spectrum ι) (hEF : ExplicitFormula Z) {S : ℝ} (hS : 0 < S)
    (cs : Finset ℝ) (a : ℝ → ℝ) : formOn S cs a ⊥ = Q Z.γ (transl S cs a) := by
  rw [PresenceAlign.Q_transl_expand Z S hS]
  unfold formOn
  simp only [smoothedDensityOn_bot Z hEF hS]

lemma massOn_tendsto_zero {S : ℝ} (hS : 0 < S) : Tendsto (massOn S) atTop (𝓝 0) := by
  have h := tendsto_tsum_of_dominated_convergence (𝓕 := atTop) (g := fun _ : ℕ => (0 : ℝ))
    (f := fun N n => (seen (sieveOpen N))ᶜ.indicator (primeTerm S 0) n)
    (bound := primeTerm S 0) (summable_primeTerm_zero hS) (fun n => ?_)
    (Eventually.of_forall fun N n => ?_)
  · simpa [massOn] using h
  · by_cases hn : n = 1
    · subst hn
      have h0 : primeTerm S 0 1 = 0 := by
        simp [primeTerm, ArithmeticFunction.vonMangoldt_apply_one]
      exact tendsto_const_nhds.congr fun N => (Set.indicator_apply_eq_zero.mpr fun _ => h0).symm
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [seen_sieve_eventually n hn] with N hN
      rw [Set.indicator_of_notMem (show n ∉ (seen (sieveOpen N))ᶜ from fun h' => h' hN)]
  · dsimp only
    rw [Real.norm_eq_abs]
    by_cases h : n ∈ (seen (sieveOpen N))ᶜ
    · rw [Set.indicator_of_mem h, abs_of_nonneg (primeTerm_zero_nonneg S n)]
    · rw [Set.indicator_of_notMem h, abs_zero]; exact primeTerm_zero_nonneg S n

/-- **`gaugeMin` tends to the gauge of the limit** (under the explicit formula). -/
theorem gaugeMin_tendsto {ι : Type*} (Z : Spectrum ι) (hEF : ExplicitFormula Z) {S : ℝ}
    (hS : 0 < S) (cs : Finset ℝ) (a : ℝ → ℝ) :
    Tendsto (gaugeMin S cs a) atTop (𝓝 (max 0 (-Q Z.γ (transl S cs a)))) := by
  have hmaj : Tendsto (gaugeMaj S cs a) atTop (𝓝 (max 0 (-Q Z.γ (transl S cs a)))) := by
    have h1 := (formOn_sieve_tendsto Z hEF hS cs a).neg.add
      (((massOn_tendsto_zero hS).const_mul (S / Real.sqrt Real.pi)).mul_const (weightAbs S cs a))
    simp only [mul_zero, zero_mul, add_zero] at h1
    exact tendsto_const_nhds.max h1
  rw [← formOn_bot Z hEF hS cs a] at hmaj ⊢
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmaj
    (gaugeOn_bot_le_gaugeMin hS cs a) (gaugeMin_le_maj S cs a)

/-- **A finite certificate:** if `gaugeMin` vanishes at some step, the Weil form of `G` is
nonnegative (under the explicit formula). -/
theorem nonneg_of_gaugeMin_eq_zero {ι : Type*} (Z : Spectrum ι) (hEF : ExplicitFormula Z) {S : ℝ}
    (hS : 0 < S) (cs : Finset ℝ) (a : ℝ → ℝ) (N : ℕ) (h : gaugeMin S cs a N = 0) :
    0 ≤ Q Z.γ (transl S cs a) := by
  have := gaugeOn_bot_le_gaugeMin hS cs a N
  rw [h, formOn_bot Z hEF hS cs a] at this
  have := le_max_right 0 (-Q Z.γ (transl S cs a))
  linarith

/-- **Filling step by step, to zero, is the Riemann hypothesis:** at one width, RH holds if and
only if `gaugeMin` tends to `0` for every combination (under the explicit formula). -/
theorem rh_iff_gaugeMin_tendsto_zero {ι : Type*} (Z : Spectrum ι) (hEF : ExplicitFormula Z)
    {S : ℝ} (hS : 0 < S) :
    RiemannHypothesis ↔ ∀ (cs : Finset ℝ) (a : ℝ → ℝ),
      Tendsto (gaugeMin S cs a) atTop (𝓝 0) := by
  constructor
  · intro h cs a
    have hQ : 0 ≤ Q Z.γ (transl S cs a) := by
      rw [(FormBound.form_eq_iff_RH Z S hS).mpr h cs a]
      exact tsum_nonneg fun i => sq_nonneg _
    have h0 : max 0 (-Q Z.γ (transl S cs a)) = 0 := max_eq_left (by linarith)
    simpa [h0] using gaugeMin_tendsto Z hEF hS cs a
  · intro h
    refine rh_of_translates_density Z S hS fun cs a => ?_
    have hlim := tendsto_nhds_unique (gaugeMin_tendsto Z hEF hS cs a) (h cs a)
    have := le_max_right 0 (-Q Z.γ (transl S cs a))
    linarith

/-- **For ζ, with no hypothesis.** -/
theorem rh_iff_gaugeMin_tendsto_zero_zeta {S : ℝ} (hS : 0 < S) :
    RiemannHypothesis ↔ ∀ (cs : Finset ℝ) (a : ℝ → ℝ),
      Tendsto (gaugeMin S cs a) atTop (𝓝 0) :=
  rh_iff_gaugeMin_tendsto_zero _ EF8.explicitFormula_zeta hS

/-! ## Strict contraction along extensions

A convergence theorem by contraction of the defect assumes an extension principle (when the defect is not
zero, enlarge the ambient) and a contraction at a rate `λ ∈ (0, 1)`. Here an extension is reading
more wheels: a strictly increasing sequence of steps `φ`. For the gauge `gaugeMin`, contraction at a
rate `λ` along some extension holds if and only if the Weil form of the state is nonnegative: the
note's hypotheses are then necessary as well as sufficient. -/

/-- **Contraction along extensions, for a decreasing nonnegative sequence.** If `v` decreases, is
nonnegative and tends to `L`, then `L = 0` if and only if, for some (equivalently, every)
`λ ∈ (0, 1)`, a strictly increasing `φ` gives `v (φ (k+1)) ≤ λ v (φ k)` for all `k`. -/
theorem contraction_iff_of_antitone (v : ℕ → ℝ) (hv : Antitone v) (h0 : ∀ n, 0 ≤ v n) {L : ℝ}
    (hL : Tendsto v atTop (𝓝 L)) :
    (L = 0 → ∀ lam : ℝ, 0 < lam → lam < 1 →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, v (φ (k + 1)) ≤ lam * v (φ k)) ∧
    ((∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, v (φ (k + 1)) ≤ lam * v (φ k)) → L = 0) := by
  constructor
  · intro hL0 lam hlam0 _
    subst hL0
    have hnext : ∀ n, ∃ m, n < m ∧ v m ≤ lam * v n := by
      intro n
      rcases (h0 n).eq_or_lt with hz | hpos
      · refine ⟨n + 1, Nat.lt_succ_self n, ?_⟩
        rw [← hz, mul_zero]
        exact (hv (Nat.le_succ n)).trans hz.symm.le
      · have hev : ∀ᶠ m in atTop, v m < lam * v n :=
          (tendsto_order.1 hL).2 _ (mul_pos hlam0 hpos)
        obtain ⟨m, hm⟩ := (hev.and (eventually_gt_atTop n)).exists
        exact ⟨m, hm.2, hm.1.le⟩
    choose next hnext_gt hnext_le using hnext
    refine ⟨fun k => next^[k] 0, strictMono_nat_of_lt_succ fun k => ?_, fun k => ?_⟩
    · rw [Function.iterate_succ_apply']; exact hnext_gt _
    · show v (next^[k + 1] 0) ≤ lam * v (next^[k] 0)
      rw [Function.iterate_succ_apply']; exact hnext_le _
  · rintro ⟨lam, hlam0, hlam1, φ, hφ, hc⟩
    have hgeom : ∀ k, v (φ k) ≤ lam ^ k * v (φ 0) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        calc v (φ (k + 1)) ≤ lam * v (φ k) := hc k
          _ ≤ lam * (lam ^ k * v (φ 0)) := mul_le_mul_of_nonneg_left ih hlam0.le
          _ = lam ^ (k + 1) * v (φ 0) := by ring
    have hsub : Tendsto (fun k => v (φ k)) atTop (𝓝 L) := hL.comp hφ.tendsto_atTop
    have hzero : Tendsto (fun k => v (φ k)) atTop (𝓝 0) := by
      have hpow : Tendsto (fun k => lam ^ k * v (φ 0)) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hlam0.le hlam1).mul_const (v (φ 0))
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow
        (fun k => h0 _) hgeom
    exact tendsto_nhds_unique hsub hzero

lemma gaugeMin_nonneg (S : ℝ) (cs : Finset ℝ) (a : ℝ → ℝ) (N : ℕ) : 0 ≤ gaugeMin S cs a N :=
  Finset.le_inf' _ _ fun _ _ => le_max_left _ _

/-- **The state is positive if and only if its gauge contracts at a rate `λ` along some extension**
(under the explicit formula). -/
theorem nonneg_iff_contraction {ι : Type*} (Z : Spectrum ι) (hEF : ExplicitFormula Z) {S : ℝ}
    (hS : 0 < S) (cs : Finset ℝ) (a : ℝ → ℝ) :
    0 ≤ Q Z.γ (transl S cs a) ↔ ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∀ k, gaugeMin S cs a (φ (k + 1)) ≤ lam * gaugeMin S cs a (φ k) := by
  have H := contraction_iff_of_antitone (gaugeMin S cs a) (gaugeMin_antitone S cs a)
    (gaugeMin_nonneg S cs a) (gaugeMin_tendsto Z hEF hS cs a)
  constructor
  · intro hQ
    have hL : max 0 (-Q Z.γ (transl S cs a)) = 0 := max_eq_left (by linarith)
    exact ⟨1 / 2, by norm_num, by norm_num, H.1 hL (1 / 2) (by norm_num) (by norm_num)⟩
  · intro hc
    have hL := H.2 hc
    have := le_max_right 0 (-Q Z.γ (transl S cs a))
    linarith

/-- **The Riemann hypothesis is contraction along extensions for every state** (at one width,
under the explicit formula). -/
theorem rh_iff_contraction {ι : Type*} (Z : Spectrum ι) (hEF : ExplicitFormula Z) {S : ℝ}
    (hS : 0 < S) :
    RiemannHypothesis ↔ ∀ (cs : Finset ℝ) (a : ℝ → ℝ), ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∀ k, gaugeMin S cs a (φ (k + 1)) ≤ lam * gaugeMin S cs a (φ k) := by
  constructor
  · intro h cs a
    have hQ : 0 ≤ Q Z.γ (transl S cs a) := by
      rw [(FormBound.form_eq_iff_RH Z S hS).mpr h cs a]
      exact tsum_nonneg fun i => sq_nonneg _
    exact (nonneg_iff_contraction Z hEF hS cs a).mp hQ
  · intro h
    exact rh_of_translates_density Z S hS fun cs a =>
      (nonneg_iff_contraction Z hEF hS cs a).mpr (h cs a)

/-- **For ζ, with no hypothesis.** -/
theorem rh_iff_contraction_zeta {S : ℝ} (hS : 0 < S) :
    RiemannHypothesis ↔ ∀ (cs : Finset ℝ) (a : ℝ → ℝ), ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∀ k, gaugeMin S cs a (φ (k + 1)) ≤ lam * gaugeMin S cs a (φ k) :=
  rh_iff_contraction _ EF8.explicitFormula_zeta hS

end Topimatic.PlaceZariskiSite

