/- Second Hand (cycle C, reception) and the return; edge served: A10 (soundness of a checked reading), with T13 for the counts and T8 for the fixity; read at AF through T1 (❤ = ♡ ⇔ RH).
Principal attachment: A10; location: Proof.
Used by the 33 anchors: none. -/
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_27_ReceiptsVisibleSoundness

/-! # The converse of the theorem of receipts, with a fixed public prover

Read at AF through
T1 (❤ = ♡ ⇔ RH, `heart_eq_heart_iff_RH`). Every statement is derived from the anchors:
`rh_of_full_verifier` (A10_25) for the direction towards RH; `exists_isolating_verificationRectangle`
(A10_12) and `count_soundAt` (A10_19) for the converse; `fixed_of_fibre_fills` (T08_14) through
`acceptFull_sound`; `qBound_width` (A10_18), `sumQBound_exists` and `flows_sum` (A10_22) for the margin.

`receipts_iff_RH_full` says: *some* prover covers every occurrence iff the Riemann hypothesis.
Its converse chooses the bytes by classical choice. Here the prover is fixed and written out:
`publicProver` enumerates codes in a fixed order, builds a binary piece from each code, and
returns it only if a computable verifier accepts it.

* `BoxVerifier`: a computable test `check` on bytes, with its soundness `check b = true →
  BinSound b` (the soundness of the boxes; supplied by the kernel verifier of the boxes).
* `publicProver`: a `def`, computable as soon as `check` and `build` are.
* `BoxesConverge`: the completeness of the pair (`build`, `check`), as a named hypothesis: for
  every rational verificationRectangle whose contour does not vanish, some code builds a piece
  on that rectangle that `check` accepts. It bears on the evaluator of the boxes, not on ζ,
  and it disappears in the strong form, where it is proved.
* `excludesZero_of_margin`, `panels_exclude_of_margin`: the margin lemma. A sound box whose
  sides are at most `ρ` wide excludes zero as soon as the true value is larger than `ρ`
  (at the scale of the box): what is acquired, minus the controlled cost, is the margin.
* `publicProver_sound`, `rh_of_publicProver`, `publicProver_covers_of_RH`,
  `publicProver_covers_iff_RH`.

What this file does not say: it does not prove the Riemann hypothesis (coverage by the public
prover is equivalent to it); it gives no bound on the rank `n`; the proof that the search
stops is classical (the isolating verificationRectangle), while the search itself is explicit.
No `sorry`, no `axiom`. -/

namespace Topimatic.PublicProver
open Complex AliciaContourPiece AliciaContourPanels MirrorTate TopimaticsClosure ScaledPieces
open Topimatic.AliciaVerificationRectangle

local notation "σ" => mirrorInv ZetaSpectrum.spectrum

/-- A verifier of binary pieces: a test on bytes whose acceptance implies that the boxes of
the piece read from the bytes are sound. -/
structure BoxVerifier where
  check : ByteArray → Bool
  sound : ∀ b, check b = true → BinSound b

variable {Code : Type} [Denumerable Code]

/-- **The public prover.** At rank `n`, build the piece of the `n`-th code and keep it only
if the verifier accepts it. -/
def publicProver (V : BoxVerifier) (build : Code → ByteArray) (n : ℕ) : Option ByteArray :=
  let b := build (Denumerable.ofNat Code n)
  if V.check b then some b else none

/-- What the public prover returns is accepted by the verifier. -/
theorem publicProver_check {V : BoxVerifier} {build : Code → ByteArray} {n : ℕ}
    {b : ByteArray} (h : publicProver V build n = some b) : V.check b = true := by
  dsimp only [publicProver] at h
  by_cases hc : V.check (build (Denumerable.ofNat Code n)) = true
  · rw [if_pos hc] at h
    cases h
    exact hc
  · rw [if_neg hc] at h
    cases h

/-- **Soundness of the public prover.** Every piece it returns has sound boxes. -/
theorem publicProver_sound {V : BoxVerifier} {build : Code → ByteArray} {n : ℕ}
    {b : ByteArray} (h : publicProver V build n = some b) : BinSound b :=
  V.sound b (publicProver_check h)

/-- The public prover returns the piece of a code at the rank of that code. -/
theorem publicProver_encode {V : BoxVerifier} {build : Code → ByteArray} (c : Code)
    (hc : V.check (build c) = true) :
    publicProver V build (Encodable.encode c) = some (build c) := by
  simp [publicProver, Denumerable.ofNat_encode, hc]

/-- **Convergence of the boxes, named.** For every rational verificationRectangle whose contour
does not vanish, some code builds a binary piece on that rectangle, with that height, that the
verifier accepts. This hypothesis bears on the evaluator of the boxes, not on ζ; it disappears
in the strong form, where it is proved. -/
def BoxesConverge (V : BoxVerifier) (build : Code → ByteArray) : Prop :=
  ∀ (w a t : ℚ), 0 < w → 0 < a → a ≤ t →
    (∀ s, EF.OnBoundary (cornerLo w a) (cornerHi w t) s → regularized s ≠ 0) →
    ∃ c : Code, V.check (build c) = true ∧
      ∃ e : EvidenceBin, receiveBin (build c).data.toList = some e ∧
        e.w = w ∧ e.a = a ∧ e.cut.top = t

/-- **The theorem of receipts for the public prover.** If it covers every occurrence, the
Riemann hypothesis holds. No hypothesis on the evaluator is needed in this direction. -/
theorem rh_of_publicProver (V : BoxVerifier) (build : Code → ByteArray)
    (coverage : ∀ i, ∃ n b, publicProver V build n = some b ∧ acceptFull i b = true) :
    RiemannHypothesis :=
  rh_of_full_verifier (fun _ => publicProver V build) coverage

/-- **The constructive converse.** Under the Riemann hypothesis and the completeness of the
evaluator, the public prover covers every occurrence. -/
theorem publicProver_covers_of_RH {V : BoxVerifier} {build : Code → ByteArray}
    (reach : BoxesConverge V build) (rh : RiemannHypothesis) (i : ZetaSpectrum.Idx) :
    ∃ n b, publicProver V build n = some b ∧ acceptFull i b = true := by
  classical
  obtain ⟨j, hj, nonneg⟩ := reflects_nonneg i
  have pos : 0 < (ZetaSpectrum.spectrum.γ j).re :=
    lt_of_le_of_ne nonneg (Ne.symm (Topimatic.re_ne_zero ZetaSpectrum.spectrum j))
  have fixed : σ j = j :=
    (mirrorInv_fixed_iff _ j).mpr (Topimatic.pure_of_RH ZetaSpectrum.spectrum rh j)
  obtain ⟨w, a, t, w0, a0, hat, clear, mem, card⟩ :=
    exists_isolating_verificationRectangle j fixed pos
  obtain ⟨c, hc, e, he, hw, ha, ht⟩ := reach w a t w0 a0 hat clear
  subst hw ha ht
  have sound : e.cut.Sound := V.sound _ hc e he
  have count := count_soundAt e.width_pos e.lo_pos e.cut sound
  refine ⟨Encodable.encode c, build c, publicProver_encode c hc, ?_⟩
  simp only [acceptFull, decide_eq_true_eq]
  refine ⟨j, hj, Or.inr (Or.inr (Or.inr ⟨e, he, sound, ?_, ?_⟩))⟩
  · exact mem
  · omega

/-- **Coverage by the public prover is equivalent to the Riemann hypothesis**, under the
completeness of the evaluator. -/
theorem publicProver_covers_iff_RH {V : BoxVerifier} {build : Code → ByteArray}
    (reach : BoxesConverge V build) :
    (∀ i, ∃ n b, publicProver V build n = some b ∧ acceptFull i b = true) ↔
      RiemannHypothesis :=
  ⟨rh_of_publicProver V build, publicProver_covers_of_RH reach⟩

/-! ## The margin lemma -/

/-- A coordinate larger than `ρ` (at scale) puts a box of width at most `ρ` on one side of
zero. -/
private theorem side_of_margin {lo hi : ℤ} {x ρ : ℝ} (hlo : (lo : ℝ) ≤ x) (hhi : x ≤ hi)
    (hw : ((hi - lo : ℤ) : ℝ) ≤ ρ) (hx : ρ < |x|) : hi < 0 ∨ 0 < lo := by
  push_cast at hw
  rcases le_total 0 x with h0 | h0
  · right
    rw [abs_of_nonneg h0] at hx
    exact_mod_cast (show (0:ℝ) < lo by linarith)
  · left
    rw [abs_of_nonpos h0] at hx
    exact_mod_cast (show (hi:ℝ) < 0 by linarith)

/-- The norm is at most twice the larger coordinate. -/
private theorem norm_le_two_coord (z : ℂ) : ‖z‖ ≤ 2 * max |z.re| |z.im| := by
  have h := Complex.norm_le_abs_re_add_abs_im z
  have := le_max_left |z.re| |z.im|
  have := le_max_right |z.re| |z.im|
  linarith

/-- **The margin lemma, for one box.** A box that holds `z` at scale `2^k`, with sides at most
`ρ` wide, excludes zero as soon as `2ρ < 2^k ‖z‖`. -/
theorem excludesZero_of_margin {k : ℕ} {b : Box} {z : ℂ} {ρ : ℝ}
    (inside : containsAt k b z) (hre : ((b.reHi - b.reLo : ℤ) : ℝ) ≤ ρ)
    (him : ((b.imHi - b.imLo : ℤ) : ℝ) ≤ ρ) (margin : 2 * ρ < (sc k : ℝ) * ‖z‖) :
    b.excludesZero = true := by
  obtain ⟨h1, h2, h3, h4⟩ := inside
  have s : (0:ℝ) < sc k := sc_real_pos k
  have hn := norm_le_two_coord z
  simp only [Box.excludesZero, Bool.or_eq_true, decide_eq_true_eq]
  rcases le_total |z.im| |z.re| with hc | hc
  · rw [max_eq_left hc] at hn
    have : ρ < |(sc k : ℝ) * z.re| := by
      rw [abs_mul, abs_of_pos s]; nlinarith
    rcases side_of_margin h1 h2 hre this with h | h
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr h))
  · rw [max_eq_right hc] at hn
    have : ρ < |(sc k : ℝ) * z.im| := by
      rw [abs_mul, abs_of_pos s]; nlinarith
    rcases side_of_margin h3 h4 him this with h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inr h

/-- **The margin lemma, along a contour.** If the value boxes of sampled panels have sides at
most `ρ` wide, and the function exceeds `2ρ / 2^k` at the start of every segment, every value
box excludes zero. -/
theorem panels_exclude_of_margin {k : ℕ} {F : ℂ → ℂ} {ρ : ℝ} :
    ∀ {ps : List Panel} {gs : List Segment}, List.Forall₂ (SampledAt k F) ps gs →
      (∀ p ∈ ps, ((p.value.reHi - p.value.reLo : ℤ) : ℝ) ≤ ρ ∧
        ((p.value.imHi - p.value.imLo : ℤ) : ℝ) ≤ ρ) →
      (∀ g ∈ gs, 2 * ρ < (sc k : ℝ) * ‖F (g.point 0)‖) →
      ∀ p ∈ ps, p.value.excludesZero = true
  | [], [], _, _, _ => by simp
  | p :: ps, g :: gs, List.Forall₂.cons hpg rest, hw, hm => by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · have inside := (hpg 0 ⟨le_refl _, zero_le_one⟩).1
      obtain ⟨wr, wi⟩ := hw q List.mem_cons_self
      exact excludesZero_of_margin inside wr wi (hm g List.mem_cons_self)
    · exact panels_exclude_of_margin rest (fun p hp => hw p (List.mem_cons_of_mem _ hp))
        (fun g hg => hm g (List.mem_cons_of_mem _ hg)) q hq

/-- **The margin lemma, for the recomputed sum.** If every panel of a contour has value and
derivative spans at most `ε` wide, of magnitudes at most `V` and `D`, with the squared modulus
of the value at least `μ > 0`, the recomputed sum exists and its width is at most the perimeter
times the factor of `qBound_width`, plus the rounding of the `4n` panels. -/
theorem sumQBound_width_of_panels {k : ℕ} {π₀ : Span} {w a t : ℚ} {n : ℕ}
    (hw : 0 ≤ w) (hat : a ≤ t) (n0 : 0 < n) {ps : List Panel} (len : ps.length = 4 * n)
    {ε V D μ P : ℚ} (hε : 0 ≤ ε) (hμ : 0 < μ) (oπ : π₀.Ordered) (mπ : π₀.mag ≤ P)
    (hp : ∀ p ∈ ps, (reSpan k p.value).Ordered ∧ (imSpan k p.value).Ordered ∧
      (reSpan k p.derivative).Ordered ∧ (imSpan k p.derivative).Ordered ∧
      (reSpan k p.value).width ≤ ε ∧ (imSpan k p.value).width ≤ ε ∧
      (reSpan k p.derivative).width ≤ ε ∧ (imSpan k p.derivative).width ≤ ε ∧
      (reSpan k p.value).mag ≤ V ∧ (imSpan k p.value).mag ≤ V ∧
      (reSpan k p.derivative).mag ≤ D ∧ (imSpan k p.derivative).mag ≤ D ∧
      μ ≤ ((reSpan k p.value).sq.add (imSpan k p.value).sq).lo) :
    ∃ S, sumQBound k π₀ (ps.zip (AliciaVerificationRectangle.flows w a t n)) = some S ∧
      S.width ≤ (4 * w + 2 * (t - a)) *
        (2 * V * D / μ * π₀.width + P * ε * (8 * V * V * D / (μ * μ) + 2 * (V + D) / μ)) +
        4 * n * (2 / sc k) := by
  set C : ℚ := 2 * V * D / μ * π₀.width + P * ε * (8 * V * V * D / (μ * μ) + 2 * (V + D) / μ)
    with hC
  have hW : ∀ pf ∈ ps.zip (AliciaVerificationRectangle.flows w a t n),
      ∃ s, qBound k π₀ pf.1 pf.2 = some s ∧ s.width ≤ (|pf.2.re| + |pf.2.im|) * C := by
    intro pf hpf
    obtain ⟨oa, ob, ox, oy, wa, wb, wx, wy, ma, mb, mx, my, den⟩ :=
      hp pf.1 (List.of_mem_zip hpf).1
    obtain ⟨s, hs⟩ := qBound_isSome (π₀ := π₀) pf.2 (lt_of_lt_of_le hμ den)
    exact ⟨s, hs, qBound_width hs hε hμ oa ob ox oy wa wb wx wy ma mb mx my den oπ mπ⟩
  obtain ⟨S, hS, wS⟩ := sumQBound_exists (fun f => (|f.re| + |f.im|) * C) _ hW
  refine ⟨S, hS, ?_⟩
  have lens : ps.length = (AliciaVerificationRectangle.flows w a t n).length := by
    simp [len, length_flows]
  have e : ((ps.zip (AliciaVerificationRectangle.flows w a t n)).map
      (fun pf => (|pf.2.re| + |pf.2.im|) * C + 2 / sc k)).sum =
      ((AliciaVerificationRectangle.flows w a t n).map
        (fun f => (|f.re| + |f.im|) * C + 2 / sc k)).sum := by
    rw [show (fun pf : Panel × Flow => (|pf.2.re| + |pf.2.im|) * C + 2 / sc k) =
        (fun f : Flow => (|f.re| + |f.im|) * C + 2 / sc k) ∘ Prod.snd from rfl,
      ← List.map_map, List.map_snd_zip (by omega)]
  rw [e, flows_sum w a t n hw hat C (2 / sc k), if_neg n0.ne', mul_one] at wS
  exact wS

open Classical in
/-- **Coverage by the public prover is equivalent to the closure ❤ = ♡** (T1), under the
convergence of the boxes. -/
theorem publicProver_covers_iff_closure {V : BoxVerifier} {build : Code → ByteArray}
    (reach : BoxesConverge V build) :
    (∀ i, ∃ n b, publicProver V build n = some b ∧ acceptFull i b = true) ↔
      HeartEqualsHeart σ :=
  (publicProver_covers_iff_RH reach).trans (heart_eq_heart_iff_RH ZetaSpectrum.spectrum).symm


end Topimatic.PublicProver
