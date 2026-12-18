/- Second Hand (cycle C, reception) and the return; edge served: A10 (soundness of a checked reading), with T15 for the panels of Alicia's Hand; part of the convergence of the boxes for the public prover.
Principal attachment: A10; location: Proof.
Used by the 33 anchors: none. -/
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_49_RoundingHeads
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_38_BoxPiece

/-! # The rounding vanishes: the data of a side

Each base `b` of a side carries a ball of `log b`, the balls of the coefficients
`(-log b)^j / j!`, a ball of `b^(-s₀)` at the start of the side and a ball of the step `b^(-h)`
(`sideBaseB`). This file proves:

* `logNatBOk_eventually`: the tests of the logarithm pass from some precision on;
* `logNatB_tame`: with `nl` terms, `nl` then the precision going to infinity, the ball of
  `log b` is tame;
* `SideTame`, `SideTame.next`, `SideTame.head`: tameness of the data of a base is kept along the
  progression of a side, and gives tame heads;
* `qCBall_tame`: a rational point, as a ball, is tame.

No `sorry`, no `axiom`. -/

namespace Topimatic.PublicProver
open BoxCheck Filter

variable {ι : Type*} {l : Filter ι} {prec : ι → ℕ}

/-! ## The logarithm of a base -/

private theorem ratBall_value_lt {a b : ℕ} (ha : 0 < a) (hba : b ≤ a) (h : a < 2 * b) :
    |((a : ℝ) - b) / a| < 1 / 2 := by
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have h1 : (b : ℝ) ≤ a := by exact_mod_cast hba
  have h2 : (a : ℝ) < 2 * b := by exact_mod_cast h
  rw [abs_of_nonneg (div_nonneg (by linarith) haR.le), div_lt_iff₀ haR]
  linarith

/-- The tests of the logarithm of a base pass from some precision on. -/
theorem logNatBOk_eventually (hp : Tendsto prec l atTop) {b : ℕ} (hb : 1 ≤ b) :
    ∀ᶠ i in l, logNatBOk (prec i) b = true := by
  have hk : 2 ^ Nat.log2 b ≤ b := Nat.log2_self_le (by omega)
  have hk2 : b < 2 * 2 ^ Nat.log2 b := by
    have := Nat.lt_log2_self (n := b)
    rw [pow_succ] at this
    omega
  have e1 := logSmallOk_eventually (x₀ := ((4 : ℕ) - (3 : ℕ) : ℝ) / (4 : ℕ))
    (tame_ratBall hp 4 3) (.of_forall fun i => ratBall_sound (prec i) (by norm_num) (by norm_num))
    (ratBall_value_lt (by norm_num) (by norm_num) (by norm_num))
  have e2 := logSmallOk_eventually (x₀ := ((3 : ℕ) - (2 : ℕ) : ℝ) / (3 : ℕ))
    (tame_ratBall hp 3 2) (.of_forall fun i => ratBall_sound (prec i) (by norm_num) (by norm_num))
    (ratBall_value_lt (by norm_num) (by norm_num) (by norm_num))
  have e3 := logSmallOk_eventually (x₀ := ((b : ℕ) - (2 ^ Nat.log2 b : ℕ) : ℝ) / (b : ℕ))
    (tame_ratBall hp b (2 ^ Nat.log2 b))
    (.of_forall fun i => ratBall_sound (prec i) (by omega) hk)
    (ratBall_value_lt (by omega) hk hk2)
  filter_upwards [e1, e2, e3] with i h1 h2 h3
  simp [logNatBOk, log2BOk, h1, h2, h3]

/-- **The ball of `log b` is tame**, with `nl` terms, `nl` then the precision going to infinity. -/
theorem logNatB_tame {β : Type*} {m : Filter β} {prec : β → ℕ} (hp : Tendsto prec m atTop)
    {b : ℕ} (hb : 1 ≤ b) :
    Tame (atTop.curry m) (fun p : ℕ × β => prec p.2) (fun p => logNatB (prec p.2) p.1 b) := by
  have hk : 2 ^ Nat.log2 b ≤ b := Nat.log2_self_le (by omega)
  have hok := logNatBOk_eventually hp hb
  have ok1 : ∀ᶠ i in m, logSmallOk (prec i) (ratBall (prec i) 4 3) = true :=
    hok.mono fun _ h => by
      simp only [logNatBOk, log2BOk, Bool.and_eq_true] at h
      exact h.1.1
  have ok2 : ∀ᶠ i in m, logSmallOk (prec i) (ratBall (prec i) 3 2) = true :=
    hok.mono fun _ h => by
      simp only [logNatBOk, log2BOk, Bool.and_eq_true] at h
      exact h.1.2
  have ok3 : ∀ᶠ i in m, logSmallOk (prec i) (ratBall (prec i) b (2 ^ Nat.log2 b)) = true :=
    hok.mono fun _ h => by
      simp only [logNatBOk, Bool.and_eq_true] at h
      exact h.2
  have t1 := logSmall_tame hp (tame_ratBall hp 4 3)
    (.of_forall fun i => ratBall_sound (prec i) (a := 4) (b := 3) (by norm_num) (by norm_num)) ok1
  have t2 := logSmall_tame hp (tame_ratBall hp 3 2)
    (.of_forall fun i => ratBall_sound (prec i) (a := 3) (b := 2) (by norm_num) (by norm_num)) ok2
  have t3 := logSmall_tame hp (tame_ratBall hp b (2 ^ Nat.log2 b))
    (.of_forall fun i => ratBall_sound (prec i) (by omega : 0 < b) hk) ok3
  have hp' := tendsto_prec_curry (l := (atTop : Filter ℕ)) hp
  exact (((tame_natCast hp' (Nat.log2 b)).mul hp' (t1.add t2)).add t3)

/-! ## A rational point -/

theorem qBall_tame (hp : Tendsto prec l atTop) (x : ℚ) :
    Tame l prec (fun i => qBall (prec i) x) :=
  .of_contains (x := (x : ℝ)) (.of_forall fun i => qBall_sound (prec i) x)
    ((small_const hp 1).mono (.of_forall fun i => by simp [qBall]))

theorem qCBall_tame (hp : Tendsto prec l atTop) (x y : ℚ) :
    CTame l prec (fun i => qCBall (prec i) x y) :=
  ⟨qBall_tame hp x, qBall_tame hp y⟩

/-! ## The data of a base along a side -/

theorem BTame.curry {α β : Type*} {l : Filter α} {m : Filter β} {prec : β → ℕ}
    {E : β → List Ball} (h : BTame m prec E) :
    BTame (l.curry m) (fun p => prec p.2) (fun p => E p.2) := by
  obtain ⟨es, e, he⟩ := h
  exact ⟨es.map fun f p => f p.2, fun p => by simp [e p.2, List.map_map, Function.comp_def],
    fun g hg => by
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg
      exact (he f hf).curry⟩

/-- The data of a base, as a family: all its balls are tame. -/
structure SideTame (l : Filter ι) (prec : ι → ℕ) (b : ι → SideBase) : Prop where
  L : Tame l prec (fun i => (b i).L)
  E : BTame l prec (fun i => (b i).E)
  Z₀ : CTame l prec (fun i => (b i).Z₀)
  S : CTame l prec (fun i => (b i).S)

theorem SideTame.next (hp : Tendsto prec l atTop) {b : ι → SideBase} (h : SideTame l prec b) :
    SideTame l prec (fun i => (b i).next (prec i)) :=
  ⟨h.L, h.E, h.Z₀.mul hp h.S, h.S⟩

theorem SideTame.nextN (hp : Tendsto prec l atTop) :
    ∀ (j : ℕ) {b : ι → SideBase}, SideTame l prec b →
      SideTame l prec (fun i => ((SideBase.next (prec i))^[j]) (b i))
  | 0, _, h => by simpa using h
  | j + 1, _, h => by
    have := SideTame.nextN hp j (h.next hp)
    simpa [Function.iterate_succ_apply] using this

theorem SideTame.head {b : ι → SideBase} (h : SideTame l prec b) :
    HeadTame l prec (fun i => (b i).head) :=
  ⟨h.Z₀, h.L, h.E⟩


/-- **The data of a base of a side is tame**, along `d` (terms of the exponential), then `nl`
(terms of the logarithm), then the precision, as soon as the reduced arguments of the two
exponentials fit their squarings. -/
theorem sideBaseB_tame {β : Type*} {m : Filter β} {prec : β → ℕ} (hp : Tendsto prec m atTop)
    {K k₀ k₁ b : ℕ} (hb : 1 ≤ b) {S₀ H : β → CBall} {s₀ h : ℂ}
    (hS : CTame m prec S₀) (hH : CTame m prec H)
    (cS : ∀ᶠ i in m, (S₀ i).Contains (prec i) s₀) (cH : ∀ᶠ i in m, (H i).Contains (prec i) h)
    (hk₀ : |(-s₀ * (Real.log b : ℂ)).re| + |(-s₀ * (Real.log b : ℂ)).im| < 2 ^ k₀)
    (hk₁ : |(-h * (Real.log b : ℂ)).re| + |(-h * (Real.log b : ℂ)).im| < 2 ^ k₁) :
    SideTame (atTop.curry (atTop.curry m)) (fun p : ℕ × ℕ × β => prec p.2.2)
      (fun p => sideBaseB (prec p.2.2) K p.1 k₀ k₁ p.2.1 (S₀ p.2.2) (H p.2.2) b) := by
  have hp' : Tendsto (fun q : ℕ × β => prec q.2) (atTop.curry m) atTop := tendsto_prec_curry hp
  have Lm := logNatB_tame hp hb
  have cL : ∀ᶠ q : ℕ × β in atTop.curry m,
      (logNatB (prec q.2) q.1 b).Contains (prec q.2) (Real.log b) := by
    rw [eventually_curry_iff]
    exact .of_forall fun n => (logNatBOk_eventually hp hb).mono fun i h => logNatB_sound hb h
  have one : Tame (atTop.curry m) (fun q : ℕ × β => prec q.2)
      (fun q => (⟨false, 2 ^ prec q.2, 0⟩ : Ball)) :=
    .of_le hp' (M := 1) (R := 0) zero_le_one (fun _ => by simp) (fun _ => by simp)
  have pw : ∀ {T : β → CBall} {t : ℂ}, CTame m prec T → (∀ᶠ i in m, (T i).Contains (prec i) t) →
      ∀ k, |(-t * (Real.log b : ℂ)).re| + |(-t * (Real.log b : ℂ)).im| < 2 ^ k →
      CTame (atTop.curry (atTop.curry m)) (fun p : ℕ × ℕ × β => prec p.2.2)
        (fun p => npow (prec p.2.2) p.1 k (logNatB (prec p.2.2) p.2.1 b) (T p.2.2)) := by
    intro T t hT cT k hk
    have hT' := hT.curry (l := (atTop : Filter ℕ))
    have cT' : ∀ᶠ q : ℕ × β in atTop.curry m, (T q.2).Contains (prec q.2) t := by
      rw [eventually_curry_iff]
      exact .of_forall fun _ => cT
    have hok : ∀ᶠ q : ℕ × β in atTop.curry m,
        npowOk (prec q.2) k (logNatB (prec q.2) q.1 b) (T q.2) = true :=
      cexpOk_eventually hp' (hT'.neg.scale hp' Lm)
        ((cL.and cT').mono fun _ c => cscale_sound (cneg_sound c.2) c.1) hk
    exact npow_tame hp' Lm hT' cL cT' k hok
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [sideBaseB] using Lm.curry (l := (atTop : Filter ℕ))
  · simpa only [sideBaseB] using (expB_tame hp' Lm K 0 one).curry (l := (atTop : Filter ℕ))
  · simpa only [sideBaseB] using pw hS cS k₀ hk₀
  · simpa only [sideBaseB] using pw hH cH k₁ hk₁


end Topimatic.PublicProver
