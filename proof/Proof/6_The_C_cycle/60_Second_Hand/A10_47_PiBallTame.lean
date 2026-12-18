/- Second Hand (cycle C, reception) and the return; edge served: A10 (soundness of a checked reading); part of the convergence of the boxes for the public prover.
Principal attachment: A10; location: Proof.
Used by the 33 anchors: none. -/
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_46_Rounding
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_29_BoxPiBall

/-! # The radius of the ball of `π` vanishes

With `n` terms of each arctangent, `n` then the precision going to infinity, the balls
`atanInv` and `piBallN` of `A10_29_BoxPiBall` are tame: their radius, read over `2^P`, vanishes.
No `sorry`, no `axiom`. -/

namespace Topimatic.PublicProver
open BoxCheck Filter

/-- With `n` terms, `n` then the index going to infinity, `atanInv` is tame. -/
theorem atanInv_tame {β : Type*} {m : Filter β} {prec : β → ℕ} (hp : Tendsto prec m atTop)
    {q : ℕ} (hq : 2 ≤ q) :
    Tame (atTop.curry m) (fun p : ℕ × β => prec p.2) (fun p => atanInv (prec p.2) q p.1) := by
  refine Tame.of_contains (x := Real.arctan ((q : ℝ)⁻¹))
    (.of_forall fun p => atanInv_sound _ hq _) ?_
  intro η hη
  have η2 : 0 < η / 2 := by positivity
  rw [eventually_curry_iff]
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)).eventually (gt_mem_nhds η2)
  filter_upwards [lim] with n hn
  filter_upwards [small_const hp ((n : ℝ) + 1) _ η2] with i c
  have hp0 : (0 : ℝ) < 2 ^ prec i := by positivity
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have r : ((2 * 2 ^ prec i / q ^ (2 * n + 1) : ℕ) : ℝ) ≤ (1 / 2) ^ n * 2 ^ prec i := by
    have h1 := Nat.cast_div_le (α := ℝ) (m := 2 * 2 ^ prec i) (n := q ^ (2 * n + 1))
    refine h1.trans ?_
    push_cast
    have hpow : (2 : ℝ) ^ (2 * n + 1) ≤ (q : ℝ) ^ (2 * n + 1) :=
      pow_le_pow_left₀ (by norm_num) hqR _
    have a1 : (1 / 2 : ℝ) ^ n * 2 ^ n = 1 := by rw [← mul_pow]; norm_num
    have a2 : (2 : ℝ) ^ (2 * n + 1) = 2 ^ n * 2 ^ n * 2 := by ring
    have a3 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    have a4 : (2 : ℝ) ≤ (1 / 2) ^ n * 2 ^ (2 * n + 1) := by
      rw [a2]
      have : (1 / 2 : ℝ) ^ n * (2 ^ n * 2 ^ n * 2) = (1 / 2) ^ n * 2 ^ n * 2 ^ n * 2 := by ring
      rw [this, a1]
      linarith
    have a5 : (1 / 2 : ℝ) ^ n * 2 ^ (2 * n + 1) ≤ (1 / 2) ^ n * (q : ℝ) ^ (2 * n + 1) :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    have a6 := mul_le_mul_of_nonneg_right (a4.trans a5) hp0.le
    rw [div_le_iff₀ (by positivity)]
    linarith
  have q0 := mul_le_mul_of_nonneg_right hn.le hp0.le
  simp only [atanInv, bwiden, atanLoop_rad]
  push_cast
  linarith

/-- **The radius of the ball of `π` vanishes.** -/
theorem piBallN_tame {β : Type*} {m : Filter β} {prec : β → ℕ} (hp : Tendsto prec m atTop) :
    Tame (atTop.curry m) (fun p : ℕ × β => prec p.2) (fun p => piBallN (prec p.2) p.1) :=
  ((tame_natCast (tendsto_prec_curry hp) 16).mul (tendsto_prec_curry hp)
      (atanInv_tame hp (by norm_num))).add
    ((tame_natCast (tendsto_prec_curry hp) 4).mul (tendsto_prec_curry hp)
      (atanInv_tame hp (by norm_num))).neg

/-! ## The inverse -/

section Inverse
variable {ι : Type*} {l : Filter ι} {prec : ι → ℕ}

theorem Tame.congr {f g : ι → Ball} (h : Tame l prec f) (e : ∀ᶠ i in l, g i = f i) :
    Tame l prec g :=
  ⟨h.mag.mono (e.mono fun i hi => by rw [hi]), h.rad.mono (e.mono fun i hi => by rw [hi])⟩

/-- The inverse of a tame family that holds a positive real: from some index on the ball lies
to the right of zero, and the inverses are tame. -/
theorem binvPos_tame (hp : Tendsto prec l atTop) {f : ι → Ball} {x : ℝ} (hx : 0 < x)
    (hf : Tame l prec f) (hc : ∀ᶠ i in l, (f i).Contains (prec i) x) :
    (∀ᶠ i in l, (f i).neg = false ∧ (f i).rad < (f i).mag) ∧
      Tame l prec (fun i => binvPos (prec i) (f i)) := by
  have ev : ∀ᶠ i in l, (f i).neg = false ∧ (f i).rad < (f i).mag ∧
      3 * x / 4 * 2 ^ prec i ≤ ((f i).mag : ℝ) := by
    filter_upwards [hc, hf.rad (x / 4) (by positivity)] with i c r
    have q : (0 : ℝ) < 2 ^ prec i := by positivity
    unfold Ball.Contains at c
    obtain ⟨c1, c2⟩ := abs_le.mp c
    have xq : 0 < x * 2 ^ prec i := mul_pos hx q
    have hmid : 3 * x / 4 * 2 ^ prec i ≤ ((f i).mid : ℝ) := by linarith
    have hneg : (f i).neg = false := by
      by_contra hn
      have hn' : (f i).neg = true := by simpa using hn
      have e : ((f i).mid : ℝ) = -((f i).mag : ℝ) := by simp [Ball.mid, hn']
      have m0 : (0 : ℝ) ≤ (f i).mag := Nat.cast_nonneg _
      linarith
    have hm : ((f i).mid : ℝ) = (f i).mag := by simp [Ball.mid, hneg]
    rw [hm] at hmid
    refine ⟨hneg, ?_, hmid⟩
    have : ((f i).rad : ℝ) < (f i).mag := by linarith
    exact_mod_cast this
  refine ⟨ev.mono fun i h => ⟨h.1, h.2.1⟩, ?_⟩
  refine Tame.of_contains (x := 1 / x) ?_ ?_
  · filter_upwards [hc, ev] with i c h
    exact binvPos_sound c h.1 h.2.1
  · intro η hη
    have hε : 0 < min (x / 4) (η * x ^ 2 / 8) := lt_min (by positivity) (by positivity)
    filter_upwards [ev, hf.rad _ hε, small_const hp 2 (η / 2) (by positivity)] with i h r c2
    obtain ⟨_, hlt, hm⟩ := h
    have q : (0 : ℝ) < 2 ^ prec i := by positivity
    have r1 : ((f i).rad : ℝ) ≤ x / 4 * 2 ^ prec i :=
      r.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) q.le)
    have r2 : ((f i).rad : ℝ) ≤ η * x ^ 2 / 8 * 2 ^ prec i :=
      r.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) q.le)
    have m0 : (0 : ℝ) < (f i).mag := lt_of_lt_of_le (by positivity) hm
    have d : x / 2 * 2 ^ prec i ≤ ((f i).mag : ℝ) - (f i).rad := by linarith
    have d0 : (0 : ℝ) < ((f i).mag : ℝ) - (f i).rad := lt_of_lt_of_le (by positivity) d
    have h1 := Nat.cast_div_le (α := ℝ) (m := (f i).rad * 2 ^ (2 * prec i))
      (n := (f i).mag * ((f i).mag - (f i).rad))
    have p2 : ((2 ^ (2 * prec i) : ℕ) : ℝ) = (2 ^ prec i) ^ 2 := by push_cast; ring
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hlt.le, p2] at h1
    have h2 : ((f i).rad : ℝ) * (2 ^ prec i) ^ 2 /
        (((f i).mag : ℝ) * (((f i).mag : ℝ) - (f i).rad)) ≤ η / 2 * 2 ^ prec i := by
      rw [div_le_iff₀ (mul_pos m0 d0)]
      have hmd : 3 * x / 4 * 2 ^ prec i * (x / 2 * 2 ^ prec i) ≤
          ((f i).mag : ℝ) * (((f i).mag : ℝ) - (f i).rad) :=
        mul_le_mul hm d (by positivity) m0.le
      have a := mul_le_mul_of_nonneg_right r2 (sq_nonneg ((2 : ℝ) ^ prec i))
      have b := mul_le_mul_of_nonneg_left hmd (by positivity : (0 : ℝ) ≤ η / 2 * 2 ^ prec i)
      have t : 0 < η * x ^ 2 * (2 : ℝ) ^ prec i ^ 3 := by positivity
      nlinarith
    simp only [binvPos]
    rw [Nat.cast_add, Nat.cast_ofNat]
    linarith

/-- **The radius of the ball of `1/π` vanishes.** -/
theorem invPiBallN_tame {β : Type*} {m : Filter β} {prec : β → ℕ} (hp : Tendsto prec m atTop) :
    Tame (atTop.curry m) (fun p : ℕ × β => prec p.2) (fun p => invPiBallN (prec p.2) p.1) := by
  obtain ⟨ev, hT⟩ := binvPos_tame (tendsto_prec_curry hp) Real.pi_pos (piBallN_tame hp)
    (.of_forall fun p => piBallN_sound _ _)
  refine hT.congr (ev.mono fun p h => ?_)
  show invPiBallN (prec p.2) p.1 = binvPos (prec p.2) (piBallN (prec p.2) p.1)
  unfold invPiBallN
  exact if_pos h

end Inverse


end Topimatic.PublicProver
